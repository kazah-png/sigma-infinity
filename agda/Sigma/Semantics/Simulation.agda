------------------------------------------------------------------------
-- Sigma.Semantics.Simulation
--
-- Simulation and bisimulation between transition systems.
--
-- A simulation maps states of a *source* system to states of a *target*
-- system and sends every source step to a target path.  `simulates*`
-- lifts this from single steps to arbitrary derivations: the whole
-- computation is simulated, not just one move.
--
-- A bisimulation is a relation simulated in both directions.  Transposing
-- one is again a bisimulation (`Bisim-sym`) — the "both directions" design
-- makes that immediate.
--
-- Nothing here mentions time bounds.  A simulation may be *inefficient*:
-- this module makes no complexity claim (see `Sigma.Complexity.Resources`
-- for the accounting interface).
------------------------------------------------------------------------
module Sigma.Semantics.Simulation where

open import Sigma.Prelude
open import Sigma.Logic.Relations
import Relation.Binary.Construct.Closure.ReflexiveTransitive as RT
open import Sigma.Semantics.Core
open TransitionSystem

record Simulation (A B : TransitionSystem) : Set₁ where
  field
    mapState  : State A → State B
    simulates : ∀ {x y} → _⟶_ A x y
              → Closure (_⟶_ B) (mapState x) (mapState y)

module SimulationLemmas (A B : TransitionSystem) (S : Simulation A B) where
  open Simulation S

  -- Whole derivations are simulated.
  simulates* : ∀ {x y} → Closure (_⟶_ A) x y
             → Closure (_⟶_ B) (mapState x) (mapState y)
  simulates* RT.ε        = RT.ε
  simulates* (r RT.◅ rs) = RT._◅◅_ (simulates r) (simulates* rs)

  -- The identity simulation.
  idSimulation : Simulation A A
  idSimulation = record
    { mapState  = id
    ; simulates = λ r → r RT.◅ RT.ε
    }


------------------------------------------------------------------------
-- Composition of simulations
--
-- Stated outside the module above so that the lemma for the *middle*
-- system (B ⟶ C) is in scope.  A source step is simulated by a path; the
-- second simulation turns that path into a path again.

infixr 9 _∘ˢ_

_∘ˢ_ : ∀ {A B C : TransitionSystem}
     → Simulation B C → Simulation A B → Simulation A C
_∘ˢ_ {A} {B} {C} T S = record
  { mapState  = λ x → Simulation.mapState T (Simulation.mapState S x)
  ; simulates = λ r →
      SimulationLemmas.simulates* B C T (Simulation.simulates S r)
  }

------------------------------------------------------------------------
-- Bisimulation

record Bisim (A B : TransitionSystem) : Set₁ where
  field
    _~_   : State A → State B → Set
    forth : ∀ {x y x'} → x ~ y → _⟶_ A x x'
          → ∃ λ y' → (_⟶_ B y y') × (x' ~ y')
    back  : ∀ {x y y'} → x ~ y → _⟶_ B y y'
          → ∃ λ x' → (_⟶_ A x x') × (x' ~ y')

open Bisim public

-- Transposing a bisimulation gives a bisimulation in the other direction.
Bisim-sym : ∀ {A B} → Bisim A B → Bisim B A
Bisim-sym S = record
  { _~_   = λ y x → _~_ S x y
  ; forth = λ r sy → back  S r sy
  ; back  = λ r sx → forth S r sx
  }
