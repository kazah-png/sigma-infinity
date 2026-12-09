------------------------------------------------------------------------
-- Sigma.Verification.Invariants
--
-- Invariants of transition systems.
--
-- An invariant is a predicate preserved by every step.  The theorem
-- `invariant-along` pushes it through an arbitrary derivation, which is
-- the standard way to state "this holds in every reachable state".
--
-- Nothing here is specific to machines: it applies to any
-- `TransitionSystem`, including the oracle and BSS machines.
------------------------------------------------------------------------
module Sigma.Verification.Invariants where

open import Sigma.Prelude
open import Sigma.Logic.Relations
import Relation.Binary.Construct.Closure.ReflexiveTransitive as RT
open import Sigma.Semantics.Core
open TransitionSystem

record Invariant (M : TransitionSystem) : Set₁ where
  field
    P         : State M → Set
    preserved : ∀ {x y} → P x → _⟶_ M x y → P y

module Inv (M : TransitionSystem) (I : Invariant M) where
  open Invariant I

  -- An invariant holds along every derivation.
  invariant-along : ∀ {x y} → P x → Closure (_⟶_ M) x y → P y
  invariant-along px RT.ε        = px
  invariant-along px (r RT.◅ rs) = invariant-along (preserved px r) rs

  -- Reachability from a state.
  ReachableFrom : State M → State M → Set
  ReachableFrom x y = Closure (_⟶_ M) x y

  -- Hence every reachable state satisfies the invariant.
  reachable-satisfies : ∀ {x y} → P x → ReachableFrom x y → P y
  reachable-satisfies = invariant-along
