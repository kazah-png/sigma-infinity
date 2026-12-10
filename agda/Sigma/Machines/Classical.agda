------------------------------------------------------------------------
-- Sigma.Machines.Classical
--
-- Classical deterministic Turing machines with a two-way infinite tape.
--
-- A machine is a finite control `Q`, a start state, a halting state, a
-- decidable halt test, and a transition function
--
--      δ : Q → Symbol → Maybe (Q × Symbol × Dir)
--
-- where `nothing` means "this (state, symbol) pair has no transition",
-- i.e. the machine is stuck.  Being stuck in a non-halting state is a
-- distinct phenomenon from halting; only the `halt?` test produces
-- `nothing` in `step`.
--
-- `step` is a *function*: this is a deterministic machine by construction.
-- The relational semantics (`_⟶_`, `_⟶*_`) is derived from it, so the
-- determinism theorems of `Sigma.Semantics` apply without further proof
-- obligations.
------------------------------------------------------------------------
module Sigma.Machines.Classical where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic

module Classical (A : Alphabet) where

  open Alphabet A

  record TM : Set₁ where
    field
      Q          : Set
      _≟Q_       : DecEq Q
      q-start    : Q
      q-halt     : Q
      halt?      : Q → Bool
      halt?-halt : halt? q-halt ≡ true
      δ          : Q → Symbol → Maybe (Q × Symbol × Dir)

  open TM public

  -- A configuration is a control state together with the tape.
  Config : TM → Set
  Config M = Q M × Tape Symbol

  -- Tape operations specialised to this alphabet.
  writeT : Symbol → Tape Symbol → Tape Symbol
  writeT = write blank

  moveT : Dir → Tape Symbol → Tape Symbol
  moveT = move blank

  ------------------------------------------------------------------------
  -- The transition function

  -- Applying a transition entry to a tape.
  runInstr : (M : TM) → Q M → Maybe (Q M × Symbol × Dir) → Tape Symbol → Maybe (Config M)
  runInstr M q nothing t             = nothing
  runInstr M q (just (q' , s , d))   t = just (q' , moveT d (writeT s t))

  -- Written as a single `if` so that `δ M q (focus t)` stays a visible
  -- subterm: with `with` clauses it hides behind an auxiliary function and
  -- the congruence lemmas (e.g. `TapeBisimulation.step-cong`) become
  -- unprovable.
  step : (M : TM) → Config M → Maybe (Config M)
  step M (q , t) = if halt? M q then nothing else runInstr M q (δ M q (focus t)) t

  -- In a non-halting state, `step` is exactly the transition entry applied
  -- to the tape.  Stated with `cong`, so it needs no case analysis.
  step-runInstr : ∀ (M : TM) (q : Q M) (t : Tape Symbol)
                → halt? M q ≡ false
                → step M (q , t) ≡ runInstr M q (δ M q (focus t)) t
  step-runInstr M q t eqh =
    cong (λ b → if b then nothing else runInstr M q (δ M q (focus t)) t) eqh

  -- The machine as a deterministic transition system.
  Sys : TM → DeterministicSystem
  Sys M = record { State = Config M ; step = step M }

  -- Bounded execution and the relational semantics of a machine.
  module Run (M : TM) where
    open DS (Sys M) public

    -- The step relation is deterministic.
    det-step : Deterministic _⟶_
    det-step p q = just-injective (trans (sym p) q)
      where
      just-injective : ∀ {a b : Config M} → just a ≡ just b → a ≡ b
      just-injective refl = refl

  ------------------------------------------------------------------------
  -- Basic properties

  -- The halting state really halts.
  step-halt : ∀ (M : TM) (t : Tape Symbol) → step M (q-halt M , t) ≡ nothing
  step-halt M t with halt? M (q-halt M) | halt?-halt M
  ... | true  | _ = refl
  ... | false | ()

  -- `step` is a function, hence the step relation is deterministic.
  step-det : ∀ (M : TM) {c c₁ c₂ : Config M}
           → step M c ≡ just c₁ → step M c ≡ just c₂ → c₁ ≡ c₂
  step-det M {c} p q = just-injective (trans (sym p) q)
    where
    just-injective : ∀ {a b : Config M} → just a ≡ just b → a ≡ b
    just-injective refl = refl


