------------------------------------------------------------------------
-- Sigma.Computability.Oracle
--
-- Oracle Turing machines.
--
-- An oracle is a total Boolean function on `ℕ` (a characteristic function
-- of a set of numbers).  An oracle machine is a classical machine with
-- one extra ingredient: a distinguished query state.  Entering it does
-- not move the head; instead the machine's next state is chosen by the
-- oracle, using a natural number read off the tape by `readout`.
--
-- Assumptions made explicit
-- =========================
-- * The oracle is total.  Partial oracles are not modelled.
-- * `readout` is a fixed part of the machine description: it says how the
--   machine communicates its question.  It is deliberately abstract, so
--   the model stays independent of a particular encoding.
-- * Nothing is proved about the *power* of oracle machines here.  In
--   particular the halting problem relative to an oracle is not
--   formalised; only the operational model and its locality property.
--
-- What is proved
-- ==============
-- * `step` is a function, hence deterministic (`step-det`).
-- * Locality: the step depends on the oracle only through the answer at
--   the queried number (`step-locality`).  This is the formal content of
--   "the oracle is consulted at exactly one point per step".
------------------------------------------------------------------------
module Sigma.Computability.Oracle where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic

record Oracle : Set where
  field
    answer : ℕ → Bool

open Oracle

module Machine (A : Alphabet) where

  open Alphabet A

  record Machine : Set₁ where
    field
      Q          : Set
      _≟Q_       : DecEq Q
      q-halt     : Q
      halt?      : Q → Bool
      halt?-halt : halt? q-halt ≡ true
      q-query    : Q
      query-yes  : Q
      query-no   : Q
      readout    : Tape Symbol → ℕ
      δ          : Q → Symbol → Maybe (Q × Symbol × Dir)

  open Machine public

  Config : Machine → Set
  Config M = Q M × Tape Symbol

  step : (O : Oracle) (M : Machine) → Config M → Maybe (Config M)
  step O M (q , t) with halt? M q
  ... | true  = nothing
  ... | false with _≟Q_ M q (q-query M)
  ...   | yes _ = just ((if answer O (readout M t) then query-yes M else query-no M) , t)
  ...   | no _ with δ M q (focus t)
  ...     | nothing            = nothing
  ...     | just (q' , s , d)  = just (q' , move blank d (write blank s t))

  Sys : Oracle → Machine → DeterministicSystem
  Sys O M = record { State = Config M ; step = step O M }

  module Run (O : Oracle) (M : Machine) where
    open DS (Sys O M) public

  -- Determinism: `step` is a function.
  step-det : ∀ (O : Oracle) (M : Machine) {c c₁ c₂ : Config M}
           → step O M c ≡ just c₁ → step O M c ≡ just c₂ → c₁ ≡ c₂
  step-det O M {c} p q = just-injective (trans (sym p) q)
    where
    just-injective : ∀ {a b : Config M} → just a ≡ just b → a ≡ b
    just-injective refl = refl

  -- Locality: two oracles that agree on the queried number give the same
  -- step.
  step-locality : ∀ (M : Machine) (O₁ O₂ : Oracle) (c : Config M)
                → answer O₁ (readout M (proj₂ c))
                ≡ answer O₂ (readout M (proj₂ c))
                → step O₁ M c ≡ step O₂ M c
  step-locality M O₁ O₂ (q , t) eq with halt? M q
  ... | true  = refl
  ... | false with _≟Q_ M q (q-query M)
  ...   | yes _ = cong (λ b → just ((if b then query-yes M else query-no M) , t)) eq
  ...   | no _  = refl
