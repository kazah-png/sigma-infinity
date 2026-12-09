------------------------------------------------------------------------
-- Sigma.Computability.BSM
--
-- Blum-Shub-Smale style register machines over an arbitrary structure.
--
-- The carrier `K` and its operations are *parameters*: nothing is assumed
-- about them (no field axioms, no ordering axioms beyond a Boolean
-- comparison `le`).  Programs are finite lists of instructions over
-- `K`; registers are a total map `ℕ → K`.
--
-- What is modelled
-- ================
-- * The instruction set: constant load, copy, +, -, *, conditional jump,
--   halt.  This is the algebraic core of the BSS model.
-- * A total step function with `nothing` for "halt or jump out of range".
-- * Determinism of that step function.
--
-- What is NOT claimed
-- ===================
-- * No decision problem over the reals is analysed, and no complexity
--   result is stated.
-- * No axioms of a field are assumed or proved: this is the *machine*,
--   not a theory of real numbers.  `docs/computational-models.md` records
--   what a faithful BSS instantiation would additionally require.
------------------------------------------------------------------------
module Sigma.Computability.BSM where

open import Sigma.Prelude
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Data.Nat.Properties as Nat

record Field : Set₁ where
  field
    K                     : Set
    plus times minus      : K → K → K
    0# 1#                 : K
    le                    : K → K → Bool

open Field public

data Instr (K : Set) : Set where
  load   : ℕ → K → Instr K
  copy   : ℕ → ℕ → Instr K
  add    : ℕ → ℕ → ℕ → Instr K
  sub    : ℕ → ℕ → ℕ → Instr K
  mul    : ℕ → ℕ → ℕ → Instr K
  jump≤  : ℕ → ℕ → ℕ → Instr K
  stop   : Instr K

Program : Field → Set
Program F = List (Instr (K F))

State : Field → Set
State F = ℕ × (ℕ → K F)

nth : ∀ {K : Set} → List (Instr K) → ℕ → Maybe (Instr K)
nth []       _       = nothing
nth (i ∷ _)  zero    = just i
nth (_ ∷ is) (suc n) = nth is n

setReg : (F : Field) → ℕ → K F → (ℕ → K F) → ℕ → K F
setReg F i v r j with Nat._≟_ i j
... | yes _ = v
... | no _  = r j

step : (F : Field) (prog : Program F) → State F → Maybe (State F)
step F prog (pc , r) with nth prog pc
... | nothing            = nothing
... | just stop          = nothing
... | just (load i c)   = just (suc pc , setReg F i c r)
... | just (copy i j)    = just (suc pc , setReg F j (r i) r)
... | just (add i j k)   = just (suc pc , setReg F k (plus F (r i) (r j)) r)
... | just (sub i j k)   = just (suc pc , setReg F k (minus F (r i) (r j)) r)
... | just (mul i j k)   = just (suc pc , setReg F k (times F (r i) (r j)) r)
... | just (jump≤ i j t) = just ((if le F (r i) (r j) then t else suc pc) , r)

Sys : (F : Field) (prog : Program F) → DeterministicSystem
Sys F prog = record { State = State F ; step = step F prog }

module Run (F : Field) (prog : Program F) where
  open DS (Sys F prog) public

-- The step function is deterministic.
step-det : ∀ (F : Field) (prog : Program F) {c c₁ c₂ : State F}
         → step F prog c ≡ just c₁ → step F prog c ≡ just c₂ → c₁ ≡ c₂
step-det F prog {c} p q = just-injective (trans (sym p) q)
  where
  just-injective : ∀ {a b : State F} → just a ≡ just b → a ≡ b
  just-injective refl = refl
