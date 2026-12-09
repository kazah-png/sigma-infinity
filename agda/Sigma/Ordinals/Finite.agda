------------------------------------------------------------------------
-- Sigma.Ordinals.Finite
--
-- The finite ordinals, and the ordinal omega, as presentations.
--
-- Mathematical scope (read before using this module)
-- ==================================================
-- * `NatOrd` presents **omega**: its carrier is `ℕ` and its order is `<`,
--   so its order type is exactly the set of finite ordinals.  It is
--   closed under successor (the successor is total), which is precisely
--   the property finite ordinals lack.
--
-- * Finite ordinals are presented by `Fin n` (an ordinal with `n`
--   elements).  `Fin (suc n)` has a least element but its *largest*
--   element has no successor inside the carrier, so a finite ordinal is
--   never an `OrdinalPresentation`; that is why the record takes a
--   `Maybe`-valued successor.  We re-export the well-foundedness and
--   strict-total-order facts for `Fin` instead.
--
-- * Ordinal addition restricted to finite ordinals *coincides* with
--   natural-number addition.  Consequently it is commutative here.  That
--   is a property of the finite fragment only: `Sigma.Ordinals.OmegaSquared`
--   proves that as soon as omega is available, `1 + ω = ω ≠ ω + 1`.
------------------------------------------------------------------------
module Sigma.Ordinals.Finite where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Sigma.Ordinals.Presentation

open import Data.Nat.Properties as Nat
open import Data.Nat.Induction using (<-wellFounded)
import Data.Fin.Base as Fin
import Data.Fin.Induction as FinInd
import Data.Fin.Properties as FinProps
open import Relation.Binary using (StrictTotalOrder)

------------------------------------------------------------------------
-- Nothing is below zero

≮0 : ∀ n → ¬ (n < 0)
≮0 n ()

------------------------------------------------------------------------
-- omega as a presentation

NatOrd : OrdinalPresentation
NatOrd = record
  { Carrier    = ℕ
  ; _<ᵒ_       = _<_
  ; ord-trans  = Nat.<-trans
  ; wf         = <-wellFounded
  ; ord-zero   = 0
  ; zero-min   = ≮0
  ; succ       = λ n → just (suc n)
  ; succ-above = λ { refl → Nat.n<1+n _ }
  ; succ-least = λ { refl o<t t<suc-o → Nat.<-irrefl refl (Nat.≤-trans t<suc-o o<t) }
  }

------------------------------------------------------------------------
-- Finite ordinals

FiniteOrdinal : ℕ → Set
FiniteOrdinal = Fin.Fin

-- Finite ordinals are well-founded ...
finite-wf : ∀ {n} → WellFounded {A = Fin.Fin n} Fin._<_
finite-wf = FinInd.<-wellFounded

-- ... and strictly totally ordered.
finite-total-order : (n : ℕ) → StrictTotalOrder 0ℓ 0ℓ 0ℓ
finite-total-order = FinProps.<-strictTotalOrder

-- A finite ordinal is bounded: every index in `Fin (suc n)` is at most `n`.
-- Hence the top index has no successor inside the carrier, which is the
-- formal content of "finite ordinals are not successor-closed".
fin-bounded : ∀ {n} (i : Fin.Fin (suc n)) → Fin.toℕ i ≤ n
fin-bounded {n} i = Nat.≤-pred (FinProps.toℕ<n i)

------------------------------------------------------------------------
-- Finite ordinal arithmetic
--
-- On the finite fragment, ordinal sum and natural sum agree; both laws
-- below are therefore inherited from `Data.Nat.Properties` rather than
-- reproved.  The identification is stated explicitly so that nothing
-- silently conflates the two.

infixl 6 _+ᵒ_
_+ᵒ_ : ℕ → ℕ → ℕ
_+ᵒ_ = _+_

+ᵒ-identityˡ : ∀ n → 0 +ᵒ n ≡ n
+ᵒ-identityˡ n = refl

+ᵒ-identityʳ : ∀ n → n +ᵒ 0 ≡ n
+ᵒ-identityʳ = Nat.+-identityʳ

+ᵒ-assoc : ∀ a b c → (a +ᵒ b) +ᵒ c ≡ a +ᵒ (b +ᵒ c)
+ᵒ-assoc = Nat.+-assoc

-- Commutativity holds *only because the fragment is finite*.
+ᵒ-comm : ∀ a b → a +ᵒ b ≡ b +ᵒ a
+ᵒ-comm = Nat.+-comm

suc-mono : ∀ {a b} → a < b → suc a < suc b
suc-mono = s≤s

-- Absorbtion of smaller ordinals needs a limit; it does not occur here.
no-largest : ∀ n → ∃ λ m → n < m
no-largest n = suc n , Nat.n<1+n n

------------------------------------------------------------------------
-- Consequences of well-foundedness

-- No strictly descending sequence of finite ordinals exists.  Instantiating
-- `wf-no-descent` at the presentation of omega.
no-finite-descent : (f : ℕ → ℕ) → (∀ n → f (suc n) < f n) → ⊥
no-finite-descent = wf-no-descent <-wellFounded
