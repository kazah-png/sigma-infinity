------------------------------------------------------------------------
-- Sigma.Complexity.Resources
--
-- Resource accounting: space used by a tape, and how fast it can grow.
--
-- The space measure is the number of explicitly recorded cells
-- (`visited`).  Two facts are proved:
--
--   * writing a cell never changes the measure (`space-write`);
--   * a move increases it by at most one (`space-moveR`, `space-moveL`).
--
-- From these, `space-bound` derives the familiar linear bound: after `n`
-- moves, the visited region has grown by at most `n`.  This is a genuine
-- theorem about the tape representation, not a claim about any machine's
-- complexity class.
--
-- What is NOT claimed
-- ===================
-- No complexity-class separation, no lower bounds, no simulation overhead
-- results.  `Overhead` is an *interface* for such results; no instance of
-- it is proved here.
------------------------------------------------------------------------
module Sigma.Complexity.Resources where

open import Sigma.Prelude
open import Sigma.Computability.Tape
open import Data.Nat.Properties as Nat

module _ {S : Set} (blank : S) where

  space : Tape S → ℕ
  space = visited blank

  space-write : ∀ (s : S) (t : Tape S) → space (write blank s t) ≡ space t
  space-write s t = refl

  space-moveR : ∀ (t : Tape S) → space (moveR blank t) ≤ suc (space t)
  space-moveR (mkTape l f []) =
    Nat.≤-refl
  space-moveR (mkTape l f (r ∷ rs)) =
    s≤s (Nat.+-mono-≤ {suc (length l)} {suc (length l)} {length rs} {suc (length rs)}
                       Nat.≤-refl (Nat.m≤n⇒m≤1+n Nat.≤-refl))

  space-moveL : ∀ (t : Tape S) → space (moveL blank t) ≤ suc (space t)
  space-moveL (mkTape [] f r) =
    Nat.≤-refl
  space-moveL (mkTape (l ∷ ls) f r) =
    subst (λ z → suc z ≤ suc (space (mkTape (l ∷ ls) f r)))
          (sym (Nat.+-suc (length ls) (length r)))
          (Nat.m≤n⇒m≤1+n Nat.≤-refl)

  -- A tape evolution grows its footprint by at most one cell per step.
  space-bound : ∀ (f : ℕ → Tape S)
              → (∀ n → space (f (suc n)) ≤ suc (space (f n)))
              → ∀ n → space (f n) ≤ space (f 0) + n
  space-bound f step zero    = Nat.≤-reflexive (sym (Nat.+-identityʳ (space (f 0))))
  space-bound f step (suc n) =
    Nat.≤-trans (step n)
      (Nat.≤-trans (s≤s (space-bound f step n))
                   (Nat.≤-reflexive (sym (Nat.+-suc (space (f 0)) n))))

------------------------------------------------------------------------
-- Time accounting

-- Simulation overhead interface.  A result about a particular pair of
-- machines would be an instance of this record; none is claimed here.
record Overhead : Set₁ where
  field
    from to    : ℕ → ℕ
    monotone   : ∀ {a b} → a ≤ b → from a ≤ from b
    accounted  : ∀ n → to n ≤ from n
