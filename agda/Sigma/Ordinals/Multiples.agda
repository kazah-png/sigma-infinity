------------------------------------------------------------------------
-- Sigma.Ordinals.Multiples
--
-- Right multiplication by a *finite* ordinal, below omega^2.
--
-- `p *ⁿ n` is `n` copies of `p` added on the right:
--
--        p *ⁿ 0       = 0
--        p *ⁿ (suc n) = (p *ⁿ n) + p
--
-- This is genuine ordinal multiplication restricted to a finite right
-- factor, which stays inside the fragment.  Two closed forms are proved:
--
--        (0 , b) *ⁿ n  = (0 , b * n)        -- finite ordinals
--        (a+1 , b) *ⁿ (n+1) = (a+1 * (n+1) , b)
--
-- The second is exactly the absorption law: the finite addends between
-- two copies of an infinite ordinal disappear.  In particular
--
--        omega *ᵒ n = (n , 0)     and     1 *ᵒ n = (0 , n)
--
-- What is NOT available
-- =====================
-- Multiplication by an infinite ordinal leaves the fragment: `omega *
-- omega` would have to lie above every `(n , 0)`, and `no-ω·ω` proves
-- that *no* element of the fragment does.  This is the precise reason why
-- `OmegaSquared` has no `_*ᵒ_`; the fix is Cantor normal form (see
-- `docs/mathematical-foundations.md`), not a cleverer encoding.
------------------------------------------------------------------------
module Sigma.Ordinals.Multiples where

open import Sigma.Prelude
open import Sigma.Ordinals.OmegaSquared
open import Data.Nat.Properties as Nat

0ᵒ : Ord<ω²
0ᵒ = (0 , 0)

infixl 7 _*ⁿ_

-- Right multiplication by a natural number.
_*ⁿ_ : Ord<ω² → ℕ → Ord<ω²
p *ⁿ zero  = 0ᵒ
p *ⁿ suc n = (p *ⁿ n) +ᵒ p

------------------------------------------------------------------------
-- Elementary laws

*ⁿ-zero : ∀ (p : Ord<ω²) → p *ⁿ 0 ≡ 0ᵒ
*ⁿ-zero p = refl

*ⁿ-one : ∀ (p : Ord<ω²) → p *ⁿ 1 ≡ p
*ⁿ-one p = +ᵒ-identityˡ p

*ⁿ-suc : ∀ (p : Ord<ω²) (n : ℕ) → p *ⁿ suc n ≡ (p *ⁿ n) +ᵒ p
*ⁿ-suc p n = refl

-- Multiplication by a finite ordinal distributes over addition of the
-- *indices*: `n + m` copies are `n` copies followed by `m` copies.
*ⁿ-add : ∀ (p : Ord<ω²) (m n : ℕ)
      → p *ⁿ (m + n) ≡ (p *ⁿ m) +ᵒ (p *ⁿ n)
*ⁿ-add p m zero =
  trans (cong (p *ⁿ_) (Nat.+-identityʳ m))
        (sym (+ᵒ-identityʳ (p *ⁿ m)))
*ⁿ-add p m (suc n) =
  trans (cong (p *ⁿ_) (Nat.+-suc m n))
        (trans (*ⁿ-suc p (m + n))
               (trans (cong (_+ᵒ p) (*ⁿ-add p m n))
                      (trans (+ᵒ-assoc (p *ⁿ m) (p *ⁿ n) p)
                             (cong ((p *ⁿ m) +ᵒ_) (sym (*ⁿ-suc p n))))))

-- Nesting two finite right multipliers is the same as multiplying the
-- two indices in ℕ.  The law does not require the base ordinal to be finite.
*ⁿ-assoc : ∀ (p : Ord<ω²) (m n : ℕ)
        → (p *ⁿ m) *ⁿ n ≡ p *ⁿ (m * n)
*ⁿ-assoc p m zero = cong (p *ⁿ_) (sym (Nat.*-zeroʳ m))
*ⁿ-assoc p m (suc n) =
  trans (cong (_+ᵒ (p *ⁿ m)) (*ⁿ-assoc p m n))
        (trans (sym (*ⁿ-add p (m * n) m))
               (cong (p *ⁿ_) (trans (Nat.+-comm (m * n) m)
                                    (sym (Nat.*-suc m n)))))

-- Do not read *ⁿ-add as distributivity over the ordinal being multiplied:
-- (ω + 1) * 2 = ω * 2 + 1, but ω * 2 + (1 * 2) = ω * 2 + 2.
*ⁿ-¬distribʳ : ¬ (((ωᵒ +ᵒ 1ᵒ) *ⁿ 2)
                 ≡ (ωᵒ *ⁿ 2) +ᵒ (1ᵒ *ⁿ 2))
*ⁿ-¬distribʳ ()

------------------------------------------------------------------------
-- Closed forms

-- Finite ordinals multiply as natural numbers.
*ⁿ-fin : ∀ (b n : ℕ) → (0 , b) *ⁿ n ≡ (0 , b * n)
*ⁿ-fin b zero = cong (λ k → 0 , k) (sym (Nat.*-zeroʳ b))
*ⁿ-fin b (suc n) =
  trans (cong (λ q → q +ᵒ (0 , b)) (*ⁿ-fin b n))
        (trans (cong (λ k → 0 , k) (Nat.+-comm (b * n) b))
               (cong (λ k → 0 , k) (sym (Nat.*-suc b n))))

-- Absorption: everything except the *last* finite addend is swallowed.
*ⁿ-lead : ∀ (a b n : ℕ) → (suc a , b) *ⁿ suc n ≡ (suc a * suc n , b)
*ⁿ-lead a b zero =
  cong (λ k → k , b) (sym (cong suc (Nat.*-identityʳ a)))
*ⁿ-lead a b (suc n) =
  trans (cong (λ p → p +ᵒ (suc a , b)) (*ⁿ-lead a b n))
        (trans (cong (λ k → k , b) (Nat.+-comm (suc a * suc n) (suc a)))
               (cong (λ k → k , b) (sym (Nat.*-suc (suc a) (suc n)))))

-- omega times a nonzero finite ordinal.
ωᵒ-*ⁿ : ∀ (n : ℕ) → ωᵒ *ⁿ n ≡ (n , 0)
ωᵒ-*ⁿ zero    = refl
ωᵒ-*ⁿ (suc n) =
  trans (*ⁿ-lead 0 0 n)
        (cong (λ k → k , 0) (Nat.*-identityˡ (suc n)))

-- One times a finite ordinal.
1ᵒ-*ⁿ : ∀ (n : ℕ) → 1ᵒ *ⁿ n ≡ (0 , n)
1ᵒ-*ⁿ n = trans (*ⁿ-fin 1 n) (cong (λ k → 0 , k) (Nat.*-identityˡ n))

------------------------------------------------------------------------
-- The fragment is not closed under infinite multiplication

-- `p` lies above every `omega * n`.
AboveAll : Ord<ω² → Set
AboveAll p = ∀ (n : ℕ) → (n , 0) <ω² p

-- No element of the fragment is above every `(n , 0)`: such an element
-- would have to be `omega * omega`, which is not below `omega ^ 2`.
no-ω·ω : ∀ (p : Ord<ω²) → ¬ AboveAll p
no-ω·ω (a , b) above with above (suc a)
... | inj₁ sa<a        = Nat.<-irrefl refl (Nat.<-trans (Nat.n<1+n a) sa<a)
... | inj₂ (sa≡a , _)  = Nat.<-irrefl refl (subst (λ z → a < z) sa≡a (Nat.n<1+n a))
