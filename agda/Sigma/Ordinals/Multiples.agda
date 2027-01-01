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
-- With a positive leading divisor, finite quotient and bounded ordinal
-- remainder are constructed by accessibility recursion on the dividend.
-- A positive finite divisor divides finite dividends using natural
-- division, but cannot decompose an infinite dividend with a finite
-- quotient. The complete finite-quotient existence test is decidable;
-- both components are unique whenever a decomposition exists.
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
open import Data.Nat.Base using (nonZero)
open import Data.Nat.DivMod as Div using (_/_; _%_)
open import Relation.Binary using (tri<; tri≈; tri>)
open import Induction.WellFounded using (Acc; acc)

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
-- Strict order and finite multipliers

private
  transport-< : ∀ {p q p′ q′ : Ord<ω²}
              → p ≡ p′ → q ≡ q′ → p′ <ω² q′ → p <ω² q
  transport-< refl refl ordered = ordered

-- A positive finite right multiplier preserves the order of the ordinal
-- bases. The leading coefficient scales, and for infinite bases of equal
-- leading coefficient the finite tail survives unchanged.
*ⁿ-monoˡ-< : ∀ {p q : Ord<ω²} (n : ℕ)
          → p <ω² q → (p *ⁿ suc n) <ω² (q *ⁿ suc n)
*ⁿ-monoˡ-< {zero , b} {zero , d} n (inj₁ ())
*ⁿ-monoˡ-< {zero , b} {zero , d} n (inj₂ (refl , b<d))
  = transport-< (*ⁿ-fin b (suc n)) (*ⁿ-fin d (suc n))
                (inj₂ (refl , Nat.*-monoˡ-< (suc n) b<d))
*ⁿ-monoˡ-< {zero , b} {suc c , d} n (inj₁ a<c)
  = transport-< (*ⁿ-fin b (suc n)) (*ⁿ-lead c d n)
                (inj₁ (Nat.*-monoˡ-< (suc n) a<c))
*ⁿ-monoˡ-< {zero , b} {suc c , d} n (inj₂ (() , _))
*ⁿ-monoˡ-< {suc a , b} {zero , d} n (inj₁ ())
*ⁿ-monoˡ-< {suc a , b} {zero , d} n (inj₂ (() , _))
*ⁿ-monoˡ-< {suc a , b} {suc c , d} n (inj₁ a<c)
  = transport-< (*ⁿ-lead a b n) (*ⁿ-lead c d n)
                (inj₁ (Nat.*-monoˡ-< (suc n) a<c))
*ⁿ-monoˡ-< {suc a , b} {suc .a , d} n (inj₂ (refl , b<d))
  = transport-< (*ⁿ-lead a b n) (*ⁿ-lead a d n) (inj₂ (refl , b<d))

-- Strictness in the other direction requires a positive base, but the
-- first index can be zero. The zero base makes every product zero.
*ⁿ-monoʳ-< : ∀ {p : Ord<ω²} {m n : ℕ}
          → 0ᵒ <ω² p → m < n → (p *ⁿ m) <ω² (p *ⁿ n)
*ⁿ-monoʳ-< {zero , b} (inj₁ ())
*ⁿ-monoʳ-< {zero , zero} (inj₂ (refl , ()))
*ⁿ-monoʳ-< {zero , suc b} {m} {n} (inj₂ (refl , _)) m<n
  = transport-< (*ⁿ-fin (suc b) m) (*ⁿ-fin (suc b) n)
                (inj₂ (refl , Nat.*-monoʳ-< (suc b) m<n))
*ⁿ-monoʳ-< {suc a , b} {m} {zero} _ ()
*ⁿ-monoʳ-< {suc a , b} {zero} {suc n} _ m<n
  = transport-< refl (*ⁿ-lead a b n)
                (inj₁ (subst (_< (suc a * suc n)) (Nat.*-zeroʳ (suc a))
                             (Nat.*-monoʳ-< (suc a) m<n)))
*ⁿ-monoʳ-< {suc a , b} {suc m} {suc n} _ m<n
  = transport-< (*ⁿ-lead a b m) (*ⁿ-lead a b n)
                (inj₁ (Nat.*-monoʳ-< (suc a) m<n))

-- Trichotomy and strict monotonicity give reflection: right multiplication
-- by a positive finite ordinal is an order embedding of this fragment.
*ⁿ-reflectˡ-< : ∀ {p q : Ord<ω²} (n : ℕ)
             → (p *ⁿ suc n) <ω² (q *ⁿ suc n) → p <ω² q
*ⁿ-reflectˡ-< {p} {q} n ordered with <ω²-trichotomous p q
... | inj₁ p<q        = p<q
... | inj₂ (inj₁ refl) = ⊥-elim (<ω²-irrefl _ ordered)
... | inj₂ (inj₂ q<p) = ⊥-elim (<ω²-asym ordered (*ⁿ-monoˡ-< n q<p))

-- Likewise a positive base reflects the strict order of the finite indices.
*ⁿ-reflectʳ-< : ∀ {p : Ord<ω²} {m n : ℕ}
             → 0ᵒ <ω² p → (p *ⁿ m) <ω² (p *ⁿ n) → m < n
*ⁿ-reflectʳ-< {p} {m} {n} positive ordered with Nat.<-cmp m n
... | tri< m<n _ _ = m<n
... | tri≈ _ refl _ = ⊥-elim (<ω²-irrefl _ ordered)
... | tri> _ _ n<m  = ⊥-elim (<ω²-asym ordered (*ⁿ-monoʳ-< {p = p} positive n<m))

------------------------------------------------------------------------
-- Finite quotient and ordinal remainder
--
-- An infinite divisor p = (suc a , b) has a positive leading coefficient,
-- so removing a right difference p + r = q strictly decreases q. This
-- gives a terminating division algorithm by well-founded recursion.
-- Its quotient is a natural number, its remainder is below p, and it
-- carries the equation (p *ⁿ n) +ᵒ r = q. No infinite product is needed.

*ⁿ-sucˡ : ∀ (p : Ord<ω²) (n : ℕ) → p +ᵒ (p *ⁿ n) ≡ p *ⁿ suc n
*ⁿ-sucˡ p n =
  trans (cong (_+ᵒ (p *ⁿ n)) (sym (*ⁿ-one p))) (sym (*ⁿ-add p 1 n))

record FiniteDivision (p q : Ord<ω²) : Set where
  constructor division
  field
    quotient  : ℕ
    remainder : Ord<ω²
    bounded   : remainder <ω² p
    equation  : (p *ⁿ quotient) +ᵒ remainder ≡ q

open FiniteDivision public

-- Computational view, omitting only the proof fields.
division-components : ∀ {p q : Ord<ω²} → FiniteDivision p q → ℕ × Ord<ω²
division-components d = quotient d , remainder d

private
  -- Adding an infinite ordinal on the left strictly increases even an
  -- infinite right summand: its leading coefficient increases.
  right<sum-inf : ∀ (a b : ℕ) (r : Ord<ω²) → r <ω² ((suc a , b) +ᵒ r)
  right<sum-inf a b (zero , n) = inj₁ (s≤s z≤n)
  right<sum-inf a b (suc c , n) =
    inj₁ (subst (suc c <_) (Nat.+-comm (suc c) (suc a))
                (Nat.m<m+n (suc c) (s≤s z≤n)))

  divide-inf-go : ∀ (a b : ℕ) (q : Ord<ω²)
                → Acc _<ω²_ q → FiniteDivision (suc a , b) q
  divide-inf-go a b q (acc smaller) with <ω²-trichotomous q (suc a , b)
  ... | inj₁ q<p = division 0 q q<p (+ᵒ-identityˡ q)
  ... | inj₂ (inj₁ q≡p) =
    division 1 0ᵒ (inj₁ (s≤s z≤n))
      (trans (+ᵒ-identityʳ ((suc a , b) *ⁿ 1))
        (trans (*ⁿ-one (suc a , b)) (sym q≡p)))
  ... | inj₂ (inj₂ p<q) with +ᵒ-right-difference (inj₁ p<q)
  ...   | r , eq with divide-inf-go a b r
                      (smaller (<ω²-respʳ eq (right<sum-inf a b r)))
  ...     | division n rem rem<p rem-eq =
    division (suc n) rem rem<p
      (trans (cong (_+ᵒ rem) (sym (*ⁿ-sucˡ (suc a , b) n)))
        (trans (+ᵒ-assoc (suc a , b) ((suc a , b) *ⁿ n) rem)
          (trans (cong ((suc a , b) +ᵒ_) rem-eq) eq)))

*ⁿ-divide-infinite : ∀ (a b : ℕ) (q : Ord<ω²) → FiniteDivision (suc a , b) q
*ⁿ-divide-infinite a b q = divide-inf-go a b q (<ω²-wf q)

-- For two finite ordinals the decomposition is ordinary natural division.
-- Transfer the standard library's Euclidean witnesses through the
-- finite closed form; no second search or termination assumption.
*ⁿ-divide-finite : ∀ (b n : ℕ) → FiniteDivision (0 , suc b) (0 , n)
*ⁿ-divide-finite b n =
  division k (0 , r) (inj₂ (refl , Div.m%n<n n d))
    (trans (cong (_+ᵒ (0 , r)) (*ⁿ-fin d k))
      (cong (λ x → 0 , x)
        (trans (cong (_+ r) (Nat.*-comm d k))
          (trans (Nat.+-comm (k * d) r) (sym (Div.m≡m%n+[m/n]*n n d))))))
  where
  d = suc b
  k = n / d
  r = n % d

private
  ord-<-≤-trans : ∀ {x y z : Ord<ω²}
             → x <ω² y → y <ω² z ⊎ y ≡ z → x <ω² z
  ord-<-≤-trans x<y (inj₁ y<z) = <ω²-trans x<y y<z
  ord-<-≤-trans x<y (inj₂ refl) = x<y

  -- A bounded remainder never reaches the next multiple. Distinct indices
  -- therefore occupy disjoint ordered blocks, for every positive divisor.
  block-order : ∀ {p r s : Ord<ω²} {n m : ℕ}
              → 0ᵒ <ω² p → r <ω² p → n < m
              → ((p *ⁿ n) +ᵒ r) <ω² ((p *ⁿ m) +ᵒ s)
  block-order {p} {r} {s} {n} {m} positive r<p n<m with Nat.<-cmp (suc n) m
  ... | tri< sn<m _ _ =
    ord-<-≤-trans (<ω²-trans (+ᵒ-monoʳ-< (p *ⁿ n) r<p)
                       (*ⁿ-monoʳ-< {p = p} positive sn<m))
              (+ᵒ-left≤sum (p *ⁿ m) s)
  ... | tri≈ _ refl _ =
    ord-<-≤-trans (+ᵒ-monoʳ-< (p *ⁿ n) r<p) (+ᵒ-left≤sum (p *ⁿ suc n) s)
  ... | tri> _ _ m<sn = ⊥-elim (Nat.≤⇒≯ n<m m<sn)

-- Uniqueness does not require the divisor to be infinite: for a positive
-- finite divisor it also holds whenever a finite-quotient solution exists.
*ⁿ-division-unique : ∀ {p q : Ord<ω²}
                   → 0ᵒ <ω² p → (left right : FiniteDivision p q)
                   → quotient left ≡ quotient right × remainder left ≡ remainder right
*ⁿ-division-unique {p} positive (division n r r<p first) (division m s s<p second)
  with Nat.<-cmp n m
... | tri< n<m _ _ = ⊥-elim (<ω²-irrefl _
  (<ω²-respʳ (sym (trans first (sym second)))
    (block-order {p = p} {r = r} {s = s} {n = n} {m = m} positive r<p n<m)))
... | tri≈ _ refl _ = refl , +ᵒ-cancelˡ (p *ⁿ n) (trans first (sym second))
... | tri> _ _ m<n = ⊥-elim (<ω²-irrefl _
  (<ω²-respʳ (trans first (sym second))
    (block-order {p = p} {r = s} {s = r} {n = m} {m = n} positive s<p m<n)))

-- The finite quotient restriction is real: finite multiples of a finite
-- divisor plus a strictly smaller remainder cannot have a positive lead.
*ⁿ-no-fin-div-inf : ∀ (b a n : ℕ) → ¬ FiniteDivision (0 , b) (suc a , n)
*ⁿ-no-fin-div-inf b a n (division k (c , r) (inj₁ ()) eq)
*ⁿ-no-fin-div-inf b a n (division k (zero , r) (inj₂ (refl , r<b)) eq)
  with cong proj₁ (trans (sym (cong (_+ᵒ (0 , r)) (*ⁿ-fin b k))) eq)
... | ()

-- A strict remainder bound is impossible for a zero divisor.
*ⁿ-no-div-zero : ∀ (q : Ord<ω²) → ¬ FiniteDivision 0ᵒ q
*ⁿ-no-div-zero q (division k (a , b) (inj₁ ()) eq)
*ⁿ-no-div-zero q (division k (zero , b) (inj₂ (refl , ())) eq)

------------------------------------------------------------------------
-- Quotients as ordered blocks of consecutive finite multiples

-- The two inequalities follow directly from the proof fields, even
-- without a separately supplied positivity hypothesis.
*ⁿ-division-lower : ∀ {p q : Ord<ω²} (d : FiniteDivision p q)
                  → (p *ⁿ quotient d) <ω² q ⊎ (p *ⁿ quotient d) ≡ q
*ⁿ-division-lower {p} {q} (division n r _ eq) =
  +ᵒ-right-difference-order {p = p *ⁿ n} {q = q} {r = r} eq

*ⁿ-division-upper : ∀ {p q : Ord<ω²} (d : FiniteDivision p q)
                  → q <ω² (p *ⁿ suc (quotient d))
*ⁿ-division-upper {p} (division n r r<p eq) =
  <ω²-respˡ eq (+ᵒ-monoʳ-< (p *ⁿ n) {q = r} {r = p} r<p)

-- Conversely, the lower bound constructs the right difference, and
-- the upper bound reflects through the fixed left summand. The result
-- retains the requested index, not just some existential quotient.
*ⁿ-division-from-bounds : ∀ (p q : Ord<ω²) (n : ℕ)
                       → (p *ⁿ n) <ω² q ⊎ (p *ⁿ n) ≡ q
                       → q <ω² (p *ⁿ suc n)
                       → Σ (FiniteDivision p q) (λ d → quotient d ≡ n)
*ⁿ-division-from-bounds p q n lower upper
  with +ᵒ-right-difference {p = p *ⁿ n} {q = q} lower
... | r , eq = division n r
    (+ᵒ-reflectʳ-< (p *ⁿ n) {q = r} {r = p} (<ω²-respˡ (sym eq) upper))
    eq , refl

-- A witness alone rules out zero as divisor.
*ⁿ-division-positive : ∀ {p q : Ord<ω²} → FiniteDivision p q → 0ᵒ <ω² p
*ⁿ-division-positive {zero , zero} {q} d = ⊥-elim (*ⁿ-no-div-zero q d)
*ⁿ-division-positive {zero , suc b} _ = inj₂ (refl , s≤s z≤n)
*ⁿ-division-positive {suc a , b} _ = inj₁ (s≤s z≤n)

-- Increasing a finite quotient strictly increases the dividend.
*ⁿ-division-index-< : ∀ {p q t : Ord<ω²}
                    → (d : FiniteDivision p q) (e : FiniteDivision p t)
                    → quotient d < quotient e → q <ω² t
*ⁿ-division-index-< {p} d@(division n r r<p eq) (division m s _ eq′) n<m =
  <ω²-respʳ eq′ (<ω²-respˡ eq
    (block-order {p = p} {r = r} {s = s} {n = n} {m = m}
      (*ⁿ-division-positive d) r<p n<m))

-- Ordered dividends cannot have decreasing indices, although a strict
-- increase inside a block need not change the quotient.
*ⁿ-division-mono : ∀ {p q t : Ord<ω²}
                 → (d : FiniteDivision p q) (e : FiniteDivision p t)
                 → q <ω² t ⊎ q ≡ t → quotient d ≤ quotient e
*ⁿ-division-mono d e ordered with Nat.<-cmp (quotient d) (quotient e)
... | tri< n<m _ _ = Nat.<⇒≤ n<m
... | tri≈ _ refl _ = Nat.≤-refl
... | tri> _ _ m<n with ordered
...   | inj₁ q<t = ⊥-elim (<ω²-asym q<t (*ⁿ-division-index-< e d m<n))
...   | inj₂ refl = ⊥-elim (<ω²-irrefl _ (*ⁿ-division-index-< e d m<n))

-- Inside one block, addition by the common multiple embeds remainder
-- order. Both directions also hold when the remainder is infinite.
*ⁿ-division-remainder-< : ∀ {p q t : Ord<ω²}
                        → (d : FiniteDivision p q) (e : FiniteDivision p t)
                        → quotient d ≡ quotient e
                        → remainder d <ω² remainder e → q <ω² t
*ⁿ-division-remainder-< {p} (division n r _ eq) (division .n s _ eq′) refl r<s =
  <ω²-respʳ eq′ (<ω²-respˡ eq (+ᵒ-monoʳ-< (p *ⁿ n) {q = r} {r = s} r<s))

*ⁿ-division-remainder-reflect : ∀ {p q t : Ord<ω²}
                              → (d : FiniteDivision p q) (e : FiniteDivision p t)
                              → quotient d ≡ quotient e
                              → q <ω² t → remainder d <ω² remainder e
*ⁿ-division-remainder-reflect {p} (division n r _ eq) (division .n s _ eq′) refl q<t =
  +ᵒ-reflectʳ-< (p *ⁿ n) {q = r} {r = s}
    (<ω²-respʳ (sym eq′) (<ω²-respˡ (sym eq) q<t))

-- The two components, ordered lexicographically, now characterize
-- strict order of the original dividends. Remainders alone need not
-- be monotone across a boundary (they can reset to zero).
*ⁿ-division-lex-< : ∀ {p q t : Ord<ω²}
                 → (d : FiniteDivision p q) (e : FiniteDivision p t)
                 → (quotient d < quotient e
                    ⊎ (quotient d ≡ quotient e × remainder d <ω² remainder e))
                 → q <ω² t
*ⁿ-division-lex-< d e (inj₁ n<m) = *ⁿ-division-index-< d e n<m
*ⁿ-division-lex-< d e (inj₂ (same , r<s)) = *ⁿ-division-remainder-< d e same r<s

*ⁿ-division-lex-reflect : ∀ {p q t : Ord<ω²}
                       → (d : FiniteDivision p q) (e : FiniteDivision p t)
                       → q <ω² t
                       → quotient d < quotient e
                         ⊎ (quotient d ≡ quotient e × remainder d <ω² remainder e)
*ⁿ-division-lex-reflect d e q<t with Nat.<-cmp (quotient d) (quotient e)
... | tri< n<m _ _ = inj₁ n<m
... | tri≈ _ same _ = inj₂ (same , *ⁿ-division-remainder-reflect d e same q<t)
... | tri> _ _ m<n = ⊥-elim (<ω²-asym q<t (*ⁿ-division-index-< e d m<n))

-- Reconstruction is injective on the components, not on the proof
-- fields of a witness. Equality in either direction uses no extra
-- positivity assumption: a valid witness already entails positivity.
*ⁿ-division-components-equal : ∀ {p q t : Ord<ω²}
                              → (d : FiniteDivision p q) (e : FiniteDivision p t)
                              → quotient d ≡ quotient e × remainder d ≡ remainder e
                              → q ≡ t
*ⁿ-division-components-equal (division n r _ eq) (division .n .r _ eq′)
  (refl , refl) = trans (sym eq) eq′

*ⁿ-division-equal-components : ∀ {p q t : Ord<ω²}
                              → (d : FiniteDivision p q) (e : FiniteDivision p t)
                              → q ≡ t
                              → quotient d ≡ quotient e × remainder d ≡ remainder e
*ⁿ-division-equal-components d e refl =
  *ⁿ-division-unique (*ⁿ-division-positive d) d e

------------------------------------------------------------------------
-- Translation by a multiple on the left preserves the remainder.

*ⁿ-division-shift : ∀ {p q : Ord<ω²} (n : ℕ)
                 → FiniteDivision p q → FiniteDivision p ((p *ⁿ n) +ᵒ q)
*ⁿ-division-shift {p} n (division k r r<p eq) =
  division (n + k) r r<p
    (trans (cong (_+ᵒ r) (*ⁿ-add p n k))
      (trans (+ᵒ-assoc (p *ⁿ n) (p *ⁿ k) r)
             (cong ((p *ⁿ n) +ᵒ_) eq)))

-- The same component law holds for any independently constructed witness
-- of the translated dividend, not only the witness produced above.
*ⁿ-division-shift-components : ∀ {p q : Ord<ω²} (n : ℕ)
                            → (d : FiniteDivision p q)
                            → (e : FiniteDivision p ((p *ⁿ n) +ᵒ q))
                            → (n + quotient d ≡ quotient e)
                              × (remainder d ≡ remainder e)
*ⁿ-division-shift-components n d@(division k r r<p eq) e =
  *ⁿ-division-equal-components (*ⁿ-division-shift n d) e refl

-- Conversely, if the translated quotient is known to split as n + k,
-- cancel its fixed left multiple. The result has exactly index k.
*ⁿ-division-unshift : ∀ {p q : Ord<ω²} (n k : ℕ)
                   → (e : FiniteDivision p ((p *ⁿ n) +ᵒ q))
                   → quotient e ≡ n + k
                   → Σ (FiniteDivision p q)
                       (λ d → quotient d ≡ k × remainder d ≡ remainder e)
*ⁿ-division-unshift {p} {q} n k (division m r r<p eq) same =
  division k r r<p
    (+ᵒ-cancelˡ (p *ⁿ n)
      (trans (sym (+ᵒ-assoc (p *ⁿ n) (p *ⁿ k) r))
        (trans (cong (_+ᵒ r) (sym (*ⁿ-add p n k)))
               (trans (cong (λ i → (p *ⁿ i) +ᵒ r) (sym same)) eq))))
  , (refl , refl)

------------------------------------------------------------------------
-- Appending an arbitrary ordinal: divide the old remainder plus the
-- appended term, then carry its finite quotient into the first index.

*ⁿ-division-append : ∀ {p q : Ord<ω²} (t : Ord<ω²)
                  → (d : FiniteDivision p q)
                  → FiniteDivision p (remainder d +ᵒ t)
                  → FiniteDivision p (q +ᵒ t)
*ⁿ-division-append {p} t (division n r _ eq) (division k s s<p eq′) =
  division (n + k) s s<p
    (trans (cong (_+ᵒ s) (*ⁿ-add p n k))
      (trans (+ᵒ-assoc (p *ⁿ n) (p *ⁿ k) s)
        (trans (cong ((p *ⁿ n) +ᵒ_) eq′)
          (trans (sym (+ᵒ-assoc (p *ⁿ n) r t))
                 (cong (_+ᵒ t) eq)))))

-- Independently obtained witnesses obey the same carry law.
*ⁿ-division-append-components : ∀ {p q : Ord<ω²} (t : Ord<ω²)
                             → (d : FiniteDivision p q)
                             → (e : FiniteDivision p (remainder d +ᵒ t))
                             → (f : FiniteDivision p (q +ᵒ t))
                             → (quotient d + quotient e ≡ quotient f)
                               × (remainder e ≡ remainder f)
*ⁿ-division-append-components t d@(division n r _ eq) e@(division k s _ eq′) f =
  *ⁿ-division-equal-components (*ⁿ-division-append t d e) f refl

-- Conversely, a witness for the whole sum entails a witness for
-- the remainder sum. The quotient cannot decrease under right addition,
-- so truncated subtraction here is an actual finite quotient difference.
*ⁿ-division-unappend : ∀ {p q : Ord<ω²} (t : Ord<ω²)
                    → (d : FiniteDivision p q)
                    → (f : FiniteDivision p (q +ᵒ t))
                    → Σ (FiniteDivision p (remainder d +ᵒ t))
                        (λ e → quotient e ≡ quotient f ∸ quotient d
                             × remainder e ≡ remainder f)
*ⁿ-division-unappend {p} {q} t d@(division n r _ eq) f@(division m s s<p eq′) =
  *ⁿ-division-unshift {p = p} {q = r +ᵒ t} n (m ∸ n)
    (division m s s<p
      (trans eq′ (trans (cong (_+ᵒ t) (sym eq)) (+ᵒ-assoc (p *ⁿ n) r t))))
    (sym (Nat.m+[n∸m]≡n (*ⁿ-division-mono d f (+ᵒ-left≤sum q t))))

-- A refutation for the remainder sum is also a refutation for the whole
-- sum. In particular a finite divisor cannot gain an infinite quotient
-- merely because the dividend was translated from a finite starting point.
*ⁿ-division-append-refute : ∀ {p q : Ord<ω²} (t : Ord<ω²)
                        → (d : FiniteDivision p q)
                        → ¬ FiniteDivision p (remainder d +ᵒ t)
                        → ¬ FiniteDivision p (q +ᵒ t)
*ⁿ-division-append-refute t d impossible f =
  impossible (proj₁ (*ⁿ-division-unappend t d f))

-- Exhaustive constructive decision for the finite-quotient fragment.
-- The failure branches carry refutations, not just a Boolean marker.
*ⁿ-division? : ∀ (p q : Ord<ω²) → Dec (FiniteDivision p q)
*ⁿ-division? (zero , zero) q = no (*ⁿ-no-div-zero q)
*ⁿ-division? (zero , suc b) (zero , n) = yes (*ⁿ-divide-finite b n)
*ⁿ-division? (zero , suc b) (suc a , n) = no (*ⁿ-no-fin-div-inf (suc b) a n)
*ⁿ-division? (suc a , b) q = yes (*ⁿ-divide-infinite a b q)

-- A computational view of the decision (proofs remain available above).
finite-division-components : ∀ (p q : Ord<ω²) → Maybe (ℕ × Ord<ω²)
finite-division-components p q with *ⁿ-division? p q
... | yes d = just (division-components d)
... | no _  = nothing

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
