------------------------------------------------------------------------
-- Sigma.Ordinals.OmegaSquared
--
-- Ordinals below omega^2, as the pair representation
--
--        (a , n)   denotes   omega * a + n
--
-- This is the first fragment of the ordinal universe in which ordinal
-- arithmetic genuinely departs from natural-number arithmetic, and it is
-- small enough that *everything* below is proved:
--
--   * `_<ω²_` is a strict, transitive, trichotomous order      (proved)
--   * `_<ω²_` is well founded                                 (proved)
--     hence it admits no infinite descending sequence          (proved)
--   * ordinal addition is associative with both identities      (proved)
--   * strict order embeddings and the cancellation boundary     (proved)
--   * unique constructive right differences for ordered pairs    (proved)
--   * ordinal addition does NOT commute:  1 + ω = ω ≠ ω + 1    (proved)
--   * `(a , k)` is cofinal below the limit ordinal `(suc a , 0)`(proved)
--
-- What is NOT claimed
-- ===================
-- This fragment stops at omega^2.  There is no Cantor normal form beyond
-- it, no epsilon_0, no multiplication by an infinite ordinal and no
-- exponentiation (multiplication by a *finite* ordinal lives in
-- `Sigma.Ordinals.Multiples`), and no
-- claim that the carrier is closed under suprema of arbitrary sequences
-- (the cofinality result above is the only supremum fact proved).
-- The path to general Cantor normal form is sketched in
-- `docs/mathematical-foundations.md`.
------------------------------------------------------------------------
module Sigma.Ordinals.OmegaSquared where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Induction.WellFounded using (WellFounded; Acc; acc; acc-inverse)
open import Data.Nat.Properties as Nat
open import Data.Nat.Induction using (<-wellFounded)
open import Relation.Binary using (Tri; tri<; tri≈; tri>; StrictTotalOrder)
open import Relation.Binary.Structures using (IsStrictTotalOrder; IsStrictPartialOrder)
open import Relation.Binary.PropositionalEquality as PE using (isEquivalence)

-- Ordinals below omega^2.
Ord<ω² : Set
Ord<ω² = ℕ × ℕ

infix 4 _<ω²_
_<ω²_ : Rel Ord<ω²
(a , m) <ω² (b , n) = a < b ⊎ (a ≡ b × m < n)

------------------------------------------------------------------------
-- Order structure

<ω²-irrefl : ∀ (o : Ord<ω²) → ¬ (o <ω² o)
<ω²-irrefl (a , m) (inj₁ a<a)      = Nat.<-irrefl refl a<a
<ω²-irrefl (a , m) (inj₂ (_ , m<m)) = Nat.<-irrefl refl m<m

<ω²-trans : ∀ {x y z : Ord<ω²} → x <ω² y → y <ω² z → x <ω² z
<ω²-trans (inj₁ x<y) (inj₁ y<z) = inj₁ (Nat.<-trans x<y y<z)
<ω²-trans (inj₁ x<y) (inj₂ (refl , _)) = inj₁ x<y
<ω²-trans (inj₂ (refl , m<n)) (inj₁ y<z) = inj₁ y<z
<ω²-trans (inj₂ (refl , m<n)) (inj₂ (refl , n<k)) = inj₂ (refl , Nat.<-trans m<n n<k)

-- Trichotomy: for any two ordinals below omega^2, exactly one of
-- "less", "equal", "greater" holds (in the `⊎` sense).
<ω²-trichotomous : ∀ (x y : Ord<ω²) → x <ω² y ⊎ x ≡ y ⊎ y <ω² x
<ω²-trichotomous (a , m) (b , n) with Nat.<-cmp a b
... | tri< a<b _ _ = inj₁ (inj₁ a<b)
... | tri> _ _ b<a = inj₂ (inj₂ (inj₁ b<a))
... | tri≈ _ a≡b _ with Nat.<-cmp m n
...   | tri< m<n _ _ = inj₁ (inj₂ (a≡b , m<n))
...   | tri≈ _ m≡n _ = inj₂ (inj₁ (cong₂ _,_ a≡b m≡n))
...   | tri> _ _ n<m = inj₂ (inj₂ (inj₂ (sym a≡b , n<m)))

-- The order is asymmetric (immediate from transitivity + irreflexivity).
<ω²-asym : Asymmetric _<ω²_
<ω²-asym x<y y<x = <ω²-irrefl _ (<ω²-trans x<y y<x)

-- Trichotomy in the shape expected by the standard library (`Tri`).
<ω²-toTri : ∀ {x y : Ord<ω²}
          → x <ω² y ⊎ x ≡ y ⊎ y <ω² x
          → Tri (x <ω² y) (x ≡ y) (y <ω² x)
<ω²-toTri {x} {y} (inj₁ x<y) =
  tri< x<y (λ x≡y → <ω²-irrefl y (subst (λ z → z <ω² y) x≡y x<y)) (<ω²-asym x<y)
<ω²-toTri {x} {y} (inj₂ (inj₁ x≡y)) =
  tri≈ (λ x<y → <ω²-irrefl y (subst (λ z → z <ω² y) x≡y x<y))
       x≡y
       (λ y<x → <ω²-irrefl y (subst (λ z → y <ω² z) x≡y y<x))
<ω²-toTri {x} {y} (inj₂ (inj₂ y<x)) =
  tri> (λ x<y → <ω²-asym y<x x<y)
       (λ x≡y → <ω²-irrefl y (subst (λ z → y <ω² z) x≡y y<x))
       y<x

------------------------------------------------------------------------
-- Packaging the order for the standard library
--
-- `<ω²-strictTotalOrder` is a `StrictTotalOrder` bundle, so the order can be
-- consumed by library code written against that interface (sorting,
-- `Data.AVL`, …) without re-proving anything.

-- `_<ω²_` respects equality on the right ...
<ω²-respʳ : ∀ {x u v : Ord<ω²} → u ≡ v → x <ω² u → x <ω² v
<ω²-respʳ refl p = p

-- ... and on the left.
<ω²-respˡ : ∀ {x y v : Ord<ω²} → x ≡ y → x <ω² v → y <ω² v
<ω²-respˡ refl p = p

<ω²-isStrictTotalOrder : IsStrictTotalOrder _≡_ _<ω²_
<ω²-isStrictTotalOrder = record
  { isStrictPartialOrder = record
      { isEquivalence = isEquivalence
      ; irrefl        = λ { refl → <ω²-irrefl _ }
      ; trans         = <ω²-trans
      ; <-resp-≈      = <ω²-respʳ , <ω²-respˡ
      }
  ; compare = λ x y → <ω²-toTri {x} {y} (<ω²-trichotomous x y)
  }

<ω²-strictTotalOrder : StrictTotalOrder 0ℓ 0ℓ 0ℓ
<ω²-strictTotalOrder = record
  { Carrier            = Ord<ω²
  ; _≈_                = _≡_
  ; _<_                = _<ω²_
  ; isStrictTotalOrder = <ω²-isStrictTotalOrder
  }

------------------------------------------------------------------------
-- Well-foundedness
--
-- Accessible pairs are built by a lexicographic induction: first on the
-- accessibility of the coefficient `a`, then on the accessibility of the
-- constant `n`.  Each recursive call decreases one of the two witnesses.

private
  mutual

    go : ∀ {a n} → Acc _<_ a → Acc _<_ n → Acc _<ω²_ (a , n)
    go accA accN = acc (go′ accA accN)

    -- The recursive calls below decrease one of the two accessibility
    -- witnesses, which is the lexicographic shape Agda's size-change
    -- termination checker accepts (and which the standard library uses for
    -- its own lexicographic well-foundedness proof).
    go′ : ∀ {a n} → Acc _<_ a → Acc _<_ n → ∀ {p} → p <ω² (a , n) → Acc _<ω²_ p
    go′ (acc rsA) accN {b , m} (inj₁ b<a)          = go (rsA b<a) (<-wellFounded m)
    go′ accA (acc rsN) {b , m} (inj₂ (refl , m<n)) = go accA (rsN m<n)

<ω²-wf : WellFounded _<ω²_
<ω²-wf (a , n) = go (<-wellFounded a) (<-wellFounded n)

-- Consequence: no infinite strictly descending sequence below omega^2.
<ω²-no-descent : (f : ℕ → Ord<ω²) → (∀ n → f (suc n) <ω² f n) → ⊥
<ω²-no-descent = wf-no-descent <ω²-wf

------------------------------------------------------------------------
-- Ordinal addition
--
--   (a , m) + (b , n)  =  (a , m + n)          if b = 0
--                      =  (a + b , n)          if b > 0
--
-- The first clause is the finite case; the second is *absorption*: adding
-- a non-zero multiple of omega discards the finite tail of the left
-- summand, because `n + omega*b = omega*b`.

infixl 6 _+ᵒ_
_+ᵒ_ : Ord<ω² → Ord<ω² → Ord<ω²
(a , m) +ᵒ (zero  , n) = (a , m + n)
(a , m) +ᵒ (suc b , n) = (a + suc b , n)

+ᵒ-identityˡ : ∀ (o : Ord<ω²) → (0 , 0) +ᵒ o ≡ o
+ᵒ-identityˡ (zero , n)  = cong (λ k → zero , k) (Nat.+-identityˡ n)
+ᵒ-identityˡ (suc b , n) = refl

+ᵒ-identityʳ : ∀ (o : Ord<ω²) → o +ᵒ (0 , 0) ≡ o
+ᵒ-identityʳ (a , m) = cong (λ k → a , k) (Nat.+-identityʳ m)

-- Ordinal addition is associative.  (It is *not* commutative.)
+ᵒ-assoc : ∀ (x y z : Ord<ω²) → (x +ᵒ y) +ᵒ z ≡ x +ᵒ (y +ᵒ z)
+ᵒ-assoc (a , m) (zero , n) (zero , k) =
  cong (λ t → a , t) (Nat.+-assoc m n k)
+ᵒ-assoc (a , m) (zero , n) (suc c , k) = refl
+ᵒ-assoc (a , m) (suc b , n) (zero , k) = refl
+ᵒ-assoc (a , m) (suc b , n) (suc c , k) =
  cong (λ t → t , k) (Nat.+-assoc a (suc b) (suc c))

------------------------------------------------------------------------
-- Order and cancellation for ordinal addition
--
-- Addition of a fixed ordinal on the left embeds the strict order of
-- the right argument. A fixed finite right summand embeds the order of
-- the left argument too, but an infinite right summand absorbs its
-- finite tail.

+ᵒ-monoʳ-< : ∀ (p : Ord<ω²) {q r : Ord<ω²}
           → q <ω² r → (p +ᵒ q) <ω² (p +ᵒ r)
+ᵒ-monoʳ-< (a , m) {zero , n} {zero , k} (inj₁ ())
+ᵒ-monoʳ-< (a , m) {zero , n} {zero , k} (inj₂ (refl , n<k)) =
  inj₂ (refl , Nat.+-monoʳ-< m n<k)
+ᵒ-monoʳ-< (a , m) {zero , n} {suc c , k} (inj₁ _) =
  inj₁ (Nat.m<m+n a (s≤s z≤n))
+ᵒ-monoʳ-< (a , m) {zero , n} {suc c , k} (inj₂ (() , _))
+ᵒ-monoʳ-< (a , m) {suc b , n} {zero , k} (inj₁ ())
+ᵒ-monoʳ-< (a , m) {suc b , n} {zero , k} (inj₂ (() , _))
+ᵒ-monoʳ-< (a , m) {suc b , n} {suc c , k} (inj₁ b<c) =
  inj₁ (Nat.+-monoʳ-< a b<c)
+ᵒ-monoʳ-< (a , m) {suc b , n} {suc .b , k} (inj₂ (refl , n<k)) =
  inj₂ (refl , n<k)

+ᵒ-reflectʳ-< : ∀ (p : Ord<ω²) {q r : Ord<ω²}
              → (p +ᵒ q) <ω² (p +ᵒ r) → q <ω² r
+ᵒ-reflectʳ-< p {q} {r} ordered with <ω²-trichotomous q r
... | inj₁ q<r        = q<r
... | inj₂ (inj₁ refl) = ⊥-elim (<ω²-irrefl _ ordered)
... | inj₂ (inj₂ r<q) = ⊥-elim (<ω²-asym ordered (+ᵒ-monoʳ-< p r<q))

+ᵒ-cancelˡ : ∀ (p : Ord<ω²) {q r : Ord<ω²}
           → p +ᵒ q ≡ p +ᵒ r → q ≡ r
+ᵒ-cancelˡ p {q} {r} equal with <ω²-trichotomous q r
... | inj₁ q<r        = ⊥-elim (<ω²-irrefl _
                           (<ω²-respʳ (sym equal) (+ᵒ-monoʳ-< p q<r)))
... | inj₂ (inj₁ eq)  = eq
... | inj₂ (inj₂ r<q) = ⊥-elim (<ω²-irrefl _
                           (<ω²-respʳ equal (+ᵒ-monoʳ-< p r<q)))

-- A finite right summand cannot erase the left finite tail.
+ᵒ-monoˡ-fin-< : ∀ (n : ℕ) {p q : Ord<ω²}
               → p <ω² q → (p +ᵒ (0 , n)) <ω² (q +ᵒ (0 , n))
+ᵒ-monoˡ-fin-< n (inj₁ a<b) = inj₁ a<b
+ᵒ-monoˡ-fin-< n (inj₂ (refl , m<k)) =
  inj₂ (refl , Nat.+-monoˡ-< n m<k)

+ᵒ-reflectˡ-fin-< : ∀ (n : ℕ) {p q : Ord<ω²}
                  → (p +ᵒ (0 , n)) <ω² (q +ᵒ (0 , n)) → p <ω² q
+ᵒ-reflectˡ-fin-< n {p} {q} ordered with <ω²-trichotomous p q
... | inj₁ p<q        = p<q
... | inj₂ (inj₁ refl) = ⊥-elim (<ω²-irrefl _ ordered)
... | inj₂ (inj₂ q<p) = ⊥-elim (<ω²-asym ordered (+ᵒ-monoˡ-fin-< n q<p))

+ᵒ-cancelʳ-fin : ∀ (n : ℕ) {p q : Ord<ω²}
               → p +ᵒ (0 , n) ≡ q +ᵒ (0 , n) → p ≡ q
+ᵒ-cancelʳ-fin n {a , m} {b , k} equal =
  cong₂ _,_ (cong proj₁ equal) (Nat.+-cancelʳ-≡ n m k (cong proj₂ equal))

-- With an infinite right summand equality is exactly equality of the
-- left leading coefficients. Neither direction demands equal tails.
+ᵒ-cancelʳ-inf-lead : ∀ (c k : ℕ) {p q : Ord<ω²}
                    → p +ᵒ (suc c , k) ≡ q +ᵒ (suc c , k)
                    → proj₁ p ≡ proj₁ q
+ᵒ-cancelʳ-inf-lead c k {a , m} {b , n} equal =
  Nat.+-cancelʳ-≡ (suc c) a b (cong proj₁ equal)

+ᵒ-absorb-tail : ∀ (c k : ℕ) {p q : Ord<ω²}
               → proj₁ p ≡ proj₁ q
               → p +ᵒ (suc c , k) ≡ q +ᵒ (suc c , k)
+ᵒ-absorb-tail c k {a , m} {.a , n} refl = refl

------------------------------------------------------------------------
-- Constructive right difference
--
-- If p ≤ q, solve p +ᵒ r = q for the unique right summand r. A leading
-- coefficient increase requires a positive leading difference and keeps
-- q's tail; an equal leading coefficient requires only a finite difference.
-- The result carries an equality witness rather than truncating a negative
-- difference to zero. The converse rules out a solution for q < p.

private
  positive-offset : ∀ {a b : ℕ} → a < b → Σ ℕ (λ d → a + suc d ≡ b)
  positive-offset {zero} {suc b} (s≤s z≤n) = b , refl
  positive-offset {suc a} {suc b} (s≤s a<b) with positive-offset a<b
  ... | d , eq = d , cong suc eq

+ᵒ-right-difference : ∀ {p q : Ord<ω²}
                    → p <ω² q ⊎ p ≡ q
                    → Σ Ord<ω² (λ r → p +ᵒ r ≡ q)
+ᵒ-right-difference {a , m} {b , n} (inj₁ (inj₁ a<b))
  with positive-offset a<b
... | d , eq = (suc d , n) , cong (λ k → k , n) eq
+ᵒ-right-difference {a , m} {.a , n} (inj₁ (inj₂ (refl , m<n)))
  with positive-offset m<n
... | d , eq = (0 , suc d) , cong (λ k → a , k) eq
+ᵒ-right-difference {p} (inj₂ refl) = (0 , 0) , +ᵒ-identityʳ p

+ᵒ-right-difference-unique : ∀ {p q r s : Ord<ω²}
                           → p +ᵒ r ≡ q → p +ᵒ s ≡ q → r ≡ s
+ᵒ-right-difference-unique {p} first second =
  +ᵒ-cancelˡ p (trans first (sym second))

+ᵒ-left≤sum : ∀ (p r : Ord<ω²) → p <ω² (p +ᵒ r) ⊎ p ≡ (p +ᵒ r)
+ᵒ-left≤sum (a , m) (zero , zero) = inj₂ (sym (+ᵒ-identityʳ (a , m)))
+ᵒ-left≤sum (a , m) (zero , suc n) =
  inj₁ (inj₂ (refl , Nat.m<m+n m (s≤s z≤n)))
+ᵒ-left≤sum (a , m) (suc b , n) = inj₁ (inj₁ (Nat.m<m+n a (s≤s z≤n)))

+ᵒ-right-difference-order : ∀ {p q r : Ord<ω²}
                          → p +ᵒ r ≡ q → p <ω² q ⊎ p ≡ q
+ᵒ-right-difference-order {p} {q} {r} eq =
  subst (λ t → p <ω² t ⊎ p ≡ t) eq (+ᵒ-left≤sum p r)

------------------------------------------------------------------------
-- The canonical counterexample to commutativity

1ᵒ ωᵒ ωᵒ+1 : Ord<ω²
1ᵒ    = (0 , 1)
ωᵒ    = (1 , 0)
ωᵒ+1  = (1 , 1)

-- 1 + ω = ω
1+ω : 1ᵒ +ᵒ ωᵒ ≡ ωᵒ
1+ω = refl

-- ω + 1 = ω + 1
ω+1 : ωᵒ +ᵒ 1ᵒ ≡ ωᵒ+1
ω+1 = refl

-- and ω + 1 is *not* ω.
ω+1≢ω : ¬ (ωᵒ+1 ≡ ωᵒ)
ω+1≢ω eq = ¬zero≡suc (cong proj₂ (sym eq))
  where
  ¬zero≡suc : ¬ (zero ≡ suc zero)
  ¬zero≡suc ()

-- Therefore ordinal addition is not commutative.
+ᵒ-¬comm : ¬ (∀ (p q : Ord<ω²) → p +ᵒ q ≡ q +ᵒ p)
+ᵒ-¬comm comm = ω+1≢ω (comm ωᵒ 1ᵒ)

------------------------------------------------------------------------
-- A fundamental sequence below each nonzero limit in this fragment:
-- the increasing finite tails (a , k) are strictly below (suc a , 0),
-- and every smaller ordinal is strictly exceeded by one of them.

fs-below : ∀ (a k : ℕ) → (a , k) <ω² (suc a , 0)
fs-below a k = inj₁ (Nat.n<1+n a)

fs-increasing : ∀ (a k : ℕ) → (a , k) <ω² (a , suc k)
fs-increasing a k = inj₂ (refl , Nat.n<1+n k)

fs-cofinal : ∀ {a : ℕ} {p : Ord<ω²}
           → p <ω² (suc a , 0) → Σ ℕ (λ k → p <ω² (a , k))
fs-cofinal {a} {b , n} (inj₁ (s≤s b≤a)) with Nat.<-cmp b a
... | tri< b<a _ _ = 0 , inj₁ b<a
... | tri≈ _ b≡a _ = suc n , inj₂ (b≡a , Nat.n<1+n n)
... | tri> _ _ a<b = ⊥-elim (Nat.≤⇒≯ b≤a a<b)
fs-cofinal (inj₂ (_ , ()))
