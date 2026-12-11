------------------------------------------------------------------------
-- Sigma.Prelude
--
-- A small, curated prelude for the Sigma Infinity laboratory.
--
-- Design notes:
--   * We re-export *only* the fragments of the Agda standard library that
--     the formalisation actually uses.  Re-exporting whole modules tends to
--     introduce name clashes and hides the dependency surface.
--   * Nothing in this file introduces axioms, postulates or unsafe features.
------------------------------------------------------------------------
module Sigma.Prelude where

open import Level public using (Level; _⊔_; 0ℓ) renaming (suc to lsuc)
open import Function public using (id; _∘_; const; flip; case_of_; _$_)
open import Data.Nat public using (ℕ; zero; suc; pred; _+_; _*_; _∸_; _≤_; _<_; z≤n; s≤s)
open import Data.Bool public using (Bool; true; false; not; if_then_else_)
open import Data.Maybe public using (Maybe; just; nothing; maybe)
open import Data.List public using (List; []; _∷_; _++_; length; map; replicate; foldr)
open import Data.Product public using (Σ; _×_; _,_; proj₁; proj₂; ∃; ∃-syntax)
open import Data.Sum public using (_⊎_; inj₁; inj₂)
open import Data.Empty public using (⊥; ⊥-elim)
open import Data.Unit public using (⊤; tt)
open import Relation.Binary.PropositionalEquality public
  using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst; subst₂; module ≡-Reasoning)
open import Relation.Nullary public using (Dec; yes; no; ¬_)

------------------------------------------------------------------------
-- Project-wide abbreviations

-- A decidable equality on a type.
DecEq : Set → Set
DecEq A = (x y : A) → Dec (x ≡ y)

-- A binary relation on a type.
Rel : Set → Set₁
Rel A = A → A → Set

-- A predicate on a type.
Pred : Set → Set₁
Pred A = A → Set

------------------------------------------------------------------------
-- Small general-purpose lemmas used across the laboratory

-- `Dec` eliminated into a sum.
decToSum : ∀ {A : Set} → Dec A → A ⊎ ¬ A
decToSum (yes p) = inj₁ p
decToSum (no ¬p) = inj₂ ¬p

-- Negation is contravariant.
contrapositive : ∀ {A B : Set} → (A → B) → ¬ B → ¬ A
contrapositive f ¬b a = ¬b (f a)

-- Triple negation collapses (constructively valid).
¬¬¬→¬ : ∀ {A : Set} → ¬ ¬ ¬ A → ¬ A
¬¬¬→¬ nnn a = nnn (λ na → na a)

-- `Maybe` is functorial; we keep the name explicit to avoid importing
-- `Data.Maybe.Base` wholesale.
mapMaybe : ∀ {A B : Set} → (A → B) → Maybe A → Maybe B
mapMaybe f (just a) = just (f a)
mapMaybe f nothing  = nothing

-- Shifting one element of a run of copies: the list identity behind the
-- inductions over `replicate` in the worked examples.
replicate-shift : ∀ {A : Set} (x : A) (m : ℕ) (l : List A)
                → replicate (suc m) x ++ (x ∷ l) ≡ replicate (suc (suc m)) x ++ l
replicate-shift x zero    l = refl
replicate-shift x (suc m) l = cong (x ∷_) (replicate-shift x m l)

-- Two-element decision helper used by machine definitions.
decide : ∀ {A : Set} → Dec A → Bool
decide (yes _) = true
decide (no _)  = false
