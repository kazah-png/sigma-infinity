------------------------------------------------------------------------
-- Sigma.Computability.Partial
--
-- Partial functions, constructively.
--
-- A partial function is a total function into `Maybe`: `nothing` is
-- divergence (or "undefined"), `just b` is the value `b`.  This is the
-- representation used for machine semantics, where halting with output
-- and being stuck must be distinguishable.
--
-- We prove that Kleisli composition is associative — the algebraic
-- statement that "running one partial computation after another" is
-- associative.  There is no function extensionality: the laws are stated
-- pointwise.
------------------------------------------------------------------------
module Sigma.Computability.Partial where

open import Sigma.Prelude
open import Data.Maybe.Base as Maybe using (_>>=_)

Partial : Set → Set → Set
Partial A B = A → Maybe B

-- Kleisli composition.
infixr 9 _∘?_

_∘?_ : ∀ {A B C : Set} → Partial B C → Partial A B → Partial A C
(f ∘? g) a = g a Maybe.>>= f

-- Definedness.
Defined : ∀ {A B : Set} → Partial A B → Pred A
Defined f a = ∃ λ b → f a ≡ just b

-- A partial function is total on `a` when it returns a value.
total-on : ∀ {A B : Set} (f : Partial A B) → (a : A) → Defined f a ⊎ ¬ Defined f a
total-on f a with f a
... | just b = inj₁ (b , refl)
... | nothing = inj₂ (λ { (b , ()) })

-- Composition is associative, pointwise.
∘?-assoc : ∀ {A B C D : Set}
           (f : Partial C D) (g : Partial B C) (h : Partial A B) (a : A)
         → ((f ∘? g) ∘? h) a ≡ (f ∘? (g ∘? h)) a
∘?-assoc f g h a with h a
... | nothing = refl
... | just b with g b
...   | nothing = refl
...   | just c = refl

-- Identity of composition.
∘?-identityˡ : ∀ {A B : Set} (f : Partial A B) (a : A)
             → (f ∘? just) a ≡ f a
∘?-identityˡ f a with f a
... | nothing = refl
... | just b = refl

∘?-identityʳ : ∀ {A B : Set} (f : Partial A B) (a : A)
             → ((λ b → just b) ∘? f) a ≡ f a
∘?-identityʳ f a with f a
... | nothing = refl
... | just b = refl
