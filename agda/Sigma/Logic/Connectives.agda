------------------------------------------------------------------------
-- Sigma.Logic.Connectives
--
-- Decidability plumbing and small propositional helpers used by the
-- machine formalisations.
--
-- The laboratory is developed in *constructive* type theory (Agda without
-- postulates).  In particular the law of excluded middle is NOT assumed:
-- `Dec P` is the constructive stand-in for "P is decidable", and every
-- result that would need LEM is stated as conditional on a `Dec` proof.
------------------------------------------------------------------------
module Sigma.Logic.Connectives where

open import Sigma.Prelude

------------------------------------------------------------------------
-- Decidability

-- Negation of a decidable predicate is decidable.
¬? : ∀ {A : Set} {P : Pred A} → (∀ x → Dec (P x)) → ∀ x → Dec (¬ (P x))
¬? d x with d x
... | yes p  = no (λ ¬p → ¬p p)
... | no ¬p  = yes ¬p

-- Conjunction of pointwise decidable predicates.
_∧?_ : ∀ {A : Set} {P Q : Pred A}
     → (∀ x → Dec (P x)) → (∀ x → Dec (Q x)) → ∀ x → Dec (P x × Q x)
(P? ∧? Q?) x with P? x | Q? x
... | yes p | yes q = yes (p , q)
... | yes _ | no ¬q = no (λ { (_ , q) → ¬q q })
... | no ¬p | _     = no (λ { (p , _) → ¬p p })

-- Disjunction of pointwise decidable predicates.
_∨?_ : ∀ {A : Set} {P Q : Pred A}
     → (∀ x → Dec (P x)) → (∀ x → Dec (Q x)) → ∀ x → Dec (P x ⊎ Q x)
(P? ∨? Q?) x with P? x | Q? x
... | yes p  | _      = yes (inj₁ p)
... | no ¬p  | yes q  = yes (inj₂ q)
... | no ¬p  | no ¬q  = no λ { (inj₁ p) → ¬p p ; (inj₂ q) → ¬q q }

-- Function decidability: a decidable domain and a decidable pointwise
-- codomain decide the corresponding function space.
_→?_ : ∀ {A B : Set} → Dec A → (A → Dec B) → Dec (A → B)
yes a →? f with f a
... | yes b = yes (λ _ → b)
... | no ¬b = no (λ g → ¬b (g a))
no ¬a →? _ = yes (λ a → ⊥-elim (¬a a))

-- A predicate that is decidable pointwise is decidable at every point.
decPred : ∀ {A : Set} → (P : Pred A) → (∀ x → Dec (P x)) → ∀ x → P x ⊎ ¬ (P x)
decPred P d x = decToSum (d x)

------------------------------------------------------------------------
-- Double negation

-- Triple negation elimination is constructive; it is the shape of the
-- "not-not-halting" arguments used for the diverging machine examples.
¬¬¬-elim : ∀ {A : Set} → ¬ ¬ ¬ A → ¬ A
¬¬¬-elim nnn a = nnn (λ na → na a)

-- `P ⊎ ¬ P` is never refutable, even constructively.
excluded-middle-¬¬ : ∀ {A : Set} → ¬ ¬ (A ⊎ ¬ A)
excluded-middle-¬¬ f = f (inj₂ (λ a → f (inj₁ a)))

-- Stable propositions are closed under `¬ ¬`.  This is a *definition* of
-- stability, recorded so that later modules can state honestly which
-- statements they need stability for.
Stable : Set → Set
Stable A = ¬ ¬ A → A

-- Decidable propositions are stable.
dec-stable : ∀ {A : Set} → Dec A → Stable A
dec-stable (yes p) _ = p
dec-stable (no ¬p) f = ⊥-elim (f ¬p)
