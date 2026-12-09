------------------------------------------------------------------------
-- Sigma.Logic.Relations
--
-- Relation vocabulary plus the well-foundedness facts the laboratory
-- actually uses:
--
--   * a well-founded order is irreflexive            (`wf-irrefl`);
--   * a well-founded order admits no infinite
--     descending sequence                            (`wf-no-descent`).
--
-- `wf-no-descent` is the engine behind every *unconditional*
-- non-termination proof in this repository: a machine whose configurations
-- strictly descend in a well-founded order can never halt, because halting
-- would exhibit a descending sequence out of its terminal configuration.
--
-- Everything here is constructive: no excluded middle, no postulates.
------------------------------------------------------------------------
module Sigma.Logic.Relations where

open import Sigma.Prelude
open import Induction.WellFounded as WF
  using (WellFounded; Acc; acc; acc-inverse)
open import Relation.Binary.Construct.Closure.ReflexiveTransitive as RT
  using (Star; ε; _◅_; _◅◅_)

open import Relation.Binary.Definitions public
  using (Reflexive; Irreflexive; Symmetric; Asymmetric; Transitive
        ; Antisymmetric; Total; Trichotomous; Connex)
open import Induction.WellFounded public using (WellFounded; Acc; acc)

------------------------------------------------------------------------
-- Basic consequences of well-foundedness

module _ {A : Set} {_≺_ : Rel A} where

  -- A well-founded relation is irreflexive.
  wf-irreflexive : WellFounded _≺_ → ∀ x → ¬ (x ≺ x)
  wf-irreflexive wf = go ∘ wf
    where
    go : ∀ {x} → Acc _≺_ x → ¬ (x ≺ x)
    go (acc rs) x≺x = go (rs x≺x) x≺x

  -- ... phrased with an explicit equality.
  wf-irrefl : WellFounded _≺_ → Irreflexive _≡_ _≺_
  wf-irrefl wf {x} {y} x≡y =
    subst (λ z → ¬ (x ≺ z)) x≡y (wf-irreflexive wf x)

  -- Well-founded relations admit no infinite descending sequence.
  wf-no-descent : WellFounded _≺_
                → (f : ℕ → A) → (∀ n → f (suc n) ≺ f n) → ⊥
  wf-no-descent wf f step = go (wf (f 0)) 0 refl
    where
    go : ∀ {x} → Acc _≺_ x → (n : ℕ) → f n ≡ x → ⊥
    go (acc rs) n eq =
      go (rs (subst (λ y → f (suc n) ≺ y) eq (step n))) (suc n) refl

------------------------------------------------------------------------
-- Closed relations

-- Reflexive-transitive closure as a *relation transformer*.  Machines use
-- it as `Closure step`, and are free to bind it to a nicer infix name.
Closure : ∀ {A : Set} → Rel A → Rel A
Closure = Star

-- Transitivity of the closure, in the "append" form.
⟶*-trans : ∀ {A : Set} {R : Rel A} → Transitive (Closure R)
⟶*-trans = _◅◅_

-- A single step embeds into the closure.
⟶*-step : ∀ {A : Set} {R : Rel A} {x y : A} → R x y → Closure R x y
⟶*-step r = r ◅ ε

------------------------------------------------------------------------
-- Determinism

-- A relation is deterministic (single-valued) when a state has at most one
-- successor.
Deterministic : ∀ {A : Set} → Rel A → Set
Deterministic R = ∀ {x y z} → R x y → R x z → y ≡ z

-- Deterministic relations have unique successors, phrased for `Maybe`-valued
-- step functions.
det-unique : ∀ {A : Set} {f : A → Maybe A} {x y z : A}
           → f x ≡ just y → f x ≡ just z → y ≡ z
det-unique p q = just-injective (trans (sym p) q)
  where
  just-injective : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-injective refl = refl
