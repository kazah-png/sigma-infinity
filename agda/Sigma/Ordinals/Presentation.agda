------------------------------------------------------------------------
-- Sigma.Ordinals.Presentation
--
-- Ordinal *presentations*: a carrier set equipped with a strictly
-- increasing, transitive, well-founded order, a least element, and the
-- immediate-successor operation.
--
-- Conceptual honesty
-- ==================
-- An `OrdinalPresentation` is a *presentation of an ordinal*, i.e. a
-- well-order: the ordinal it denotes is the order type of `Carrier`.
-- It is deliberately NOT a set-theoretic von Neumann ordinal, and it is
-- NOT an ordinal notation system.  The distinction matters:
--
--   * a notation system (e.g. Cantor normal form) is a syntactic object
--     together with a translation to an order type;
--   * a presentation is already an order type (up to isomorphism).
--
-- What is proved here is only what the record asks for.  A presentation
-- claims: a least element, a partial immediate successor (which may be
-- absent, e.g. at the top of a finite ordinal), transitivity, and
-- well-foundedness.  No claim is made that the carrier is closed under
-- suprema, that it is a set, or that it supports ordinal arithmetic: those
-- live in the modules that supply them (`Sigma.Ordinals.Finite`,
-- `Sigma.Ordinals.OmegaSquared`).
--
-- The `Maybe`-valued successor is not a technicality: finite ordinals are
-- not successor-closed (the largest element of `Fin (suc n)` has no
-- successor inside the carrier), so a total successor function would
-- exclude them.
------------------------------------------------------------------------
module Sigma.Ordinals.Presentation where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Induction.WellFounded using (WellFounded; Acc; acc)

record OrdinalPresentation : Set₁ where
  field
    Carrier : Set
    _<ᵒ_ : Rel Carrier

    -- Order structure
    ord-trans : Transitive _<ᵒ_
    wf : WellFounded _<ᵒ_

    -- Least element
    ord-zero : Carrier
    zero-min : ∀ o → ¬ (o <ᵒ ord-zero)

    -- Immediate successor, when it exists
    succ : Carrier → Maybe Carrier
    succ-above : ∀ {o s} → succ o ≡ just s → o <ᵒ s
    -- ... and it really is *immediate*: nothing lies strictly between.
    succ-least : ∀ {o s t} → succ o ≡ just s → o <ᵒ t → ¬ (t <ᵒ s)

------------------------------------------------------------------------
-- Derived order vocabulary

module OrdinalOrder (P : OrdinalPresentation) where
  open OrdinalPresentation P

  -- Non-strict order derived from the strict one.
  infix 4 _≤ᵒ_
  _≤ᵒ_ : Rel Carrier
  x ≤ᵒ y = x ≡ y ⊎ x <ᵒ y

  <⇒≤ᵒ : ∀ {x y} → x <ᵒ y → x ≤ᵒ y
  <⇒≤ᵒ = inj₂

  ≤ᵒ-refl : ∀ {x} → x ≤ᵒ x
  ≤ᵒ-refl = inj₁ refl

  ≤ᵒ-trans : Transitive _≤ᵒ_
  ≤ᵒ-trans (inj₁ refl) q with q
  ... | inj₁ eq  = inj₁ eq
  ... | inj₂ q'  = inj₂ q'
  ≤ᵒ-trans (inj₂ p) (inj₁ refl) = inj₂ p
  ≤ᵒ-trans (inj₂ p) (inj₂ q) = inj₂ (ord-trans p q)

  -- Ordinal orders are antisymmetric on the nose, because they are strict
  -- orders: `x < y` and `y < x` are incompatible.
  <ᵒ-asym : Asymmetric _<ᵒ_
  <ᵒ-asym x<y y<x = wf-irreflexive wf _ (ord-trans x<y y<x)

  -- Every element has at most one immediate successor.
  succ-unique : ∀ {o s s'} → succ o ≡ just s → succ o ≡ just s' → s ≡ s'
  succ-unique p q = just-injective (trans (sym p) q)
    where
    just-injective : ∀ {a b : Carrier} → just a ≡ just b → a ≡ b
    just-injective refl = refl

  -- Nothing is below the least element.
  below-zero : ∀ {o} → ¬ (o <ᵒ ord-zero)
  below-zero = zero-min _

  -- Consequently, being `≤ᵒ` zero forces equality.  Note that the
  -- converse inclusion ("zero is below everything") is NOT derivable:
  -- it is exactly order-totality, which this record chooses not to assume.
  ≤ᵒ-zero : ∀ {o} → o ≤ᵒ ord-zero → o ≡ ord-zero
  ≤ᵒ-zero (inj₁ eq) = eq
  ≤ᵒ-zero (inj₂ o<0) = ⊥-elim (zero-min _ o<0)
