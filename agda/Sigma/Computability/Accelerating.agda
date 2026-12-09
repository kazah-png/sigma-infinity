------------------------------------------------------------------------
-- Sigma.Computability.Accelerating
--
-- Accelerating ("Zeno") machines.
--
-- An accelerating machine is a classical machine together with a
-- *schedule*: an assignment of an instant to each finite step, strictly
-- increasing and bounded above by a limit instant.  Within the limit, the
-- machine performs the same steps as the classical machine; at the limit
-- there is no next step, only the possibility of observing the limit.
--
-- What is proved
-- ==============
-- * The limit instant is never attained at a finite stage
--   (`limit-not-attained`), so "time ω" is genuinely a limit and not an
--   extra step.
-- * The schedule record is inhabited (`discrete`): non-vacuity of the
--   specification is checked, not assumed.
-- * Halting under acceleration coincides with classical halting
--   (`zeno-halts-is-classical`).
--
-- What is NOT claimed
-- ===================
-- This file does *not* formalise a limits-of-computation device.  It
-- models the schedule and the finite prefix only.  Consequently it makes
-- no claim of hypercomputational power: the last theorem is precisely the
-- statement that, under this semantics, acceleration adds nothing to what
-- the machine computes.  A machine that could act on its own limit
-- configuration is *not* modelled here.
------------------------------------------------------------------------
module Sigma.Computability.Accelerating where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Data.Nat.Properties as Nat

record Schedule : Set₁ where
  field
    Time     : Set
    _≺_      : Rel Time
    ord-trans : ∀ {x y z} → x ≺ y → y ≺ z → x ≺ z
    irrefl   : ∀ t → ¬ (t ≺ t)
    duration : ℕ → Time
    limit    : Time
    mono     : ∀ n → duration n ≺ duration (suc n)
    bounded  : ∀ n → duration n ≺ limit

open Schedule public

-- The limit is not reached by any finite stage.
limit-not-attained : (S : Schedule) → ¬ (∃ λ n → duration S n ≡ limit S)
limit-not-attained S (n , eq) =
  irrefl S (limit S) (subst (λ z → _≺_ S z (limit S)) eq (bounded S n))

------------------------------------------------------------------------
-- A concrete schedule, to show the record is inhabited

data ZenoTime : Set where
  fin    : ℕ → ZenoTime
  beyond : ZenoTime

data _<ᵗ_ : ZenoTime → ZenoTime → Set where
  fin<  : ∀ {a b} → a < b → fin a <ᵗ fin b
  fin<b : ∀ a → fin a <ᵗ beyond

<ᵗ-trans : ∀ {x y z} → x <ᵗ y → y <ᵗ z → x <ᵗ z
<ᵗ-trans (fin< p) (fin< q) = fin< (Nat.<-trans p q)
<ᵗ-trans (fin< _) (fin<b _) = fin<b _
<ᵗ-trans (fin<b _) ()

<ᵗ-irrefl : ∀ t → ¬ (t <ᵗ t)
<ᵗ-irrefl (fin a) (fin< p) = Nat.<-irrefl refl p
<ᵗ-irrefl beyond ()

discrete : Schedule
discrete = record
  { Time     = ZenoTime
  ; _≺_      = _<ᵗ_
  ; ord-trans = <ᵗ-trans
  ; irrefl   = <ᵗ-irrefl
  ; duration = fin
  ; limit    = beyond
  ; mono     = λ n → fin< (Nat.n<1+n n)
  ; bounded  = λ n → fin<b n
  }

------------------------------------------------------------------------
-- Halting under acceleration

infix 3 _↔_
_↔_ : Set → Set → Set
A ↔ B = (A → B) × (B → A)

module Zeno (M : DeterministicSystem) where
  open DeterministicSystem M
  open DS M

  -- The machine halts within the Zeno schedule iff it halts classically:
  -- the observer sees exactly the finite prefix of the classical run.
  ZenoHalts : State → Set
  ZenoHalts c = ∃ λ n → run n c ≡ nothing

  zeno-halts-is-classical : ∀ c → ZenoHalts c ↔ Halts c
  zeno-halts-is-classical c = (λ h → h) , (λ h → h)
