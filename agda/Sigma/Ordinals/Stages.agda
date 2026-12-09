------------------------------------------------------------------------
-- Sigma.Ordinals.Stages
--
-- Stages of a transfinite computation.
--
--      Stage ::= zero | suc Stage | lim (ℕ → Stage)
--
-- `zero` is the initial stage, `suc` the next stage, and `lim f` the
-- limit of the sequence of stages `f`.  This is a *syntax of stage
-- indices*, not an ordinal notation system: it is deliberately
-- unquotiented, so distinct stage expressions may denote the same
-- ordinal.  That is enough for defining traces (nothing below depends on
-- uniqueness of stage representations), and it keeps the definition
-- first-order and inductive, so that trace relations can be defined by
-- ordinary inductive families instead of transfinite recursion.
--
-- `Finite s` marks the stages reachable from `zero` by successor steps.
-- Every finite stage is `nat n` for a unique `n`; `omega` itself is the
-- limit of the identity sequence and is *not* finite.
--
-- The relation between this syntax and the ordinal order of
-- `Sigma.Ordinals.OmegaSquared` is documented, not formalised: see
-- `docs/mathematical-foundations.md`.
------------------------------------------------------------------------
module Sigma.Ordinals.Stages where

open import Sigma.Prelude

data Stage : Set where
  st-zero : Stage
  st-suc  : Stage → Stage
  st-lim  : (ℕ → Stage) → Stage

-- The n-th finite stage.
nat : ℕ → Stage
nat zero    = st-zero
nat (suc n) = st-suc (nat n)

-- The first limit stage: the limit of the finite stages.
omega : Stage
omega = st-lim nat

data Finite : Stage → Set where
  f-zero : Finite st-zero
  f-suc  : ∀ {s} → Finite s → Finite (st-suc s)

------------------------------------------------------------------------
-- Constructor disjointness and injectivity
--
-- These are what make case analysis on traces possible: a derivation at
-- stage `zero` cannot be mistaken for one at `suc s`.

zero≢suc : ∀ s → ¬ (st-zero ≡ st-suc s)
zero≢suc s ()

zero≢lim : ∀ f → ¬ (st-zero ≡ st-lim f)
zero≢lim f ()

suc≢lim : ∀ s f → ¬ (st-suc s ≡ st-lim f)
suc≢lim s f ()

suc-inj : ∀ {s s'} → st-suc s ≡ st-suc s' → s ≡ s'
suc-inj refl = refl

------------------------------------------------------------------------
-- Finite stages are exactly the naturals

finite-is-nat : ∀ {s} → Finite s → ∃ λ n → s ≡ nat n
finite-is-nat f-zero    = 0 , refl
finite-is-nat (f-suc p) with finite-is-nat p
... | (n , refl) = suc n , refl

-- A finite stage is never a limit stage.
finite-not-lim : ∀ {s} → Finite s → ∀ f → ¬ (s ≡ st-lim f)
finite-not-lim f-zero    f ()
finite-not-lim (f-suc p) f ()
