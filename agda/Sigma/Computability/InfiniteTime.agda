------------------------------------------------------------------------
-- Sigma.Computability.InfiniteTime
--
-- Infinite-time Turing machines (ITTMs), as a *specification*.
--
-- What is formalised
-- ==================
-- * The machine: finite control, halting test, and a finite transition
--   function `δ`, i.e. exactly the classical machine with the clock
--   removed.
-- * The trace relation
--
--       TraceFrom c : Stage → Config → Set
--
--   with three constructors: the initial configuration at stage `zero`,
--   one finite step at successor stages, and a limit configuration at
--   limit stages computed by the machine's limit rule.
-- * The bridge to executable semantics: the finite part of a trace is
--   exactly the bounded run (`trace-finite-is-run`), and therefore the
--   trace is unique at finite stages (`trace-finite-unique`).  In
--   particular, no cell can be "recomputed" at a finite stage: nothing in
--   the transfinite semantics contradicts the classical run.
--
-- The limit rule
-- ==============
-- The conventional ITTM limit rule (Hamkins & Lewis 2000) is:
--
--   * a tape cell keeps the value it had from some stage on, if it
--     eventually stabilises, and becomes blank otherwise;
--   * the head position is the `liminf` of the head positions, i.e. the
--     least position visited cofinitely often, and 0 if there is none;
--   * the state is the `liminf` of the states (with an arbitrary linear
--     order on the finite control), and a distinguished limit state if
--     there is none.
--
-- This repository does *not* formalise that rule: taking a `liminf`
-- needs an order on symbols and on control states that the abstract
-- alphabet does not provide.  Instead the rule is a *parameter* of the
-- model (`lim-rule`).  Every theorem below is therefore conditional on
-- the parameter and says nothing about the standard rule beyond the fact
-- that it must be a function.  `docs/limitations.md` records this as an
-- explicit open obligation.
--
-- What is NOT claimed
-- ===================
-- * No ITTM is executed here, and no infinite run is claimed to be
--   physically realisable.
-- * No super-Turing computational power is claimed.  Any statement about
--   power would need the limit rule, hence is out of scope.
------------------------------------------------------------------------
module Sigma.Computability.InfiniteTime where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Ordinals.Stages

module ITTM (A : Alphabet) where

  open Alphabet A

  record Machine : Set₁ where
    field
      Q          : Set
      _≟Q_       : DecEq Q
      q-halt     : Q
      halt?      : Q → Bool
      halt?-halt : halt? q-halt ≡ true
      δ          : Q → Symbol → Maybe (Q × Symbol × Dir)
      -- The limit rule is an explicit parameter of the model.
      lim-rule   : (ℕ → Q × Tape Symbol) → (Q × Tape Symbol)

  open Machine public

  Config : Machine → Set
  Config M = Q M × Tape Symbol

  -- The transition function, identical to the classical one.
  step : (M : Machine) → Config M → Maybe (Config M)
  step M (q , t) with halt? M q
  ... | true  = nothing
  ... | false with δ M q (focus t)
  ...   | nothing            = nothing
  ...   | just (q' , s , d)  = just (q' , move blank d (write blank s t))

  Sys : Machine → DeterministicSystem
  Sys M = record { State = Config M ; step = step M }

  module Run (M : Machine) where
    open DS (Sys M) public

  ----------------------------------------------------------------------
  -- Traces

  data TraceFrom (M : Machine) (c : Config M)
         : Stage → Config M → Set where

    trace-here : TraceFrom M c st-zero c

    trace-step : ∀ {s d d'}
               → TraceFrom M c s d
               → step M d ≡ just d'
               → TraceFrom M c (st-suc s) d'

    -- At a limit stage the configuration is what the machine's limit rule
    -- makes of the sequence of configurations at the stages below.
    trace-limit : ∀ (f : ℕ → Stage) (seq : ℕ → Config M)
                → (∀ n → TraceFrom M c (f n) (seq n))
                → TraceFrom M c (st-lim f) (lim-rule M seq)

  module TraceLemmas (M : Machine) where
    open Run M using (run; run-unique; run-suc)

    -- Inversion for successor stages: a trace at `st-suc s` is a trace at
    -- `s` followed by one finite step.
    step-inv : ∀ {c s d'}
             → TraceFrom M c (st-suc s) d'
             → ∃ λ d → TraceFrom M c s d × (step M d ≡ just d')
    step-inv (trace-step p q) = _ , p , q

    -- The finite part of a trace is the bounded run.
    trace-finite-is-run : ∀ (n : ℕ) {c d}
                        → TraceFrom M c (nat n) d
                        → run n c ≡ just d
    trace-finite-is-run zero    trace-here = refl
    trace-finite-is-run (suc n) (trace-step p q) =
      run-suc n (trace-finite-is-run n p) q

    -- Consequently a trace has at most one configuration at a finite stage.
    trace-finite-unique : ∀ (n : ℕ) {c d₁ d₂}
                        → TraceFrom M c (nat n) d₁
                        → TraceFrom M c (nat n) d₂
                        → d₁ ≡ d₂
    trace-finite-unique n p q =
      run-unique n (trace-finite-is-run n p) (trace-finite-is-run n q)

    just≢nothing : ∀ {a : Config M} → just a ≡ nothing → ⊥
    just≢nothing ()

    -- At a finite stage, a halting configuration has no successor in the
    -- trace.  (The general statement for arbitrary limit-valued stages
    -- would need uniqueness of traces at limit stages, which in turn needs
    -- the limit rule; it is not claimed here.)
    halted-finite-stop : ∀ (n : ℕ) {c d d'}
                       → TraceFrom M c (nat n) d
                       → step M d ≡ nothing
                       → ¬ (TraceFrom M c (nat (suc n)) d')
    halted-finite-stop n p h q with step-inv q
    ... | (d₁ , p₁ , q₁) =
      just≢nothing
        (trans (sym (trans (cong (λ x → step M x) (trace-finite-unique n p p₁)) q₁)) h)
