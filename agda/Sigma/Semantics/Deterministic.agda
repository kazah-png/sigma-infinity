------------------------------------------------------------------------
-- Sigma.Semantics.Deterministic
--
-- Systems whose transition is a *function* into `Maybe`:
--
--      step : State -> Maybe State
--
-- `nothing` means "no further transition", i.e. halting.
--
-- Two views of such a system are provided and kept consistent:
--
--   * the executable one-shot iterator `run n c`, a total function that
--     performs at most `n` steps and is the only thing that ever runs on
--     a real machine;
--   * the relational one `c ⟶* d`, on which the theorems are stated.
--
-- `run-sound` is the bridge.  Nothing in this file ever claims that `run`
-- performs infinitely many steps: bounded execution and unbounded
-- statements are kept strictly apart.
------------------------------------------------------------------------
module Sigma.Semantics.Deterministic where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Sigma.Semantics.Core
import Relation.Binary.Construct.Closure.ReflexiveTransitive as RT

record DeterministicSystem : Set₁ where
  field
    State : Set
    step  : State → Maybe State

module DS (M : DeterministicSystem) where
  open DeterministicSystem M

  -- The step relation induced by the function.
  _⟶_ : Rel State
  c ⟶ d = step c ≡ just d

  TS : TransitionSystem
  TS = record { State = State ; _⟶_ = _⟶_ }

  open TS TS public using (_⟶*_; ↦*; *-trans; Terminal; Det; det-terminal
                          ; terminal-only)

  ----------------------------------------------------------------------
  -- The iterator

  -- Written with `maybe` rather than a `with` clause so that `step c`
  -- remains a visible subterm; that makes the rewriting lemmas below
  -- direct.
  run : ℕ → State → Maybe State
  run zero    c = just c
  run (suc n) c = maybe (λ c' → run n c') nothing (step c)

  nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  nothing≢just ()

  -- The first step performed by a successful run, exposed as data.
  run-step : ∀ (n : ℕ) {c d : State}
           → run (suc n) c ≡ just d
           → ∃ λ c' → (step c ≡ just c') × (run n c' ≡ just d)
  run-step n {c} eq with step c
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just c' = c' , refl , eq

  -- Executing n steps follows a derivation of length n.
  run-sound : ∀ (n : ℕ) {c d : State} → run n c ≡ just d → c ⟶* d
  run-sound zero    refl = RT.ε
  run-sound (suc n) {c} {d} eq with run-step n eq
  ... | (c' , s , r) = s RT.◅ run-sound n r

  ----------------------------------------------------------------------
  -- Halting and divergence
  --
  -- `Halts c` says: some finite number of steps reaches a state with no
  -- transition.  `Diverges c` says: every finite number of steps reaches
  -- a state that still has a transition.  Both are statements about the
  -- mathematical behaviour; neither is a claim about wall-clock time.

  Halts : State → Set
  Halts c = ∃ λ n → run n c ≡ nothing

  Diverges : State → Set
  Diverges c = ∀ n → ∃ λ c' → run n c ≡ just c'

  -- Halting excludes divergence.
  halts-¬diverges : ∀ {c : State} → Halts c → ¬ Diverges c
  halts-¬diverges (n , h) div with div n
  ... | (c' , eq) = nothing≢just (trans (sym h) eq)

  -- Once halted, still halted: bounded halting is monotone in the bound.
  halt-mono : ∀ (n : ℕ) {c : State} → run n c ≡ nothing → run (suc n) c ≡ nothing
  halt-mono zero    ()
  halt-mono (suc n) {c} h with step c
  ... | nothing = refl
  ... | just c' = halt-mono n h

  -- Iterated monotonicity: halting within `n` steps implies halting
  -- within any larger bound.
  halt-mono⁺ : ∀ (k n : ℕ) {c : State} → run n c ≡ nothing → run (k + n) c ≡ nothing
  halt-mono⁺ zero    n h = h
  halt-mono⁺ (suc k) n h = halt-mono (k + n) (halt-mono⁺ k n h)

  -- Extending a successful run by one more step.
  run-suc : ∀ (n : ℕ) {c d d'}
          → run n c ≡ just d → step d ≡ just d' → run (suc n) c ≡ just d'
  run-suc zero    {c} refl h = cong (maybe (run 0) nothing) h
  run-suc (suc m) {c} {d} eq h with step c
  ... | nothing = ⊥-elim (nothing≢just eq)
  ... | just c' = run-suc m eq h

  -- Running `n + k` steps is running `n` steps and then `k` more.
  -- This is what lets a bounded-run result be reused at a larger bound.
  run-add : ∀ (n k : ℕ) (c : State)
          → run (n + k) c ≡ maybe (run k) nothing (run n c)
  run-add zero    k c = refl
  run-add (suc n) k c with step c
  ... | nothing = refl
  ... | just c' = run-add n k c'

  -- `run` is a function: two results for the same bound agree.
  run-unique : ∀ (n : ℕ) {c d e : State} → run n c ≡ just d → run n c ≡ just e → d ≡ e
  run-unique n {c} p q = det-unique {f = run n} {x = c} p q
