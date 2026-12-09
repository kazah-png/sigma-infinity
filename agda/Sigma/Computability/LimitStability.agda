------------------------------------------------------------------------
-- Sigma.Computability.LimitStability
--
-- What is a limit stage worth when the machine has already stopped?
--
-- The ITTM limit rule is a parameter (`InfiniteTime.ITTM.lim-rule`), so
-- nothing can be said about it without a hypothesis.  The natural
-- hypothesis is *stability*: a rule is stabilising when a sequence that
-- is eventually constant with value `c` is mapped to `c`.
--
-- Under that hypothesis we prove the expected coherence property: if a
-- run stops after `k` steps, then the limit of the sequence of
-- configurations is exactly the final configuration.  In other words, a
-- limit stage does not resurrect a computation that has already halted.
--
-- This is a conditional theorem: the standard liminf rule is *not*
-- formalised (see `docs/limitations.md`), and nothing here claims that it
-- satisfies `Stabilising` — only what follows if it does.
------------------------------------------------------------------------
module Sigma.Computability.LimitStability where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.InfiniteTime
open import Data.Nat.Properties as Nat

module Stability (A : Alphabet) where

  open Alphabet A
  module IT = ITTM A

  -- The sequence of configurations, with a default value used once the
  -- machine has stopped (after that, `run` returns `nothing`).
  seqOf : ∀ (M : IT.Machine) → IT.Config M → IT.Config M → ℕ → IT.Config M
  seqOf M def c j = maybe (λ d → d) def (IT.Run.run M j c)

  record Stabilising (M : IT.Machine) : Set₁ where
    field
      stable : ∀ (seq : ℕ → IT.Config M) (c : IT.Config M) (N : ℕ)
             → (∀ n → N ≤ n → seq n ≡ c)
             → IT.lim-rule M seq ≡ c

  open Stabilising

  -- A run that has stopped stays stopped.
  stopped : ∀ (M : IT.Machine) {d : IT.Config M}
          → IT.step M d ≡ nothing
          → ∀ m → IT.Run.run M (suc m) d ≡ nothing
  stopped M {d} q m =
    trans (cong (maybe (IT.Run.run M m) nothing) q) refl

  -- The sequence agrees with `d` from index `k` on.
  seq-agrees : ∀ (M : IT.Machine) {k : ℕ} {c d : IT.Config M}
             → IT.Run.run M k c ≡ just d → IT.step M d ≡ nothing
             → ∀ m → seqOf M d c (k + m) ≡ d
  seq-agrees M {k} {c} {d} p q = go
    where
    go : ∀ m → seqOf M d c (k + m) ≡ d
    go zero =
      subst (λ i → maybe (λ x → x) d (IT.Run.run M i c) ≡ d)
            (sym (Nat.+-identityʳ k))
            (trans (cong (maybe (λ x → x) d) p) refl)
    go (suc m) =
      trans (cong (maybe (λ x → x) d)
                  (trans (IT.Run.run-add M k (suc m) c)
                         (trans (cong (λ x → maybe (IT.Run.run M (suc m)) nothing x) p)
                                (stopped M {d} q m))))
            refl

  -- Hence: the limit of a stopped computation is its final configuration.
  halting-limit : ∀ (M : IT.Machine) (S : Stabilising M)
                  {k : ℕ} {c d : IT.Config M}
                → IT.Run.run M k c ≡ just d → IT.step M d ≡ nothing
                → IT.lim-rule M (seqOf M d c) ≡ d
  halting-limit M S {k} {c} {d} p q =
    stable S (seqOf M d c) d k (λ n k≤n → goal n k≤n)
    where
    goal : ∀ n → k ≤ n → seqOf M d c n ≡ d
    goal n k≤n =
      subst (λ i → seqOf M d c i ≡ d)
            (Nat.m+[n∸m]≡n {m = k} {n = n} k≤n)
            (seq-agrees M {k = k} {c = c} {d = d} p q (n ∸ k))
