------------------------------------------------------------------------
-- Sigma.Complexity.RunSpace
--
-- Space used by an actual run, not by an abstract sequence.
--
-- `Sigma.Complexity.Resources` bounds the footprint of any tape evolution
-- that grows by at most one cell per step.  Here that hypothesis is
-- discharged for classical machines: every step grows the visited region by
-- at most one cell, so a run of `n` steps visits at most `space c + n`
-- cells.  This is the bound now applied to `Run.run` itself.
------------------------------------------------------------------------
module Sigma.Complexity.RunSpace where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
import Sigma.Complexity.Resources as Res
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Data.Nat.Properties as Nat
import Sigma.Machines.Classical as C
import Sigma.Complexity.Time as TimeMod

module ForMachine (A : Alphabet) where

  open Alphabet A
  module K = C.Classical A
  open K

  space : Tape Symbol → ℕ
  space = Res.space blank

  -- A move in any direction costs at most one cell.
  space-move : ∀ (d : Dir) (t : Tape Symbol)
             → space (move blank d t) ≤ suc (space t)
  space-move L = Res.space-moveL blank
  space-move R = Res.space-moveR blank
  space-move N t = Nat.m≤n⇒m≤1+n Nat.≤-refl

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  nothing-not-just : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
  nothing-not-just ()

  -- One machine step grows the footprint by at most one cell.
  step-space : ∀ (M : TM) {c c' : Config M}
             → step M c ≡ just c'
             → space (proj₂ c') ≤ suc (space (proj₂ c))
  step-space M {c = q , t} {c' = q' , t'} h with halt? M q
  ... | true = ⊥-elim (nothing-not-just h)
  ... | false with δ M q (focus t) in eqd
  ...   | nothing = ⊥-elim (nothing-not-just h)
  ...   | just (r , s , d) with just-inj h
  ...     | refl =
            subst (λ n → space (move blank d (write blank s t)) ≤ suc n)
                  (Res.space-write blank s t)
                  (space-move d (write blank s t))

  --------------------------------------------------------------------
  -- A run of n steps visits at most `space c + n` cells

  -- `suc a + n` computes to `suc (a + n)` but `a + suc n` does not:
  -- the two are equal only propositionally, so `≤-trans` cannot chain
  -- them directly and the goal has to be rewritten instead.
  step-arith : ∀ (a n : ℕ) → suc a + n ≡ a + suc n
  step-arith a n = sym (Nat.+-suc a n)

  run-space : ∀ (M : TM) (n : ℕ) {c d : Config M}
            → Run.run M n c ≡ just d
            → space (proj₂ d) ≤ space (proj₂ c) + n
  run-space M zero {c} refl =
    Nat.≤-reflexive (sym (Nat.+-identityʳ (space (proj₂ c))))
  run-space M (suc n) {c} {d} h with Run.run-step M n h
  ... | (c' , s , r) =
        Nat.≤-trans (run-space M n r)
          (subst (λ m → space (proj₂ c') + n ≤ m)
                 (step-arith (space (proj₂ c)) n)
                 (Nat.+-mono-≤ (step-space M s) Nat.≤-refl))

  -- Stated with the starting configuration as an ordinary argument.
  run-space′ : ∀ (M : TM) (n : ℕ) (c : Config M) {d : Config M}
             → Run.run M n c ≡ just d
             → space (proj₂ d) ≤ space (proj₂ c) + n
  run-space′ M n c = run-space M n

  --------------------------------------------------------------------
  -- Space of a halting computation is bounded by its halting time
  --
  -- `Complexity.Time` records the unique instant at which a machine
  -- stops; `run-space` bounds the footprint of a bounded run.  Together
  -- they give the familiar `space <= time + initial footprint`, with the
  -- halting time supplied as a witness rather than assumed.

  module ForRun (M : TM) where

    module T = TimeMod.Time (K.Sys M)

    haltsAt-space
      : ∀ {n : ℕ} {c : Config M}
      → T.HaltsAt n c
      → Σ (Config M) (λ d → space (proj₂ d) ≤ space (proj₂ c) + n)
    haltsAt-space {n} {c} (d , p , _) = d , run-space M n p

    -- The configuration reached when the machine stops, with its bound.
    space-≤-time
      : ∀ {n : ℕ} {c : Config M} (h : T.HaltsAt n c)
      → space (proj₂ (proj₁ h)) ≤ space (proj₂ c) + n
    space-≤-time {n} {c} (d , p , _) = run-space M n p
