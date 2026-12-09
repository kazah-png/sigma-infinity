------------------------------------------------------------------------
-- Sigma.Tests.Runnable
--
-- Ground tests: every definition below is checked by `refl`, so *compiling
-- this module is running the tests*.  These complement the general
-- theorems (`inc-spec`, `spin-¬halts`) with concrete evaluations of the
-- executable semantics.
--
-- Note what these tests can and cannot show:
--   * they show that the total step function computes the expected ground
--     result for the given inputs;
--   * a test at bound `n` never proves non-halting (that is `spin-¬halts`,
--     a proof about all bounds).
------------------------------------------------------------------------
module Sigma.Tests.Runnable where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Ordinals.OmegaSquared
open import Sigma.Computability.Accelerating
open import Sigma.Examples.Alphabets
import Sigma.Examples.UnaryIncrement as U
import Sigma.Examples.Spinner as Sp


-- 1. The increment machine halts on two marks after exactly five steps.
test-halts : U.R.run 5 (U.scan , U.inp 2) ≡ nothing
test-halts = refl

-- 2. After four steps it is in the halting state, on the end marker.
test-state : mapMaybe proj₁ (U.R.run 4 (U.scan , U.inp 2)) ≡ just U.halt
test-state = refl

-- 3. ... and the head is on the end marker.
test-focus : mapMaybe (λ c → focus (proj₂ c)) (U.R.run 4 (U.scan , U.inp 2)) ≡ just end
test-focus = refl

-- 4. Three marks have been visited, i.e. the input has been read.
test-left : mapMaybe (λ c → length (left (proj₂ c))) (U.R.run 4 (U.scan , U.inp 2)) ≡ just 3
test-left = refl

-- 5. The spinner has not halted after 64 steps (a bounded observation).
test-spin-64 : Sp.R.run 64 (Sp.spin , mkTape [] bnk []) ≡ just (Sp.spin , mkTape [] bnk [])
test-spin-64 = refl

-- 6. Ordinal arithmetic below omega^2 computes: 1 + ω = ω.
test-ord-1 : 1ᵒ +ᵒ ωᵒ ≡ ωᵒ
test-ord-1 = refl

-- 7. ... but ω + 1 = ω + 1.
test-ord-2 : ωᵒ +ᵒ 1ᵒ ≡ ωᵒ+1
test-ord-2 = refl

-- 8. The example schedule places the third step at finite time 3.
test-schedule : duration discrete 3 ≡ fin 3
test-schedule = refl
