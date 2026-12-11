------------------------------------------------------------------------
-- Sigma.Examples.Rewind
--
-- The first machine that moves left.
--
-- `q0` marks the current cell and steps left; `q1` keeps stepping left
-- over marks and, on the first cell that is not a mark, marks it and
-- halts.  Starting on a blank with `n` marks to its left, the machine
-- leaves `n + 1` marks to the right of the (empty) left side, in `n + 2`
-- steps.
--
-- The proof has two parts: `rewind` walks a run of marks to the left, and
-- `copy-spec` puts the first step in front of it.  Together they exercise
-- `moveL`, the left part of the tape, and the blank padding that appears
-- when the head walks past the recorded cells.
------------------------------------------------------------------------
module Sigma.Examples.Rewind where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C

module K = C.Classical Tally
open K

data St : Set where
  q0 q1 halt : St

_≟s_ : DecEq St
q0 ≟s q0 = yes refl
q0 ≟s q1 = no (λ ())
q0 ≟s halt = no (λ ())
q1 ≟s q0 = no (λ ())
q1 ≟s q1 = yes refl
q1 ≟s halt = no (λ ())
halt ≟s q0 = no (λ ())
halt ≟s q1 = no (λ ())
halt ≟s halt = yes refl

halt-test : St → Bool
halt-test q0 = false
halt-test q1 = false
halt-test halt = true

step-δ : St → TallySymbol → Maybe (St × TallySymbol × Dir)
step-δ q0 _   = just (q1 , mrk , L)
step-δ q1 mrk = just (q1 , mrk , L)
step-δ q1 _   = just (halt , mrk , N)
step-δ halt _ = nothing

rew : TM
rew = record
  { Q          = St
  ; _≟Q_       = _≟s_
  ; q-start    = q0
  ; q-halt     = halt
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run rew

------------------------------------------------------------------------
-- Walking left over a run of marks

rewind-marks : ∀ (n : ℕ) (r : List TallySymbol)
             → R.run (n + 2) (q1 , mkTape (replicate n mrk) mrk r)
             ≡ just (halt , mkTape [] mrk (replicate (suc n) mrk ++ r))
rewind-marks zero r = refl
rewind-marks (suc n) r =
  trans (rewind-marks n (mrk ∷ r))
        (cong (λ tape → just (halt , tape))
              (cong (λ xs → mkTape [] mrk xs) (rep-shift mrk n r)))

------------------------------------------------------------------------
-- The whole run: mark, walk left over the existing marks, mark again

copy-spec : ∀ (n : ℕ) (r : List TallySymbol)
          → R.run (n + 2) (q0 , mkTape (replicate n mrk) bnk r)
          ≡ just (halt , mkTape [] mrk (replicate (suc n) mrk ++ r))
copy-spec zero r = refl
copy-spec (suc n) r =
  trans (rewind-marks n (mrk ∷ r))
        (cong (λ tape → just (halt , tape))
              (cong (λ xs → mkTape [] mrk xs) (rep-shift mrk n r)))
