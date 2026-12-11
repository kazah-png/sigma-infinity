------------------------------------------------------------------------
-- Sigma.Examples.RoundTrip
--
-- The first machine that goes out and comes back.
--
-- `q0` walks right over marks until the end marker; `q1` turns around and
-- walks left over marks until the blank padding, where it halts.  Starting
-- on the first of `n + 1` marks with the end marker after them, the machine
-- ends on the blank to the left of everything, having visited the whole
-- word: `n + n + 4` steps.
--
-- The proof composes two phases (`forward`, `back`) with `run-add`, so each
-- phase is an ordinary induction and the composition is bookkeeping.
------------------------------------------------------------------------
module Sigma.Examples.RoundTrip where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Examples.Alphabets
open import Data.List.Properties as ListP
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
step-δ q0 mrk = just (q0 , mrk , R)
step-δ q0 end = just (q1 , end , L)
step-δ q0 bnk = nothing
step-δ q1 mrk = just (q1 , mrk , L)
step-δ q1 bnk = just (halt , bnk , N)
step-δ q1 end = just (q1 , end , L)
step-δ halt _ = nothing

trip : TM
trip = record
  { Q          = St
  ; _≟Q_       = _≟s_
  ; q-start    = q0
  ; q-halt     = halt
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run trip

------------------------------------------------------------------------
-- Phase 1: walk right to the end marker

forward : ∀ (n : ℕ) (l : List TallySymbol)
        → R.run (suc n) (q0 , mkTape l mrk (replicate n mrk ++ end ∷ []))
        ≡ just (q0 , mkTape (replicate (suc n) mrk ++ l) end [])
forward zero l = refl
forward (suc n) l =
  trans (forward n (mrk ∷ l))
        (cong (λ tape → just (q0 , tape))
              (cong (λ xs → mkTape xs end []) (rep-shift mrk n l)))

------------------------------------------------------------------------
-- Phase 2: walk left, over the marks, onto the blank

back : ∀ (k : ℕ) (r : List TallySymbol)
     → R.run (k + 2) (q1 , mkTape (replicate k mrk) mrk r)
     ≡ just (halt , mkTape [] bnk (replicate (suc k) mrk ++ r))
back zero r = refl
back (suc k) r =
  trans (back k (mrk ∷ r))
        (cong (λ tape → just (halt , tape))
              (cong (λ xs → mkTape [] bnk xs) (rep-shift mrk k r)))

------------------------------------------------------------------------
-- The whole trip, composed with `run-add`
--
-- `suc n + suc (n + 2)` is the same number as `n + n + 4`: `n + 1` steps
-- out, one to turn around, and `n + 2` back.

roundtrip : ∀ (n : ℕ)
          → R.run (suc n + suc (n + 2))
                  (q0 , mkTape [] mrk (replicate n mrk ++ end ∷ []))
          ≡ just (halt , mkTape [] bnk (replicate (suc n) mrk ++ end ∷ []))
roundtrip n =
  trans (R.run-add (suc n) (suc (n + 2)) (q0 , mkTape [] mrk (replicate n mrk ++ end ∷ [])))
        (trans (cong (λ x → maybe (R.run (suc (n + 2))) nothing x) (forward n []))
               (trans (cong (λ x → maybe (R.run (n + 2)) nothing x) step-eq)
                      (back n (end ∷ []))))
  where
  step-eq : step trip (q0 , mkTape (replicate (suc n) mrk ++ []) end [])
          ≡ just (q1 , mkTape (replicate n mrk) mrk (end ∷ []))
  step-eq = cong (λ xs → just (q1 , mkTape xs mrk (end ∷ [])))
                 (ListP.++-identityʳ (replicate n mrk))
