------------------------------------------------------------------------
-- Sigma.Examples.Erase
--
-- A second terminating machine, verifying a different transformation.
--
-- The machine walks right over tally marks, overwriting each one with a
-- blank, and halts on the end marker.  Its specification is proved for
-- every input length, exactly as for `UnaryIncrement`:
--
--   `erase-spec`   after `n + 2` steps the head is on the end marker and
--                  all `n + 1` visited cells are blank;
--   `erase-halts`  it halts.
--
-- The point of a second example is that the same proof pattern (scan,
-- rewrite, stop at a delimiter) is reusable, and that write operations
-- other than "leave everything as it is" are exercised.
------------------------------------------------------------------------
module Sigma.Examples.Erase where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Complexity.Time
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C
open import Data.List.Properties as ListP

module M = C.Classical Tally

data QState : Set where
  scan halt : QState

_≟qs_ : DecEq QState
scan ≟qs scan = yes refl
scan ≟qs halt = no (λ ())
halt ≟qs scan = no (λ ())
halt ≟qs halt = yes refl

halt-test : QState → Bool
halt-test scan = false
halt-test halt = true

step-δ : QState → TallySymbol → Maybe (QState × TallySymbol × Dir)
step-δ scan mrk = just (scan , bnk , R)
step-δ scan end = just (halt , end , N)
step-δ scan bnk = nothing
step-δ halt _   = nothing

erase : M.TM
erase = record
  { Q          = QState
  ; _≟Q_       = _≟qs_
  ; q-start    = scan
  ; q-halt     = halt
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = M.Run erase
module TI = Time (M.Sys erase)

-- The input word `mrk^(n+1) end`, with the head on its first symbol.
inp : ℕ → Tape TallySymbol
inp n = mkTape [] mrk (replicate n mrk ++ end ∷ [])

erase-spec-gen : ∀ n (l : List TallySymbol)
               → R.run (suc (suc n)) (scan , mkTape l mrk (replicate n mrk ++ end ∷ []))
               ≡ just (halt , mkTape (replicate (suc n) bnk ++ l) end [])
erase-spec-gen zero    l = refl
erase-spec-gen (suc m) l =
  trans (erase-spec-gen m (bnk ∷ l))
        (cong (λ t → just (halt , t))
              (cong (λ x → mkTape x end []) (rep-shift bnk m l)))

erase-spec : ∀ n
           → R.run (suc (suc n)) (scan , inp n)
           ≡ just (halt , mkTape (replicate (suc n) bnk) end [])
erase-spec n =
  trans (erase-spec-gen n [])
        (cong (λ t → just (halt , t))
              (cong (λ x → mkTape x end []) (ListP.++-identityʳ (replicate (suc n) bnk))))

erase-halts : ∀ n → R.Halts (scan , inp n)
erase-halts n = suc (suc n) + 1 , goal
  where
  goal : R.run (suc (suc n) + 1) (scan , inp n) ≡ nothing
  goal =
    trans (R.run-add (suc (suc n)) 1 (scan , inp n))
          (trans (cong (λ x → maybe (R.run 1) nothing x) (erase-spec n))
                 (M.step-halt erase (mkTape (replicate (suc n) bnk) end [])))

------------------------------------------------------------------------
-- Time to halt: exactly `n + 2` steps.

erase-halts-at : ∀ n → TI.HaltsAt (suc (suc n)) (scan , inp n)
erase-halts-at n =
  (halt , mkTape (replicate (suc n) bnk) end [])
  , (erase-spec n
    , M.step-halt erase (mkTape (replicate (suc n) bnk) end []))

erase-time-exact : ∀ {k n} → TI.HaltsAt k (scan , inp n) → k ≡ suc (suc n)
erase-time-exact {k} {n} h = TI.haltsAt-unique h (erase-halts-at n)
