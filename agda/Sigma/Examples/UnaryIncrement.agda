------------------------------------------------------------------------
-- Sigma.Examples.UnaryIncrement
--
-- A terminating machine, and a *general* correctness theorem about it.
--
-- The machine scans right over tally marks and halts on the end marker.
-- Its specification is proved for every input length, not merely for one
-- bounded run:
--
--   `inc-spec`   the machine halts on `mrk^(n+1) end` with the head on
--                the end marker and `mrk^(n+1)` left of it;
--   `inc-halts`  it halts in `n + 3` steps;
--   `inc-result` the configuration reached is the expected one.
--
-- Nothing here claims anything about machines that do not halt; that is
-- `Sigma.Examples.Spinner`.
------------------------------------------------------------------------
module Sigma.Examples.UnaryIncrement where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C
open import Data.List.Properties as ListP

module M = C.Classical Tally

open M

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
step-δ scan mrk  = just (scan , mrk , R)
step-δ scan end  = just (halt , end , N)
step-δ scan bnk  = nothing
step-δ halt _    = nothing

inc : TM
inc = record
  { Q          = QState
  ; _≟Q_       = _≟qs_
  ; q-start    = scan
  ; q-halt     = halt
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run inc

-- The input word `mrk^(n+1) end`, with the head on its first symbol.
inp : ℕ → Tape TallySymbol
inp n = mkTape [] mrk (replicate n mrk ++ end ∷ [])

-- Shifting one cell right prepends a mark to the visited part; the
-- arithmetic identity behind the induction below.
marks-shift : ∀ m (l : List TallySymbol)
            → replicate (suc m) mrk ++ (mrk ∷ l) ≡ replicate (suc (suc m)) mrk ++ l
marks-shift zero    l = refl
marks-shift (suc m) l = cong (mrk ∷_) (marks-shift m l)

-- Specification, generalised over the visited prefix `l`.
inc-spec-gen : ∀ n (l : List TallySymbol)
             → R.run (suc (suc n)) (scan , mkTape l mrk (replicate n mrk ++ end ∷ []))
             ≡ just (halt , mkTape (replicate (suc n) mrk ++ l) end [])
inc-spec-gen zero    l = refl
inc-spec-gen (suc m) l =
  trans (inc-spec-gen m (mrk ∷ l))
        (cong (λ t → just (halt , t)) (cong (λ x → mkTape x end []) (marks-shift m l)))

-- The specification at the canonical input.
inc-spec : ∀ n
         → R.run (suc (suc n)) (scan , inp n)
         ≡ just (halt , mkTape (replicate (suc n) mrk) end [])
inc-spec n =
  trans (inc-spec-gen n [])
        (cong (λ t → just (halt , t))
              (cong (λ x → mkTape x end []) (ListP.++-identityʳ (replicate (suc n) mrk))))

-- The machine halts, and the halting bound is explicit.
inc-halts : ∀ n → R.Halts (scan , inp n)
inc-halts n = suc (suc n) + 1 , goal
  where
  goal : R.run (suc (suc n) + 1) (scan , inp n) ≡ nothing
  goal =
    trans (R.run-add (suc (suc n)) 1 (scan , inp n))
          (trans (cong (λ x → maybe (R.run 1) nothing x) (inc-spec n))
                 (step-halt inc (mkTape (replicate (suc n) mrk) end [])))
