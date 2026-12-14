------------------------------------------------------------------------
-- Sigma.Examples.RightWalker
--
-- A machine that walks right forever, one fresh cell per step.
--
-- Every other worked example either halts or stands still.  This one is
-- the witness that the footprint bound of `Complexity.RunSpace` is
-- *attained*: after `n` steps the visited region has grown by exactly `n`
-- cells, so `run-space` cannot be improved without extra hypotheses.
--
-- Nothing here claims the machine halts: `walker-¬halts` proves it never
-- does, and the space statements are about the finite prefixes only.
------------------------------------------------------------------------
module Sigma.Examples.RightWalker where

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
  walk stop : QState

_≟qs_ : DecEq QState
walk ≟qs walk = yes refl
walk ≟qs stop = no (λ ())
stop ≟qs walk = no (λ ())
stop ≟qs stop = yes refl

halt-test : QState → Bool
halt-test walk = false
halt-test stop = true

-- Overwrite the cell with a blank and step right, forever.
step-δ : QState → TallySymbol → Maybe (QState × TallySymbol × Dir)
step-δ walk _ = just (walk , bnk , R)
step-δ stop _ = nothing

walker : TM
walker = record
  { Q          = QState
  ; _≟Q_       = _≟qs_
  ; q-start    = walk
  ; q-halt     = stop
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run walker

-- The canonical start: a single blank cell.
start : Config walker
start = walk , mkTape [] bnk []

------------------------------------------------------------------------
-- The trace

-- Moving right past the stored cells materialises one blank.
tape-step : ∀ (l : List TallySymbol)
          → step walker (walk , mkTape l bnk []) ≡ just (walk , mkTape (bnk ∷ l) bnk [])
tape-step l = refl

-- Shifting a blank in: `n` steps prepend `n` blanks to the visited part.
blank-shift : ∀ (n : ℕ) (l : List TallySymbol)
            → replicate n bnk ++ (bnk ∷ l) ≡ replicate (suc n) bnk ++ l
blank-shift zero    l = refl
blank-shift (suc n) l = cong (bnk ∷_) (blank-shift n l)

walker-run-gen : ∀ (n : ℕ) (l : List TallySymbol)
               → R.run n (walk , mkTape l bnk [])
               ≡ just (walk , mkTape (replicate n bnk ++ l) bnk [])
walker-run-gen zero    l = refl
walker-run-gen (suc n) l =
  trans (walker-run-gen n (bnk ∷ l))
        (cong (λ xs → just (walk , mkTape xs bnk [])) (blank-shift n l))

walker-run : ∀ (n : ℕ)
           → R.run n start ≡ just (walk , mkTape (replicate n bnk) bnk [])
walker-run n =
  trans (walker-run-gen n [])
        (cong (λ xs → just (walk , mkTape xs bnk []))
              (ListP.++-identityʳ (replicate n bnk)))

------------------------------------------------------------------------
-- The machine never halts

walker-diverges : R.Diverges start
walker-diverges n = (walk , mkTape (replicate n bnk) bnk []) , walker-run n

walker-¬halts : ¬ R.Halts start
walker-¬halts h = R.halts-¬diverges {c = start} h walker-diverges
