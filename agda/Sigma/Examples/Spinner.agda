------------------------------------------------------------------------
-- Sigma.Examples.Spinner
--
-- A non-terminating machine, with a *proof* of non-termination.
--
-- The machine has one working state that rewrites the symbol under the
-- head with itself and stays put, forever.  Since no reachable
-- configuration has a transition into the halting state, the machine
-- diverges on every input:
--
--   `spin-run`       proves the exact configuration after every finite
--                    number of steps (it never changes);
--   `spin-diverges`  derives `Diverges`;
--   `spin-¬halts`    derives that the machine cannot halt.
--
-- Contrast with a merely bounded observation ("it had not halted after
-- 10^6 steps"): `spin-¬halts` is a statement about all bounds at once.
------------------------------------------------------------------------
module Sigma.Examples.Spinner where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C

module M = C.Classical Tally
open M

data QState : Set where
  spin halt : QState

_≟qs_ : DecEq QState
spin ≟qs spin = yes refl
spin ≟qs halt = no (λ ())
halt ≟qs spin = no (λ ())
halt ≟qs halt = yes refl

halt-test : QState → Bool
halt-test spin = false
halt-test halt = true

step-δ : QState → TallySymbol → Maybe (QState × TallySymbol × Dir)
step-δ spin s = just (spin , s , N)
step-δ halt _ = nothing

spinner : TM
spinner = record
  { Q          = QState
  ; _≟Q_       = _≟qs_
  ; q-start    = spin
  ; q-halt     = halt
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run spinner

-- One step rewrites the current cell with itself and does not move.
step-spin : ∀ (t : Tape TallySymbol) → step spinner (spin , t) ≡ just (spin , t)
step-spin t = cong (λ t' → just (spin , t')) (write-read bnk t)

-- After any number of steps the configuration is unchanged.
spin-run : ∀ (n : ℕ) (t : Tape TallySymbol)
         → R.run n (spin , t) ≡ just (spin , t)
spin-run zero    t = refl
spin-run (suc n) t = trans (cong (λ x → maybe (R.run n) nothing x) (step-spin t))
                            (spin-run n t)

-- Hence the machine diverges ...
spin-diverges : ∀ (t : Tape TallySymbol) → R.Diverges (spin , t)
spin-diverges t n = (spin , t) , spin-run n t

-- ... and cannot halt.
spin-¬halts : ∀ (t : Tape TallySymbol) → ¬ R.Halts (spin , t)
spin-¬halts t h = R.halts-¬diverges {c = spin , t} h (spin-diverges t)
