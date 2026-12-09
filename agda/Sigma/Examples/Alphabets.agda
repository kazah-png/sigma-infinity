------------------------------------------------------------------------
-- Sigma.Examples.Alphabets
--
-- Concrete alphabets used by the worked examples.
--
-- `Tally` has three symbols: a blank cell, a tally mark, and an end
-- marker.  The end marker exists so that the scanning machines never walk
-- off the end of their input: every run has a genuinely finite number of
-- interesting cells, which keeps the correctness proofs structural.
------------------------------------------------------------------------
module Sigma.Examples.Alphabets where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet

data TallySymbol : Set where
  bnk mrk end : TallySymbol

infix 4 _≟ₜ_

_≟ₜ_ : DecEq TallySymbol
bnk ≟ₜ bnk = yes refl
bnk ≟ₜ mrk = no (λ ())
bnk ≟ₜ end = no (λ ())
mrk ≟ₜ bnk = no (λ ())
mrk ≟ₜ mrk = yes refl
mrk ≟ₜ end = no (λ ())
end ≟ₜ bnk = no (λ ())
end ≟ₜ mrk = no (λ ())
end ≟ₜ end = yes refl

Tally : Alphabet
Tally = record { Symbol = TallySymbol ; _≟_ = _≟ₜ_ ; blank = bnk }
