------------------------------------------------------------------------
-- Sigma.Examples.QueryMachine
--
-- The first example that actually *consults* an oracle.
--
-- Every oracle machine so far came from `Computability.OracleEmbedding`,
-- whose query state is provably unreachable.  Here the query state is the
-- start state:
--
--   * `ask` reads the number of marks on its left and asks the oracle
--     whether that number is in the set;
--   * the answer selects `yesQ` or `noQ`;
--   * one step later a mark or a blank has been written and the machine
--     stops.
--
-- Proved here:
--
--   * `query-verdict` — after two steps the tape holds the answer
--     (`verdict O`), for **every** oracle;
--   * `query-halts`  — after three steps the machine has halted;
--   * `query-matters` — two oracles that disagree at the queried number
--     give different runs, so the answer genuinely reaches the tape;
--   * `locality-run` — oracles that agree at the queried number give the
--     same run (the run-level form of `Oracle.step-locality`).
--
-- Note what is *not* claimed: this is one query, not a relative
-- computability result.  No separation, no halting problem, no power
-- theorem.
------------------------------------------------------------------------
module Sigma.Examples.QueryMachine where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Examples.Alphabets
open import Sigma.Computability.Oracle as Or
open Or using (Oracle)
open Or.Oracle using (answer)

module QM = Or.Machine Tally
open QM

data QState : Set where
  ask yesQ noQ stop : QState

_≟qs_ : DecEq QState
ask  ≟qs ask  = yes refl
ask  ≟qs yesQ = no (λ ())
ask  ≟qs noQ  = no (λ ())
ask  ≟qs stop = no (λ ())
yesQ ≟qs ask  = no (λ ())
yesQ ≟qs yesQ = yes refl
yesQ ≟qs noQ  = no (λ ())
yesQ ≟qs stop = no (λ ())
noQ  ≟qs ask  = no (λ ())
noQ  ≟qs yesQ = no (λ ())
noQ  ≟qs noQ  = yes refl
noQ  ≟qs stop = no (λ ())
stop ≟qs ask  = no (λ ())
stop ≟qs yesQ = no (λ ())
stop ≟qs noQ  = no (λ ())
stop ≟qs stop = yes refl

halt-test : QState → Bool
halt-test ask  = false
halt-test yesQ = false
halt-test noQ  = false
halt-test stop = true

-- The question: how many marks lie to the left of the head.
marks : Tape TallySymbol → ℕ
marks t = length (left t)

step-δ : QState → TallySymbol → Maybe (QState × TallySymbol × Dir)
step-δ yesQ _ = just (stop , mrk , N)
step-δ noQ  _ = just (stop , bnk , N)
step-δ _    _ = nothing

querier : Machine
querier = record
  { Q          = QState
  ; _≟Q_       = _≟qs_
  ; q-halt     = stop
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; q-query    = ask
  ; query-yes  = yesQ
  ; query-no   = noQ
  ; readout    = marks
  ; δ          = step-δ
  }

module R (O : Oracle) = Run O querier

-- Two marks to the left of the head, so the queried number is 2.
input : Tape TallySymbol
input = mkTape (mrk ∷ mrk ∷ []) bnk []

-- What gets written: the oracle's answer, as a symbol.
verdict : Oracle → TallySymbol
verdict O = if answer O 2 then mrk else bnk

verdict-tape : Oracle → Tape TallySymbol
verdict-tape O = mkTape (mrk ∷ mrk ∷ []) (verdict O) []

------------------------------------------------------------------------
-- The honest oracles used for the comparison

always-yes always-no : Oracle
always-yes = record { answer = λ _ → true }
always-no  = record { answer = λ _ → false }

------------------------------------------------------------------------
-- What the machine does

-- One step: the oracle answers, the tape is untouched.
query-step : ∀ (O : Oracle)
           → step O querier (ask , input)
           ≡ just ((if answer O 2 then yesQ else noQ) , input)
query-step O = refl

-- Two steps: the answer has been written and the machine is in `stop`.
query-verdict : ∀ (O : Oracle)
              → R.run O 2 (ask , input) ≡ just (stop , verdict-tape O)
query-verdict O with answer O 2
... | true  = refl
... | false = refl

-- Three steps: halted.
query-halts : ∀ (O : Oracle) → R.run O 3 (ask , input) ≡ nothing
query-halts O with answer O 2
... | true  = refl
... | false = refl

------------------------------------------------------------------------
-- The answer genuinely matters

-- The two answers are different symbols ...
mrk≢bnk : mrk ≢ bnk
mrk≢bnk = λ ()

-- ... so two oracles disagreeing at the queried number give different
-- runs: the oracle is not decorative.
just-inj : ∀ {a b : Config querier} → just a ≡ just b → a ≡ b
just-inj refl = refl

query-matters
  : R.run always-yes 2 (ask , input) ≢ R.run always-no 2 (ask , input)
query-matters h =
  mrk≢bnk
    (cong (λ c → focus (proj₂ c))
          (just-inj (trans h (sym (query-verdict always-no)))))

------------------------------------------------------------------------
-- Locality, at the level of whole runs

verdict-eq : ∀ (O O' : Oracle) → answer O 2 ≡ answer O' 2 → verdict O ≡ verdict O'
verdict-eq O O' eq = cong (λ b → if b then mrk else bnk) eq

locality-run : ∀ (O O' : Oracle) → answer O 2 ≡ answer O' 2
             → R.run O 2 (ask , input) ≡ R.run O' 2 (ask , input)
locality-run O O' eq =
  trans (query-verdict O)
        (trans (cong (λ t → just (stop , t))
                     (cong (λ b → mkTape (mrk ∷ mrk ∷ []) b []) (verdict-eq O O' eq)))
               (sym (query-verdict O')))

-- The question really is "is 2 in the set?".
question-is-two : marks input ≡ 2
question-is-two = refl

------------------------------------------------------------------------
-- The converse direction: the tape reveals the answer
--
-- `query-matters` says different answers give different runs.  Here the
-- other direction: two oracles that produce the *same* run must have
-- agreed at the queried number.  Together they say the written cell is
-- exactly the oracle's answer, so the machine observes the oracle bit.

-- The written symbol determines the answer it came from.
verdict-inj : ∀ (O O' : Oracle) → verdict O ≡ verdict O' → answer O 2 ≡ answer O' 2
verdict-inj O O' eq with answer O 2 | answer O' 2
... | true  | true  = refl
... | true  | false = ⊥-elim (mrk≢bnk eq)
... | false | true  = ⊥-elim (mrk≢bnk (sym eq))
... | false | false = refl

-- Equal runs imply equal answers at the queried number.
run-determines-answer
  : ∀ (O O' : Oracle) → R.run O 2 (ask , input) ≡ R.run O' 2 (ask , input)
  → answer O 2 ≡ answer O' 2
run-determines-answer O O' h =
  verdict-inj O O'
    (cong (λ c → focus (proj₂ c))
          (just-inj (trans (trans (sym (query-verdict O)) h)
                           (query-verdict O'))))

-- The exact correspondence between the oracle and what the machine
-- shows: agreement at the queried number, in both directions.
observable
  : ∀ (O O' : Oracle)
  → ((answer O 2 ≡ answer O' 2)
      → R.run O 2 (ask , input) ≡ R.run O' 2 (ask , input))
  × ((R.run O 2 (ask , input) ≡ R.run O' 2 (ask , input))
      → answer O 2 ≡ answer O' 2)
observable O O' = locality-run O O' , run-determines-answer O O'
