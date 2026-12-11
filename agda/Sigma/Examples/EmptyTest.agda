------------------------------------------------------------------------
-- Sigma.Examples.EmptyTest
--
-- A concrete decider: "is the input empty?"
--
-- The input is read as `mrk^n end`: a non-empty word is a non-zero run of
-- marks followed by the end marker, the empty word is just the end marker.
-- The machine looks at its first cell and stops immediately in one of two
-- states, so it takes exactly one step.
--
-- Proved here:
--
--   * `decider`         the two halting states really are the only ones;
--   * `accepts-marks`   `mrk^n end` is accepted, for every `n`;
--   * `rejects-empty`   `end` is rejected;
--   * `no-both`         no input is accepted and rejected, obtained from
--                       the generic `Decision.not-both`.
--
-- This is the first *instance* of the decision framework: the framework
-- itself decides nothing.
------------------------------------------------------------------------
module Sigma.Examples.EmptyTest where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Computability.Decision
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C

module K = C.Classical Tally
open K

data St : Set where
  scan accept reject : St

_≟q_ : DecEq St
scan   ≟q scan   = yes refl
scan   ≟q accept = no (λ ())
scan   ≟q reject = no (λ ())
accept ≟q scan   = no (λ ())
accept ≟q accept = yes refl
accept ≟q reject = no (λ ())
reject ≟q scan   = no (λ ())
reject ≟q accept = no (λ ())
reject ≟q reject = yes refl

halt-test : St → Bool
halt-test scan   = false
halt-test accept = true
halt-test reject = true

step-δ : St → TallySymbol → Maybe (St × TallySymbol × Dir)
step-δ scan mrk   = just (accept , mrk , N)
step-δ scan end   = just (reject , end , N)
step-δ scan bnk   = just (reject , bnk , N)
step-δ accept _   = nothing
step-δ reject _   = nothing

emptyTest : TM
emptyTest = record
  { Q          = St
  ; _≟Q_       = _≟q_
  ; q-start    = scan
  ; q-halt     = accept
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module DM = Decides Tally
module D = DM.ForMachine emptyTest

open D

false≢true : false ≡ true → ⊥
false≢true ()

decider : Decider
decider = record
  { accept     = accept
  ; reject     = reject
  ; distinct   = λ ()
  ; exhaustive = λ { scan   h → ⊥-elim (false≢true h)
                   ; accept _ → inj₁ refl
                   ; reject _ → inj₂ refl }
  }

------------------------------------------------------------------------
-- The two canonical inputs

-- `mrk^n end`, head on the first mark.
nonEmpty : ℕ → Tape TallySymbol
nonEmpty n = mkTape [] mrk (replicate n mrk ++ end ∷ [])

-- The empty word: the head is already on the end marker.
emptyWord : Tape TallySymbol
emptyWord = mkTape [] end []

------------------------------------------------------------------------
-- The verdicts

accepts-marks : ∀ n → Accepts decider (scan , nonEmpty n)
accepts-marks n =
  1 , (accept , move bnk N (write bnk mrk (nonEmpty n)))
    , (refl , step-halt emptyTest (move bnk N (write bnk mrk (nonEmpty n))) , refl)

rejects-empty : Rejects decider (scan , emptyWord)
rejects-empty =
  1 , (reject , move bnk N (write bnk end emptyWord))
    , (refl , step-halt emptyTest (move bnk N (write bnk end emptyWord)) , refl)

-- The generic exclusivity theorem, instantiated: the empty test never
-- both accepts and rejects the same input.
no-both : ∀ {c : Config emptyTest}
        → ¬ (Accepts decider c × Rejects decider c)
no-both (a , r) = not-both decider a r

------------------------------------------------------------------------
-- The complemented decider, from `Decision.complement`: swapping the two
-- labels turns "is it empty?" into "is it non-empty?".

complemented : Decider
complemented = complement decider

complement-accepts-empty : Accepts complemented (scan , emptyWord)
complement-accepts-empty =
  1 , (reject , move bnk N (write bnk end emptyWord))
    , (refl , step-halt emptyTest (move bnk N (write bnk end emptyWord)) , refl)

complement-rejects-marks : ∀ n → Rejects complemented (scan , nonEmpty n)
complement-rejects-marks n =
  1 , (accept , move bnk N (write bnk mrk (nonEmpty n)))
    , (refl , step-halt emptyTest (move bnk N (write bnk mrk (nonEmpty n))) , refl)

-- The correspondence lemmas are exercised, not just stated.
complement-agrees
  : ∀ {c} → Accepts complemented c → Rejects decider c
complement-agrees = complement-accepts decider

------------------------------------------------------------------------
-- The machine only ever stops in one of the two labelled states, so the
-- generic `verdict-total` applies: every halted run gets a verdict.

just≢nothing : ∀ {d : Config emptyTest} → just d ≡ nothing → ⊥
just≢nothing ()

stops-at-halt : ∀ (d : Config emptyTest)
              → step emptyTest d ≡ nothing → halt-test (proj₁ d) ≡ true
stops-at-halt (scan , t) h with focus t
... | bnk = ⊥-elim (just≢nothing h)
... | mrk = ⊥-elim (just≢nothing h)
... | end = ⊥-elim (just≢nothing h)
stops-at-halt (accept , t) h = refl
stops-at-halt (reject , t) h = refl

every-halted-run-has-a-verdict
  : ∀ {c d : Config emptyTest}
  → K.Run.run emptyTest 1 c ≡ just d → step emptyTest d ≡ nothing
  → Accepts decider c ⊎ Rejects decider c
every-halted-run-has-a-verdict {c} {d} p q =
  verdict-total decider stops-at-halt {n = 1} {c = c} {d = d} p q
