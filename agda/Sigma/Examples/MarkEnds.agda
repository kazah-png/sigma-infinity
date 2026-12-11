------------------------------------------------------------------------
-- Sigma.Examples.MarkEnds
--
-- A machine with an auxiliary symbol, writing in a cell it is not reading.
--
-- The alphabet has four symbols: blank, mark, end-of-word and a *dot* used
-- only as an annotation.  Starting on the first of `n` marks, the machine
-- writes a dot on it, walks right to the end marker, steps back onto the
-- last mark, writes a dot there and halts: both ends of the block are
-- annotated, in two different cells.
--
-- Proved here:
--
--   * `mark-one`   a single mark: three steps, dot on it;
--   * `sweep`      walking right over a run of marks (shared by the next);
--   * `mark-many`  two or more marks: `suc k + 3` steps, dots on the first
--                  and the last.
--
-- The two cases are separate because with a single mark the first and the
-- last cell are the same one, and the resulting left-hand side differs.
------------------------------------------------------------------------
module Sigma.Examples.MarkEnds where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C

------------------------------------------------------------------------
-- A four-symbol alphabet

data MarkSym : Set where
  blank mark dot endMark : MarkSym

infix 4 _≟m_

_≟m_ : DecEq MarkSym
blank   ≟m blank   = yes refl
blank   ≟m mark    = no (λ ())
blank   ≟m dot     = no (λ ())
blank   ≟m endMark = no (λ ())
mark    ≟m blank   = no (λ ())
mark    ≟m mark    = yes refl
mark    ≟m dot     = no (λ ())
mark    ≟m endMark = no (λ ())
dot     ≟m blank   = no (λ ())
dot     ≟m mark    = no (λ ())
dot     ≟m dot     = yes refl
dot     ≟m endMark = no (λ ())
endMark ≟m blank   = no (λ ())
endMark ≟m mark    = no (λ ())
endMark ≟m dot     = no (λ ())
endMark ≟m endMark = yes refl

MarkAlpha : Alphabet
MarkAlpha = record { Symbol = MarkSym ; _≟_ = _≟m_ ; blank = blank }

module K = C.Classical MarkAlpha
open K

data St : Set where
  q0 q1 q2 halt : St

_≟s_ : DecEq St
q0 ≟s q0 = yes refl
q0 ≟s q1 = no (λ ())
q0 ≟s q2 = no (λ ())
q0 ≟s halt = no (λ ())
q1 ≟s q0 = no (λ ())
q1 ≟s q1 = yes refl
q1 ≟s q2 = no (λ ())
q1 ≟s halt = no (λ ())
q2 ≟s q0 = no (λ ())
q2 ≟s q1 = no (λ ())
q2 ≟s q2 = yes refl
q2 ≟s halt = no (λ ())
halt ≟s q0 = no (λ ())
halt ≟s q1 = no (λ ())
halt ≟s q2 = no (λ ())
halt ≟s halt = yes refl

halt-test : St → Bool
halt-test q0 = false
halt-test q1 = false
halt-test q2 = false
halt-test halt = true

step-δ : St → MarkSym → Maybe (St × MarkSym × Dir)
step-δ q0 mark    = just (q1 , dot , R)
step-δ q1 mark    = just (q1 , mark , R)
step-δ q1 endMark = just (q2 , endMark , L)
step-δ q2 mark    = just (halt , dot , N)
step-δ q2 dot     = just (halt , dot , N)
step-δ _  _       = nothing

marks : TM
marks = record
  { Q          = St
  ; _≟Q_       = _≟s_
  ; q-start    = q0
  ; q-halt     = halt
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run marks

------------------------------------------------------------------------
-- Walking right over a run of marks

sweep : ∀ (k : ℕ) (l : List MarkSym)
      → R.run (suc k) (q1 , mkTape l mark (replicate k mark ++ endMark ∷ []))
      ≡ just (q1 , mkTape (replicate (suc k) mark ++ l) endMark [])
sweep zero l = refl
sweep (suc k) l =
  trans (sweep k (mark ∷ l))
        (cong (λ tape → just (q1 , tape))
              (cong (λ xs → mkTape xs endMark []) (replicate-shift mark k l)))

------------------------------------------------------------------------
-- One mark: the first and the last cell coincide

mark-one : ∀ (l : List MarkSym)
         → R.run 3 (q0 , mkTape l mark (endMark ∷ []))
         ≡ just (halt , mkTape l dot (endMark ∷ []))
mark-one l = refl

------------------------------------------------------------------------
-- Two or more marks: annotate the first, sweep, annotate the last

mark-many : ∀ (k : ℕ) (l : List MarkSym)
          → R.run (1 + (suc k + 2))
                  (q0 , mkTape l mark (replicate (suc k) mark ++ endMark ∷ []))
          ≡ just (halt , mkTape (replicate k mark ++ dot ∷ l) dot (endMark ∷ []))
mark-many k l =
  trans (R.run-add 1 (suc k + 2) c0)
        (trans (cong (λ x → maybe (R.run (suc k + 2)) nothing x) step0)
               (trans (R.run-add (suc k) 2 c1)
                      (trans (cong (λ x → maybe (R.run 2) nothing x) (sweep k (dot ∷ l)))
                             finish)))
  where
  c0 : Config marks
  c0 = q0 , mkTape l mark (replicate (suc k) mark ++ endMark ∷ [])

  c1 : Config marks
  c1 = q1 , mkTape (dot ∷ l) mark (replicate k mark ++ endMark ∷ [])

  step0 : step marks c0 ≡ just c1
  step0 = refl

  finish : R.run 2 (q1 , mkTape (replicate (suc k) mark ++ dot ∷ l) endMark [])
         ≡ just (halt , mkTape (replicate k mark ++ dot ∷ l) dot (endMark ∷ []))
  finish = refl
