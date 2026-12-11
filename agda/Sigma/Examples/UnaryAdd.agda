------------------------------------------------------------------------
-- Sigma.Examples.UnaryAdd
--
-- A fourth verified machine: unary addition.
--
-- The input is `mrk^n ▢ mrk^m end`: two unary blocks separated by a blank.
-- The machine walks right, rewriting every mark *and* the separating blank
-- as a mark, and halts on the end marker; the two blocks become one, so
-- `n + m + 1` marks are left behind the head.
--
-- The theorem is general: any word of marks and blanks followed by the end
-- marker is rewritten, in `length ws + 2` steps, leaving
-- `length ws + 1` marks to the left and the head on the end marker.
------------------------------------------------------------------------
module Sigma.Examples.UnaryAdd where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Data.List.Relation.Unary.All
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C

module K = C.Classical Tally
open K

data St : Set where
  scan halt : St

_≟s_ : DecEq St
scan ≟s scan = yes refl
scan ≟s halt = no (λ ())
halt ≟s scan = no (λ ())
halt ≟s halt = yes refl

halt-test : St → Bool
halt-test scan = false
halt-test halt = true

step-δ : St → TallySymbol → Maybe (St × TallySymbol × Dir)
step-δ scan mrk = just (scan , mrk , R)
step-δ scan bnk = just (scan , mrk , R)
step-δ scan end = just (halt , end , N)
step-δ halt _   = nothing

add : TM
add = record
  { Q          = St
  ; _≟Q_       = _≟s_
  ; q-start    = scan
  ; q-halt     = halt
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run add

-- The symbols the machine is willing to rewrite.
data TallyOK : TallySymbol → Set where
  okMark  : TallyOK mrk
  okBlank : TallyOK bnk

------------------------------------------------------------------------
-- The theorem

sum-from : ∀ (l : List TallySymbol) (s : TallySymbol) (ws : List TallySymbol)
         → TallyOK s → All TallyOK ws
         → R.run (suc (suc (length ws))) (scan , mkTape l s (ws ++ end ∷ []))
         ≡ just (halt , mkTape (replicate (suc (length ws)) mrk ++ l) end [])
sum-from l mrk []       okMark  []       = refl
sum-from l bnk []       okBlank []       = refl
sum-from l mrk (t ∷ ws) okMark  (okT ∷ oks) =
  trans (sum-from (mrk ∷ l) t ws okT oks)
        (cong (λ tape → just (halt , tape))
              (cong (λ xs → mkTape xs end [])
                    (rep-shift mrk (length ws) l)))
sum-from l bnk (t ∷ ws) okBlank (okT ∷ oks) =
  trans (sum-from (mrk ∷ l) t ws okT oks)
        (cong (λ tape → just (halt , tape))
              (cong (λ xs → mkTape xs end [])
                    (rep-shift mrk (length ws) l)))
