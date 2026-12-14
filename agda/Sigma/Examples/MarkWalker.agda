------------------------------------------------------------------------
-- Sigma.Examples.MarkWalker
--
-- A machine whose finite prefixes are all perfectly described, but whose
-- limit "at omega" is *not a tape*.
--
-- The machine writes a mark and steps right, forever:
--
--     t = 0            t = 1            t = 2
--     >_               >_ #             >_ # #
--
-- (the head is a blank cell that moves right, marking the cells it leaves
-- behind).  Proved here:
--
--   `mark-run`           the exact configuration after `n` steps;
--   `mark-eventually`    every cell to the left of the head is a mark from
--                        some stage on — the hypothesis under which the
--                        stabilisation rule gives it a limit value;
--   `no-limit-tape`      no tape is marked at every distance to the left,
--                        so the pointwise limit of the trace has no
--                        representation in `Tape Symbol`.
--
-- The last theorem is the representational reason why
-- `Computability.InfiniteTime` keeps its limit rule as a parameter
-- (`Computability.LimitTape`, `docs/limitations.md`).  It says nothing
-- about which computations exist: it is a fact about this tape type.
------------------------------------------------------------------------
module Sigma.Examples.MarkWalker where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Computability.LimitTape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C
open import Data.List.Properties as ListP
open import Data.Nat.Properties as Nat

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

-- Write a mark, then step right; never halt on its own.
step-δ : QState → TallySymbol → Maybe (QState × TallySymbol × Dir)
step-δ walk _ = just (walk , mrk , R)
step-δ stop _ = nothing

marker : TM
marker = record
  { Q          = QState
  ; _≟Q_       = _≟qs_
  ; q-start    = walk
  ; q-halt     = stop
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run marker

start : Config marker
start = walk , mkTape [] bnk []

------------------------------------------------------------------------
-- The trace

blank-shift : ∀ (n : ℕ) (l : List TallySymbol)
            → replicate n mrk ++ (mrk ∷ l) ≡ replicate (suc n) mrk ++ l
blank-shift zero    l = refl
blank-shift (suc n) l = cong (mrk ∷_) (blank-shift n l)

mark-run-gen : ∀ (n : ℕ) (l : List TallySymbol)
             → R.run n (walk , mkTape l bnk [])
             ≡ just (walk , mkTape (replicate n mrk ++ l) bnk [])
mark-run-gen zero    l = refl
mark-run-gen (suc n) l =
  trans (mark-run-gen n (mrk ∷ l))
        (cong (λ xs → just (walk , mkTape xs bnk [])) (blank-shift n l))

mark-run : ∀ (n : ℕ)
         → R.run n start ≡ just (walk , mkTape (replicate n mrk) bnk [])
mark-run n =
  trans (mark-run-gen n [])
        (cong (λ xs → just (walk , mkTape xs bnk []))
              (ListP.++-identityʳ (replicate n mrk)))

------------------------------------------------------------------------
-- Every cell is marked from some stage on

-- The tape after `n` steps.
tape : ℕ → Tape TallySymbol
tape n = mkTape (replicate n mrk) bnk []

look-mark : ∀ (m k : ℕ) → k < m → lookupʷ bnk (replicate m mrk) k ≡ mrk
look-mark (suc m) zero    _      = refl
look-mark (suc m) (suc k) (s≤s k<m) = look-mark m k k<m

-- Cell `suc k` to the left of the head is a mark once `k` steps have passed.
cell-mark : ∀ (n k : ℕ) → k < n → leftAt bnk (tape n) (suc k) ≡ mrk
cell-mark (suc n) zero    _      = refl
cell-mark (suc n) (suc k) (s≤s k<n) = look-mark n k k<n

-- Hence every cell has a value from some stage on: the hypothesis under
-- which the stabilisation rule assigns it a limit value.
mark-eventually : ∀ (k : ℕ)
                → ∃ λ N → ∀ n → N ≤ n → leftAt bnk (tape n) (suc k) ≡ mrk
mark-eventually k = suc k , λ { n (s≤s k≤n) → cell-mark n k (s≤s k≤n) }

------------------------------------------------------------------------
-- ... and yet the limit is not a tape

mrk≢bnk : mrk ≢ bnk
mrk≢bnk = λ ()

-- No tape is a mark at every distance to the left, so the pointwise limit
-- of this trace has no representative in `Tape TallySymbol`.
no-limit-tape : ¬ Σ (Tape TallySymbol) (λ t → ∀ k → leftAt bnk t (suc k) ≡ mrk)
no-limit-tape = no-marked-column bnk mrk mrk≢bnk

------------------------------------------------------------------------
-- The sharper statement: no tape agrees with the trace cell by cell
--
-- A limit rule that respects cell stabilisation would have to return a
-- tape whose every cell is the value the trace settles on.  No tape does
-- that here, so the obstruction is not about a particular rule.

agree-implies-mark
  : (t : Tape TallySymbol)
  → (∀ k → ∃ λ N → ∀ n → N ≤ n → leftAt bnk (tape n) (suc k) ≡ leftAt bnk t (suc k))
  → ∀ k → leftAt bnk t (suc k) ≡ mrk
agree-implies-mark t agree k with mark-eventually k | agree k
... | (N₁ , settled) | (N₂ , agrees) =
  trans (sym (agrees (N₁ + N₂) (Nat.m≤n+m N₂ N₁)))
        (settled (N₁ + N₂) (Nat.m≤m+n N₁ N₂))

no-finite-limit
  : ¬ Σ (Tape TallySymbol)
        (λ t → ∀ k → ∃ λ N → ∀ n → N ≤ n
               → leftAt bnk (tape n) (suc k) ≡ leftAt bnk t (suc k))
no-finite-limit (t , agree) = no-limit-tape (t , agree-implies-mark t agree)
