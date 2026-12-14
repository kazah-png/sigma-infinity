------------------------------------------------------------------------
-- Sigma.Tests.Traces
--
-- Machine runs, exposed as plain natural numbers, for the figures in the
-- README.
--
-- Why numbers
-- ===========
-- `scripts/gen-figures.py` normalises the closed terms below with the same
-- interaction protocol the test harness uses, so every pixel of every
-- figure comes from an Agda evaluation of the *executable* semantics --
-- nothing is drawn by hand and nothing is re-implemented in Python.
--
-- Encoding
-- ========
-- A tape is encoded as the flat list
--
--     length left , codes of left , focus code , length right , codes of right
--
-- where `code` sends blank/mark/end to 0/1/2.  A trace is the
-- concatenation of the encodings of its snapshots, in step order.
-- `selfcheck-window` and `selfcheck-codes` pin the encoding down with
-- `refl`, so a drift between this module and the generator breaks the
-- build (`scripts/check.sh` type checks this file).
------------------------------------------------------------------------
module Sigma.Tests.Traces where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Computability.Oracle as Or
open Or.Oracle using (answer)
open import Sigma.Ordinals.OmegaSquared
import Sigma.Ordinals.Multiples as Mul
import Sigma.Examples.Alphabets
open Sigma.Examples.Alphabets using (TallySymbol ; bnk ; mrk ; end ; Tally)
import Sigma.Examples.UnaryIncrement as U
import Sigma.Examples.RightWalker as W
import Sigma.Examples.Spinner as Sp
import Sigma.Examples.QueryMachine as Qy
import Sigma.Examples.MarkWalker as Mk

------------------------------------------------------------------------
-- Encoding

code : TallySymbol → ℕ
code bnk = 0
code mrk = 1
code end = 2

codes : List TallySymbol → List ℕ
codes []       = []
codes (s ∷ ss) = code s ∷ codes ss

lengthℕ : List ℕ → ℕ
lengthℕ []      = 0
lengthℕ (_ ∷ l) = suc (lengthℕ l)

window : Tape TallySymbol → List ℕ
window t = lengthℕ (codes (left t)) ∷ codes (left t)
         ++ code (focus t) ∷ lengthℕ (codes (right t)) ∷ codes (right t)

selfcheck-window : window (mkTape [] mrk []) ≡ 0 ∷ 1 ∷ 0 ∷ []
selfcheck-window = refl

selfcheck-codes : codes (mrk ∷ end ∷ []) ≡ 1 ∷ 2 ∷ []
selfcheck-codes = refl

snap : List (List ℕ) → List ℕ
snap []       = []
snap (s ∷ ss) = s ++ snap ss

-- Snapshots at steps 0, 1, ... n-1, in that order.
trace-of : (ℕ → Tape TallySymbol) → ℕ → List ℕ
trace-of f zero    = []
trace-of f (suc n) = trace-of f n ++ window (f n)

------------------------------------------------------------------------
-- The tape reached after `k` steps, for the machines drawn in the README.
--
-- The `nothing` branches are unreachable for the `k` actually used below
-- (they would require the run to have stopped, and the snapshots are taken
-- inside the bound proved in each example).  They return the initial tape
-- so that the definitions stay total.

inc-tape : ℕ → Tape TallySymbol
inc-tape k with U.R.run k (U.scan , U.inp 2)
... | just c  = proj₂ c
... | nothing = U.inp 2

walker-tape-t : ℕ → Tape TallySymbol
walker-tape-t k with W.R.run k W.start
... | just c  = proj₂ c
... | nothing = mkTape [] bnk []

spin-tape : ℕ → Tape TallySymbol
spin-tape k with Sp.R.run k (Sp.spin , mkTape [] bnk [])
... | just c  = proj₂ c
... | nothing = mkTape [] bnk []

q-yes-tape : ℕ → Tape TallySymbol
q-yes-tape k with Qy.R.run Qy.always-yes k (Qy.ask , Qy.input)
... | just c  = proj₂ c
... | nothing = Qy.input

q-no-tape : ℕ → Tape TallySymbol
q-no-tape k with Qy.R.run Qy.always-no k (Qy.ask , Qy.input)
... | just c  = proj₂ c
... | nothing = Qy.input

mark-tape-t : ℕ → Tape TallySymbol
mark-tape-t k with Mk.R.run k Mk.start
... | just c  = proj₂ c
... | nothing = mkTape [] bnk []

------------------------------------------------------------------------
-- The closed terms the figure generator normalises

-- Steps 0 to 4 of the increment machine: it halts on the fourth.
inc-trace : List ℕ
inc-trace = trace-of inc-tape 5

-- Steps 0 to 6 of the right walker: one fresh cell per step.
walker-trace : List ℕ
walker-trace = trace-of walker-tape-t 7

-- The spinner at steps 0, 1 and 1000: the same configuration.
spinner-trace : List ℕ
spinner-trace = window (spin-tape 0) ++ window (spin-tape 1) ++ window (spin-tape 1000)

query-yes-trace : List ℕ
query-yes-trace = trace-of q-yes-tape 3

query-no-trace : List ℕ
query-no-trace = trace-of q-no-tape 3

-- Steps 0 to 5 of the mark walker: cells are marked as the head passes.
mark-trace : List ℕ
mark-trace = trace-of mark-tape-t 6

-- Footprint of the walker after 0, 1, ... 8 steps.
walker-spaces : List ℕ
walker-spaces =
  visited bnk (walker-tape-t 0) ∷ visited bnk (walker-tape-t 1) ∷
  visited bnk (walker-tape-t 2) ∷ visited bnk (walker-tape-t 3) ∷
  visited bnk (walker-tape-t 4) ∷ visited bnk (walker-tape-t 5) ∷
  visited bnk (walker-tape-t 6) ∷ visited bnk (walker-tape-t 7) ∷
  visited bnk (walker-tape-t 8) ∷ []

-- Ordinals below omega^2 as flat (coefficient, finite part) pairs.
pair : Ord<ω² → List ℕ
pair o = proj₁ o ∷ proj₂ o ∷ []

ordinals : List ℕ
ordinals = pair (1ᵒ +ᵒ ωᵒ)     -- 1 + ω = ω
         ++ pair (ωᵒ +ᵒ 1ᵒ)     -- ω + 1 ≠ ω
         ++ pair (ωᵒ +ᵒ ωᵒ)     -- ω + ω = ω·2
         ++ pair ((0 , 3) +ᵒ ωᵒ) -- 3 + ω = ω
         ++ []

-- Finite multiples: ω·3, 1·3, and absorption (2,5)·3 = (6,5).
multiples : List ℕ
multiples = pair (ωᵒ Mul.*ⁿ 3) ++ pair (1ᵒ Mul.*ⁿ 3)
          ++ pair ((2 , 5) Mul.*ⁿ 3) ++ pair ((0 , 3) Mul.*ⁿ 4) ++ []
