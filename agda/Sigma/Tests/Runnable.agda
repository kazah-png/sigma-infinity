------------------------------------------------------------------------
-- Sigma.Tests.Runnable
--
-- Ground tests: every definition below is checked by `refl`, so *compiling
-- this module is running the tests*.  These complement the general
-- theorems (`inc-spec`, `spin-¬halts`) with concrete evaluations of the
-- executable semantics.
--
-- Note what these tests can and cannot show:
--   * they show that the total step function computes the expected ground
--     result for the given inputs;
--   * a test at bound `n` never proves non-halting (that is `spin-¬halts`,
--     a proof about all bounds).
------------------------------------------------------------------------
module Sigma.Tests.Runnable where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Ordinals.OmegaSquared
open import Sigma.Computability.Accelerating
open import Sigma.Examples.Alphabets
import Sigma.Examples.UnaryIncrement as U
import Sigma.Examples.Spinner as Sp
import Sigma.Examples.Erase as E


-- 1. The increment machine halts on two marks after exactly five steps.
test-halts : U.R.run 5 (U.scan , U.inp 2) ≡ nothing
test-halts = refl

-- 2. After four steps it is in the halting state, on the end marker.
test-state : mapMaybe proj₁ (U.R.run 4 (U.scan , U.inp 2)) ≡ just U.halt
test-state = refl

-- 3. ... and the head is on the end marker.
test-focus : mapMaybe (λ c → focus (proj₂ c)) (U.R.run 4 (U.scan , U.inp 2)) ≡ just end
test-focus = refl

-- 4. Three marks have been visited, i.e. the input has been read.
test-left : mapMaybe (λ c → length (left (proj₂ c))) (U.R.run 4 (U.scan , U.inp 2)) ≡ just 3
test-left = refl

-- 5. The spinner has not halted after 64 steps (a bounded observation).
test-spin-64 : Sp.R.run 64 (Sp.spin , mkTape [] bnk []) ≡ just (Sp.spin , mkTape [] bnk [])
test-spin-64 = refl

-- 6. Ordinal arithmetic below omega^2 computes: 1 + ω = ω.
test-ord-1 : 1ᵒ +ᵒ ωᵒ ≡ ωᵒ
test-ord-1 = refl

-- 7. ... but ω + 1 = ω + 1.
test-ord-2 : ωᵒ +ᵒ 1ᵒ ≡ ωᵒ+1
test-ord-2 = refl

-- 8. The example schedule places the third step at finite time 3.
test-schedule : duration discrete 3 ≡ fin 3
test-schedule = refl

------------------------------------------------------------------------
-- 9. The oracle embedding, executed.
--
-- `inc` is embedded into an oracle machine that never queries; even with
-- an oracle that answers `true` to everything, the run is identical.

open import Sigma.Computability.Oracle as Or
open import Sigma.Computability.OracleEmbedding

always-yes : Or.Oracle
always-yes = record { answer = λ _ → true }

module EmbT = Emb Tally
module EmbInc = EmbT.ForMachine U.inc
module ORI = Or.Machine.Run Tally always-yes EmbInc.OM

test-oracle-embed
  : ORI.run 5 (EmbInc.injᶜ (U.scan , U.inp 2)) ≡ nothing
test-oracle-embed = refl

------------------------------------------------------------------------
-- 10. The erasing machine: same shape, different write.

test-erase-halts : E.R.run 5 (E.scan , E.inp 2) ≡ nothing
test-erase-halts = refl

test-erase-focus : mapMaybe (λ c → focus (proj₂ c)) (E.R.run 4 (E.scan , E.inp 2)) ≡ just end
test-erase-focus = refl

-- ... and the visited cells really are blank, not marks.
test-erase-blanks : mapMaybe (λ c → left (proj₂ c)) (E.R.run 4 (E.scan , E.inp 2))
                  ≡ just (replicate 3 bnk)
test-erase-blanks = refl

------------------------------------------------------------------------
-- 11. The omega^2 order as a library `StrictTotalOrder`.
--
-- The same order, consumed through the standard-library interface.

open import Relation.Binary using (StrictTotalOrder)
open import Relation.Nullary.Decidable using (does)

open StrictTotalOrder <ω²-strictTotalOrder using () renaming (_<?_ to _<ω²?_)

test-ord-lt : does ((1 , 0) <ω²? (2 , 0)) ≡ true
test-ord-lt = refl

test-ord-gt : does ((2 , 0) <ω²? (1 , 0)) ≡ false
test-ord-gt = refl

test-ord-eq : does ((1 , 1) <ω²? (1 , 1)) ≡ false
test-ord-eq = refl

------------------------------------------------------------------------
-- 12. Tape equivalence, executed on a concrete tape.
--
-- `moveL (moveR t)` is not the same *record* as `t` (a blank cell is
-- materialised), but it is observationally equal; here we check the
-- observation at a concrete index.

open import Sigma.Computability.TapeEquiv
open import Sigma.Examples.Alphabets

module TE = Equiv bnk

sample-tape : Tape TallySymbol
sample-tape = mkTape (mrk ∷ []) end (mrk ∷ mrk ∷ [])

test-tape-equiv : rightAt bnk (moveL bnk (moveR bnk sample-tape)) 2
                ≡ rightAt bnk sample-tape 2
test-tape-equiv = moveR-moveL-rightAt bnk sample-tape 2

------------------------------------------------------------------------
-- 13. Bounded search for the stopping instant, executed.

open import Sigma.Computability.Search
import Sigma.Machines.Classical as C

module FM = ForMachine (C.Classical.Sys Tally U.inc)

test-first-halt : FM.firstHalt 10 (U.scan , U.inp 2) ≡ just 5
test-first-halt = refl

test-first-halt-under : FM.firstHalt 3 (U.scan , U.inp 2) ≡ nothing
test-first-halt-under = refl

------------------------------------------------------------------------
-- 14. The empty-test decider, executed: one step, in `accept`.

import Sigma.Examples.EmptyTest as E

module ER = C.Classical.Run Tally E.emptyTest

test-empty-accept
  : mapMaybe (λ c → proj₁ c) (ER.run 1 (E.scan , E.nonEmpty 0)) ≡ just E.accept
test-empty-accept = refl

test-empty-reject
  : mapMaybe (λ c → proj₁ c) (ER.run 1 (E.scan , E.emptyWord)) ≡ just E.reject
test-empty-reject = refl

module FME = ForMachine (C.Classical.Sys Tally E.erase)

test-first-halt-erase : FME.firstHalt 10 (E.scan , E.inp 1) ≡ just 4
test-first-halt-erase = refl

------------------------------------------------------------------------
-- 15. Unary addition, executed: `mrk mrk ▢ mrk mrk mrk end` becomes
-- seven marks, and the machine stops after eight steps.

import Sigma.Examples.UnaryAdd as A

test-add
  : A.R.run 8 (A.scan , mkTape [] mrk (mrk ∷ mrk ∷ bnk ∷ mrk ∷ mrk ∷ mrk ∷ end ∷ []))
  ≡ just (A.halt , mkTape (replicate 7 mrk) end [])
test-add = refl

------------------------------------------------------------------------
-- 16. The rewinding machine, executed: two marks on the left, the head
-- on a blank, gives three marks on the right after four steps.

import Sigma.Examples.Rewind as W

test-rewind
  : W.R.run 4 (W.q0 , mkTape (replicate 2 mrk) bnk (end ∷ []))
  ≡ just (W.halt , mkTape [] mrk (replicate 3 mrk ++ end ∷ []))
test-rewind = refl

------------------------------------------------------------------------
-- 17. The round trip, executed: two marks and the end marker, six steps
-- out and back.

import Sigma.Examples.RoundTrip as T

test-roundtrip
  : T.R.run 6 (T.q0 , mkTape [] mrk (mrk ∷ end ∷ []))
  ≡ just (T.halt , mkTape [] bnk (mrk ∷ mrk ∷ end ∷ []))
test-roundtrip = refl

------------------------------------------------------------------------
-- 18-19. The four-symbol machine: dots on both ends of the block.

import Sigma.Examples.MarkEnds as K

test-mark-one
  : K.R.run 3 (K.q0 , mkTape [] K.mark (K.endMark ∷ []))
  ≡ just (K.halt , mkTape [] K.dot (K.endMark ∷ []))
test-mark-one = refl

test-mark-many
  : K.R.run 5 (K.q0 , mkTape [] K.mark (K.mark ∷ K.mark ∷ K.endMark ∷ []))
  ≡ just (K.halt , mkTape (K.mark ∷ K.dot ∷ []) K.dot (K.endMark ∷ []))
test-mark-many = refl

test-tape-equiv-both
  : leftAt bnk (moveR bnk (moveL bnk sample-tape)) 1
  ≡ leftAt bnk sample-tape 1
test-tape-equiv-both = TE.moveR-moveL sample-tape .proj₂ 1

------------------------------------------------------------------------
-- 20-21. The parity decider: one mark is rejected, two are accepted.

import Sigma.Examples.ParityTest as P

test-parity-one : P.R.run 2 (P.qE , P.inp 0) ≡ just (P.rej , mkTape (replicate 1 mrk) end [])
test-parity-one = refl

test-parity-two : P.R.run 3 (P.qE , P.inp 1) ≡ just (P.acc , mkTape (replicate 2 mrk) end [])
test-parity-two = refl

------------------------------------------------------------------------
-- 22-23. Space used by a real run.
--
-- `run-space` is the machine-level version of the footprint bound: the
-- tape of a state reached in `n` steps visits at most `space c + n`
-- cells.  Test 22 checks the measure on a concrete tape, test 23 applies
-- the theorem to an actual run of the increment machine.

import Sigma.Complexity.RunSpace as RS

module USp = RS.ForMachine Tally

test-space-values
  : USp.space (mkTape (mrk ∷ []) mrk (end ∷ [])) ≡ 3
test-space-values = refl

test-space-bound
  : USp.space (mkTape (replicate 3 mrk) end [])
  ≤ USp.space (mkTape [] mrk (mrk ∷ mrk ∷ end ∷ [])) + 4
test-space-bound =
  USp.run-space′ U.inc 4 (U.scan , U.inp 2) run-ok
  where
    run-ok : U.R.run 4 (U.scan , U.inp 2)
           ≡ just (U.halt , mkTape (replicate 3 mrk) end [])
    run-ok = refl

------------------------------------------------------------------------
-- 24-26. The bound of `run-space` is attained.
--
-- The walker writes a fresh blank and steps right at every step, so the
-- footprint of the `n`-step prefix is exactly `space start + n`.

import Sigma.Examples.RightWalker as RW
import Sigma.Complexity.Tightness as RT

test-walker-two
  : RW.R.run 2 RW.start
  ≡ just (RW.walk , mkTape (bnk ∷ bnk ∷ []) bnk [])
test-walker-two = refl

test-walker-space
  : USp.space (mkTape (replicate 4 bnk) bnk []) ≡ 5
test-walker-space = refl

test-walker-attains
  : USp.space (RT.walker-tape 3) ≡ USp.space (mkTape [] bnk []) + 3
test-walker-attains = RT.bound-attained 3

------------------------------------------------------------------------
-- Ordinal addition: strict order embeddings and the absorption boundary.

test-add-order-right-finite : ((2 , 4) +ᵒ (0 , 1)) <ω² ((2 , 4) +ᵒ (0 , 2))
test-add-order-right-finite =
  +ᵒ-monoʳ-< (2 , 4) {q = (0 , 1)} {r = (0 , 2)}
    (inj₂ (refl , s≤s (s≤s z≤n)))

test-add-order-right-cross-limit : ((2 , 4) +ᵒ (0 , 100)) <ω² ((2 , 4) +ᵒ (1 , 0))
test-add-order-right-cross-limit =
  +ᵒ-monoʳ-< (2 , 4) {q = (0 , 100)} {r = (1 , 0)} (inj₁ (s≤s z≤n))

test-add-order-right-leading : ((2 , 4) +ᵒ (1 , 9)) <ω² ((2 , 4) +ᵒ (2 , 0))
test-add-order-right-leading =
  +ᵒ-monoʳ-< (2 , 4) {q = (1 , 9)} {r = (2 , 0)} (inj₁ (s≤s (s≤s z≤n)))

test-add-order-right-tail : ((2 , 4) +ᵒ (3 , 1)) <ω² ((2 , 4) +ᵒ (3 , 2))
test-add-order-right-tail =
  +ᵒ-monoʳ-< (2 , 4) {q = (3 , 1)} {r = (3 , 2)}
    (inj₂ (refl , s≤s (s≤s z≤n)))

test-add-order-right-reflect : (0 , 100) <ω² (1 , 0)
test-add-order-right-reflect =
  +ᵒ-reflectʳ-< (2 , 4) {q = (0 , 100)} {r = (1 , 0)} test-add-order-right-cross-limit

test-add-left-cancel : (3 , 2) ≡ (3 , 2)
test-add-left-cancel = +ᵒ-cancelˡ (2 , 4) {q = (3 , 2)} {r = (3 , 2)} refl

test-add-order-left-leading : ((1 , 9) +ᵒ (0 , 5)) <ω² ((2 , 0) +ᵒ (0 , 5))
test-add-order-left-leading =
  +ᵒ-monoˡ-fin-< 5 {p = (1 , 9)} {q = (2 , 0)} (inj₁ (s≤s (s≤s z≤n)))

test-add-order-left-tail : ((2 , 1) +ᵒ (0 , 5)) <ω² ((2 , 2) +ᵒ (0 , 5))
test-add-order-left-tail =
  +ᵒ-monoˡ-fin-< 5 {p = (2 , 1)} {q = (2 , 2)} (inj₂ (refl , s≤s (s≤s z≤n)))

test-add-order-left-reflect : (2 , 1) <ω² (2 , 2)
test-add-order-left-reflect =
  +ᵒ-reflectˡ-fin-< 5 {p = (2 , 1)} {q = (2 , 2)} test-add-order-left-tail

test-add-right-finite-cancel : (2 , 3) ≡ (2 , 3)
test-add-right-finite-cancel = +ᵒ-cancelʳ-fin 0 {p = (2 , 3)} {q = (2 , 3)} refl

test-add-right-infinite-absorption : ((2 , 1) +ᵒ (3 , 7)) ≡ ((2 , 99) +ᵒ (3 , 7))
test-add-right-infinite-absorption =
  +ᵒ-absorb-tail 2 7 {p = (2 , 1)} {q = (2 , 99)} refl

test-add-right-infinite-leading : 2 ≡ 2
test-add-right-infinite-leading =
  +ᵒ-cancelʳ-inf-lead 2 7 {p = (2 , 1)} {q = (2 , 99)}
    test-add-right-infinite-absorption

-- No strict order or full cancellation in the left argument when the
-- right summand is infinite: different tails have become equal.
test-add-absorbed-bases-distinct : _≢_ {A = Ord<ω²} (2 , 1) (2 , 99)
test-add-absorbed-bases-distinct ()

------------------------------------------------------------------------
-- 27-29. Multiplication by a finite ordinal, below omega^2.
--
-- `_*ⁿ_` is `n` copies added on the right.  Finite ordinals multiply as
-- natural numbers; above the first limit ordinal the finite addends are
-- absorbed, so only the *last* one survives.

import Sigma.Ordinals.Multiples as Mul

test-mult-fin
  : (0 , 3) Mul.*ⁿ 4 ≡ (0 , 12)
test-mult-fin = Mul.*ⁿ-fin 3 4

test-mult-absorb
  : (2 , 5) Mul.*ⁿ 3 ≡ (6 , 5)
test-mult-absorb = Mul.*ⁿ-lead 1 5 2

test-mult-omega
  : ωᵒ Mul.*ⁿ 4 ≡ (4 , 0)
test-mult-omega = Mul.ωᵒ-*ⁿ 4

-- Two successive finite multipliers retain only the last finite tail.
test-mult-nested : ((2 , 5) Mul.*ⁿ 3) Mul.*ⁿ 4 ≡ (24 , 5)
test-mult-nested = refl

test-mult-nested-law : ((2 , 5) Mul.*ⁿ 3) Mul.*ⁿ 4 ≡ (2 , 5) Mul.*ⁿ 12
test-mult-nested-law = Mul.*ⁿ-assoc (2 , 5) 3 4

test-mult-nested-zero : ((2 , 5) Mul.*ⁿ 3) Mul.*ⁿ 0 ≡ (0 , 0)
test-mult-nested-zero = refl

test-mult-sum-counterexample
  : ¬ (((ωᵒ +ᵒ 1ᵒ) Mul.*ⁿ 2) ≡ (ωᵒ Mul.*ⁿ 2) +ᵒ (1ᵒ Mul.*ⁿ 2))
test-mult-sum-counterexample = Mul.*ⁿ-¬distribʳ


-- Strict order is preserved and reflected in both arguments under the
-- respective positivity hypotheses; exercise finite, infinite and mixed
-- bases, including equality of the leading omega coefficient.
test-mult-order-finite : ((0 , 2) Mul.*ⁿ 3) <ω² ((0 , 3) Mul.*ⁿ 3)
test-mult-order-finite =
  Mul.*ⁿ-monoˡ-< {p = (0 , 2)} {q = (0 , 3)} 2 (inj₂ (refl , s≤s (s≤s (s≤s z≤n))))

test-mult-order-mixed : ((0 , 9) Mul.*ⁿ 2) <ω² ((1 , 0) Mul.*ⁿ 2)
test-mult-order-mixed =
  Mul.*ⁿ-monoˡ-< {p = (0 , 9)} {q = (1 , 0)} 1 (inj₁ (s≤s z≤n))

test-mult-order-leading : ((1 , 9) Mul.*ⁿ 2) <ω² ((2 , 0) Mul.*ⁿ 2)
test-mult-order-leading =
  Mul.*ⁿ-monoˡ-< {p = (1 , 9)} {q = (2 , 0)} 1 (inj₁ (s≤s (s≤s z≤n)))

test-mult-order-tail : ((2 , 1) Mul.*ⁿ 3) <ω² ((2 , 2) Mul.*ⁿ 3)
test-mult-order-tail =
  Mul.*ⁿ-monoˡ-< {p = (2 , 1)} {q = (2 , 2)} 2 (inj₂ (refl , s≤s (s≤s z≤n)))

test-mult-order-reflection : (2 , 1) <ω² (2 , 2)
test-mult-order-reflection =
  Mul.*ⁿ-reflectˡ-< {p = (2 , 1)} {q = (2 , 2)} 2 test-mult-order-tail

test-mult-order-index-zero : ((1 , 5) Mul.*ⁿ 0) <ω² ((1 , 5) Mul.*ⁿ 2)
test-mult-order-index-zero =
  Mul.*ⁿ-monoʳ-< {p = (1 , 5)} {m = 0} {n = 2} (inj₁ (s≤s z≤n)) (s≤s z≤n)

test-mult-order-index-positive : ((2 , 5) Mul.*ⁿ 1) <ω² ((2 , 5) Mul.*ⁿ 3)
test-mult-order-index-positive =
  Mul.*ⁿ-monoʳ-< {p = (2 , 5)} {m = 1} {n = 3} (inj₁ (s≤s z≤n)) (s≤s (s≤s z≤n))

test-mult-order-index-reflection : 1 < 3
test-mult-order-index-reflection =
  Mul.*ⁿ-reflectʳ-< {p = (0 , 2)} {m = 1} {n = 3}
    (inj₂ (refl , s≤s z≤n)) (inj₂ (refl , s≤s (s≤s (s≤s z≤n))))

-- The positivity conditions are necessary, not merely convenient.
test-mult-order-zero-factor : ((1 , 1) Mul.*ⁿ 0) ≡ ((2 , 0) Mul.*ⁿ 0)
test-mult-order-zero-factor = refl

test-mult-order-zero-base : (Mul.0ᵒ Mul.*ⁿ 1) ≡ (Mul.0ᵒ Mul.*ⁿ 3)
test-mult-order-zero-base = refl


------------------------------------------------------------------------
-- 30-32. The query machine: the oracle answer reaches the tape.
--
-- `always-yes` writes a mark in the cell under the head, `always-no` writes
-- a blank, and after a third step the machine has halted.

import Sigma.Examples.QueryMachine as Qy

test-query-yes
  : Qy.R.run Qy.always-yes 2 (Qy.ask , Qy.input)
  ≡ just (Qy.stop , mkTape (mrk ∷ mrk ∷ []) mrk [])
test-query-yes = refl

test-query-no
  : Qy.R.run Qy.always-no 2 (Qy.ask , Qy.input)
  ≡ just (Qy.stop , mkTape (mrk ∷ mrk ∷ []) bnk [])
test-query-no = refl

test-query-halt
  : Qy.R.run Qy.always-yes 3 (Qy.ask , Qy.input) ≡ nothing
test-query-halt = refl

------------------------------------------------------------------------
-- 33. Space is bounded by the halting time.
--
-- The increment machine halts on two marks after four steps, and the
-- footprint never exceeds `space c + 4`.

module URun = USp.ForRun U.inc

test-space-≤-time
  : USp.space (mkTape (replicate 3 mrk) end [])
  ≤ USp.space (mkTape [] mrk (mrk ∷ mrk ∷ end ∷ [])) + 4
test-space-≤-time =
  URun.space-≤-time {n = 4} {c = U.scan , U.inp 2}
    ( (U.halt , mkTape (replicate 3 mrk) end []) , refl , refl )

------------------------------------------------------------------------
-- 34-35. The mark walker: exact prefix, and a cell that stays marked.
--
-- The limit of this trace is *not* a tape (`MarkWalker.no-finite-limit`,
-- a proof, not a test); these two check the finite side concretely.

import Sigma.Examples.MarkWalker as MW

test-mark-run
  : MW.R.run 3 MW.start ≡ just (MW.walk , mkTape (mrk ∷ mrk ∷ mrk ∷ []) bnk [])
test-mark-run = refl

test-mark-cell
  : leftAt bnk (MW.tape 3) 3 ≡ mrk
test-mark-cell = MW.cell-mark 3 2 (s≤s (s≤s (s≤s z≤n)))

------------------------------------------------------------------------
-- Constructive right differences and the limit fundamental sequence.

test-difference-equal :
  proj₁ (+ᵒ-right-difference {p = (2 , 7)} {q = (2 , 7)} (inj₂ refl)) ≡ (0 , 0)
test-difference-equal = refl

test-difference-finite :
  proj₁ (+ᵒ-right-difference {p = (2 , 3)} {q = (2 , 7)}
    (inj₁ (inj₂ (refl , s≤s (s≤s (s≤s (s≤s z≤n))))))) ≡ (0 , 4)
test-difference-finite = refl

test-difference-cross-limit :
  proj₁ (+ᵒ-right-difference {p = (2 , 99)} {q = (5 , 7)}
    (inj₁ (inj₁ (s≤s (s≤s (s≤s z≤n)))))) ≡ (3 , 7)
test-difference-cross-limit = refl

test-difference-finite-base :
  proj₁ (+ᵒ-right-difference {p = (0 , 99)} {q = (1 , 0)}
    (inj₁ (inj₁ (s≤s z≤n)))) ≡ (1 , 0)
test-difference-finite-base = refl

test-difference-witness : (2 , 99) +ᵒ (3 , 7) ≡ (5 , 7)
test-difference-witness =
  proj₂ (+ᵒ-right-difference {p = (2 , 99)} {q = (5 , 7)}
    (inj₁ (inj₁ (s≤s (s≤s (s≤s z≤n))))))

test-difference-unique : (3 , 7) ≡ (3 , 7)
test-difference-unique =
  +ᵒ-right-difference-unique {p = (2 , 99)} {q = (5 , 7)}
    {r = (3 , 7)} {s = (3 , 7)} refl test-difference-witness

test-difference-order : (2 , 99) <ω² (5 , 7) ⊎ (2 , 99) ≡ (5 , 7)
test-difference-order =
  +ᵒ-right-difference-order {p = (2 , 99)} {q = (5 , 7)} {r = (3 , 7)}
    test-difference-witness

test-difference-reverse-impossible : ∀ r → ¬ ((2 , 0) +ᵒ r ≡ (1 , 99))
test-difference-reverse-impossible r eq
  with +ᵒ-right-difference-order {p = (2 , 0)} {q = (1 , 99)} {r = r} eq
... | inj₁ (inj₁ (s≤s ()))
... | inj₁ (inj₂ (() , _))
... | inj₂ ()

test-fs-below : (2 , 99) <ω² (3 , 0)
test-fs-below = fs-below 2 99

test-fs-increasing : (2 , 99) <ω² (2 , 100)
test-fs-increasing = fs-increasing 2 99

test-fs-cofinal-lower-block :
  proj₁ (fs-cofinal {a = 2} {p = (1 , 99)}
    (inj₁ (s≤s (s≤s z≤n)))) ≡ 0
test-fs-cofinal-lower-block = refl

test-fs-cofinal-same-block :
  proj₁ (fs-cofinal {a = 2} {p = (2 , 7)}
    (inj₁ (s≤s (s≤s (s≤s z≤n))))) ≡ 8
test-fs-cofinal-same-block = refl

test-add-noncomm : ¬ (∀ (p q : Ord<ω²) → p +ᵒ q ≡ q +ᵒ p)
test-add-noncomm = +ᵒ-¬comm

------------------------------------------------------------------------
-- Finite quotient / ordinal remainder for positive leading divisors.

test-div-zero :
  Mul.division-components (Mul.*ⁿ-divide-infinite 1 5 (0 , 0)) ≡ (0 , (0 , 0))
test-div-zero = refl

test-div-finite-tail :
  Mul.division-components (Mul.*ⁿ-divide-infinite 1 5 (0 , 99)) ≡ (0 , (0 , 99))
test-div-finite-tail = refl

test-div-below-same-lead :
  Mul.division-components (Mul.*ⁿ-divide-infinite 1 5 (2 , 4)) ≡ (0 , (2 , 4))
test-div-below-same-lead = refl

test-div-one :
  Mul.division-components (Mul.*ⁿ-divide-infinite 1 5 (2 , 5)) ≡ (1 , (0 , 0))
test-div-one = refl

test-div-exact :
  Mul.division-components (Mul.*ⁿ-divide-infinite 1 5 (4 , 5)) ≡ (2 , (0 , 0))
test-div-exact = refl

-- A dividend with the leading coefficient of the next multiple but a
-- smaller tail must stay in the previous block.
test-div-prev-block :
  Mul.division-components (Mul.*ⁿ-divide-infinite 1 5 (4 , 1)) ≡ (1 , (2 , 1))
test-div-prev-block = refl

test-div-finite-remainder :
  Mul.division-components (Mul.*ⁿ-divide-infinite 1 5 (4 , 9)) ≡ (2 , (0 , 4))
test-div-finite-remainder = refl

test-div-infinite-remainder :
  Mul.division-components (Mul.*ⁿ-divide-infinite 1 5 (5 , 3)) ≡ (2 , (1 , 3))
test-div-infinite-remainder = refl

test-div-omega :
  Mul.division-components (Mul.*ⁿ-divide-infinite 0 0 (3 , 7)) ≡ (3 , (0 , 7))
test-div-omega = refl

test-div-more-copies :
  Mul.division-components (Mul.*ⁿ-divide-infinite 2 9 (12 , 0)) ≡ (3 , (3 , 0))
test-div-more-copies = refl

test-div-witness :
  ((2 , 5) Mul.*ⁿ 2) +ᵒ (1 , 3) ≡ (5 , 3)
test-div-witness = Mul.equation (Mul.*ⁿ-divide-infinite 1 5 (5 , 3))

test-div-bound : (2 , 1) <ω² (2 , 5)
test-div-bound = Mul.bounded (Mul.*ⁿ-divide-infinite 1 5 (4 , 1))

test-div-unique :
  Mul.quotient (Mul.*ⁿ-divide-infinite 1 5 (4 , 1)) ≡ 1
  × Mul.remainder (Mul.*ⁿ-divide-infinite 1 5 (4 , 1)) ≡ (2 , 1)
test-div-unique =
  Mul.*ⁿ-division-unique (inj₁ (s≤s z≤n))
    (Mul.*ⁿ-divide-infinite 1 5 (4 , 1))
    (Mul.division 1 (2 , 1) (inj₂ (refl , s≤s (s≤s z≤n))) refl)

-- Uniqueness is also available for a finite divisor when a solution exists.
test-div-finite-unique : 2 ≡ 2 × (0 , 1) ≡ (0 , 1)
test-div-finite-unique =
  Mul.*ⁿ-division-unique {p = (0 , 3)} {q = (0 , 7)}
    (inj₂ (refl , s≤s z≤n))
    (Mul.division 2 (0 , 1) (inj₂ (refl , s≤s (s≤s z≤n))) refl)
    (Mul.division 2 (0 , 1) (inj₂ (refl , s≤s (s≤s z≤n))) refl)

test-div-fin-no-infinite : ¬ Mul.FiniteDivision (0 , 3) (1 , 0)
test-div-fin-no-infinite = Mul.*ⁿ-no-fin-div-inf 3 0 0

test-mult-left-successor :
  (2 , 5) +ᵒ ((2 , 5) Mul.*ⁿ 3) ≡ (2 , 5) Mul.*ⁿ 4
test-mult-left-successor = Mul.*ⁿ-sucˡ (2 , 5) 3

------------------------------------------------------------------------
-- Complete finite-quotient decision across the finite/infinite split.

test-div-fin-zero :
  Mul.division-components (Mul.*ⁿ-divide-finite 2 0) ≡ (0 , (0 , 0))
test-div-fin-zero = refl

test-div-fin-below :
  Mul.division-components (Mul.*ⁿ-divide-finite 8 7) ≡ (0 , (0 , 7))
test-div-fin-below = refl

test-div-fin-unit :
  Mul.division-components (Mul.*ⁿ-divide-finite 0 29) ≡ (29 , (0 , 0))
test-div-fin-unit = refl

test-div-fin-equal :
  Mul.division-components (Mul.*ⁿ-divide-finite 6 7) ≡ (1 , (0 , 0))
test-div-fin-equal = refl

test-div-fin-exact :
  Mul.division-components (Mul.*ⁿ-divide-finite 4 35) ≡ (7 , (0 , 0))
test-div-fin-exact = refl

test-div-fin-remainder :
  Mul.division-components (Mul.*ⁿ-divide-finite 6 48) ≡ (6 , (0 , 6))
test-div-fin-remainder = refl

test-div-fin-large :
  Mul.division-components (Mul.*ⁿ-divide-finite 96 12345) ≡ (127 , (0 , 26))
test-div-fin-large = refl

test-div-fin-equation :
  ((0 , 7) Mul.*ⁿ 6) +ᵒ (0 , 6) ≡ (0 , 48)
test-div-fin-equation = Mul.equation (Mul.*ⁿ-divide-finite 6 48)

test-div-fin-bound : (0 , 6) <ω² (0 , 7)
test-div-fin-bound = Mul.bounded (Mul.*ⁿ-divide-finite 6 48)

test-div-fin-computed-unique :
  Mul.quotient (Mul.*ⁿ-divide-finite 2 7) ≡ 2
  × Mul.remainder (Mul.*ⁿ-divide-finite 2 7) ≡ (0 , 1)
test-div-fin-computed-unique =
  Mul.*ⁿ-division-unique (inj₂ (refl , s≤s z≤n))
    (Mul.*ⁿ-divide-finite 2 7)
    (Mul.division 2 (0 , 1) (inj₂ (refl , s≤s (s≤s z≤n))) refl)

test-div-zero-no-zero : ¬ Mul.FiniteDivision (0 , 0) (0 , 0)
test-div-zero-no-zero = Mul.*ⁿ-no-div-zero (0 , 0)

test-div-zero-no-inf : ¬ Mul.FiniteDivision (0 , 0) (3 , 5)
test-div-zero-no-inf = Mul.*ⁿ-no-div-zero (3 , 5)

test-div-decision-zero-zero :
  Mul.finite-division-components (0 , 0) (0 , 0) ≡ nothing
test-div-decision-zero-zero = refl

test-div-decision-zero-positive :
  Mul.finite-division-components (0 , 0) (0 , 3) ≡ nothing
test-div-decision-zero-positive = refl

test-div-decision-zero-infinite :
  Mul.finite-division-components (0 , 0) (1 , 3) ≡ nothing
test-div-decision-zero-infinite = refl

test-div-decision-finite-infinite :
  Mul.finite-division-components (0 , 2) (1 , 0) ≡ nothing
test-div-decision-finite-infinite = refl

test-div-decision-finite-finite :
  Mul.finite-division-components (0 , 7) (0 , 48) ≡ just (6 , (0 , 6))
test-div-decision-finite-finite = refl

test-div-decision-infinite-finite :
  Mul.finite-division-components (1 , 8) (0 , 99) ≡ just (0 , (0 , 99))
test-div-decision-infinite-finite = refl

test-div-decision-infinite-infinite :
  Mul.finite-division-components (2 , 5) (4 , 1) ≡ just (1 , (2 , 1))
test-div-decision-infinite-infinite = refl

------------------------------------------------------------------------
-- Quotient floor bounds and the converse construction.

import Data.Nat.Properties as Nat

test-div-lower-exact : (0 , 35) <ω² (0 , 35) ⊎ (0 , 35) ≡ (0 , 35)
test-div-lower-exact = Mul.*ⁿ-division-lower (Mul.*ⁿ-divide-finite 4 35)

test-div-lower-previous-block : (2 , 5) <ω² (4 , 1) ⊎ (2 , 5) ≡ (4 , 1)
test-div-lower-previous-block =
  Mul.*ⁿ-division-lower (Mul.*ⁿ-divide-infinite 1 5 (4 , 1))

test-div-upper-finite : (0 , 48) <ω² (0 , 49)
test-div-upper-finite = Mul.*ⁿ-division-upper (Mul.*ⁿ-divide-finite 6 48)

test-div-upper-previous-block : (4 , 1) <ω² (4 , 5)
test-div-upper-previous-block =
  Mul.*ⁿ-division-upper (Mul.*ⁿ-divide-infinite 1 5 (4 , 1))

test-div-upper-zero-index : (0 , 99) <ω² (1 , 8)
test-div-upper-zero-index =
  Mul.*ⁿ-division-upper (Mul.*ⁿ-divide-infinite 0 8 (0 , 99))

-- Construct independent witnesses from floor intervals, not from either
-- algorithm. In particular the infinite remainder is not a natural tail.
from-bounds-finite : Σ (Mul.FiniteDivision (0 , 7) (0 , 48))
                       (λ d → Mul.quotient d ≡ 6)
from-bounds-finite = Mul.*ⁿ-division-from-bounds (0 , 7) (0 , 48) 6
  (inj₁ (inj₂ (refl , Nat.m≤m+n 43 5)))
  (inj₂ (refl , Nat.≤-refl))

from-bounds-previous : Σ (Mul.FiniteDivision (2 , 5) (4 , 1))
                         (λ d → Mul.quotient d ≡ 1)
from-bounds-previous = Mul.*ⁿ-division-from-bounds (2 , 5) (4 , 1) 1
  (inj₁ (inj₁ (s≤s (s≤s (s≤s z≤n)))))
  (inj₂ (refl , Nat.m≤m+n 2 3))

from-bounds-exact : Σ (Mul.FiniteDivision (2 , 5) (6 , 5))
                      (λ d → Mul.quotient d ≡ 3)
from-bounds-exact = Mul.*ⁿ-division-from-bounds (2 , 5) (6 , 5) 3
  (inj₂ refl)
  (inj₁ (Nat.m≤m+n 7 1))

from-bounds-zero : Σ (Mul.FiniteDivision (1 , 8) (0 , 99))
                     (λ d → Mul.quotient d ≡ 0)
from-bounds-zero = Mul.*ⁿ-division-from-bounds (1 , 8) (0 , 99) 0
  (inj₁ (inj₂ (refl , s≤s z≤n))) (inj₁ (s≤s z≤n))

test-div-floor-finite : Mul.division-components (proj₁ from-bounds-finite) ≡ (6 , (0 , 6))
test-div-floor-finite = refl

test-div-floor-previous : Mul.division-components (proj₁ from-bounds-previous) ≡ (1 , (2 , 1))
test-div-floor-previous = refl

test-div-floor-exact : Mul.division-components (proj₁ from-bounds-exact) ≡ (3 , (0 , 0))
test-div-floor-exact = refl

test-div-floor-zero : Mul.division-components (proj₁ from-bounds-zero) ≡ (0 , (0 , 99))
test-div-floor-zero = refl

test-div-floor-index : Mul.quotient (proj₁ from-bounds-previous) ≡ 1
test-div-floor-index = proj₂ from-bounds-previous

test-div-floor-unique :
  Mul.quotient (proj₁ from-bounds-previous) ≡ Mul.quotient (Mul.*ⁿ-divide-infinite 1 5 (4 , 1))
  × Mul.remainder (proj₁ from-bounds-previous) ≡ Mul.remainder (Mul.*ⁿ-divide-infinite 1 5 (4 , 1))
test-div-floor-unique =
  Mul.*ⁿ-division-unique (Mul.*ⁿ-division-positive (proj₁ from-bounds-previous))
    (proj₁ from-bounds-previous) (Mul.*ⁿ-divide-infinite 1 5 (4 , 1))

test-div-positive-finite : Mul.0ᵒ <ω² (0 , 7)
test-div-positive-finite = Mul.*ⁿ-division-positive (proj₁ from-bounds-finite)

test-div-positive-infinite : Mul.0ᵒ <ω² (2 , 5)
test-div-positive-infinite = Mul.*ⁿ-division-positive (proj₁ from-bounds-previous)

test-div-index-order : (4 , 1) <ω² (6 , 5)
test-div-index-order = Mul.*ⁿ-division-index-< (proj₁ from-bounds-previous)
  (proj₁ from-bounds-exact) (s≤s (s≤s z≤n))

test-div-mono-cross-boundary : 1 ≤ 2
test-div-mono-cross-boundary = Mul.*ⁿ-division-mono (proj₁ from-bounds-previous)
  (Mul.*ⁿ-divide-infinite 1 5 (4 , 5)) (inj₁ (inj₂ (refl , s≤s (s≤s z≤n))))

test-div-mono-same-block : 6 ≤ 6
test-div-mono-same-block = Mul.*ⁿ-division-mono (Mul.*ⁿ-divide-finite 6 42)
  (proj₁ from-bounds-finite)
  (inj₁ (inj₂ (refl , Nat.m≤m+n 43 5)))

test-div-mono-equal : 1 ≤ 1
test-div-mono-equal = Mul.*ⁿ-division-mono (proj₁ from-bounds-previous)
  (Mul.*ⁿ-divide-infinite 1 5 (4 , 1)) (inj₂ refl)

------------------------------------------------------------------------
-- Fixed-divisor division is a lexicographic representation of the
-- dividend, including comparisons inside a block with infinite remainders.

division-previous-start : Mul.FiniteDivision (2 , 5) (4 , 0)
division-previous-start = Mul.division 1 (2 , 0)
  (inj₂ (refl , s≤s z≤n)) refl

division-boundary : Mul.FiniteDivision (2 , 5) (4 , 5)
division-boundary = Mul.division 2 (0 , 0)
  (inj₁ (s≤s z≤n)) refl

test-div-remainder-finite-order : (0 , 42) <ω² (0 , 48)
test-div-remainder-finite-order =
  Mul.*ⁿ-division-remainder-< (Mul.*ⁿ-divide-finite 6 42)
    (proj₁ from-bounds-finite) refl (inj₂ (refl , s≤s z≤n))

test-div-remainder-finite-reflect : (0 , 0) <ω² (0 , 6)
test-div-remainder-finite-reflect =
  Mul.*ⁿ-division-remainder-reflect (Mul.*ⁿ-divide-finite 6 42)
    (proj₁ from-bounds-finite) refl test-div-remainder-finite-order

test-div-remainder-infinite-order : (4 , 0) <ω² (4 , 1)
test-div-remainder-infinite-order =
  Mul.*ⁿ-division-remainder-< division-previous-start
    (proj₁ from-bounds-previous) refl (inj₂ (refl , s≤s z≤n))

test-div-remainder-infinite-reflect : (2 , 0) <ω² (2 , 1)
test-div-remainder-infinite-reflect =
  Mul.*ⁿ-division-remainder-reflect division-previous-start
    (proj₁ from-bounds-previous) refl test-div-remainder-infinite-order

test-div-lex-same-block : (4 , 0) <ω² (4 , 1)
test-div-lex-same-block =
  Mul.*ⁿ-division-lex-< division-previous-start (proj₁ from-bounds-previous)
    (inj₂ (refl , test-div-remainder-infinite-reflect))

test-div-lex-next-block : (4 , 1) <ω² (4 , 5)
test-div-lex-next-block =
  Mul.*ⁿ-division-lex-< (proj₁ from-bounds-previous) division-boundary
    (inj₁ (s≤s (s≤s z≤n)))

test-div-remainder-reset :
  Mul.remainder division-boundary <ω² Mul.remainder (proj₁ from-bounds-previous)
test-div-remainder-reset = inj₁ (s≤s z≤n)

-- Inspect the actual branch produced by the constructive reflection.
-- true means the quotient increased; false means only the remainder did.
division-order-branch : ∀ {A B : Set} → A ⊎ B → Bool
division-order-branch (inj₁ _) = true
division-order-branch (inj₂ _) = false

test-div-lex-reflect-same :
  division-order-branch (Mul.*ⁿ-division-lex-reflect division-previous-start
    (proj₁ from-bounds-previous) test-div-lex-same-block) ≡ false
test-div-lex-reflect-same = refl

test-div-lex-reflect-cross :
  division-order-branch (Mul.*ⁿ-division-lex-reflect (proj₁ from-bounds-previous)
    division-boundary test-div-lex-next-block) ≡ true
test-div-lex-reflect-cross = refl

test-div-lex-equal-components :
  Mul.quotient division-boundary ≡ Mul.quotient (Mul.*ⁿ-divide-infinite 1 5 (4 , 5))
  × Mul.remainder division-boundary ≡ Mul.remainder (Mul.*ⁿ-divide-infinite 1 5 (4 , 5))
test-div-lex-equal-components =
  Mul.*ⁿ-division-equal-components division-boundary
    (Mul.*ⁿ-divide-infinite 1 5 (4 , 5)) refl

test-div-lex-components-equal : (4 , 5) ≡ (4 , 5)
test-div-lex-components-equal =
  Mul.*ⁿ-division-components-equal division-boundary
    (Mul.*ⁿ-divide-infinite 1 5 (4 , 5)) test-div-lex-equal-components

test-div-remainder-zero-index : (0 , 99) <ω² (1 , 0)
test-div-remainder-zero-index =
  Mul.*ⁿ-division-remainder-< (Mul.*ⁿ-divide-infinite 1 5 (0 , 99))
    (Mul.*ⁿ-divide-infinite 1 5 (1 , 0)) refl (inj₁ (s≤s z≤n))

test-div-remainder-zero-index-reflect : (0 , 99) <ω² (1 , 0)
test-div-remainder-zero-index-reflect =
  Mul.*ⁿ-division-remainder-reflect (Mul.*ⁿ-divide-infinite 1 5 (0 , 99))
    (Mul.*ⁿ-divide-infinite 1 5 (1 , 0)) refl test-div-remainder-zero-index

------------------------------------------------------------------------
-- Left translation by a fixed multiple, including a zero index
-- and an infinite remainder which absorbs the multiple's finite tail.

shifted-finite : Mul.FiniteDivision (0 , 7) (0 , 69)
shifted-finite = Mul.*ⁿ-division-shift 3 (proj₁ from-bounds-finite)

shifted-infinite : Mul.FiniteDivision (2 , 5) (10 , 1)
shifted-infinite = Mul.*ⁿ-division-shift 3 (proj₁ from-bounds-previous)

test-shift-finite : Mul.division-components shifted-finite ≡ (9 , (0 , 6))
test-shift-finite = refl

test-shift-infinite : Mul.division-components shifted-infinite ≡ (4 , (2 , 1))
test-shift-infinite = refl

test-shift-zero : Mul.division-components
  (Mul.*ⁿ-division-shift 0 division-boundary) ≡ (2 , (0 , 0))
test-shift-zero = refl

test-shift-zero-index : Mul.division-components
  (Mul.*ⁿ-division-shift 2 (Mul.*ⁿ-divide-infinite 1 5 (0 , 99))) ≡ (2 , (0 , 99))
test-shift-zero-index = refl

test-shift-exact-boundary : Mul.division-components
  (Mul.*ⁿ-division-shift 1 division-boundary) ≡ (3 , (0 , 0))
test-shift-exact-boundary = refl

test-shift-finite-independent :
  9 ≡ Mul.quotient (Mul.*ⁿ-divide-finite 6 69)
  × (0 , 6) ≡ Mul.remainder (Mul.*ⁿ-divide-finite 6 69)
test-shift-finite-independent =
  Mul.*ⁿ-division-shift-components 3 (proj₁ from-bounds-finite)
    (Mul.*ⁿ-divide-finite 6 69)

test-shift-infinite-independent :
  4 ≡ Mul.quotient (Mul.*ⁿ-divide-infinite 1 5 (10 , 1))
  × (2 , 1) ≡ Mul.remainder (Mul.*ⁿ-divide-infinite 1 5 (10 , 1))
test-shift-infinite-independent =
  Mul.*ⁿ-division-shift-components 3 (proj₁ from-bounds-previous)
    (Mul.*ⁿ-divide-infinite 1 5 (10 , 1))

unshifted-infinite : Mul.FiniteDivision (2 , 5) (4 , 1)
unshifted-infinite = proj₁
  (Mul.*ⁿ-division-unshift {p = (2 , 5)} {q = (4 , 1)} 3 1
    (Mul.*ⁿ-divide-infinite 1 5 (10 , 1)) refl)

test-unshift-infinite : Mul.division-components unshifted-infinite ≡ (1 , (2 , 1))
test-unshift-infinite = refl

test-unshift-finite : Mul.division-components
  (proj₁ (Mul.*ⁿ-division-unshift {p = (0 , 7)} {q = (0 , 48)} 3 6
    (Mul.*ⁿ-divide-finite 6 69) refl)) ≡ (6 , (0 , 6))
test-unshift-finite = refl

test-unshift-zero-index : Mul.division-components
  (proj₁ (Mul.*ⁿ-division-unshift {p = (2 , 5)} {q = (0 , 0)} 3 0
    (Mul.*ⁿ-divide-infinite 1 5 (6 , 5)) refl)) ≡ (0 , (0 , 0))
test-unshift-zero-index = refl

------------------------------------------------------------------------
-- Carrying a divided remainder through arbitrary right addition.

appended-finite : Mul.FiniteDivision (0 , 7) (0 , 56)
appended-finite = Mul.*ⁿ-division-append (0 , 8)
  (proj₁ from-bounds-finite) (Mul.*ⁿ-divide-finite 6 14)

appended-infinite : Mul.FiniteDivision (2 , 5) (5 , 3)
appended-infinite = Mul.*ⁿ-division-append (1 , 3)
  (proj₁ from-bounds-previous) (Mul.*ⁿ-divide-infinite 1 5 (3 , 3))

test-append-finite-exact : Mul.division-components appended-finite ≡ (8 , (0 , 0))
test-append-finite-exact = refl

test-append-finite-carry : Mul.division-components
  (Mul.*ⁿ-division-append (0 , 2)
    (proj₁ from-bounds-finite) (Mul.*ⁿ-divide-finite 6 8)) ≡ (7 , (0 , 1))
test-append-finite-carry = refl

test-append-infinite-absorption : Mul.division-components appended-infinite ≡ (2 , (1 , 3))
test-append-infinite-absorption = refl

test-append-infinite-boundary : Mul.division-components
  (Mul.*ⁿ-division-append (0 , 4)
    (proj₁ from-bounds-previous) (Mul.*ⁿ-divide-infinite 1 5 (2 , 5))) ≡ (2 , (0 , 0))
test-append-infinite-boundary = refl

test-append-zero-term : Mul.division-components
  (Mul.*ⁿ-division-append (0 , 0)
    (proj₁ from-bounds-previous) (Mul.*ⁿ-divide-infinite 1 5 (2 , 1))) ≡ (1 , (2 , 1))
test-append-zero-term = refl

test-append-zero-quotient : Mul.division-components
  (Mul.*ⁿ-division-append (4 , 9)
    (Mul.*ⁿ-divide-infinite 1 5 (0 , 0)) (Mul.*ⁿ-divide-infinite 1 5 (4 , 9))) ≡ (2 , (0 , 4))
test-append-zero-quotient = refl

test-append-components-independent :
  2 ≡ Mul.quotient (Mul.*ⁿ-divide-infinite 1 5 (5 , 3))
  × (1 , 3) ≡ Mul.remainder (Mul.*ⁿ-divide-infinite 1 5 (5 , 3))
test-append-components-independent = Mul.*ⁿ-division-append-components (1 , 3)
  (proj₁ from-bounds-previous) (Mul.*ⁿ-divide-infinite 1 5 (3 , 3))
  (Mul.*ⁿ-divide-infinite 1 5 (5 , 3))

unappended-infinite : Mul.FiniteDivision (2 , 5) (3 , 3)
unappended-infinite = proj₁ (Mul.*ⁿ-division-unappend (1 , 3)
  (proj₁ from-bounds-previous) (Mul.*ⁿ-divide-infinite 1 5 (5 , 3)))

test-unappend-infinite : Mul.division-components unappended-infinite ≡ (1 , (1 , 3))
test-unappend-infinite = refl

test-unappend-finite : Mul.division-components
  (proj₁ (Mul.*ⁿ-division-unappend (0 , 8)
    (proj₁ from-bounds-finite) (Mul.*ⁿ-divide-finite 6 56))) ≡ (2 , (0 , 0))
test-unappend-finite = refl

test-unappend-zero-carry : Mul.division-components
  (proj₁ (Mul.*ⁿ-division-unappend (0 , 0)
    (proj₁ from-bounds-previous) (Mul.*ⁿ-divide-infinite 1 5 (4 , 1)))) ≡ (0 , (2 , 1))
test-unappend-zero-carry = refl

test-append-refutation : ¬ Mul.FiniteDivision (0 , 7) (1 , 0)
test-append-refutation = Mul.*ⁿ-division-append-refute (1 , 0)
  (proj₁ from-bounds-finite) (Mul.*ⁿ-no-fin-div-inf 7 0 0)
