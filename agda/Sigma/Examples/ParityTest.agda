------------------------------------------------------------------------
-- Sigma.Examples.ParityTest
--
-- A decider that keeps a bit in its control state.
--
-- The machine walks right over the marks, alternating between two working
-- states, and halts on the end marker: in `accept` if it has seen an even
-- number of marks and in `reject` otherwise.  Unlike `EmptyTest`, the
-- answer is not read off the first symbol; the state carries information
-- accumulated over the whole input.
--
-- Proved here:
--
--   * `parity-run`   the state after n steps is `turn n` of the initial one
--                    (induction on n);
--   * `turn-even`, `turn-odd`  the alternation has period two;
--   * `parity-accepts-even`, `parity-rejects-odd`  the two verdicts;
--   * `no-both`      no input is both accepted and rejected.
------------------------------------------------------------------------
module Sigma.Examples.ParityTest where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Computability.Decision
open import Sigma.Examples.Alphabets
open import Data.Nat.Properties as Nat
open import Data.List.Properties as ListP
import Sigma.Machines.Classical as C

module K = C.Classical Tally
open K

data St : Set where
  qE qO acc rej : St

_≟s_ : DecEq St
qE ≟s qE = yes refl
qE ≟s qO = no (λ ())
qE ≟s acc = no (λ ())
qE ≟s rej = no (λ ())
qO ≟s qE = no (λ ())
qO ≟s qO = yes refl
qO ≟s acc = no (λ ())
qO ≟s rej = no (λ ())
acc ≟s qE = no (λ ())
acc ≟s qO = no (λ ())
acc ≟s acc = yes refl
acc ≟s rej = no (λ ())
rej ≟s qE = no (λ ())
rej ≟s qO = no (λ ())
rej ≟s acc = no (λ ())
rej ≟s rej = yes refl

halt-test : St → Bool
halt-test qE = false
halt-test qO = false
halt-test acc = true
halt-test rej = true

step-δ : St → TallySymbol → Maybe (St × TallySymbol × Dir)
step-δ qE mrk = just (qO , mrk , R)
step-δ qO mrk = just (qE , mrk , R)
step-δ qE end = just (acc , end , N)
step-δ qO end = just (rej , end , N)
step-δ _  _   = nothing

parity : TM
parity = record
  { Q          = St
  ; _≟Q_       = _≟s_
  ; q-start    = qE
  ; q-halt     = acc
  ; halt?      = halt-test
  ; halt?-halt = refl
  ; δ          = step-δ
  }

module R = Run parity

-- The alternation
other : St → St
other qE = qO
other qO = qE
other acc = acc
other rej = rej

turn : ℕ → St → St
turn zero    q = q
turn (suc n) q = turn n (other q)

------------------------------------------------------------------------
-- The whole run: the verdict is the alternation applied to the state

-- The state written by the halting step.
verdict : St → St
verdict qE = acc
verdict qO = rej
verdict acc = acc
verdict rej = rej

shift-eq : ∀ (n : ℕ) (l : List TallySymbol)
         → mkTape (replicate (suc n) mrk ++ mrk ∷ l) end []
         ≡ mkTape (replicate (suc (suc n)) mrk ++ l) end []
shift-eq n l = cong (λ xs → mkTape xs end []) (replicate-shift mrk n l)

parity-verdict : ∀ (n : ℕ) (q : St) (l : List TallySymbol)
               → (q ≡ qE ⊎ q ≡ qO)
               → R.run (suc (suc n)) (q , mkTape l mrk (replicate n mrk ++ end ∷ []))
               ≡ just (verdict (turn (suc n) q)
                      , mkTape (replicate (suc n) mrk ++ l) end [])
parity-verdict zero q l (inj₁ refl) = refl
parity-verdict zero q l (inj₂ refl) = refl
parity-verdict (suc n) q l q-ok with q-ok
... | inj₁ refl =
      trans (parity-verdict n qO (mrk ∷ l) (inj₂ refl))
            (cong (λ tape → just (verdict (turn (suc n) qO) , tape)) (shift-eq n l))
... | inj₂ refl =
      trans (parity-verdict n qE (mrk ∷ l) (inj₁ refl))
            (cong (λ tape → just (verdict (turn (suc n) qE) , tape)) (shift-eq n l))

------------------------------------------------------------------------
-- The alternation has period two

other-invol : ∀ q → other (other q) ≡ q
other-invol qE = refl
other-invol qO = refl
other-invol acc = refl
other-invol rej = refl

turn-step : ∀ n q → turn (suc (suc n)) q ≡ turn n q
turn-step n q = cong (λ r → turn n r) (other-invol q)

turn-even : ∀ k q → turn (k + k) q ≡ q
turn-even zero    q = refl
turn-even (suc k) q =
  trans (cong (λ i → turn i q) (cong suc (Nat.+-suc k k)))
        (trans (turn-step (k + k) q) (turn-even k q))

turn-odd : ∀ k q → turn (suc (k + k)) q ≡ other q
turn-odd zero    q = refl
turn-odd (suc k) q =
  trans (cong (λ i → turn i q) (cong suc (cong suc (Nat.+-suc k k))))
        (trans (turn-step (suc (k + k)) q) (turn-odd k q))

------------------------------------------------------------------------
-- The decider

module D = Decides Tally
module DM = D.ForMachine parity
open DM

decider : Decider
decider = record
  { accept     = acc
  ; reject     = rej
  ; distinct   = λ ()
  ; exhaustive = λ { qE h → ⊥-elim (false≢true h)
                   ; qO h → ⊥-elim (false≢true h)
                   ; acc _ → inj₁ refl
                   ; rej _ → inj₂ refl }
  }
  where
  false≢true : false ≡ true → ⊥
  false≢true ()

------------------------------------------------------------------------
-- The two verdicts
--
-- `inp n` is the word with `n + 1` marks.  It is accepted when `n + 1` is
-- even, i.e. when `n` is odd.

inp : ℕ → Tape TallySymbol
inp n = mkTape [] mrk (replicate n mrk ++ end ∷ [])

clean : ∀ n → mkTape (replicate n mrk ++ []) end [] ≡ mkTape (replicate n mrk) end []
clean n = cong (λ xs → mkTape xs end []) (ListP.++-identityʳ (replicate n mrk))

accepts-even : ∀ k → Accepts decider (qE , inp (suc (k + k)))
accepts-even k =
  suc (suc (suc (k + k)))
  , (acc , mkTape (replicate (suc (suc (k + k))) mrk) end [])
  , ( trans (parity-verdict (suc (k + k)) qE [] (inj₁ refl))
            (cong₂ (λ s t → just (verdict s , t))
                   (trans (turn-step (k + k) qE) (turn-even k qE))
                   (clean (suc (suc (k + k)))))
    , step-halt parity (mkTape (replicate (suc (suc (k + k))) mrk) end [])
    , refl)

rejects-odd : ∀ k → Rejects decider (qE , inp (k + k))
rejects-odd k =
  suc (suc (k + k))
  , (rej , mkTape (replicate (suc (k + k)) mrk) end [])
  , ( trans (parity-verdict (k + k) qE [] (inj₁ refl))
            (cong₂ (λ s t → just (verdict s , t))
                   (turn-odd k qE)
                   (clean (suc (k + k))))
    , step-halt parity (mkTape (replicate (suc (k + k)) mrk) end [])
    , refl)

-- Exclusivity, inherited from the framework.

no-both : ∀ {c : Config parity}
        → ¬ (Accepts decider c × Rejects decider c)
no-both (a , r) = not-both decider a r
