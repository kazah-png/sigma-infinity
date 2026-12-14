------------------------------------------------------------------------
-- Sigma.Complexity.Tightness
--
-- The footprint bound of `RunSpace` is *sharp*.
--
-- `run-space` says that a run of `n` steps visits at most `space c + n`
-- cells.  Here a concrete machine shows that the `+ n` cannot be lowered:
-- `Examples.RightWalker` writes a fresh cell and moves right at every
-- step, so after `n` steps its footprint is exactly `space c + n`.
--
-- What this does and does not say
-- ==============================
-- It says the *statement* of `run-space` is optimal as stated: no
-- smaller uniform bound holds for all machines.  It says nothing about
-- complexity classes — a tightness witness for an upper bound on a
-- syntactic measure is not a lower bound theorem for a machine model.
------------------------------------------------------------------------
module Sigma.Complexity.Tightness where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Examples.Alphabets
import Sigma.Complexity.RunSpace as RS
import Sigma.Examples.RightWalker as W
open import Data.Nat.Properties as Nat
open import Data.List.Properties as ListP

module S = RS.ForMachine Tally

------------------------------------------------------------------------
-- The footprint of the walker's tape after `n` steps

walker-tape : ℕ → Tape TallySymbol
walker-tape n = mkTape (replicate n bnk) bnk []

walker-space : ∀ (n : ℕ) → S.space (walker-tape n) ≡ suc n
walker-space n =
  cong suc (trans (cong (λ k → k + 0) (ListP.length-replicate n))
                  (Nat.+-identityʳ n))

------------------------------------------------------------------------
-- The bound is attained

-- After `n` steps the walker really is on the tape measured above.
reached : ∀ (n : ℕ) → W.R.run n W.start ≡ just (W.walk , walker-tape n)
reached = W.walker-run

bound-attained : ∀ (n : ℕ)
               → S.space (walker-tape n) ≡ S.space (mkTape [] bnk []) + n
bound-attained n = trans (walker-space n) refl

-- The same fact, phrased as the equality case of `run-space` for a run
-- that genuinely happens: the configuration is produced by the machine,
-- not assumed.
run-space-attained
  : ∀ (n : ℕ) → Σ (S.K.Config W.walker) (λ d → (W.R.run n W.start ≡ just d)
                                          × (S.space (proj₂ d) ≡ S.space (proj₂ W.start) + n))
run-space-attained n = (W.walk , walker-tape n) , reached n , bound-attained n

------------------------------------------------------------------------
-- Consequence: `+ n` cannot be weakened to a constant
--
-- At `n = 1` the walker already needs two cells where it started with
-- one, so no bound of the form `space c + k` with `k = 0` holds for all
-- machines and all `n`.

one-step-not-free : ¬ (S.space (walker-tape 1) ≤ S.space (mkTape [] bnk []))
one-step-not-free (s≤s ())
