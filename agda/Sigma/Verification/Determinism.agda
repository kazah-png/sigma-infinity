------------------------------------------------------------------------
-- Sigma.Verification.Determinism
--
-- Determinism results for the classical machine model, obtained from the
-- generic semantics rather than reproved.
--
-- The main statement is `terminal-unique`: a machine configuration has at
-- most one terminal configuration reachable from it.  It is the formal
-- reading of "a halting computation has a unique result".
--
-- This module is a *user* of `Sigma.Semantics`: it only supplies the
-- determinism witness of the machine's step relation.
------------------------------------------------------------------------
module Sigma.Verification.Determinism where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Sigma.Computability.Alphabet
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
import Sigma.Machines.Classical as C

module ClassicalTM (A : Alphabet) where

  module K = C.Classical A

  module Machine (M : K.TM) where
    open K.Run M

    -- A configuration has at most one reachable terminal configuration.
    terminal-unique : ∀ {c d e}
                    → Closure _⟶_ c d → Terminal d
                    → Closure _⟶_ c e → Terminal e
                    → d ≡ e
    terminal-unique = det-terminal det-step

    -- Two successful bounded runs of the same length agree.
    run-value-unique : ∀ (n : ℕ) {c d e}
                     → run n c ≡ just d → run n c ≡ just e → d ≡ e
    run-value-unique = run-unique
