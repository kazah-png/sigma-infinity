------------------------------------------------------------------------
-- Sigma.Computability.Comparison
--
-- A comparison *framework* for computational models.
--
-- Every model is described by a `ModelProfile`: its input and output
-- domains, transition model, halting semantics, and — crucially — how its
-- relation to Turing computation is *supported*.  The `strength` field is
-- a data value, and `provedHere` records whether the relation is proved
-- in this repository or merely documented.
--
-- This module deliberately proves no theorem about relative power.  The
-- profiles are a structured index into the formalisation and the
-- literature; see `docs/computational-models.md` for the accompanying
-- discussion.  Nothing here should be read as a claim that a model is
-- more powerful than Turing machines unless `provedHere` is `true` and
-- the referenced module proves it.
------------------------------------------------------------------------
module Sigma.Computability.Comparison where

open import Sigma.Prelude
open import Data.String.Base using (String)

data Strength : Set where
  -- Every step of the model is a step of some machine formalised here,
  -- and vice versa.
  equivalent        : Strength
  -- The model's runs are simulated by the machines formalised here.
  simulated         : Strength
  -- The model *assumes* more than a Turing machine (e.g. an oracle).
  assumes-extra     : Strength
  -- The model is specified but not given semantics for its limit step.
  specified-only    : Strength

record ModelProfile : Set₁ where
  field
    name              : String
    inputDomain       : String
    outputDomain      : String
    transitionModel   : String
    haltingSemantics  : String
    strength          : Strength
    provedHere        : Bool
    notes             : String

profiles : List ModelProfile
profiles =
  record { name = "classical TM"
         ; inputDomain = "finite words over a decidable alphabet"
         ; outputDomain = "finite words (tape content at halt)"
         ; transitionModel = "δ : Q × Σ ⇀ Q × Σ × {L,R,N}, total step function"
         ; haltingSemantics = "halt? q = true; divergence = no halting step"
         ; strength = equivalent
         ; provedHere = true
         ; notes = "Sigma.Machines.Classical; determinism and correctness of the unary increment machine are proved" }
  ∷ record { name = "oracle TM"
           ; inputDomain = "finite words, plus a total oracle ℕ → Bool"
           ; outputDomain = "finite words"
           ; transitionModel = "as classical, with a query state whose successor is chosen by the oracle"
           ; haltingSemantics = "as classical"
           ; strength = assumes-extra
           ; provedHere = false
           ; notes = "Sigma.Computability.Oracle: model and locality of oracle consultation proved; no power result claimed" }
  ∷ record { name = "accelerating (Zeno) machine"
           ; inputDomain = "finite words, plus a schedule of step instants"
           ; outputDomain = "finite words"
           ; transitionModel = "classical finite prefix; schedule strictly increasing and bounded"
           ; haltingSemantics = "halts iff the finite prefix halts"
           ; strength = equivalent
           ; provedHere = true
           ; notes = "Sigma.Computability.Accelerating: halting coincides with classical halting; no hypercomputation modelled" }
  ∷ record { name = "infinite-time TM (ITTM)"
           ; inputDomain = "finite words"
           ; outputDomain = "finite words, read at a limit stage"
           ; transitionModel = "classical finite steps plus a limit rule on ω-sequences of configurations"
           ; haltingSemantics = "halting before a limit, or stabilisation at a limit"
           ; strength = specified-only
           ; provedHere = false
           ; notes = "Sigma.Computability.InfiniteTime: trace relation and finite-prefix theorems proved; the liminf limit rule is a parameter, not formalised" }
  ∷ record { name = "Blum-Shub-Smale machine"
           ; inputDomain = "tuples of elements of a structure K"
           ; outputDomain = "elements of K"
           ; transitionModel = "register machine over K with + - * and ≤-jumps"
           ; haltingSemantics = "explicit stop instruction"
           ; strength = specified-only
           ; provedHere = false
           ; notes = "Sigma.Computability.BSM: instruction semantics and determinism proved; no field axioms assumed, no decision results claimed" }
  ∷ []
