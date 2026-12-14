------------------------------------------------------------------------
-- Everything
--
-- The whole laboratory, in one module: type-checking this file checks
-- every module of the formalisation.
--
-- Order is dependency order; the list is kept explicit (rather than
-- generated) so that a module silently disappearing from the build shows
-- up as a compile error against this file.
------------------------------------------------------------------------
module Everything where

-- Foundations
open import Sigma.Prelude
open import Sigma.Logic.Connectives
open import Sigma.Logic.Relations

-- Ordinals
open import Sigma.Ordinals.Presentation
open import Sigma.Ordinals.Finite
open import Sigma.Ordinals.OmegaSquared
open import Sigma.Ordinals.Multiples
open import Sigma.Ordinals.Stages

-- Computability
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Computability.TapeEquiv
open import Sigma.Computability.AlphabetEmbedding
open import Sigma.Computability.TapeBisimulation
open import Sigma.Computability.Partial
open import Sigma.Computability.Search
open import Sigma.Computability.Oracle
open import Sigma.Computability.OracleEmbedding
open import Sigma.Computability.InfiniteTime
open import Sigma.Computability.LimitTape
open import Sigma.Computability.LimitStability
open import Sigma.Computability.Accelerating
open import Sigma.Computability.BSM
open import Sigma.Computability.Comparison
open import Sigma.Computability.Decision

-- Semantics
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Semantics.Simulation

-- Machines and worked examples
open import Sigma.Machines.Classical
open import Sigma.Examples.Alphabets
open import Sigma.Examples.UnaryIncrement
open import Sigma.Examples.Spinner
open import Sigma.Examples.Erase
open import Sigma.Examples.UnaryAdd
open import Sigma.Examples.Rewind
open import Sigma.Examples.RoundTrip
open import Sigma.Examples.MarkEnds
open import Sigma.Examples.ParityTest
open import Sigma.Examples.IncInvariant
open import Sigma.Examples.EmptyTest
open import Sigma.Examples.RightWalker
open import Sigma.Examples.QueryMachine
open import Sigma.Examples.MarkWalker

-- Verification and complexity
open import Sigma.Verification.Invariants
open import Sigma.Verification.Determinism
open import Sigma.Complexity.Resources
open import Sigma.Complexity.Time
open import Sigma.Complexity.RunSpace
open import Sigma.Complexity.Tightness
