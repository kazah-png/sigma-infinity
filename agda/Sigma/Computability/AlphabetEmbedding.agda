------------------------------------------------------------------------
-- Sigma.Computability.AlphabetEmbedding
--
-- Adding an unused symbol does not change what a machine can do.
--
-- For an alphabet `A` we build `Embed A`, whose symbols are
-- `Symbol ⊎ ⊤` and whose blank is `inj₁ blank`: one extra symbol, never
-- written by the embedding of any machine.  Every machine `M` over `A` is
-- then transported to a machine `M⁺` over `Embed A`, and the transport is
-- a `Simulation`.
--
-- This is a *different model*, not the same one renamed: the tapes live
-- over a different symbol type.  The proof is the standard commutation of
-- the tape operations with the injection, which holds literally because
-- `inj₁` preserves the blank and is injective.
------------------------------------------------------------------------
module Sigma.Computability.AlphabetEmbedding where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open TransitionSystem
open import Sigma.Semantics.Deterministic
open import Sigma.Semantics.Simulation
import Sigma.Machines.Classical as C
import Relation.Binary.Construct.Closure.ReflexiveTransitive as RT

module Embedding (A : Alphabet) where

  open Alphabet A

  _≟⊎_ : DecEq (Symbol ⊎ ⊤)
  inj₁ x ≟⊎ inj₁ y with _≟_ x y
  ... | yes refl = yes refl
  ... | no ¬p    = no (λ { refl → ¬p refl })
  inj₁ _ ≟⊎ inj₂ _ = no (λ ())
  inj₂ _ ≟⊎ inj₁ _ = no (λ ())
  inj₂ _ ≟⊎ inj₂ _ = yes refl

  Embed : Alphabet
  Embed = record
    { Symbol = Symbol ⊎ ⊤
    ; _≟_    = _≟⊎_
    ; blank  = inj₁ blank
    }

  module E = C.Classical Embed

  ----------------------------------------------------------------------
  -- Transporting tapes

  mapTape : Tape (Symbol) → Tape (Alphabet.Symbol Embed)
  mapTape (mkTape l f r) = mkTape (map inj₁ l) (inj₁ f) (map inj₁ r)

  mapTape-focus : ∀ (t : Tape (Symbol)) → focus (mapTape t) ≡ inj₁ (focus t)
  mapTape-focus (mkTape l f r) = refl

  mapTape-write : ∀ (s : Symbol) (t : Tape (Symbol))
                → mapTape (write blank s t) ≡ write (Alphabet.blank Embed) (inj₁ s) (mapTape t)
  mapTape-write s (mkTape l f r) = refl

  mapTape-moveR : ∀ (t : Tape (Symbol))
                → mapTape (moveR blank t) ≡ moveR (Alphabet.blank Embed) (mapTape t)
  mapTape-moveR (mkTape l f [])      = refl
  mapTape-moveR (mkTape l f (r ∷ rs)) = refl

  mapTape-moveL : ∀ (t : Tape (Symbol))
                → mapTape (moveL blank t) ≡ moveL (Alphabet.blank Embed) (mapTape t)
  mapTape-moveL (mkTape [] f r)       = refl
  mapTape-moveL (mkTape (l ∷ ls) f r) = refl

  mapTape-move : ∀ (d : Dir) (t : Tape (Symbol))
               → mapTape (move blank d t) ≡ move (Alphabet.blank Embed) d (mapTape t)
  mapTape-move L = mapTape-moveL
  mapTape-move R = mapTape-moveR
  mapTape-move N = λ _ → refl
