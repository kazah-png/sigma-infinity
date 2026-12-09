------------------------------------------------------------------------
-- Sigma.Examples.IncInvariant
--
-- A safety property of the increment machine, proved with the generic
-- invariant theory of `Sigma.Verification.Invariants`.
--
-- The predicate kept invariant is
--
--     P (q , t)  =  (q ≡ halt  ×  focus t ≡ end)  ⊎  (q ≡ scan)
--
-- i.e. every reachable configuration is either still scanning, or is the
-- halting state with the head on the end marker.  In particular the
-- machine never halts anywhere else: this is a *safety* statement,
-- complementary to the *liveness* statement `inc-halts`.
--
-- The induction over the computation is done once, by the generic
-- `invariant-along`; here we only check that one step preserves `P`.
------------------------------------------------------------------------
module Sigma.Examples.IncInvariant where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open TransitionSystem
open import Sigma.Semantics.Deterministic
open import Sigma.Verification.Invariants
open import Sigma.Examples.Alphabets
import Sigma.Machines.Classical as C
import Sigma.Examples.UnaryIncrement as U

open C.Classical Tally
  renaming (Config to Configᵐ ; step to stepᵐ ; Sys to Sysᵐ ; step-halt to step-haltᵐ)

TSᵢ : TransitionSystem
TSᵢ = DS.TS (Sysᵐ U.inc)

P : State TSᵢ → Set
P (q , t) = (q ≡ U.halt × focus t ≡ end) ⊎ (q ≡ U.scan)

just≢nothing : ∀ {d : Configᵐ U.inc} → just d ≡ nothing → ⊥
just≢nothing ()

preserved : ∀ {c c'} → P c → _⟶_ TSᵢ c c' → P c'
preserved {c = U.halt , t} pq step-eq =
  ⊥-elim (just≢nothing (trans (sym step-eq) (step-haltᵐ U.inc t)))
preserved {c = U.scan , t} pq step-eq with focus t | step-eq
... | bnk | ()
... | mrk | refl = inj₂ refl
... | end | refl = inj₁ (refl , refl)

inv-inc : Invariant TSᵢ
inv-inc = record { P = P ; preserved = preserved }

open Inv TSᵢ inv-inc

-- The predicate holds in every configuration reachable from the start.
inc-invariant : ∀ {c : State TSᵢ}
              → ReachableFrom (U.scan , mkTape [] mrk (end ∷ [])) c
              → P c
inc-invariant reach = reachable-satisfies (inj₂ refl) reach

scan≠halt : U.scan ≡ U.halt → ⊥
scan≠halt ()

-- The readable form of the invariant: a reachable halting configuration
-- has the head on the end marker.
inc-halt-focus
  : ∀ {q t}
  → ReachableFrom (U.scan , mkTape [] mrk (end ∷ [])) (q , t)
  → q ≡ U.halt → focus t ≡ end
inc-halt-focus {q} {t} reach q≡halt with inc-invariant reach
... | inj₁ (_ , pf) = pf
... | inj₂ q≡scan = ⊥-elim (scan≠halt (trans (sym q≡scan) q≡halt))
