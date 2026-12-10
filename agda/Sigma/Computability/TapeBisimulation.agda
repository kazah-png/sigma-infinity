------------------------------------------------------------------------
-- Sigma.Computability.TapeBisimulation
--
-- The machine cannot tell equivalent tapes apart.
--
-- `TapeEquiv` gives observational equivalence of tapes.  Here it is
-- lifted to configurations,
--
--     (q , t)  ∥  (q' , t')   iff   q ≡ q'  and  t ≈ₜ t'
--
-- and used to build a bisimulation of the machine with itself.  The only
-- real obligation is `step-cong`: a step from a tape and a step from an
-- equivalent tape lead to ∥-related configurations.  It rests on the
-- congruences of `TapeEquiv` and on `Classical.step` being written as a
-- single `if`, so that `δ M q (focus t)` stays a visible subterm.
--
-- Consequence: blank padding is invisible to whole computations, not just
-- to single observations.
------------------------------------------------------------------------
module Sigma.Computability.TapeBisimulation where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Computability.TapeEquiv
open import Sigma.Semantics.Core
open TransitionSystem
open import Sigma.Semantics.Deterministic
open import Sigma.Semantics.Simulation
import Sigma.Machines.Classical as C

module TapeBisim (A : Alphabet) where

  open Alphabet A
  module K = C.Classical A
  open K
  open Equiv blank

  module ForMachine (M : TM) where

    ------------------------------------------------------------------
    -- Equivalence of configurations

    infix 4 _∥_

    _∥_ : Rel (Config M)
    c ∥ c' = (proj₁ c ≡ proj₁ c') × (proj₂ c ≈ₜ proj₂ c')

    focus-agrees : ∀ {t t' : Tape Symbol} → t ≈ₜ t' → focus t ≡ focus t'
    focus-agrees (r , l) = r 0

    just-inj : ∀ {a b : Config M} → just a ≡ just b → a ≡ b
    just-inj refl = refl

    just≢nothing : ∀ {d : Config M} → just d ≡ nothing → ⊥
    just≢nothing ()

    ------------------------------------------------------------------
    -- One step respects tape equivalence

    step-cong : ∀ {t t' : Tape Symbol} → t ≈ₜ t'
              → ∀ {q : Q M} {d : Config M}
              → step M (q , t) ≡ just d
              → ∃ λ d' → (step M (q , t') ≡ just d') × (d ∥ d')
    step-cong {t} {t'} teq {q} {d} p with halt? M q
    ... | true  = ⊥-elim (just≢nothing (trans (sym p) refl))
    ... | false with δ M q (focus t) in eqd
    ...   | nothing = ⊥-elim (just≢nothing (trans (sym p) refl))
    ...   | just (q' , s , dir) with just-inj p
    ...     | refl =
              (q' , moveT dir (writeT s t'))
            , (step-t' , (refl , move-cong dir (write-cong s teq)))
      where
      dsame : δ M q (focus t') ≡ just (q' , s , dir)
      dsame = trans (cong (δ M q) (sym (focus-agrees teq))) eqd

      -- Not type-annotated on purpose: the annotation would be checked in
      -- the unrefined context, where `halt? M q` is still a variable.
      step-t' = trans (cong (λ m → runInstr M q m t') dsame) refl

    ------------------------------------------------------------------
    -- The bisimulation

    tape-bisim : Bisim (DS.TS (Sys M)) (DS.TS (Sys M))
    tape-bisim = record
      { _~_   = _∥_
      ; forth = forth-∥
      ; back  = back-∥
      }
      where
      forth-∥ : ∀ {x y x'} → x ∥ y
              → _⟶_ (DS.TS (Sys M)) x x'
              → ∃ λ y' → (_⟶_ (DS.TS (Sys M)) y y') × (x' ∥ y')
      forth-∥ {x = q , t} {y = q' , t'} (q≡ , t≈) sx with step-cong t≈ sx
      ... | (d' , sx' , rel) =
              d' , (subst (λ r → step M (r , t') ≡ just d') q≡ sx' , rel)

      back-∥ : ∀ {x y y'} → x ∥ y
             → _⟶_ (DS.TS (Sys M)) y y'
             → ∃ λ x' → (_⟶_ (DS.TS (Sys M)) x x') × (x' ∥ y')
      back-∥ {x = q , t} {y = q' , t'} (q≡ , t≈) sy with step-cong (≈ₜ-sym t≈) sy
      ... | (d' , sy' , (q≡' , t≈')) =
              d' , (subst (λ r → step M (r , t) ≡ just d') (sym q≡) sy'
                   , (sym q≡' , ≈ₜ-sym t≈'))
