------------------------------------------------------------------------
-- Sigma.Computability.OracleEmbedding
--
-- Classical machines are oracle machines that never ask.
--
-- Given a classical machine `M`, we build an oracle machine whose control
-- is `Q ⊎ ⊤`, where the extra point is the (unreachable) query state and
-- every transition stays in the left summand.  The main theorem says that
-- for **every** oracle `O`, the accelerated run of the embedding is the
-- image of the classical run:
--
--     run^O n (inj c)  =  map inj (run^M n c)
--
-- Consequences:
--
--   * `classical-halts-implies-oracle-halts`;
--   * `oracle-halts-implies-classical`, i.e. the oracle cannot help a
--     machine that never queries;
--   * `never-queries`: the query state is unreachable, so the
--     `readout` convention of the oracle machine is irrelevant here.
--
-- The embedding is also packaged as a `Simulation` object, so the generic
-- `simulates*` applies to whole derivations, and as a `run`-level theorem
-- (`run-agrees`) which is stronger than stepwise simulation.
--
-- This is the first half of milestone M3.  It establishes *simulation*,
-- not separation: nothing here says oracle machines are more powerful.
-- The relativised halting problem and a diagonal argument are still open
-- (see `docs/roadmap.md`).
------------------------------------------------------------------------
module Sigma.Computability.OracleEmbedding where

open import Sigma.Prelude
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open TransitionSystem
open import Sigma.Semantics.Deterministic
open import Sigma.Computability.Oracle as Or
open import Sigma.Semantics.Simulation
import Relation.Binary.Construct.Closure.ReflexiveTransitive as RT
import Sigma.Machines.Classical as C

module Emb (A : Alphabet) where

  open Alphabet A

  module K = C.Classical A
  module Q = Or.Machine A

  module ForMachine (M : K.TM) where

    ------------------------------------------------------------------
    -- The embedding

    Qᵒ : Set
    Qᵒ = K.Q M ⊎ ⊤

    _≟ᵒ_ : DecEq Qᵒ
    inj₁ x ≟ᵒ inj₁ y with K._≟Q_ M x y
    ... | yes refl = yes refl
    ... | no ¬p    = no (λ { refl → ¬p refl })
    inj₁ _  ≟ᵒ inj₂ tt = no (λ ())
    inj₂ tt ≟ᵒ inj₁ _  = no (λ ())
    inj₂ tt ≟ᵒ inj₂ tt = yes refl

    halt?ᵒ : Qᵒ → Bool
    halt?ᵒ (inj₁ q)  = K.halt? M q
    halt?ᵒ (inj₂ tt) = false

    δᵒ : Qᵒ → Symbol → Maybe (Qᵒ × Symbol × Dir)
    δᵒ (inj₁ q) s = mapMaybe (λ { (q' , s' , d) → inj₁ q' , s' , d }) (K.δ M q s)
    δᵒ (inj₂ tt) _ = nothing

    OM : Q.Machine
    OM = record
      { Q          = Qᵒ
      ; _≟Q_       = _≟ᵒ_
      ; q-halt     = inj₁ (K.q-halt M)
      ; halt?      = halt?ᵒ
      ; halt?-halt = K.halt?-halt M
      ; q-query    = inj₂ tt
      ; query-yes  = inj₂ tt
      ; query-no   = inj₂ tt
      ; readout    = λ _ → 0
      ; δ          = δᵒ
      }

    -- Configurations of the classical machine, injected into the oracle
    -- machine.
    injᶜ : K.Config M → Q.Config OM
    injᶜ (q , t) = inj₁ q , t

    module KR = K.Run M

    ------------------------------------------------------------------
    -- One step of the embedding is the image of one classical step

    step-agrees : ∀ (O : Or.Oracle) (c : K.Config M)
                → Q.step O OM (injᶜ c) ≡ mapMaybe injᶜ (K.step M c)
    step-agrees O (q , t) with K.halt? M q
    ... | true  = refl
    ... | false with K.δ M q (focus t)
    ...   | nothing            = refl
    ...   | just (q' , s , d)  = refl

    mapMaybe-nothing : ∀ {x : Maybe (K.Config M)}
                     → mapMaybe injᶜ x ≡ nothing → x ≡ nothing
    mapMaybe-nothing {x = nothing}  _ = refl
    mapMaybe-nothing {x = just _}   ()

    ------------------------------------------------------------------
    -- Whole runs, and halting in both directions, for a fixed oracle

    module WithOracle (O : Or.Oracle) where

      module OR = Q.Run O OM

      run-agrees : ∀ (n : ℕ) (c : K.Config M)
                 → OR.run n (injᶜ c) ≡ mapMaybe injᶜ (KR.run n c)
      run-agrees zero    c = refl
      run-agrees (suc n) c rewrite step-agrees O c with K.step M c
      ... | nothing = refl
      ... | just c' = run-agrees n c'

      classical-halts-implies-oracle-halts
        : ∀ {c : K.Config M} → KR.Halts c → OR.Halts (injᶜ c)
      classical-halts-implies-oracle-halts {c} (n , h) = n , goal
        where
        goal : OR.run n (injᶜ c) ≡ nothing
        goal = trans (run-agrees n c) (cong (mapMaybe injᶜ) h)

      oracle-halts-implies-classical
        : ∀ {c : K.Config M} → OR.Halts (injᶜ c) → KR.Halts c
      oracle-halts-implies-classical {c} (n , h) = n , goal
        where
        goal : KR.run n c ≡ nothing
        goal = mapMaybe-nothing (trans (sym (run-agrees n c)) h)

      just-inj : ∀ {a b : Q.Config OM} → just a ≡ just b → a ≡ b
      just-inj refl = refl

      nothing≢just : ∀ {a : Q.Config OM} → nothing ≡ just a → ⊥
      nothing≢just ()

      just≢nothing : ∀ {a : Q.Config OM} → just a ≡ nothing → ⊥
      just≢nothing ()

      -- The query state is unreachable: every reachable configuration has
      -- its control in the left summand.  Hence the machine never consults
      -- the oracle, and the `readout` convention is irrelevant.
      never-queries : ∀ {n : ℕ} {c : K.Config M} {q : Qᵒ} {t : Tape Symbol}
                    → OR.run n (injᶜ c) ≡ just (q , t)
                    → ∃ λ q' → q ≡ inj₁ q'
      never-queries {n} {c} {q} {t} h =
        go (KR.run n c) (trans (sym h) (run-agrees n c))
        where
        go : (r : Maybe (K.Config M))
           → just (q , t) ≡ mapMaybe injᶜ r
           → ∃ λ q' → q ≡ inj₁ q'
        go nothing         ()
        go (just (q' , t')) eq = q' , cong proj₁ (just-inj eq)

    ------------------------------------------------------------------
    -- The oracle is irrelevant to a machine that never asks

    oracle-independence : ∀ (O O' : Or.Oracle) (n : ℕ) (c : K.Config M)
      → WithOracle.OR.run O n (injᶜ c) ≡ WithOracle.OR.run O' n (injᶜ c)
    oracle-independence O O' n c =
      trans (WithOracle.run-agrees O n c) (sym (WithOracle.run-agrees O' n c))

    ------------------------------------------------------------------
    -- The embedding as a simulation object
    --
    -- This connects the oracle module to the generic simulation theory:
    -- one classical step is simulated by exactly one oracle step, and
    -- `simulates*` then lifts that to whole derivations.

    classicalSimulation : ∀ (O : Or.Oracle)
                       → Simulation (DS.TS (K.Sys M)) (DS.TS (Q.Sys O OM))
    classicalSimulation O = record
      { mapState  = injᶜ
      ; simulates = λ {x} {y} r → step-sim r RT.◅ RT.ε
      }
      where
      step-sim : ∀ {x y : K.Config M}
               → _⟶_ (DS.TS (K.Sys M)) x y
               → _⟶_ (DS.TS (Q.Sys O OM)) (injᶜ x) (injᶜ y)
      step-sim r = trans (step-agrees O _) (cong (mapMaybe injᶜ) r)

    -- ... and a whole classical derivation is simulated.
    classical-derivations-simulate
      : ∀ (O : Or.Oracle) {x y : K.Config M}
      → RT.Star (_⟶_ (DS.TS (K.Sys M))) x y
      → RT.Star (_⟶_ (DS.TS (Q.Sys O OM))) (injᶜ x) (injᶜ y)
    classical-derivations-simulate O =
      SimulationLemmas.simulates* _ _ (classicalSimulation O)
