------------------------------------------------------------------------
-- Sigma.Computability.Decision
--
-- Machines that answer yes/no, and the closure of decidability under
-- complement.
--
-- A `Decider` for a machine marks two control states, `accept` and
-- `reject`, requires them to be distinct, and requires every halting
-- *state* to be one of the two.  A configuration is accepted when the
-- machine stops with control in `accept`, and rejected analogously.
--
-- Proved here:
--
--   * `not-both`      no configuration is both accepted and rejected
--                     (this uses `haltsAt-unique`: the stopping instant is
--                     unique, so the final state is unique);
--   * `complement`    swapping the two labels is again a decider;
--   * `complement-accepts` / `complement-rejects`
--                     the complemented decider accepts exactly what the
--                     original rejects.  Note that the *dynamics* are
--                     unchanged: only the reading of the final state
--                     changes;
--   * `verdict-total` under the explicit hypothesis that the machine only
--                     stops in halting states, every halted run yields a
--                     verdict.
--
-- Nothing here decides any particular language: it is the algebra of
-- yes/no machines, not a statement about what they can decide.
------------------------------------------------------------------------
module Sigma.Computability.Decision where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Sigma.Computability.Alphabet
open import Sigma.Computability.Tape
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Complexity.Time
import Sigma.Machines.Classical as C

module Decides (A : Alphabet) where

  open Alphabet A
  module K = C.Classical A
  open K

  module ForMachine (M : TM) where

    open K.Run M

    record Decider : Set₁ where
      field
        accept     : Q M
        reject     : Q M
        distinct   : accept ≢ reject
        exhaustive : ∀ (q : Q M) → halt? M q ≡ true → q ≡ accept ⊎ q ≡ reject

    open Decider

    -- A run that stops after n steps in configuration d.
    HaltedAt : ℕ → Config M → Config M → Set
    HaltedAt n c d = (run n c ≡ just d) × (step M d ≡ nothing)

    Accepts : Decider → Config M → Set
    Accepts D c = ∃ λ n → ∃ λ d
                → (run n c ≡ just d) × (step M d ≡ nothing) × (proj₁ d ≡ accept D)

    Rejects : Decider → Config M → Set
    Rejects D c = ∃ λ n → ∃ λ d
                → (run n c ≡ just d) × (step M d ≡ nothing) × (proj₁ d ≡ reject D)

    ----------------------------------------------------------------------
    -- A configuration cannot be both accepted and rejected

    just-inj : ∀ {a b : Config M} → just a ≡ just b → a ≡ b
    just-inj refl = refl

    not-both : ∀ (D : Decider) {c : Config M}
             → Accepts D c → Rejects D c → ⊥
    not-both D {c} (n , d , p , q , acc-eq) (m , e , p' , q' , rej-eq) =
      distinct D (trans (sym acc-eq) (trans (cong proj₁ d≡e) rej-eq))
      where
      n≡m : n ≡ m
      n≡m = Time.haltsAt-unique (Sys M) (d , p , q) (e , p' , q')

      d≡e : d ≡ e
      d≡e = just-inj (trans (sym (subst (λ k → run k c ≡ just d) n≡m p)) p')

    ----------------------------------------------------------------------
    -- Complement: swap the two labels

    complement : Decider → Decider
    complement D = record
      { accept     = reject D
      ; reject     = accept D
      ; distinct   = λ e → distinct D (sym e)
      ; exhaustive = λ q h → swap⊎ (exhaustive D q h)
      }
      where
      swap⊎ : ∀ {q} → q ≡ accept D ⊎ q ≡ reject D
            → q ≡ reject D ⊎ q ≡ accept D
      swap⊎ (inj₁ a) = inj₂ a
      swap⊎ (inj₂ b) = inj₁ b

    ----------------------------------------------------------------------
    -- The complemented decider accepts exactly what the original rejects

    complement-accepts : ∀ (D : Decider) {c : Config M}
                       → Accepts (complement D) c → Rejects D c
    complement-accepts D h = h

    complement-rejects : ∀ (D : Decider) {c : Config M}
                       → Rejects (complement D) c → Accepts D c
    complement-rejects D h = h

    accepts-complement : ∀ (D : Decider) {c : Config M}
                       → Rejects D c → Accepts (complement D) c
    accepts-complement D h = h

    rejects-complement : ∀ (D : Decider) {c : Config M}
                       → Accepts D c → Rejects (complement D) c
    rejects-complement D h = h

    ----------------------------------------------------------------------
    -- A halted run always has a verdict,
    -- provided the machine only stops in halting states.

    verdict-total : ∀ (D : Decider)
                  → (∀ (d : Config M) → step M d ≡ nothing → halt? M (proj₁ d) ≡ true)
                  → ∀ {n : ℕ} {c d : Config M}
                  → run n c ≡ just d → step M d ≡ nothing
                  → Accepts D c ⊎ Rejects D c
    verdict-total D only {n} {c} {d} p q with exhaustive D (proj₁ d) (only d q)
    ... | inj₁ q-is-accept = inj₁ (n , d , p , q , q-is-accept)
    ... | inj₂ q-is-reject = inj₂ (n , d , p , q , q-is-reject)
