------------------------------------------------------------------------
-- Sigma.Complexity.Time
--
-- When exactly does a machine stop?
--
-- `Halts c` says that *some* bound reaches a halting configuration; it does
-- not say which.  Here we record the finer notion
--
--     HaltsAt n c   :=   run n c ≡ just d  and  step d ≡ nothing
--
-- i.e. after exactly `n` steps the machine is in a configuration with no
-- transition.  The main theorem, `haltsAt-unique`, says that this `n` is
-- unique: a deterministic machine stops at exactly one instant.  This is
-- the well-definedness of "time to halt", and the prerequisite for any
-- statement of the form "this machine halts in exactly n steps".
--
-- Everything is proved from the iterator lemmas of
-- `Sigma.Semantics.Deterministic` (`run-add`) and elementary arithmetic.
------------------------------------------------------------------------
module Sigma.Complexity.Time where

open import Sigma.Prelude
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Data.Nat.Properties as Nat
open import Relation.Binary using (Tri; tri<; tri≈; tri>)

module Time (M : DeterministicSystem) where

  open DeterministicSystem M
  open DS M

  -- Halting after exactly `n` steps.
  HaltsAt : ℕ → State → Set
  HaltsAt n c = ∃ λ d → (run n c ≡ just d) × (step d ≡ nothing)

  -- A halted configuration stays halted (for at least one more step).
  run-halted : ∀ {d : State} → step d ≡ nothing → ∀ k → run (suc k) d ≡ nothing
  run-halted {d} h k = trans (cong (maybe (run k) nothing) h) refl

  -- `HaltsAt` implies the coarser `Halts`.
  haltsAt-halts : ∀ {n : ℕ} {c : State} → HaltsAt n c → Halts c
  haltsAt-halts {n} {c} (d , p , q) = n + 1 , goal
    where
    goal : run (n + 1) c ≡ nothing
    goal = trans (run-add n 1 c)
                 (trans (cong (λ x → maybe (run 1) nothing x) p) (run-halted q 0))

  just≢nothing : ∀ {d : State} → just d ≡ nothing → ⊥
  just≢nothing ()

  -- A halted configuration stays halted for any positive number of steps.
  run-halted⁺ : ∀ {d : State} → step d ≡ nothing → ∀ k → k ≢ 0 → run k d ≡ nothing
  run-halted⁺ {d} h zero      kNot0 = ⊥-elim (kNot0 refl)
  run-halted⁺ {d} h (suc k)   _     = run-halted h k

  -- There is at most one instant at which the machine stops.
  haltsAt-unique : ∀ {n m : ℕ} {c : State} → HaltsAt n c → HaltsAt m c → n ≡ m
  haltsAt-unique {n} {m} {c} (d , p , q) (e , p' , q') with Nat.<-cmp n m
  ... | tri≈ _ eq _  = eq
  ... | tri< n<m _ _ = ⊥-elim (just≢nothing (trans (sym p') earlier))
    where
    -- the gap is positive, so the machine is already halted there
    gap≢0 : ∀ {a b : ℕ} → a < b → b ∸ a ≢ 0
    gap≢0 a<b gapZero = Nat.<⇒≱ a<b (Nat.m∸n≡0⇒m≤n gapZero)

    earlier : run m c ≡ nothing
    earlier =
      subst (λ i → run i c ≡ nothing)
            (Nat.m+[n∸m]≡n (Nat.<⇒≤ n<m))
            (trans (run-add n (m ∸ n) c)
                   (trans (cong (λ x → maybe (run (m ∸ n)) nothing x) p)
                          (run-halted⁺ q (m ∸ n) (gap≢0 n<m))))
  ... | tri> _ _ m<n = ⊥-elim (just≢nothing (trans (sym p) earlier))
    where
    gap≢0 : ∀ {a b : ℕ} → a < b → b ∸ a ≢ 0
    gap≢0 a<b gapZero = Nat.<⇒≱ a<b (Nat.m∸n≡0⇒m≤n gapZero)

    earlier : run n c ≡ nothing
    earlier =
      subst (λ i → run i c ≡ nothing)
            (Nat.m+[n∸m]≡n (Nat.<⇒≤ m<n))
            (trans (run-add m (n ∸ m) c)
                   (trans (cong (λ x → maybe (run (n ∸ m)) nothing x) p')
                          (run-halted⁺ q' (n ∸ m) (gap≢0 m<n))))
