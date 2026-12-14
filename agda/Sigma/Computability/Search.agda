------------------------------------------------------------------------
-- Sigma.Computability.Search
--
-- Verified bounded search for the first index at which a Boolean test
-- succeeds (or `nothing` if none does within the fuel).
--
-- This is the engine of every "run the machine until it stops, at most k
-- steps" tool.  The three theorems say that the answer, when it exists,
--
--   * is within the fuel and in range            (`search-sound`),
--   * is the *first* such index                  (`search-minimal`),
--   * exists whenever some index in range works  (`search-complete`).
--
-- Nothing here decides halting in general: the fuel is explicit, and the
-- theorems are about that finite window.  The last result,
-- `firstHalt-haltsAt`, identifies the answer with the stopping instant of
-- `Sigma.Complexity.Time`: the search and the time module agree.
------------------------------------------------------------------------
module Sigma.Computability.Search where

open import Sigma.Prelude
open import Sigma.Semantics.Core
open import Sigma.Semantics.Deterministic
open import Sigma.Complexity.Time
open import Data.Nat.Properties as Nat
open import Data.Nat using (_≟_)
open import Relation.Binary using (Tri; tri<; tri≈; tri>)

searchFrom : (ℕ → Bool) → ℕ → ℕ → Maybe ℕ
searchFrom p i zero with p i
... | true  = just i
... | false = nothing
searchFrom p i (suc k) with p i
... | true  = just i
... | false = searchFrom p (suc i) k

nothing≢just : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
nothing≢just ()

just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
just-inj refl = refl

------------------------------------------------------------------------
-- Soundness: the answer is in range

search-sound : ∀ (p : ℕ → Bool) (i k : ℕ) {j : ℕ}
             → searchFrom p i k ≡ just j
             → (i ≤ j) × (j ≤ i + k)
search-sound p i zero {j} eq with p i
... | false = ⊥-elim (nothing≢just eq)
... | true = subst (λ z → (i ≤ z) × (z ≤ i + 0))
                   (just-inj eq)
                   (Nat.≤-refl , Nat.m≤m+n i 0)
search-sound p i (suc k) {j} eq with p i
... | true = subst (λ z → (i ≤ z) × (z ≤ i + suc k))
                   (just-inj eq)
                   (Nat.≤-refl , Nat.m≤m+n i (suc k))
... | false with search-sound p (suc i) k eq
...   | (si≤j , j≤sik) =
        Nat.<⇒≤ si≤j
      , Nat.≤-trans j≤sik (Nat.≤-reflexive (sym (Nat.+-suc i k)))

------------------------------------------------------------------------
-- The answer really passes the test

search-true : ∀ (p : ℕ → Bool) (i k : ℕ) {j : ℕ}
            → searchFrom p i k ≡ just j → p j ≡ true
search-true p i zero {j} eq with p i in eqp
... | false = ⊥-elim (nothing≢just eq)
... | true = subst (λ z → p z ≡ true) (just-inj eq) eqp
search-true p i (suc k) {j} eq with p i in eqp
... | true = subst (λ z → p z ≡ true) (just-inj eq) eqp
... | false = search-true p (suc i) k eq

------------------------------------------------------------------------
-- Minimality: nothing before the answer passes the test

≤-<-absurd : ∀ {a b : ℕ} → a ≤ b → b < a → ⊥
≤-<-absurd a≤b b<a = Nat.<-irrefl refl (Nat.≤-trans b<a a≤b)

suc≤-from : ∀ {a b : ℕ} → a ≤ b → a ≢ b → suc a ≤ b
suc≤-from {a} {b} a≤b a≢b with Nat.<-cmp a b
... | tri< a<b _ _ = a<b
... | tri≈ _ a≡b _ = ⊥-elim (a≢b a≡b)
... | tri> _ _ b<a = ⊥-elim (≤-<-absurd a≤b b<a)

search-minimal : ∀ (p : ℕ → Bool) (i k : ℕ) {j : ℕ}
               → searchFrom p i k ≡ just j
               → ∀ l → i ≤ l → l < j → p l ≡ false
search-minimal p i zero {j} eq l i≤l l<j with p i
... | false = ⊥-elim (nothing≢just eq)
... | true = ⊥-elim (≤-<-absurd i≤l (subst (λ z → l < z) (sym (just-inj eq)) l<j))
search-minimal p i (suc k) {j} eq l i≤l l<j with p i in eqp
... | true = ⊥-elim (≤-<-absurd i≤l (subst (λ z → l < z) (sym (just-inj eq)) l<j))
... | false with i ≟ l
...   | yes refl = eqp
...   | no  i≢l = search-minimal p (suc i) k eq l (suc≤-from i≤l i≢l) l<j

------------------------------------------------------------------------
-- Completeness: if some index in range passes, the search finds one

false≢true : false ≡ true → ⊥
false≢true ()

search-complete : ∀ (p : ℕ → Bool) (i k : ℕ)
                 → (∃ λ l → (i ≤ l) × (l ≤ i + k) × (p l ≡ true))
                 → ∃ λ j → searchFrom p i k ≡ just j
search-complete p i zero (l , i≤l , l≤i+0 , pl) with p i in eqp
... | true  = i , refl
... | false = ⊥-elim (false≢true (trans (sym eqp) (trans (cong p (≤-antisym i≤l l≤i)) pl)))
  where
  l≤i : l ≤ i
  l≤i = subst (λ z → l ≤ z) (Nat.+-identityʳ i) l≤i+0
search-complete p i (suc k) (l , i≤l , l≤i+sk , pl) with p i in eqp
... | true  = i , refl
... | false =
      search-complete p (suc i) k
        ( l , suc≤-from i≤l i≢l
            , subst (λ z → l ≤ z) (Nat.+-suc i k) l≤i+sk
            , pl )
  where
  i≢l : i ≢ l
  i≢l i≡l = false≢true (trans (sym eqp) (trans (cong p i≡l) pl))

------------------------------------------------------------------------
-- Application: the first instant at which a machine has stopped

is-nothing : ∀ {A : Set} → Maybe A → Bool
is-nothing nothing  = true
is-nothing (just _) = false

is-nothing-true : ∀ {A : Set} {m : Maybe A} → is-nothing m ≡ true → m ≡ nothing
is-nothing-true {m = nothing}  _ = refl
is-nothing-true {m = just _}   ()

module ForMachine (M : DeterministicSystem) where

  open DeterministicSystem M
  open DS M

  module T = Time M

  -- The first bound at which the run has stopped, within `k` steps.
  firstHalt : ℕ → State → Maybe ℕ
  firstHalt k c = searchFrom (λ j → is-nothing (run j c)) 0 k

  firstHalt-halts : ∀ {k : ℕ} {c : State} {j : ℕ}
                  → firstHalt k c ≡ just j → run j c ≡ nothing
  firstHalt-halts {k} {c} {j} eq =
    is-nothing-true (search-true (λ i → is-nothing (run i c)) 0 k eq)

  firstHalt-bound : ∀ {k : ℕ} {c : State} {j : ℕ}
                  → firstHalt k c ≡ just j → j ≤ k
  firstHalt-bound {k} {c} {j} eq =
    proj₂ (search-sound (λ i → is-nothing (run i c)) 0 k eq)

  firstHalt-first : ∀ {k : ℕ} {c : State} {j : ℕ}
                  → firstHalt k c ≡ just j
                  → ∀ l → l < j → run l c ≢ nothing
  firstHalt-first {k} {c} {j} eq l l<j h =
    false≢true (trans (sym (search-minimal (λ i → is-nothing (run i c)) 0 k eq l z≤n l<j))
                      (cong is-nothing h))

  --------------------------------------------------------------------
  -- The search answers exactly the stopping instant
  --
  -- `firstHalt` returns the first bound at which `run` is `nothing`.  The
  -- step before it is therefore the step that halts, so it is also the
  -- instant recorded by `Time.HaltsAt`.

  just-not-nothing : ∀ {a : State} → just a ≡ nothing → ⊥
  just-not-nothing ()

  last-step : ∀ (n : ℕ) {c : State} → run (suc n) c ≡ nothing
            → (run n c ≡ nothing)
            ⊎ (∃ λ d → (run n c ≡ just d) × (step d ≡ nothing))
  last-step zero {c} h with step c in eqs
  ... | nothing = inj₂ (c , refl , eqs)
  ... | just c' = ⊥-elim (just-not-nothing h)
  last-step (suc n) {c} h with step c
  ... | nothing = inj₁ refl
  ... | just c' = last-step n h

  firstHalt-haltsAt : ∀ {k j : ℕ} {c : State}
                    → firstHalt k c ≡ just (suc j)
                    → T.HaltsAt j c
  firstHalt-haltsAt {k} {j} {c} eq
    with last-step j (firstHalt-halts {k = k} {c = c} {j = suc j} eq)
  ... | inj₁ h = ⊥-elim (firstHalt-first {k = k} {c = c} eq j (Nat.n<1+n j) h)
  ... | inj₂ (d , r , s) = d , r , s
