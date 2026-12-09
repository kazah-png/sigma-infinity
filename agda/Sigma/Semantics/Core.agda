------------------------------------------------------------------------
-- Sigma.Semantics.Core
--
-- The reusable operational-semantics core.
--
-- A `TransitionSystem` is a state type with a one-step relation.  Its
-- reflexive-transitive closure is the standard `Star` of the library, so
-- derivations are first-class objects that can be inspected, composed and
-- reasoned about.
--
-- The main theorem is `det-terminal`: in a deterministic transition
-- system, a state has at most one terminal state reachable from it.  That
-- is the semantic form of "a halting computation has a unique result".
------------------------------------------------------------------------
module Sigma.Semantics.Core where

open import Sigma.Prelude
open import Sigma.Logic.Relations
open import Relation.Binary.Construct.Closure.ReflexiveTransitive as RT
  using (Star; ε; _◅_; _◅◅_)

record TransitionSystem : Set₁ where
  field
    State : Set
    _⟶_   : Rel State

module TS (M : TransitionSystem) where
  open TransitionSystem M

  infix 3 _⟶*_
  _⟶*_ : Rel State
  _⟶*_ = RT.Star _⟶_

  -- A single step embeds into the closure.
  ↦* : ∀ {c d} → c ⟶ d → c ⟶* d
  ↦* r = r ◅ ε

  -- Composition of closures.
  *-trans : ∀ {c d e} → c ⟶* d → d ⟶* e → c ⟶* e
  *-trans = _◅◅_

  -- A state with no outgoing step.
  Terminal : Pred State
  Terminal c = ∀ c' → ¬ (c ⟶ c')

  -- From a terminal state the only reachable state is itself.
  terminal-only : ∀ {c d} → Terminal c → c ⟶* d → d ≡ c
  terminal-only tc ε        = refl
  terminal-only tc (r ◅ rs) = ⊥-elim (tc _ r)

  -- Determinism of the step relation.
  Det : Set
  Det = Deterministic _⟶_

  -- In a deterministic system, the terminal state reachable from `c` is
  -- unique.  Note the *constructive* content: both derivations are given,
  -- and the conclusion is an equality of states.
  det-terminal : Det → ∀ {c d e}
               → c ⟶* d → Terminal d
               → c ⟶* e → Terminal e
               → d ≡ e
  det-terminal det ε td ε te = refl
  det-terminal det ε td q te = sym (terminal-only td q)
  det-terminal det (r ◅ rs) td ε te = ⊥-elim (te _ r)
  det-terminal det (r ◅ rs) td (r' ◅ rs') te =
    det-terminal det rs td (subst (λ x → x ⟶* _) (sym (det r r')) rs') te
