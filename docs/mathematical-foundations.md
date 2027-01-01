# Mathematical foundations

## Setting

The development is written in Agda 2.9.0 against agda-stdlib 2.4.1, in
plain Martin-Löf type theory with `--safe`-compatible features only.
There are **no postulates**, no `trustMe`, no `--allow-unsolved-metas`, and
no use of the law of excluded middle.  Where a classical fact would be
needed, the statement is either (a) restricted to decidable data, or
(b) taken as an explicit hypothesis in a record.

The choice is deliberate: a laboratory for hypercomputation that silently
assumed classical logic would be unable to distinguish "the machine
converges" from "it is not the case that the machine diverges".

## Layer 1 — Logic and relations (`Sigma.Logic`)

| Module | Content |
| --- | --- |
| `Prelude` | curated re-exports: `ℕ`, `Bool`, `Maybe`, `List`, `Σ`, `⊎`, `≡`, `Dec`; project abbreviations `DecEq`, `Rel`, `Pred`. |
| `Connectives` | `¬?`, `∧?`, `∨?`, `→?`, `decToSum`, `dec-stable`, `Stable`, `excluded-middle-¬¬`. |
| `Relations` | relation vocabulary; `wf-irreflexive` (well-founded ⇒ irreflexive); **`wf-no-descent`** (no infinite descending sequence). |

`wf-no-descent` is the engine of every unconditional non-termination
argument: if a configuration sequence strictly descends in a well-founded
order, it is finite, so a machine that keeps stepping forever cannot have a
final configuration.  The proof is by recursion on the accessibility
predicate, and it is the reason `Spinner` can prove non-halting rather than
merely observe it at bounded depth.

## Layer 2 — Ordinals (`Sigma.Ordinals`)

### Presentations, not sets

An `OrdinalPresentation` is a carrier with:

* a strict order `_<ᵒ_`, transitive and well founded;
* a least element with `zero-min : ∀ o → ¬ (o <ᵒ zero)`;
* a partial immediate successor: `succ : Carrier → Maybe Carrier`, with
  `succ-above` (it lies above its argument) and `succ-least` (nothing lies
  strictly between).

Three distinctions are maintained throughout:

1. a *presentation* is an order type, not a von Neumann ordinal — no
   hereditary sets, no extensionality;
2. a *notation system* is syntax with a translation; this repository does
   not (yet) contain one beyond the pair representation below;
3. **finite ordinals are not presentations**: the largest element of
   `Fin (suc n)` has no successor inside the carrier, which is precisely
   why `succ` is `Maybe`-valued.

### Finite ordinals and ω

`Sigma.Ordinals.Finite` provides

* `NatOrd : OrdinalPresentation` — carrier `ℕ`, order `<`, well-foundedness
  from `Data.Nat.Induction.<-wellFounded`.  Its order type is ω, the set of
  finite ordinals; it is successor-closed, which is exactly the property
  finite ordinals lack.
* `FiniteOrdinal = Fin`, with `finite-wf`, `finite-total-order` and
  `fin-bounded` (every index of `Fin (suc n)` is `≤ n`).
* ordinal addition on the finite fragment, proved to coincide with
  natural-number addition — hence `+ᵒ-assoc`, `+ᵒ-identityˡ/ʳ`, and
  **`+ᵒ-comm`**, explicitly flagged as a finite-fragment-only phenomenon.
* `no-finite-descent`, the instantiation of `wf-no-descent` at ω.

### Ordinals below ω²

`Sigma.Ordinals.OmegaSquared` implements the first genuinely transfinite
fragment.  The carrier is `ℕ × ℕ`, where `(a , n)` denotes `ω·a + n`, and
the order is lexicographic with the coefficient first.

Proved:

| Theorem | Statement |
| --- | --- |
| `<ω²-irrefl` | irreflexivity |
| `<ω²-trans` | transitivity |
| `<ω²-trichotomous` | `x < y ⊎ x ≡ y ⊎ y < x`, by `Nat.<-cmp` |
| `<ω²-wf` | well-foundedness, by lexicographic induction on two `Acc` witnesses |
| `<ω²-no-descent` | no infinite descending sequence |
| `+ᵒ-assoc` | ordinal addition is associative |
| `+ᵒ-identityˡ`, `+ᵒ-identityʳ` | both units |
| `+ᵒ-monoʳ-<`, `+ᵒ-reflectʳ-<`, `+ᵒ-cancelˡ` | a fixed left summand gives a strict order embedding and is cancellable |
| `+ᵒ-monoˡ-fin-<`, `+ᵒ-reflectˡ-fin-<`, `+ᵒ-cancelʳ-fin` | a fixed **finite** right summand gives a strict order embedding and is cancellable |
| `+ᵒ-cancelʳ-inf-lead`, `+ᵒ-absorb-tail` | after adding the same infinite right summand, equality is equivalent to equality of the original leading coefficients |
| `+ᵒ-right-difference`, `+ᵒ-right-difference-unique` | for p ≤ q, construct the unique right summand r with p + r = q |
| `+ᵒ-left≤sum`, `+ᵒ-right-difference-order` | a sum cannot be smaller than its left summand; a right difference exists only for an ordered pair |
| `1+ω`, `ω+1`, `ω+1≢ω`, `+ᵒ-¬comm` | **addition is not commutative**: `1 + ω = ω ≠ ω + 1` |
| `fs-below`, `fs-increasing`, `fs-cofinal` | `k ↦ (a , k)` is a fundamental sequence at the limit `(suc a , 0)`, strictly below it and cofinal in it |
| `<ω²-asym` | asymmetry |
| `<ω²-toTri`, `<ω²-isStrictTotalOrder`, `<ω²-strictTotalOrder` | the order is exposed as the standard library's `StrictTotalOrder`, so library code (`_<?_`, sorting, AVL) can consume it |

The addition is defined by absorption:

```
(a , m) + (b , n) = (a , m + n)      if b = 0
                  = (a + b , n)      if b > 0
```

which is exactly `n + ω·b = ω·b` for `b > 0`.  The non-commutativity
witness is therefore not a syntactic accident: `1 + ω` and `ω + 1` are
different ordinals and the proof of difference goes through `proj₂`.

The order and cancellation proofs give the precise boundary of
absorption: adding a fixed ordinal on the left always preserves and
reflects strict order in the right argument. Adding a fixed finite
ordinal on the right also preserves and reflects order in the left
argument. For an infinite right summand `(suc c , k)`, the equality
of the two sums is equivalent to equality of the leading coefficients
of the original left summands; their finite tails need not agree.
For example, `(2 , 1) + (3 , 7) = (2 , 99) + (3 , 7) = (5 , 7)`.
Hence arbitrary right cancellation and strict monotonicity in the
left argument are false. These laws follow constructively from
natural-number addition and lexicographic trichotomy; they make
no claim about ordinals outside the fragment.

For p ≤ q there is also a constructive right difference, returned
as a dependent pair containing r and the proof p + r = q. For finite
tail growth in the same leading block, r is finite. For a strict
increase in the leading coefficient, r has the positive coefficient
difference and q's finite tail: for example (2, 99) + (3, 7) = (5, 7).
Equal endpoints give zero. Left cancellation proves uniqueness, and
the sum-order theorem excludes solutions with q < p. This is ordinal
right subtraction for ordered endpoints, not commutative or truncated
natural subtraction.

At each nonzero limit (suc a, 0), the sequence k ↦ (a, k) is strictly
increasing and below the limit. The cofinality proof supplies an explicit
index strictly exceeding any given lower ordinal: 0 from an earlier
block, or the successor of its tail in the same block.

### What is *not* here

* No Cantor normal form beyond exponent 1 (i.e. nothing above ω²).
* No ε₀, no Veblen hierarchy, no ordinal collapsing.
* No ordinal multiplication by an infinite ordinal, and no
  exponentiation.  What *is* available is multiplication by a finite
  ordinal (`Sigma.Ordinals.Multiples`, `_*ⁿ_`), which stays inside the
  fragment: `(0 , b) *ⁿ n = (0 , b * n)` for finite ordinals, and
  `(a+1 , b) *ⁿ (n+1) = (a+1 * (n+1) , b)` because the finite addends are
  absorbed.  `*ⁿ-assoc` proves that successive finite right factors
  compose: `(p *ⁿ m) *ⁿ n = p *ⁿ (m * n)`.  This does not imply
  distribution over the ordinal base: `*ⁿ-¬distribʳ` witnesses the
  failure at `(ω + 1) *ⁿ 2` (finite tail 1 rather than 2).
  A positive finite multiplier is a strict order embedding of the bases
  in this fragment: `*ⁿ-monoˡ-<` and `*ⁿ-reflectˡ-<` prove preservation
  and reflection. Conversely, for a positive base `p`, the map from finite
  indices `n ↦ p *ⁿ n` preserves and reflects strict order
  (`*ⁿ-monoʳ-<`, `*ⁿ-reflectʳ-<`). The closed forms prove preservation
  by cases on the leading coefficients; reflection follows from
  trichotomy and asymmetry. The positivity hypotheses are necessary:
  a zero multiplier sends every base to zero, and the zero base sends
  every index to zero.
  For an infinite divisor `p = (suc a , b)`, `*ⁿ-divide-infinite`
  constructs a record `FiniteDivision p q` for every dividend in the
  fragment. Its natural quotient `k` and ordinal remainder `r`
  carry proofs that `r <ω² p` and `(p *ⁿ k) +ᵒ r ≡ q`.
  Subtracting a right difference `p +ᵒ r = q` decreases the dividend
  strictly, since the divisor has positive leading coefficient; the
  algorithm uses `<ω²-wf`, not a termination axiom or a search bound.
  The left-successor law `*ⁿ-sucˡ` and associativity assemble the
  equation after each recursive step. For example, with `p = (2 , 5)`,
  dividend `(4 , 1)` gives quotient 1 and remainder `(2 , 1)`,
  while dividend `(4 , 9)` gives quotient 2 and remainder `(0 , 4)`.
  In the first case the tail is too small to reach the next multiple.
  The theorem `*ⁿ-division-unique` applies to every positive divisor
  whenever a finite-quotient decomposition exists: bounded remainders
  keep distinct multiples in strictly separated blocks, and left
  cancellation handles equal indices. This is not a general ordinal
  division operation; `*ⁿ-no-fin-div-inf` proves that a finite divisor
  and finite quotient cannot decompose an infinite dividend with a
  remainder strictly below the divisor.
  For finite `p = (0 , suc b)` and `q = (0 , n)`,
  `*ⁿ-divide-finite` instead lifts the standard library's natural
  quotient `n / suc b` and remainder `n % suc b` through the
  finite multiplication closed form. The natural Euclidean identity
  and strict remainder bound supply the two proof fields. No
  additional postulate or recursion principle is needed.
  `*ⁿ-no-div-zero` rules out a strict remainder below zero for any
  dividend. The four cases therefore give a complete constructive
  decision `*ⁿ-division? p q : Dec (FiniteDivision p q)`:
  yes for infinite divisors, yes for positive finite divisors with
  finite dividends, no for zero divisors, and no for positive
  finite divisors with infinite dividends. A negative decision
  carries a proof of impossibility. The computational projection
  `finite-division-components` returns the quotient/remainder pair
  inside `just` or `nothing` in the impossible cases; this is only
  a decision for finite quotients within the existing fragment.
  For each witness with quotient `k`, the interval
  `p *ⁿ k ≤ q < p *ⁿ (suc k)` is proved by
  `*ⁿ-division-lower` and `*ⁿ-division-upper`. The non-strict
  ordinal comparison here is the sum of strict order and equality.
  Conversely, `*ⁿ-division-from-bounds` constructs the right
  difference from the lower bound and reflects the upper bound
  through addition by the fixed multiple. It returns a dependent
  pair: a division witness and proof that its quotient is exactly
  the supplied index. No independent positivity assumption is needed
  for the interval construction; `*ⁿ-division-positive` derives
  positivity from any valid witness. For two witnesses with the
  same divisor, `*ⁿ-division-index-<` proves that a strictly
  increasing quotient gives a strictly increasing dividend, and
  `*ⁿ-division-mono` proves the complementary nondecreasing
  quotient property for ordered dividends. A dividend can increase
  inside its block without changing the quotient. In particular,
  the interval for `p = (2 , 5)`, `q = (4 , 1)` is
  `(2 , 5) ≤ q < (4 , 5)` and the reconstructed remainder
  is `(2 , 1)`, not a natural tail. Within a common quotient block,
  `*ⁿ-division-remainder-<` and `*ⁿ-division-remainder-reflect`
  transfer strict order between dividends and their remainders in both
  directions, by adding or cancelling the fixed left multiple.
  Consequently `*ⁿ-division-lex-<` and `*ⁿ-division-lex-reflect`
  characterize strict dividend order by the lexicographic sum
  `k < l ⊎ (k ≡ l × r <ω² s)`, where `(k , r)` and `(l , s)`
  are valid components for the same divisor. The remainder alone
  is not monotone across blocks: for `p = (2 , 5)` the dividend
  increases from `(4 , 1)` to `(4 , 5)` as the remainder falls from
  `(2 , 1)` to zero. The two equality theorems
  `*ⁿ-division-components-equal` and `*ⁿ-division-equal-components`
  characterize equality of dividends by equality of the components,
  without asserting equality of the witness proof fields or requiring
  a separate positivity premise.
  If `q = p *ⁿ k +ᵒ r`, translating the dividend by the left
  multiple `p *ⁿ n` gives exactly the components `(n + k , r)`.
  `*ⁿ-division-shift` constructs that witness by associativity and
  the finite-index addition law; `*ⁿ-division-shift-components`
  proves its components agree with any independent witness for
  the translated dividend. For example, with `p = (2 , 5)`,
  translating `q = (4 , 1)` by three copies of `p` gives
  `(10 , 1)`, with components `(4 , (2 , 1))`: the
  infinite remainder absorbs the preceding finite tail.
  Conversely, `*ⁿ-division-unshift` constructs a witness for
  the original dividend with quotient `k` and unchanged remainder
  if the translated witness has quotient `n + k`. This is left
  cancellation, not commutativity of ordinal addition.
  For right addition by an arbitrary term `t` in the fragment, if
  `q = p *ⁿ k +ᵒ r` and `r +ᵒ t = p *ⁿ l +ᵒ s` with both
  remainders strictly below `p`, then `q +ᵒ t` has the components
  `(k + l , s)`. `*ⁿ-division-append` constructs this carry witness
  and `*ⁿ-division-append-components` relates any independent
  witness for the sum by uniqueness. For instance, starting from
  `p = (2 , 5)` and `q = (4 , 1)`, append `t = (1 , 3)`;
  the previous remainder `(2 , 1)` becomes `(3 , 3)` and divides
  as one further multiple plus `(1 , 3)`. The new dividend
  `(5 , 3)` therefore has components `(2 , (1 , 3))`.
  `*ⁿ-division-unappend` proves the converse: the whole-sum witness
  implies a remainder-sum witness with quotient equal to the difference
  of the two quotients and with the same final remainder. Quotient
  monotonicity guarantees the difference is exact, not an arbitrary
  truncated subtraction. `*ⁿ-division-append-refute` propagates
  impossibility from the remainder sum to the whole sum. This is a
  directed carry law for ordinal addition, not a componentwise
  addition rule for two independently divided dividends.
  `no-ω·ω` proves the fragment cannot be extended this way:
  no element of it lies above every `(n , 0)`, so `ω · ω` has no
  representative below ω².
* No general suprema: only the one cofinality result above.
* Transfinite recursion is not available as a general principle here; the
  transfinite part of the semantics (`Sigma.Ordinals.Stages`) is phrased as
  an inductive *relation* over stage syntax rather than as a recursive
  definition.

### Documented path to Cantor normal form

1. Terms `ω^a · c + b` with `a`, `b` in normal form and exponents weakly
   decreasing; an `IsCNF` invariant carried as an index.
2. Well-foundedness by the standard "exponent measure": the multiset of
   exponents decreases under the order, formalised via accessibility on
   finitely-supported functions rather than lists, to avoid a quotient.
3. Comparison by the standard algorithm, with a proof that it agrees with
   the order induced by the fundamental sequences.
4. Addition and multiplication by the standard recursive definitions, with
   associativity proved by well-founded induction on the exponent sum.
5. Only then does ε₀ become reachable, by iterating the notation to its
   least fixed point — a step that will need either a coalgebraic
   presentation or an indexed family `CNF n` with an explicit height.

## Layer 3 — Computability (`Sigma.Computability`)

* `Alphabet` — carrier, decidable equality, blank.
* `Tape` — focus + reversed left list + right list; total `rightAt` and
  `leftAt` with blank fallback; read/write laws; movement laws; and the
  content laws `moveR-moveL-rightAt` / `moveR-moveL-leftAt`: advancing and
  retreating restores the tape *content* (the record itself is not
  restored, because walking into unvisited territory materialises a blank).
* `TapeEquiv` — observational equivalence of tapes (all cells agree), an
  equivalence relation and a congruence for `write`/`move`, with
  `moveL (moveR t) ≈ₜ t`.
* `Partial` — `A → Maybe B`, Kleisli composition, pointwise associativity
  and both identities.
* `Oracle` — total Boolean oracles; query state; determinism; locality
  (`step-locality`): a step depends on the oracle only through the answer
  at the number the machine asks about.
* `InfiniteTime`, `Accelerating`, `BSM` — see `docs/computational-models.md`
  and `docs/semantics.md`.
* `Comparison` — a data table of model profiles with `provedHere : Bool`
  recording which relations are actually established in this repository.
