------------------------------------------------------------------------
-- Sigma.Computability.LimitTape
--
-- Why the ITTM limit rule is a parameter, not a function.
--
-- An infinite-time machine may mark a fresh cell at every step.  Under the
-- standard (stabilisation) limit rule every cell then has a definite value
-- "at omega", but the resulting tape is no longer finitely described: our
-- `Tape` stores finitely many cells per side and is blank beyond them.
--
-- `no-marked-column` states exactly that obstruction, for an arbitrary
-- symbol type: no tape can be marked at *every* distance to the left.  It
-- is the representational reason why `Computability.InfiniteTime` takes
-- `lim-rule` as a parameter of the model instead of writing down the
-- standard rule — the standard rule need not land in `Tape Symbol`.
-- `Examples.MarkWalker` instantiates it with a concrete machine.
--
-- What this does NOT say: it is not a claim about which computations exist,
-- nor about super-Turing power.  It is a statement about this tape type.
------------------------------------------------------------------------
module Sigma.Computability.LimitTape where

open import Sigma.Prelude
open import Sigma.Computability.Tape

module _ {S : Set} (blank : S) where

  -- Beyond the stored cells everything is blank.
  lookup-length : ∀ (xs : List S) → lookupʷ blank xs (length xs) ≡ blank
  lookup-length []       = refl
  lookup-length (_ ∷ xs) = lookup-length xs

  -- A tape cannot be marked at every distance to the left.
  no-marked-column : ∀ (mark : S) → mark ≢ blank
                   → ¬ Σ (Tape S) (λ t → ∀ k → leftAt blank t (suc k) ≡ mark)
  no-marked-column mark mark≢blank (t , all-marked) =
    mark≢blank (trans (sym (all-marked (length (left t))))
                      (lookup-length (left t)))
