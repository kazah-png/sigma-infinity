------------------------------------------------------------------------
-- Sigma.Computability.Tape
--
-- Two-way infinite tapes over an arbitrary symbol type `S`.
--
-- A tape is a focus cell, a reversed list of the cells to its left, and a
-- list of the cells to its right.  Cells outside the stored lists are
-- blank, so the tape is always infinite and `rightAt`/`leftAt` are total,
-- falling back to `blank`.
--
-- The tape is indexed by `S` (not by an `Alphabet` record) so that type
-- inference stays syntactic; `blank` is an explicit parameter of the
-- operations that need it.
--
-- The theorems that matter are the *content* laws: moving right and then
-- left restores the viewed content on both sides.  The record itself is
-- not restored literally, because walking into unvisited territory
-- materialises a blank cell; that cell is invisible through
-- `leftAt`/`rightAt`, which is why the laws are stated content-wise.
------------------------------------------------------------------------
module Sigma.Computability.Tape where

open import Sigma.Prelude

------------------------------------------------------------------------
-- Directions

data Dir : Set where
  L R N : Dir

------------------------------------------------------------------------
-- Tapes

record Tape (S : Set) : Set where
  constructor mkTape
  field
    left  : List S
    focus : S
    right : List S

open Tape public

module _ {S : Set} (blank : S) where

  ----------------------------------------------------------------------
  -- Elementary operations

  read : Tape S → S
  read = focus

  write : S → Tape S → Tape S
  write s t = record t { focus = s }

  moveL : Tape S → Tape S
  moveL (mkTape []       f r) = mkTape []       blank (f ∷ r)
  moveL (mkTape (l ∷ ls) f r) = mkTape ls       l     (f ∷ r)

  moveR : Tape S → Tape S
  moveR (mkTape l f [])       = mkTape (f ∷ l) blank []
  moveR (mkTape l f (r ∷ rs)) = mkTape (f ∷ l) r     rs

  move : Dir → Tape S → Tape S
  move L = moveL
  move R = moveR
  move N = id

  ----------------------------------------------------------------------
  -- Inspection of the infinite tape

  lookupʷ : List S → ℕ → S
  lookupʷ []       _       = blank
  lookupʷ (x ∷ _)  zero    = x
  lookupʷ (_ ∷ xs) (suc k) = lookupʷ xs k

  -- Cell at distance k to the right of the focus (0 = focus).
  rightAt : Tape S → ℕ → S
  rightAt t k = lookupʷ (focus t ∷ right t) k

  -- Cell at distance k to the left of the focus (0 = focus).
  leftAt : Tape S → ℕ → S
  leftAt t k = lookupʷ (focus t ∷ left t) k

  ----------------------------------------------------------------------
  -- Size of the visited region

  visited : Tape S → ℕ
  visited t = suc (length (left t) + length (right t))

  ----------------------------------------------------------------------
  -- Read/write laws

  read-write : ∀ (s : S) (t : Tape S) → read (write s t) ≡ s
  read-write s t = refl

  write-write : ∀ (s s' : S) (t : Tape S) → write s (write s' t) ≡ write s t
  write-write s s' t = refl

  write-read : ∀ (t : Tape S) → write (read t) t ≡ t
  write-read (mkTape l f r) = refl

  ----------------------------------------------------------------------
  -- Movement laws: reading at distance k after a move is reading at
  -- distance k -/+ 1 before it.

  moveR-rightAt : ∀ (t : Tape S) (k : ℕ) → rightAt (moveR t) k ≡ rightAt t (suc k)
  moveR-rightAt (mkTape l f [])       zero    = refl
  moveR-rightAt (mkTape l f [])       (suc k) = refl
  moveR-rightAt (mkTape l f (r ∷ rs)) k       = refl

  moveR-leftAt : ∀ (t : Tape S) (k : ℕ) → leftAt (moveR t) (suc k) ≡ leftAt t k
  moveR-leftAt (mkTape l f [])       k = refl
  moveR-leftAt (mkTape l f (r ∷ rs)) k = refl

  moveL-leftAt : ∀ (t : Tape S) (k : ℕ) → leftAt (moveL t) k ≡ leftAt t (suc k)
  moveL-leftAt (mkTape [] f r)        zero    = refl
  moveL-leftAt (mkTape [] f r)        (suc k) = refl
  moveL-leftAt (mkTape (l ∷ ls) f r)  k       = refl

  moveL-rightAt : ∀ (t : Tape S) (k : ℕ) → rightAt (moveL t) (suc k) ≡ rightAt t k
  moveL-rightAt (mkTape [] f r)        k = refl
  moveL-rightAt (mkTape (l ∷ ls) f r)  k = refl

  focus-moveR : ∀ (t : Tape S) → focus (moveR t) ≡ rightAt t 1
  focus-moveR (mkTape l f [])       = refl
  focus-moveR (mkTape l f (r ∷ rs)) = refl

  focus-moveL : ∀ (t : Tape S) → focus (moveL t) ≡ leftAt t 1
  focus-moveL (mkTape [] f r)        = refl
  focus-moveL (mkTape (l ∷ ls) f r)  = refl

  ----------------------------------------------------------------------
  -- Retreating after advancing restores the tape content

  moveR-moveL-rightAt : ∀ (t : Tape S) (k : ℕ)
                      → rightAt (moveL (moveR t)) k ≡ rightAt t k
  moveR-moveL-rightAt (mkTape l f [])       zero          = refl
  moveR-moveL-rightAt (mkTape l f [])       (suc zero)    = refl
  moveR-moveL-rightAt (mkTape l f [])       (suc (suc k)) = refl
  moveR-moveL-rightAt (mkTape l f (r ∷ rs)) k = refl

  moveR-moveL-leftAt : ∀ (t : Tape S) (k : ℕ)
                     → leftAt (moveL (moveR t)) k ≡ leftAt t k
  moveR-moveL-leftAt (mkTape l f [])       k = refl
  moveR-moveL-leftAt (mkTape l f (r ∷ rs)) k = refl
