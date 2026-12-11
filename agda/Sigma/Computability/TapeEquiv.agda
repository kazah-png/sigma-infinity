------------------------------------------------------------------------
-- Sigma.Computability.TapeEquiv
--
-- Observational equivalence of tapes.
--
-- Two tapes are equivalent when every cell to the left and to the right
-- of the focus agrees.  This relation —
--
--   * is an equivalence relation (reflexive, symmetric, transitive);
--   * is a congruence for the tape operations: writing the same symbol,
--     moving left, moving right, and moving in a direction all preserve
--     it;
--   * holds between `moveL (moveR t)` and `t`, which is the formal
--     statement that walking one cell and coming back changes nothing
--     observable.
--
-- The relation is *not* equality of records: it quotients away the blank
-- padding that a machine materialises when it explores fresh cells.  That
-- is precisely why it is the right notion for "same tape content".
------------------------------------------------------------------------
module Sigma.Computability.TapeEquiv where

open import Sigma.Prelude
open import Sigma.Computability.Tape

module Equiv {S : Set} (blank : S) where

  infix 4 _≈ₜ_

  _≈ₜ_ : Tape S → Tape S → Set
  t ≈ₜ u = (∀ k → rightAt blank t k ≡ rightAt blank u k)
         × (∀ k → leftAt blank t k ≡ leftAt blank u k)

  ≈ₜ-refl : ∀ {t : Tape S} → t ≈ₜ t
  ≈ₜ-refl = (λ _ → refl) , (λ _ → refl)

  ≈ₜ-sym : ∀ {t u : Tape S} → t ≈ₜ u → u ≈ₜ t
  ≈ₜ-sym (r , l) = (λ k → sym (r k)) , (λ k → sym (l k))

  ≈ₜ-trans : ∀ {t u v : Tape S} → t ≈ₜ u → u ≈ₜ v → t ≈ₜ v
  ≈ₜ-trans (r₁ , l₁) (r₂ , l₂) =
    (λ k → trans (r₁ k) (r₂ k)) , (λ k → trans (l₁ k) (l₂ k))

  ----------------------------------------------------------------------
  -- Congruences

  -- Reading past the focus ignores the focus itself.
  rightAt-tail : ∀ (t : Tape S) k → rightAt blank t (suc k) ≡ lookupʷ blank (right t) k
  rightAt-tail (mkTape l f r) k = refl

  leftAt-tail : ∀ (t : Tape S) k → leftAt blank t (suc k) ≡ lookupʷ blank (left t) k
  leftAt-tail (mkTape l f r) k = refl

  moveR-cong : ∀ {t u : Tape S} → t ≈ₜ u → moveR blank t ≈ₜ moveR blank u
  moveR-cong {t} {u} (r , l) =
    (λ k → trans (moveR-rightAt blank t k)
                  (trans (r (suc k)) (sym (moveR-rightAt blank u k)))) , rm
    where
    rm : ∀ k → leftAt blank (moveR blank t) k ≡ leftAt blank (moveR blank u) k
    rm zero    = trans (focus-moveR blank t) (trans (r 1) (sym (focus-moveR blank u)))
    rm (suc k) = trans (moveR-leftAt blank t k)
                      (trans (l k) (sym (moveR-leftAt blank u k)))

  moveL-cong : ∀ {t u : Tape S} → t ≈ₜ u → moveL blank t ≈ₜ moveL blank u
  moveL-cong {t} {u} (r , l) =
    lm , (λ k → trans (moveL-leftAt blank t k)
                     (trans (l (suc k)) (sym (moveL-leftAt blank u k))))
    where
    lm : ∀ k → rightAt blank (moveL blank t) k ≡ rightAt blank (moveL blank u) k
    lm zero    = trans (focus-moveL blank t) (trans (l 1) (sym (focus-moveL blank u)))
    lm (suc k) = trans (moveL-rightAt blank t k)
                      (trans (r k) (sym (moveL-rightAt blank u k)))

  -- Writing the same symbol in both tapes.
  write-cong : ∀ (s : S) {t u : Tape S} → t ≈ₜ u
             → write blank s t ≈ₜ write blank s u
  write-cong s {t} {u} (r , l) = wr , wl
    where
    wr : ∀ k → rightAt blank (write blank s t) k ≡ rightAt blank (write blank s u) k
    wr zero    = refl
    wr (suc k) = r (suc k)

    wl : ∀ k → leftAt blank (write blank s t) k ≡ leftAt blank (write blank s u) k
    wl zero    = refl
    wl (suc k) = l (suc k)

  -- Moving in a direction preserves equivalence.
  move-cong : ∀ (d : Dir) {t u : Tape S} → t ≈ₜ u
            → move blank d t ≈ₜ move blank d u
  move-cong L {t} {u} h = moveL-cong {t} {u} h
  move-cong R {t} {u} h = moveR-cong {t} {u} h
  move-cong N {t} {u} h = h

  ----------------------------------------------------------------------
  -- Walking one cell and coming back changes nothing observable

  moveL-moveR : ∀ (t : Tape S) → moveL blank (moveR blank t) ≈ₜ t
  moveL-moveR t = moveR-moveL-rightAt blank t , moveR-moveL-leftAt blank t

  -- The other direction: stepping right and then left.  Together with
  -- `moveL-moveR` this says that a one-cell excursion is invisible from
  -- both sides.
  moveR-moveL : ∀ (t : Tape S) → moveR blank (moveL blank t) ≈ₜ t
  moveR-moveL t = rm , lm
    where
    rm : ∀ k → rightAt blank (moveR blank (moveL blank t)) k
             ≡ rightAt blank t k
    rm k = trans (moveR-rightAt blank (moveL blank t) k) (moveL-rightAt blank t k)

    lm : ∀ k → leftAt blank (moveR blank (moveL blank t)) k
             ≡ leftAt blank t k
    lm zero    = trans (focus-moveR blank (moveL blank t)) (moveL-rightAt blank t zero)
    lm (suc k) = trans (moveR-leftAt blank (moveL blank t) k) (moveL-leftAt blank t k)
