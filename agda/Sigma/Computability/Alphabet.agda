------------------------------------------------------------------------
-- Sigma.Computability.Alphabet
--
-- Alphabets.
--
-- An alphabet is a type of symbols with decidable equality and a
-- distinguished blank symbol.  The blank is what an unvisited tape cell
-- contains; it is not an "empty" value but an ordinary symbol that happens
-- to be the default.
--
-- Nothing here depends on the machine model: oracle machines, BSS machines
-- and infinite-time machines all share this notion of alphabet.
--
-- Note on representation.  Words are plain lists of symbols; we do not
-- introduce a `Word` abbreviation, because abbreviations over record
-- projections interfere with Agda's unification (`Symbol ?A =?= Symbol A`
-- is not solved for projections).  Keeping the carrier type `Symbol A`
-- explicit in signatures keeps type inference predictable.
------------------------------------------------------------------------
module Sigma.Computability.Alphabet where

open import Sigma.Prelude

record Alphabet : Set₁ where
  field
    Symbol : Set
    _≟_ : DecEq Symbol
    blank : Symbol
