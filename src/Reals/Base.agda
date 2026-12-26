open import Equality.Base

module Reals.Base (eq : Equality) where

open import AsciiPrelude
open import Numbers
open import Structures

open Equality eq

-- Operations and lemmas for the rationals:  p Q.+ q,  Q.abs-triangle
module Q where
    open RatOp public
    open RatProp public

-- Define the reals here.
--
-- With a plain data or record type of approximations (e.g. Cauchy sequences),
-- equal reals are not _===_. You define your own relation _=~=_ for that, use
-- it in place of _===_ in the structures from Structures.agda, and get
-- equational reasoning for it from `open EqReasoning yourIsEquivalence`.
-- (For reasoning with _===_ instead: `open Reasoning`, locally.)
--
-- For a quotient or higher inductive type, where equal reals are _===_, the
-- constructors need actual cubical paths. That does not work with an abstract
-- `eq`: remove the parameter and use the options from
-- Equality.Cubical in this file.
