-- Arithmetic on Cauchy sequences of rationals.
--
-- The work is done in Spaces.Rational, where addition and multiplication are
-- shown to be well behaved. Here, they only have to be applied to sequences,
-- like in any applicative.
module Sequences.Arithmetic where

open import AsciiPrelude
open import Numbers
open import Sequences.Cauchy
open import Sequences.Equality
open import Spaces.Rational

open RatOp using (0e)

infixl 6 _+Cauchy_
infixl 7 _*Cauchy_
infix 8 -Cauchy_

_+Cauchy_ : CauchySequence ratSpace -> CauchySequence ratSpace -> CauchySequence ratSpace
x +Cauchy y = addLocal <$>Cauchy x <*>Cauchy y

_*Cauchy_ : CauchySequence ratSpace -> CauchySequence ratSpace -> CauchySequence ratSpace
x *Cauchy y = mulLocal <$>Cauchy x <*>Cauchy y

-Cauchy_ : CauchySequence ratSpace -> CauchySequence ratSpace
-Cauchy x = negLocal <$>Cauchy x

-- A single rational number
constant : Rat -> CauchySequence ratSpace
constant a = pureCauchy a one

-- 1/x, for an x that is apart from 0. The evidence says how far away x stays (c)
-- and from which index on (N). The members before that are dropped, because
-- they could be 0.
reciprocal : (x : CauchySequence ratSpace) -> x # constant 0e -> CauchySequence ratSpace
reciprocal x (c , N , notNear) = recipLocal c <$>Cauchy
    dropTo (_awayFrom0By c) x N (\ n h -> not-near-0-to-away c (notNear n h))
