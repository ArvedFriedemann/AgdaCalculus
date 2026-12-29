-- Arithmetic on Cauchy sequences of rationals.
--
-- The work is done in Spaces.Rational, where addition and multiplication are
-- shown to be well behaved. Here, they only have to be applied to sequences,
-- like in any applicative:  addLocal <$> x <*> y
module Sequences.Arithmetic where

open import Sequences.Cauchy
open import Spaces.Rational

infixl 6 _+Cauchy_
infixl 7 _*Cauchy_

_+Cauchy_ : CauchySequence ratSpace -> CauchySequence ratSpace -> CauchySequence ratSpace
x +Cauchy y = mapCauchy addLocal x <*>Cauchy y

_*Cauchy_ : CauchySequence ratSpace -> CauchySequence ratSpace -> CauchySequence ratSpace
x *Cauchy y = mapCauchy mulLocal x <*>Cauchy y
