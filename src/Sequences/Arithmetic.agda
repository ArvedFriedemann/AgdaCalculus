-- Arithmetic on Cauchy sequences of rationals.
--
-- The work is done in Spaces.Rational, where addition and multiplication are
-- shown to be well behaved. Here, they only have to be applied to sequences,
-- like in any applicative.
module Sequences.Arithmetic where

open import Sequences.Cauchy
open import Spaces.Rational

infixl 6 _+Cauchy_
infixl 7 _*Cauchy_
infix 8 -Cauchy_

_+Cauchy_ : CauchySequence ratSpace -> CauchySequence ratSpace -> CauchySequence ratSpace
x +Cauchy y = addLocal <$>Cauchy x <*>Cauchy y

_*Cauchy_ : CauchySequence ratSpace -> CauchySequence ratSpace -> CauchySequence ratSpace
x *Cauchy y = mulLocal <$>Cauchy x <*>Cauchy y

-Cauchy_ : CauchySequence ratSpace -> CauchySequence ratSpace
-Cauchy x = negLocal <$>Cauchy x
