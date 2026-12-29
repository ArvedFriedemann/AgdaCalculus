{-# OPTIONS --cubical --guardedness #-}
-- Imports every module, to check that the whole project compiles:
--
--     agda src/Everything.agda
--
-- Add new modules here. The options are needed for Equality.Cubical.
module Everything where

import AsciiPrelude
import Equality.Base
import Equality.Propositional
import Equality.Cubical
import Numbers
import Structures
import Inequality
import Reals.Base
import Reals.Space
import Reals.Cauchy
import Spaces.Base
import Spaces.Rational
import Spaces.Rational.Estimates
import Sequences.Base
import Sequences.Cauchy
import Sequences.Equality
import Sequences.Arithmetic
import Sequences.Order
import Sequences.Limit
