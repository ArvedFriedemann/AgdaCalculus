{-# OPTIONS --cubical --guardedness #-}
-- Every module importing this one needs these two options as well
-- (--guardedness because the cubical library is built with it).
module Equality.Cubical where

open import Equality.Base
import Cubical.Foundations.Prelude as C

cubicalEq : Equality
cubicalEq = record
    { _===_ = C._≡_
    ; refl  = C.refl
    ; sym   = C.sym
    ; trans = C._∙_
    ; cong  = C.cong
    ; subst = C.subst
    }
