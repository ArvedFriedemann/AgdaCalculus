module Equality.Propositional where

open import Equality.Base
import Relation.Binary.PropositionalEquality as P

propEq : Equality
propEq = record
    { _===_ = P._≡_
    ; refl  = P.refl
    ; sym   = P.sym
    ; trans = P.trans
    ; cong  = \ f -> P.cong f
    ; subst = \ Q -> P.subst Q
    }
