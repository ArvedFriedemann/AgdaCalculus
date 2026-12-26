-- A swappable equality. Nothing here picks propositional or cubical equality:
-- a development takes the equality as a module parameter,
--
--     open import Equality.Base
--     module MyModule (eq : Equality) where
--     open Equality eq
--     open Reasoning
--
-- and whoever imports it passes `propEq` (Equality.Propositional) or
-- `cubicalEq` (Equality.Cubical).
module Equality.Base where

open import AsciiPrelude
open import Relation.Binary.Structures public using (IsEquivalence)
import Relation.Binary.PropositionalEquality.Core as P

private variable
    i j : Level
    A B : Set i
    a b c : A

------------------------------------------------------------------------
-- Equational reasoning for any equivalence relation, including one you
-- define yourself (e.g. on Cauchy sequences):
--
--     a =< a=b >
--     b =<>            -- holds by computation
--     b' =< b=c >
--     c qed
--
-- Open it for one relation per scope: `open Reasoning` (for _===_, below) and
-- `open EqReasoning ...` define the same syntax and clash if both are open.

module EqReasoning {A : Set i} {_=~=_ : A -> A -> Set j}
    (isEquivalence : IsEquivalence _=~=_) where
    open IsEquivalence isEquivalence

    infix  3 _qed
    infixr 2 step-> step->>

    _qed : (a : A) -> a =~= a
    a qed = refl

    step-> : (a : A) {b c : A} -> b =~= c -> a =~= b -> a =~= c
    step-> a b=c a=b = trans a=b b=c

    step->> : (a : A) {b : A} -> a =~= b -> a =~= b
    step->> a a=b = a=b

    syntax step-> a b=c a=b = a =< a=b > b=c
    syntax step->> a a=b = a =<> a=b

------------------------------------------------------------------------
-- The interface

record Equality : Setw where
    infix 4 _===_
    field
        _===_ : {A : Set i} -> A -> A -> Set i
        refl  : a === a
        sym   : a === b -> b === a
        trans : a === b -> b === c -> a === c
        cong  : (f : A -> B) -> a === b -> f a === f b
        subst : (P : A -> Set j) -> a === b -> P a -> P b

    infix 4 _=/=_
    _=/=_ : {A : Set i} -> A -> A -> Set i
    a =/= b = Not (a === b)

    -- cong as an operator:  a=b || f
    infixl 1 _||_
    _||_ : a === b -> (f : A -> B) -> f a === f b
    a=b || f = cong f a=b

    -- What the stdlib structures (Structures.agda) ask of an equality
    ===-isEquivalence : IsEquivalence (_===_ {A = A})
    ===-isEquivalence = record { refl = refl ; sym = sym ; trans = trans }

    module Reasoning {i} {A : Set i} = EqReasoning (===-isEquivalence {A = A})

    -- The stdlib states its lemmas (e.g. about Rat) with propositional
    -- equality. These convert between that and _===_.
    fromProp : a P.≡ b -> a === b
    fromProp P.refl = refl

    toProp : a === b -> a P.≡ b
    toProp {a} a=b = subst (a P.≡_) a=b P.refl
