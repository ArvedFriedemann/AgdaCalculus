-- What it means to be the real numbers: a complete ordered field.
--
-- Everything built on top should only use this interface, and not how the reals
-- are constructed:
--
--     module MyCalculus (reals : Reals) where
--     open Reals reals          -- x + y,  x < y,  +-comm,  limit, ...
--     open RealReasoning        -- begin x =< ... > y << ... > z qed
--
-- Reals.Cauchy implements it, with Cauchy sequences of rationals.
--
-- The interface has three parts, like the structures in the stdlib:
--
--     RawReals   the operations
--     IsReals    their laws
--     Reals      both together
module Reals.Base where

open import AsciiPrelude
open import Equality.Base using (IsEquivalence)
open import Inequality
open import Numbers
open import Sequences.Base using (Sequence; IsCauchy; ConvergesTo)
open import Structures

------------------------------------------------------------------------
-- The operations

record RawReals : Set1 where
    infix  8 -_ 1/_
    infixl 7 _*_ _/_
    infixl 6 _+_ _-_
    infix  4 _~_ _<_ _<=_ _#_

    field
        Real : Set
        -- Equality. Different sequences can stand for the same number, so this
        -- is not _===_.
        _~_ : Real -> Real -> Set
        _<_ : Real -> Real -> Set
        fromRat : Rat -> Real
        _+_ _*_ : Real -> Real -> Real
        -_ : Real -> Real

    0e : Real
    0e = fromRat RatOp.0e

    1e : Real
    1e = fromRat RatOp.1e

    _-_ : Real -> Real -> Real
    x - y = x + - y

    _<=_ : Real -> Real -> Set
    x <= y = Not (y < x)

    -- Apart. Says more than Not (x ~ y): we know which one is larger, and _<_
    -- knows by how much.
    _#_ : Real -> Real -> Set
    x # y = x < y or y < x

    field
        -- Like for Rat, the evidence is an instance argument. If it is in
        -- scope as an instance, one can just write 1/ x.
        1/_ : (x : Real) -> {{x # 0e}} -> Real

    _/_ : (x y : Real) -> {{y # 0e}} -> Real
    x / y = x * 1/ y

    PositiveReal : Set
    PositiveReal = exists[ eps of Real ] 0e < eps

    -- abs (x - y) < eps, without needing abs. This is also the closeness of the
    -- space of reals, see Reals.Space.
    NearReal : PositiveReal -> Real -> Real -> Set
    NearReal eps x y = x - y < fst eps and y - x < fst eps

    field
        limit : (s : Sequence Real) -> IsCauchy NearReal s -> Real

------------------------------------------------------------------------
-- The laws

record IsReals (raw : RawReals) : Set where
    open RawReals raw

    field
        -- Field
        isCommutativeRing : IsCommutativeRing _~_ _+_ _*_ -_ 0e 1e
        1/-inverse : (x : Real) {{x#0 : x # 0e}} -> 1/ x * x ~ 1e

        -- Order
        <-irrefl : {x : Real} -> Not (x < x)
        <-trans : {x y z : Real} -> x < y -> y < z -> x < z
        <-cong : {x x' y y' : Real} -> x ~ x' -> y ~ y' -> x < y -> x' < y'
        -- These two replace trichotomy (x < y or x ~ y or y < x). That would
        -- need a program that decides if two reals are equal, but no finite
        -- number of members of a sequence can tell. What we can do:
        --
        --   * If there is a gap between x and y, any z is above the lower end
        --     or below the upper end. An approximation of z is enough to tell.
        --   * If neither is smaller, they are equal.
        <-split : {x y : Real} -> x < y -> (z : Real) -> x < z or z < y
        <=-antisym : {x y : Real} -> x <= y -> y <= x -> x ~ y

        -- Order and arithmetic
        0<1 : 0e < 1e
        +-mono-< : {x y : Real} (z : Real) -> x < y -> x + z < y + z
        *-positive : {x y : Real} -> 0e < x -> 0e < y -> 0e < x * y

        -- The rationals are part of the reals, and there is one in every gap.
        -- So no real is infinitely large or small.
        fromRat-+ : (p q : Rat) -> fromRat (p RatOp.+ q) ~ fromRat p + fromRat q
        fromRat-* : (p q : Rat) -> fromRat (p RatOp.* q) ~ fromRat p * fromRat q
        fromRat-< : {p q : Rat} -> p RatOp.< q -> fromRat p < fromRat q
        rat-between : {x y : Real} -> x < y ->
            exists[ q of Rat ] (x < fromRat q and fromRat q < y)

        -- Completeness: every Cauchy sequence has a limit
        limit-converges : (s : Sequence Real) (c : IsCauchy NearReal s) ->
            ConvergesTo NearReal s (limit s c)

    --------------------------------------------------------------------
    -- What follows directly

    -- +-assoc, +-comm, distrib-left, ...
    open RingLaws isCommutativeRing public

    ~-isEquivalence : IsEquivalence _~_
    ~-isEquivalence = IsCommutativeRing.isEquivalence isCommutativeRing

    open IsEquivalence ~-isEquivalence public
        renaming (refl to ~-refl; sym to ~-sym; trans to ~-trans)
        using ()

    <-asym : {x y : Real} -> x < y -> Not (y < x)
    <-asym x<y y<x = <-irrefl (<-trans x<y y<x)

    <-to-<= : {x y : Real} -> x < y -> x <= y
    <-to-<= = <-asym

    <=-reflexive : {x y : Real} -> x ~ y -> x <= y
    <=-reflexive x~y y<x = <-irrefl (<-cong ~-refl x~y y<x)

    <-<=-trans : {x y z : Real} -> x < y -> y <= z -> x < z
    <-<=-trans {z} x<y y<=z = fromSum id (\ z<y -> absurd (y<=z z<y)) (<-split x<y z)

    <=-<-trans : {x y z : Real} -> x <= y -> y < z -> x < z
    <=-<-trans {x} x<=y y<z = fromSum (\ y<x -> absurd (x<=y y<x)) id (<-split y<z x)

    <=-trans : {x y z : Real} -> x <= y -> y <= z -> x <= z
    <=-trans x<=y y<=z z<x = y<=z (<-<=-trans z<x x<=y)

    <=-isPreorder : IsPreorder _~_ _<=_
    <=-isPreorder = record
        { isEquivalence = ~-isEquivalence
        ; reflexive = <=-reflexive
        ; trans = <=-trans
        }

    module RealReasoning = OrderReasoning <=-isPreorder <-asym <-trans
        ((\ y~z -> <-cong ~-refl y~z) , (\ x~y -> <-cong x~y ~-refl))
        <-to-<= <-<=-trans <=-<-trans

------------------------------------------------------------------------
-- Both together

record Reals : Set1 where
    field
        raw : RawReals
        isReals : IsReals raw
    open RawReals raw public
    open IsReals isReals public
