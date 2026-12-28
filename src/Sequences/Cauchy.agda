-- Cauchy sequences as an applicative, for well behaved functions:
--
--     pureCauchy  : Point X -> CauchySequence X
--     _<*>Cauchy_ : CauchySequence (X =>Local Y) -> CauchySequence X -> CauchySequence Y
--     mapCauchy   : X -Local-> Y -> CauchySequence X -> CauchySequence Y
--     zipCauchy   : X -xS- Y -Local-> Z ->
--                   CauchySequence X -> CauchySequence Y -> CauchySequence Z
--
-- Not a RawApplicative, because that wants to map arbitrary functions.
module Sequences.Cauchy where

open import AsciiPrelude
open import Numbers
open import Sequences.Base using (Sequence)
open import Spaces.Base

private
    module N = NatOp
    variable
        e e' i j k p p' q q' : Level

    -- For indices that are past the maximum of two others
    past-left : (a b : Nat) {k : Nat} -> N.max a b N.<= k -> a N.<= k
    past-left a b = NatProp.<=-trans (NatProp.m<=max a b)

    past-right : (a b : Nat) {k : Nat} -> N.max a b N.<= k -> b N.<= k
    past-right a b = NatProp.<=-trans (NatProp.n<=max a b)

-- From some point on, the members stay close to each other. No limit needed.
IsCauchy : (X : Space e p q) -> Sequence (Point X) -> Set (e ~U~ q)
IsCauchy X f = (eps : Error X) ->
    exists[ N of Nat ] ((n n' : Nat) -> N N.<= n -> N N.<= n' -> Near X eps (f n) (f n'))

record CauchySequence (X : Space e p q) : Set (e ~U~ p ~U~ q) where
    field
        seq : Sequence (Point X)
        isCauchy : IsCauchy X seq
open CauchySequence public

pureCauchy : {X : Space e p q} -> Point X -> CauchySequence X
pureCauchy x .seq n = x
pureCauchy {X} x .isCauchy eps = 0 , \ _ _ _ _ -> near-refl X

infixl 4 _<*>Cauchy_

-- First ask x for some error, which traps all members from R on in a ball around
-- x0. On this ball, go through one fixed function f M, with a quarter of eps for
-- each step (chain combines two steps at a time, so we need it twice):
--
--     f n (x n)  ~  f M (x n)  ~  f M (x n')  ~  f n' (x n')
_<*>Cauchy_ : {X : Space e p q} {Y : Space e' p' q'} ->
    CauchySequence (X =>Local Y) -> CauchySequence X -> CauchySequence Y
(f <*>Cauchy x) .seq n = apply (seq f n) (seq x n)
_<*>Cauchy_ {X} {Y} f x .isCauchy eps =
    let
        r = someError X
        t = half Y (half Y eps)
        (R , ball) = isCauchy x r
        x0 = seq x R
        (M , nearF) = isCauchy f ((x0 , r) , t)
        fM = seq f M
        (N , nearX) = isCauchy x (delta fM x0 r t)
        K = N.max R (N.max M N)
        inBall = \ {k} (h : K N.<= k) -> ball R k NatProp.<=-refl (past-left R _ h)
        M<= = \ {k} (h : K N.<= k) -> past-left M N (past-right R _ h)
        N<= = \ {k} (h : K N.<= k) -> past-right M N (past-right R _ h)
    in K , \ n n' h h' -> chain Y
        (from-half Y (nearF n M (M<= h) NatProp.<=-refl (inBall h)))
        (chain Y
            (close fM x0 r t (inBall h) (inBall h') (nearX n n' (N<= h) (N<= h')))
            (nearF M n' NatProp.<=-refl (M<= h') (inBall h')))

mapCauchy : {X : Space e p q} {Y : Space e' p' q'} ->
    X -Local-> Y -> CauchySequence X -> CauchySequence Y
mapCauchy f x = pureCauchy f <*>Cauchy x

-- Fill in the first argument only. In an applicative, this is what map does with
-- a function that has two arguments.
partialCauchy : {X : Space e p q} {Y : Space e' p' q'} {Z : Space i j k} ->
    X -xS- Y -Local-> Z -> CauchySequence X -> CauchySequence (Y =>Local Z)
partialCauchy f x .seq n = partialLocal f (seq x n)
partialCauchy {X} {Y} f x .isCauchy ((y0 , r) , eps) =
    let
        s = someError X
        (R , ball) = isCauchy x s
        x0 = seq x R
        (N , nearX) = isCauchy x (fst (delta f (x0 , y0) (s , r) eps))
        inBall = \ {k} (h : N.max R N N.<= k) -> ball R k NatProp.<=-refl (past-left R N h)
    in N.max R N , \ n n' h h' yInBall ->
        close f (x0 , y0) (s , r) eps (inBall h , yInBall) (inBall h' , yInBall)
            (nearX n n' (past-right R N h) (past-right R N h') , near-refl Y)

zipCauchy : {X : Space e p q} {Y : Space e' p' q'} {Z : Space i j k} ->
    X -xS- Y -Local-> Z -> CauchySequence X -> CauchySequence Y -> CauchySequence Z
zipCauchy f x y = partialCauchy f x <*>Cauchy y
