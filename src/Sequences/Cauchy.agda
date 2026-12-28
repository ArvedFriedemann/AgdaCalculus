-- Cauchy sequences as an applicative, for well behaved functions:
--
--     pureCauchy  : Point X -> Tolerance X -> CauchySequence X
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
IsCauchy X f = (eps : Tolerance X) ->
    exists[ N of Nat ] ((n n' : Nat) -> N N.<= n -> N N.<= n' -> Near X eps (f n) (f n'))

record CauchySequence (X : Space e p q) : Set (e ~U~ p ~U~ q) where
    field
        seq : Sequence (Point X)
        isCauchy : IsCauchy X seq
        -- Any tolerance at all, there is nothing to prove about it. Combinators
        -- like _<*>Cauchy_ need a first one to ask isCauchy for, before they can
        -- work out the one that they really need.
        --
        -- It IS a question to isCauchy: "from which index on are all members
        -- within this tolerance of each other?" For 20, 10, 5, 2.5, ... and
        -- tolerance 1, the answer is: from index 5 on.
        --
        -- It is NOT
        --   * the error of the first member. In the example that is 20, and 1 is
        --     still fine here. (For errors of members, see MemberErrors.)
        --   * a limit on the precision. isCauchy can be asked for any other
        --     tolerance later, and results get as precise as one asks for.
        --
        -- It only influences how far combinators go into the sequence: a small one
        -- is reached late, a large one makes them assume the worst about the
        -- function on a large ball. The rough size of the members is a good choice.
        someTolerance : Tolerance X
open CauchySequence public

pureCauchy : {X : Space e p q} -> Point X -> Tolerance X -> CauchySequence X
pureCauchy x r .seq n = x
pureCauchy {X} x r .isCauchy eps = 0 , \ _ _ _ _ -> near-refl X
pureCauchy x r .someTolerance = r

infixl 4 _<*>Cauchy_

-- First ask x for its someTolerance, which traps all members from R on in a ball around
-- x0. On this ball, go through one fixed function f M, with a quarter of eps for
-- each step (chain combines two steps at a time, so we need it twice):
--
--     f n (x n)  ~  f M (x n)  ~  f M (x n')  ~  f n' (x n')
_<*>Cauchy_ : {X : Space e p q} {Y : Space e' p' q'} ->
    CauchySequence (X =>Local Y) -> CauchySequence X -> CauchySequence Y
(f <*>Cauchy x) .seq n = apply (seq f n) (seq x n)
(f <*>Cauchy x) .someTolerance = bound (seq f 0) (seq x 0) (someTolerance x)
_<*>Cauchy_ {X} {Y} f x .isCauchy eps =
    let
        r = someTolerance x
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
mapCauchy f x = pureCauchy f ((x0 , r) , bound f x0 r) <*>Cauchy x
    where
        x0 = seq x 0
        r = someTolerance x

-- Fill in the first argument only. In an applicative, this is what map does with
-- a function that has two arguments. The point and tolerance of Y can be anything,
-- they are only needed for someTolerance.
partialCauchy : {X : Space e p q} {Y : Space e' p' q'} {Z : Space i j k} ->
    X -xS- Y -Local-> Z -> CauchySequence X -> Point Y -> Tolerance Y ->
    CauchySequence (Y =>Local Z)
partialCauchy f x _ _ .seq n = partialLocal f (seq x n) (someTolerance x)
partialCauchy f x y0 r .someTolerance = (y0 , r) , bound f (seq x 0 , y0) (someTolerance x , r)
partialCauchy {X} {Y} f x _ _ .isCauchy ((y0 , r) , eps) =
    let
        s = someTolerance x
        (R , ball) = isCauchy x s
        x0 = seq x R
        (N , nearX) = isCauchy x (fst (delta f (x0 , y0) (s , r) eps))
        inBall = \ {k} (h : N.max R N N.<= k) -> ball R k NatProp.<=-refl (past-left R N h)
    in N.max R N , \ n n' h h' yInBall ->
        close f (x0 , y0) (s , r) eps (inBall h , yInBall) (inBall h' , yInBall)
            (nearX n n' (past-right R N h) (past-right R N h') , near-refl Y)

zipCauchy : {X : Space e p q} {Y : Space e' p' q'} {Z : Space i j k} ->
    X -xS- Y -Local-> Z -> CauchySequence X -> CauchySequence Y -> CauchySequence Z
zipCauchy f x y = partialCauchy f x (seq y 0) (someTolerance y) <*>Cauchy y

------------------------------------------------------------------------
-- Optional: an error for every member
--
-- isCauchy plans ahead: it says how far to go for a given tolerance. This looks back:
-- it says how good a member that we already have is, so that one can stop early.

record MemberErrors {X : Space e p q} (x : CauchySequence X) : Set (e ~U~ q) where
    field
        err : Nat -> Tolerance X
        -- Eventually, all members are within err N of member N. So the limit is too.
        convergesWithin : (N : Nat) ->
            exists[ n of Nat ] ((n' : Nat) -> n N.<= n' -> Near X (err N) (seq x N) (seq x n'))
open MemberErrors public

mapErrors : {X : Space e p q} {Y : Space e' p' q'}
    (f : X -Local-> Y) {x : CauchySequence X} ->
    MemberErrors x -> MemberErrors (mapCauchy f x)
mapErrors f {x} ex .err N = bound f (seq x N) (err ex N)
mapErrors f {x} ex .convergesWithin N =
    let (n , near) = convergesWithin ex N
    in n , \ n' h -> inside f (seq x N) (err ex N) (near n' h)

zipErrors : {X : Space e p q} {Y : Space e' p' q'} {Z : Space i j k}
    (f : X -xS- Y -Local-> Z) {x : CauchySequence X} {y : CauchySequence Y} ->
    MemberErrors x -> MemberErrors y -> MemberErrors (zipCauchy f x y)
zipErrors f {x} {y} ex ey .err N = bound f (seq x N , seq y N) (err ex N , err ey N)
zipErrors f {x} {y} ex ey .convergesWithin N =
    let
        (n , nearX) = convergesWithin ex N
        (m , nearY) = convergesWithin ey N
    in N.max n m , \ n' h -> inside f (seq x N , seq y N) (err ex N , err ey N)
        (nearX n' (past-left n m h) , nearY n' (past-right n m h))
