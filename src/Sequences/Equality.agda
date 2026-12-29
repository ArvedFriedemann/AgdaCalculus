-- When two Cauchy sequences stand for the same number, and when for different
-- ones. Works in every space.
--
-- Comparing with a fixed point is the special case where one of the sequences
-- is constant:  x ~ pureCauchy a r  is the same as  ConvergesTo (Near X) (seq x) a.
module Sequences.Equality where

open import AsciiPrelude
open import Equality.Base
open import Equality.Propositional
open import Numbers
open import Sequences.Base using (GetClose)
open import Spaces.Base
open import Sequences.Cauchy

private
    module N = NatOp
    variable
        e e' p p' q q' : Level

open Equality propEq

infix 4 _~_ _#_

-- Equal: whatever tolerance one asks for, eventually they are that close.
-- 1, 1/2, 1/4, ... and 0, 0, 0, ... never share a member, but are equal.
_~_ : {X : Space e p q} -> CauchySequence X -> CauchySequence X -> Set (e ~U~ q)
_~_ {X} x y = GetClose (Near X) (seq x) (seq y)

-- Apart: there is a tolerance that they eventually never get within.
--
-- This says more than Not (x ~ y), because it comes with the tolerance c and
-- the index N. To divide by x, it is not enough to know that x is not 0. We
-- have to know how far away it stays.
_#_ : {X : Space e p q} -> CauchySequence X -> CauchySequence X -> Set (e ~U~ q)
_#_ {X} x y = exists[ c of Tolerance X ] exists[ N of Nat ]
    ((n : Nat) -> N N.<= n -> Not (Near X c (seq x n) (seq y n)))

-- To show that two sequences are apart, looking at a single index is enough.
--
-- For example, x = 5 and y = 0 at an index from which on both move by at most
-- 1. Then they can never meet anymore. In general, go to the index from which
-- on both move by at most eps / 4. If they are not within eps of each other
-- there, they are not within eps / 4 later on. Otherwise, there would be a way
-- from x K to y K in three small steps:
--
--     x K  ~  x n  ~  y n  ~  y K

-- The index to look at
apartIndex : {X : Space e p q} -> CauchySequence X -> CauchySequence X -> Tolerance X -> Nat
apartIndex {X} x y eps = N.max (fst (isCauchy x t)) (fst (isCauchy y t))
    where t = half X (half X eps)

apartAt : {X : Space e p q} (x y : CauchySequence X) (eps : Tolerance X) ->
    let K = apartIndex x y eps in
    Not (Near X eps (seq x K) (seq y K)) -> x # y
apartAt {X} x y eps notNear =
    let
        t = half X (half X eps)
        (M , nearX) = isCauchy x t
        (N , nearY) = isCauchy y t
        K = apartIndex x y eps
        M<=K = past-left M N NatProp.<=-refl
        N<=K = past-right M N NatProp.<=-refl
    in t , K , \ n h x~y -> notNear (chain X
        (from-half X (nearX K n M<=K (past-left M N h)))
        (chain X x~y (nearY n K (past-right M N h) N<=K)))

------------------------------------------------------------------------
-- _~_ is an equivalence relation
--
-- The sequences are explicit arguments, because Agda cannot find them: _~_ only
-- talks about their members, and not about the proof that they are Cauchy.

-- For most laws, like x + y ~ y + x, the members are the same
sameMembers : {X : Space e p q} (x y : CauchySequence X) ->
    ((n : Nat) -> seq x n === seq y n) -> x ~ y
sameMembers {X} x y same eps =
    0 , \ n _ -> subst (Near X eps (seq x n)) (same n) (near-refl X)

~-refl : {X : Space e p q} (x : CauchySequence X) -> x ~ x
~-refl {X} x eps = 0 , \ _ _ -> near-refl X

~-sym : {X : Space e p q} (x y : CauchySequence X) -> x ~ y -> y ~ x
~-sym {X} x y x~y eps = let (N , near) = x~y eps in N , \ n h -> near-sym X (near n h)

~-trans : {X : Space e p q} (x y z : CauchySequence X) -> x ~ y -> y ~ z -> x ~ z
~-trans {X} x y z x~y y~z eps =
    let (M , nearXY) = x~y (half X eps)
        (N , nearYZ) = y~z (half X eps)
    in N.max M N , \ n h -> chain X (nearXY n (past-left M N h)) (nearYZ n (past-right M N h))

------------------------------------------------------------------------
-- The combinators respect _~_
--
-- So everything that is built from them does. For x + y this means that one can
-- replace x and y by any other sequences for the same numbers.
--
-- The outputs are close, because we can go through a fixed function f M, like
-- in _<*>Cauchy_ itself:
--
--     f n (x n)  ~  f M (x n)  ~  f M (x' n)  ~  f n (x' n)  ~  f' n (x' n)

<*>-cong : {X : Space e p q} {Y : Space e' p' q'} (f f' : CauchySequence (X =>Local Y))
    (x x' : CauchySequence X) -> f ~ f' -> x ~ x' -> (f <*>Cauchy x) ~ (f' <*>Cauchy x')
<*>-cong {X} {Y} f f' x x' f~f' x~x' eps =
    let
        r = someTolerance x
        t = half Y (half Y eps)
        -- a ball that contains the members of both x and x'
        (R , nearR) = isCauchy x (half X r)
        (R' , nearR') = x~x' (half X r)
        x0 = seq x R
        (M , nearF) = isCauchy f ((x0 , r) , t)
        fM = seq f M
        (N , nearX) = x~x' (delta fM x0 r t)
        (N' , nearF') = f~f' ((x0 , r) , t)
        A = N.max R R'
        B = N.max N N'
        C = N.max M B
        K = N.max A C
        R<= = \ {k} (h : K N.<= k) -> past-left R R' (past-left A C h)
        R'<= = \ {k} (h : K N.<= k) -> past-right R R' (past-left A C h)
        M<= = \ {k} (h : K N.<= k) -> past-left M B (past-right A C h)
        N<= = \ {k} (h : K N.<= k) -> past-left N N' (past-right M B (past-right A C h))
        N'<= = \ {k} (h : K N.<= k) -> past-right N N' (past-right M B (past-right A C h))
        inBall = \ {k} (h : K N.<= k) -> from-half X (nearR R k NatProp.<=-refl (R<= h))
        inBall' = \ {k} (h : K N.<= k) ->
            chain X (nearR R k NatProp.<=-refl (R<= h)) (nearR' k (R'<= h))
    in K , \ n h -> chain Y
        (chain Y
            (nearF n M (M<= h) NatProp.<=-refl (inBall h))
            (close fM x0 r t (inBall h) (inBall' h) (nearX n (N<= h))))
        (chain Y
            (nearF M n NatProp.<=-refl (M<= h) (inBall' h))
            (nearF' n (N'<= h) (inBall' h)))

<$>-cong : {X : Space e p q} {Y : Space e' p' q'} (f : X -Local-> Y)
    (x x' : CauchySequence X) -> x ~ x' -> (f <$>Cauchy x) ~ (f <$>Cauchy x')
<$>-cong {X} {Y} f x x' = <*>-cong (pureF x) (pureF x') x x'
    (\ _ -> 0 , \ _ _ _ -> near-refl Y)
    where
        -- mapCauchy picks the tolerance of pureCauchy like this
        pureF : CauchySequence X -> CauchySequence (X =>Local Y)
        pureF x = pureCauchy f
            ((seq x 0 , someTolerance x) , bound f (seq x 0) (someTolerance x))

-- Dropping members does not change the number
drop-~ : {X : Space e p q} (N : Nat) (x : CauchySequence X) -> drop N x ~ x
drop-~ N x eps =
    let (M , near) = isCauchy x eps
    in M , \ n h -> near (N N.+ n) n (NatProp.<=-trans h (NatProp.m<=n+m n N)) h
