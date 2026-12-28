module Sequences.Base where

open import AsciiPrelude
open import Numbers
open import Structures
open import Effect.Applicative using (RawApplicative)

private
    module N = NatOp
    variable
        i j k l m n : Level
        A B C : Set i

Sequence : Set i -> Set i
Sequence A = Nat -> A

pure : A -> Sequence A
pure a n = a

map : (A -> B) -> Sequence A -> Sequence B
map f s n = f (s n)

infixl 4 _<*>_
_<*>_ : Sequence (A -> B) -> Sequence A -> Sequence B
(f <*> s) n = f n (s n)

-- "Raw" means that no laws have to be proven. What we get from it (zipWith)
-- wants all types in the same universe level.
sequenceApplicative : RawApplicative {i} Sequence
sequenceApplicative = record
    { rawFunctor = record { _<$>_ = map } ; pure = pure ; _<*>_ = _<*>_ }

open module SequenceApplicative {i} = RawApplicative (sequenceApplicative {i}) public
    using (zipWith)

-- Everything that needs a metric on A. The distances are in B, and _<_ is there
-- to say that a distance is smaller than some eps : B.
module Convergence {A : Set i} {B : Set j}
    {_=A=_ : A -> A -> Set k} {_=B=_ : B -> B -> Set l} {_<=_ : B -> B -> Set m}
    {0b : B} {_+_ : B -> B -> B} {dist : A -> A -> B}
    (isMetric : IsGeneralMetric _=A=_ _=B=_ _<=_ 0b _+_ dist)
    (_<_ : B -> B -> Set n) where

    -- dist-sym, triangle, nonNegative, equal-to-0, 0-to-equal, dist-cong
    open MetricLaws isMetric

    -- From some point on, the members stay close to each other. No limit needed.
    -- (_<=_ compares distances, n N.<= n' compares indices)
    IsCauchy : Sequence A -> Set _
    IsCauchy f = (eps : B) -> 0b < eps ->
        exists[ N of Nat ] ((n n' : Nat) -> (N<=n : N N.<= n) -> (N<=n' : N N.<= n') -> dist (f n) (f n') <= eps)

    record CauchySequence : Set (i ~U~ j ~U~ m ~U~ n) where
        field
            seq : Sequence A
            isCauchy : IsCauchy seq
    open CauchySequence

    -- f is well behaved on every ball of a fixed radius: around any centre x0,
    -- an output error eps can be reached by an input error delta that works for
    -- the whole ball. delta may depend on x0, but not on the points x, x'.
    record LocallyUniform (f : A -> A) : Set (i ~U~ j ~U~ m ~U~ n) where
        field
            radius : B
            0<radius : 0b < radius
            delta : (x0 : A) (eps : B) -> 0b < eps -> B
            0<delta : (x0 : A) (eps : B) (0<eps : 0b < eps) -> 0b < delta x0 eps 0<eps
            close : (x0 : A) (eps : B) (0<eps : 0b < eps) {x x' : A} ->
                dist x0 x <= radius -> dist x0 x' <= radius ->
                dist x x' <= delta x0 eps 0<eps ->
                dist (f x) (f x') <= eps
    open LocallyUniform

    -- Ask the sequence twice: first for the radius, which traps all members from
    -- R on in a ball around x0, then for the delta that belongs to this ball.
    mapCauchy : (f : A -> A) -> LocallyUniform f -> CauchySequence -> CauchySequence
    mapCauchy f lu x .seq = map f (seq x)
    mapCauchy f lu x .isCauchy eps 0<eps =
        let
            (R , inBall) = isCauchy x (radius lu) (0<radius lu)
            x0 = seq x R
            (N , inDelta) = isCauchy x (delta lu x0 eps 0<eps) (0<delta lu x0 eps 0<eps)
            R<= = \ {k} (max<=k : N.max R N N.<= k) -> NatProp.<=-trans (NatProp.m<=max R N) max<=k
            N<= = \ {k} (max<=k : N.max R N N.<= k) -> NatProp.<=-trans (NatProp.n<=max R N) max<=k
        in N.max R N , \ n n' max<=n max<=n' ->
            close lu x0 eps 0<eps
                (inBall R n NatProp.<=-refl (R<= max<=n))
                (inBall R n' NatProp.<=-refl (R<= max<=n'))
                (inDelta n n' (N<= max<=n) (N<= max<=n'))