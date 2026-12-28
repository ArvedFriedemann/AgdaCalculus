-- Spaces in which one can say that two points are close to each other, and the
-- functions that respect this. See Sequences.Cauchy for what it is used for.
module Spaces.Base where

open import AsciiPrelude
open import Structures
open import Inequality

private variable
    e e' i j k l m p p' q q' : Level

-- Closeness is a relation and not a distance. That is all that is needed for
-- convergence, and it also works where a distance is hard to define (functions).
-- Every metric gives a space, see fromMetric.
record Space (e p q : Level) : Set (lsuc (e ~U~ p ~U~ q)) where
    field
        Point : Set p
        -- How close two points have to be. All errors count as positive: there is
        -- no 0. Each space has its own, since it is not always just a number.
        Error : Set e
        Near : Error -> Point -> Point -> Set q  -- for a metric: dist x y <= eps
        near-refl : forall {eps x} -> Near eps x x
        -- The triangle inequality
        half : Error -> Error
        chain : forall {eps a b c} -> Near (half eps) a b -> Near (half eps) b c -> Near eps a c
        -- There is at least one point and one error, no matter which
        somePoint : Point
        someError : Error
open Space public

-- Points that are within half an error are also within the whole error
from-half : (X : Space e p q) {eps : Error X} {a b : Point X} ->
    Near X (half X eps) a b -> Near X eps a b
from-half X ab = chain X ab (near-refl X)

------------------------------------------------------------------------
-- Metrics and pairs

-- value embeds the errors into the type B of distances
module _ {A : Set i} {B : Set j}
    {_=A=_ : A -> A -> Set k} {_=B=_ : B -> B -> Set l} {_<=_ : B -> B -> Set m}
    {0b : B} {_+_ : B -> B -> B} {dist : A -> A -> B}
    (isMetric : IsGeneralMetric _=A=_ _=B=_ _<=_ 0b _+_ dist)
    (+-mono-<= : forall {a b c d} -> a <= b -> c <= d -> (a + c) <= (b + d))
    {E : Set e} (value : E -> B) (0<=value : (eps : E) -> 0b <= value eps)
    (halfE : E -> E)
    (two-halves : (eps : E) -> (value (halfE eps) + value (halfE eps)) <= value eps)
    (a0 : A) (eps0 : E)
    where
    open MetricLaws isMetric
    open IsGeneralMetric isMetric using (isPreorder; module EqC)
    open LeqReasoning isPreorder

    fromMetric : Space e i m
    fromMetric .Point = A
    fromMetric .Error = E
    fromMetric .Near eps x y = dist x y <= value eps
    fromMetric .near-refl {eps} {x} =
        dist x x  =< equal-to-0 EqC.refl >
        0b        <=< 0<=value eps >
        value eps qed
    fromMetric .half = halfE
    fromMetric .chain {eps} {a} {b} {c} ab bc =
        dist a c                                <=< triangle a b c >
        (dist a b + dist b c)                   <=< +-mono-<= ab bc >
        (value (halfE eps) + value (halfE eps)) <=< two-halves eps >
        value eps                               qed
    fromMetric .somePoint = a0
    fromMetric .someError = eps0

infixr 5 _-xS-_

-- Pairs are close if both components are, each with its own error. (With the
-- same error for both, this is the maximum metric. No square roots needed.)
_-xS-_ : Space e p q -> Space e' p' q' -> Space (e ~U~ e') (p ~U~ p') (q ~U~ q')
(X -xS- Y) .Point = Point X -x- Point Y
(X -xS- Y) .Error = Error X -x- Error Y
(X -xS- Y) .Near (eps , eps') (x , y) (x' , y') = Near X eps x x' and Near Y eps' y y'
(X -xS- Y) .near-refl = near-refl X , near-refl Y
(X -xS- Y) .half (eps , eps') = half X eps , half Y eps'
(X -xS- Y) .chain (ab , ab') (bc , bc') = chain X ab bc , chain Y ab' bc'
(X -xS- Y) .somePoint = somePoint X , somePoint Y
(X -xS- Y) .someError = someError X , someError Y

------------------------------------------------------------------------
-- Well behaved functions

infixr 4 _-Local->_ _=>Local_

-- Functions that are uniformly continuous on every ball, and map balls into
-- balls. delta may depend on the ball (centre x0, radius r), but not on the
-- points x, x' in it.
record _-Local->_ (X : Space e p q) (Y : Space e' p' q')
    : Set (e ~U~ p ~U~ q ~U~ e' ~U~ p' ~U~ q') where
    field
        apply : Point X -> Point Y
        -- Forwards: if the inputs are within r of x0, how far apart can the
        -- outputs get? Only needed for composition.
        bound : (x0 : Point X) (r : Error X) -> Error Y
        inside : (x0 : Point X) (r : Error X) {x : Point X} ->
            Near X r x0 x -> Near Y (bound x0 r) (apply x0) (apply x)
        -- Backwards: for the outputs to be within eps of each other, how close
        -- do the inputs have to be?
        delta : (x0 : Point X) (r : Error X) (eps : Error Y) -> Error X
        close : (x0 : Point X) (r : Error X) (eps : Error Y) {x x' : Point X} ->
            Near X r x0 x -> Near X r x0 x' ->
            Near X (delta x0 r eps) x x' -> Near Y eps (apply x) (apply x')
open _-Local->_ public

idLocal : {X : Space e p q} -> X -Local-> X
idLocal .apply x = x
idLocal .bound x0 r = r
idLocal .inside x0 r inBall = inBall
idLocal .delta x0 r eps = eps
idLocal .close x0 r eps _ _ x~x' = x~x'

infixr 9 _oLocal_

-- Work backwards: ask g for the error it needs, on the ball that f maps into,
-- and then f for the error that it needs to achieve that one
_oLocal_ : {X : Space e p q} {Y : Space e' p' q'} {Z : Space i j k} ->
    Y -Local-> Z -> X -Local-> Y -> X -Local-> Z
(g oLocal f) .apply x = apply g (apply f x)
(g oLocal f) .bound x0 r = bound g (apply f x0) (bound f x0 r)
(g oLocal f) .inside x0 r inBall = inside g (apply f x0) (bound f x0 r) (inside f x0 r inBall)
(g oLocal f) .delta x0 r eps = delta f x0 r (delta g (apply f x0) (bound f x0 r) eps)
(g oLocal f) .close x0 r eps inBall inBall' x~x' =
    close g (apply f x0) (bound f x0 r) eps
        (inside f x0 r inBall) (inside f x0 r inBall')
        (close f x0 r _ inBall inBall' x~x')

constLocal : {X : Space e p q} {Y : Space e' p' q'} -> Point Y -> X -Local-> Y
constLocal y .apply x = y
constLocal {Y} y .bound x0 r = someError Y
constLocal {Y} y .inside x0 r _ = near-refl Y
constLocal {X} y .delta x0 r eps = someError X
constLocal {Y} y .close x0 r eps _ _ _ = near-refl Y

-- Fill in the first argument
partialLocal : {X : Space e p q} {Y : Space e' p' q'} {Z : Space i j k} ->
    X -xS- Y -Local-> Z -> Point X -> Y -Local-> Z
partialLocal f x .apply y = apply f (x , y)
partialLocal {X} f x .bound y0 r = bound f (x , y0) (someError X , r)
partialLocal {X} f x .inside y0 r inBall =
    inside f (x , y0) (someError X , r) (near-refl X , inBall)
partialLocal {X} f x .delta y0 r eps = snd (delta f (x , y0) (someError X , r) eps)
partialLocal {X} f x .close y0 r eps inBall inBall' y~y' =
    close f (x , y0) (someError X , r) eps
        (near-refl X , inBall) (near-refl X , inBall') (near-refl X , y~y')

-- The well behaved functions are a space themselves. An error consists of a ball
-- and an error for Y: functions are close if their values are, on the whole ball.
-- Without the ball this would be useless for multiplication, since a * x and
-- a' * x are arbitrarily far apart for large x.
_=>Local_ : Space e p q -> Space e' p' q' ->
    Space (e ~U~ p ~U~ e') (e ~U~ p ~U~ q ~U~ e' ~U~ p' ~U~ q') (p ~U~ q ~U~ q')
(X =>Local Y) .Point = X -Local-> Y
(X =>Local Y) .Error = (Point X -x- Error X) -x- Error Y
(X =>Local Y) .Near ((x0 , r) , eps) f g =
    {x : Point X} -> Near X r x0 x -> Near Y eps (apply f x) (apply g x)
(X =>Local Y) .near-refl _ = near-refl Y
(X =>Local Y) .half (ball , eps) = ball , half Y eps
(X =>Local Y) .chain ab bc inBall = chain Y (ab inBall) (bc inBall)
(X =>Local Y) .somePoint = constLocal (somePoint Y)
(X =>Local Y) .someError = (somePoint X , someError X) , someError Y
