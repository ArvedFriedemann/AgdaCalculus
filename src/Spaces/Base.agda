-- Spaces in which one can say that two points are close to each other, and the
-- functions that respect this. See Sequences.Cauchy for what it is used for.
module Spaces.Base where

open import AsciiPrelude
open import Structures
open import Inequality

private variable
    e e' i j k l m p p' q q' : Level

-- Closeness is a relation and not a distance. That is all that is needed for
-- convergence, and it also works where a distance is hard to define
-- (functions). Every metric gives a space, see fromMetric.
record Space (e p q : Level) : Set (lsuc (e ~U~ p ~U~ q)) where
    field
        Point : Set p
        -- How close two points have to be. All tolerances count as positive:
        -- there is no 0. Each space has its own type for them, since it is not
        -- always just a number.
        Tolerance : Set e
        Near : Tolerance -> Point -> Point -> Set q  -- for a metric: dist x y <= eps
        near-refl : forall {eps x} -> Near eps x x
        near-sym : forall {eps x y} -> Near eps x y -> Near eps y x
        -- The triangle inequality
        half : Tolerance -> Tolerance
        chain : forall {eps a b c} -> Near (half eps) a b -> Near (half eps) b c -> Near eps a c
open Space public

-- Points that are within half a tolerance are also within the whole tolerance
from-half : (X : Space e p q) {eps : Tolerance X} {a b : Point X} ->
    Near X (half X eps) a b -> Near X eps a b
from-half X ab = chain X ab (near-refl X)

------------------------------------------------------------------------
-- Metrics and pairs

-- value embeds the tolerances into the type B of distances
module _ {A : Set i} {B : Set j}
    {_=A=_ : A -> A -> Set k} {_=B=_ : B -> B -> Set l} {_<=_ : B -> B -> Set m}
    {0b : B} {_+_ : B -> B -> B} {dist : A -> A -> B}
    (isMetric : IsGeneralMetric _=A=_ _=B=_ _<=_ 0b _+_ dist)
    (+-mono-<= : forall {a b c d} -> a <= b -> c <= d -> (a + c) <= (b + d))
    {E : Set e} (value : E -> B) (0<=value : (eps : E) -> 0b <= value eps)
    (halfE : E -> E)
    (two-halves : (eps : E) -> (value (halfE eps) + value (halfE eps)) <= value eps)
    where
    open MetricLaws isMetric
    open IsGeneralMetric isMetric using (isPreorder; module EqC)
    open LeqReasoning isPreorder

    fromMetric : Space e i m
    fromMetric .Point = A
    fromMetric .Tolerance = E
    fromMetric .Near eps x y = dist x y <= value eps
    fromMetric .near-refl {eps} {x} =
        dist x x  =< equal-to-0 EqC.refl >
        0b        <=< 0<=value eps >
        value eps qed
    fromMetric .near-sym {eps} {x} {y} x~y =
        dist y x  =< dist-sym y x >
        dist x y  <=< x~y >
        value eps qed
    fromMetric .half = halfE
    fromMetric .chain {eps} {a} {b} {c} ab bc =
        dist a c                                <=< triangle a b c >
        (dist a b + dist b c)                   <=< +-mono-<= ab bc >
        (value (halfE eps) + value (halfE eps)) <=< two-halves eps >
        value eps                               qed

infixr 5 _-xS-_

-- For functions with two arguments. Pairs are close if both components are,
-- each with its own tolerance. (With the same tolerance for both, this is the
-- maximum metric. No square roots needed.)
_-xS-_ : Space e p q -> Space e' p' q' -> Space (e ~U~ e') (p ~U~ p') (q ~U~ q')
(X -xS- Y) .Point = Point X -x- Point Y
(X -xS- Y) .Tolerance = Tolerance X -x- Tolerance Y
(X -xS- Y) .Near (eps , eps') (x , y) (x' , y') = Near X eps x x' and Near Y eps' y y'
(X -xS- Y) .near-refl = near-refl X , near-refl Y
(X -xS- Y) .near-sym (x~y , x~y') = near-sym X x~y , near-sym Y x~y'
(X -xS- Y) .half (eps , eps') = half X eps , half Y eps'
(X -xS- Y) .chain (ab , ab') (bc , bc') = chain X ab bc , chain Y ab' bc'

-- The points that satisfy P, as close to each other as before. Some functions
-- are only well behaved on a part of a space, like 1/x away from 0.
subSpace : (X : Space e p q) -> (Point X -> Set i) -> Space e (p ~U~ i) q
subSpace X P .Point = exists[ x of Point X ] P x
subSpace X P .Tolerance = Tolerance X
subSpace X P .Near eps (x , _) (y , _) = Near X eps x y
subSpace X P .near-refl = near-refl X
subSpace X P .near-sym = near-sym X
subSpace X P .half = half X
subSpace X P .chain = chain X

------------------------------------------------------------------------
-- Well behaved functions

infixr 4 _-Local->_ _=>Local_

-- The functions that preserve convergence. For that, we have to know how close
-- the inputs must be to get the outputs as close as we want. For functions
-- like x * x this depends on the input, but not in an arbitrary way: on a ball
-- (centre x0, radius r) there is a worst case, that works for all points in
-- it.
--
-- In other words, they are uniformly continuous on every ball, and map balls
-- into balls.
record _-Local->_ (X : Space e p q) (Y : Space e' p' q')
    : Set (e ~U~ p ~U~ q ~U~ e' ~U~ p' ~U~ q') where
    field
        apply : Point X -> Point Y
        -- Forwards: if the inputs are within r of x0, how far apart can the
        -- outputs get? Composition needs this to know the ball that the next
        -- function has to work on.
        bound : (x0 : Point X) (r : Tolerance X) -> Tolerance Y
        inside : (x0 : Point X) (r : Tolerance X) {x : Point X} ->
            Near X r x0 x -> Near Y (bound x0 r) (apply x0) (apply x)
        -- Backwards: for the outputs to be within eps of each other, how close
        -- do the inputs have to be? This may depend on the ball, but not on
        -- the points x, x' in it.
        delta : (x0 : Point X) (r : Tolerance X) (eps : Tolerance Y) -> Tolerance X
        close : (x0 : Point X) (r : Tolerance X) (eps : Tolerance Y) {x x' : Point X} ->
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

-- For delta, work backwards: ask g how close its inputs have to be, on the ball
-- that f maps into. These are the outputs of f, so ask f how to get them that
-- close.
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

-- The well behaved functions are a space themselves. We need this to talk about
-- Cauchy sequences of functions, which is what _<*>Cauchy_ takes.
--
-- Two functions are close if their values are, on a whole ball. So a tolerance
-- consists of this ball and a tolerance for the values. Without the ball, this
-- would be useless for multiplication: a * x and a' * x are arbitrarily far
-- apart for large x.
_=>Local_ : Space e p q -> Space e' p' q' ->
    Space (e ~U~ p ~U~ e') (e ~U~ p ~U~ q ~U~ e' ~U~ p' ~U~ q') (p ~U~ q ~U~ q')
(X =>Local Y) .Point = X -Local-> Y
(X =>Local Y) .Tolerance = (Point X -x- Tolerance X) -x- Tolerance Y
(X =>Local Y) .Near ((x0 , r) , eps) f g =
    {x : Point X} -> Near X r x0 x -> Near Y eps (apply f x) (apply g x)
(X =>Local Y) .near-refl _ = near-refl Y
(X =>Local Y) .near-sym f~g inBall = near-sym Y (f~g inBall)
(X =>Local Y) .half (ball , eps) = ball , half Y eps
(X =>Local Y) .chain ab bc inBall = chain Y (ab inBall) (bc inBall)
