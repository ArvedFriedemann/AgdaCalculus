-- Cauchy sequences as an applicative, for well behaved functions:
--
--     pureCauchy  : Point X -> Tolerance X -> CauchySequence X
--     _<*>Cauchy_ : CauchySequence (X =>Local Y) ->
--                   CauchySequence X -> CauchySequence Y
--     mapCauchy   : X -Local-> Y -> CauchySequence X -> CauchySequence Y
--     zipCauchy   : X -Local-> Y =>Local Z ->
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
        someTolerance : Tolerance X
        -- To know how close the members have to be, combinators like
        -- _<*>Cauchy_ first need a rough idea of where the sequence is. For
        -- that, they ask isCauchy for this tolerance. Any will do, there is
        -- nothing to prove.
        --
        -- It IS a question to isCauchy: "from which index on are all members
        -- within this tolerance of each other?" For 20, 10, 5, 2.5, ... and
        -- tolerance 1, the answer is: from index 5 on.
        --
        -- It is NOT
        --   * the error of the first member. In the example that is 20, and 1
        --     is still fine here.
        --   * a limit on the precision. isCauchy can be asked for any other
        --     tolerance later, and results get as precise as one asks for.
        --
        -- It only influences how far the combinators go into the sequence. A
        -- small one is reached late. A large one makes them assume the worst
        -- about the function on a large ball. Ideally, it is as tight as
        -- possible without computing members that are not needed otherwise.
        -- The rough size of the members is a good choice.
open CauchySequence public

pureCauchy : {X : Space e p q} -> Point X -> Tolerance X -> CauchySequence X
pureCauchy x r .seq n = x
pureCauchy {X} x r .isCauchy eps = 0 , \ _ _ _ _ -> near-refl X
pureCauchy x r .someTolerance = r

infixl 4 _<$>Cauchy_ _<*>Cauchy_

-- Applies an approximated function to an approximated argument
--
-- How close do the arguments have to be, for the outputs to be within eps?
-- That depends on where they are: for x * x, the same deviation of x does more
-- harm around 1000 than around 3. So we need a rough value of x before we can
-- work out any other tolerance:
--
--   1. Ask x for its someTolerance r. This gives a value x0 = x R, and all
--      members from R on stay in the ball with radius r around it.
--   2. Ask f from where on the functions agree on this ball, up to eps / 4.
--      Pick the first of these functions, f M.
--   3. Ask f M (its delta) how close two arguments in this ball have to be, for
--      its outputs to be within eps / 4. Ask x from where on they are.
--
-- From then on, the outputs are close, because we can go through f M:
--
--     f n (x n)  ~  f M (x n)  ~  f M (x n')  ~  f n' (x n')
--                2.            3.             2.
--
-- These are three steps, but eps / 4 each, because chain halves the tolerance
-- and we need it twice.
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

-- mapCauchy as an operator, to write functions with several arguments in
-- applicative style:  f <$>Cauchy x <*>Cauchy y
_<$>Cauchy_ : {X : Space e p q} {Y : Space e' p' q'} ->
    X -Local-> Y -> CauchySequence X -> CauchySequence Y
_<$>Cauchy_ = mapCauchy

-- Applies a function with two arguments to two sequences, member by member.
-- This is how to get operators like _+_ and _*_ on Cauchy sequences.
--
-- It goes one argument at a time. For _*_ and x = 1, 1/2, 1/4, ... mapCauchy
-- gives a sequence of functions that wait for their second argument: (1 *_),
-- (1/2 *_), (1/4 *_), ... Then _<*>Cauchy_ applies these to the members of y.
--
-- The second arrow in the type of f is =>Local, because f maps into a space:
-- the space of functions from Y to Z.
zipCauchy : {X : Space e p q} {Y : Space e' p' q'} {Z : Space i j k} ->
    X -Local-> Y =>Local Z -> CauchySequence X -> CauchySequence Y -> CauchySequence Z
zipCauchy f x y = f <$>Cauchy x <*>Cauchy y

-- Some functions only work on a part of a space, like 1/x away from 0. A
-- sequence may enter this part late: 0, 0, 2, 2, ... is a fine way to write 2.
-- So this drops the first N members, and P only has to hold for the others.
dropTo : {X : Space e p q} (P : Point X -> Set i) (x : CauchySequence X) (N : Nat) ->
    ((n : Nat) -> N N.<= n -> P (seq x n)) -> CauchySequence (subSpace X P)
dropTo P x N holds .seq n = seq x (N N.+ n) , holds (N N.+ n) (NatProp.m<=m+n N n)
dropTo P x N holds .isCauchy eps =
    let (M , near) = isCauchy x eps
        later = \ {n} (h : M N.<= n) -> NatProp.<=-trans h (NatProp.m<=n+m n N)
    in M , \ n n' h h' -> near (N N.+ n) (N N.+ n') (later h) (later h')
dropTo P x N holds .someTolerance = someTolerance x
