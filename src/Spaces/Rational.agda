-- The rationals as a space, with addition and multiplication as well behaved
-- functions. See Sequences.Arithmetic for the operators that they give.
module Spaces.Rational where

open import AsciiPrelude
open import Equality.Base
open import Equality.Propositional
open import Numbers
open import Structures
open import Inequality
open import Spaces.Base
open import Function.Metric.Structures
    using (IsProtoMetric; IsPreMetric; IsQuasiSemiMetric; IsSemiMetric)
open import Data.Rational.Solver using (module +-*-Solver)

open Equality propEq
open RatOp
open RatProp
open RatReasoning
open RingLaws isCommutativeRing using (*-assoc; *-identity-right; *-zero-right)
open +-*-Solver using (solve; con; _:+_; _:*_; _:-_; :-_; _:=_)

------------------------------------------------------------------------
-- Positive rationals, the tolerances

PositiveRat : Set
PositiveRat = exists[ q of Rat ] 0e < q

one : PositiveRat
one = 1e , from-positive 1e

infixl 7 _*P_ _/P_

_*P_ : PositiveRat -> PositiveRat -> PositiveRat
(p , 0<p) *P (q , 0<q) = p * q , (begin-strict
    0e     =< sym (*-zero-right p) >
    p * 0e << *-mono-right-<-pos p {{positive 0<p}} 0<q >
    p * q  qed)

_/P_ : PositiveRat -> PositiveRat -> PositiveRat
p /P (q , 0<q) = p *P
    ((1/ q) {{pos-to-nonZero q {{positive 0<q}}}} ,
     from-positive _ {{1/pos-positive q {{positive 0<q}}}})

/P-cancel : (p q : PositiveRat) -> fst (p /P q) * fst q === fst p
/P-cancel (p , _) (q , 0<q) = begin-equality
    p * 1/q * q   =< *-assoc p 1/q q >
    p * (1/q * q) =< cong (p *_) (*-inverse-left q {{q=/=0}}) >
    p * 1e        =< *-identity-right p >
    p             qed
    where
        q=/=0 = pos-to-nonZero q {{positive 0<q}}
        1/q = (1/ q) {{q=/=0}}

------------------------------------------------------------------------
-- The distance

dist : Rat -> Rat -> Rat
dist x y = abs (x - y)

-- The stdlib builds up its metrics in several steps. These are the fields.
open IsGeneralMetric using (isSemiMetric; triangle)
open IsSemiMetric using (isQuasiSemiMetric) renaming (sym to dist-sym)
open IsQuasiSemiMetric using (isPreMetric) renaming (0⇒≈ to 0-to-equal)
open IsPreMetric using (isProtoMetric) renaming (≈⇒0 to equal-to-0)

dist-isMetric : IsGeneralMetric _===_ _===_ _<=_ 0e _+_ dist
dist-isMetric .triangle x y z = begin
    dist x z                    =< cong abs (solve 3 (\ x y z ->
                                    x :- z := (x :- y) :+ (y :- z)) refl x y z) >
    abs ((x - y) + (y - z))     <=< abs-triangle (x - y) (y - z) >
    dist x y + dist y z         qed
dist-isMetric .isSemiMetric .dist-sym x y = begin-equality
    dist x y        =< cong abs (solve 2 (\ x y -> x :- y := :- (y :- x)) refl x y) >
    abs (- (y - x)) =< abs-neg (y - x) >
    dist y x        qed
dist-isMetric .isSemiMetric .isQuasiSemiMetric .0-to-equal {x} {y} dist=0 = begin-equality
    x           =< solve 2 (\ x y -> x := (x :- y) :+ y) refl x y >
    (x - y) + y =< cong (_+ y) (abs=0-to-p=0 (x - y) dist=0) >
    0e + y      =< solve 1 (\ y -> con 0e :+ y := y) refl y >
    y           qed
dist-isMetric .isSemiMetric .isQuasiSemiMetric .isPreMetric .equal-to-0 {x} {y} x=y = begin-equality
    dist x y =< cong (dist x) (sym x=y) >
    dist x x =< cong abs (solve 1 (\ x -> x :- x := con 0e) refl x) >
    0e       qed
dist-isMetric .isSemiMetric .isQuasiSemiMetric .isPreMetric .isProtoMetric = record
    { isPartialOrder = IsDecTotalOrder.isPartialOrder <=-isDecTotalOrder
    ; ≈-isEquivalence = ===-isEquivalence
    ; cong = \ {x} {x'} {y} {y'} x=x' y=y' -> begin-equality
        dist x y   =< cong (\ z -> dist z y) x=x' >
        dist x' y  =< cong (dist x') y=y' >
        dist x' y' qed
    ; nonNegative = \ {x} {y} -> 0<=abs (x - y)
    }

ratSpace : Space lzero lzero lzero
ratSpace = fromMetric dist-isMetric +-mono-<=
    fst (\ (eps , 0<eps) -> <-to-<= 0<eps)
    ((1/2 , from-positive 1/2) *P_)
    (\ (eps , _) -> <=-reflexive
        (solve 1 (\ e -> con 1/2 :* e :+ con 1/2 :* e := e) refl eps))

------------------------------------------------------------------------
-- Addition
--
-- zipCauchy wants functions that take their arguments one at a time. So there
-- are two things to show, and only one argument varies in each of them:
--
--   * addTo a: for a fixed a, the function (a +_) is well behaved.
--   * addLocal: if a and a' are close, then so are (a +_) and (a' +_).
--
-- Adding something does not change distances, so the tolerances stay the same.

dist-+-left : (a x y : Rat) -> dist (a + x) (a + y) === dist x y
dist-+-left a x y =
    cong abs (solve 3 (\ a x y -> (a :+ x) :- (a :+ y) := x :- y) refl a x y)

dist-+-right : (x y a : Rat) -> dist (x + a) (y + a) === dist x y
dist-+-right x y a =
    cong abs (solve 3 (\ x y a -> (x :+ a) :- (y :+ a) := x :- y) refl x y a)

addTo : Rat -> ratSpace -Local-> ratSpace
addTo a .apply y = a + y
addTo a .bound y0 r = r
addTo a .inside y0 r {x = y} inBall = begin
    dist (a + y0) (a + y) =< dist-+-left a y0 y >
    dist y0 y             <=< inBall >
    fst r                 qed
addTo a .delta y0 r eps = eps
addTo a .close y0 r eps {x = y} {x' = y'} _ _ y~y' = begin
    dist (a + y) (a + y') =< dist-+-left a y y' >
    dist y y'             <=< y~y' >
    fst eps               qed

-- bound has to name some ball for the second argument, any will do
addLocal : ratSpace -Local-> ratSpace =>Local ratSpace
addLocal .apply = addTo
addLocal .bound a0 r = (0e , one) , r
addLocal .inside a0 r {x = a} inBall {x = y} _ = begin
    dist (a0 + y) (a + y) =< dist-+-right a0 a y >
    dist a0 a             <=< inBall >
    fst r                 qed
addLocal .delta a0 r (_ , eps) = eps
addLocal .close a0 r (_ , eps) {x = a} {x' = a'} _ _ a~a' {x = y} _ = begin
    dist (a + y) (a' + y) =< dist-+-right a a' y >
    dist a a'             <=< a~a' >
    fst eps               qed

------------------------------------------------------------------------
-- Negation
--
-- Mirrors all points at 0. That does not change distances either.

dist-neg : (x y : Rat) -> dist (- x) (- y) === dist x y
dist-neg x y = begin-equality
    dist (- x) (- y) =< cong abs (solve 2 (\ x y ->
                         :- x :- :- y := :- (x :- y)) refl x y) >
    abs (- (x - y))  =< abs-neg (x - y) >
    dist x y         qed

negLocal : ratSpace -Local-> ratSpace
negLocal .apply x = - x
negLocal .bound x0 r = r
negLocal .inside x0 r {x = x} inBall = begin
    dist (- x0) (- x) =< dist-neg x0 x >
    dist x0 x         <=< inBall >
    fst r             qed
negLocal .delta x0 r eps = eps
negLocal .close x0 r eps {x = x} {x' = x'} _ _ x~x' = begin
    dist (- x) (- x') =< dist-neg x x' >
    dist x x'         <=< x~x' >
    fst eps           qed

------------------------------------------------------------------------
-- Multiplication
--
-- The same two steps. But a * y scales the distances of y by the size of a, and
-- the other way around. So we need to know how large the points can get.

dist-*-left : (a x y : Rat) -> dist (a * x) (a * y) === dist x y * abs a
dist-*-left a x y = begin-equality
    dist (a * x) (a * y) =< cong abs (solve 3 (\ a x y ->
                             a :* x :- a :* y := (x :- y) :* a) refl a x y) >
    abs ((x - y) * a)    =< abs-* (x - y) a >
    dist x y * abs a     qed

dist-*-right : (x y a : Rat) -> dist (x * a) (y * a) === dist x y * abs a
dist-*-right x y a = begin-equality
    dist (x * a) (y * a) =< cong abs (solve 3 (\ x y a ->
                             x :* a :- y :* a := (x :- y) :* a) refl x y a) >
    abs ((x - y) * a)    =< abs-* (x - y) a >
    dist x y * abs a     qed

-- An upper bound for the absolute value of all points in a ball. It is
-- positive, so that we can divide by it.
size : Rat -> PositiveRat -> PositiveRat
size x0 (r , 0<r) = abs x0 + r , +-mono-<=-< (0<=abs x0) 0<r

abs<=size : (x0 : Rat) (r : PositiveRat) {x : Rat} ->
    dist x0 x <= fst r -> abs x <= fst (size x0 r)
abs<=size x0 r {x} inBall = begin
    abs x                 =< cong abs (solve 2 (\ x0 x ->
                              x := x0 :+ (x :- x0)) refl x0 x) >
    abs (x0 + (x - x0))   <=< abs-triangle x0 (x - x0) >
    abs x0 + dist x x0    =< cong (\ d -> abs x0 + d) (dist-isMetric .isSemiMetric .dist-sym x x0) >
    abs x0 + dist x0 x    <=< +-mono-<= (<=-refl {abs x0}) inBall >
    abs x0 + fst r        qed

abs<=size-one : (a : Rat) -> abs a <= fst (size a one)
abs<=size-one a = abs<=size a one (near-refl ratSpace {one} {a})

-- What both steps come down to: d is a distance and a the factor that scales it
scale-<= : {d a : Rat} (eps s : PositiveRat) ->
    d <= fst eps -> abs a <= fst s -> d * abs a <= fst (eps *P s)
scale-<= {d} {a} (eps , 0<eps) (s , _) d<=eps a<=s = begin
    d * abs a   <=< *-mono-right-<=-nonNeg (abs a) {{nonNegative (0<=abs a)}} d<=eps >
    eps * abs a <=< *-mono-left-<=-nonNeg eps {{nonNegative (<-to-<= 0<eps)}} a<=s >
    eps * s     qed

multiplyBy : Rat -> ratSpace -Local-> ratSpace
multiplyBy a .apply y = a * y
multiplyBy a .bound y0 r = r *P size a one
multiplyBy a .inside y0 r {x = y} inBall = begin
    dist (a * y0) (a * y)    =< dist-*-left a y0 y >
    dist y0 y * abs a        <=< scale-<= r (size a one) inBall (abs<=size-one a) >
    fst (r *P size a one)    qed
multiplyBy a .delta y0 r eps = eps /P size a one
multiplyBy a .close y0 r eps {x = y} {x' = y'} _ _ y~y' = begin
    dist (a * y) (a * y')    =< dist-*-left a y y' >
    dist y y' * abs a        <=< scale-<= (eps /P s) s y~y' (abs<=size-one a) >
    fst (eps /P s) * fst s   =< /P-cancel eps s >
    fst eps                  qed
    where s = size a one

mulLocal : ratSpace -Local-> ratSpace =>Local ratSpace
mulLocal .apply = multiplyBy
mulLocal .bound a0 r = (0e , one) , r *P size 0e one
mulLocal .inside a0 r {x = a} inBall {x = y} yInBall = begin
    dist (a0 * y) (a * y)    =< dist-*-right a0 a y >
    dist a0 a * abs y        <=< scale-<= r (size 0e one) inBall (abs<=size 0e one yInBall) >
    fst (r *P size 0e one)   qed
mulLocal .delta a0 r ((y0 , s) , eps) = eps /P size y0 s
mulLocal .close a0 r ((y0 , s) , eps) {x = a} {x' = a'} _ _ a~a' {x = y} yInBall = begin
    dist (a * y) (a' * y)    =< dist-*-right a a' y >
    dist a a' * abs y        <=< scale-<= (eps /P t) t a~a' (abs<=size y0 s yInBall) >
    fst (eps /P t) * fst t   =< /P-cancel eps t >
    fst eps                  qed
    where t = size y0 s
