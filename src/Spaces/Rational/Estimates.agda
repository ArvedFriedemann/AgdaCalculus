-- Facts about rationals that are needed to estimate them: getting inequalities
-- from distances and back, and combining several of them.
module Spaces.Rational.Estimates where

open import AsciiPrelude
open import Equality.Base
open import Equality.Propositional
open import Inequality
open import Numbers
open import Spaces.Base
open import Spaces.Rational
open import Structures
open import Data.Rational.Solver using (module +-*-Solver)

open Equality propEq
open RatOp
open RatProp
open RatReasoning
open MetricLaws dist-isMetric using (dist-sym)
open +-*-Solver using (solve; con; _:+_; _:-_; :-_; _:=_)

private module N = NatOp

------------------------------------------------------------------------
-- Combining inequalities
--
-- To show a <= b from some known inequalities: add them up with _+<=_, which
-- gives  l <= r.  This is the same as  a <= b,  if only the terms are moved to
-- the right places. The ring solver can check that, as an equation of the
-- differences:
--
--     x<=y+q  : x <= y + q
--     y+q<=z  : y + q <= z
--     x<=z    : x <= z
--     x<=z = rearrange (x<=y+q +<= y+q<=z) (solve ... refl ...)

-- The same as +-mono-<=, but as an operator, to add up more than two without
-- nested parentheses:  a<=b +<= c<=d +<= e<=f
infixr 6 _+<=_
_+<=_ : {a b c d : Rat} -> a <= b -> c <= d -> a + c <= b + d
_+<=_ = +-mono-<=

rearrange : {a b l r : Rat} -> l <= r -> a - b === l - r -> a <= b
rearrange {a} {b} {l} {r} l<=r same = begin
    a           =< solve 2 (\ a b -> a := (a :- b) :+ b) refl a b >
    (a - b) + b =< cong (_+ b) same >
    (l - r) + b <=< (l<=r +<= <=-refl) +<= <=-refl >
    (r - r) + b =< solve 2 (\ r b -> (r :- r) :+ b := b) refl r b >
    b           qed

------------------------------------------------------------------------
-- Distances

<=abs : (p : Rat) -> p <= abs p
<=abs p with <=-total 0e p
... | left 0<=p = <=-reflexive (sym (abs-nonNeg 0<=p))
... | right p<=0 = <=-trans p<=0 (0<=abs p)

-- Agda cannot see a and b from the distance, so they are explicit
near-to-<= : (a b : Rat) {e : Rat} -> dist a b <= e -> a <= b + e
near-to-<= a b {e} a~b = begin
    a            =< solve 2 (\ a b -> a := b :+ (a :- b)) refl a b >
    b + (a - b)  <=< <=-refl {b} +<= <=abs (a - b) >
    b + dist a b <=< <=-refl {b} +<= a~b >
    b + e        qed

near-to->= : (a b : Rat) {e : Rat} -> dist a b <= e -> b <= a + e
near-to->= a b {e} a~b = near-to-<= b a (begin
    dist b a =< dist-sym b a >
    dist a b <=< a~b >
    e        qed)

<=-to-near : {a b e : Rat} -> a <= b + e -> b <= a + e -> dist a b <= e
<=-to-near {a} {b} {e} a<=b+e b<=a+e with abs-cases (a - b)
... | left abs=p = begin
    dist a b  =< abs=p >
    a - b     <=< rearrange a<=b+e (solve 3 (\ a b e ->
                   (a :- b) :- e := a :- (b :+ e)) refl a b e) >
    e         qed
... | right abs=-p = begin
    dist a b  =< abs=-p >
    - (a - b) <=< rearrange b<=a+e (solve 3 (\ a b e ->
                   :- (a :- b) :- e := b :- (a :+ e)) refl a b e) >
    e         qed

------------------------------------------------------------------------
-- 1 / (1 + k) gets as small as one wants

-- A fraction in lowest terms is stored as numerator and denominator - 1
1/1+_ : Nat -> PositiveRat
1/1+ k = unitFraction k , from-positive _ {{unitFraction-positive k}}

-- For e = m / d, it is enough to go to index d: 1 / d is at most m / d
archimedean : (e : PositiveRat) ->
    exists[ K of Nat ] ((k : Nat) -> K N.<= k -> fst (1/1+ k) <= fst e)
archimedean (e , 0<e) = denominator-1 e , \ k -> unitFraction-<= e {{positive 0<e}} k
