-- The order on Cauchy sequences of rationals, and its laws.
module Sequences.Order where

open import AsciiPrelude
open import Equality.Base
open import Equality.Propositional
open import Inequality
open import Numbers
open import Sequences.Arithmetic
open import Sequences.Cauchy
open import Sequences.Equality
open import Spaces.Base
open import Spaces.Rational
open import Spaces.Rational.Estimates
open import Structures
open import Data.Rational.Solver using (module +-*-Solver)

open Equality propEq
open RatOp
open RatProp
open RatReasoning
open +-*-Solver using (solve; con; _:+_; _:*_; _:-_; _:=_)

private
    module N = NatOp
    Seq = CauchySequence ratSpace

infix 4 _<Cauchy_

-- From some point on, there is a gap of at least c between x and y.
--
-- It is not enough that every member of x is smaller: 0, 0, 0, ... is below
-- 1, 1/2, 1/4, ... everywhere, but both are 0.
_<Cauchy_ : Seq -> Seq -> Set
x <Cauchy y = exists[ c of PositiveRat ] exists[ N of Nat ]
    ((n : Nat) -> N N.<= n -> seq x n + fst c <= seq y n)

------------------------------------------------------------------------
-- Comparing at a single index
--
-- To compare two numbers, we go to an index from which on they hardly move, and
-- compare the two rationals there. With q as the most that they can still move:
--
--     x K + q  <=  x K + 3 q - q  <=  y K - q
--
-- so if there is a gap of 3 q at index K, then a gap of q always remains.

-- From K on, x moves by at most q
Settled : PositiveRat -> Seq -> Nat -> Set
Settled q x K = (n : Nat) -> K N.<= n -> dist (seq x K) (seq x n) <= fst q

settled : (q : PositiveRat) (x : Seq) {K : Nat} -> fst (isCauchy x q) N.<= K -> Settled q x K
settled q x {K} N<=K n K<=n = snd (isCauchy x q) K n N<=K (NatProp.<=-trans N<=K K<=n)

three : PositiveRat -> Rat
three (q , _) = q + q + q

<-at : (q : PositiveRat) (x y : Seq) (K : Nat) -> Settled q x K -> Settled q y K ->
    seq x K + three q <= seq y K -> x <Cauchy y
<-at q x y K settledX settledY gap = q , K , \ n h -> rearrange
    (near-to->= (seq x K) (seq x n) (settledX n h)
        +<= gap +<= near-to-<= (seq y K) (seq y n) (settledY n h))
    (solve 5 (\ xn yn xK yK q ->
        (xn :+ q) :- yn :=
        (xn :+ ((xK :+ (q :+ q :+ q)) :+ yK)) :- ((xK :+ q) :+ (yK :+ (yn :+ q))))
        refl (seq x n) (seq y n) (seq x K) (seq y K) (fst q))

-- The gap c is split into 8 parts: 3 on each side of a point in the middle, and
-- one for each of x and y to move
eighth : PositiveRat -> PositiveRat
eighth c = half ratSpace (half ratSpace (half ratSpace c))

0<=fst : (q : PositiveRat) -> 0e <= fst q
0<=fst (_ , 0<q) = <-to-<= 0<q

module _ (x y : Seq) (c : PositiveRat) (K : Nat) where
    private q = eighth c

    middle : Rat
    middle = seq x K + (three q + fst q)

    -- If z K is above the middle, it is far enough from x
    above-middle : (zK : Rat) -> middle <= zK -> seq x K + three q <= zK
    above-middle zK m<=z = rearrange (m<=z +<= 0<=fst q)
        (solve 3 (\ xK zK q ->
            (xK :+ (q :+ q :+ q)) :- zK :=
            ((xK :+ ((q :+ q :+ q) :+ q)) :+ con 0e) :- (zK :+ q))
            refl (seq x K) zK (fst q))

    -- If it is below, it is far enough from y
    below-middle : (zK : Rat) -> seq x K + fst c <= seq y K -> zK <= middle ->
        zK + three q <= seq y K
    below-middle zK gap z<=m = rearrange (gap +<= z<=m +<= 0<=fst q)
        (solve 4 (\ xK yK zK c -> let q = con 1/2 :* (con 1/2 :* (con 1/2 :* c)) in
            (zK :+ (q :+ q :+ q)) :- yK :=
            ((xK :+ c) :+ (zK :+ con 0e)) :- (yK :+ ((xK :+ ((q :+ q :+ q) :+ q)) :+ q)))
            refl (seq x K) (seq y K) zK (fst c))

------------------------------------------------------------------------
-- The laws

<Cauchy-irrefl : (x : Seq) -> Not (x <Cauchy x)
<Cauchy-irrefl x (c , N , gap) = <-irrefl refl (begin-strict
    0e    << snd c >
    fst c <=< rearrange (gap N NatProp.<=-refl) (solve 2 (\ x c ->
               c :- con 0e := (x :+ c) :- x) refl (seq x N) (fst c)) >
    0e    qed)

<Cauchy-trans : (x y z : Seq) -> x <Cauchy y -> y <Cauchy z -> x <Cauchy z
<Cauchy-trans x y z (c , M , x<y) (d , N , y<z) = c , N.max M N , \ n h -> rearrange
    (x<y n (past-left M N h) +<= y<z n (past-right M N h) +<= 0<=fst d)
    (solve 5 (\ x y z c d ->
        (x :+ c) :- z := ((x :+ c) :+ ((y :+ d) :+ con 0e)) :- (y :+ (z :+ d)))
        refl (seq x n) (seq y n) (seq z n) (fst c) (fst d))

-- Moving both by a quarter of the gap leaves half of it
<Cauchy-cong : (x x' y y' : Seq) -> x ~ x' -> y ~ y' -> x <Cauchy y -> x' <Cauchy y'
<Cauchy-cong x x' y y' x~x' y~y' (c , N , gap) =
    let e = half ratSpace (half ratSpace c)
        (A , nearX) = x~x' e
        (B , nearY) = y~y' e
        AB = N.max A B
    in half ratSpace c , N.max N AB , \ n h -> rearrange
        (near-to->= (seq x n) (seq x' n) (nearX n (past-left A B (past-right N AB h)))
            +<= gap n (past-left N AB h)
            +<= near-to-<= (seq y n) (seq y' n) (nearY n (past-right A B (past-right N AB h))))
        (solve 5 (\ x x' y y' c -> let e = con 1/2 :* (con 1/2 :* c) in
            (x' :+ con 1/2 :* c) :- y' :=
            (x' :+ ((x :+ c) :+ y)) :- ((x :+ e) :+ (y :+ (y' :+ e))))
            refl (seq x n) (seq x' n) (seq y n) (seq y' n) (fst c))

-- Go to an index where none of the three moves much anymore. There, z is above
-- or below the middle.
<Cauchy-split : (x y z : Seq) -> x <Cauchy y -> x <Cauchy z or z <Cauchy y
<Cauchy-split x y z (c , N , gap) = compare (<=-total (middle x y c K) (seq z K))
    where
        q = eighth c
        X = fst (isCauchy x q)
        Y = fst (isCauchy y q)
        Z = fst (isCauchy z q)
        YZ = N.max Y Z
        XYZ = N.max X YZ
        K = N.max N XYZ
        XYZ<=K = past-right N XYZ NatProp.<=-refl
        settledX = settled q x (past-left X YZ XYZ<=K)
        settledY = settled q y (past-left Y Z (past-right X YZ XYZ<=K))
        settledZ = settled q z (past-right Y Z (past-right X YZ XYZ<=K))
        gapK = gap K (past-left N XYZ NatProp.<=-refl)

        compare : middle x y c K <= seq z K or seq z K <= middle x y c K ->
            x <Cauchy z or z <Cauchy y
        compare (left m<=z) = left
            (<-at q x z K settledX settledZ (above-middle x y c K (seq z K) m<=z))
        compare (right z<=m) = right
            (<-at q z y K settledZ settledY (below-middle x y c K (seq z K) gapK z<=m))

-- The middle itself is a rational between x and y
<Cauchy-between : (x y : Seq) -> x <Cauchy y ->
    exists[ r of Rat ] (x <Cauchy constant r and constant r <Cauchy y)
<Cauchy-between x y (c , N , gap) = m ,
    <-at q x (constant m) K settledX settledM (above-middle x y c K m <=-refl) ,
    <-at q (constant m) y K settledM settledY (below-middle x y c K m gapK <=-refl)
    where
        q = eighth c
        X = fst (isCauchy x q)
        Y = fst (isCauchy y q)
        XY = N.max X Y
        K = N.max N XY
        m = middle x y c K
        XY<=K = past-right N XY NatProp.<=-refl
        settledX = settled q x (past-left X Y XY<=K)
        settledY = settled q y (past-right X Y XY<=K)
        settledM : Settled q (constant m) K
        settledM _ _ = near-refl ratSpace {q} {m}
        gapK = gap K (past-left N XY NatProp.<=-refl)

-- At an index K where both hardly move, there cannot be a gap of 3 q in either
-- direction, because x < y or y < x would follow. So they are close there, and
-- stay close.
<Cauchy-antisym : (x y : Seq) -> Not (y <Cauchy x) -> Not (x <Cauchy y) -> x ~ y
<Cauchy-antisym x y notY<X notX<Y eps = K , \ n h -> <=-to-near
    (closeAt x y settledX settledY noGapX n h)
    (closeAt y x settledY settledX noGapY n h)
    where
        q = eighth eps
        X = fst (isCauchy x q)
        Y = fst (isCauchy y q)
        K = N.max X Y
        settledX = settled q x (past-left X Y NatProp.<=-refl)
        settledY = settled q y (past-right X Y NatProp.<=-refl)
        noGapX : seq x K <= seq y K + three q
        noGapX = <-to-<= (not<=-to-> (\ gap -> notY<X (<-at q y x K settledY settledX gap)))
        noGapY : seq y K <= seq x K + three q
        noGapY = <-to-<= (not<=-to-> (\ gap -> notX<Y (<-at q x y K settledX settledY gap)))

        closeAt : (a b : Seq) -> Settled q a K -> Settled q b K ->
            seq a K <= seq b K + three q ->
            (n : Nat) -> K N.<= n -> seq a n <= seq b n + fst eps
        closeAt a b settledA settledB noGap n h = rearrange
            (near-to->= (seq a K) (seq a n) (settledA n h)
                +<= noGap +<= near-to-<= (seq b K) (seq b n) (settledB n h)
                +<= 0<=fst q +<= 0<=fst q +<= 0<=fst q)
            (solve 5 (\ an bn aK bK e -> let q = con 1/2 :* (con 1/2 :* (con 1/2 :* e)) in
                an :- (bn :+ e) :=
                (an :+ (aK :+ (bK :+ (con 0e :+ (con 0e :+ con 0e))))) :-
                ((aK :+ q) :+ ((bK :+ (q :+ q :+ q)) :+ ((bn :+ q) :+ (q :+ (q :+ q))))))
                refl (seq a n) (seq b n) (seq a K) (seq b K) (fst eps))

------------------------------------------------------------------------
-- Order and arithmetic

constant-< : {p q : Rat} -> p < q -> constant p <Cauchy constant q
constant-< {p} {q} p<q = (q - p , 0<q-p) , 0 , \ _ _ ->
    <=-reflexive (solve 2 (\ p q -> p :+ (q :- p) := q) refl p q)
    where
        0<q-p : 0e < q - p
        0<q-p = begin-strict
            0e    =< solve 1 (\ p -> con 0e := p :- p) refl p >
            p - p << +-mono-<-<= p<q (<=-refl { - p}) >
            q - p qed

+Cauchy-mono-< : (x y z : Seq) -> x <Cauchy y -> x +Cauchy z <Cauchy y +Cauchy z
+Cauchy-mono-< x y z (c , N , gap) = c , N , \ n h -> rearrange (gap n h)
    (solve 4 (\ x y z c -> ((x :+ z) :+ c) :- (y :+ z) := (x :+ c) :- y)
        refl (seq x n) (seq y n) (seq z n) (fst c))

-- If x is at least c and y at least d, then x * y is at least c * d
*Cauchy-positive : (x y : Seq) -> constant 0e <Cauchy x -> constant 0e <Cauchy y ->
    constant 0e <Cauchy x *Cauchy y
*Cauchy-positive x y (c , M , c<=x) (d , N , d<=y) =
    c *P d , N.max M N , \ n h ->
        let c<=xn = atLeast c (c<=x n (past-left M N h))
            d<=yn = atLeast d (d<=y n (past-right M N h))
            0<=yn = <=-trans (0<=fst d) d<=yn
        in begin
            0e + fst c * fst d =< solve 1 (\ a -> con 0e :+ a := a) refl (fst c * fst d) >
            fst c * fst d      <=< *-mono-left-<=-nonNeg (fst c) {{nonNegative (0<=fst c)}} d<=yn >
            fst c * seq y n    <=< *-mono-right-<=-nonNeg (seq y n) {{nonNegative 0<=yn}} c<=xn >
            seq x n * seq y n  qed
    where
        atLeast : (c : PositiveRat) {a : Rat} -> 0e + fst c <= a -> fst c <= a
        atLeast (c , _) {a} h = rearrange h
            (solve 2 (\ c a -> c :- a := (con 0e :+ c) :- a) refl c a)
