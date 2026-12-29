-- The real numbers, as Cauchy sequences of rationals. This puts the parts from
-- Sequences together.
--
-- Proofs about the reals should take any  reals : Reals  as a module parameter,
-- see Reals.Base. Pass cauchyReals to such a module to compute with it:
--
--     open import MyCalculus cauchyReals
--
-- Proving things directly after  open Reals cauchyReals  is painful: Agda looks
-- inside of x < y then, only sees the members, and cannot find x and y anymore.
module Reals.Cauchy where

open import AsciiPrelude
open import Equality.Base
open import Equality.Propositional
open import Inequality
open import Numbers
open import Reals.Base
open import Sequences.Arithmetic
open import Sequences.Cauchy
open import Sequences.Equality
open import Sequences.Limit
open import Sequences.Order
open import Spaces.Base
open import Spaces.Rational
open import Spaces.Rational.Estimates
open import Structures
open import Data.Rational.Solver using (module +-*-Solver)

open Equality propEq
open RatOp
open RatProp
open RatReasoning
open RingLaws isCommutativeRing
open +-*-Solver using (solve; con; _:+_; _:*_; _:-_; _:=_)

private
    module N = NatOp
    Seq = CauchySequence ratSpace

------------------------------------------------------------------------
-- Dividing
--
-- In the interface, x # 0 means that there is a gap between them in one of the
-- directions. The reciprocal wants to know that they do not get close. If the
-- gap is c, they never get within c / 2.

gap-to-apart : (x y : Seq) -> x <Cauchy y -> x # y
gap-to-apart x y (c , N , gap) = half ratSpace c , N , \ n h near ->
    <-irrefl refl (begin-strict
        0e            << snd (half ratSpace c) >
        1/2 * fst c   <=< rearrange (gap n h +<= near-to->= (seq x n) (seq y n) near)
                          (solve 3 (\ x y c -> con 1/2 :* c :- con 0e :=
                              ((x :+ c) :+ y) :- (y :+ (x :+ con 1/2 :* c)))
                              refl (seq x n) (seq y n) (fst c)) >
        0e            qed)

#-sym : (x y : Seq) -> x # y -> y # x
#-sym x y (c , N , apart) = c , N , \ n h near ->
    apart n h (near-sym ratSpace {c} {seq y n} {seq x n} near)

apartFrom0 : (x : Seq) -> x <Cauchy constant 0e or constant 0e <Cauchy x -> x # constant 0e
apartFrom0 x (left x<0) = gap-to-apart x (constant 0e) x<0
apartFrom0 x (right 0<x) = #-sym (constant 0e) x (gap-to-apart (constant 0e) x 0<x)

-- The reciprocal belongs to the later members of x. So replace x by these:
--
--     1/x * x  ~  1/x * drop N x  ~  1
reciprocal-inverse : (x : Seq) (x#0 : x # constant 0e) ->
    (reciprocal x x#0 *Cauchy x) ~ constant 1e
reciprocal-inverse x x#0@(c , N , apart) = ~-trans
    (r *Cauchy x) (r *Cauchy later) (constant 1e)
    (<*>-cong (mulLocal <$>Cauchy r) (mulLocal <$>Cauchy r) x later
        (~-refl (mulLocal <$>Cauchy r)) (~-sym later x (drop-~ N x)))
    (sameMembers (r *Cauchy later) (constant 1e) (\ n -> recip-cancel c
        (seq x (N N.+ n) ,
            not-near-0-to-away c (apart (N N.+ n) (NatProp.m<=m+n N n)))))
    where
        r = reciprocal x x#0
        later = drop N x

------------------------------------------------------------------------
-- The operations

rawCauchyReals : RawReals
rawCauchyReals = record
    { Real = Seq
    ; _~_ = _~_
    ; _<_ = _<Cauchy_
    ; fromRat = constant
    ; _+_ = _+Cauchy_
    ; _*_ = _*Cauchy_
    ; -_ = -Cauchy_
    ; 1/_ = \ x {{x#0}} -> reciprocal x (apartFrom0 x x#0)
    ; limit = limitCauchy
    }

------------------------------------------------------------------------
-- The ring laws
--
-- The operations work member by member. So the laws are those of the rationals.

~-equivalence : IsEquivalence (_~_ {X = ratSpace})
~-equivalence = record
    { refl = \ {x} -> ~-refl x
    ; sym = \ {x} {y} -> ~-sym x y
    ; trans = \ {x} {y} {z} -> ~-trans x y z
    }

-- +-cong and *-cong, from the laws of the combinators
apply2-cong : (f : ratSpace -Local-> ratSpace =>Local ratSpace) (x x' y y' : Seq) ->
    x ~ x' -> y ~ y' -> (f <$>Cauchy x <*>Cauchy y) ~ (f <$>Cauchy x' <*>Cauchy y')
apply2-cong f x x' y y' x~x' y~y' =
    <*>-cong (f <$>Cauchy x) (f <$>Cauchy x') y y' (<$>-cong f x x' x~x') y~y'

+-isAbelianGroup : IsAbelianGroup _~_ _+Cauchy_ (constant 0e) -Cauchy_
+-isAbelianGroup = record { isGroup = group ; comm = \ x y ->
        sameMembers (x +Cauchy y) (y +Cauchy x) (\ n -> +-comm (seq x n) (seq y n)) }
    where
        magma : IsMagma _~_ _+Cauchy_
        magma .IsMagma.isEquivalence = ~-equivalence
        magma .op-cong {x = x} {y = x'} {u = y} {v = y'} = apply2-cong addLocal x x' y y'

        monoid : IsMonoid _~_ _+Cauchy_ (constant 0e)
        monoid = record
            { isSemigroup = record { isMagma = magma ; assoc = \ x y z ->
                sameMembers ((x +Cauchy y) +Cauchy z) (x +Cauchy (y +Cauchy z))
                    (\ n -> +-assoc (seq x n) (seq y n) (seq z n)) }
            ; identity =
                (\ x -> sameMembers (constant 0e +Cauchy x) x
                    (\ n -> +-identity-left (seq x n))) ,
                (\ x -> sameMembers (x +Cauchy constant 0e) x
                    (\ n -> +-identity-right (seq x n)))
            }

        group : IsGroup _~_ _+Cauchy_ (constant 0e) -Cauchy_
        group .IsGroup.isMonoid = monoid
        group .IsGroup.inverse =
            (\ x -> sameMembers (-Cauchy x +Cauchy x) (constant 0e)
                (\ n -> +-inverse-left (seq x n))) ,
            (\ x -> sameMembers (x +Cauchy -Cauchy x) (constant 0e)
                (\ n -> +-inverse-right (seq x n)))
        group .inv-cong {x = x} {y = x'} = <$>-cong negLocal x x'

cauchyRing : IsCommutativeRing _~_ _+Cauchy_ _*Cauchy_ -Cauchy_ (constant 0e) (constant 1e)
cauchyRing = record
    { isRing = record
        { +-isAbelianGroup = +-isAbelianGroup
        ; *-cong = \ {x} {x'} {y} {y'} -> apply2-cong mulLocal x x' y y'
        ; *-assoc = \ x y z -> sameMembers ((x *Cauchy y) *Cauchy z) (x *Cauchy (y *Cauchy z))
            (\ n -> *-assoc (seq x n) (seq y n) (seq z n))
        ; *-identity =
            (\ x -> sameMembers (constant 1e *Cauchy x) x (\ n -> *-identity-left (seq x n))) ,
            (\ x -> sameMembers (x *Cauchy constant 1e) x (\ n -> *-identity-right (seq x n)))
        ; distrib =
            (\ x y z -> sameMembers (x *Cauchy (y +Cauchy z)) (x *Cauchy y +Cauchy x *Cauchy z)
                (\ n -> distrib-left (seq x n) (seq y n) (seq z n))) ,
            (\ x y z -> sameMembers ((y +Cauchy z) *Cauchy x) (y *Cauchy x +Cauchy z *Cauchy x)
                (\ n -> distrib-right (seq x n) (seq y n) (seq z n)))
        }
    ; *-comm = \ x y -> sameMembers (x *Cauchy y) (y *Cauchy x)
        (\ n -> *-comm (seq x n) (seq y n))
    }

------------------------------------------------------------------------
-- All laws

cauchyIsReals : IsReals rawCauchyReals
cauchyIsReals = record
    { isCommutativeRing = cauchyRing
    ; 1/-inverse = \ x {{x#0}} -> reciprocal-inverse x (apartFrom0 x x#0)
    ; <-irrefl = \ {x} -> <Cauchy-irrefl x
    ; <-trans = \ {x} {y} {z} -> <Cauchy-trans x y z
    ; <-cong = \ {x} {x'} {y} {y'} -> <Cauchy-cong x x' y y'
    ; <-split = \ {x} {y} x<y z -> <Cauchy-split x y z x<y
    ; <=-antisym = \ {x} {y} -> <Cauchy-antisym x y
    ; 0<1 = constant-< (from-positive 1e)
    ; +-mono-< = \ {x} {y} -> +Cauchy-mono-< x y
    ; *-positive = \ {x} {y} -> *Cauchy-positive x y
    ; fromRat-+ = \ p q ->
        sameMembers (constant (p + q)) (constant p +Cauchy constant q) (\ _ -> refl)
    ; fromRat-* = \ p q ->
        sameMembers (constant (p * q)) (constant p *Cauchy constant q) (\ _ -> refl)
    ; fromRat-< = constant-<
    ; rat-between = \ {x} {y} -> <Cauchy-between x y
    ; limit-converges = limitCauchy-converges
    }

cauchyReals : Reals
cauchyReals = record { raw = rawCauchyReals ; isReals = cauchyIsReals }
