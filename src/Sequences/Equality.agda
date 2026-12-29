-- When two Cauchy sequences stand for the same number, and when for different
-- ones. Works in every space.
--
-- Comparing with a fixed point is the special case where one of the sequences
-- is constant:  x ~ pureCauchy a r  is the same as  ConvergesTo (Near X) (seq x) a.
module Sequences.Equality where

open import AsciiPrelude
open import Numbers
open import Sequences.Base using (GetClose)
open import Spaces.Base
open import Sequences.Cauchy

private
    module N = NatOp
    variable
        e p q : Level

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
