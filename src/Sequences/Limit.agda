-- The reals are complete: a Cauchy sequence s of reals has a limit.
--
-- Each s k is a sequence itself, so we have a table of rationals, with one real
-- per row. From each row k, the limit takes one member that is a good
-- approximation of the row, and a better one the larger k is:
--
--     s 0 :  a a a A a a ...      within 1   of all later members
--     s 1 :  b B b b b b ...      within 1/2
--     s 2 :  c c c c C c ...      within 1/3
--
-- The limit is  A, B, C, ...
module Sequences.Limit where

open import AsciiPrelude
open import Equality.Base
open import Equality.Propositional
open import Inequality
open import Numbers
open import Sequences.Arithmetic
open import Sequences.Base using (Sequence; IsCauchy; ConvergesTo)
open import Sequences.Cauchy
open import Sequences.Order
open import Spaces.Base
open import Spaces.Rational
open import Spaces.Rational.Estimates
open import Data.Rational.Solver using (module +-*-Solver)

open Equality propEq
open RatOp
open RatProp
open RatReasoning
open +-*-Solver using (solve; con; _:+_; _:*_; _:-_; :-_; _:=_)

private
    module N = NatOp
    Seq = CauchySequence ratSpace

------------------------------------------------------------------------
-- Closeness of two reals
--
-- The tolerance is a real as well, because this has to be the NearReal of
-- Reals.Base. For the estimates, we want rational distances of members.

PositiveSeq : Set
PositiveSeq = exists[ eps of Seq ] constant 0e <Cauchy eps

NearCauchy : PositiveSeq -> Seq -> Seq -> Set
NearCauchy eps x y =
    (x +Cauchy -Cauchy y) <Cauchy fst eps and (y +Cauchy -Cauchy x) <Cauchy fst eps

-- From some point on, the members are within d
Within : PositiveRat -> Seq -> Seq -> Set
Within d x y = exists[ N of Nat ] ((n : Nat) -> N N.<= n -> dist (seq x n) (seq y n) <= fst d)

constantPositive : PositiveRat -> PositiveSeq
constantPositive (d , 0<d) = constant d , constant-< 0<d

near-to-within : (d : PositiveRat) (x y : Seq) ->
    NearCauchy (constantPositive d) x y -> Within d x y
near-to-within d x y ((c , M , x-y) , (c' , N , y-x)) = N.max M N , \ n h -> <=-to-near
    (oneSide c (seq x n) (seq y n) (x-y n (past-left M N h)))
    (oneSide c' (seq y n) (seq x n) (y-x n (past-right M N h)))
    where
        oneSide : (c : PositiveRat) (a b : Rat) -> (a + - b) + fst c <= fst d -> a <= b + fst d
        oneSide c a b h = rearrange (h +<= 0<=fst c)
            (solve 4 (\ a b c d -> a :- (b :+ d) :=
                (((a :+ :- b) :+ c) :+ con 0e) :- (d :+ c)) refl a b (fst c) (fst d))

-- A real tolerance eps is at least some rational c from some point on. If x and
-- y are within c / 2, there is a gap of c / 2 left.
within-to-near : (eps : PositiveSeq) (x y : Seq) ->
    Within (half ratSpace (fst (snd eps))) x y -> NearCauchy eps x y
within-to-near (eps , c , M , c<=eps) x y (N , near) =
    (half ratSpace c , N.max M N , \ n h ->
        oneSide n h (seq x n) (seq y n)
            (near-to-<= (seq x n) (seq y n) (near n (past-right M N h)))) ,
    (half ratSpace c , N.max M N , \ n h ->
        oneSide n h (seq y n) (seq x n)
            (near-to->= (seq x n) (seq y n) (near n (past-right M N h))))
    where
        oneSide : (n : Nat) -> N.max M N N.<= n -> (a b : Rat) ->
            a <= b + 1/2 * fst c -> (a + - b) + 1/2 * fst c <= seq eps n
        oneSide n h a b a<=b = rearrange (a<=b +<= c<=eps n (past-left M N h))
            (solve 4 (\ a b c e -> ((a :+ :- b) :+ con 1/2 :* c) :- e :=
                (a :+ (con 0e :+ c)) :- ((b :+ con 1/2 :* c) :+ e))
                refl a b (fst c) (seq eps n))

------------------------------------------------------------------------
-- The limit

module _ (s : Sequence Seq) (s-isCauchy : IsCauchy NearCauchy s) where

    -- The index of the member that is taken from row k
    index : Nat -> Nat
    index k = fst (isCauchy (s k) (1/1+ k))

    diagonal : Sequence Rat
    diagonal k = seq (s k) (index k)

    -- It is within 1 / (1 + k) of all later members of its row
    diagonal-near : (k j : Nat) -> index k N.<= j ->
        dist (diagonal k) (seq (s k) j) <= fst (1/1+ k)
    diagonal-near k j h = snd (isCauchy (s k) (1/1+ k)) (index k) j NatProp.<=-refl h

    -- The main step: for large m and k, the k-th member of the diagonal is close
    -- to the row m, even though it is from another row:
    --
    --     diagonal k  ~  s k j  ~  s m j      for all large j
    --
    -- First, since it approximates its row, and 1 / (1 + k) is small. Then, since
    -- the rows are close to each other.
    diagonal-near-row : (eps : PositiveRat) -> exists[ B of Nat ]
        ((m k : Nat) -> B N.<= m -> B N.<= k -> exists[ J of Nat ]
            ((j : Nat) -> J N.<= j -> dist (diagonal k) (seq (s m) j) <= fst eps))
    diagonal-near-row eps =
        let d = half ratSpace eps
            (M , rowsNear) = s-isCauchy (constantPositive d)
            (K , small) = archimedean d
        in N.max M K , \ m k h h' ->
            let (J , near) = near-to-within d (s k) (s m)
                    (rowsNear k m (past-left M K h') (past-left M K h))
            in N.max (index k) J , \ j h'' -> chain ratSpace
                {eps} {diagonal k} {seq (s k) j} {seq (s m) j}
                (<=-trans (diagonal-near k j (past-left (index k) J h''))
                    (small k (past-right M K h')))
                (near j (past-right (index k) J h''))

    -- Two members of the diagonal are both close to the same row
    limitCauchy : Seq
    limitCauchy .seq = diagonal
    limitCauchy .someTolerance = one
    limitCauchy .isCauchy eps =
        let (B , near) = diagonal-near-row (half ratSpace eps)
        in B , \ k k' h h' ->
            let (J , nearK) = near k k h h
                (J' , nearK') = near k k' h h'
                j = N.max J J'
            in chain ratSpace {eps} {diagonal k} {seq (s k) j} {diagonal k'}
                (nearK j (past-left J J' NatProp.<=-refl))
                (near-sym ratSpace {half ratSpace eps} {diagonal k'} {seq (s k) j}
                    (nearK' j (past-right J J' NatProp.<=-refl)))

    -- For a row m, go through a member s m j far enough to the right:
    --
    --     s m n  ~  s m j  ~  diagonal n
    limitCauchy-converges : ConvergesTo NearCauchy s limitCauchy
    limitCauchy-converges eps =
        let d = half ratSpace (fst (snd eps))
            e = half ratSpace d
            (B , near) = diagonal-near-row e
        in B , \ m h ->
            let (I , rowNear) = isCauchy (s m) e
            in within-to-near eps (s m) limitCauchy (N.max B I , \ n h' ->
                let (J , nearN) = near m n h (past-left B I h')
                    j = N.max I J
                in chain ratSpace {d} {seq (s m) n} {seq (s m) j} {diagonal n}
                    (rowNear n j (past-right B I h') (past-left I J NatProp.<=-refl))
                    (near-sym ratSpace {e} {diagonal n} {seq (s m) j}
                        (nearN j (past-right I J NatProp.<=-refl))))
