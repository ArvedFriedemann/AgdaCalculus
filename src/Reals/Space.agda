-- The reals as a space, so that everything from Sequences.Cauchy also works for
-- sequences of reals. Only uses the interface.
open import Reals.Base

module Reals.Space (reals : Reals) where

open import AsciiPrelude
open import Numbers
open import Sequences.Cauchy
open import Spaces.Base

open Reals reals
open RealReasoning

halfReal : PositiveReal -> PositiveReal
halfReal (eps , 0<eps) =
    fromRat RatOp.1/2 * eps , *-positive (fromRat-< (RatProp.from-positive RatOp.1/2)) 0<eps

two-halves : (eps : PositiveReal) -> fst (halfReal eps) + fst (halfReal eps) ~ fst eps
two-halves (eps , _) = begin-equality
    h * eps + h * eps =< ~-sym (distrib-right eps h h) >
    (h + h) * eps     =< *-cong (~-sym (fromRat-+ RatOp.1/2 RatOp.1/2)) ~-refl >
    1e * eps          =< *-identity-left eps >
    eps               qed
    where h = fromRat RatOp.1/2

+-mono-<-both : {x x' y y' : Real} -> x < x' -> y < y' -> x + y < x' + y'
+-mono-<-both {x} {x'} {y} {y'} x<x' y<y' = begin-strict
    x + y   << +-mono-< y x<x' >
    x' + y  =< +-comm x' y >
    y + x'  << +-mono-< x' y<y' >
    y' + x' =< +-comm y' x' >
    x' + y' qed

-- Going from x to z with a stop at y
detour : (x y z : Real) -> x - z ~ (x - y) + (y - z)
detour x y z = ~-sym (begin-equality
    (x - y) + (y - z)   =< +-assoc x (- y) (y - z) >
    x + (- y + (y - z)) =< +-cong ~-refl (~-sym (+-assoc (- y) y (- z))) >
    x + ((- y + y) - z) =< +-cong ~-refl (+-cong (+-inverse-left y) ~-refl) >
    x + (0e - z)        =< +-cong ~-refl (+-identity-left (- z)) >
    x - z               qed)

chain-< : (eps : PositiveReal) {x y z : Real} ->
    x - y < fst (halfReal eps) -> y - z < fst (halfReal eps) -> x - z < fst eps
chain-< eps {x} {y} {z} x-y y-z = begin-strict
    x - z                                   =< detour x y z >
    (x - y) + (y - z)                       << +-mono-<-both x-y y-z >
    fst (halfReal eps) + fst (halfReal eps) =< two-halves eps >
    fst eps                                 qed

realSpace : Space lzero lzero lzero
realSpace .Point = Real
realSpace .Tolerance = PositiveReal
realSpace .Near = NearReal
realSpace .near-refl {eps = (_ , 0<eps)} {x} = x-x<eps , x-x<eps
    where x-x<eps = <-cong (~-sym (+-inverse-right x)) ~-refl 0<eps
realSpace .near-sym (x-y , y-x) = y-x , x-y
realSpace .half = halfReal
realSpace .chain {eps} (x-y , y-x) (y-z , z-y) = chain-< eps x-y y-z , chain-< eps z-y y-x

-- limit takes exactly the Cauchy sequences of this space
limitCauchy : CauchySequence realSpace -> Real
limitCauchy x = limit (seq x) (isCauchy x)
