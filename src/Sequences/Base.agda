module Sequences.Base where

open import AsciiPrelude
open import Numbers
open import Effect.Applicative using (RawApplicative)

private
    module N = NatOp
    variable
        i j k : Level
        A B : Set i

Sequence : Set i -> Set i
Sequence A = Nat -> A

pure : A -> Sequence A
pure a n = a

map : (A -> B) -> Sequence A -> Sequence B
map f s n = f (s n)

infixl 4 _<*>_
_<*>_ : Sequence (A -> B) -> Sequence A -> Sequence B
(f <*> s) n = f n (s n)

-- "Raw" means that no laws have to be proven. What we get from it (zipWith)
-- wants all types in the same universe level.
sequenceApplicative : RawApplicative {i} Sequence
sequenceApplicative = record
    { rawFunctor = record { _<$>_ = map } ; pure = pure ; _<*>_ = _<*>_ }

open module SequenceApplicative {i} = RawApplicative (sequenceApplicative {i}) public
    using (zipWith)

------------------------------------------------------------------------
-- Convergence
--
-- These only need to know what it means to be close, for some type T of
-- tolerances. So one can already use them where there is no proof yet that Near
-- behaves well. The combinators need these proofs, see Sequences.Cauchy.

module _ {T : Set j} {A : Set i} (Near : T -> A -> A -> Set k) where

    -- From some point on, the members stay close to each other. No limit needed.
    IsCauchy : Sequence A -> Set (j ~U~ k)
    IsCauchy f = (eps : T) -> exists[ N of Nat ]
        ((n n' : Nat) -> N N.<= n -> N N.<= n' -> Near eps (f n) (f n'))

    -- From some point on, the sequences stay close to each other
    GetClose : Sequence A -> Sequence A -> Set (j ~U~ k)
    GetClose f g = (eps : T) -> exists[ N of Nat ]
        ((n : Nat) -> N N.<= n -> Near eps (f n) (g n))

    ConvergesTo : Sequence A -> A -> Set (j ~U~ k)
    ConvergesTo f a = GetClose f (pure a)
