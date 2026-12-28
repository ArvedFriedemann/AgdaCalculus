module Sequences.Base where

open import AsciiPrelude
open import Numbers
open import Effect.Applicative using (RawApplicative)

private variable
    i : Level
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
