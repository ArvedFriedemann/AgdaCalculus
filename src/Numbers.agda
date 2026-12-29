-- Naturals, integers and rationals from the stdlib under ASCII names.
--
-- The operations of the three types share their names, so they are in modules.
-- Open the one you mostly need and qualify the others:
--
--     open RatOp                   -- p + q
--     module N = NatOp             -- n N.+ m
module Numbers where

------------------------------------------------------------------------
-- Naturals.  More lemmas: Data.Nat.Properties

open import Data.Nat.Base public using (zero) renaming (ℕ to Nat; suc to 1+_)

-- Instances that discharge side conditions like NonZero 4 or Positive 1/2
open import Data.Nat.Base public using (nonZero)
open import Data.Integer.Base public using (pos; nonNeg; nonPos0; nonPos; neg)

module NatOp where
    open import Data.Nat.Base public using (_+_; _*_; _<_)
        renaming
            ( _∸_ to _-_          -- truncated: 2 - 3 = 0
            ; _≤_ to _<=_; z≤n to z<=n; s≤s to s<=s
            ; _⊔_ to max; _⊓_ to min )

module NatProp where
    open import Data.Nat.Properties public using ()
        renaming
            ( ≤-refl to <=-refl; ≤-trans to <=-trans
            ; m≤m⊔n to m<=max; m≤n⊔m to n<=max
            ; m≤m+n to m<=m+n; m≤n+m to m<=n+m )

------------------------------------------------------------------------
-- Integers (constructors +_ and -[1+_]).  More lemmas: Data.Integer.Properties

open import Data.Integer.Base public using (+_; -[1+_]) renaming (ℤ to Int)

module IntOp where
    open import Data.Integer.Base public using (_+_; _*_; _-_; -_; _<_)
        renaming (_≤_ to _<=_; ∣_∣ to abs)

------------------------------------------------------------------------
-- Rationals (always in lowest terms, so equality is plain equality)

open import Data.Rational.Base public using () renaming (ℚ to Rat)

module RatOp where
    open import Data.Rational.Base public
        using (_+_; _*_; _-_; -_; _<_; _>_)
        renaming
            ( 0ℚ to 0e; 1ℚ to 1e; ½ to 1/2
            ; _/_ to _%_          -- fraction from Int and Nat: (+ 3) % 4
            ; _÷_ to _/_          -- division, needs an instance NonZero q
            ; _≤_ to _<=_; _≥_ to _>=_
            ; ∣_∣ to abs; _⊔_ to max; _⊓_ to min )
    -- 1/ p, needs an instance NonZero p
    open import Data.Rational.Base public using (1/_)

    -- Sign conditions, which the lemmas take as instance arguments, and how
    -- to get them from inequalities
    open import Data.Rational.Base public
        using (NonZero; Positive; Negative; NonNegative; NonPositive
              ; positive; negative; nonNegative; nonPositive
              ; >-nonZero; <-nonZero)
        renaming (≢-nonZero to =/=-nonZero)

-- A selection. All of them, and more: Data.Rational.Properties
-- They are stated with propositional equality, see fromProp in Equality.Base.
module RatProp where
    -- Rat is a field, a dense linear order and a decidable total order
    open import Data.Rational.Properties public
        using (heytingField; <-isStrictTotalOrder; <-isDenseLinearOrder)
        renaming
            ( isHeytingField to isField
            ; +-*-isCommutativeRing to isCommutativeRing
            ; +-*-commutativeRing to commutativeRing
            ; ≤-isDecTotalOrder to <=-isDecTotalOrder )
    -- For the ring laws: open RingLaws isCommutativeRing (Structures.agda)

    open import Data.Rational.Properties public using ()
        renaming (*-inverseˡ to *-inverse-left; *-inverseʳ to *-inverse-right)

    -- Order
    open import Data.Rational.Properties public
        using (<-trans; <-irrefl; <-asym; <-cmp; <-dense; _<?_)
        renaming
            ( _≟_ to _=?_; _≤?_ to _<=?_
            ; ≤-refl to <=-refl; ≤-reflexive to <=-reflexive
            ; ≤-trans to <=-trans; ≤-antisym to <=-antisym
            ; ≤-total to <=-total
            ; <-≤-trans to <-<=-trans; ≤-<-trans to <=-<-trans
            ; <⇒≤ to <-to-<=; ≮⇒≥ to not<-to->=; ≰⇒> to not<=-to->
            ; p≤p⊔q to p<=max; p≤q⊔p to q<=max
            ; p⊓q≤p to min<=p; p⊓q≤q to min<=q )

    -- Positive numbers, see the sign conditions in RatOp
    open import Data.Rational.Properties public using ()
        renaming
            ( positive⁻¹ to from-positive
            ; pos⇒nonZero to pos-to-nonZero; 1/pos⇒pos to 1/pos-positive )

    -- Order and arithmetic
    open import Data.Rational.Properties public
        using (+-mono-<; neg-antimono-<)
        renaming
            ( +-mono-≤ to +-mono-<=
            ; +-mono-<-≤ to +-mono-<-<=; +-mono-≤-< to +-mono-<=-<
            ; neg-antimono-≤ to neg-antimono-<=
            -- careful, the stdlib uses left/right inconsistently here
            ; *-monoˡ-≤-nonNeg to *-mono-left-<=-nonNeg    -- r * p <= r * q
            ; *-monoʳ-≤-nonNeg to *-mono-right-<=-nonNeg   -- p * r <= q * r
            ; *-monoˡ-<-pos to *-mono-left-<-pos           -- p * r <  q * r
            ; *-monoʳ-<-pos to *-mono-right-<-pos )        -- r * p <  r * q

    -- Absolute value
    open import Data.Rational.Properties public using ()
        renaming
            ( 0≤∣p∣ to 0<=abs
            ; ∣p∣≡0⇒p≡0 to abs=0-to-p=0
            ; 0≤p⇒∣p∣≡p to abs-nonNeg
            ; ∣-p∣≡∣p∣ to abs-neg
            ; ∣p∣≡p∨∣p∣≡-p to abs-cases
            ; ∣p+q∣≤∣p∣+∣q∣ to abs-triangle
            ; ∣p*q∣≡∣p∣*∣q∣ to abs-* )

    open Rat public using (denominator-1)
    open import Data.Rational.Base using (mkℚ; *≤*)
    open import Data.Integer.Base using (+≤+)
    open import Data.Nat.Properties using (*-mono-≤)
    open import Data.Nat.Coprimality using (1-coprimeTo)

    -- 1 / (1 + k)
    unitFraction : Nat -> Rat
    unitFraction k = mkℚ (+ 1) k (1-coprimeTo (1+ k))

    unitFraction-positive : (k : Nat) -> RatOp.Positive (unitFraction k)
    unitFraction-positive k = _

    -- m / (1 + d) is at least 1 / (1 + k), if m is positive and k at least d
    unitFraction-<= : (q : Rat) {{q>0 : RatOp.Positive q}} (k : Nat) ->
        denominator-1 q NatOp.<= k -> unitFraction k RatOp.<= q
    unitFraction-<= (mkℚ (+ (1+ m)) d _) k d<=k =
        *≤* (+≤+ (*-mono-≤ (NatOp.s<=s (NatOp.z<=n {m})) (NatOp.s<=s d<=k)))
