-- Overview of the algebra and order definitions in the stdlib (v2.3), and an
-- ASCII import of the ones needed for the reals.
--
-- Every definition here takes the equality as its first explicit argument:
--
--     Associative _===_ _+_
--     IsCommutativeRing _===_ _+_ _*_ -_ 0e 1e
--
-- so it works with the _===_ of any Equality, and with any equivalence
-- relation you define yourself.
--
-- The stdlib has each structure twice: `IsRing _===_ _+_ ...` says that given
-- operations form a ring, the bundle `Ring` also contains the carrier and the
-- operations. The bundles are in Algebra.Bundles and Relation.Binary.Bundles.
module Structures where

open import AsciiPrelude

------------------------------------------------------------------------
-- Single laws

open import Algebra.Definitions public
    using (Associative; Commutative; Identity; Inverse; Invertible; _DistributesOver_)
    renaming (Congruent₁ to Congruent1; Congruent₂ to Congruent2)

open import Relation.Binary.Definitions public
    using (Reflexive; Symmetric; Transitive; Antisymmetric; Irreflexive
          ; Total; Trichotomous; Dense; Cotransitive; Tight; Decidable)

------------------------------------------------------------------------
-- Algebra up to commutative rings

open import Algebra.Structures public
    using (IsMagma; IsSemigroup; IsMonoid; IsCommutativeMonoid
          ; IsGroup; IsAbelianGroup
          ; IsSemiring; IsCommutativeSemiring; IsRing; IsCommutativeRing)

-- Two fields have non-ASCII names. To fill them in, define the structure by
-- copatterns:  op-cong myMagma = ...
open IsMagma public using () renaming (∙-cong to op-cong)
open IsGroup public using () renaming (⁻¹-cong to inv-cong)

-- The laws of a commutative ring under ASCII names
module RingLaws {i j} {A : Set i} {_=~=_ : A -> A -> Set j}
    {_+_ _*_ : A -> A -> A} { -_ : A -> A } {0e 1e : A}
    (ring : IsCommutativeRing _=~=_ _+_ _*_ -_ 0e 1e) where
    open IsCommutativeRing ring public
        using (+-cong; +-assoc; +-comm; *-cong; *-assoc; *-comm)
        renaming
            ( +-identityˡ to +-identity-left; +-identityʳ to +-identity-right
            ; -‿inverseˡ to +-inverse-left; -‿inverseʳ to +-inverse-right
            ; -‿cong to neg-cong
            ; *-identityˡ to *-identity-left; *-identityʳ to *-identity-right
            ; zeroˡ to *-zero-left; zeroʳ to *-zero-right
            ; distribˡ to distrib-left; distribʳ to distrib-right )

------------------------------------------------------------------------
-- Fields
--
-- The stdlib only has the constructive notion, the Heyting field: _#_ is an
-- apartness relation ("provably different"), and x - y is invertible exactly
-- when x # y. For Rat, _#_ is just inequality. For the reals it is
-- (x < y) or (y < x), since x =/= y alone does not yield an inverse.

open import Algebra.Apartness.Structures public
    using (IsHeytingCommutativeRing; IsHeytingField)
open import Algebra.Apartness.Bundles public using (HeytingField)

open IsHeytingCommutativeRing public using ()
    renaming (#⇒invertible to #-to-invertible; invertible⇒# to invertible-to-#)

------------------------------------------------------------------------
-- Orders
--
-- Constructively, _<_ on the reals is not trichotomous and _<=_ is not total.
-- Expect IsStrictPartialOrder + Cotransitive for _<_ and IsPartialOrder for
-- _<=_. The total variants are fine for Rat.

open import Relation.Binary.Structures public
    using (IsPreorder; IsPartialOrder; IsTotalOrder; IsDecTotalOrder
          ; IsStrictPartialOrder; IsStrictTotalOrder; IsDenseLinearOrder
          ; IsApartnessRelation)

open IsStrictPartialOrder public using () renaming (<-resp-≈ to <-resp-eq)

------------------------------------------------------------------------
-- Metrics (distance functions)
--
--     IsGeneralMetric _=A=_ _=B=_ _<=_ 0b _+_ dist
--
-- says that dist : A -> A -> B is a metric. _=A=_ is the equality of the
-- points, all other arguments belong to the type B of distances.

open import Function.Metric.Structures public using (IsGeneralMetric)

-- Not part of a metric: dist (x + a) (y + a) equals dist x y
open import Function.Metric.Definitions public using (TranslationInvariant)

-- The laws under ASCII names
module MetricLaws {i j k l m} {A : Set i} {B : Set j}
    {_=A=_ : A -> A -> Set k} {_=B=_ : B -> B -> Set l} {_<=_ : B -> B -> Set m}
    {0b : B} {_+_ : B -> B -> B} {dist : A -> A -> B}
    (isMetric : IsGeneralMetric _=A=_ _=B=_ _<=_ 0b _+_ dist) where
    open IsGeneralMetric isMetric public
        using (nonNegative; triangle)
        renaming
            ( sym to dist-sym; cong to dist-cong
            ; refl to <=-refl; reflexive to <=-reflexive; trans to <=-trans
            ; ≈⇒0 to equal-to-0; 0⇒≈ to 0-to-equal )

------------------------------------------------------------------------
-- NOT in the stdlib: ordered rings and fields, Cauchy or Dedekind
-- completeness, limits, the reals, inner products.
-- An ordered field is IsHeytingField plus an order plus two compatibility laws
-- (_<_ is preserved by adding, and by multiplying with positive numbers).

------------------------------------------------------------------------
-- Where to find more. Imported without opening, so that the names are checked.

-- Derived lemmas for any group / ring (e.g. - (- x) = x), given the bundle
import Algebra.Properties.Group
import Algebra.Properties.AbelianGroup
import Algebra.Properties.Ring

-- Automatic proofs of ring equations: for Rat, and for any commutative ring
import Data.Rational.Solver
import Algebra.Solver.Ring.Simple

-- Structure preserving maps, e.g. IsRingHomomorphism for Rat -> Real
import Algebra.Morphism.Structures
import Relation.Binary.Morphism.Structures

-- Inequality reasoning (a < b <= c). Rat has its own version, the module
-- ≤-Reasoning in Data.Rational.Properties. The syntax is not ASCII.
import Relation.Binary.Reasoning.PartialOrder
import Relation.Binary.Reasoning.StrictPartialOrder

-- Metrics with rational distances
import Function.Metric.Rational

-- For the quantum part: modules over a ring, i.e. vector spaces over a field
import Algebra.Module.Bundles
