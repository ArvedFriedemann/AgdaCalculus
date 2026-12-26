-- Basic proof infrastructure from the stdlib under ASCII names.
-- Names follow ASCIIPrelude from the PhD thesis. Equality is in Equality/Base.agda,
-- numbers are in Numbers.agda.
module AsciiPrelude where

open import Level public using (Level)
    renaming (zero to lzero; suc to lsuc; _⊔_ to _~U~_; Setω to Setw)

private variable
    i j : Level

------------------------------------------------------------------------
-- Functions

open import Function.Base public
    using (id; const; flip; _$_; _on_; it; case_of_; case_returning_of_)
    renaming (_∘_ to _o_)

------------------------------------------------------------------------
-- Unit, empty type, negation, decidability

open import Data.Unit.Base public using ()
    renaming (⊤ to Unit; tt to unit)

open import Data.Empty public using ()
    renaming (⊥ to Zero; ⊥-elim to absurd)

open import Relation.Nullary public using (Dec; yes; no)
    renaming (¬_ to Not_)

------------------------------------------------------------------------
-- (Dependent) products

open import Data.Product.Base public using (_,_; curry; uncurry)
    renaming
        ( Σ to Sigma; proj₁ to fst; proj₂ to snd
        ; _×_ to _-x-_
        ; map₁ to mapFst; map₂ to mapSnd )

-- the same product, for reading it as a proposition
open import Data.Product.Base public using () renaming (_×_ to _and_)

infix 2 exists exists'

exists : (A : Set i) -> (A -> Set j) -> Set (i ~U~ j)
exists = Sigma
syntax exists A (\ a -> B) = exists[ a of A ] B

exists' : {A : Set i} -> (A -> Set j) -> Set (i ~U~ j)
exists' = Sigma _
syntax exists' (\ a -> B) = exists[ a ] B

------------------------------------------------------------------------
-- Sums

open import Data.Sum.Base public using ()
    renaming
        ( _⊎_ to _-+-_
        ; inj₁ to left; inj₂ to right
        ; [_,_] to fromSum; map to mapSum )

-- the same sum, for reading it as a proposition
open import Data.Sum.Base public using () renaming (_⊎_ to _or_)
