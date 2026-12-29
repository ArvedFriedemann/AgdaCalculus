-- Reasoning syntax for inequalities, in the style of EqReasoning (Equality.Base).
--
-- Like there, open it for one relation per scope: the modules here share the
-- steps  =< >  and  =<>  and  qed  with each other and with EqReasoning.
module Inequality where

open import AsciiPrelude
open import Numbers
open import Structures
open import Relation.Binary.Definitions using (Asymmetric; Trans; _Respects₂_)

private variable
    i j k l : Level

------------------------------------------------------------------------
-- Only _<=_ and an equality:
--
--     a <=< a<=b >
--     b =< b=c >
--     c =<>            -- holds by computation
--     c' qed

module LeqReasoning {A : Set i} {_=~=_ : A -> A -> Set j} {_<=_ : A -> A -> Set k}
    (isPreorder : IsPreorder _=~=_ _<=_) where
    open IsPreorder isPreorder

    infix  3 _qed
    infixr 2 step-<= step-= step-=<>

    _qed : (a : A) -> a <= a
    a qed = refl

    step-<= : (a : A) {b c : A} -> b <= c -> a <= b -> a <= c
    step-<= a b<=c a<=b = trans a<=b b<=c

    step-= : (a : A) {b c : A} -> b <= c -> a =~= b -> a <= c
    step-= a b<=c a=b = trans (reflexive a=b) b<=c

    step-=<> : (a : A) {b : A} -> a <= b -> a <= b
    step-=<> a a<=b = a<=b

    syntax step-<= a b<=c a<=b = a <=< a<=b > b<=c
    syntax step-= a b<=c a=b = a =< a=b > b<=c
    syntax step-=<> a a<=b = a =<> a<=b

------------------------------------------------------------------------
-- _<_, _<=_ and an equality mixed. The proof has to say what it shows:
--
--     begin              -- a <= d        begin-strict       -- a < d
--         a <=< a<=b >                        a <=< a<=b >
--         b =< b=c >                          b << b<c >
--         c qed                               c qed
--
-- begin-strict needs at least one step with  << >.
--
-- begin-equality shows a = d, if all steps are  =< >  or  =<>. That way, a file
-- can have proofs of equalities next to these, without opening EqReasoning.

module OrderReasoning {A : Set i} {_=~=_ : A -> A -> Set j}
    {_<=_ : A -> A -> Set k} {_<_ : A -> A -> Set l}
    (isPreorder : IsPreorder _=~=_ _<=_)
    (<-asym : Asymmetric _<_) (<-trans : Transitive _<_)
    (<-resp-eq : _<_ Respects₂ _=~=_)
    (<-to-<= : forall {a b} -> a < b -> a <= b)
    (<-<=-trans : Trans _<_ _<=_ _<_) (<=-<-trans : Trans _<=_ _<_ _<_) where

    import Relation.Binary.Reasoning.Base.Triple
        isPreorder <-asym <-trans <-resp-eq <-to-<= <-<=-trans <=-<-trans as T
    open T public using (begin_; begin-strict_; begin-equality_)

    infix  3 _qed
    infixr 2 step-< step-<= step-= step-=<>

    _qed : (a : A) -> a T.IsRelatedTo a
    a qed = T.stop

    step-< : (a : A) {b c : A} -> b T.IsRelatedTo c -> a < b -> a T.IsRelatedTo c
    step-< a b~c a<b = T.<-go a<b b~c

    step-<= : (a : A) {b c : A} -> b T.IsRelatedTo c -> a <= b -> a T.IsRelatedTo c
    step-<= a b~c a<=b = T.≤-go a<=b b~c

    step-= : (a : A) {b c : A} -> b T.IsRelatedTo c -> a =~= b -> a T.IsRelatedTo c
    step-= a b~c a=b = T.≈-go a=b b~c

    step-=<> : (a : A) {b : A} -> a T.IsRelatedTo b -> a T.IsRelatedTo b
    step-=<> a a~b = a~b

    syntax step-< a b~c a<b = a << a<b > b~c
    syntax step-<= a b~c a<=b = a <=< a<=b > b~c
    syntax step-= a b~c a=b = a =< a=b > b~c
    syntax step-=<> a a~b = a =<> a~b

-- For the rationals. The equality steps take propositional equality.
module RatReasoning = OrderReasoning
    (IsDecTotalOrder.isPreorder RatProp.<=-isDecTotalOrder)
    RatProp.<-asym RatProp.<-trans
    (IsStrictTotalOrder.<-resp-≈ RatProp.<-isStrictTotalOrder)
    RatProp.<-to-<= RatProp.<-<=-trans RatProp.<=-<-trans
