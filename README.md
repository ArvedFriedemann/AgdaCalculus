# AgdaCalculus

An exercise in formalising calculus in [Agda](https://agda.readthedocs.io), possibly with applications in physics later on.

So far, it contains the foundation: a constructive definition of the real numbers, with proofs that they form a complete ordered field. Derivatives and integrals are not there yet.

Everything is checked with `--safe`, so there are no postulates or unfinished proofs.

## What is in it

- **An interface for the reals** ([Reals.Base](src/Reals/Base.agda)): the operations and laws of a complete ordered field. Calculus should be built on this, without depending on how the reals are constructed.
- **An implementation** ([Reals.Cauchy](src/Reals/Cauchy.agda)): real numbers as Cauchy sequences of rationals. This includes reciprocals, the order, and limits of Cauchy sequences of reals.
- **Spaces and well-behaved functions** ([Spaces.Base](src/Spaces/Base.agda)): types with a notion of closeness, and the functions between them that are uniformly continuous on every ball. These functions can be applied to Cauchy sequences, which is how addition and multiplication of reals are defined.

Since the reals are constructive, a few things differ from the textbook:

- Equality of reals is its own relation `_~_`, because different sequences can stand for the same number.
- There is no case distinction between `x < y`, `x ~ y` and `y < x`, because no program can decide whether two reals are equal. Instead, if `x < y`, then any `z` satisfies `x < z` or `z < y`.
- Dividing by `x` needs a proof of `x # 0e`, which means `x < 0e` or `0e < x`. Knowing that `x` is not equal to 0 is not enough.

## Example

Proofs about the reals take any implementation as a module parameter:

```agda
open import Reals.Base

module Example (reals : Reals) where

open Reals reals
open RealReasoning

double-mono : {x y : Real} -> x < y -> x + x < y + y
double-mono {x} {y} x<y = begin-strict
    x + x << +-mono-< x x<y >
    y + x =< +-comm y x >
    x + y << +-mono-< y x<y >
    y + y qed
```

To use it with the Cauchy reals, pass them to the module:

```agda
open import Reals.Cauchy
open import Example cauchyReals
```

## Checking the project

It is known to work with these versions:

| | Version |
|---|---|
| [Agda](https://github.com/agda/agda) | 2.8.0 |
| [agda-stdlib](https://github.com/agda/agda-stdlib) | 2.3 |
| [cubical](https://github.com/agda/cubical) | 0.9 |

Both libraries have to be [registered with Agda](https://agda.readthedocs.io/en/v2.8.0/tools/package-system.html). Then, from the root of the repository:

```sh
agda src/Everything.agda
```

[Everything.agda](src/Everything.agda) imports all modules, so the project is fine if this finishes without errors.

## Finding your way around

The comments in the source explain the ideas behind the definitions and proofs. To follow how the reals are built, read the modules in this order:

| Module | Content |
|---|---|
| [Reals.Base](src/Reals/Base.agda) | The goal: what the real numbers have to satisfy |
| [Spaces.Base](src/Spaces/Base.agda) | Closeness, and functions that preserve convergence |
| [Spaces.Rational](src/Spaces/Rational.agda) | The rationals as a space, with their arithmetic |
| [Sequences.Cauchy](src/Sequences/Cauchy.agda) | Cauchy sequences, and applying functions to them |
| [Sequences.Equality](src/Sequences/Equality.agda) | When two sequences stand for the same number |
| [Sequences.Arithmetic](src/Sequences/Arithmetic.agda) | `+`, `*`, `-` and reciprocals |
| [Sequences.Order](src/Sequences/Order.agda) | The order and its laws |
| [Sequences.Limit](src/Sequences/Limit.agda) | Completeness: Cauchy sequences of reals have limits |
| [Reals.Cauchy](src/Reals/Cauchy.agda) | Everything put together |
| [Reals.Space](src/Reals/Space.agda) | The reals as a space, using only the interface |

The remaining modules are infrastructure:

- [AsciiPrelude](src/AsciiPrelude.agda), [Numbers](src/Numbers.agda) and [Structures](src/Structures.agda) re-export parts of the standard library under ASCII names. The project avoids Unicode, except where it refers to library names.
- [Equality](src/Equality/Base.agda) is an interface for equality, with a propositional and a cubical implementation. The reals currently use the propositional one.
- [Inequality](src/Inequality.agda) provides the reasoning syntax for `<` and `<=` used in the example above.

