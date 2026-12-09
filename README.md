# Pythagoras in Lean 4

A proof of the Pythagorean theorem in Lean 4, written from scratch with
Mathlib, plus a plain-English walkthrough and a beginner's guide to Lean.

## How to check the proof

- Lean version: **4.36.0** (`leanprover/lean4:v4.36.0`)
- Mathlib version: **v4.36.0**
- Command: `lake build` (run from this directory; first run fetches Mathlib
  with `lake update` and the precompiled cache with `lake exe cache get`)

The proof compiles with no errors, no `sorry`, and no new axioms. The file
ends with `#print axioms` commands; the output lists only the standard
axioms `propext`, `Classical.choice`, and `Quot.sound`.

The file imports `Mathlib.Analysis.InnerProductSpace.PiL2`, the part of
Mathlib covering inner product spaces and Euclidean spaces. Current Mathlib
writes the real inner product in prefix form, `inner ℝ x y`, and Euclidean
vectors with the literal notation `!₂[a, b]`; the code follows that style.

## 1. The proof, step by step

The file `Pythagoras.lean` proves the theorem in three layers.

**Main theorem (`pythagoras`): the vector form.** In any real inner product
space, if two vectors `x` and `y` are perpendicular, meaning their inner
product `inner ℝ x y` is zero, then

```
‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2
```

Think of `x` and `y` as the two legs of a right triangle and `x + y` as the
hypotenuse. The proof has two steps:

- *Step 1 (the `have h1` block).* Expand the squared length of the sum.
  The inner product of `x + y` with itself distributes over the sum, so
  `inner ℝ (x + y) (x + y)` becomes
  `inner ℝ x x + inner ℝ x y + inner ℝ y x + inner ℝ y y`. The hypothesis
  `h` says the first cross term, `inner ℝ x y`, is zero. The real inner
  product is symmetric, so the other cross term is zero as well; that is
  the small preliminary fact `h2`, proved from `h` by `real_inner_comm`.
  In Lean, the expansion is `rw [inner_add_add_self, real_inner_comm y x, h2]`,
  after which both cross terms have become `0`, and `ring` tidies up the
  remaining zeros, leaving `inner ℝ x x + inner ℝ y y`.
- *Step 2 (the `calc` block).* A squared norm is the same thing as the inner
  product of a vector with itself: `‖x‖ ^ 2 = inner ℝ x x`. That is the lemma
  `real_inner_self_eq_norm_sq`. The calculation rewrites each squared norm
  into a self inner product, applies Step 1, and rewrites back. So the
  squared length of the hypotenuse equals the sum of the squared lengths of
  the legs.

**Coordinate form (`pythagoras_coordinates`).** For plain numbers `a` and `b`,
the vector `(a, b)` in the Euclidean plane, written `!₂[a, b]` in Lean, has
squared length `a ^ 2 + b ^ 2`. The proof uses the formula for the Euclidean
norm (`EuclideanSpace.norm_eq`: the norm is the square root of the sum of
the squared coordinates), then `Real.sq_sqrt` cancels the square root
against the square; its side condition, that a sum of squares is
nonnegative, is the fact `hnn`, proved with `Finset.sum_nonneg` and
`sq_nonneg`. Finally `Fin.sum_univ_two` evaluates the two-term sum.

**Right-triangle form (`pythagoras_right_triangle`).** The legs `(a, 0)` and
`(0, b)` are perpendicular: their inner product is `a * 0 + 0 * b = 0`. So the
main theorem applies directly to them, and the squared length of their sum
(the hypotenuse) is the sum of their squared lengths. This is the statement
most people meet at school, with the legs placed on the two coordinate axes.

## 2. How Lean works, for a beginner

**What is a proof assistant?** Lean is a program that checks mathematical
proofs the way a compiler checks code. You write a statement and a proof in
Lean's language; Lean either accepts the proof as correct or points at the
exact step that fails. A proof that Lean accepts cannot contain a hidden gap,
because every step is machine-checked.

**Types and propositions.** In Lean, every value has a type, such as `ℝ` for
real numbers or `EuclideanSpace ℝ (Fin 2)` for points in the plane. A
mathematical statement is also a type: the type of its proofs. So proving a
theorem means building a value of the right type, and Lean's type checker is
the proof checker. This idea is called "propositions as types".

**Tactics.** Writing proofs value by value would be painful, so Lean offers
tactics, which are commands that build the proof interactively. In this file
you can see `rw` (rewrite using an equation), `ring` (prove an identity in a
commutative ring by normalizing both sides), `simp` (simplify with a set of
lemmas), `calc` (chain equalities step by step), and `apply` (use a theorem
whose conclusion matches the goal). The `by` keyword opens a tactic block.

**The kernel.** Tactics are helpers, not the judge. Whatever tactics produce,
Lean's small trusted kernel re-checks the finished proof term from scratch.
That is why a Lean proof is trustworthy even though the tactics themselves are
large programs: only the kernel's verdict matters.

**What is Mathlib?** Mathlib is the community-maintained library of
mathematics for Lean, built by hundreds of contributors. It contains the
definitions used here (real numbers, inner product spaces, Euclidean spaces)
and the lemmas the proof rewrites with. This project depends on Mathlib
v4.36.0; the file itself contains only the three theorems above and no
redefinition of standard material.

## 3. Where Lean is used beyond this

- **Research mathematics.** Large formalization projects use Lean to check
  proofs that are too long or too intricate to verify by hand alone. Examples
  include the Liquid Tensor Experiment, a piece of cutting-edge condensed
  mathematics, and the ongoing project to formalize the proof of Fermat's Last
  Theorem.
- **Verifying software and hardware.** The same checking machinery can verify
  that a program or a hardware design does what it claims. Amazon's Cedar
  authorization policy language, for example, is specified and verified in
  Lean, so that access-control decisions follow the intended rules.
- **Cryptography.** Proof assistants are used to check cryptographic
  algorithms and protocols, where a single subtle error can break security.
  Machine-checked proofs give a much stronger guarantee than testing alone.
- **AI theorem proving.** Lean has become the standard environment for
  training and testing AI systems that prove theorems, because it gives an
  unambiguous yes-or-no answer for every attempted proof. Benchmarks such as
  miniF2F are written in Lean.
- **Teaching.** Lean is used in university courses and free textbooks such as
  *Mathematics in Lean* and *Theorem Proving in Lean*, where students learn
  logic and proof by writing proofs the computer checks immediately.

## Originality

The proof, the walkthrough, and the explanations above were written for this
entry. The Lean code uses standard Mathlib lemmas (`inner_add_add_self`,
`real_inner_comm`, `real_inner_self_eq_norm_sq`, `EuclideanSpace.norm_eq`,
`Real.sq_sqrt`) as building blocks, but the theorems and their assembly are
original, and the proof shows its steps rather than aliasing an existing
Pythagorean theorem from the library.
