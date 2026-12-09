import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The Pythagorean theorem in Lean 4

This file proves the Pythagorean theorem for vectors in a real inner product
space, and then reads off the familiar coordinate form `a ^ 2 + b ^ 2` for a
right triangle in the Euclidean plane.

The proof shows real steps: it expands the squared length of a sum with the
inner product, uses symmetry of the real inner product, and then uses the
right-angle hypothesis (the inner product is zero) to kill the cross terms.
It does not alias any existing Pythagorean theorem in Mathlib.

Note on notation: current Mathlib writes the real inner product in prefix
form `inner ℝ x y`, and Euclidean vectors with the `!₂[a, b]` literal.
-/

/-- **Pythagoras, vector form.** In a real inner product space, if `x` and `y`
are perpendicular (their inner product `inner ℝ x y` is zero), then the
squared length of `x + y` is the sum of the squared lengths of `x` and `y`. -/
theorem pythagoras {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y : E} (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  -- Symmetry of the real inner product: the other cross term is zero too.
  have h2 : inner ℝ y x = 0 := by
    rw [real_inner_comm]
    exact h
  -- Step 1: expand the squared length of the sum as an inner product.
  -- The expansion has two cross terms; both are zero by `h` and `h2`.
  have h1 : inner ℝ (x + y) (x + y) = inner ℝ x x + inner ℝ y y := by
    rw [inner_add_add_self, real_inner_comm y x, h2]
    ring
  -- Step 2: turn every squared norm into a self inner product, then use Step 1.
  calc ‖x + y‖ ^ 2 = inner ℝ (x + y) (x + y) := (real_inner_self_eq_norm_sq _).symm
    _ = inner ℝ x x + inner ℝ y y := h1
    _ = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- **Pythagoras, coordinate form.** The vector `(a, b)` in the Euclidean plane
has squared length `a ^ 2 + b ^ 2`. Combined with `pythagoras` applied to the
legs `(a, 0)` and `(0, b)`, this is the schoolbook statement: the square on
the hypotenuse equals the sum of the squares on the two legs. -/
theorem pythagoras_coordinates (a b : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = a ^ 2 + b ^ 2 := by
  have hnn : 0 ≤ ∑ i, ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)).ofLp i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt hnn]
  simp [Fin.sum_univ_two]

/-- **Pythagoras, right-triangle form.** The legs `(a, 0)` and `(0, b)` are
perpendicular, so the squared length of their sum is the sum of their squared
lengths. -/
theorem pythagoras_right_triangle (a b : ℝ) :
    let u : EuclideanSpace ℝ (Fin 2) := !₂[a, 0]
    let v : EuclideanSpace ℝ (Fin 2) := !₂[0, b]
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  apply pythagoras
  simp [PiLp.inner_apply, Fin.sum_univ_two]

/- Check that the proofs use no `sorry` and no new axioms. The expected
output lists only the standard axioms: `propext`, `Classical.choice` and
`Quot.sound`. -/
#print axioms pythagoras
#print axioms pythagoras_coordinates
#print axioms pythagoras_right_triangle
