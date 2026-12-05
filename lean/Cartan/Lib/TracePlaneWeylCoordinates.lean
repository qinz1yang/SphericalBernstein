import Mathlib

noncomputable section

open scoped ContDiff

namespace Cartan.Polar.TracePlane

abbrev Plane := Fin 4 → ℝ
abbrev Weyl := Equiv.Perm (Fin 3) × ℤˣ

def roots (point : Plane) : Fin 3 → ℝ := ![point 0, point 1, -point 0 - point 1]

theorem sum_roots (point : Plane) : ∑ entry, roots point entry = 0 := by
  simp [roots, Fin.sum_univ_succ]

def move (symmetry : Weyl) (point : Plane) : Plane :=
  ![roots point (symmetry.1 0), roots point (symmetry.1 1),
    ((symmetry.2 : ℤ) : ℝ) * point 2, point 3]

theorem roots_move (symmetry : Weyl) (point : Plane) (entry : Fin 3) :
    roots (move symmetry point) entry = roots point (symmetry.1 entry) := by
  have h := (Equiv.sum_comp symmetry.1 (roots point)).trans (sum_roots point)
  rw [Fin.sum_univ_three] at h
  fin_cases entry <;> first | rfl | (change -roots point (symmetry.1 0) - roots point (symmetry.1 1) = roots point (symmetry.1 2); linarith)

theorem move_move (left right : Weyl) (point : Plane) :
    move left (move right point) = move (right * left) point := by
  ext index
  fin_cases index
  · exact roots_move ..
  · exact roots_move ..
  · change ((left.2 : ℤ) : ℝ) * (((right.2 : ℤ) : ℝ) * point 2) = (((right.2 * left.2 : ℤˣ) : ℤ) : ℝ) * point 2
    push_cast; ring
  · rfl

theorem contDiff_move (symmetry : Weyl) : ContDiff ℝ ∞ (move symmetry) := by
  apply contDiff_pi.mpr
  intro index
  fin_cases index <;> simp [move]
  all_goals first | (generalize symmetry.1 0 = entry; fin_cases entry <;> simp [roots] <;> fun_prop)
                  | (generalize symmetry.1 1 = entry; fin_cases entry <;> simp [roots] <;> fun_prop)
                  | fun_prop

def Symmetric (field : Plane → ℝ) : Prop := ∀ symmetry point, field (move symmetry point) = field point

def generator (index : Fin 4) (point : Plane) : ℝ :=
  ![point 0 ^ 2 + point 0 * point 1 + point 1 ^ 2,
    point 0 * point 1 * (point 0 + point 1), point 2 ^ 2, point 3] index

theorem contDiff_generator (index : Fin 4) : ContDiff ℝ ∞ (generator index) := by
  unfold generator
  fin_cases index <;> simp <;> fun_prop

theorem generator_zero (point : Plane) : generator 0 point = (∑ entry, roots point entry ^ 2) / 2 := by
  simp [generator, roots, Fin.sum_univ_succ]; ring

theorem generator_one (point : Plane) : generator 1 point = -∏ entry, roots point entry := by
  simp [generator, roots, Fin.prod_univ_succ]; ring

theorem symmetric_generator (index : Fin 4) : Symmetric (generator index) := by
  intro symmetry point
  fin_cases index
  · simp only [Fin.zero_eta, generator_zero, roots_move]
    exact congrArg (· / 2) (Equiv.sum_comp symmetry.1 (fun index => roots point index ^ 2))
  · change generator 1 _ = generator 1 _
    simp only [generator_one, roots_move, Equiv.prod_comp symmetry.1 (roots point)]
  · change (((symmetry.2 : ℤ) : ℝ) * point 2) ^ 2 = point 2 ^ 2
    rcases Int.isUnit_eq_one_or symmetry.2.isUnit with h | h <;> simp [h]
  · rfl

def average (field : Plane → ℝ) (point : Plane) : ℝ :=
  (Fintype.card Weyl : ℝ)⁻¹ * ∑ symmetry : Weyl, field (move symmetry point)

theorem symmetric_average (field : Plane → ℝ) : Symmetric (average field) := by
  intro symmetry point
  simp only [average, move_move]
  exact congrArg ((Fintype.card Weyl : ℝ)⁻¹ * ·)
    (Equiv.sum_comp (Equiv.mulLeft symmetry) (fun other => field (move other point)))

theorem contDiff_average {field : Plane → ℝ} (hf : ContDiff ℝ ∞ field) : ContDiff ℝ ∞ (average field) :=
  contDiff_const.mul (ContDiff.sum (fun symmetry _ => hf.comp (contDiff_move symmetry)))

end Cartan.Polar.TracePlane
