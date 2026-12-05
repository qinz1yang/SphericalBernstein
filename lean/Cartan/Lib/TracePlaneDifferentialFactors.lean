import Cartan.Lib.TracePlaneWeylCoordinates
import Cartan.Lib.SmoothIntegralWallDivision

noncomputable section

open scoped ContDiff

namespace Cartan.Polar.TracePlane

def basisVector (index : Fin 4) : Plane := Pi.single index 1

def partialValue (field : Plane → ℝ) (index : Fin 4) (point : Plane) : ℝ :=
  fderiv ℝ field point (basisVector index)

theorem contDiff_partialValue {field : Plane → ℝ} (hf : ContDiff ℝ ∞ field) (index : Fin 4) :
    ContDiff ℝ ∞ (partialValue field index) := (contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const

def moveMap (symmetry : Weyl) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := move symmetry
    map_add' := by
      intro first second
      have h (entry : Fin 3) : roots (first + second) entry = roots first entry + roots second entry := by
        fin_cases entry <;> simp [roots] <;> ring
      ext index; fin_cases index <;> simp [move, h, mul_add]
    map_smul' := by
      intro scalar first
      have h (entry : Fin 3) : roots (scalar • first) entry = scalar * roots first entry := by
        fin_cases entry <;> simp [roots] <;> ring
      ext index; fin_cases index <;> simp [move, h] <;> ring }

theorem derivative_move {field : Plane → ℝ} (hf : ContDiff ℝ ∞ field) (hs : Symmetric field)
    (symmetry : Weyl) (point direction : Plane) :
    fderiv ℝ field (move symmetry point) (move symmetry direction) = fderiv ℝ field point direction := by
  have he : field ∘ move symmetry = field := funext (hs symmetry)
  have hd := ((hf.differentiable (by simp) (move symmetry point)).hasFDerivAt.comp point
    (moveMap symmetry).hasFDerivAt).fderiv
  rw [he] at hd
  exact (congrArg (fun derivative : Plane →L[ℝ] ℝ => derivative direction) hd).symm

private theorem partial_zero_of_flip {field : Plane → ℝ} (hf : ContDiff ℝ ∞ field) (hs : Symmetric field)
    (symmetry : Weyl) (point : Plane) (index : Fin 4) (hpoint : move symmetry point = point)
    (hdir : move symmetry (basisVector index) = -basisVector index) : partialValue field index point = 0 := by
  have he := derivative_move hf hs symmetry point (basisVector index)
  rw [hpoint, hdir, map_neg] at he
  unfold partialValue; linarith

private def exchange : Weyl := (Equiv.swap 0 1, 1)

theorem move_exchange (point : Plane) : move exchange point = ![point 1, point 0, point 2, point 3] := by
  ext index; fin_cases index <;> simp [move, roots, exchange]

private theorem raw_factors {field : Plane → ℝ} (hf : ContDiff ℝ ∞ field) (hs : Symmetric field) :
    ∃ coef : Fin 4 → Plane → ℝ, (∀ index, ContDiff ℝ ∞ (coef index)) ∧ ∀ point,
      partialValue field 0 point = (2 * point 0 + point 1) * (coef 0 point + point 1 * coef 1 point) ∧
      partialValue field 1 point = (point 0 + 2 * point 1) * (coef 0 point + point 0 * coef 1 point) ∧
      partialValue field 2 point = 2 * point 2 * coef 2 point ∧ partialValue field 3 point = coef 3 point := by
  let coord (index : Fin 4) : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj index
  have hfirst (point : Plane) (hw : 2 * point 0 + point 1 = 0) : partialValue field 0 point = 0 := by
    apply partial_zero_of_flip hf hs (Equiv.swap 0 2, 1)
    · ext index; fin_cases index <;> simp [move, roots, Equiv.swap_apply_def] <;> linarith
    · ext index; fin_cases index <;> norm_num [move, roots, basisVector, Equiv.swap_apply_def, Pi.single_apply]
  obtain ⟨first, hf₀, hf₁⟩ := smooth_divide_linear_wall ((2 : ℝ) • coord 0 + coord 1)
    (basisVector 1) (by norm_num [basisVector, coord, Pi.single_apply]) (contDiff_partialValue hf 0) hfirst
  change ∀ point, partialValue field 0 point = (2 * point 0 + point 1) * first point at hf₁
  let second := first ∘ move exchange
  have hsecond (point : Plane) : partialValue field 1 point = (point 0 + 2 * point 1) * second point := by
    have he := derivative_move hf hs exchange point (basisVector 1)
    have hb : move exchange (basisVector 1) = basisVector 0 := by
      ext index; fin_cases index <;> simp [move_exchange, basisVector, Pi.single_apply]
    rw [hb] at he
    change partialValue field 0 (move exchange point) = partialValue field 1 point at he
    rw [← he, hf₁]; simp [second, move_exchange, add_comm]
  obtain ⟨cubic, hc, hdiff⟩ := smooth_divide_linear_wall (coord 0 - coord 1) (basisVector 0)
    (by norm_num [basisVector, coord, Pi.single_apply]) ((hf₀.comp (contDiff_move exchange)).sub hf₀) (by
      intro point hw
      change point 0 - point 1 = 0 at hw
      have he : move exchange point = point := by
        ext index; fin_cases index <;> simp [move_exchange, sub_eq_zero.mp hw]
      simp [he])
  change ∀ point, second point - first point = (point 0 - point 1) * cubic point at hdiff
  obtain ⟨radial, hr, hr'⟩ := smooth_divide_linear_wall (coord 2) (basisVector 2)
    (by simp [basisVector, coord]) (contDiff_partialValue hf 2) (by
      intro point hw
      change point 2 = 0 at hw
      apply partial_zero_of_flip hf hs (1, -1)
      · ext index; fin_cases index <;> simp [move, roots, hw]
      · ext index; fin_cases index <;> norm_num [move, roots, basisVector, Pi.single_apply])
  change ∀ point, partialValue field 2 point = point 2 * radial point at hr'
  refine ⟨![fun point => first point - point 1 * cubic point, cubic, fun point => radial point / 2,
    partialValue field 3], ?_, ?_⟩
  · intro index; fin_cases index <;> simp <;> first | fun_prop | exact contDiff_partialValue hf 3
  · intro point
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [hf₁, hsecond, hr']
    obtain he := hdiff point
    constructor
    · ring
    constructor
    · congr 1; linarith
    exact ⟨by ring, trivial⟩

private theorem gen_derivative (point direction : Plane) (index : Fin 4) :
    fderiv ℝ (generator index) point direction =
      ![(2 * point 0 + point 1) * direction 0 + (point 0 + 2 * point 1) * direction 1,
        point 1 * (2 * point 0 + point 1) * direction 0 + point 0 * (point 0 + 2 * point 1) * direction 1,
        2 * point 2 * direction 2, direction 3] index := by
  let coord (index : Fin 4) : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj index
  have hd (index : Fin 4) := (coord index).hasFDerivAt (x := point)
  fin_cases index
  · have he := ((((hd 0).pow 2).fun_add ((hd 0).mul (hd 1))).fun_add ((hd 1).pow 2)).fderiv
    simp only [Pi.mul_apply] at he
    change fderiv ℝ (fun other => (coord 0 other ^ 2 + coord 0 other * coord 1 other) + coord 1 other ^ 2) point direction = _
    rw [he]; simp [coord]; ring
  · have he := (((hd 0).mul (hd 1)).mul ((hd 0).add (hd 1))).fderiv
    change fderiv ℝ ((⇑(coord 0) * ⇑(coord 1)) * (⇑(coord 0) + ⇑(coord 1))) point direction = _
    rw [he]; simp [coord]; ring
  · exact (congrArg (fun derivative : Plane →L[ℝ] ℝ => derivative direction) ((hd 2).pow 2).fderiv).trans
      (by simp [coord])
  · exact congrArg (fun derivative : Plane →L[ℝ] ℝ => derivative direction) (hd 3).fderiv

theorem symmetric_differential_factors {field : Plane → ℝ} (hf : ContDiff ℝ ∞ field) (hs : Symmetric field) :
    ∃ coef : Fin 4 → Plane → ℝ, (∀ index, ContDiff ℝ ∞ (coef index) ∧ Symmetric (coef index)) ∧
      ∀ point, HasFDerivAt field (∑ index, coef index point • fderiv ℝ (generator index) point) point := by
  classical
  obtain ⟨coef, hc, heq⟩ := raw_factors hf hs
  have raw (point direction : Plane) : fderiv ℝ field point direction =
      ∑ index, coef index point * fderiv ℝ (generator index) point direction := by
    have hdecomp : direction = ∑ index, direction index • basisVector index := by
      ext entry; simp [basisVector, Pi.single_apply, Finset.sum_apply]
    have eval (derivative : Plane →L[ℝ] ℝ) : derivative direction =
        ∑ index, direction index * derivative (basisVector index) := by
      conv_lhs => rw [hdecomp, map_sum]
      simp
    rw [eval]
    change ∑ index, direction index * partialValue field index point = _
    obtain ⟨hzero, hone, htwo, hthree⟩ := heq point
    simp only [Fin.sum_univ_four, hzero, hone, htwo, hthree, gen_derivative]
    dsimp; ring
  have transported (symmetry : Weyl) (point direction : Plane) : fderiv ℝ field point direction =
      ∑ index, coef index (move symmetry point) * fderiv ℝ (generator index) point direction := by
    rw [← derivative_move hf hs symmetry point direction, raw]
    simp_rw [derivative_move (contDiff_generator _) (symmetric_generator _) symmetry point direction]
  refine ⟨fun index => average (coef index), fun index => ⟨contDiff_average (hc index), symmetric_average _⟩, ?_⟩
  intro point
  apply ((hf.differentiable (by simp) point).hasFDerivAt).congr_fderiv
  ext direction
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, average,
    mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← transported, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

end Cartan.Polar.TracePlane
