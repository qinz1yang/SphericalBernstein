import Cartan.Lib.PhysicalSectionRealization

noncomputable section

open Set Filter Topology Matrix
open scoped ContDiff MatrixOrder InnerProductSpace

namespace Cartan.PhysicalChamberJets

def axis (index : Fin 2) : ℝ × ℝ := if index = 0 then (1, 0) else (0, 1)

variable {target : Type*} [NormedAddCommGroup target] [NormedSpace ℝ target]

theorem axis_eq_fderiv {field : Field target} {pair : ℝ × ℝ}
    (regular : DifferentiableAt ℝ (Function.uncurry field) pair) (index : Fin 2) :
    derivAxis index field pair.1 pair.2 = fderiv ℝ (Function.uncurry field) pair (axis index) := by
  rcases pair with ⟨first, second⟩
  fin_cases index
  · exact (regular.hasFDerivAt.comp_hasDerivAt first
      ((hasDerivAt_id first).prodMk (hasDerivAt_const first second))).deriv
  · exact (regular.hasFDerivAt.comp_hasDerivAt second
      ((hasDerivAt_const second first).prodMk (hasDerivAt_id second))).deriv

theorem axis_germ {field : Field target} {pair : ℝ × ℝ} {order : ℕ∞ω}
    (smooth : ContDiffAt ℝ order (Function.uncurry field) pair) (positive : order ≠ 0) (index : Fin 2) :
    Function.uncurry (derivAxis index field) =ᶠ[𝓝 pair]
      fun arg => fderiv ℝ (Function.uncurry field) arg (axis index) := by
  filter_upwards [(smooth.of_le (ENat.one_le_iff_ne_zero_withTop.mpr positive)).eventually
    (by norm_num : (1 : ℕ∞ω) ≠ ∞)] with arg harg
  exact axis_eq_fderiv (harg.differentiableAt (by norm_num)) index

theorem second_axis_eq {field : Field target} {pair : ℝ × ℝ}
    (smooth : ContDiffAt ℝ 4 (Function.uncurry field) pair) (first second : Fin 2) :
    derivAxis first (derivAxis second field) pair.1 pair.2 =
      fderiv ℝ (fderiv ℝ (Function.uncurry field)) pair (axis first) (axis second) := by
  let applyAt := ContinuousLinearMap.apply ℝ target (axis second)
  have derivative := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have chain := applyAt.hasFDerivAt.comp pair derivative.hasFDerivAt
  have equal := axis_germ smooth (by norm_num) second
  have actual := chain.congr_of_eventuallyEq equal
  rw [axis_eq_fderiv actual.differentiableAt, actual.fderiv]
  rfl

theorem trace_shape_square_nonneg {size : ℕ} {metric form : SqMat size}
    (positive : metric.PosSemidef) (symmetric : form.IsHermitian) :
    0 ≤ ((metric⁻¹ * form) * (metric⁻¹ * form)).trace := by
  let root := CFC.sqrt metric⁻¹
  have factor : root * root = metric⁻¹ := by
    simpa [root, pow_two] using CFC.sq_sqrt metric⁻¹ positive.inv.nonneg
  have herm : root.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have nonneg := (Matrix.posSemidef_conjTranspose_mul_self (root * form * root)).trace_nonneg
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, herm.eq, symmetric.eq] at nonneg
  rw [← factor]
  calc
    0 ≤ _ := nonneg
    _ = ((root * form * root * root * form) * root).trace := by simp only [Matrix.mul_assoc]
    _ = (root * (root * form * root * root * form)).trace := Matrix.trace_mul_comm ..
    _ = _ := by simp only [Matrix.mul_assoc]

open PhysicalChamberForms PhysicalSectionRealization

theorem shape_lower {dim : ℕ} {points : Field (Vec 4)} {pair : ℝ × ℝ}
    (smooth : ContDiffAt ℝ 4 (Function.uncurry points) pair) :
    (dim + 4 : ℕ) ≤ (physicalGeometry dim points pair.1 pair.2).potential := by
  let geom := physicalGeometry dim points pair.1 pair.2
  have pos : geom.metric.PosSemidef := Matrix.posSemidef_gram (𝕜 := ℝ) _
  have sym : geom.secondForm.IsHermitian := by
    ext first second
    change inner ℝ (derivAxis second (derivAxis first points) pair.1 pair.2) _ =
      inner ℝ (derivAxis first (derivAxis second points) pair.1 pair.2) _
    rw [second_axis_eq smooth, second_axis_eq smooth, (smooth.isSymmSndFDerivAt (by norm_num)).eq]
  have shape := trace_shape_square_nonneg pos sym
  change _ ≤ (↑(dim + 4) + ((geom.metric⁻¹ * geom.secondForm) * (geom.metric⁻¹ * geom.secondForm)).trace +
    (∑ index, geom.gapCurv index ^ 2) + (dim - 1 : ℕ) * geom.axialCurv ^ 2 : ℝ)
  linarith only [shape, Finset.sum_nonneg (s := Finset.univ) (fun index _ => sq_nonneg (geom.gapCurv index)),
    mul_nonneg (Nat.cast_nonneg (dim - 1) : (0 : ℝ) ≤ _) (sq_nonneg geom.axialCurv)]

theorem curvature_bounds {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : physicalBounds dim center) (beta label : ℝ) (member : interior beta label) :
    let geom := geometry dim center beta label
    (dim + 4 : ℕ) ≤ geom.potential ∧ geom.potential ≤ (if dim = 4 then 4393 else 1346) ∧
      |geom.trace| ≤ (if dim = 4 then 1 / 2500000000 else 1 / 10^8) :=
  ⟨shape_lower (dim := dim) (points := physicalPoint center) (pair := (beta, label))
    (section_contDiffAt (pair := (beta, label)) tube member),
    (bounds beta label member).2.2.1.le, (bounds beta label member).2.2.2⟩

end Cartan.PhysicalChamberJets
