import Cartan.Lib.BindingDiskAngularInversion

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.BindingDividedRayJet

open BindingDiskAngularInversion

def matrixPart : Vec 3 →L[ℝ] Vec 5 := LinearMap.toContinuousLinearMap
  { toFun := fun ray => FoldedBindingMatrix.diagonal (ray 0) (ray 1)
    map_add' := by intro first second; ext idx; fin_cases idx <;> simp [FoldedBindingMatrix.diagonal]
    map_smul' := by intro scale ray; ext idx; fin_cases idx <;> simp [FoldedBindingMatrix.diagonal] }

theorem matrixPart_apply (ray : Vec 3) : matrixPart ray = FoldedBindingMatrix.diagonal (ray 0) (ray 1) := rfl

theorem matrixPart_norm (ray : Vec 3) : ‖matrixPart ray‖ ≤ ‖ray‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  change ‖FoldedBindingMatrix.diagonal (ray 0) (ray 1)‖ ^ 2 ≤ ‖ray‖ ^ 2
  simp [EuclideanSpace.real_norm_sq_eq, FoldedBindingMatrix.diagonal, Fin.sum_univ_succ,
    sq_nonneg]

theorem matrix_mem {radial width : ℝ} (positive : 0 < radial) (small : radial < width)
    {ray : Vec 3} (unit : ‖ray‖ = 1) : radial • matrixPart ray ∈ ball 0 width := by
  rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos positive]
  exact (mul_le_of_le_one_right positive.le ((matrixPart_norm ray).trans_eq unit)).trans_lt small

theorem disk_gradient {width bound : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    (positive : 0 < width) {point : Vec 5} (inside : point ∈ ball 0 width) :
    ‖fderiv ℝ scalar point‖ ≤ bound * ‖point‖ := by
  have smooth (vec : Vec 5) (mem : vec ∈ ball 0 width) :=
    disk.smooth.contDiffAt (isOpen_ball.mem_nhds mem)
  have second (vec : Vec 5) (mem : vec ∈ ball 0 width) : ‖fderiv ℝ (fderiv ℝ scalar) vec‖ ≤ bound := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    exact disk.hessian vec mem
  have est := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun vec mem => ((smooth vec mem).fderiv_right (m := 1) (by simp [Round.smoothOrder])).differentiableAt (by simp))
    second (convex_ball (0 : Vec 5) width) (mem_ball_self positive) inside
  simpa only [disk.flat, sub_zero] using est

theorem disk_jet {width bound radial : ℝ} {scalar : Vec 5 → ℝ} (disk : DiskBounds width bound scalar)
    (nonneg : 0 ≤ bound) (positive : 0 < radial) (small : radial < width)
    {point : Vec 5} (size : ‖point‖ ≤ radial) :
    |scalar point / radial| ≤ bound * radial ∧ ‖fderiv ℝ scalar point‖ ≤ bound * radial := by
  have ballIn : closedBall (0 : Vec 5) radial ⊆ ball 0 width := closedBall_subset_ball small
  have grad (vec : Vec 5) (mem : vec ∈ closedBall 0 radial) : ‖fderiv ℝ scalar vec‖ ≤ bound * radial :=
    (disk_gradient disk (positive.trans small) (ballIn mem)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp mem) nonneg)
  have mem := mem_closedBall_zero_iff.mpr size
  have est := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun vec hv => (disk.smooth.contDiffAt (isOpen_ball.mem_nhds (ballIn hv))).differentiableAt (by simp [Round.smoothOrder]))
    grad (convex_closedBall (0 : Vec 5) radial) (mem_closedBall_self positive.le) mem
  rw [disk.origin, sub_zero, sub_zero, Real.norm_eq_abs] at est
  rw [abs_div, abs_of_pos positive, div_le_iff₀ positive]
  exact ⟨est.trans (mul_le_mul_of_nonneg_left size (mul_nonneg nonneg positive.le)), grad _ mem⟩

abbrev Gradient := Vec 5 →L[ℝ] ℝ

def readRate (ray velocity : Vec 3) (scale value : ℝ) (gradient : Gradient) : ℝ :=
  velocity 2 - gradient (matrixPart velocity + scale • matrixPart ray) + scale * value

theorem read_derivative {radial : ℝ → ℝ} {ray : ℝ → Vec 3} {arg scale : ℝ} {velocity : Vec 3}
    (positive : 0 < radial arg) (radiusDer : HasDerivAt radial (radial arg * scale) arg)
    (rayDer : HasDerivAt ray velocity arg) {scalar : Vec 5 → ℝ}
    (diff : DifferentiableAt ℝ scalar (radial arg • matrixPart (ray arg))) :
    HasDerivAt (fun val => ray val 2 - scalar (radial val • matrixPart (ray val)) / radial val)
      (readRate (ray arg) velocity scale (scalar (radial arg • matrixPart (ray arg)) / radial arg)
        (fderiv ℝ scalar (radial arg • matrixPart (ray arg)))) arg := by
  have plane := matrixPart.hasFDerivAt.comp_hasDerivAt arg rayDer
  have numerator := diff.hasFDerivAt.comp_hasDerivAt arg (radiusDer.smul plane)
  have third := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp_hasDerivAt arg rayDer
  apply (third.sub (numerator.div radiusDer positive.ne')).congr_deriv
  simp only [readRate, Function.comp_apply, map_smul, map_add, smul_eq_mul]
  change velocity 2 - _ = _
  rw [show (radial • (⇑matrixPart ∘ ray)) arg = radial arg • matrixPart (ray arg) from rfl]
  field_simp [positive.ne'] <;> ring

end Cartan.BindingDividedRayJet
