import Cartan.Defs

noncomputable section

open Complex Filter Set
open scoped Topology ContDiff

namespace Cartan.SpatialHolomorphicDerivatives

variable {source target : Type*} [NormedAddCommGroup source] [NormedSpace ℝ source]
  [NormedAddCommGroup target] [NormedSpace ℂ target] [NormedSpace ℝ target] [IsScalarTower ℝ ℂ target]

omit [NormedSpace ℂ target] [IsScalarTower ℝ ℂ target] in
private theorem parameter_fderiv {field : ℂ × source → target} {point : ℂ × source}
    (reg : DifferentiableAt ℝ field point) (direction : ℂ) :
    fderiv ℝ (fun param => field (param, point.2)) point.1 direction = fderiv ℝ field point (direction, 0) := by
  have eq := (reg.hasFDerivAt.comp point.1 (hasFDerivAt_prodMk_left (𝕜 := ℝ) point.1 point.2)).fderiv
  exact congrArg (fun op : ℂ →L[ℝ] target => op direction) eq

private theorem complex_iff {family : ℂ → target} {param : ℂ} : DifferentiableAt ℂ family param ↔
    DifferentiableAt ℝ family param ∧ fderiv ℝ family param I = I • fderiv ℝ family param 1 := by
  constructor
  · intro diff
    refine ⟨diff.restrictScalars ℝ, ?_⟩
    rw [diff.fderiv_restrictScalars ℝ]
    simp
  · rintro ⟨diff, eq⟩
    apply (differentiableAt_iff_restrictScalars ℝ diff).2
    refine ⟨ContinuousLinearMap.toSpanSingleton ℂ (fderiv ℝ family param 1), ?_⟩
    ext arg
    change arg • fderiv ℝ family param 1 = fderiv ℝ family param arg
    calc
      _ = arg.re • fderiv ℝ family param 1 + arg.im • (I • fderiv ℝ family param 1) := by
        rw [algebra_compatible_smul ℂ arg.re, algebra_compatible_smul ℂ arg.im, smul_smul, ← add_smul]
        exact congrArg (fun scalar : ℂ => scalar • fderiv ℝ family param 1) (Complex.re_add_im arg).symm
      _ = fderiv ℝ family param (arg.re • (1 : ℂ) + arg.im • I) := by rw [map_add, map_smul, map_smul, eq]
      _ = _ := by rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]

theorem differentiableAt_directional {field : ℂ × source → target} {point : ℂ × source}
    (smooth : ContDiffAt ℝ 2 field point)
    (holomorphic : ∀ᶠ other in 𝓝 point, DifferentiableAt ℂ (fun param => field (param, other.2)) other.1)
    (direction : ℂ × source) :
    DifferentiableAt ℂ (fun param => fderiv ℝ field (param, point.2) direction) point.1 := by
  let along (vec : ℂ × source) (arg : ℂ × source) := fderiv ℝ field arg vec
  have regD : DifferentiableAt ℝ (fderiv ℝ field) point := (smooth.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have reg (vec : ℂ × source) : DifferentiableAt ℝ (along vec) point :=
    ((ContinuousLinearMap.apply ℝ target vec).differentiableAt.comp point regD)
  have second (vec dir : ℂ × source) : fderiv ℝ (along vec) point dir = fderiv ℝ (fderiv ℝ field) point dir vec := by
    exact congrArg (fun op : (ℂ × source) →L[ℝ] target => op dir)
      (((ContinuousLinearMap.apply ℝ target vec).hasFDerivAt.comp point regD.hasFDerivAt).fderiv)
  have symm (vec dir : ℂ × source) : fderiv ℝ (along vec) point dir = fderiv ℝ (along dir) point vec := by
    rw [second, second]; exact (smooth.isSymmSndFDerivAt (by simp)).eq dir vec
  have eqCR : along (I, 0) =ᶠ[𝓝 point] fun arg => I • along (1, 0) arg := by
    filter_upwards [holomorphic, smooth.eventually (by simp)] with arg hol sm
    have diff := sm.differentiableAt (by norm_num)
    have eq := (complex_iff.mp hol).2
    exact (parameter_fderiv (point := arg) diff I).symm.trans
      (eq.trans (congrArg (fun val : target => I • val) (parameter_fderiv (point := arg) diff 1)))
  have mixed := congrArg (fun op : (ℂ × source) →L[ℝ] target => op direction) (eqCR.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_fun_const_smul (reg (1, 0))] at mixed
  apply complex_iff.mpr
  refine ⟨DifferentiableAt.comp (f := fun param : ℂ => (param, point.2)) (g := along direction) point.1
    (reg direction) (hasFDerivAt_prodMk_left (𝕜 := ℝ) point.1 point.2).differentiableAt, ?_⟩
  change fderiv ℝ (fun param => along direction (param, point.2)) point.1 I = I • fderiv ℝ (fun param => along direction (param, point.2)) point.1 1
  exact (parameter_fderiv (point := point) (reg direction) I).trans <| (symm direction (I, 0)).trans <|
    mixed.trans <| congrArg (fun val : target => I • val) <| (symm direction (1, 0)).symm.trans
      (parameter_fderiv (point := point) (reg direction) 1).symm

abbrev State := ℂ × ℝ × ℝ

def uncurried (field : ℂ → Field target) (point : State) := field point.1 point.2.1 point.2.2

private def coordinate (axis : Fin 2) : State := (0, if axis = 0 then (1, 0) else (0, 1))

omit [NormedSpace ℂ target] [IsScalarTower ℝ ℂ target] in
theorem derivAxis_eq_fderiv (field : ℂ → Field target) {point : State}
    (smooth : DifferentiableAt ℝ (uncurried field) point) (axis : Fin 2) :
    derivAxis axis (field point.1) point.2.1 point.2.2 = fderiv ℝ (uncurried field) point (coordinate axis) := by
  obtain ⟨param, radial, angular⟩ := point
  by_cases ha : axis = 0
  · simpa [derivAxis, coordinate, ha, uncurried, Function.comp_def] using
      (smooth.hasFDerivAt.comp_hasDerivAt radial ((hasDerivAt_const radial param).prodMk
        ((hasDerivAt_id radial).prodMk (hasDerivAt_const radial angular)))).deriv
  · simpa [derivAxis, coordinate, ha, uncurried, Function.comp_def] using
      (smooth.hasFDerivAt.comp_hasDerivAt angular ((hasDerivAt_const angular param).prodMk
        ((hasDerivAt_const angular radial).prodMk (hasDerivAt_id angular)))).deriv

omit [NormedSpace ℂ target] [IsScalarTower ℝ ℂ target] in
theorem contDiffAt_derivAxis {field : ℂ → Field target} {point : State} {order : ℕ}
    (smooth : ContDiffAt ℝ (order + 1 : ℕ) (uncurried field) point) (axis : Fin 2) :
    ContDiffAt ℝ order (uncurried (fun param => derivAxis axis (field param))) point := by
  have reg := (ContinuousLinearMap.apply ℝ target (coordinate axis)).contDiff.contDiffAt.comp point
    (smooth.fderiv_right (m := order) (by norm_cast))
  apply reg.congr_of_eventuallyEq
  filter_upwards [smooth.eventually (by simp)] with arg sm
  exact derivAxis_eq_fderiv field (sm.differentiableAt (by norm_cast)) axis

theorem differentiableAt_derivAxis {field : ℂ → Field target} {point : State}
    (smooth : ContDiffAt ℝ 2 (uncurried field) point)
    (holomorphic : ∀ᶠ other in 𝓝 point, DifferentiableAt ℂ (fun param => field param other.2.1 other.2.2) other.1)
    (axis : Fin 2) : DifferentiableAt ℂ (fun param => derivAxis axis (field param) point.2.1 point.2.2) point.1 := by
  apply (differentiableAt_directional smooth holomorphic (coordinate axis)).congr_of_eventuallyEq
  have mapping : Tendsto (fun param : ℂ => (param, point.2)) (𝓝 point.1) (𝓝 point) :=
    (continuous_id.prodMk continuous_const).continuousAt
  filter_upwards [mapping.eventually (smooth.eventually (by simp))] with param sm
  exact derivAxis_eq_fderiv field (sm.differentiableAt (by norm_num)) axis

end Cartan.SpatialHolomorphicDerivatives
