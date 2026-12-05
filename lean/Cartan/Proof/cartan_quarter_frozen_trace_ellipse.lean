import Cartan.Spec.cartan_quarter_frozen_trace_ellipse

namespace Cartan.Proof

open QuarterFrozenTrace

private theorem frozenAxisDiv (top bottom : Field ℂ) (axis : Fin 2) (radial angularSq : ℝ)
    (htop : DifferentiableAt ℝ (fun point : ℝ × ℝ => top point.1 point.2) (radial, angularSq))
    (hbottom : DifferentiableAt ℝ (fun point : ℝ × ℝ => bottom point.1 point.2) (radial, angularSq))
    (hne : bottom radial angularSq ≠ 0) :
    derivAxis axis (fun rad ang => top rad ang / bottom rad ang) radial angularSq =
      (derivAxis axis top radial angularSq * bottom radial angularSq -
        top radial angularSq * derivAxis axis bottom radial angularSq) / bottom radial angularSq ^ 2 := by
  by_cases hzero : axis = 0
  · simp only [derivAxis, ite_eq_left hzero]
    have slice : DifferentiableAt ℝ (fun arg : ℝ => (arg, angularSq)) radial :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    exact deriv_fun_div
      (htop.comp (g := fun point : ℝ × ℝ => top point.1 point.2) radial slice)
      (hbottom.comp (g := fun point : ℝ × ℝ => bottom point.1 point.2) radial slice) hne
  · simp only [derivAxis, ite_eq_right hzero]
    have slice : DifferentiableAt ℝ (fun arg : ℝ => (radial, arg)) angularSq :=
      (differentiableAt_const _).prodMk differentiableAt_id
    exact deriv_fun_div
      (htop.comp (g := fun point : ℝ × ℝ => top point.1 point.2) angularSq slice)
      (hbottom.comp (g := fun point : ℝ × ℝ => bottom point.1 point.2) angularSq slice) hne

theorem cartan_quarter_frozen_trace_ellipse : Cartan.Spec.cartan_quarter_frozen_trace_ellipse := by
  intro jets regular moving sites chart envelope target htarget radial angularSq hsquare
  obtain ⟨spatial, entire, entireAxis, _⟩ := jets moving sites chart radial angularSq hsquare
  obtain ⟨positive, smooth⟩ := regular moving sites chart envelope target htarget radial angularSq hsquare
  let base : Field ℂ := fun rad ang => (divider moving target rad ang : ℂ)
  have smoothBase : DifferentiableAt ℝ (fun point : ℝ × ℝ => base point.1 point.2) (radial, angularSq) :=
    Complex.ofRealCLM.differentiableAt.comp (radial, angularSq) smooth
  have nonzero : base radial angularSq ≠ 0 := Complex.ofReal_ne_zero.mpr positive.ne'
  have entireQuot : Differentiable ℂ (fun param => quotient moving target param radial angularSq) :=
    entire.div_const (base radial angularSq)
  have entirePartial (axis : Fin 2) : Differentiable ℂ
      (fun param => derivAxis axis (quotient moving target param) radial angularSq) := by
    have formula (param : ℂ) : derivAxis axis (quotient moving target param) radial angularSq =
        (derivAxis axis (numerator moving param) radial angularSq * base radial angularSq -
          numerator moving param radial angularSq * derivAxis axis base radial angularSq) /
          base radial angularSq ^ 2 :=
      frozenAxisDiv (numerator moving param) base axis radial angularSq (spatial param) smoothBase nonzero
    simp only [formula]
    exact (((entireAxis axis).mul_const _).sub (entire.mul_const _)).div_const _
  have entireScalar : Differentiable ℂ (scalarCurve moving target radial angularSq) :=
    entireQuot.const_mul (Real.sqrt (radial * angularSq) : ℂ)
  have entireGradient : Differentiable ℂ (gradientCurve moving target radial angularSq) := by
    apply (differentiable_piLp 2).2
    intro axis
    fin_cases axis
    · exact (entireQuot.add ((entirePartial 0).const_smul (2 * radial))).const_smul
        (Real.sqrt ((1 - radial) * angularSq))
    · exact (entireQuot.add ((entirePartial 1).const_smul (2 * angularSq))).const_smul
        (3 * Real.sqrt (1 - angularSq))
  have affine : Differentiable ℂ (fun point : ℂ => (1 - point) / 8) :=
    ((differentiable_const (1 : ℂ)).sub differentiable_id).div_const _
  have onEllipse (point : ℂ) (hradius : ‖point‖ = 8) :
      (1 - AxialSampling.joukowski point) / 8 ∈ ellipse (1 / 4) 8 := by
    refine ⟨-point, (norm_neg point).trans hradius, ?_⟩
    norm_num [AxialSampling.joukowski, inv_neg] <;> ring
  have bounds (point : ℂ) (hradius : ‖point‖ = 8) :
      ‖scalarCurve moving target radial angularSq ((1 - AxialSampling.joukowski point) / 8)‖ ≤ 2 ^ 49 ∧
      ‖gradientCurve moving target radial angularSq ((1 - AxialSampling.joukowski point) / 8)‖ ≤ 2 ^ 65 := by
    obtain ⟨scalar, gradient⟩ := (envelope target htarget radial angularSq hsquare).2 _ (onEllipse point hradius)
    refine ⟨?_, gradient⟩
    rw [scalarCurve, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact scalar
  constructor
  · exact ⟨by norm_num, by positivity, Set.univ, isOpen_univ, fun _ _ _ => Set.mem_univ _,
      (entireScalar.comp affine).differentiableOn, fun point hradius => (bounds point hradius).1⟩
  · exact ⟨by norm_num, by positivity, Set.univ, isOpen_univ, fun _ _ _ => Set.mem_univ _,
      (entireGradient.comp affine).differentiableOn, fun point hradius => (bounds point hradius).2⟩

end Cartan.Proof
