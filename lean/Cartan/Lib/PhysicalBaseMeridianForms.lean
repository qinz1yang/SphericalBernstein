import Cartan.Lib.PhysicalBaseMeridianRestriction

noncomputable section

open Set Real Matrix Filter
open scoped InnerProductSpace Topology

namespace Cartan.PhysicalBaseMeridianForms

open PhysicalOrderedPairReduction PhysicalSectionDistanceSupport

abbrev points (center : PhysicalCenter) : Field (Vec 4) := fun beta label => (physicalFrame center beta label).1

def sourceSquare (beta : ℝ) (velocity : ℝ × ℝ) := velocity.1 ^ 2 + (Real.sin beta * velocity.2) ^ 2

def chartVelocity (field : Field (Vec 4)) (pair velocity : ℝ × ℝ) :=
  velocity.1 • derivAxis 0 field pair.1 pair.2 + velocity.2 • derivAxis 1 field pair.1 pair.2

theorem gram (dim : ℕ) (field : Field (Vec 4)) (pair velocity : ℝ × ℝ) :
    quadratic (physicalGeometry dim field pair.1 pair.2).metric ![velocity.1, velocity.2] =
      ‖chartVelocity field pair velocity‖ ^ 2 := by
  unfold chartVelocity
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp [quadratic, physicalGeometry, dotProduct, mulVec, Fin.sum_univ_two, real_inner_smul_left, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

theorem form_comparison {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    {pair : ℝ × ℝ} (inside : interior pair.1 pair.2) (velocity : ℝ × ℝ) :
    ‖chartVelocity (points center) pair velocity‖ ^ 2 ≤ 49 * sourceSquare pair.1 velocity ∧
    |quadratic (physicalGeometry dim (points center) pair.1 pair.2).secondForm ![velocity.1, velocity.2]| ≤
      (acceleration dim - 1) * ‖chartVelocity (points center) pair velocity‖ ^ 2 := by
  let geometry := physicalGeometry dim (points center) pair.1 pair.2
  let sourceMetric : SqMat 2 := diagonal ![1, Real.sin pair.1 ^ 2]
  let jet : Coords 2 := ![velocity.1, velocity.2]
  let curvature : ℝ := if dim = 4 then 14 else 16
  obtain ⟨_, below, above, metricUpper, _⟩ := bounds.2.2.2 pair.1 pair.2 inside
  change (curvature • geometry.metric - geometry.secondForm).PosDef at below
  change (curvature • geometry.metric + geometry.secondForm).PosDef at above
  change ((49 : ℝ) • sourceMetric - geometry.metric).PosDef at metricUpper
  have hg := metricUpper.posSemidef.dotProduct_mulVec_nonneg jet
  have hp := above.posSemidef.dotProduct_mulVec_nonneg jet
  have hm := below.posSemidef.dotProduct_mulVec_nonneg jet
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
    dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul] at hg hp hm
  have sourceCalc : jet ⬝ᵥ sourceMetric.mulVec jet = sourceSquare pair.1 velocity := by
    simp [sourceSquare, sourceMetric, jet, dotProduct, mulVec, Fin.sum_univ_two]
    ring
  have gramCalc : jet ⬝ᵥ geometry.metric.mulVec jet = ‖chartVelocity (points center) pair velocity‖ ^ 2 :=
    gram ..
  rw [sourceCalc, gramCalc] at hg
  rw [gramCalc] at hp hm
  have equal : acceleration dim - 1 = curvature := by dsimp [acceleration, curvature]; split <;> norm_num
  rw [equal]
  exact ⟨by linarith only [hg], abs_le.mpr ⟨by change -(_ * _) ≤ jet ⬝ᵥ geometry.secondForm.mulVec jet; linarith only [hp],
    by change jet ⬝ᵥ geometry.secondForm.mulVec jet ≤ _; linarith only [hm]⟩⟩

private theorem velocity_eq {field : Field (Vec 4)} {pair : ℝ × ℝ} (smooth : DifferentiableAt ℝ field.uncurry pair)
    (velocity : ℝ × ℝ) : chartVelocity field pair velocity = fderiv ℝ field.uncurry pair velocity := by
  have first : derivAxis 0 field pair.1 pair.2 = fderiv ℝ field.uncurry pair (1, 0) := by
    simpa [derivAxis, Function.comp_def, Function.uncurry] using
      (smooth.hasFDerivAt.comp_hasDerivAt pair.1 ((hasDerivAt_id pair.1).prodMk (hasDerivAt_const pair.1 pair.2))).deriv
  have second : derivAxis 1 field pair.1 pair.2 = fderiv ℝ field.uncurry pair (0, 1) := by
    simpa [derivAxis, Function.comp_def, Function.uncurry] using
      (smooth.hasFDerivAt.comp_hasDerivAt pair.2 ((hasDerivAt_const pair.2 pair.1).prodMk (hasDerivAt_id pair.2))).deriv
  simp only [chartVelocity, first, second, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem stretch_pos_chamber_closure {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    {extension : (ℝ × ℝ) → Vec 4} (smooth : ContDiff ℝ 4 extension)
    (agrees : EqOn extension (points center).uncurry domain) {pair : ℝ × ℝ}
    (inside : pair ∈ latitudes ×ˢ positiveLabels) (velocity : ℝ × ℝ) :
    ‖fderiv ℝ extension pair velocity‖ ^ 2 ≤ 49 * sourceSquare pair.1 velocity := by
  let region := Ioo (0 : ℝ) (Real.pi / 2) ×ˢ Ioo (0 : ℝ) (Real.pi / 6)
  have incl : region ⊆ domain := fun arg ha => ⟨Ioo_subset_Icc_self ha.1,
    ⟨by linarith [ha.2.1, Real.pi_pos], ha.2.2.le⟩⟩
  have onOpen : region ⊆ {site : ℝ × ℝ | ‖fderiv ℝ extension site velocity‖ ^ 2 ≤ 49 * sourceSquare site.1 velocity} := by
    intro site hsite
    have locally : extension =ᶠ[𝓝 site] (points center).uncurry :=
      Filter.eventually_of_mem ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hsite) fun _ mem => agrees (incl mem)
    have hd := (smooth.differentiable (by norm_num)).differentiableAt (x := site)
    change ‖fderiv ℝ extension site velocity‖ ^ 2 ≤ _
    rw [locally.fderiv_eq (𝕜 := ℝ), ← velocity_eq (hd.congr_of_eventuallyEq locally.symm) velocity]
    exact (form_comparison bounds hsite velocity).1
  have closed : IsClosed {site : ℝ × ℝ | ‖fderiv ℝ extension site velocity‖ ^ 2 ≤ 49 * sourceSquare site.1 velocity} :=
    isClosed_le (((smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const).norm.pow 2)
      (by dsimp [sourceSquare]; fun_prop)
  refine closure_minimal onOpen closed ?_
  simpa only [region, closure_prod_eq, closure_Ioo (show (0 : ℝ) ≠ Real.pi / 2 by positivity),
    closure_Ioo (show (0 : ℝ) ≠ Real.pi / 6 by positivity)] using inside

private def flip : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))

private def mirror : Vec 4 →ₗᵢ[ℝ] Vec 4 where
  toFun := FoldedLabelReflection.mirror
  map_add' := FoldedLabelReflection.mirror_add
  map_smul' := FoldedLabelReflection.mirror_smul
  norm_map' := FoldedLabelReflection.norm_mirror

private theorem flip_twice (pair : ℝ × ℝ) : flip (flip pair) = pair := by
  change (pair.1, - -pair.2) = pair
  simp

private theorem mirror_twice (value : Vec 4) : mirror (mirror value) = value := by
  ext index
  fin_cases index <;> simp [mirror, FoldedLabelReflection.mirror]

theorem stretch_signed {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    {extension : (ℝ × ℝ) → Vec 4} (smooth : ContDiff ℝ 4 extension)
    (agrees : EqOn extension (points center).uncurry domain) {pair : ℝ × ℝ} (inside : pair ∈ domain)
    (velocity : ℝ × ℝ) : ‖fderiv ℝ extension pair velocity‖ ^ 2 ≤ 49 * sourceSquare pair.1 velocity := by
  by_cases pos : 0 ≤ pair.2
  · exact stretch_pos_chamber_closure bounds smooth agrees ⟨inside.1, pos, inside.2.2⟩ velocity
  let reflected := mirror ∘ extension ∘ flip
  have reg : ContDiff ℝ 4 reflected := mirror.contDiff.comp (smooth.comp flip.contDiff)
  have equal : EqOn reflected (points center).uncurry domain := by
    intro arg harg
    have insideFlip : flip arg ∈ domain := ⟨harg.1, ⟨by change _ ≤ -arg.2; linarith [harg.2.2],
      by change -arg.2 ≤ _; linarith [harg.2.1]⟩⟩
    change mirror (extension (flip arg)) = _
    rw [agrees insideFlip]
    change mirror (foldedFrame _ _ _ arg.1 (-arg.2)).1 = _
    rw [FoldedLabelReflection.frame_neg]
    exact mirror_twice _
  have hf : flip pair ∈ latitudes ×ˢ positiveLabels := ⟨inside.1,
    ⟨by change 0 ≤ -pair.2; linarith, by change -pair.2 ≤ _; linarith [inside.2.1]⟩⟩
  have estimate := stretch_pos_chamber_closure bounds reg equal hf (flip velocity)
  have hd := mirror.toContinuousLinearMap.hasFDerivAt.comp (flip pair)
    (((smooth.differentiable (by norm_num)).differentiableAt (x := flip (flip pair))).hasFDerivAt.comp _ flip.hasFDerivAt)
  have derivative : fderiv ℝ reflected (flip pair) = _ := hd.fderiv
  rw [derivative] at estimate
  change ‖mirror (fderiv ℝ extension (flip (flip pair)) (flip (flip velocity)))‖ ^ 2 ≤
    49 * (velocity.1 ^ 2 + (Real.sin pair.1 * -velocity.2) ^ 2) at estimate
  simpa [flip_twice, sourceSquare] using estimate

end Cartan.PhysicalBaseMeridianForms
