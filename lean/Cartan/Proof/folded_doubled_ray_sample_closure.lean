import Cartan.Spec.folded_doubled_ray_sample_closure
import Cartan.Lib.FoldedBracketingRadial
import Cartan.Lib.PhysicalPolarTestAverage

noncomputable section

open Set Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.Proof

open AngularCylinder FoldedDoubledRayAtlas

private abbrev RayLabel := FoldedBindingDisk.Rotation × ↥SharpContinuation.labels

private def labelDirection (branch : RayLabel) : Vec 5 :=
  sourceDirection branch.1 branch.2

private theorem labelDirection_continuous : Continuous labelDirection := by
  have diagonal : Continuous (fun branch : RayLabel =>
      (!₂[Real.cos branch.2, Real.sin branch.2, 0, 0, 0] : Vec 5)) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 5 => ℝ)).comp
    apply continuous_pi
    intro index
    fin_cases index <;> dsimp <;> fun_prop
  unfold labelDirection sourceDirection FoldedBindingDisk.rotatedMatrix conjugate
  apply frame.symm.continuous.comp
  apply Continuous.subtype_mk
  have matrix := continuous_subtype_val.comp (frame.continuous.comp diagonal)
  fun_prop

private theorem labelDirection_ne_zero {ray : RayMap} (chart : Coordinates ray) (branch : RayLabel) :
    labelDirection branch ≠ 0 := by
  have read := chart.reads 0 branch.2 branch.2.property branch.1 0 (by norm_num)
  have member := chart.foot_mem read.1
  rw [read.2.2.2] at member
  exact member

private theorem exists_sample_clock {param time : ℝ} (positive : 0 < param) (hne : time ≠ 0) :
    ∃ logq, |time| = stripTime param (Real.exp logq) := by
  refine ⟨FoldedBracketingRadial.toLog param |time|, (FoldedBracketingRadial.time_log positive ?_).symm⟩
  rw [radialVariable, ite_eq_right positive.ne']
  exact mul_pos (Real.sqrt_pos.mpr positive) (Real.sinh_pos_iff.mpr (abs_pos.mpr hne))

private theorem closed_ray_family (value : ℝ × RayLabel → Vec 6) (regular : Continuous value) :
    IsClosed {point : Point 6 | ∃ branch : RayLabel, point.2 = value (point.1, branch)} := by
  let : CompactSpace FoldedBindingDisk.Rotation := Function.Surjective.compactSpace
    (f := fun element : PhysicalPolarTestAverage.Group 0 => element.1) continuous_fst
    (fun rotation => ⟨(rotation, 1), rfl⟩)
  let : CompactSpace ↥SharpContinuation.labels := isCompact_iff_compactSpace.mp isCompact_Icc
  let relation : Set (Point 6 × RayLabel) :=
    {pair | pair.1.2 = value (pair.1.1, pair.2)}
  have closed : IsClosed relation := isClosed_eq (continuous_snd.comp continuous_fst)
    (regular.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  have proj : Prod.fst '' relation =
      {point : Point 6 | ∃ branch : RayLabel, point.2 = value (point.1, branch)} := by
    ext point
    constructor
    · rintro ⟨⟨point, branch⟩, member, rfl⟩
      exact ⟨branch, member⟩
    · rintro ⟨branch, eqn⟩
      exact ⟨(point, branch), eqn, rfl⟩
  rw [← proj]
  exact isClosedMap_fst_of_compactSpace relation closed

theorem folded_doubled_ray_sample_closure : Cartan.Spec.folded_doubled_ray_sample_closure := by
  intro param positive sectionMap ray forward chart height lift values liftCont bound
  let amplitude (site : ℝ × RayLabel) := lift (site.1, labelDirection site.2)
  let value (site : ℝ × RayLabel) := ray (site.1, labelDirection site.2, amplitude site)
  have dirCont : Continuous (fun site : ℝ × RayLabel => labelDirection site.2) :=
    labelDirection_continuous.comp continuous_snd
  have ampCont : Continuous amplitude := liftCont.comp_continuous (continuous_fst.prodMk dirCont)
    (fun site => labelDirection_ne_zero chart site.2)
  have valueCont : Continuous value := forward.smooth.continuousOn.comp_continuous
    (continuous_fst.prodMk (dirCont.prodMk ampCont)) (fun site => labelDirection_ne_zero chart site.2)
  have ampRead (time logq : ℝ) (branch : RayLabel) (clock : |time| = stripTime param (Real.exp logq)) :
      amplitude (time, branch) = height logq branch.2 := by
    simpa only [amplitude, labelDirection, one_smul] using
      values.regular logq branch.2 branch.2.property branch.1 time clock 1 zero_lt_one
  have gap : (1 / 2 ^ 23 : ℝ) < 1 / 2 ^ 22 := by norm_num
  have width (time : ℝ) (branch : RayLabel) : |amplitude (time, branch)| < 1 / 2 ^ 22 := by
    apply lt_of_le_of_lt _ gap
    apply (dense_compl_singleton (0 : ℝ)).induction (P := fun time => |amplitude (time, branch)| ≤ 1 / 2 ^ 23) _ _ time
    · intro other nonzero
      obtain ⟨logq, clock⟩ := exists_sample_clock positive nonzero
      rw [ampRead other logq branch clock]
      exact bound logq branch.2 branch.2.property
    · exact isClosed_le (ampCont.comp (continuous_id.prodMk continuous_const)).abs continuous_const
  have rayRead (time logq : ℝ) (branch : RayLabel) (clock : |time| = stripTime param (Real.exp logq)) :
      value (time, branch) = FoldedSharpLevelCoordinates.orbitRay sectionMap branch.1 logq branch.2
        (height logq branch.2) := by
    change ray (time, labelDirection branch, amplitude (time, branch)) = _
    rw [ampRead time logq branch clock]
    exact forward.regular logq branch.2 branch.2.property branch.1 time clock _
      ((bound logq branch.2 branch.2.property).trans_lt gap)
  have limits (time : ℝ) (branch : RayLabel) :
      (time, value (time, branch)) ∈ closure (samples param sectionMap height) := by
    apply (dense_compl_singleton (0 : ℝ)).induction
      (P := fun time => (time, value (time, branch)) ∈ closure (samples param sectionMap height)) _ _ time
    · intro other nonzero
      obtain ⟨logq, clock⟩ := exists_sample_clock positive nonzero
      exact subset_closure ⟨logq, branch.2.val, branch.1, branch.2.property, clock, rayRead other logq branch clock⟩
    · exact isClosed_closure.preimage (continuous_id.prodMk (valueCont.comp (continuous_id.prodMk continuous_const)))
  apply Subset.antisymm
  · rintro point ⟨inside, unit, level⟩
    obtain ⟨label, valid, rotation, angle, band, eqn⟩ := chart.covers point inside unit
    let branch : RayLabel := (rotation, ⟨label, valid⟩)
    obtain ⟨_, _, dist, foot⟩ := chart.reads point.1 label valid rotation angle band
    have pointEq : (point.1, ray (point.1, sourceDirection rotation label, angle)) = point :=
      Prod.ext rfl eqn.symm
    rw [pointEq] at dist foot
    have angleEq : angle = amplitude (point.1, branch) := dist.symm.trans (level.trans (congrArg lift foot))
    have result := limits point.1 branch
    change (point.1, ray (point.1, sourceDirection rotation label, amplitude (point.1, branch))) ∈ _ at result
    rwa [← angleEq, pointEq] at result
  · have subs : samples param sectionMap height ⊆
        {point : Point 6 | ∃ branch : RayLabel, point.2 = value (point.1, branch)} := by
      rintro point ⟨logq, label, rotation, valid, clock, eqn⟩
      let branch : RayLabel := (rotation, ⟨label, valid⟩)
      exact ⟨branch, eqn.trans (rayRead point.1 logq branch clock).symm⟩
    intro point member
    obtain ⟨branch, eqn⟩ := closure_minimal subs (closed_ray_family value valueCont) member
    obtain ⟨inside, unit, dist, foot⟩ := chart.reads point.1 branch.2 branch.2.property branch.1
      (amplitude (point.1, branch)) (width point.1 branch)
    have pointEq : (point.1, ray (point.1, sourceDirection branch.1 branch.2, amplitude (point.1, branch))) = point :=
      Prod.ext rfl eqn.symm
    rw [pointEq] at inside unit dist foot
    exact ⟨inside, unit, by rw [dist, foot]; rfl⟩

end Cartan.Proof
