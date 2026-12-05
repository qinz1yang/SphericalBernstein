import Cartan.Lib.FoldedSignedAxialSlice
import Cartan.Lib.FoldedBufferedVolumeRatio

noncomputable section

open Set Function Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.FoldedSignedParallelCoordinates

open Folded FoldedCenterPreparation FoldedRoundSectionRegularity FoldedSignedAxialSlice FoldedMeridianFrenet

abbrev Parameter := ℝ × ℝ × ℝ

def chart (points : Field (Vec 3)) (pos : Parameter) : ℝ × Vec 3 :=
  (pos.1, parallelSlice points pos.1 pos.2.1 pos.2.2)

theorem parallel_at_reparam (points : Field (Vec 3)) (param : ℝ → ℝ) (axis : ℝ) :
    parallelSlice (fun arg => points (param arg)) axis = parallelSlice points (param axis) := by
  funext label height
  simp [parallelSlice, sliceNormal, derivAxis]

theorem parallel_at_square (data : MovingData) (rows : BandRows) (axis : ℝ) :
    parallelSlice (signedAngular data rows) axis = parallelSlice (sliceAtSquare (roundSection data rows)) (axis ^ 2) :=
  parallel_at_reparam _ (fun arg => arg ^ 2) axis

theorem angular_unit {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) : ‖signedAngular data rows axis label‖ = 1 := by
  rw [angular_eq_direction tube rows cap buffer bound]
  exact norm_smul_inv_norm (𝕜 := ℝ) (nonaxial_ne_zero (signedFoot_unit tube rows axis label)
    (by rwa [signedFoot_axial tube rows cap buffer bound]))

theorem chart_injOn {sectionMap : Field (Vec 4)} (buffer : SectionBuffer sectionMap) :
    InjOn (chart (fun axis => sliceAtSquare sectionMap (axis ^ 2))) {pos : Parameter | pos.1 ^ 2 < 1 ∧ pos.2 ∈ FoldedSquareTube.rectangle} := by
  rintro ⟨axis, label, height⟩ ⟨bound, first⟩ ⟨other, next, amount⟩ ⟨_, second⟩ equal
  have same : axis = other := congrArg Prod.fst equal
  subst other
  have eq : parallelSlice (fun arg => sliceAtSquare sectionMap (arg ^ 2)) axis label height =
      parallelSlice (fun arg => sliceAtSquare sectionMap (arg ^ 2)) axis next amount :=
    congrArg Prod.snd equal
  rw [parallel_at_reparam] at eq
  have back := buffer.injective (axis ^ 2) ⟨sq_nonneg _, bound⟩ (x₁ := (label, height)) (x₂ := (next, amount)) first second eq
  exact congrArg (Prod.mk axis) back

theorem stretch_signed {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) {label height : ℝ} (inLabel : label ∈ FoldedSquareTube.labels)
    (inHeight : |height| ≤ 1 / 2 ^ 18) :
    deriv (fun arg => parallelSlice (signedAngular data rows) axis arg height) label ≠ 0 := by
  rw [parallel_at_square]
  obtain ⟨lower, positive, estimates⟩ := buffer.stretches
  exact norm_pos_iff.mp (positive.trans_le (estimates _ ⟨sq_nonneg _, bound⟩ label inLabel height inHeight).1)

theorem speed_signed {data : MovingData} {rows : BandRows} (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) {label : ℝ} (inLabel : label ∈ FoldedSquareTube.labels) :
    deriv (signedAngular data rows axis) label ≠ 0 := by
  simpa [parallelSlice] using stretch_signed buffer bound inLabel (height := 0) (by norm_num)

theorem normal_joint {points : Field (Vec 3)} {axis label : ℝ} (smooth : ContDiffAt ℝ ∞ (uncurry points) (axis, label))
    (nonzero : crossVec (points axis label) (deriv (points axis) label) ≠ 0) :
    ContDiffAt ℝ ∞ (uncurry (sliceNormal points)) (axis, label) :=
  direction_smooth (cross_smooth smooth (partial_smooth smooth 1)) nonzero

theorem chart_smooth {points : Field (Vec 3)} (axis label height : ℝ) (smooth : ContDiffAt ℝ ∞ (uncurry points) (axis, label))
    (nonzero : crossVec (points axis label) (deriv (points axis) label) ≠ 0) :
    ContDiffAt ℝ ∞ (chart points) (axis, label, height) := by
  let proj := fun arg : Parameter => (arg.1, arg.2.1)
  have hs : ContDiffAt ℝ ∞ proj (axis, label, height) := contDiffAt_fst.prodMk (contDiffAt_fst.comp _ contDiffAt_snd)
  have time : ContDiffAt ℝ ∞ (fun arg : Parameter => arg.2.2) (axis, label, height) := contDiffAt_snd.comp _ contDiffAt_snd
  have value := smooth.comp (f := proj) (axis, label, height) hs
  have norm := (normal_joint smooth nonzero).comp (f := proj) (axis, label, height) hs
  exact contDiffAt_fst.prodMk ((time.cos.smul value).add (time.sin.smul norm))

private theorem linear_pair {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    (lin : (ℝ × ℝ) →L[ℝ] Target) (first second : ℝ) :
    lin (first, second) = first • lin (1, 0) + second • lin (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  simp

theorem slice_chart_injective {curve : ℝ → Vec 3} {label height : ℝ} (smooth : ContDiffAt ℝ ∞ curve label)
    (unitCurve : ∀ᶠ pos in 𝓝 label, ‖curve pos‖ = 1) (speed : deriv curve label ≠ 0)
    (parallelSpeed : deriv (fun arg => Real.cos height • curve arg + Real.sin height • normal curve arg) label ≠ 0) :
    let pair := fun p : ℝ × ℝ => Real.cos p.2 • curve p.1 + Real.sin p.2 • normal curve p.1
    Injective (fderiv ℝ pair (label, height)) := by
  let pair := fun p : ℝ × ℝ => Real.cos p.2 • curve p.1 + Real.sin p.2 • normal curve p.1
  let lin := fderiv ℝ pair (label, height)
  let first := lin (1, 0)
  let second := lin (0, 1)
  have perp := perp_unit_of_germ (smooth.differentiableAt (by simp)) unitCurve
  have cn := cross_ne_zero unitCurve.self_of_nhds perp speed
  have ns := normal_smooth smooth cn
  have vc := smooth.comp (f := Prod.fst) (label, height) contDiffAt_fst
  have vn := ns.comp (f := Prod.fst) (label, height) contDiffAt_fst
  have ps : ContDiffAt ℝ ∞ pair (label, height) :=
    (contDiffAt_snd.cos.smul vc).add (contDiffAt_snd.sin.smul vn)
  have ds := ps.differentiableAt (by simp)
  have fl := (ds.hasFDerivAt.comp label (hasFDerivAt_prodMk_left (𝕜 := ℝ) label height)).hasDerivAt.deriv
  have firstEq : deriv (fun arg => Real.cos height • curve arg + Real.sin height • normal curve arg) label = first := fl
  have secondEq : second = (-Real.sin height) • curve label + Real.cos height • normal curve label := by
    have h := (ds.hasFDerivAt.comp height (hasFDerivAt_prodMk_right (𝕜 := ℝ) label height)).hasDerivAt
    exact h.unique (((Real.hasDerivAt_cos height).smul_const (curve label)).add
      ((Real.hasDerivAt_sin height).smul_const (normal curve label)))
  have pn : ⟪curve label, normal curve label⟫_ℝ = 0 := by
    rw [normal, direction, real_inner_smul_right, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial]
    simp [crossVec]
  have tn : ⟪deriv curve label, normal curve label⟫_ℝ = 0 := by
    rw [normal, direction, real_inner_smul_right, real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    simp [crossVec]
  have nunit : ‖normal curve label‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) cn
  have unit2 : ‖second‖ ^ 2 = 1 := by
    rw [secondEq, norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, pn, norm_smul, norm_smul,
      unitCurve.self_of_nhds, nunit]
    simp [Real.norm_eq_abs, sq_abs]
  have orth : ⟪first, second⟫_ℝ = 0 := by
    rw [← firstEq, FoldedBufferedVolumeRatio.parallel_deriv height smooth unitCurve speed, secondEq,
      real_inner_smul_left, inner_add_right, real_inner_smul_right, real_inner_smul_right, tn,
      real_inner_comm (curve label) (deriv curve label), perp]
    ring
  have firstNe : first ≠ 0 := firstEq ▸ parallelSpeed
  change Injective lin
  apply (injective_iff_map_eq_zero lin).mpr
  rintro ⟨left, right⟩ vanishes
  rw [linear_pair] at vanishes
  change left • first + right • second = 0 at vanishes
  have h := congrArg (fun vec : Vec 3 => ⟪vec, second⟫_ℝ) vanishes
  change ⟪left • first + right • second, second⟫_ℝ = ⟪(0 : Vec 3), second⟫_ℝ at h
  simp only [inner_add_left, real_inner_smul_left, orth, real_inner_self_eq_norm_sq, unit2, inner_zero_left,
    mul_zero, mul_one, zero_add] at h
  subst right
  simp only [zero_smul, add_zero, smul_eq_zero] at vanishes
  exact Prod.ext (vanishes.resolve_right firstNe) rfl

theorem chart_injective_derivative {points : Field (Vec 3)} (axis label height : ℝ)
    (smooth : ContDiffAt ℝ ∞ (uncurry points) (axis, label)) (unitCurve : ∀ᶠ pos in 𝓝 label, ‖points axis pos‖ = 1)
    (speed : deriv (points axis) label ≠ 0) (parallelSpeed : deriv (fun arg => parallelSlice points axis arg height) label ≠ 0) :
    Injective (fderiv ℝ (chart points) (axis, label, height)) := by
  have sliceSmooth := smooth.comp (f := fun arg : ℝ => (axis, arg)) label (contDiffAt_const.prodMk contDiffAt_id)
  have cn := cross_ne_zero unitCurve.self_of_nhds (perp_unit_of_germ (sliceSmooth.differentiableAt (by simp)) unitCurve) speed
  have ds := ((chart_smooth axis label height smooth cn).differentiableAt (by simp)).hasFDerivAt
  let lin := fderiv ℝ (chart points) (axis, label, height)
  change Injective lin
  apply (injective_iff_map_eq_zero lin).mpr
  rintro ⟨ax, pair⟩ vanish
  have front : (ContinuousLinearMap.fst ℝ ℝ (Vec 3)).comp lin = ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) :=
    ds.fst.unique hasFDerivAt_fst
  have eq : (lin (ax, pair)).1 = ax := congrArg (fun derivation : Parameter →L[ℝ] ℝ => derivation (ax, pair)) front
  rw [vanish] at eq
  change 0 = ax at eq
  subst ax
  have ht := ds.snd.comp (label, height) (hasFDerivAt_prodMk_right (𝕜 := ℝ) axis (label, height))
  let angular := fun p : ℝ × ℝ => parallelSlice points axis p.1 p.2
  have inj : Injective (fderiv ℝ angular (label, height)) := slice_chart_injective (curve := points axis)
    (height := height) sliceSmooth unitCurve speed parallelSpeed
  have image : fderiv ℝ angular (label, height) pair = (lin (0, pair)).2 :=
    congrArg (fun derivation : (ℝ × ℝ) →L[ℝ] Vec 3 => derivation pair) ht.fderiv
  rw [vanish] at image
  exact Prod.ext rfl (inj ((show fderiv ℝ angular (label, height) pair = 0 from image).trans (map_zero _).symm))

end Cartan.FoldedSignedParallelCoordinates
