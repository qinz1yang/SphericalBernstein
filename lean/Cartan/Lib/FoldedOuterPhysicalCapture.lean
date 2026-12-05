import Cartan.Lib.FoldedOuterMeridianRoots
import Cartan.Proof.folded_doubled_ray_sample_closure

noncomputable section

open Set Metric Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedOuterPhysicalCapture

open Folded SharpContinuation FoldedCenterPreparation AngularCylinder FoldedDoubledRayAtlas
  FoldedPhysicalRayReadout FoldedLiftedGraphSamples FoldedOuterRaySamples Cylinder

def radius {dim : ℕ} (point : Sphere (dim + 5)) := ‖Round.nonaxial dim point.val‖

theorem raw_eq {dim : ℕ} (point : Vec (dim + 6)) :
    raw dim point = (‖axialPart dim point‖, Round.nonaxial dim point) := by
  let front := axialPart dim point
  let back := Round.nonaxial dim point
  calc
    raw dim point = raw dim (Round.join front back) := congrArg _ (join_axialPart_nonaxial' point).symm
    _ = (‖front‖, back) := by
      change (‖((split dim 6) (Round.join front back)).fst‖, ((split dim 6) (Round.join front back)).snd) = _
      rw [Polar.split_join_blocks]; rfl

theorem radius_cont {dim : ℕ} : Continuous (@radius dim) := by
  have same : Round.nonaxial dim = fun point => (AxialMeridianStretch.blocks dim 6 point).2 :=
    funext fun point => (congrArg Prod.snd (raw_eq point)).symm
  exact ((continuous_snd.comp (AxialMeridianStretch.blocks dim 6).continuous).norm.comp continuous_subtype_val).congr
    fun point => congrArg norm (congrFun same point.val).symm

theorem blocks_unit {dim : ℕ} (point : Sphere (dim + 5)) :
    ‖axialPart dim point.val‖ ^ 2 + radius point ^ 2 = 1 := by
  rw [radius, ← norm_join_sq', join_axialPart_nonaxial', mem_sphere_zero_iff_norm.mp point.property, one_pow]

theorem interior_clock {dim : ℕ} {point : Sphere (dim + 5)} (positive : 0 < radius point) : (raw dim point.val).1 < 1 := by
  rw [raw_eq]
  have hz := blocks_unit point
  nlinarith [sq_pos_of_pos positive, norm_nonneg (axialPart dim point.val)]

theorem representation {dim : ℕ} (fixed : Vec dim) (unitFixed : ‖fixed‖ = 1) (point : Sphere (dim + 5))
    (positive : 0 < radius point) :
    let projected := projection dim point.val
    0 ≤ projected.1 ∧ ‖projected.2‖ = 1 ∧ warp projected.1 = radius point ∧
      ∃ axis : Vec dim, ‖axis‖ = 1 ∧ location projected.1 projected.2 axis = point.val := by
  let front := axialPart dim point.val
  let back := Round.nonaxial dim point.val
  let time := Real.artanh ‖front‖
  have upper := interior_clock positive
  rw [raw_eq] at upper
  have valid : ‖front‖ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg front], upper⟩
  have hz := blocks_unit point
  have scale : Real.cosh time = (radius point)⁻¹ := by
    rw [Real.cosh_artanh valid, show 1 - ‖front‖ ^ 2 = radius point ^ 2 by linarith,
      Real.sqrt_sq positive.le, one_div]
  let axis := if front = 0 then fixed else direction front
  have ua : ‖axis‖ = 1 := by
    by_cases zero : front = 0
    · simpa [axis, zero] using unitFixed
    · simp [axis, zero, direction, norm_smul, norm_ne_zero_iff.mpr zero]
  have frontEq : Real.tanh time • axis = front := by
    rw [Real.tanh_artanh valid]; by_cases zero : front = 0
    · simp [zero]
    · simp [axis, zero, direction, smul_smul, norm_ne_zero_iff.mpr zero]
  have projEq : projection dim point.val = (time, Real.cosh time • back) := by
    rw [projection, comp_apply, raw_eq]; rfl
  dsimp only
  rw [projEq]
  refine ⟨Real.artanh_nonneg (norm_nonneg _), ?_, by simp [warp, scale], axis, ua, ?_⟩
  · change ‖Real.cosh time • back‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos _), scale]
    exact inv_mul_cancel₀ positive.ne'
  · change Round.join (Real.tanh time • axis) ((Real.cosh time)⁻¹ • Real.cosh time • back) = _
    rw [frontEq, smul_smul, inv_mul_cancel₀ (Real.cosh_pos _).ne', one_smul]
    exact join_axialPart_nonaxial' _

variable {dim : ℕ} {moving : MovingData} {rows : BandRows} {base : Set (Sphere (dim + 5))}
  {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Field ℝ} {ray : RayMap} {lift : Point 5 → ℝ}

theorem base_level (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows))
    (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (forward : Forward (parameter dim) (roundSection moving rows) ray) (coords : Coordinates ray)
    (values : HeightValues (parameter dim) height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    {point : Sphere (dim + 5)} (member : point ∈ base) (away : 0 < radius point) :
    projection dim point.val ∈ coords.tube ∧ readout dim coords lift point.val = 0 := by
  have clEq := Proof.folded_doubled_ray_sample_closure (parameter dim) positive _ ray forward coords
    height lift values lip.continuousOn present.jet.1
  rw [← present.image] at member
  have often := mem_closure_iff_frequently.mp member
  have projected : projection dim point.val ∈ closure (samples (parameter dim) (roundSection moving rows) height) := by
    apply mem_closure_of_frequently_of_tendsto (f := fun target : Sphere (dim+5) => projection dim target.val) _
      ((projection_lipschitz (interior_clock away)).continuousAt.tendsto.comp continuous_subtype_val.continuousAt.tendsto)
    refine often.mono ?_
    intro target inside
    obtain ⟨logq, label, valid, rotation, axis, unit, placed⟩ := (sample_iff positive tube buffer _).1 inside
    have pos := BindingLevelPhysicalSamples.strip_positive positive logq
    rw [placed, projection_location unit, abs_of_pos pos]
    exact ⟨logq, label, rotation, valid, abs_of_pos pos, rfl⟩
  rw [← clEq] at projected
  exact ⟨projected.1, sub_eq_zero.mpr projected.2.2⟩

theorem capture (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows))
    (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (surface : FoldedGateNormalChart.SignedHypersurface dim base normal)
    (forward : Forward (parameter dim) (roundSection moving rows) ray) (coords : Coordinates ray)
    (values : HeightValues (parameter dim) height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    {cut width : ℝ} (cutPos : 0 < cut) (widthPos : 0 < width) :
    ∃ radiusJet > (0 : ℝ), ∀ offset : Vec (dim + 6) → ℝ,
      FoldedGateNormalChart.SmallJet dim base 2 radiusJet offset → ∀ point ∈ Round.graph base normal offset,
      cut < radius point → projection dim point.val ∈ coords.tube ∧ |readout dim coords lift point.val| < width := by
  let good : Set (Sphere (dim + 5)) := {point | radius point < cut ∨
    projection dim point.val ∈ coords.tube ∧ |readout dim coords lift point.val| < width}
  have neighborhood (point : Sphere (dim + 5)) (member : point ∈ base) : good ∈ 𝓝 point := by
    by_cases low : radius point < cut
    · exact (radius_cont.continuousAt.eventually_lt_const low).mono fun _ h => Or.inl h
    have away := cutPos.trans_le (le_of_not_gt low)
    obtain ⟨inTube, zero⟩ := base_level positive tube buffer present forward coords values lip member away
    have projC := (projection_lipschitz (interior_clock away)).continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt (x := point)).tendsto
    have readC := (readout_lipschitz coords lip (interior_clock away) inTube).continuousAt.comp (f := Subtype.val)
      (continuous_subtype_val.continuousAt (x := point))
    have bound : |readout dim coords lift point.val| < width := by simpa only [zero, abs_zero] using widthPos
    filter_upwards [projC.eventually (coords.tube_open.mem_nhds inTube), readC.abs.eventually_lt_const bound]
      with other prod near using Or.inr ⟨prod, near⟩
  obtain ⟨delta, deltaPos, thick⟩ := surface.closed.2.1.exists_thickening_subset_open isOpen_interior
    (fun point member => mem_interior_iff_mem_nhds.mpr (neighborhood point member))
  refine ⟨delta, deltaPos, ?_⟩
  intro offset short point onImage big
  obtain ⟨original, mem, equal⟩ := onImage
  have small := (FoldedOuterMeridianRoots.short_jet short mem).1
  obtain ⟨up, un, orth⟩ := FoldedOuterRoundDistance.normal_data surface.closed surface.unit mem
  obtain ⟨foot, inside, rfl⟩ := mem
  have near : dist point foot < delta := by
    change dist point.val foot.val < delta
    rw [dist_eq_norm, ← equal]
    exact (NormalTube.dist_normalPoint_le up un orth _).trans_lt small
  have goodAt : point ∈ good := interior_subset (thick (Metric.mem_thickening_iff.mpr ⟨foot, inside, near⟩))
  exact goodAt.resolve_left (not_lt.mpr big.le)

end Cartan.FoldedOuterPhysicalCapture
