import Cartan.Lib.FoldedOuterRaySamples
import Cartan.Lib.FoldedOuterRoundDistance
import Cartan.Lib.FoldedOuterHeightLift
import Cartan.Proof.folded_doubled_forward_orbit_rays
import Cartan.Proof.folded_doubled_inverse_ray_coordinates
import Cartan.Proof.round_normal_graph_tube_and_operator

noncomputable section

open Set Filter Function Topology Asymptotics
open scoped ContDiff

namespace Cartan.FoldedOuterAngularTransversality

open AngularCylinder Folded SharpContinuation FoldedCenterPreparation FoldedDoubledRayAtlas
  FoldedLiftedGraphSamples FoldedPhysicalRayReadout FoldedOuterRaySamples FoldedOuterRoundDistance Cylinder

theorem derivative_ne_zero_of_control {field : ℝ → ℝ} {center constant : ℝ}
    (smooth : DifferentiableAt ℝ field center) (zero : field center = 0)
    (control : ∀ᶠ value in 𝓝 center, |value - center| ≤ constant * |field value|) :
    deriv field center ≠ 0 := by
  intro vanish
  have small := (vanish ▸ smooth.hasDerivAt).isLittleO
  simp only [zero, sub_zero, smul_zero] at small
  have bound : (fun value => value - center) =O[𝓝 center] field := by
    exact isBigO_iff.mpr ⟨constant, by simpa only [Real.norm_eq_abs] using control⟩
  have bad : HasDerivAt id (0 : ℝ) center := by
    apply HasDerivAt.of_isLittleO
    simpa only [id_eq, smul_zero, sub_zero] using bound.trans_isLittleO small
  exact zero_ne_one (bad.unique (hasDerivAt_id _))

variable {dim : ℕ} {moving : MovingData} {rows : BandRows} {height : Field ℝ}
  {ray : RayMap} {base : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {width : ℝ} {lift : Point 5 → ℝ}

def equation (reader : Reader base normal width) (axis : Vec dim) (ray : RayMap) : Point 5 × ℝ → ℝ :=
  reader.distance ∘ placement axis ray

theorem vertical (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (buffer : SectionBuffer (roundSection moving rows))
    (forward : Forward (parameter dim) (roundSection moving rows) ray) (coords : Coordinates ray)
    (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (values : HeightValues (parameter dim) height lift) (lip : LocallyLipschitzOn puncturedBase lift)
    (surface : FoldedGateNormalChart.SignedHypersurface dim base normal)
    (reader : Reader base normal width) (widthPos : 0 < width) {axis : Vec dim} (unit : ‖axis‖ = 1)
    {point : Point 5} (nonzero : point.2 ≠ 0) :
    deriv (fun amount => equation reader axis ray (point, amount)) (lift point) ≠ 0 := by
  let center := lift point
  let line := fun amount => placement axis ray (point, amount)
  let focus := line center
  have inside : focus ∈ Round.inSpace base :=
    placement_in_base positive tube buffer forward coords present values lip unit point.1 nonzero
  obtain ⟨domain, footEq, zero⟩ := reader.at_base widthPos inside
  have lineS : ContDiffAt ℝ ∞ line center :=
    (placement_smooth axis forward nonzero center).comp center (contDiffAt_const.prodMk contDiffAt_id)
  let read := readout dim coords lift
  have dirUnit : ‖direction point.2‖ = 1 := NormedSpace.norm_normalize nonzero
  have even (amount : ℝ) : ray (|point.1|, direction point.2, amount) = ray (point.1, direction point.2, amount) := by
    rcases abs_choice point.1 with eq | eq
    · rw [eq]
    · rw [eq, forward.even]
  have projected (amount : ℝ) : projection dim (line amount) =
      (|point.1|, ray (|point.1|, direction point.2, amount)) := by
    change projection dim (location point.1 _ axis) = _
    rw [projection_location unit, even]
  obtain ⟨bound, liftEq⟩ := height_data positive present.jet values lip point.1 nonzero
  have band : |center| < 1 / 2 ^ 22 := bound.trans_lt (by norm_num)
  have clockInside : (raw dim focus).1 < 1 := by
    dsimp only [focus, line, placement]
    rw [raw_location unit]
    exact Real.abs_tanh_lt_one _
  have readerInside : projection dim focus ∈ coords.tube := by
    rw [show focus = line center from rfl, projected]
    exact (unit_reads coords dirUnit |point.1| center band).1
  obtain ⟨constant, patch, near, lipRead⟩ := readout_lipschitz coords lip clockInside readerInside
  have cont := lineS.continuousAt
  have footCont := (reader.smoothFoot.contDiffAt (reader.opened.mem_nhds domain)).continuousAt.comp (f := line) cont
  have footLimit : Tendsto (reader.foot ∘ line) (𝓝 center) (𝓝 focus) := by
    rw [← footEq]
    exact footCont.tendsto
  have nearBand : ∀ᶠ amount in 𝓝 center, |amount| < 1 / 2 ^ 22 :=
    continuous_abs.continuousAt.eventually_lt_const band
  apply derivative_ne_zero_of_control (constant := (constant : ℝ))
    (((reader.smoothDistance.contDiffAt (reader.opened.mem_nhds domain)).comp center lineS).differentiableAt (by simp)) zero
  filter_upwards [nearBand, cont.tendsto.eventually (reader.opened.mem_nhds domain),
    cont.tendsto.eventually near, footLimit.eventually (interior_mem_nhds.mpr near)] with amount small onDomain inPatch footPatch
  have footMem := reader.foot_mem onDomain
  have footZero := readout_zero positive tube buffer forward coords present values footMem
    (lipRead.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp footPatch))
  have r := unit_reads coords dirUnit |point.1| amount small
  have readEq : read (line amount) = amount - center := by
    change coords.distance (projection dim (line amount)) - lift (coords.foot (projection dim (line amount))) = _
    rw [projected, r.2.2.1, r.2.2.2, liftEq]
  have unitPlace : ‖line amount‖ = 1 := location_unit unit (unit_reads coords dirUnit point.1 amount small).2.1 _
  have distBound := lipRead.dist_le_mul (line amount) inPatch (reader.foot (line amount)) (interior_subset footPatch)
  change dist (read (line amount)) (read (reader.foot (line amount))) ≤ _ at distBound
  change read (reader.foot (line amount)) = 0 at footZero
  rw [readEq, footZero, dist_zero_right, Real.norm_eq_abs, dist_eq_norm] at distBound
  exact distBound.trans (mul_le_mul_of_nonneg_left
    (reader.chord surface.closed surface.unit onDomain unitPlace) constant.coe_nonneg)

theorem smooth_of_vertical {point : Point 5} {axis : Vec dim} {reader : Reader base normal width}
    (forward : Forward (parameter dim) (roundSection moving rows) ray) (nonzero : point.2 ≠ 0)
    (cont : ContinuousAt lift point) (domain : placement axis ray (point, lift point) ∈ reader.domain)
    (level : ∀ᶠ other in 𝓝 point, equation reader axis ray (other, lift other) = 0)
    (transverse : deriv (fun amount => equation reader axis ray (point, amount)) (lift point) ≠ 0) :
    ContDiffAt ℝ ∞ lift point := by
  let field := equation reader axis ray
  have smooth : ContDiffAt ℝ ∞ field (point, lift point) :=
    (reader.smoothDistance.contDiffAt (reader.opened.mem_nhds domain)).comp _
      (placement_smooth axis forward nonzero _)
  let partialMap := fderiv ℝ field (point, lift point) ∘L ContinuousLinearMap.inr ℝ (Point 5) ℝ
  have along : HasFDerivAt (fun value => field (point, value)) partialMap (lift point) :=
    (smooth.differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right ..)
  have invertible : partialMap.IsInvertible :=
    ⟨_, (along.differentiableAt.hasDerivAt.hasFDerivAt_equiv transverse).unique along⟩
  have hc : ContinuousAt (fun other => (other, lift other)) point := continuousAt_id.prodMk cont
  apply (smooth.contDiffAt_implicitFunction (by simp) invertible).congr_of_eventuallyEq
  filter_upwards [hc.tendsto.eventually (smooth.eventually_apply_eq_iff_implicitFunction (by simp) invertible),
    level] with other unique equal using (unique.mp (equal.trans level.self_of_nhds.symm)).symm

theorem base_chart (positive : 0 < parameter dim) (tube : BufferedTube moving (parameter dim))
    (cap : SmoothCapRows (fittedRows moving (parameter dim)) rows) (buffer : SectionBuffer (roundSection moving rows))
    (present : FoldedShortAngularCover.Presentation dim (roundSection moving rows) base height)
    (surface : FoldedGateNormalChart.SignedHypersurface dim base normal) :
    ∃ ray, Forward (parameter dim) (roundSection moving rows) ray ∧ ∃ _coords : Coordinates ray,
    ∃ lift, HeightValues (parameter dim) height lift ∧ LocallyLipschitzOn puncturedBase lift ∧
    ∃ width > (0 : ℝ), ∃ reader : Reader base normal width,
    ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ point ∈ puncturedBase,
      placement axis ray (point, lift point) ∈ Round.inSpace base ∧
      equation reader axis ray (point, lift point) = 0 ∧
      deriv (fun amount => equation reader axis ray (point, amount)) (lift point) ≠ 0 ∧
      ContDiffAt ℝ ∞ lift point := by
  obtain ⟨ray, forward⟩ := Proof.folded_doubled_forward_orbit_rays moving _ positive tube rows cap buffer
  obtain ⟨coords⟩ := Proof.folded_doubled_inverse_ray_coordinates moving _ positive tube rows cap buffer ray forward
  obtain ⟨lift, values, lip⟩ := FoldedOuterHeightLift.exists_lift positive tube cap buffer present
  obtain ⟨width, widthPos, coord, _⟩ := Proof.round_normal_graph_tube_and_operator (dim+4) (by omega)
    base normal surface.closed surface.unit
  obtain ⟨reader⟩ := of_coordinates surface.closed surface.unit coord
  refine ⟨ray, forward, coords, lift, values, lip, width, widthPos, reader, ?_⟩
  intro axis unit point nonzero
  have mem (other : Point 5) (nz : other ∈ puncturedBase) : placement axis ray (other, lift other) ∈ Round.inSpace base :=
    placement_in_base positive tube buffer forward coords present values lip unit other.1 nz
  have atPoint := reader.at_base widthPos (mem point nonzero)
  have nz := vertical positive tube buffer forward coords present values lip surface reader widthPos unit nonzero
  exact ⟨mem point nonzero, atPoint.2.2, nz, smooth_of_vertical forward nonzero (lift_cont lip nonzero) atPoint.1
    (eventually_of_mem (punctured_open.mem_nhds nonzero) fun other inside =>
      (reader.at_base widthPos (mem other inside)).2.2) nz⟩

end Cartan.FoldedOuterAngularTransversality
