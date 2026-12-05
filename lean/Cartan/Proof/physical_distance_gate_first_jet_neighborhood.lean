import Cartan.Spec.physical_distance_gate_first_jet_neighborhood
import Cartan.Proof.cartan_physical_distance_fiber_coordinates
import Cartan.Lib.PhysicalDistanceSectionNormal
import Cartan.Lib.PhysicalDistancePrincipalJetControl
import Cartan.Lib.PhysicalDistanceUniformGauge

open Metric Set Filter Topology
open scoped ContDiff

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceMassForms PhysicalDistancePrincipalJetControl

theorem physical_distance_gate_first_jet_neighborhood : Cartan.Spec.physical_distance_gate_first_jet_neighborhood := by
  intro dim center normal dimension tube bounds height signed initial strong
  let : NeZero dim := ⟨by omega⟩
  obtain ⟨model, agree⟩ := cartan_physical_distance_fiber_coordinates dim center normal dimension tube bounds
  obtain ⟨constant, positive, control⟩ := strong.firstJetBound
  obtain ⟨_, _, extension⟩ := strong.extensionBound
  obtain ⟨bound, baseBound⟩ := (isCompact_closedBall (0 : Vec (dim + 6)) 1).exists_bound_of_continuousOn
    (signed.regular.continuous_fderiv (by decide)).continuousOn
  obtain ⟨delta, deltaPos, margin⟩ := PhysicalDistanceUniformGauge.gauge_margin (dim + 4) (bound + 1)
  have radiusPos : 0 < min delta (1 / 100000000 : ℝ) / constant := div_pos (lt_min deltaPos (by norm_num)) positive
  filter_upwards [ball_mem_nhds (0 : strong.Carrier) radiusPos] with change changeSmall
  have small : constant * ‖change‖ < min delta (1 / 100000000 : ℝ) := by
    simpa only [mul_comm] using (lt_div_iff₀ positive).mp (mem_ball_zero_iff.mp changeSmall)
  have tiny := small.trans_le (min_le_right _ _)
  have close := small.trans_le (min_le_left _ _)
  have changeSigned : SignedC2 dim center (strong.rep change) :=
    ⟨contDiffOn_univ.mp (extension change).regular, (strong.signed change).1, (strong.signed change).2⟩
  have sumSigned : SignedC2 dim center (height + strong.rep change) :=
    (signedHeights dim center).add_mem signed changeSigned
  have valueBound (point) (onCenter : point ∈ Round.inSpace (PhysicalSignedTube.surface dim center)) :
      160 * |(height + strong.rep change) point| ≤ 1 / 2000 := by
    change 160 * |height point + strong.rep change point| ≤ _
    linarith only [initial.1 point onCenter, abs_add_le (height point) (strong.rep change point),
      (control change point).1, tiny]
  refine ⟨valueBound, ?_⟩
  intro beta label member
  let point := Polar.sectionPoint dim (physicalPoint center beta label)
  have onCenter : point ∈ Round.inSpace (PhysicalSignedTube.surface dim center) :=
    (PhysicalDistanceSectionNormal.section_data tube member).1
  have unit : ‖point‖ = 1 := by
    obtain ⟨spherePoint, _, equal⟩ := onCenter
    rw [← equal]
    exact mem_sphere_zero_iff_norm.mp spherePoint.property
  let base := model.jet center height beta label
  let increment := model.jet center (strong.rep change) beta label
  let next := model.jet center (height + strong.rep change) beta label
  have addition : next = base + increment := jet_add tube member model signed.regular changeSigned.regular
  have baseSlope : ‖base.2‖ ≤ bound := (slope_norm_le tube agree member signed.regular).trans
    (baseBound point (by simpa only [mem_closedBall, dist_zero_right, unit] using le_refl (1 : ℝ)))
  have changeSlope : ‖increment.2‖ ≤ constant * ‖change‖ :=
    (slope_norm_le tube agree member changeSigned.regular).trans (control change point).2
  have nextSlope : ‖next.2‖ ≤ bound + 1 := by
    rw [addition, Prod.snd_add]
    linarith only [norm_add_le base.2 increment.2, baseSlope, changeSlope, tiny]
  have jetClose : dist next base < delta := by
    rw [addition, dist_eq_norm, add_sub_cancel_left, Prod.norm_def, max_lt_iff, Real.norm_eq_abs]
    exact ⟨((control change point).1).trans_lt close, changeSlope.trans_lt close⟩
  have baseShort : |base.1| ≤ 1 / 100000 := by
    change |height point| ≤ _
    linarith only [initial.1 point onCenter]
  have nextShort : |next.1| ≤ 1 / 100000 := by
    change |(height + strong.rep change) point| ≤ _
    linarith only [valueBound point onCenter]
  have data := agree beta label member
  have potential : fiberPotential (model.curv beta label) ≤ 4393 :=
    data.1.trans_le ((bounds.curvature beta label member).2.1.trans (by split <;> norm_num))
  have baseEq := (data.2.2.2 (⟨height, signed⟩ : SignedHeight dim center) baseShort).2
  have nextEq := (data.2.2.2 (⟨_, sumSigned⟩ : SignedHeight dim center) nextShort).2
  exact nextEq.trans_le (margin _ base next potential baseShort nextShort (by linarith only [baseSlope])
    nextSlope jetClose (baseEq.symm.trans_le (initial.2 beta label member)))

end Cartan.Proof
