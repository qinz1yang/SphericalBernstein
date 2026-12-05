import Cartan.Lib.FiniteRegularitySecantInterior
import Cartan.Lib.PhysicalSecantPatchData
import Cartan.Lib.PhysicalDistanceAtlasLimit
import Cartan.Lib.SchauderJetFamilyBounds
import Cartan.Proof.physical_schauder_finite_graph_atlas
import Cartan.Proof.schauder_atlas_first_jet_restriction
import Cartan.Spec.physical_schauder_chart_euler_equation
import Cartan.Spec.cartan_physical_distance_slope_representatives

noncomputable section

open Set
open scoped BigOperators ContDiff

namespace Cartan.PhysicalDistanceSecantClosedness

open PhysicalDistanceHomotopy PhysicalSchauderAtlas PhysicalDistanceAtlasLimit PhysicalDistanceSchauder EllipticRegularity

theorem decrease_exponent {dim order : ℕ} {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {domain : Set (Vec dim)} {field : Vec dim → Target} {exponent bound : ℝ}
    (jets : HolderJetBound domain order exponent bound field) (positive : 0 < exponent) (nonnegative : 0 ≤ bound) :
    HolderJetBound domain order (exponent / 2) (2 * bound) field := by
  have leDouble : bound ≤ 2*bound := by linarith
  refine ⟨jets.regular, fun order h point hp => (jets.bounded order h point hp).trans leDouble, ?_⟩
  intro left hl right hr
  by_cases small : ‖left - right‖ ≤ 1
  · apply (jets.holder left hl right hr).trans
    exact mul_le_mul leDouble (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) small (half_pos positive).le (half_le_self positive.le))
      (Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  · have rough := (norm_sub_le (iteratedFDeriv ℝ order field left) (iteratedFDeriv ℝ order field right)).trans
      (add_le_add (jets.bounded order le_rfl left hl) (jets.bounded order le_rfl right hr))
    rw [← two_mul] at rough
    exact rough.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (le_of_not_ge small) (half_pos positive).le))

theorem closed_of_chart_equations (slopes : Spec.cartan_physical_distance_slope_representatives)
    (euler : Spec.physical_schauder_chart_euler_equation) : Spec.cartan_physical_distance_closed_parameter_set := by
  classical
  apply closed_parameter_set_of_chart_bounds
  intro dim center normal dimension tube bounds
  obtain ⟨atlas⟩ := Proof.physical_schauder_finite_graph_atlas dim center normal tube
  obtain ⟨exponent, bound, expPos, expLe, boundPos, first⟩ := slopes dim center normal dimension tube bounds
  obtain ⟨chartBound, chartNonneg, restrictHeight⟩ := Proof.schauder_atlas_first_jet_restriction _ _ _ atlas exponent bound expPos expLe boundPos
  let beta := exponent/2
  have betaPos : 0 < beta := half_pos expPos
  have betaLt : beta < 1 := by dsimp [beta]; linarith
  have doubleNonneg : 0 ≤ 2*chartBound := by positivity
  have constants (index : Fin atlas.count) := PhysicalSecantPatchData.patch_box tube (atlas.patch index) (2*chartBound)
  choose lower cap lowerPos capPos data using constants
  choose patchBound patchNonneg estimate using fun index : Fin atlas.count =>
    FiniteRegularitySecantInterior.second_interior (dim := dim+4) (by omega) betaPos betaLt (lowerPos index) (capPos index) doubleNonneg
  let total := ∑ index, patchBound index
  have totalNonneg : 0 ≤ total := Finset.sum_nonneg (fun index _ => patchNonneg index)
  refine ⟨atlas, beta, total, betaPos, betaLt.le, totalNonneg, ?_⟩
  rintro time ⟨height, solved, gate⟩
  obtain ⟨rep, agrees, repBound⟩ := first time height solved gate
  refine ⟨height, solved, gate, ?_⟩
  intro index
  let patch := atlas.patch index
  have inPatch (point) (hp : point ∈ ball (dim+4) 2) : patch.chart point ∈ centerSet dim center :=
    SchauderPatchRayCoordinates.chart_mem patch (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) hp)
  have strip (point) (hp : point ∈ ball (dim+4) 2) : |(height ∘ patch.chart) point| ≤ (1/320000 : ℝ) := by
    change |height (patch.chart point)| ≤ _
    linarith [gate.1 _ (inPatch point hp)]
  have chartReg : ContDiffOn ℝ 2 (height ∘ patch.chart) (ball (dim+4) 2) := solved.1.regular.comp_contDiffOn
    ((patch.regular.of_le (by decide)).mono (Metric.ball_subset_ball (by norm_num)))
  apply SchauderJetFamilyBounds.increase_bound _ (Finset.single_le_sum (f := patchBound) (fun idx _ => patchNonneg idx) (Finset.mem_univ index))
  exact estimate index _ _ _ _ (data index time) chartReg
    (decrease_exponent (restrictHeight height rep agrees repBound index) expPos chartNonneg) strip
    (euler dim center normal dimension tube bounds patch time height solved gate)

end Cartan.PhysicalDistanceSecantClosedness
