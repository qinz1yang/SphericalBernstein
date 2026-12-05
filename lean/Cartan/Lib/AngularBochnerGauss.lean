import Cartan.Lib.AngularBochnerEnergyVariation

noncomputable section

open Filter
open scoped ContDiff Topology

namespace Cartan.AngularCylinder.Bochner

local notation "D" => fderiv ℝ
variable {size : ℕ} {graph : LevelGraph size} {point : Point size}

theorem direction_pair_bend (reg : Regular graph point) {vec : Point size} (hv : Tangent graph point vec)
    (left right : Point size) : pairing (D (direction graph) point vec) (bend graph point left right) =
    pairing (bend graph point vec (direction graph point)) (bend graph point left right) := by
  rw [direction_deriv_split reg hv, dot_add_left, dot_comm (extend graph _ point) (bend _ _ _ _),
    (reg.extension _).bend_orth, zero_add]

theorem hessian_square (reg : Regular graph point) {vec : Point size} (hv : Tangent graph point vec) :
    pairing (D (direction graph) point (D (direction graph) point vec)) vec =
      length (extend graph (D (direction graph) point vec) point) ^ 2 +
      pairing (D (direction graph) point (bend graph point (direction graph point) vec)) vec := by
  let component := extend graph (D (direction graph) point vec) point
  have ht : Tangent graph point component := reg.extension _
  have hh : pairing (D (direction graph) point component) vec = length component ^ 2 := by
    rw [surface_hessian_symm reg reg.distance_smooth ht hv, length_sq]
    exact (ht.pair_proj _).symm
  have eq := congrArg (fun velocity => pairing (D (direction graph) point velocity) vec) (direction_deriv_split reg hv)
  dsimp only [component] at hh
  simpa only [map_add, dot_add_left, bend_symm reg hv reg.direction_tangent, hh] using eq

theorem bochner_entry (reg : Regular graph point) (scale : ℝ) {vec : Point size} (hv : Tangent graph point vec) :
    D (entry graph (direction graph) vec) point (direction graph point) +
      (shape graph point (direction graph point) (direction graph point) * shape graph point vec vec -
        shape graph point (direction graph point) vec ^ 2) +
      (scale ^ 2 * graph.distance point) * pairing (D (direction graph) point vec) vec +
      scale ^ 2 * pairing (direction graph point) vec ^ 2 ≤
      pairing (D (graph.surfaceGrad (graph.slopeEnergy scale)) point vec) vec := by
  have hE := reg.surface_diff (smoothEnergy reg.mem reg.pos scale)
  have hforce := (energyForce_smooth reg scale).differentiableAt (by simp)
  have ev := derivative_projected_pair (projected := graph.surfaceGrad (graph.slopeEnergy scale)) reg hv (reg.extension _) hE hforce (by
    filter_upwards [reg.near] with pos near mem using energy_pair (near mem) scale ((near mem).extension vec))
  have orth := (dot_comm (direction graph point) (bend graph point vec vec)).trans (reg.direction_tangent.bend_orth vec vec)
  have comm := (reg.direction_smooth.isSymmSndFDerivAt (by simp)).eq vec (direction graph point)
  have hdiff : D graph.distance point vec = pairing (direction graph point) vec :=
    (hv.surface_apply (reg.distance_smooth.differentiableAt (by simp))).symm
  rw [ev, energy_force_deriv reg, entry_deriv reg reg.direction_smooth, hv.fixed, hv.extend_deriv reg, energyForce]
  simp only [dot_add_left, dot_smul_left, orth, mul_zero, add_zero, hdiff, hessian_square reg hv, comm,
    direction_pair_bend reg hv, direction_pair_bend reg reg.direction_tangent]
  nlinarith only [sq_nonneg (length (extend graph (D (direction graph) point vec) point)),
    bend_curvature_lower reg reg.direction_tangent hv]

theorem divergence_lower (reg : Regular graph point) (scale : ℝ) :
    D (divergence graph (direction graph)) point (direction graph point) +
      shape graph point (direction graph point) (direction graph point) *
        (∑ index, shape graph point (frame graph point index) (frame graph point index)) -
      length (normalVariation graph.defining point (direction graph point)) ^ 2 +
      (scale ^ 2 * graph.distance point) * divergence graph (direction graph) point +
      scale ^ 2 * length (direction graph point) ^ 2 ≤ divergence graph (graph.surfaceGrad (graph.slopeEnergy scale)) point := by
  have est := Finset.sum_le_sum (s := (Finset.univ : Finset (Option (Fin size))))
    (fun index _ => bochner_entry reg scale (reg.extension (cylinderBasis index)))
  have hs (index : Option (Fin size)) : shape graph point (direction graph point) (frame graph point index) =
      pairing (normalVariation graph.defining point (direction graph point)) (frame graph point index) :=
    (pairing_tangent (reg.extension _).cyl).symm
  change (∑ index, (D (entry graph (direction graph) (frame graph point index)) point (direction graph point) +
    (shape graph point (direction graph point) (direction graph point) * shape graph point (frame graph point index) (frame graph point index) -
    shape graph point (direction graph point) (frame graph point index) ^ 2) +
    (scale ^ 2 * graph.distance point) * entry graph (direction graph) (cylinderBasis index) point +
    scale ^ 2 * (pairing (direction graph point) (frame graph point index)) ^ 2)) ≤ _ at est
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs,
    frame_sum_dot_sq reg (reg.variation_tangent _), frame_sum_dot_sq reg reg.direction_tangent,
    ← divergence_deriv reg reg.direction_smooth] at est
  change _ ≤ divergence graph (graph.surfaceGrad (graph.slopeEnergy scale)) point at est
  unfold divergence at *
  linarith only [est]

end Cartan.AngularCylinder.Bochner
