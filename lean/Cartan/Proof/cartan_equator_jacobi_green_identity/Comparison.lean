import Cartan.Proof.cartan_equator_jacobi_rotation_trace
import Cartan.Lib.EquatorLatitudeCompactCharts
import Cartan.Lib.RoundNormalSetup
import Cartan.Lib.RoundSecondDerivativeRules

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Cartan.Proof.EquatorGreenComparison

open Round Polar EquatorJacobiRotationTrace

variable {dim : ℕ} {point : Vec (dim + 6)}

theorem rotationSlope_of_tangent_derivative (field : Vec (dim + 6) → ℝ)
    (member : point ∈ inSpace (equator dim)) (radial : fderiv ℝ field point point = 0)
    (vertical : fderiv ℝ field point (axis (Fin.last (dim + 5))) = 0) :
    equatorSlopeSq dim field point = ‖fderiv ℝ field point‖ ^ 2 := by
  let derivative := fderiv ℝ field point
  let gradient := (InnerProductSpace.toDual ℝ (Vec (dim + 6))).symm derivative
  have pairing (vector : Vec (dim + 6)) : ⟪gradient, vector⟫_ℝ = derivative vector :=
    InnerProductSpace.toDual_symm_apply
  have fixed : FrameTangentProjection.project point (axis (Fin.last (dim + 5))) gradient = gradient := by
    simp only [FrameTangentProjection.project, pairing, derivative, radial, vertical, zero_smul, sub_zero]
  have frame := rot_frame point gradient (by rw [real_inner_self_eq_norm_sq, (Latitude.mem_base.mp member).1, one_pow])
    (Latitude.mem_base.mp member).2
  rw [fixed] at frame
  have component (row col : Fin (dim + 5)) : ⟪rot row col point, gradient⟫_ℝ = derivative (rot row col point) :=
    (real_inner_comm _ _).trans (pairing _)
  have normValue : derivative gradient = ‖derivative‖ ^ 2 := by
    rw [← pairing, real_inner_self_eq_norm_sq]
    simp [gradient]
  change (∑ row, ∑ col ∈ Finset.Ioi row, derivative (rot row col point) ^ 2) = ‖derivative‖ ^ 2
  simpa only [map_sum, map_smul, component, smul_eq_mul, ← sq, normValue] using
    congrArg (fun value => derivative value) frame

theorem patchJacobi_eq_of_eqOn {left right : Vec (dim + 6) → ℝ}
    (agree : EqOn left right (inSpace (equator dim))) (member : point ∈ inSpace (equator dim)) :
    equatorPatchJacobi dim left point = equatorPatchJacobi dim right point := by
  let patch := patchAt (dim + 4) (inSpace (equator dim)) point
  have atPoint : patch.At (inSpace (equator dim)) point :=
    RoundVar.patchAt_spec (EquatorLatitudeArea.regular_equator dim) member
  have near : left ∘ patch.chart =ᶠ[𝓝 patch.base] right ∘ patch.chart :=
    atPoint.locally_mem.mono (fun _ localMember => agree localMember)
  change jacobi patch.chart patch.base _ (left ∘ patch.chart) = jacobi patch.chart patch.base _ (right ∘ patch.chart)
  simp only [jacobi, laplace, PatchJets.second_congr near, PatchJets.first_congr near, near.eq_of_nhds]

end Cartan.Proof.EquatorGreenComparison
