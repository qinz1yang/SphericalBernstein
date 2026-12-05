import Cartan.Lib.BindingDiskEllipticCoefficients
import Cartan.Lib.FoldedSheetCompactCoefficients
import Cartan.Proof.divergence_first_jet_interior_estimates
import Cartan.Spec.binding_reduced_graph_interior_jets

noncomputable section

open Filter Set Metric Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.BindingDiskHalfBallEstimates

open DivergenceJets BindingGateMatrixDisk FoldedSheetCompactCoefficients

theorem interior_jets : Spec.binding_reduced_graph_interior_jets := by
  intro dim force axis radius bound _ forceSmooth _ radiusPos small order
  let region := box 5 (Icc (-1) 1) radius ((1 / 4 : ℝ) + 1 / 8) ((bound : ℝ) + 1 / 8)
  have sizes {place : ℝ × Jet 5} (member : place ∈ region) : ‖place.2.1‖ ≤ 1 / 4 ∧ |place.2.2.1| ≤ 1 / 2 := by
    have matrix : place.2.1 ∈ closedBall 0 radius := member.2.1
    have value : place.2.2.1 ∈ Icc (-((1 / 4 : ℝ) + 1 / 8)) (1 / 4 + 1 / 8) := member.2.2.1
    exact ⟨(mem_closedBall_zero_iff.mp matrix).trans small.le, (abs_le.mpr value).trans (by norm_num)⟩
  obtain ⟨lower, upper, caps, lowerPos, ordered, control⟩ := uniform_control
    (parameters := Icc (-1) 1) isCompact_Icc (radius := radius) (heightCap := 1 / 4) (slopeCap := (bound : ℝ))
    (buffer := 1 / 8) (fun _ => flux dim) (source force axis)
    (fun place member => BindingDiskEllipticCoefficients.regular forceSmooth axis place.1 (sizes member).1 (sizes member).2)
    (fun place member => (BindingDiskEllipticCoefficients.principal (dim := dim) (sizes member).1 (sizes member).2).1)
    (fun place member => (BindingDiskEllipticCoefficients.principal (dim := dim) (sizes member).1 (sizes member).2).2)
  obtain ⟨constant, _, estimate⟩ := Proof.divergence_first_jet_interior_estimates 5 (by decide) 0
    (radius / 2) radius (max (1 / 4) (bound : ℝ)) (1 / 8) lower upper caps (by positivity) (by linarith)
    ((by norm_num : (0 : ℝ) ≤ 1 / 4).trans (le_max_left ..)) (by norm_num) lowerPos ordered order
  refine ⟨constant, ?_⟩
  intro height scale scaleSmall regular heightBound lip equation
  apply (estimate _ _ _ (control scale (abs_le.mp scaleSmall) height (regular.of_le (by simp)) heightBound ?_ equation)).2
  intro point member
  simpa only [gradient, LinearIsometryEquiv.norm_map] using
    norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) (isOpen_ball.mem_nhds member) lip

end Cartan.BindingDiskHalfBallEstimates
