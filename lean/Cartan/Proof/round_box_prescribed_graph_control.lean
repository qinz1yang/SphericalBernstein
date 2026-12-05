import Cartan.Spec.round_box_prescribed_graph_control
import Cartan.Lib.SphereBoxPrescribedDivergence
import Cartan.Lib.BufferedGraphJetBounds

open Set Metric
open scoped ContDiff

namespace Cartan.Proof

open SphereBoxAreaJets

theorem round_box_prescribed_graph_control : Cartan.Spec.round_box_prescribed_graph_control := by
  intro dim box force forceReg slopeBound
  have interior (jet : BoxJet dim) (mem : jet ∈ BufferedGraphJetBounds.rectangle (dim + 4) slopeBound) : inside (site jet) := by
    obtain ⟨base, ⟨lo, hi⟩, _⟩ := mem
    exact ⟨closedBall_subset_ball (by norm_num : (3 : ℝ) < 4) base,
      by change (-2 : ℝ) < jet.2.1; linarith, by change jet.2.1 < 2; linarith⟩
  obtain ⟨lower, upper, bounds, lowerPos, ordered, control⟩ := BufferedGraphJetBounds.uniform
    (fun jet mem => flux_smooth box (interior jet mem))
    (fun jet mem => drift_smooth box (interior jet mem))
    (fun jet mem => load_smooth box forceReg (interior jet mem))
    (fun jet mem => (slope_positive box (interior jet mem)).1)
    (fun jet mem => (slope_positive box (interior jet mem)).2)
  refine ⟨max 1 slopeBound, 1 / 4, lower, upper, bounds, (by positivity), by norm_num, lowerPos, ordered, ?_⟩
  intro state height normal graph unit prescribed
  obtain ⟨scale, bounded, equation⟩ := prescribed_divergence graph unit prescribed
  exact ⟨flux box, drift box + scale • load box force,
    control height scale bounded (graph.smooth.of_le (by simp)) graph.value graph.slope equation⟩

end Cartan.Proof
