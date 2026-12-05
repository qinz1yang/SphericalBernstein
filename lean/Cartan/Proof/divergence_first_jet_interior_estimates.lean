import Cartan.Spec.divergence_first_jet_interior_estimates
import Cartan.Lib.PhysicalJetUniformEstimates

noncomputable section

open Cartan.DivergenceJets Metric

namespace Cartan.Proof

private structure Sample (dim : ℕ) (center : Space dim) (innerRadius outerRadius firstBound buffer lower upper : ℝ)
    (bounds : ℕ → ℝ) where
  flux : Jet dim → Space dim
  source : Jet dim → ℝ
  graph : Space dim → ℝ
  point : Space dim
  inside : point ∈ ball center innerRadius
  control : ControlledEquation (ball center outerRadius) firstBound buffer lower upper bounds flux source graph

theorem divergence_first_jet_interior_estimates : Cartan.Spec.divergence_first_jet_interior_estimates := by
  intro dim dimension center innerRadius outerRadius firstBound buffer lower upper bounds _ gap heightNonneg bufferPos lowerPos _ order
  let Family := Sample dim center innerRadius outerRadius firstBound buffer lower upper bounds
  obtain ⟨constant, nonneg, estimate⟩ := uniform_family_estimates (Index := Family) dimension gap
    heightNonneg bufferPos lowerPos (fun sample => sample.inside) (fun sample => sample.control) order
  refine ⟨constant, nonneg, fun flux source graph control => ⟨control.smooth isOpen_ball (by omega) bufferPos lowerPos, ?_⟩⟩
  exact fun point inside => estimate ⟨flux, source, graph, point, inside, control⟩

end Cartan.Proof
