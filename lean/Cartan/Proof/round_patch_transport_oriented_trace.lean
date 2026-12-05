import Cartan.Spec.round_patch_transport_oriented_trace
import Cartan.Lib.RoundPatchCurveTrace

noncomputable section

open Filter Topology Set Module
open scoped ContDiff InnerProductSpace

namespace Cartan.Proof

open Cartan.Round

theorem round_patch_transport_oriented_trace : Cartan.Spec.round_patch_transport_oriented_trace := by
  intro dim amb surface point source target hs ht normal hn
  let T := fderiv ℝ source.chart source.base
  let R : Submodule ℝ (Space amb) := LinearMap.range T.toLinearMap
  have hdim : finrank ℝ R = dim := by
    rw [LinearMap.finrank_range_of_inj (show Function.Injective T.toLinearMap from hs.derivative_injective)]
    exact finrank_euclideanSpace_fin
  let b := (stdOrthonormalBasis ℝ R).reindex (finCongr hdim)
  let speed : Fin dim → Space amb := fun i => ((b i : R) : Space amb)
  have ho : Orthonormal ℝ speed := b.orthonormal.comp_linearIsometry R.subtypeₗᵢ
  have hvel : ∀ i, ∃ v, T v = speed i := fun i => (b i).2
  choose vel hvel using hvel
  have jets : ∀ i, ∃ acc, SurfaceCurveJet surface point (speed i) acc := by
    intro i
    have j := (CurveJet.line source.base (vel i)).comp hs.smoothAt
    refine ⟨fderiv ℝ (fderiv ℝ source.chart) source.base (vel i) (vel i) +
      fderiv ℝ source.chart source.base 0, source.chart ∘ fun step => source.base + step • vel i, ?_, ?_⟩
    · have h1 : source.chart source.base = point := hs.1
      have h2 : fderiv ℝ source.chart source.base (vel i) = speed i := hvel i
      rw [h1, h2] at j
      exact j
    · have hline : Tendsto (fun step : ℝ => source.base + step • vel i) (𝓝 0) (𝓝 source.base) := by
        have hc : Continuous (fun step : ℝ => source.base + step • vel i) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using hc.tendsto 0
      exact hline.eventually hs.locally_mem
  choose acc jets using jets
  have horth : ∀ i, ⟪speed i, normal⟫_ℝ = 0 := fun i => hs.curve_speed_orthogonal (jets i) hn
  have hS := hs.trace_curve_frame jets (Fintype.card_fin dim) ho normal horth
  have hT := ht.trace_curve_frame jets (Fintype.card_fin dim) ho normal horth
  refine ⟨⟨hn.1, ?_, fun i => hT.1 (axis i)⟩, hT.2.trans hS.2.symm⟩
  have h1 : target.chart target.base = point := ht.1
  have h2 : source.chart source.base = point := hs.1
  rw [h1, ← h2]
  exact hn.2.1

end Cartan.Proof
