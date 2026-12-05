import Cartan.Spec.round_normal_graph_tube_and_operator
import Cartan.Lib.NormalTubeAmbient
import Cartan.Lib.NormalGraphJacobi

namespace Cartan.Proof

open Cartan.Round Cartan.NormalTube

theorem round_normal_graph_tube_and_operator :
    Cartan.Spec.round_normal_graph_tube_and_operator := by
  intro n _ S N hS hN
  obtain ⟨R, T⟩ := exists_tubeData hS hN
  obtain ⟨r₀, hr₀, hr₀R, hAG⟩ := T.ambientGraph
  refine ⟨r₀, hr₀, T.tubeCoordinates hr₀ hr₀R, hAG, ?_⟩
  intro point patch hpatch
  obtain ⟨hpt, U, hbase, hparam⟩ := hpatch
  have hc : IsNormalChart (inSpace S) N patch.chart U :=
    ⟨hparam, fun p hp => sphere_of_mem hp, hN⟩
  have hX2 : ContDiffAt ℝ 2 patch.chart patch.base := (hc.contDiffAt_X hbase).of_le (by simp)
  have hN2 : ContDiffAt ℝ 2 (N ∘ patch.chart) patch.base :=
    (hc.contDiffAt_N hbase).of_le (by simp)
  constructor
  · intro u hu hur
    have hu2 : ContDiffAt ℝ 2 u patch.base := hu.of_le (by simp)
    refine ⟨hc.graphSymbol_posDef hbase (hu.differentiableAt (by simp)) ?_, ?_⟩
    · intro v hv
      exact T.immersion hc hbase (lt_of_lt_of_le hur hr₀R) v hv
    · intro w hw huw hduw
      exact graphTrace_sub hX2 hN2 hu2 (hw.of_le (by simp)) huw hduw
  · intro speed hspeed
    have h2 : ContDiffAt ℝ 2 speed patch.base := hspeed.of_le (by simp [smoothOrder])
    have := hc.hasDerivAt_graphTrace hbase h2
    rw [← hpt]
    exact this

end Cartan.Proof
