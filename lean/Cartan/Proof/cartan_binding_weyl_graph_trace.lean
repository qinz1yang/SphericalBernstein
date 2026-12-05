import Cartan.Spec.cartan_binding_weyl_graph_trace
import Cartan.Lib.BindingWeylCartesianJets
import Cartan.Lib.BindingWeylGraphScalars
import Cartan.Lib.BindingWeylTraceReflection
import Cartan.Lib.BindingWeylTraceRegularity

noncomputable section

open Filter Metric
open scoped ContDiff Topology

namespace Cartan.Proof

open BindingDiagonalTrace BindingWeylGenerators BindingWeylJetAlgebra BindingWeylSignedJets
  BindingWeylCartesianJets BindingWeylGraphScalars BindingWeylTraceReflection BindingWeylTraceRegularity

theorem cartan_binding_weyl_graph_trace : Cartan.Spec.cartan_binding_weyl_graph_trace := by
  intro dim radius positive height signed
  obtain ⟨outer, posOuter, axial, graphHeight, charts⟩ := graph_scalars positive signed
  have originalZero := (signed.2 0 (by simpa using positive)).2
  rw [neg_zero] at originalZero
  have hz : height 0 = 0 := by linarith
  obtain ⟨axialZero, heightZero⟩ := charts 0 (by simpa using posOuter)
  simp only [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero, Real.sqrt_one] at axialZero heightZero
  obtain ⟨innerRad, posInner, smooth⟩ := trace_smooth dim axial graphHeight axialZero heightZero
  refine ⟨min outer innerRad, lt_min posOuter posInner, traceField dim axial graphHeight, ⟨smooth.mono
    (ball_subset_ball (min_le_right ..)), ?_⟩, ?_⟩
  · intro point _
    constructor
    · intro perm
      simp only [traceField, (invariants_permute perm point).1, (invariants_permute perm point).2, jet_permute]
    · have hr : radial (-point) = radial point := by simp [radial]
      have hc : cubic (-point) = -cubic point := by simp [cubic]; ring
      simp only [traceField, hr, hc, jet_neg]
      exact trace_mirror ..
  · intro point small regular
    have repack : (!₂[point 0, point 1] : Disk) = point := by ext entry; fin_cases entry <;> rfl
    let pack := fun pair : ℝ × ℝ => (!₂[pair.1, pair.2] : Disk)
    have sm : ContDiff ℝ ∞ pack := by
      apply contDiff_euclidean.mpr; intro entry; fin_cases entry <;> simp [pack] <;> fun_prop
    have inside : ‖pack (point 0, point 1)‖ < outer := by
      change ‖(!₂[point 0, point 1] : Disk)‖ < outer
      rw [repack]; exact (lt_min_iff.mp small).1
    have near : ∀ᶠ pair in 𝓝 (point 0, point 1), ‖pack pair‖ < outer :=
      (continuous_norm.comp sm.continuous).continuousAt.eventually (gt_mem_nhds inside)
    have germ : Agree (fun first second => graphPoint height !₂[first,second]) (chart axial graphHeight) (point 0) (point 1) := by
      filter_upwards [near] with pair member
      obtain ⟨ha, hh⟩ := charts (pack pair) member
      change (!₂[pair.1, pair.2, √(1 - ‖pack pair‖ ^ 2 - height (pack pair) ^ 2), height (pack pair)] : Vec 4) =
        !₂[pair.1, pair.2, axial (pack pair), graphHeight (pack pair)]
      rw [ha, hh]
    have calcTrace := trace_of_agree dim axial graphHeight (point 0) (point 1) (by rwa [repack]) germ
    rw [repack] at calcTrace
    exact calcTrace.symm

end Cartan.Proof
