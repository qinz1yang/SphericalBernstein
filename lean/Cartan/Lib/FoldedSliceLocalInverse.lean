import Cartan.Lib.FoldedSliceRadial

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedSlice

theorem root_contDiffAt_of_target (data : MovingData) {param : ℝ} (chart : closedChart data)
    (hp : geoParams param) (logq label : ℝ)
    (regular : ContDiffAt ℝ 2 (fun pair : ℝ × ℝ => targetSq data param pair.2 pair.1)
      (label, root data param logq label)) : ContDiffAt ℝ 2 (root data param logq) label := by
  let radial := root data param logq label
  let pair := (label, radial)
  let func := fun point : ℝ × ℝ => targetSq data param point.2 point.1
  change ContDiffAt ℝ 2 func pair at regular
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hr := root_spec data chart hp logq label
  have hneg := (chart_all_labels data chart hp label ⟨hr.1.1.le, hr.1.2.le⟩).2
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1.1 hr.1.2)] at hneg
  let diff := fderiv ℝ func pair ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have partialDeriv : HasFDerivAt (fun arg => targetSq data param arg label) diff radial :=
    (regular.differentiableAt hn).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right label radial)
  have he := partialDeriv.differentiableAt.hasDerivAt.hasFDerivAt_equiv hneg.ne
  have inv : diff.IsInvertible := ⟨_, he.unique partialDeriv⟩
  let branch := regular.implicitFunction hn inv
  have hs : ContDiffAt ℝ 2 branch label := regular.contDiffAt_implicitFunction hn inv
  have eq : branch label = radial := regular.implicitFunction_apply_self hn inv
  have hm : ∀ᶠ arg in 𝓝 label, branch arg ∈ Ioo (0 : ℝ) 1 :=
    hs.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (eq.symm ▸ hr.1))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hm, regular.eventually_apply_implicitFunction hn inv] with arg mem heq
  exact ((root_spec data chart hp logq arg).2.2 (branch arg) ⟨mem.1.le, mem.2.le⟩
    (heq.trans hr.2.1)).symm

end Cartan.FoldedSlice
