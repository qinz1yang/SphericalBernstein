import Cartan.Lib.FoldedAxialBarrierContact

noncomputable section

open Set Filter Topology

namespace Cartan.AxialSupportNeighborhood

open FoldedAxialBarrierContact

theorem regular_near {site : ℝ × ℝ} (inside : site ∈ collar) {radius : ℝ} (positive : 0 < radius) :
    ∃ time label, regular time label ∧ dist (Real.exp time, label) site < radius := by
  let interiorBox := Ioo (0 : ℝ) (3 / 8) ×ˢ Ioo (0 : ℝ) (Real.pi / 6)
  have dense : closure interiorBox = collar := by
    dsimp only [interiorBox]
    rw [closure_prod_eq, closure_Ioo (by norm_num : (0 : ℝ) ≠ 3 / 8),
      closure_Ioo (ne_of_lt (by positivity : 0 < Real.pi / 6))]
    rfl
  obtain ⟨point, box, near⟩ := Metric.mem_closure_iff.mp (dense.symm ▸ inside) radius positive
  refine ⟨Real.log point.1, point.2, ?_, ?_⟩
  · exact ⟨(Real.exp_log box.1.1).trans_le box.1.2.le, box.2⟩
  · simpa only [Real.exp_log box.1.1, Prod.mk.eta, dist_comm] using near

theorem witness_of_continuous_trace {site : ℝ × ℝ} (inside : site ∈ collar)
    {difference : ℝ × ℝ → ℝ} (continuous : ContinuousWithinAt difference collar site)
    (order : difference site ≤ 0) {slack : ℝ} (positive : 0 < slack) :
    ∃ time label, regular time label ∧ dist (Real.exp time, label) site < slack ∧
      difference (Real.exp time, label) < slack := by
  obtain ⟨radius, radiusPos, variation⟩ := Metric.continuousWithinAt_iff.mp continuous slack positive
  obtain ⟨time, label, reg, near⟩ := regular_near inside (lt_min positive radiusPos)
  have inBox : (Real.exp time, label) ∈ collar :=
    ⟨⟨(Real.exp_pos _).le, reg.1⟩, ⟨reg.2.1.le, reg.2.2.le⟩⟩
  have small := variation inBox (near.trans_le (min_le_right ..))
  rw [Real.dist_eq] at small
  exact ⟨time, label, reg, near.trans_le (min_le_left ..), by linarith [(abs_lt.mp small).2]⟩

theorem local_max {height : Field ℝ} {value : ℝ × ℝ → ℝ} (extension : ExtendsHeight height value)
    {amp time label : ℝ} (support : Supports value amp (Real.exp time, label))
    (interiorLabel : label < Real.pi / 6) :
    IsLocalMax (fun arg : ℝ × ℝ => amp * (height arg.1 arg.2 - trial amp arg.1 arg.2)) (time, label) := by
  have timeRange : ∀ᶠ arg : ℝ × ℝ in 𝓝 (time,label), Real.exp arg.1 < 3 / 8 :=
    (Real.continuous_exp.comp continuous_fst).continuousAt.eventually_lt continuousAt_const support.1.2
  have labelRange : ∀ᶠ arg : ℝ × ℝ in 𝓝 (time,label), arg.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    continuous_snd.continuousAt.eventually_mem (Ioo_mem_nhds support.2.1.1 interiorLabel)
  have base : (Real.exp time,label) ∈ collar := ⟨⟨support.1.1,support.1.2.le⟩,⟨support.2.1.1.le,support.2.1.2⟩⟩
  have equality := (extension.2 time label base).symm.trans support.2.2.1
  filter_upwards [timeRange, labelRange] with arg radius angle
  have box : (Real.exp arg.1,arg.2) ∈ collar := ⟨⟨(Real.exp_pos _).le,radius.le⟩,⟨angle.1.le,angle.2.le⟩⟩
  simpa only [trial, equality, sub_self, mul_zero, extension.2 _ _ box] using support.2.2.2 _ box

end Cartan.AxialSupportNeighborhood
