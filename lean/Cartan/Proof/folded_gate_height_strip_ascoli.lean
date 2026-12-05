import Cartan.Spec.folded_gate_height_strip_ascoli
import Cartan.Lib.FoldedSignedSpeedRaySymmetry
import Cartan.Lib.ScalarElliptic.Calculus.Compactness.PointwiseCompact

open Set Filter Topology

namespace Cartan.Proof

open SharpContinuation FoldedGateHeightLimits

theorem folded_gate_height_strip_ascoli : Cartan.Spec.folded_gate_height_strip_ascoli := by
  classical
  intro heights bound signed bounded control
  have wallOrder : -(Real.pi / 6) ≤ Real.pi / 6 := by linarith [Real.pi_pos]
  let clip : ℝ → labels := projIcc _ _ wallOrder
  have clipContinuous : Continuous (fun label => (clip label : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  let family (index : ℕ) (site : ℝ × ℝ) := heights index site.1 (clip site.2)
  have equi : Equicontinuous family := by
    intro site
    obtain ⟨rate, _, estimate⟩ := control (Real.exp site.1 + 1) (by positivity)
    have radiusCont : Continuous (fun other : ℝ × ℝ => Real.exp other.1) :=
      Real.continuous_exp.comp continuous_fst
    let modulus (other : ℝ × ℝ) := rate * (|Real.exp site.1 - Real.exp other.1| +
      |(clip site.2 : ℝ) - (clip other.2 : ℝ)|)
    apply Metric.equicontinuousAt_of_continuity_modulus modulus _ family
    · have nearby : ∀ᶠ other in 𝓝 site, Real.exp other.1 < Real.exp site.1 + 1 :=
        (radiusCont.tendsto site).eventually (eventually_lt_nhds (lt_add_one _))
      filter_upwards [nearby] with other below
      intro index
      exact (Real.dist_eq ..).symm ▸ estimate index site.1 other.1 (clip site.2) (clip other.2)
        (lt_add_one _).le below.le (clip site.2).property (clip other.2).property
    · have cont : Continuous modulus := continuous_const.mul
        ((continuous_const.sub radiusCont).abs.add
          (continuous_const.sub (clipContinuous.comp continuous_snd)).abs)
      simpa [modulus] using cont.tendsto site
  let maps (index : ℕ) : C(ℝ × ℝ, ℝ) := ⟨family index, equi.continuous index⟩
  have agrees (index : ℕ) (time label : ℝ) (valid : label ∈ labels) :
      maps index (time, label) = heights index time label := by
    change heights index time (projIcc _ _ wallOrder label : ℝ) = _
    rw [projIcc_of_mem wallOrder valid]
  obtain ⟨select, limit, increasing, compactConv⟩ :=
    DifferentialGeometry.Analysis.arzela_ascoli_subseq_tendsto_locally_uniformly_of_pointwise_compact
      maps equi (fun site => ⟨Icc (-bound) bound, isCompact_Icc, fun index =>
        abs_le.mp (bounded index site.1 (clip site.2) (clip site.2).property)⟩)
  have pointwise (site : ℝ × ℝ) : Tendsto (fun index => maps (select index) site) atTop
      (𝓝 (limit site)) := (compactConv {site} isCompact_singleton).tendsto_at (mem_singleton site)
  let height : Field ℝ := fun time label => if label ∈ labels then limit (time, label) else 0
  have height_eq (time label : ℝ) (valid : label ∈ labels) : height time label = limit (time, label) :=
    if_pos valid
  refine ⟨select, height, increasing, ⟨?_, ?_⟩, ?_⟩
  · exact limit.continuous.continuousOn.congr fun site member => height_eq _ _ member.2
  · intro time label valid
    have reflected := FoldedSignedSpeedRaySymmetry.neg_mem valid
    rw [height_eq _ _ reflected, height_eq _ _ valid]
    apply tendsto_nhds_unique_of_eventuallyEq (pointwise (time, -label)) (pointwise (time, label)).neg
    exact .of_forall fun index => by
      change maps (select index) (time, -label) = -maps (select index) (time, label)
      rw [agrees _ _ _ reflected, agrees _ _ _ valid, (signed _).odd _ _ valid]
  · intro upper
    obtain ⟨rate, rateNonneg, estimate⟩ := control (Real.exp upper) (Real.exp_pos _)
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro tolerance positive
    have thirdPos : 0 < tolerance / 3 := by positivity
    have decays : Tendsto (fun time => rate * Real.exp time) atBot (𝓝 0) := by
      simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul rate
    obtain ⟨cut, cutBelow, cutSmall⟩ := ((eventually_le_atBot upper).and
      (decays.eventually (eventually_lt_nhds thirdPos))).exists
    have small : rate * Real.exp cut < tolerance / 3 := cutSmall
    have rectangle := compactConv (Icc cut upper ×ˢ labels)
      (isCompact_Icc.prod (show IsCompact labels from isCompact_Icc))
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp rectangle (tolerance / 3) thirdPos]
      with index close
    rintro ⟨time, label⟩ ⟨timeBelow, valid⟩
    change dist (height time label) (heights (select index) time label) < tolerance
    rw [height_eq _ _ valid, ← agrees (select index) time label valid]
    by_cases afterCut : cut ≤ time
    · exact (close (time, label) ⟨⟨afterCut, timeBelow⟩, valid⟩).trans (by linarith)
    · have timeLe : time ≤ cut := (lt_of_not_ge afterCut).le
      have tail (sample : ℕ) : dist (maps sample (time, label)) (maps sample (cut, label)) ≤
          rate * Real.exp cut := by
        rw [Real.dist_eq, agrees _ _ _ valid, agrees _ _ _ valid]
        have difference := estimate sample time cut label label (Real.exp_le_exp.mpr timeBelow)
          (Real.exp_le_exp.mpr cutBelow) valid valid
        rw [sub_self, abs_zero, add_zero, abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr timeLe))]
          at difference
        exact difference.trans (mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos time]) rateNonneg)
      have limitTail : dist (limit (time, label)) (limit (cut, label)) ≤ rate * Real.exp cut :=
        le_of_tendsto ((pointwise (time, label)).dist (pointwise (cut, label)))
          (.of_forall fun sample => tail (select sample))
      have middle := close (cut, label) ⟨⟨le_rfl, cutBelow⟩, valid⟩
      have path := dist_triangle4 (limit (time, label)) (limit (cut, label))
        (maps (select index) (cut, label)) (maps (select index) (time, label))
      rw [dist_comm (maps (select index) (cut, label)) (maps (select index) (time, label))] at path
      linarith only [path, limitTail, middle, tail (select index), small]

end Cartan.Proof
