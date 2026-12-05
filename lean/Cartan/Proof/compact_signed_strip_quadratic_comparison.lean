import Cartan.Spec.compact_signed_strip_quadratic_comparison

open Set Filter Cartan.AngularCylinder
open scoped Topology

namespace Cartan.Proof

theorem compact_signed_strip_quadratic_comparison : Cartan.Spec.compact_signed_strip_quadratic_comparison := by
  intro size graph buffer center width left right boundary response source traceSize
    hwidth _ hsource htrace habsorb hclosed hbuffer hleft hright hboundary hcontact
    point hpoint htime
  let slab : Set (Point size) := {pos ∈ graph.carrier | pos.1 ∈ Icc left right}
  have hwindow : Icc left right ⊆ Icc (center - width) (center + width) :=
    Icc_subset_Icc hleft.1 hright.2
  have hcompact : IsCompact slab := by
    have heq : slab = {pos ∈ graph.carrier | pos.1 ∈ buffer} ∩ Prod.fst ⁻¹' Icc left right := by
      ext pos
      constructor
      · rintro ⟨hcar, ht⟩
        exact ⟨⟨hcar, hbuffer (hwindow ht)⟩, ht⟩
      · rintro ⟨⟨hcar, _⟩, ht⟩
        exact ⟨hcar, ht⟩
    apply ((isCompact_Icc (a := left) (b := right)).prod
      (isCompact_sphere (0 : Cartan.AngularCylinder.Vector size) 1)).of_isClosed_subset
    · rw [heq]
      exact hclosed.inter (isClosed_Icc.preimage continuous_fst)
    · intro pos hpos
      exact ⟨hpos.2, by simpa [Metric.mem_sphere] using hpos.1.2.1⟩
  have hdist : ContinuousOn graph.distance slab :=
    graph.smooth_distance.continuousOn.mono (fun _ hpos => hpos.1.1)
  obtain ⟨peak, hpeak, hmax⟩ := hcompact.exists_isMaxOn ⟨point, hpoint, htime⟩ hdist.abs
  let height := |graph.distance peak|
  have hbound : ∀ pos ∈ slab, |graph.distance pos| ≤ height := isMaxOn_iff.mp hmax
  refine (hbound point ⟨hpoint, htime⟩).trans ?_
  by_contra! hbad
  have hgap := (div_lt_iff₀ (sub_pos.mpr habsorb)).mp hbad
  have hresponse : 0 < response := (mul_nonneg htrace (sq_nonneg width)).trans_lt habsorb
  have hsquare := sq_pos_of_pos hwidth
  have hbetween : (source + traceSize * height) / response < (height - boundary) / width ^ 2 := by
    apply (div_lt_div_iff₀ hresponse hsquare).2
    linarith only [hgap]
  obtain ⟨scale, hlower, hupper⟩ := exists_between hbetween
  have hscale : 0 < scale :=
    (div_nonneg (add_nonneg hsource (mul_nonneg htrace (abs_nonneg _))) hresponse.le).trans_lt hlower
  have hlower' := (div_lt_iff₀ hresponse).mp hlower
  have hupper' := (lt_div_iff₀ hsquare).mp hupper
  obtain ⟨sign, hsign, hsigned⟩ : ∃ sign : ℝ, |sign| = 1 ∧ sign * graph.distance peak = height := by
    rcases le_or_gt 0 (graph.distance peak) with hpos | hneg
    · exact ⟨1, abs_one, by simp [height, abs_of_nonneg hpos]⟩
    · exact ⟨-1, by norm_num, by simp [height, abs_of_neg hneg]⟩
  let test := stripQuadraticTest graph.distance center sign scale
  have htest : ContinuousOn test slab :=
    (continuousOn_const.mul hdist).add (continuousOn_const.mul
      ((continuous_fst.continuousOn.sub continuousOn_const).pow 2))
  obtain ⟨contact, hmem, htestMax⟩ := hcompact.exists_isMaxOn ⟨peak, hpeak⟩ htest
  have hdom : height ≤ test contact := calc
    height = sign * graph.distance peak := hsigned.symm
    _ ≤ test peak := le_add_of_nonneg_right (mul_nonneg hscale.le (sq_nonneg _))
    _ ≤ test contact := isMaxOn_iff.mp htestMax peak hpeak
  have hinterior : ¬ (contact.1 = left ∨ contact.1 = right) := by
    intro hend
    have hsignedBound : sign * graph.distance contact ≤ boundary := calc
      sign * graph.distance contact ≤ |sign * graph.distance contact| := le_abs_self _
      _ = |graph.distance contact| := by rw [abs_mul, hsign, one_mul]
      _ ≤ boundary := hboundary contact hmem.1 hend
    have hlimits := hwindow hmem.2
    have hsq : (contact.1 - center) ^ 2 ≤ width ^ 2 :=
      sq_le_sq' (by linarith only [hlimits.1]) (by linarith only [hlimits.2])
    change height ≤ sign * graph.distance contact + scale * (contact.1 - center) ^ 2 at hdom
    linarith only [hdom, hsignedBound, mul_le_mul_of_nonneg_left hsq hscale.le, hupper']
  have hopen : contact.1 ∈ Ioo left right :=
    ⟨lt_of_le_of_ne hmem.2.1 (fun heq => hinterior (Or.inl heq.symm)),
     lt_of_le_of_ne hmem.2.2 (fun heq => hinterior (Or.inr heq))⟩
  have hlocal : IsLocalMaxOn test graph.carrier contact := by
    have hnear : ∀ᶠ pos : Point size in 𝓝[graph.carrier] contact, pos.1 ∈ Icc left right :=
      continuous_fst.continuousWithinAt (Icc_mem_nhds hopen.1 hopen.2)
    filter_upwards [self_mem_nhdsWithin, hnear] with pos hcar ht
    exact isMaxOn_iff.mp htestMax pos ⟨hcar, ht⟩
  have hresponseBound := hcontact contact hmem.1 hmem.2 sign scale hsign hscale hlocal
  linarith only [hresponseBound, mul_le_mul_of_nonneg_left (hbound contact hmem) htrace, hlower']

end Cartan.Proof
