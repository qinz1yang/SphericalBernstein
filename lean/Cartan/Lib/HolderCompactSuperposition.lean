import Cartan.Lib.HolderSuperpositionDifferentiability
import Cartan.Lib.LocalHolderJetCalculus

noncomputable section

namespace Cartan.HolderCompactSuperposition

open Set Filter HolderFieldCalculus HolderSuperpositionDifferentiability PhysicalHolderAmbient
open scoped ContDiff Topology NNReal

variable {Input Output : Type*} [NormedAddCommGroup Input] [NormedSpace ℝ Input] [FiniteDimensional ℝ Input]
  [NormedAddCommGroup Output] [NormedSpace ℝ Output]

theorem localized_model {region compact : Set Input} (opened : IsOpen region) (compactness : IsCompact compact)
    (inside : compact ⊆ region) {func : Input → Output} (smooth : ContDiffOn ℝ ∞ func region) :
    ∃ model : Input → Output, ContDiff ℝ ∞ model ∧ HasCompactSupport model ∧
      ∃ window : Set Input, IsOpen window ∧ compact ⊆ window ∧ window ⊆ region ∧ EqOn model func window := by
  obtain ⟨outer, outCompact, intoOuter, outerGood⟩ := exists_compact_between compactness opened inside
  obtain ⟨inner, innerCompact, intoInner, innerGood⟩ := exists_compact_between compactness isOpen_interior intoOuter
  obtain ⟨cut, cutReg, _, cutSupp, cutOne⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior innerCompact.isClosed innerGood
  have supports : tsupport cut ⊆ outer := closure_minimal (cutSupp ▸ interior_subset) outCompact.isClosed
  have compactCut : HasCompactSupport cut := outCompact.of_isClosed_subset (isClosed_tsupport _) supports
  refine ⟨fun x => cut x • func x, contDiff_iff_contDiffAt.mpr (fun x => ?_), compactCut.smul_right,
    _root_.interior inner, isOpen_interior, intoInner,
    interior_subset.trans (innerGood.trans (interior_subset.trans outerGood)), fun x hx => ?_⟩
  · by_cases hx : x ∈ tsupport cut
    · exact cutReg.contDiffAt.smul (smooth.contDiffAt (opened.mem_nhds (outerGood (supports hx))))
    · apply (contDiffAt_const (c := (0 : Output))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change cut y = 0 at hy
      simp [hy]
  · change cut x • func x = func x
    rw [(cutOne x).mp (interior_subset hx), one_smul]

variable {Param Space : Type*} [NormedAddCommGroup Param] [NormedSpace ℝ Param]
  [NormedAddCommGroup Space] [NormedSpace ℝ Space]

theorem local_superposition [CompleteSpace Output] {base : Param} (data : Param → Fields Space Input)
    (regular : ContDiffAt ℝ 1 data base) (compact : Set Space) (compactness : IsCompact compact)
    {region : Set Input} (opened : IsOpen region) (inside : ∀ x ∈ compact, data base x ∈ region)
    {func : Input → Output} (smooth : ContDiffOn ℝ ∞ func region) :
    ∃ model : Param → Fields Space Output, ContDiffAt ℝ 1 model base ∧
      ∀ᶠ p in 𝓝 base, ∀ x ∈ compact, data p x ∈ region ∧ model p x = func (data p x) := by
  have spatial (f : Fields Space Input) : Continuous (contDiffHolderSpaceFun f) :=
    (contDiff_iff_contDiffAt.mpr fun x => f.2.1.1 x (mem_univ x)).continuous
  let image := contDiffHolderSpaceFun (data base) '' compact
  obtain ⟨transform, htransform, supp, window, openWin, contains, goodWin, agrees⟩ := localized_model opened
    (compactness.image (spatial (data base))) (image_subset_iff.mpr inside) smooth
  obtain ⟨act, actionReg, actionVal⟩ := smooth_superposition (Space := Space) htransform supp
  refine ⟨act ∘ data, actionReg.contDiffAt.comp base regular, ?_⟩
  apply compactness.eventually_forall_of_forall_eventually
  intro x hx
  have joint : ContinuousAt (fun pair : Param × Space => data pair.1 pair.2) (base,x) := by
    rw [Metric.continuousAt_iff']
    intro eps pos
    have left := (Metric.continuousAt_iff'.mp (regular.continuousAt.comp (continuous_fst.continuousAt (x := (base,x)))) (eps/2) (half_pos pos))
    have right := Metric.continuousAt_iff'.mp ((spatial (data base)).continuousAt.comp (continuous_snd.continuousAt (x := (base,x)))) (eps/2) (half_pos pos)
    filter_upwards [left, right] with pair hleft hright
    have bound := norm_contDiffHolderSpace_apply_le (data pair.1 - data base) pair.2
    change ‖data pair.1 pair.2 - data base pair.2‖ ≤ _ at bound
    change dist (data pair.1) (data base) < _ at hleft
    change dist (data base pair.2) (data base x) < _ at hright
    rw [dist_eq_norm] at hleft
    have first : dist (data pair.1 pair.2) (data base pair.2) < eps/2 := by rw [dist_eq_norm]; exact bound.trans_lt hleft
    exact (dist_triangle _ (data base pair.2) _).trans_lt (by linarith)
  filter_upwards [joint (openWin.mem_nhds (contains (mem_image_of_mem _ hx)))] with pair member
  exact ⟨goodWin member, (actionVal _ _).trans (agrees member)⟩

def clamp (dim : ℕ) : Vec dim → Vec dim :=
  let cut : ContDiffBump (0 : Vec dim) := ⟨1,2,by norm_num,by norm_num⟩
  fun x => cut x • x

theorem clamp_data (dim : ℕ) : ContDiff ℝ ∞ (clamp dim) ∧ (∃ c, LipschitzWith c (clamp dim)) ∧
    (∀ x, clamp dim x ∈ Metric.closedBall (0 : Vec dim) 2) ∧
    ∀ x ∈ Metric.ball (0 : Vec dim) 1, clamp dim =ᶠ[𝓝 x] id := by
  let cut : ContDiffBump (0 : Vec dim) := ⟨1,2,by norm_num,by norm_num⟩
  have reg : ContDiff ℝ ∞ (clamp dim) := cut.contDiff.smul contDiff_id
  refine ⟨reg, compact_lipschitz (reg.of_le (by simp)) (cut.hasCompactSupport.smul_right (f' := id)), ?_, ?_⟩
  · intro x
    change dist (cut x • x) 0 ≤ 2
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg cut.nonneg]
    by_cases hx : ‖x‖ ≤ 2
    · exact (mul_le_of_le_one_left (norm_nonneg _) cut.le_one).trans hx
    · rw [cut.zero_of_le_dist (by change 2 ≤ dist x 0; simpa using (le_of_not_ge hx)), zero_mul]; norm_num
  · intro x hx
    filter_upwards [cut.eventuallyEq_one_of_mem_ball hx] with y hy
    change cut y = 1 at hy
    change cut y • y = y
    rw [hy, one_smul]

end Cartan.HolderCompactSuperposition
