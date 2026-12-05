import Cartan.Lib.FoldedPreparedLogSection
import Cartan.Lib.FoldedPrescribedVolumePairing
import Cartan.Lib.FoldedOrbitGapForms
import Cartan.Proof.folded_square_parallel_exact_caps
import Cartan.Proof.folded_square_reference_chart

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.FoldedPreparedMassControl

open Folded FoldedCenterPreparation FoldedSquareTube FoldedPreparedLogSection FoldedPrescribedVolumePairing

private def undoLevel (square : ℝ) := Real.log (square / (1 - square)) / 2

private theorem undo_targetLevel (time : ℝ) : undoLevel (FoldedSlice.targetLevel time) = time := by
  let value := Real.exp (2 * time)
  have denominator : 1 + value ≠ 0 := by dsimp [value]; positivity
  have quotient : value / (1 + value) / (1 - value / (1 + value)) = value := by
    field_simp [denominator]; ring
  change Real.log (value / (1 + value) / (1 - value / (1 + value))) / 2 = time
  rw [quotient, Real.log_exp]; ring

private theorem exact_center {reference points : Field (Vec 3)} {square label : ℝ}
    (jet : FoldedSquareParallelJets.StripJetAt reference points square (label, 0) 0) :
    points square label = reference square label := by
  have bound : ‖strip points square (label, 0) - strip reference square (label, 0)‖ ≤ 0 := jet.value
  simpa only [strip, parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using
    sub_eq_zero.mp (norm_le_zero_iff.mp bound)

set_option maxHeartbeats 1000000 in
theorem cap_germs {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param) :
    ∃ window : Set ℝ, IsCompact window ∧ ∀ rows : BandRows, SmoothCapRows (fittedRows moving param) rows →
      RadialDescent (roundSection moving rows) → ∀ site : ℝ × ℝ, site.1 ∉ window →
        site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) → Function.uncurry (sectionSlice (roundSection moving rows)) =ᶠ[𝓝 site]
          Function.uncurry (angularSlice moving param) := by
  have desc := FoldedRadialRowSection.fitted_descent tube
  have chart := Proof.folded_square_reference_chart moving param tube desc
  obtain ⟨low, high, lowPos, _, highLt, exactCaps⟩ := Proof.folded_square_parallel_exact_caps moving param tube desc chart
  let window := undoLevel '' Icc low high
  have compact : IsCompact window := isCompact_Icc.image_of_continuousOn fun square inside => by
    have positive := lowPos.trans_le inside.1
    have below := inside.2.trans_lt highLt
    exact (((continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr below.ne')).log
      (div_pos positive (sub_pos.mpr below)).ne').div_const 2).continuousWithinAt
  refine ⟨window, compact, ?_⟩
  intro rows caps descending site outside interior
  have excluded : FoldedSlice.targetLevel site.1 ∉ Icc low high :=
    fun member => outside ⟨_, member, undo_targetLevel site.1⟩
  have near : ∀ᶠ arg : ℝ × ℝ in 𝓝 site, FoldedSlice.targetLevel arg.1 ∉ Icc low high :=
    (targetLevel_smooth.continuous.comp continuous_fst).continuousAt.eventually_mem
    (isClosed_Icc.isOpen_compl.mem_nhds excluded)
  have labelsNear : ∀ᶠ arg : ℝ × ℝ in 𝓝 site, arg.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds interior)
  filter_upwards [near, labelsNear] with arg away inside
  let square := FoldedSlice.targetLevel arg.1
  have mem := FoldedSlice.targetLevel_mem arg.1
  have valid : arg.2 ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
  have same := exact_center (exactCaps rows caps descending square ⟨mem.1.le, mem.2⟩ away (arg.2, 0)
    ⟨valid, by constructor <;> norm_num⟩)
  change sliceAtSquare (roundSection moving rows) square arg.2 = angularSlice moving param arg.1 arg.2
  exact Eq.trans (b := fittedPoints moving param square arg.2) same (congrFun (chart.atLog arg.1) arg.2)

private theorem axis_agrees {first second : Field (Vec 3)} {site : ℝ × ℝ}
    (same : Function.uncurry first =ᶠ[𝓝 site] Function.uncurry second) (axis : Fin 2) :
    derivAxis axis first site.1 site.2 = derivAxis axis second site.1 site.2 := by
  by_cases radial : axis = 0
  · have limit : Tendsto (fun arg : ℝ => (arg,site.2)) (𝓝 site.1) (𝓝 site) :=
      continuousAt_id.prodMk continuousAt_const
    simpa [derivAxis, radial, Function.comp_def, Function.uncurry] using (same.comp_tendsto limit).deriv_eq
  · have limit : Tendsto (fun arg : ℝ => (site.1,arg)) (𝓝 site.2) (𝓝 site) :=
      continuousAt_const.prodMk continuousAt_id
    simpa [derivAxis, radial, Function.comp_def, Function.uncurry] using (same.comp_tendsto limit).deriv_eq

theorem center_lengths {moving : MovingData} {param : ℝ} {rows : BandRows}
    (tube : BufferedTube moving param) (cylinder : CylinderBounds moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (desc : RadialDescent (roundSection moving rows)) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ site : ℝ × ℝ, site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) →
      let slice := measureSlice (sectionSlice (roundSection moving rows)) param site.1 site.2
      slice.length ≤ bound ∧ √(1 + slice.speed ^ 2) ≤ bound := by
  let points := sectionSlice (roundSection moving rows)
  obtain ⟨window, compact, agree⟩ := cap_germs tube
  let domain := window ×ˢ labels
  have compactDomain : IsCompact domain := compact.prod isCompact_Icc
  have reg (site : ℝ × ℝ) (member : site ∈ domain) := sectionSlice_c1 tube (fun band => (caps band).1) desc site member.2
  have partialCont (axis : Fin 2) : ContinuousOn (Function.uncurry (derivAxis axis points)) domain :=
    fun site member => (CylinderInteriorPartialJets.axis_regular (order := 0) axis (reg site member)).continuousAt.continuousWithinAt
  have velocityCont : ContinuousOn (fun site : ℝ × ℝ => timeRate param site.1 • derivAxis 0 points site.1 site.2) domain :=
    ((CylinderTailWeight.rate_continuous param).comp continuous_fst).continuousOn.smul (partialCont 0)
  obtain ⟨lenBound, lenLe⟩ := compactDomain.exists_bound_of_continuousOn (partialCont 1)
  obtain ⟨velBound, velLe⟩ := compactDomain.exists_bound_of_continuousOn velocityCont
  let bound : ℝ := max 8 (max lenBound (1 + max 0 velBound))
  have eight : 8 ≤ bound := le_max_left ..
  refine ⟨bound, by linarith, ?_⟩
  intro site inside
  by_cases active : site.1 ∈ window
  · have member : site ∈ domain := ⟨active, by exact ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩⟩
    refine ⟨(lenLe site member).trans ((le_max_left ..).trans (le_max_right ..)), ?_⟩
    let normal := sliceNormal points site.1 site.2
    let velocity := timeRate param site.1 • derivAxis 0 points site.1 site.2
    have normalBound : ‖normal‖ ≤ 1 := by
      by_cases zero : crossVec (points site.1 site.2) (derivAxis 1 points site.1 site.2) = 0
      · simp [normal, sliceNormal, zero, direction]
      · exact (NormedSpace.norm_normalize zero).le
    have speedBound : |⟪velocity, normal⟫_ℝ| ≤ max 0 velBound :=
      (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) normalBound).trans
        ((velLe site member).trans (le_max_right ..)))
    have positive := le_max_left (0 : ℝ) velBound
    change √(1 + ⟪velocity, normal⟫_ℝ ^ 2) ≤ bound
    apply le_trans _ ((le_max_right ..).trans (le_max_right ..) : 1 + max 0 velBound ≤ bound)
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith [sq_abs ⟪velocity, normal⟫_ℝ, pow_le_pow_left₀ (abs_nonneg _) speedBound 2]⟩
  · have same := agree rows caps desc site active inside
    have value : points site.1 site.2 = angularSlice moving param site.1 site.2 := same.eq_of_nhds
    have radial := axis_agrees same 0
    have angular := axis_agrees same 1
    have reference := (tube.regular site.1 site.2 0 inside (by norm_num)).2.2
    have speed := (cylinder.slice site.1 site.2 inside).2.1
    change ‖derivAxis 1 points site.1 site.2‖ ≤ bound ∧
      √(1 + ⟪timeRate param site.1 • derivAxis 0 points site.1 site.2,
        direction (crossVec (points site.1 site.2) (derivAxis 1 points site.1 site.2))⟫_ℝ ^ 2) ≤ bound
    rw [show derivAxis 0 points site.1 site.2 = _ from radial, show derivAxis 1 points site.1 site.2 = _ from angular, value]
    exact ⟨reference.trans eight, speed.le.trans (by linarith)⟩

theorem mass_le_weight {moving : MovingData} {param : ℝ} {rows : BandRows} (nonneg : 0 ≤ param)
    (tube : BufferedTube moving param) (cylinder : CylinderBounds moving param)
    (caps : SmoothCapRows (fittedRows moving param) rows) (buffer : SectionBuffer (roundSection moving rows)) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ site : ℝ × ℝ, site.2 ∈ Ioo (0 : ℝ) (Real.pi / 6) →
      mass param (roundSection moving rows) site ≤ bound * timeWeight param site.1 := by
  obtain ⟨bound, positive, metric⟩ := center_lengths tube cylinder caps buffer.radial
  refine ⟨81 * bound ^ 2, by positivity, ?_⟩
  intro site inside
  let points := sectionSlice (roundSection moving rows)
  let slice := measureSlice points param site.1 site.2
  have pointNorm : ‖points site.1 site.2‖ ≤ 1 := by
    let sample := roundSection moving rows (sectionBeta (roundSection moving rows) site.1 site.2) site.2
    by_cases zero : FoldedSlice.nonaxial sample = 0
    · change ‖direction (FoldedSlice.nonaxial sample)‖ ≤ 1
      simp [zero, direction]
    · exact (NormedSpace.norm_normalize zero).le
  have gaps (index : Fin 3) : 0 ≤ sliceGap (points site.1 site.2) index := by
    simpa only [parallelSlice, Real.sin_zero, Real.cos_zero, zero_smul, one_smul, add_zero] using
      (FoldedVolumeAngularFrame.positive_gaps buffer site.1 inside (height := 0) (by norm_num) index).le
  have prodLe : (∏ index : Fin 3, sliceGap (points site.1 site.2) index) ≤ 27 := calc
    _ ≤ ∏ _index : Fin 3, (3 : ℝ) := Finset.prod_le_prod₀ (fun index _ => gaps index) fun index _ =>
      (le_abs_self _).trans ((FoldedOrbitGapForms.gap_abs_le _ index).trans (by linarith))
    _ = 27 := by norm_num
  have cosine : 0 < Real.cos (3 * site.2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [inside.1, Real.pi_pos], by linarith [inside.2]⟩
  have weight := (CylinderTailWeight.weight_pos nonneg site.1).le
  have rate := CylinderTailWeight.rate_ge_one nonneg site.1
  have massLe : timeWeight param site.1 / timeRate param site.1 ≤ timeWeight param site.1 := div_le_self weight rate
  have massPos := div_nonneg weight (show 0 ≤ timeRate param site.1 from Real.sqrt_nonneg _)
  have bounds := metric site inside
  change timeWeight param site.1 / timeRate param site.1 * (3 * Real.cos (3 * site.2)) *
    (slice.length * (∏ index : Fin 3, sliceGap (points site.1 site.2) index) / Real.cos (3 * site.2)) *
      √(1 + slice.speed ^ 2) ≤ _
  calc
    _ = timeWeight param site.1 / timeRate param site.1 * 3 * slice.length *
        (∏ index : Fin 3, sliceGap (points site.1 site.2) index) * √(1 + slice.speed ^ 2) := by
      field_simp [cosine.ne']
    _ ≤ timeWeight param site.1 * 3 * bound * 27 * bound := by
      gcongr
      · exact Finset.prod_nonneg fun index _ => gaps index
      · exact norm_nonneg _
      all_goals first | exact massLe | exact bounds.1 | exact prodLe | exact bounds.2
    _ = _ := by ring

end Cartan.FoldedPreparedMassControl
