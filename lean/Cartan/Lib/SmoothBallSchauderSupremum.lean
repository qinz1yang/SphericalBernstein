import Cartan.Proof.weak_trace_ball_smooth_l2_estimate
import Cartan.Lib.LocalHolderJetCalculus
import Cartan.Lib.CompactSchauderFieldBounds
import Cartan.Lib.SchauderJetFamilyBounds

noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped ContDiff ENNReal

namespace Cartan.SmoothBallSchauderSupremum

open EllipticRegularity WeakTraceBallApproximation

variable {dim : ℕ} {Target : Type} [NormedAddCommGroup Target] [NormedSpace ℝ Target]

private abbrev disk (dim : ℕ) (radius : ℝ) := ball (0 : Vec dim) radius

theorem localized {field : Vec dim → Target} (regular : ContDiffOn ℝ ∞ field (disk dim 3)) :
    ∃ extended : Vec dim → Target, ContDiff ℝ ∞ extended ∧ EqOn extended field (disk dim 2) := by
  let bump : ContDiffBump (0 : Vec dim) := ⟨2, 5 / 2, by norm_num, by norm_num⟩
  refine ⟨fun point => bump point • field point, contDiff_iff_contDiffAt.mpr ?_, ?_⟩
  · intro point
    by_cases mem : point ∈ disk dim 3
    · exact bump.contDiffAt.smul (regular.contDiffAt (isOpen_ball.mem_nhds mem))
    · have outside : point ∉ tsupport (⇑bump) := fun hp => mem
        (closedBall_subset_ball (by norm_num [bump] : bump.rOut < 3) (bump.tsupport_eq ▸ hp))
      apply (contDiffAt_const (c := (0 : Target))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp outside] with pos zero
      rw [show bump pos = 0 from zero, zero_smul]
  · intro point mem
    change bump point • field point = field point
    rw [bump.one_of_mem_closedBall (ball_subset_closedBall mem), one_smul]

theorem bounded_jets (order : ℕ) {field : Vec dim → Target} (reg : ContDiff ℝ ∞ field) :
    ∃ bound : ℝ, HolderJetBound (disk dim 2) order (1 / 8) bound field := by
  let region := closedBall (0 : Vec dim) 2
  have bounds (degree : Fin (order + 1)) := (isCompact_closedBall (0 : Vec dim) 2).exists_bound_of_continuousOn
    ((reg.continuous_iteratedFDeriv (show (degree.val : ℕ∞ω) ≤ (⊤ : ℕ∞) by simp)).continuousOn)
  choose size bounded using bounds
  obtain ⟨variation, varies⟩ := (DivergenceJets.localHolder_of_succ (order := order) isOpen_univ
    (by norm_num : (0 : ℝ) < 1 / 8) (by norm_num) ((reg.of_le (by simp)).contDiffOn)).2
      region (isCompact_closedBall ..) (subset_univ _)
  obtain ⟨total, each⟩ := Finite.bddAbove_range size
  refine ⟨max total variation, (reg.of_le (by simp)).contDiffOn, ?_, ?_⟩
  · intro degree allowed point mem
    let index : Fin (order + 1) := ⟨degree, by omega⟩
    exact (bounded index point (ball_subset_closedBall mem)).trans
      ((each (mem_range_self index)).trans (le_max_left ..))
  · intro left hl right hr
    exact (varies left (ball_subset_closedBall hl) right (ball_subset_closedBall hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg (norm_nonneg _) _))

def residual (principal : Vec dim → Vec dim →L[ℝ] Vec dim) (potential field : Vec dim → ℝ) (point : Vec dim) : ℝ :=
  -fieldDivergence (fun pos => principal pos (gradient field pos)) point + potential point * field point

private theorem smooth_residual {principal : Vec dim → Vec dim →L[ℝ] Vec dim} {potential field : Vec dim → ℝ}
    (principalReg : ContDiffOn ℝ ∞ principal (disk dim 3)) (potentialReg : ContDiffOn ℝ ∞ potential (disk dim 3))
    (fieldReg : ContDiffOn ℝ ∞ field (disk dim 3)) : ContDiffOn ℝ ∞ (residual principal potential field) (disk dim 3) := by
  intro point mem
  have smooth := fieldReg.contDiffAt (isOpen_ball.mem_nhds mem)
  have slope : ContDiffAt ℝ ∞ (gradient field) point :=
    (InnerProductSpace.toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp _
      (smooth.fderiv_right (by simp))
  have flux := (principalReg.contDiffAt (isOpen_ball.mem_nhds mem)).clm_apply slope
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.add _ ((potentialReg.contDiffAt (isOpen_ball.mem_nhds mem)).mul smooth)
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro index _
  exact (((EuclideanSpace.proj (𝕜 := ℝ) index).contDiff.contDiffAt.comp _ flux).fderiv_right
    (by simp)).clm_apply contDiffAt_const

theorem interior (dimension : 2 < dim) {principal : Vec dim → Vec dim →L[ℝ] Vec dim} {potential : Vec dim → ℝ}
    (principalReg : ContDiffOn ℝ ∞ principal (disk dim 3)) (potentialReg : ContDiffOn ℝ ∞ potential (disk dim 3))
    (symmetric : ∀ point ∈ disk dim 3, ∀ left right, inner ℝ (principal point left) right = inner ℝ left (principal point right))
    (elliptic : ∀ point ∈ disk dim 3, ∀ vec ≠ 0, 0 < inner ℝ (principal point vec) vec) (size : ℝ) :
    ∃ bound : ℝ, ∀ field : Vec dim → ℝ, ContDiffOn ℝ ∞ field (disk dim 3) →
      (∀ point ∈ disk dim 2, |field point| ≤ 1) →
      (∀ point ∈ disk dim 2, |residual principal potential field point| ≤ size) →
      (∀ point ∈ disk dim 2, ∀ other ∈ disk dim 2,
        |residual principal potential field point - residual principal potential field other| ≤
          size * ‖point - other‖ ^ (1 / 8 : ℝ)) → HolderJetBound (disk dim 1) 2 (1 / 8) bound field := by
  obtain ⟨extPrincipal, smoothPrincipal, eqPrincipal⟩ := localized principalReg
  obtain ⟨extPotential, smoothPotential, eqPotential⟩ := localized potentialReg
  obtain ⟨principalCap, principalJets⟩ := bounded_jets 1 smoothPrincipal
  obtain ⟨potentialCap, potentialJets⟩ := bounded_jets 0 smoothPotential
  let cap := max size (max principalCap potentialCap)
  have sub : closedBall (0 : Vec dim) 2 ⊆ disk dim 3 := closedBall_subset_ball (by norm_num)
  obtain ⟨lower, _, pos, _, coercive⟩ := CompactSchauderFieldBounds.finiteCompactEllipticity
    (isCompact_closedBall (0 : Vec dim) 2) (fun _ : Unit => principal)
    (fun _ => principalReg.continuousOn.mono sub) (fun _ point mem => elliptic point (sub mem))
  let measure := volume.restrict (disk dim 2)
  let : IsFiniteMeasure measure := ⟨by simpa [measure] using (measure_ball_lt_top (μ := (volume : Measure (Vec dim))) (x := 0) (r := 2))⟩
  let mass := eLpNorm (fun _ : Vec dim => (1 : ℝ)) 2 measure
  have finiteMass : mass ≠ ⊤ := (memLp_const (μ := measure) (p := 2) (1 : ℝ)).ne
  obtain ⟨bound, estimate⟩ := Proof.weak_trace_ball_smooth_l2_estimate dim dimension 0 2 lower cap mass.toReal (by norm_num) pos
  refine ⟨bound, ?_⟩
  intro field fieldReg sup loadBound loadOsc
  obtain ⟨load, loadSmooth, loadEq⟩ := localized (smooth_residual principalReg potentialReg fieldReg)
  let data : SmoothData dim := ⟨extPrincipal, extPotential, load, smoothPrincipal, smoothPotential, loadSmooth⟩
  have control : Control (disk dim 2) lower cap data := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro point mem left right
      change inner ℝ (extPrincipal point left) right = inner ℝ left (extPrincipal point right)
      rw [eqPrincipal mem]
      exact symmetric point (sub (ball_subset_closedBall mem)) left right
    · intro point mem vec
      change _ ≤ inner ℝ (extPrincipal point vec) vec
      rw [eqPrincipal mem]
      exact (coercive () point (ball_subset_closedBall mem) vec).1
    · exact SchauderJetFamilyBounds.increase_bound principalJets ((le_max_left ..).trans (le_max_right ..))
    · exact SchauderJetFamilyBounds.increase_bound potentialJets ((le_max_right ..).trans (le_max_right ..))
    · refine ⟨(loadSmooth.of_le (by simp)).contDiffOn, ?_, ?_⟩
      · intro degree allowed point mem
        have : degree = 0 := by omega
        subst degree
        simpa only [data, norm_iteratedFDeriv_zero, Real.norm_eq_abs, loadEq mem] using
          (loadBound point mem).trans (le_max_left size (max principalCap potentialCap))
      · intro point mem other otherMem
        simpa only [data, iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map,
          Real.norm_eq_abs, loadEq mem, loadEq otherMem] using
          (loadOsc point mem other otherMem).trans (mul_le_mul_of_nonneg_right (le_max_left size (max principalCap potentialCap))
            (Real.rpow_nonneg (norm_nonneg _) _))
  have classicalOn : ClassicalOn (disk dim 2) data field := by
    refine ⟨fieldReg.mono (ball_subset_ball (by norm_num)), ?_⟩
    intro point mem
    change -fieldDivergence _ point + extPotential point * field point = load point
    rw [loadEq mem, eqPotential mem]
    unfold residual fieldDivergence
    congr 2
    apply Finset.sum_congr rfl
    intro index _
    apply DFunLike.congr_fun _ (EuclideanSpace.single index 1)
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds mem] with pos hp
    change (extPrincipal pos (gradient field pos)) index = _
    rw [eqPrincipal hp]
  have meas : AEStronglyMeasurable field measure := (fieldReg.continuousOn.mono
    (show disk dim 2 ⊆ disk dim 3 from ball_subset_ball (by norm_num))).aestronglyMeasurable isOpen_ball.measurableSet
  have massBound : eLpNorm field 2 measure ≤ mass := eLpNorm_mono_ae meas
    ((ae_restrict_mem isOpen_ball.measurableSet).mono fun point mem => by simpa [Real.norm_eq_abs] using sup point mem)
  simpa only [show (2 : ℝ) / 2 = 1 by norm_num] using estimate data field control classicalOn
    (massBound.trans_eq (ENNReal.ofReal_toReal finiteMass).symm)

end Cartan.SmoothBallSchauderSupremum
