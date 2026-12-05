import Cartan.Spec.cartan_binding_disk_inverse_graph
import Cartan.Lib.PolarDiagonalRecovery
import Cartan.Lib.PolarSectionReordering
import Cartan.Lib.FoldedGapSpectralRecovery
import Cartan.Lib.PhysicalChamberOrbitSigns
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.Proof

open BindingDiagonalTrace

private theorem mem_ball_zero {point : Vec 2} {radius : ℝ} :
    point ∈ Metric.ball 0 radius ↔ ‖point‖ < radius := by
  simp [Metric.mem_ball, dist_zero_right]

private abbrev liftPlane (point : Vec 2) : Vec 4 := !₂[point 0, point 1, 0, 0]

private def values (point : Vec 2) : Fin 3 → ℝ := Polar.eigenvalues (liftPlane point)

private theorem values_injective : Function.Injective values := by
  intro left right same
  have recover (point : Vec 2) : Polar.coordOfValues (values point) 0 0 = liftPlane point :=
    Polar.coordOfValues_eigenvalues (liftPlane point)
  have eq := (recover left).symm.trans ((congrArg (fun vals => Polar.coordOfValues vals 0 0) same).trans (recover right))
  exact PiLp.ext fun index => by
    fin_cases index
    · exact congrArg (fun coord : Vec 4 => coord 0) eq
    · exact congrArg (fun coord : Vec 4 => coord 1) eq

private theorem values_permute (perm : Equiv.Perm (Fin 3)) (point : Vec 2) :
    values (permute perm point) = values point ∘ perm := by
  have eq : liftPlane (permute perm point) = Polar.reorder (liftPlane point) perm 1 := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [permute, planePart, Polar.reorder]
  unfold values
  rw [eq, Polar.eigenvalues_reorder]

private theorem permute_norm (perm : Equiv.Perm (Fin 3)) (point : Vec 2) :
    ‖permute perm point‖ = ‖point‖ := by
  have norm_eq (arg : Vec 2) : ‖arg‖ ^ 2 = ∑ index, values arg index ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [values, Polar.eigenvalues, Fin.sum_univ_succ]
    have two : (√(2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have six : (√(6 : ℝ)) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
    field_simp
    ring_nf
    rw [two, six]
    ring
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_eq, norm_eq, values_permute]
  exact Equiv.sum_comp perm (fun index => values point index ^ 2)

private theorem regular_iff (point : Vec 2) : regularPair point ↔ Function.Injective (values point) := by
  have differences (index : Fin 3) :
      FoldedGapSpectralRecovery.differences (values point) index =
        (![2, 1, 1] index / √2) * gap (liftPlane point).ofLp index := by
    simpa [values, FoldedGapSpectralRecovery.planeGap, sliceGap, FoldedSlice.nonaxial,
      gap] using FoldedGapSpectralRecovery.differences_eq (liftPlane point) index
  have nonzero (index : Fin 3) := (FoldedGapSpectralRecovery.difference_scale_pos index).ne'
  have iff_gap (index : Fin 3) := show
      FoldedGapSpectralRecovery.differences (values point) index ≠ 0 ↔
        gap (liftPlane point).ofLp index ≠ 0 by
    rw [differences, mul_ne_zero_iff]
    simp [nonzero]
  rw [regularPair, show (∀ index : Fin 3, gap (![point 0, point 1, 0, 0] : Fin 4 → ℝ) index ≠ 0) ↔
      ∀ index : Fin 3, FoldedGapSpectralRecovery.differences (values point) index ≠ 0 from
    forall_congr' fun index => (iff_gap index).symm]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true, FoldedGapSpectralRecovery.differences,
    Matrix.cons_val_zero, Matrix.cons_val_succ, sub_ne_zero]
  constructor
  · rintro ⟨first, second, third⟩ row col eq
    fin_cases row <;> fin_cases col <;> first | rfl | contradiction | exact False.elim (by aesop)
  · intro inj
    exact ⟨fun eq => by simpa using inj eq, fun eq => by simpa using inj eq,
      fun eq => by simpa using inj eq⟩

private theorem plane_contDiff : ContDiff ℝ ∞ planePart := by
  apply contDiff_piLp' 2
  intro index
  fin_cases index <;> simp [planePart] <;> exact contDiff_piLp_apply 2

private abbrev polarMap (site : Vec 2) : Vec 2 := sourcePair (site 0) (site 1)

private theorem polar_smooth : ContDiff ℝ ∞ polarMap := by
  apply contDiff_piLp' 2
  intro index
  have first : ContDiff ℝ ∞ (fun site : Vec 2 => site 0) := contDiff_piLp_apply 2
  have second : ContDiff ℝ ∞ (fun site : Vec 2 => site 1) := contDiff_piLp_apply 2
  fin_cases index
  · exact first.sin.mul second.cos
  · exact first.sin.mul second.sin

private theorem polar_norm (beta label : ℝ) : ‖sourcePair beta label‖ = |Real.sin beta| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [sourcePair, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, add_zero, sq_abs]
  nlinarith [congrArg (fun value => Real.sin beta ^ 2 * value) (Real.sin_sq_add_cos_sq label)]

private theorem polar_det (site : Vec 2) :
    LinearMap.det (fderiv ℝ polarMap site).toLinearMap = Real.sin (site 0) * Real.cos (site 0) := by
  let first : Vec 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 0
  let second : Vec 2 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1
  have evalFirst : first site = site 0 := rfl
  have evalSecond : second site = site 1 := rfl
  have eqFirst : first.comp (fderiv ℝ polarMap site) =
      Real.cos (site 1) • (Real.cos (site 0) • first) +
        Real.sin (site 0) • (-Real.sin (site 1) • second) := by
    have rule := ((Real.hasDerivAt_sin (site 0)).comp_hasFDerivAt site first.hasFDerivAt).mul
      ((Real.hasDerivAt_cos (site 1)).comp_hasFDerivAt site second.hasFDerivAt)
    have expr : (⇑first ∘ polarMap) = (Real.sin ∘ ⇑first) * (Real.cos ∘ ⇑second) := by
      funext arg
      rfl
    exact ((first.hasFDerivAt.comp site (polar_smooth.differentiable (by simp) site).hasFDerivAt).fderiv).symm.trans
      (by rw [expr]; simpa only [Function.comp_apply, evalFirst, evalSecond, add_comm] using rule.fderiv)
  have eqSecond : second.comp (fderiv ℝ polarMap site) =
      Real.sin (site 1) • (Real.cos (site 0) • first) +
        Real.sin (site 0) • (Real.cos (site 1) • second) := by
    have rule := ((Real.hasDerivAt_sin (site 0)).comp_hasFDerivAt site first.hasFDerivAt).mul
      ((Real.hasDerivAt_sin (site 1)).comp_hasFDerivAt site second.hasFDerivAt)
    have expr : (⇑second ∘ polarMap) = (Real.sin ∘ ⇑first) * (Real.sin ∘ ⇑second) := by
      funext arg
      rfl
    exact ((second.hasFDerivAt.comp site (polar_smooth.differentiable (by simp) site).hasFDerivAt).fderiv).symm.trans
      (by rw [expr]; simpa only [Function.comp_apply, evalFirst, evalSecond, add_comm] using rule.fderiv)
  let basis := PiLp.basisFun 2 ℝ (Fin 2)
  rw [← LinearMap.det_toMatrix basis, Matrix.det_fin_two]
  have matrixFirst (index : Fin 2) :
      LinearMap.toMatrix basis basis (fderiv ℝ polarMap site).toLinearMap 0 index =
        (first.comp (fderiv ℝ polarMap site)) (basis index) := by
    simp [LinearMap.toMatrix_apply, basis, first]
  have matrixSecond (index : Fin 2) :
      LinearMap.toMatrix basis basis (fderiv ℝ polarMap site).toLinearMap 1 index =
        (second.comp (fderiv ℝ polarMap site)) (basis index) := by
    simp [LinearMap.toMatrix_apply, basis, second]
  rw [matrixFirst 0, matrixFirst 1, matrixSecond 0, matrixSecond 1, eqFirst, eqSecond]
  simp [basis, first, second, PiLp.basisFun_apply]
  nlinarith [congrArg (fun value => Real.sin (site 0) * Real.cos (site 0) * value)
    (Real.sin_sq_add_cos_sq (site 1))]

theorem cartan_binding_disk_inverse_graph : Cartan.Spec.cartan_binding_disk_inverse_graph := by
  intro physical scale scale_pos chart param
  obtain ⟨disk, disk_pos, chart_smooth, chart_laws⟩ := param.disk
  obtain ⟨agreementCap, agreementCap_pos, samples⟩ := param.samples
  let projection := planePart ∘ chart
  have origin : projection 0 = 0 := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [projection, param.center, planePart]
  have matrix_smooth : ContDiffOn ℝ ∞ projection (Metric.ball 0 disk) :=
    plane_contDiff.comp_contDiffOn chart_smooth
  have disk_zero : (0 : Vec 2) ∈ Metric.ball 0 disk := Metric.mem_ball_self disk_pos
  have matrix_at := matrix_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds disk_zero)
  have ax_origin : chart 0 2 = 1 := by simp [param.center]
  have ax_cont : ContinuousAt (fun point => chart point 2) 0 :=
    ((contDiff_piLp_apply 2 (𝕜 := ℝ) (E := fun _ : Fin 4 => ℝ) (i := (2 : Fin 4)) (n := ∞)).contDiffAt.comp 0
      (chart_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds disk_zero))).continuousAt
  have ax_event : ∀ᶠ point in 𝓝 0, 0 < chart point 2 :=
    ax_cont.eventually (lt_mem_nhds (show 0 < chart 0 2 by rw [ax_origin]; norm_num))
  have det_on : ContinuousOn (fun point => LinearMap.det (fderiv ℝ projection point).toLinearMap)
      (Metric.ball 0 disk) :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (matrix_smooth.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp))
  have det_origin : 0 < LinearMap.det (fderiv ℝ projection 0).toLinearMap := by
    change 0 < LinearMap.det (fderiv ℝ (planePart ∘ chart) 0).toLinearMap
    rw [param.differential]
    change 0 < LinearMap.det (scale • LinearMap.id : Vec 2 →ₗ[ℝ] Vec 2)
    simp [LinearMap.det_smul, pow_pos scale_pos]
  have det_event : ∀ᶠ point in 𝓝 0, 0 < LinearMap.det (fderiv ℝ projection point).toLinearMap :=
    (det_on.continuousAt (Metric.isOpen_ball.mem_nhds disk_zero)).eventually (lt_mem_nhds det_origin)
  have equivAt (point : Vec 2) (positive : 0 < LinearMap.det (fderiv ℝ projection point).toLinearMap) :
      ∃ equiv : Vec 2 ≃L[ℝ] Vec 2, (equiv : Vec 2 →L[ℝ] Vec 2) = fderiv ℝ projection point := by
    exact ⟨((fderiv ℝ projection point).toLinearMap.equivOfDetNeZero positive.ne').toContinuousLinearEquiv, rfl⟩
  obtain ⟨originEquiv, originEq⟩ := equivAt 0 det_origin
  have originDeriv : HasFDerivAt projection (originEquiv : Vec 2 →L[ℝ] Vec 2) 0 := by
    rw [originEq]
    exact (matrix_at.differentiableAt (by simp)).hasFDerivAt
  let localHome := matrix_at.toOpenPartialHomeomorph projection originDeriv (by simp)
  have home_apply (point : Vec 2) : localHome point = projection point := rfl
  have origin_source : (0 : Vec 2) ∈ localHome.source :=
    matrix_at.mem_toOpenPartialHomeomorph_source originDeriv (by simp)
  have origin_target : (0 : Vec 2) ∈ localHome.target := by
    simpa only [home_apply, origin] using localHome.map_source origin_source
  have inv_origin : localHome.symm 0 = 0 := by
    simpa only [home_apply, origin] using localHome.left_inv origin_source
  have source_event : ∀ᶠ point in 𝓝 (0 : Vec 2), point ∈ localHome.source ∧
      point ∈ Metric.ball 0 disk ∧ 0 < chart point 2 ∧
      0 < LinearMap.det (fderiv ℝ projection point).toLinearMap :=
    Filter.Eventually.and (localHome.open_source.mem_nhds origin_source)
      (Filter.Eventually.and (Metric.isOpen_ball.mem_nhds disk_zero) (ax_event.and det_event))
  obtain ⟨sourceRadius, source_pos, source_ball⟩ := Metric.mem_nhds_iff.mp source_event
  have source_data {point : Vec 2} (inside : ‖point‖ < sourceRadius) :=
    source_ball (mem_ball_zero.mpr inside)
  have target_event : ∀ᶠ point in 𝓝 (0 : Vec 2), point ∈ localHome.target ∧
      localHome.symm point ∈ Metric.ball 0 sourceRadius :=
    Filter.Eventually.and (localHome.open_target.mem_nhds origin_target)
      ((localHome.continuousAt_symm origin_target).eventually (by
        rw [inv_origin]
        exact Metric.ball_mem_nhds 0 source_pos))
  obtain ⟨radius, radius_pos, target_ball⟩ := Metric.mem_nhds_iff.mp target_event
  have target_data {point : Vec 2} (inside : ‖point‖ < radius) :=
    target_ball (mem_ball_zero.mpr inside)
  have inverse_source {point : Vec 2} (inside : ‖point‖ < radius) :
      ‖localHome.symm point‖ < sourceRadius := mem_ball_zero.mp (target_data inside).2
  have inverse_right {point : Vec 2} (inside : ‖point‖ < radius) :
      projection (localHome.symm point) = point := localHome.right_inv (target_data inside).1
  have source_inj {left right : Vec 2} (left_in : ‖left‖ < sourceRadius)
      (right_in : ‖right‖ < sourceRadius) (same : projection left = projection right) : left = right :=
    localHome.injOn (source_data left_in).1 (source_data right_in).1 same
  have source_laws {point : Vec 2} (inside : ‖point‖ < sourceRadius) :=
    chart_laws point (mem_ball_zero.mp (source_data inside).2.1)
  have perm_chart (point : Vec 4) (perm : Equiv.Perm (Fin 3)) :
      planePart (Polar.reorder point perm 1) = permute perm (planePart point) := by
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [permute, planePart, Polar.reorder, Polar.eigenvalues]
  have perm_matrix {point : Vec 2} (inside : ‖point‖ < sourceRadius) (perm : Equiv.Perm (Fin 3)) :
      projection (permute perm point) = permute perm (projection point) :=
    (congrArg planePart ((source_laws inside).2.1 perm)).trans (perm_chart _ _)
  have neg_matrix {point : Vec 2} (inside : ‖point‖ < sourceRadius) :
      projection (-point) = -projection point := by
    have eq := congrArg planePart (source_laws inside).2.2
    refine eq.trans ?_
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [projection, planePart]
  let height (point : Vec 2) := chart (localHome.symm point) 3
  have height_at {point : Vec 2} (inside : ‖point‖ < radius) : ContDiffAt ℝ ∞ height point := by
    have source := source_data (inverse_source inside)
    have smooth := matrix_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds source.2.1)
    obtain ⟨equiv, hequiv⟩ := equivAt _ source.2.2.2
    have deriv : HasFDerivAt localHome (equiv : Vec 2 →L[ℝ] Vec 2) (localHome.symm point) := by
      rw [hequiv]
      exact (smooth.differentiableAt (by simp)).hasFDerivAt
    have inv_smooth := localHome.contDiffAt_symm (target_data inside).1 deriv smooth
    exact (contDiff_piLp_apply 2 (i := (3 : Fin 4))).contDiffAt.comp point
      ((chart_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds source.2.1)).comp point inv_smooth)
  have graph_data {point : Vec 2} (inside : ‖point‖ < radius) :
      0 < 1 - ‖point‖ ^ 2 - height point ^ 2 ∧ graphPoint height point = chart (localHome.symm point) := by
    let sample := chart (localHome.symm point)
    have projection_eq : planePart sample = point := inverse_right inside
    have coord (index : Fin 2) : point index = (planePart sample) index := congrArg (fun arg : Vec 2 => arg index) projection_eq.symm
    have unit : ‖sample‖ = 1 := (source_laws (inverse_source inside)).1
    have axial : 0 < sample 2 := (source_data (inverse_source inside)).2.2.1
    have radicand : 1 - ‖point‖ ^ 2 - height point ^ 2 = sample 2 ^ 2 := by
      have sum := EuclideanSpace.real_norm_sq_eq sample
      rw [unit] at sum
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [Fin.sum_univ_succ, coord 0, coord 1, planePart] at sum ⊢
      change _ - _ - sample 3 ^ 2 = _
      linarith
    refine ⟨by rw [radicand]; positivity, ?_⟩
    have root : √(1 - ‖point‖ ^ 2 - height point ^ 2) = sample 2 := by
      rw [radicand, Real.sqrt_sq axial.le]
    apply PiLp.ext
    intro index
    fin_cases index <;> simp [graphPoint, root, coord 0, coord 1, planePart, height, sample]
  refine ⟨radius, radius_pos, height, ⟨fun point inside => (height_at (mem_ball_zero.mp inside)).contDiffWithinAt, ?_⟩, ?_⟩
  · intro point inside
    have inv_inside := inverse_source inside
    constructor
    · intro perm
      have pin : ‖permute perm point‖ < radius := by rwa [permute_norm]
      have hinv : localHome.symm (permute perm point) = permute perm (localHome.symm point) :=
        source_inj (inverse_source pin) (by rwa [permute_norm])
          (by rw [inverse_right pin, perm_matrix inv_inside perm, inverse_right inside])
      dsimp [height]
      rw [hinv, (source_laws inv_inside).2.1 perm]
      rfl
    · have pin : ‖-point‖ < radius := by rwa [norm_neg]
      have hinv : localHome.symm (-point) = -localHome.symm point :=
        source_inj (inverse_source pin) (by rwa [norm_neg])
          (by rw [inverse_right pin, neg_matrix inv_inside, inverse_right inside])
      dsimp [height]
      rw [hinv, (source_laws inv_inside).2.2]
      rfl
  · intro small small_pos
    have image_event : ∀ᶠ point in 𝓝 (0 : Vec 2), ‖projection point‖ < min small radius :=
      matrix_at.continuousAt.eventually (by
        rw [origin]
        filter_upwards [Metric.ball_mem_nhds (0 : Vec 2) (lt_min small_pos radius_pos)] with arg harg
        exact mem_ball_zero.mp harg)
    obtain ⟨delta, delta_pos, delta_ball⟩ := Metric.mem_nhds_iff.mp
      (image_event.and (Metric.ball_mem_nhds (0 : Vec 2) source_pos))
    let cap := min agreementCap (min (Real.pi / 2) delta)
    refine ⟨cap, lt_min agreementCap_pos (lt_min (by positivity) delta_pos), ?_⟩
    intro beta hb label hl
    have beta_cap : beta ∈ Ioo 0 agreementCap := ⟨hb.1, hb.2.trans_le (min_le_left _ _)⟩
    have beta_angle : beta ∈ Ioo 0 (Real.pi / 2) :=
      ⟨hb.1, hb.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    let source := sourcePair beta label
    have radius_sin := PhysicalChamberOrbitSigns.sin_beta_pos beta_angle
    have source_delta : source ∈ Metric.ball 0 delta := by
      rw [mem_ball_zero, polar_norm, abs_of_pos radius_sin]
      exact (Real.sin_le hb.1.le).trans_lt (hb.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have bounds := delta_ball source_delta
    have source_inside : ‖source‖ < sourceRadius := mem_ball_zero.mp bounds.2
    have target_inside : ‖projection source‖ < radius := bounds.1.trans_le (min_le_right _ _)
    have sample_eq : physical beta label = chart source := samples beta beta_cap label hl
    have source_regular : regularPair source := by
      intro index
      have pos := PhysicalChamberOrbitSigns.reference_gaps_pos beta_angle ⟨hl.1.le, hl.2⟩ index
      simpa [gap, source, sourcePair, PhysicalChamberOrbitChords.reference] using pos.ne'
    have target_regular : regularPair (projection source) := by
      rw [regular_iff]
      intro row col same
      have fix_values : values (projection source) ∘ Equiv.swap row col = values (projection source) := by
        funext index
        by_cases first : index = row
        · subst index; simpa using same.symm
        by_cases second : index = col
        · subst index; simpa using same
        simp [Equiv.swap_apply_of_ne_of_ne first second]
      have fixed : permute (Equiv.swap row col) source = source :=
        source_inj (by rwa [permute_norm]) source_inside (by
          rw [perm_matrix source_inside]
          exact values_injective ((values_permute _ _).trans fix_values))
      have fixed_values := (values_permute (Equiv.swap row col) source).symm.trans (congrArg values fixed)
      apply (regular_iff source).mp source_regular
      simpa only [Function.comp_apply, Equiv.swap_apply_left] using (congrFun fixed_values row).symm
    rw [show planePart (physical beta label) = projection source from congrArg planePart sample_eq]
    refine ⟨bounds.1.trans_le (min_le_left _ _), target_regular, ?_⟩
    let site : Vec 2 := !₂[beta, label]
    have polar_site : polarMap site = source := rfl
    have chart_event : (fun arg : Vec 2 => physical (arg 0) (arg 1)) =ᶠ[𝓝 site] (chart ∘ polarMap) := by
      have first : Continuous (fun arg : Vec 2 => arg 0) := (contDiff_piLp_apply 2 (𝕜 := ℝ) (n := ∞)).continuous
      have second : Continuous (fun arg : Vec 2 => arg 1) := (contDiff_piLp_apply 2 (𝕜 := ℝ) (n := ∞)).continuous
      filter_upwards [first.continuousAt.eventually (isOpen_Ioo.mem_nhds beta_cap),
        second.continuousAt.eventually (isOpen_Ioo.mem_nhds hl)] with arg ha hb
      exact samples _ ha _ hb
    have matrix_event : matrixSample physical =ᶠ[𝓝 site] (projection ∘ polarMap) :=
      chart_event.mono fun _ eq => congrArg planePart eq
    have local_smooth : ContDiffAt ℝ ∞ projection (polarMap site) := by
      rw [polar_site]
      exact matrix_smooth.contDiffAt (Metric.isOpen_ball.mem_nhds (source_data source_inside).2.1)
    refine ⟨((local_smooth.comp site polar_smooth.contDiffAt).of_le (by simp)).congr_of_eventuallyEq matrix_event,
      ?_, ?_, ?_⟩
    · rw [Filter.EventuallyEq.fderiv_eq matrix_event,
        fderiv_comp site (local_smooth.differentiableAt (by simp)) (polar_smooth.differentiable (by simp) site)]
      change 0 < LinearMap.det ((fderiv ℝ projection (polarMap site)).toLinearMap.comp (fderiv ℝ polarMap site).toLinearMap)
      rw [LinearMap.det_comp, polar_det, polar_site]
      exact mul_pos (source_data source_inside).2.2.2
        (mul_pos radius_sin (PhysicalChamberOrbitSigns.cos_beta_pos beta_angle))
    · rw [show planePart (physical beta label) = projection source from congrArg planePart sample_eq]
      have hs := (height_at target_inside).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
      have hnorm : ContDiffAt ℝ 2 (fun point : Vec 2 => ‖point‖ ^ 2) (projection source) :=
        (contDiff_norm_sq ℝ).contDiffAt
      have root := ((contDiffAt_const.sub hnorm).sub (hs.pow 2)).sqrt (graph_data target_inside).1.ne'
      apply contDiffAt_piLp' 2
      intro index
      fin_cases index
      · exact contDiffAt_piLp_apply 2
      · exact contDiffAt_piLp_apply 2
      · exact root
      · exact hs
    · have source_eventually : ∀ᶠ arg in 𝓝 site, polarMap arg ∈ Metric.ball 0 sourceRadius :=
        polar_smooth.continuous.continuousAt.eventually (Metric.isOpen_ball.mem_nhds
          (show polarMap site ∈ Metric.ball 0 sourceRadius from by rw [polar_site]; exact bounds.2))
      have target_eventually : ∀ᶠ arg in 𝓝 site, projection (polarMap arg) ∈ Metric.ball 0 radius :=
        (local_smooth.continuousAt.comp polar_smooth.continuous.continuousAt).eventually
          (Metric.isOpen_ball.mem_nhds (show projection (polarMap site) ∈ Metric.ball 0 radius from by
            rw [polar_site]; exact mem_ball_zero.mpr target_inside))
      filter_upwards [chart_event, matrix_event, source_eventually, target_eventually] with arg chart_eq matrix_eq src tgt
      have left : localHome.symm (projection (polarMap arg)) = polarMap arg :=
        localHome.left_inv (source_data (mem_ball_zero.mp src)).1
      have graph := (graph_data (mem_ball_zero.mp tgt)).2
      exact chart_eq.trans (by simp only [Function.comp_apply, matrix_eq, graph, left])

end Cartan.Proof
