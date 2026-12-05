import Cartan.Spec.buffered_meridian_physical_chord
import Cartan.Lib.FoldedBufferSampleRecovery
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

noncomputable section

open Set Filter Function Asymptotics
open scoped Topology

namespace Cartan.Proof

open FoldedLiftChords FoldedCenterPreparation FoldedBufferRadialRecovery
  FoldedBufferSampleRecovery FoldedMeridianUndilation FoldedSquareTube FoldedSlice

private theorem chord_of_injective_derivative {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {mapping : E → F} {linear : E →L[ℝ] F} {base : E}
    (derivative : HasFDerivAt mapping linear base) (injective : Injective linear) :
    (fun other => other - base) =O[𝓝 base] (fun other => mapping other - mapping base) := by
  obtain ⟨bound, boundPos, lower⟩ := linear.toLinearMap.injective_iff_antilipschitz.mp injective
  have pos : 0 < (bound : ℝ) := by exact_mod_cast boundPos
  apply IsBigO.of_bound (2 * (bound : ℝ))
  filter_upwards [derivative.isLittleO.def (show 0 < (2 * (bound : ℝ))⁻¹ by positivity)] with other error
  have hlow : ‖other - base‖ ≤ (bound : ℝ) * ‖linear (other - base)‖ := by
    simpa only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe] using
      lower.le_mul_dist (other - base) 0
  have split : ‖linear (other - base)‖ ≤ ‖mapping other - mapping base‖ +
      ‖mapping other - mapping base - linear (other - base)‖ := by
    simpa only [sub_sub_cancel, add_comm] using
      norm_sub_le (mapping other - mapping base) (mapping other - mapping base - linear (other - base))
  have scaled := mul_le_mul_of_nonneg_left error (show 0 ≤ (bound : ℝ) by positivity)
  have cancel : (bound : ℝ) * (2 * (bound : ℝ))⁻¹ = 1 / 2 := by
    field_simp
  rw [← mul_assoc, cancel] at scaled
  linarith [hlow.trans (mul_le_mul_of_nonneg_left split pos.le)]

private theorem direction_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {size : ℕ} {mapping : E → Vec size} {base : E}
    (smooth : ContDiffAt ℝ 1 mapping base) (nonzero : mapping base ≠ 0) :
    ContDiffAt ℝ 1 (fun arg => direction (mapping arg)) base :=
  ((smooth.norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul smooth

private theorem stretch_regular (scale : ℝ) (point : Vec 4) :
    ContDiffAt ℝ 1 (FoldedMeridianUndilation.stretch scale) point := by
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff.contDiffAt
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).contDiff.contDiffAt
  · exact contDiffAt_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 2).contDiff.contDiffAt
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff.contDiffAt

private theorem nonaxial_regular (point : Vec 4) : ContDiffAt ℝ 1 nonaxial point := by
  apply (contDiffAt_piLp 2).mpr
  intro index
  fin_cases index
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 0).contDiff.contDiffAt
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 1).contDiff.contDiffAt
  · exact (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4) 3).contDiff.contDiffAt

private theorem round_chord {sectionMap : Field (Vec 4)} {site : ℝ × ℝ}
    (buffer : SectionBuffer sectionMap) (member : site ∈ chamber)
    (unit : ‖sectionMap site.1 site.2‖ = 1)
    (smooth : ContDiffAt ℝ 1 (uncurry sectionMap) site)
    (negative : deriv (fun beta => sectionMap beta site.2 2) site.1 < 0) :
    (fun other => other - site) =O[𝓝 site]
      (fun other => uncurry sectionMap other - uncurry sectionMap site) := by
  let round := uncurry sectionMap
  let axial : Vec 4 →L[ℝ] ℝ := EuclideanSpace.proj 2
  let entry := fun arg => axial (round arg)
  let chart := fun arg : ℝ × ℝ => (entry arg, arg.2)
  have entrySmooth : ContDiffAt ℝ 1 entry site := axial.contDiff.contDiffAt.comp site smooth
  let entryLinear := fderiv ℝ entry site
  have entryDeriv : HasStrictFDerivAt entry entryLinear site := entrySmooth.hasStrictFDerivAt (by norm_num)
  have radialDeriv : HasDerivAt (fun beta => sectionMap beta site.2 2)
      (entryLinear (1, 0)) site.1 := by
    have line : HasDerivAt (fun beta : ℝ => (beta, site.2)) (1, 0) site.1 :=
      (hasDerivAt_id site.1).prodMk (hasDerivAt_const site.1 site.2)
    exact HasFDerivAt.comp_hasDerivAt_of_eq site.1 entryDeriv.hasFDerivAt line Prod.mk.eta.symm
  have radialNe : entryLinear (1, 0) ≠ 0 := by rw [← radialDeriv.deriv]; exact negative.ne
  let chartLinear := entryLinear.prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have chartDeriv : HasStrictFDerivAt chart chartLinear site :=
    entryDeriv.prodMk (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt
  have chartBijective : Bijective chartLinear := by
    constructor
    · apply (injective_iff_map_eq_zero chartLinear).mpr
      intro vec zero
      have first : entryLinear vec = 0 := congrArg Prod.fst zero
      have second : vec.2 = 0 := congrArg Prod.snd zero
      have split : vec = vec.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [second]
      have firstZero : vec.1 = 0 := by
        rw [split, map_smul, smul_eq_mul] at first
        exact (mul_eq_zero.mp first).resolve_right radialNe
      exact Prod.ext firstZero second
    · intro target
      let coord := (target.1 - entryLinear (0, target.2)) / entryLinear (1, 0)
      refine ⟨(coord, target.2), Prod.ext ?_ rfl⟩
      change entryLinear (coord, target.2) = target.1
      have split : (coord, target.2) = coord • ((1, 0) : ℝ × ℝ) + (0, target.2) := by
        ext <;> simp
      rw [split, map_add, map_smul, smul_eq_mul, show coord = _ from rfl,
        div_mul_cancel₀ _ radialNe, sub_add_cancel]
  let equiv := (LinearEquiv.ofBijective chartLinear.toLinearMap chartBijective).toContinuousLinearEquiv
  have strict : HasStrictFDerivAt chart (equiv : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) site := chartDeriv
  let back := strict.localInverse chart equiv site
  have backAt : back (chart site) = site := strict.localInverse_apply_image
  have backDeriv : HasFDerivAt back (equiv.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (chart site) :=
    strict.to_localInverse.hasFDerivAt
  let roundChart := round ∘ back
  let roundLinear := (fderiv ℝ round site).comp (equiv.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))
  have roundDeriv : HasFDerivAt roundChart roundLinear (chart site) := by
    have derivAtBack : HasFDerivAt round (fderiv ℝ round site) (back (chart site)) := by
      rw [backAt]
      exact (smooth.differentiableAt one_ne_zero).hasFDerivAt
    exact derivAtBack.comp (chart site) backDeriv
  have firstDeriv : axial.comp roundLinear = ContinuousLinearMap.fst ℝ ℝ ℝ := by
    apply HasFDerivAt.unique ((axial.hasFDerivAt).comp (chart site) roundDeriv)
    apply (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq
    exact strict.eventually_right_inverse.mono (fun arg eq => congrArg Prod.fst eq)
  have betaMem : site.1 ∈ angles := ⟨member.1.1.le, member.1.2⟩
  have squareSmall : entry site ^ 2 < 1 := by
    apply lt_of_le_of_ne (square_le_one unit)
    exact fun eq => member.1.1.ne' (beta_zero_of_top buffer betaMem member.2 eq)
  have tripleNe : nonaxial (round site) ≠ 0 := by
    intro zero
    have first : round site 0 = 0 := congrArg (fun point : Vec 3 => point 0) zero
    have second : round site 1 = 0 := congrArg (fun point : Vec 3 => point 1) zero
    have last : round site 3 = 0 := congrArg (fun point : Vec 3 => point 2) zero
    have normEq := norm4_sq (round site)
    change ‖round site‖ = 1 at unit
    rw [unit, first, second, last] at normEq
    change round site 2 ^ 2 < 1 at squareSmall
    nlinarith
  let sliced := fun point => direction (nonaxial point)
  have sliceSmooth : ContDiffAt ℝ 1 sliced (roundChart (chart site)) := by
    change ContDiffAt ℝ 1 sliced (round (back (chart site)))
    rw [backAt]
    exact direction_regular (nonaxial_regular _) tripleNe
  let line := fun label : ℝ => (entry site, label)
  have lineAt : line site.2 = chart site := rfl
  have lineDeriv : HasDerivAt line (0, 1) site.2 :=
    (hasDerivAt_const site.2 (entry site)).prodMk (hasDerivAt_id site.2)
  have lineLimit : Tendsto line (𝓝 site.2) (𝓝 (chart site)) := lineDeriv.continuousAt
  have agree : (fun label => sliced (roundChart (line label))) =ᶠ[𝓝[labels] site.2]
      sliceAtSquare sectionMap (entry site ^ 2) := by
    have betaLimit : Tendsto (fun label => (back (line label)).1) (𝓝 site.2) (𝓝 site.1) := by
      have limit := continuous_fst.continuousAt.tendsto.comp (backDeriv.continuousAt.tendsto.comp lineLimit)
      change Tendsto (fun label => (back (line label)).1) (𝓝 site.2) (𝓝 (back (line site.2)).1) at limit
      rwa [lineAt, backAt] at limit
    have radialMem : ∀ᶠ label in 𝓝[labels] site.2, (back (line label)).1 ∈ angles := by
      rcases lt_or_eq_of_le member.1.2 with interior | edge
      · exact (betaLimit.eventually (Icc_mem_nhds member.1.1 interior)).filter_mono nhdsWithin_le_nhds
      · have edgeLimit : Tendsto (fun label : ℝ => (Real.pi / 2, label)) (𝓝 site.2) (𝓝 site) := by
          have limit := (continuous_const.prodMk continuous_id : Continuous
            (fun label : ℝ => (Real.pi / 2, label))).continuousAt.tendsto (x := site.2)
          rwa [show (Real.pi / 2, site.2) = site from Prod.ext edge.symm rfl] at limit
        have left := (edgeLimit.eventually strict.eventually_left_inverse).filter_mono
          (nhdsWithin_le_nhds (s := labels) (a := site.2))
        filter_upwards [left, self_mem_nhdsWithin] with label leftEq valid
        have chartEq : chart (Real.pi / 2, label) = line label := by
          apply Prod.ext
          · change sectionMap (Real.pi / 2) label 2 = sectionMap site.1 site.2 2
            rw [(axial_ends buffer valid).2, edge, (axial_ends buffer member.2).2]
          · rfl
        change back (chart (Real.pi / 2, label)) = (Real.pi / 2, label) at leftEq
        rw [chartEq] at leftEq
        rw [leftEq]
        exact ⟨by positivity, le_rfl⟩
    have right := (lineLimit.eventually strict.eventually_right_inverse).filter_mono
      (nhdsWithin_le_nhds (s := labels) (a := site.2))
    filter_upwards [radialMem, right, self_mem_nhdsWithin] with label betaValid rightEq valid
    change chart (back (line label)) = line label at rightEq
    have axialEq : sectionMap (back (line label)).1 (back (line label)).2 2 = entry site :=
      congrArg Prod.fst rightEq
    have labelEq : (back (line label)).2 = label := congrArg Prod.snd rightEq
    rw [labelEq] at axialEq
    change direction (nonaxial (sectionMap (back (line label)).1 (back (line label)).2)) = _
    rw [labelEq, ← slice_at_sample buffer betaValid valid, axialEq]
  obtain ⟨lower, lowerPos, speed⟩ := buffer.stretches
  have speedPos : 0 < ‖deriv (sliceAtSquare sectionMap (entry site ^ 2)) site.2‖ := by
    apply lowerPos.trans_le
    simpa only [parallelSlice, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] using
      (speed _ ⟨sq_nonneg _, squareSmall⟩ site.2 member.2 0 (by norm_num)).1
  have speedNe := norm_pos_iff.mp speedPos
  have labelUnique : UniqueDiffWithinAt ℝ labels site.2 :=
    uniqueDiffOn_Icc (by linarith [Real.pi_pos]) _ member.2
  have slicedDeriv : HasDerivAt (fun label => sliced (roundChart (line label)))
      (fderiv ℝ sliced (roundChart (chart site)) (roundLinear (0, 1))) site.2 :=
    HasFDerivAt.comp_hasDerivAt_of_eq site.2
      ((sliceSmooth.differentiableAt one_ne_zero).hasFDerivAt.comp _ roundDeriv) lineDeriv lineAt.symm
  have secondNe : roundLinear (0, 1) ≠ 0 := by
    have same := slicedDeriv.hasDerivWithinAt.congr_of_eventuallyEq_of_mem agree.symm member.2
    intro zero
    apply speedNe
    rw [← (differentiableAt_of_deriv_ne_zero speedNe).hasDerivAt.hasDerivWithinAt.derivWithin labelUnique,
      same.derivWithin labelUnique, zero, map_zero]
  have roundInjective : Injective roundLinear := by
    apply (injective_iff_map_eq_zero roundLinear).mpr
    intro vec zero
    have firstZero : vec.1 = 0 := by
      have eq := congrArg (fun linear : (ℝ × ℝ) →L[ℝ] ℝ => linear vec) firstDeriv
      change axial (roundLinear vec) = vec.1 at eq
      rw [zero, map_zero] at eq
      exact eq.symm
    have split : vec = vec.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp [firstZero]
    have secondZero : vec.2 = 0 := by
      rw [split, map_smul, smul_eq_zero] at zero
      exact zero.resolve_right secondNe
    exact Prod.ext firstZero secondZero
  have estimate := (chord_of_injective_derivative roundDeriv roundInjective).comp_tendsto
    chartDeriv.continuousAt.tendsto
  have backEstimate := backDeriv.isBigO_sub.comp_tendsto chartDeriv.continuousAt.tendsto
  have left := strict.eventually_left_inverse
  have combined := backEstimate.trans estimate
  apply combined.congr'
  · filter_upwards [left] with arg eq
    change back (chart arg) = arg at eq
    change back (chart arg) - back (chart site) = arg - site
    rw [eq, backAt]
  · filter_upwards [left] with arg eq
    change back (chart arg) = arg at eq
    change round (back (chart arg)) - round (back (chart site)) = round arg - round site
    rw [eq, backAt]

theorem buffered_meridian_physical_chord : Cartan.Spec.buffered_meridian_physical_chord := by
  intro sectionMap param positive buffer unit site member smooth negative
  let round := uncurry sectionMap
  let image := fun arg => physical param (round arg)
  let recoverRound := fun point => direction (FoldedMeridianUndilation.stretch (√param) point)
  have recoverEq (arg : ℝ × ℝ) (valid : arg ∈ chamber) : recoverRound (image arg) = round arg :=
    recover positive (unit arg valid)
  have imageSmooth : ContDiffAt ℝ 1 image site :=
    direction_regular ((stretch_regular _ _).comp site smooth) (stretch_ne_zero positive (unit site member))
  have recoverNe : FoldedMeridianUndilation.stretch (√param) (image site) ≠ 0 := by
    intro zero
    have eq := recoverEq site member
    change direction (FoldedMeridianUndilation.stretch (√param) (image site)) = round site at eq
    rw [zero, direction, smul_zero] at eq
    have normEq : ‖round site‖ = 1 := unit site member
    simp [← eq] at normEq
  have recoverSmooth : ContDiffAt ℝ 1 recoverRound (image site) :=
    direction_regular (stretch_regular _ _) recoverNe
  have upper := (recoverSmooth.differentiableAt one_ne_zero).isBigO_sub.comp_tendsto
    (imageSmooth.continuousAt.tendsto.mono_left nhdsWithin_le_nhds : Tendsto image (𝓝[chamber] site) _)
  have upper' : (fun arg => round arg - round site) =O[𝓝[chamber] site]
      (fun arg => image arg - image site) := by
    apply upper.congr' _ (EventuallyEq.rfl)
    filter_upwards [self_mem_nhdsWithin] with arg valid
    change recoverRound (image arg) - recoverRound (image site) = round arg - round site
    rw [recoverEq arg valid, recoverEq site member]
  have lower := (round_chord buffer member (unit site member) smooth negative).mono
    (nhdsWithin_le_nhds (s := chamber) (a := site))
  obtain ⟨bound, boundPos, estimate⟩ := isBigO_iff'.mp (lower.trans upper')
  rw [eventually_nhdsWithin_iff] at estimate
  obtain ⟨radius, radiusPos, boundAt⟩ := Metric.eventually_nhds_iff.mp estimate
  refine ⟨bound, boundPos, radius, radiusPos, fun other valid close => ?_⟩
  simpa only [dist_eq_norm, uncurry, physical_eq, image, round] using boundAt close valid

end Cartan.Proof
