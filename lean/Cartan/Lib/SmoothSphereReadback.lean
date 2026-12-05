import Cartan.Lib.CompactFirstJetSmoothing
import Cartan.Lib.EmbeddedSphereAmbientCoordinates
import Cartan.Lib.RoundSphereDiffeo
import Cartan.Lib.RoundSphereSimplyConnected
import Cartan.Lib.BoundarylessNeighborhoodInverse

noncomputable section

open Set Filter Metric Manifold
open scoped ContDiff Topology Manifold

namespace Cartan.SmoothSphereReadback

private theorem normalized_extension (dim : ℕ) : ∃ project : Vec dim → Vec dim,
    ContDiff ℝ ∞ project ∧ ∀ value, 1 / 2 ≤ ‖value‖ → project value = ‖value‖⁻¹ • value := by
  let bump : ContDiffBump (0 : Vec dim) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let project := fun value : Vec dim => (1 - bump value) • (‖value‖⁻¹ • value)
  refine ⟨project, contDiff_iff_contDiffAt.mpr (fun value => ?_), ?_⟩
  · by_cases equal : value = 0
    · subst value
      apply (contDiffAt_const (c := (0 : Vec dim))).congr_of_eventuallyEq
      filter_upwards [ball_mem_nhds (0 : Vec dim) bump.rIn_pos] with site member
      simp [project, bump.one_of_mem_closedBall (ball_subset_closedBall member)]
    · exact (contDiffAt_const.sub bump.contDiffAt).smul (((contDiffAt_norm ℝ equal).inv (norm_ne_zero_iff.mpr equal)).smul contDiffAt_id)
  · intro value far
    have outside : bump.rOut ≤ dist value 0 := by simpa [bump] using far
    simp [project, bump.zero_of_le_dist outside]

private theorem inverse_regular {dim : ℕ} {perturb : Vec dim → Vec dim} (regular : ContDiff ℝ 1 perturb)
    (small : ∀ point, ‖fderiv ℝ perturb point‖ ≤ 1 / 2) :
    ∃ transform : Vec dim ≃ₜ Vec dim, ContDiff ℝ 1 transform ∧ ContDiff ℝ 1 transform.symm ∧
      ∀ point, transform point = point + perturb point := by
  obtain ⟨transform, agrees⟩ := RoundVar.exists_homeomorph_of_small_fderiv (regular.differentiable one_ne_zero) small
  have reg : ContDiff ℝ 1 transform := agrees ▸ contDiff_id.add regular
  have deriv (point) : fderiv ℝ transform point = ContinuousLinearMap.id ℝ (Vec dim) + fderiv ℝ perturb point := by
    rw [agrees]
    exact ((hasFDerivAt_id point).add (regular.differentiable one_ne_zero point).hasFDerivAt).fderiv
  have injective (point) : Function.Injective (fderiv ℝ transform point) := by
    rw [deriv]
    apply (injective_iff_map_eq_zero _).mpr
    intro vector zero
    change vector + fderiv ℝ perturb point vector = 0 at zero
    have size := (fderiv ℝ perturb point).le_opNorm vector
    rw [eq_neg_of_add_eq_zero_right zero, norm_neg] at size
    have upper := mul_le_mul_of_nonneg_right (small point) (norm_nonneg vector)
    exact norm_eq_zero.mp (by linarith [norm_nonneg vector])
  let iso := fun point => (LinearEquiv.ofBijective (fderiv ℝ transform point).toLinearMap
    ⟨injective point, LinearMap.surjective_of_injective (f := (fderiv ℝ transform point).toLinearMap) (injective point)⟩).toContinuousLinearEquiv
  exact ⟨transform, reg, transform.contDiff_symm (f₀' := iso) (fun point => (reg.differentiable one_ne_zero point).hasFDerivAt) reg,
    congrFun agrees⟩

theorem smooth_readback {dim : ℕ} {position : Sphere dim → Sphere (dim+1)}
    (embedding : IsSmoothEmbedding (𝓡 dim) (𝓡 (dim+1)) 2 position) :
    ∃ (back : Vec (dim+2) → Vec (dim+1)) (forward : Vec (dim+1) → Vec (dim+2))
      (transform : Vec (dim+1) ≃ₜ Vec (dim+1)),
      ContDiff ℝ ∞ back ∧ ContDiff ℝ 1 forward ∧ ContDiff ℝ 1 transform ∧ ContDiff ℝ 1 transform.symm ∧
      ∀ source, back (position source).val = transform source.val ∧ ‖transform source.val‖ = 1 ∧
        forward (transform source.val) = (position source).val := by
  obtain ⟨encode, decode, encReg, encComp, decReg, decComp, laws⟩ := EmbeddedSphereAmbientCoordinates.ambient_pair embedding
  obtain ⟨project, projectReg, projectEq⟩ := normalized_extension (dim+1)
  let region := tsupport encode ∪ sphere (0 : Vec (dim+1)) 1
  have regionCompact : IsCompact region := encComp.union (isCompact_sphere _ _)
  let _ := isCompact_iff_compactSpace.mp regionCompact
  let sample := fun base : region => encode base.val
  have sampleCont : Continuous sample := encReg.continuous.comp continuous_subtype_val
  let site := region × Vec (dim+1) × (Vec (dim+2) →L[ℝ] Vec (dim+1))
  let difference := fun arg : site => ((fderiv ℝ project arg.2.1).comp arg.2.2 -
    (fderiv ℝ project (decode (sample arg.1))).comp (fderiv ℝ decode (sample arg.1))).comp (fderiv ℝ encode arg.1.val)
  have projCont := projectReg.continuous_fderiv (by simp)
  have differenceCont : Continuous difference := by
    exact (((projCont.comp (continuous_fst.comp continuous_snd)).clm_comp (continuous_snd.comp continuous_snd)).sub
      ((projCont.comp (decReg.continuous.comp (sampleCont.comp continuous_fst))).clm_comp
        ((decReg.continuous_fderiv one_ne_zero).comp (sampleCont.comp continuous_fst)))).clm_comp
      ((encReg.continuous_fderiv one_ne_zero).comp (continuous_subtype_val.comp continuous_fst))
  let condition := fun (base : region) value linear => dist value (decode (sample base)) < 1 / 2 ∧
    ‖difference (base, value, linear)‖ < 1 / 2
  obtain ⟨approx, approxReg, good⟩ := CompactFirstJetSmoothing.neighborhood_of_firstJet decReg decComp sampleCont
    (condition := condition) (by
      intro base
      have valueCont : Continuous (fun arg : site => dist arg.2.1 (decode (sample arg.1))) :=
        (continuous_fst.comp continuous_snd).dist (decReg.continuous.comp (sampleCont.comp continuous_fst))
      apply Filter.Eventually.and (valueCont.continuousAt.eventually_lt_const (by simp))
        (differenceCont.norm.continuousAt.eventually_lt_const ?_)
      simp [difference])
  let back := project ∘ approx
  let original := project ∘ decode
  let perturb := (back - original) ∘ encode
  have backReg : ContDiff ℝ ∞ back := projectReg.comp approxReg
  have originalReg : ContDiff ℝ 1 original := (projectReg.of_le (by simp)).comp decReg
  have deltaReg : ContDiff ℝ 1 (back - original) := (backReg.of_le (by simp)).sub originalReg
  have perturbReg : ContDiff ℝ 1 perturb := deltaReg.comp encReg
  have small (point) : ‖fderiv ℝ perturb point‖ ≤ 1 / 2 := by
    rw [show perturb = (back - original) ∘ encode from rfl, fderiv_comp _ (deltaReg.differentiable one_ne_zero _) (encReg.differentiable one_ne_zero _)]
    by_cases member : point ∈ region
    · rw [fderiv_sub (backReg.differentiable (by simp) _) (originalReg.differentiable one_ne_zero _),
        show back = project ∘ approx from rfl, fderiv_comp _ (projectReg.differentiable (by simp) _) (approxReg.differentiable (by simp) _),
        show original = project ∘ decode from rfl, fderiv_comp _ (projectReg.differentiable (by simp) _) (decReg.differentiable one_ne_zero _)]
      exact (good ⟨point, member⟩).2.le
    · have outside : point ∉ tsupport encode := fun h => member (Or.inl h)
      rw [fderiv_of_notMem_tsupport ℝ outside]
      simp
  obtain ⟨transform, transReg, revReg, eqn⟩ := inverse_regular perturbReg small
  refine ⟨back, encode ∘ transform.symm, transform, backReg, encReg.comp revReg, transReg, revReg, fun source => ?_⟩
  have normOne := mem_sphere_zero_iff_norm.mp source.property
  have decodes := (laws source).2
  have encodes := (laws source).1
  have originalAt : original (position source).val = source.val := by
    simp [original, decodes, projectEq _ (by linarith : 1 / 2 ≤ ‖source.val‖), normOne]
  have agrees : transform source.val = back (position source).val := by
    rw [eqn]; change source.val + (back (encode source.val) - original (encode source.val)) = _
    rw [encodes, originalAt]; abel
  have close := (good ⟨source.val, Or.inr source.property⟩).1
  change dist (approx (encode source.val)) (decode (encode source.val)) < 1 / 2 at close
  rw [encodes, decodes] at close
  have far : 1 / 2 ≤ ‖approx (position source).val‖ := by
    have reverse := norm_sub_norm_le source.val (approx (position source).val)
    rw [← dist_eq_norm, dist_comm] at reverse
    linarith
  refine ⟨agrees.symm, ?_, ?_⟩
  · rw [agrees]; change ‖project (approx (position source).val)‖ = 1
    rw [projectEq _ far]
    exact RoundTopology.norm_radialProj (by intro h; rw [h, norm_zero] at far; linarith)
  · simpa only [Function.comp_apply, transform.symm_apply_apply] using encodes

theorem sphere_surjective {dim : ℕ} (dimension : 2 ≤ dim) (transform : Vec (dim+1) ≃ₜ Vec (dim+1))
    (regular : ContDiff ℝ 1 transform) (inverseReg : ContDiff ℝ 1 transform.symm)
    (unit : ∀ source : Sphere dim, ‖transform source.val‖ = 1) :
    ∀ target : Sphere dim, ∃ source : Sphere dim, transform source.val = target.val := by
  let _ := RoundTopology.simplyConnectedSpace_sphere_of_two_le dimension
  let sphereMap : Sphere dim → Sphere dim := fun source => ⟨transform source.val, mem_sphere_zero_iff_norm.mpr (unit source)⟩
  let inclusion := EmbeddedSphereAmbientCoordinates.coe_embedding (dimension := dim)
  have reg : ContMDiff (𝓡 dim) (𝓡 dim) 1 sphereMap := (regular.contMDiff.comp inclusion.contMDiff).codRestrict_sphere _
  let read := transform.symm ∘ (Subtype.val : Sphere dim → Vec (dim+1))
  have readReg : ContMDiff (𝓡 dim) 𝓘(ℝ, Vec (dim+1)) 1 read := inverseReg.contMDiff.comp inclusion.contMDiff
  have rank (point) : Function.Injective (mfderiv (𝓡 dim) (𝓡 dim) sphereMap point) := by
    have eqn : read ∘ sphereMap = Subtype.val := funext fun source => transform.symm_apply_apply source.val
    have chain := mfderiv_comp point (readReg.mdifferentiableAt one_ne_zero) (reg.mdifferentiableAt one_ne_zero)
    rw [eqn] at chain
    intro first second equal
    apply inclusion.isImmersion.mfderiv_injective one_ne_zero point
    rw [chain]
    exact congrArg (mfderiv (𝓡 dim) 𝓘(ℝ, Vec (dim+1)) read (sphereMap point)) equal
  have openMap : IsOpenMap sphereMap := isOpenMap_iff_nhds_le.mpr fun point =>
    (BoundarylessNeighborhoodInverse.map_nhds_of_full_rank (reg point) (rank point) rfl).ge
  have closedOpen : IsClopen (range sphereMap) := ⟨(isCompact_range reg.continuous).isClosed, openMap.isOpen_range⟩
  have onto := Set.range_eq_univ.mp (closedOpen.eq_univ (range_nonempty _))
  intro target
  obtain ⟨source, eqn⟩ := onto target
  exact ⟨source, congrArg Subtype.val eqn⟩

end Cartan.SmoothSphereReadback
