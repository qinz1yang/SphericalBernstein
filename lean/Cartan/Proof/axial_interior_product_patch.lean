import Cartan.Spec.axial_interior_product_patch
import Cartan.Lib.AxialMeridianLiftSet

noncomputable section

open Set Filter Topology Metric
open scoped ContDiff InnerProductSpace

namespace Cartan.AxialInteriorProductPatch

open Cartan.Round Cartan.Axial Cartan.AxialMeridianStretch Cartan.AxialMeridianLiftSet

/-! ### Embeddings from continuous left inverses on the image -/

theorem isEmbedding_of_leftInvOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {f : E → F} {D : Set E} (g : F → E) (hf : ContinuousOn f D) (hg : ContinuousOn g (f '' D))
    (hgf : ∀ x ∈ D, g (f x) = x) : IsEmbedding (fun x : D => f x) := by
  let f' : D → f '' D := fun x => ⟨f x, mem_image_of_mem f x.2⟩
  have hf' : Continuous f' := hf.domRestrict.subtype_mk _
  have hg' : Continuous (fun y : f '' D => g y) := hg.domRestrict
  have hcomp : (fun y : f '' D => g y) ∘ f' = Subtype.val := funext fun x => hgf x x.2
  have hind : IsInducing f' := IsInducing.of_comp hf' hg' (hcomp ▸ IsInducing.subtypeVal)
  refine ⟨IsInducing.subtypeVal.comp hind, fun a b hab => Subtype.ext ?_⟩
  have h := congrArg g hab
  rwa [hgf a a.2, hgf b b.2] at h

theorem exists_leftInvOn {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] [Inhabited E]
    {f : E → F} {D : Set E} (he : IsEmbedding (fun x : D => f x)) :
    ∃ g : F → E, ContinuousOn g (f '' D) ∧ ∀ x ∈ D, g (f x) = x := by
  classical
  let h := he.toHomeomorph
  have hrange : range (fun x : D => f x) = f '' D := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_image_of_mem f x.2
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
  let g : F → E := fun y => if hy : y ∈ range (fun x : D => f x) then (h.symm ⟨y, hy⟩ : E) else default
  refine ⟨g, ?_, ?_⟩
  · rw [← hrange, continuousOn_iff_continuous_domRestrict]
    have heq : (range (fun x : D => f x)).domRestrict g = fun y => (h.symm y : E) := by
      funext y
      change g y = _
      simp only [g]
      rw [dif_pos y.2]
    rw [heq]
    exact continuous_subtype_val.comp h.symm.continuous
  · intro x hx
    have hy : f x ∈ range (fun x : D => f x) := ⟨⟨x, hx⟩, rfl⟩
    simp only [g, dif_pos hy]
    exact congrArg Subtype.val (he.toHomeomorph_symm_apply ⟨x, hx⟩)

theorem fderiv_injective_of_comp {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {h : E → G} {x : E} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g (f x)) (heq : g ∘ f =ᶠ[𝓝 x] h)
    (hh : Function.Injective (fderiv ℝ h x)) : Function.Injective (fderiv ℝ f x) := by
  have hcomp : fderiv ℝ h x = (fderiv ℝ g (f x)).comp (fderiv ℝ f x) := by
    rw [← heq.fderiv_eq, fderiv_comp x hg hf]
  intro a b hab
  apply hh
  rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]

theorem fderiv_injective_of_pair {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : E → F} {g1 : F → G} {g2 : F → H} {h1 : E → G} {h2 : E → H} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg1 : DifferentiableAt ℝ g1 (f x))
    (hg2 : DifferentiableAt ℝ g2 (f x)) (heq1 : g1 ∘ f =ᶠ[𝓝 x] h1) (heq2 : g2 ∘ f =ᶠ[𝓝 x] h2)
    (hh : ∀ a b, fderiv ℝ h1 x a = fderiv ℝ h1 x b → fderiv ℝ h2 x a = fderiv ℝ h2 x b → a = b) :
    Function.Injective (fderiv ℝ f x) := by
  have c1 : fderiv ℝ h1 x = (fderiv ℝ g1 (f x)).comp (fderiv ℝ f x) := by
    rw [← heq1.fderiv_eq, fderiv_comp x hg1 hf]
  have c2 : fderiv ℝ h2 x = (fderiv ℝ g2 (f x)).comp (fderiv ℝ f x) := by
    rw [← heq2.fderiv_eq, fderiv_comp x hg2 hf]
  intro a b hab
  apply hh a b
  · rw [c1, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]
  · rw [c2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hab]

/-! ### The gnomonic fiber chart -/

section Fiber

variable {m : ℕ}

def unitLast : Space 1 := EuclideanSpace.single 0 1

theorem unitLast_norm : ‖unitLast‖ = 1 := by simp [unitLast]

theorem unitLast_zero : unitLast 0 = 1 := by simp [unitLast]

theorem eq_smul_unitLast (b : Space 1) : b = b 0 • unitLast := by
  ext i
  fin_cases i
  simp [unitLast]

def gnomon (v : Space m) : Space (m + 1) :=
  (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • (blocks m 1).symm (v, unitLast)

def ungnomon (w : Space (m + 1)) : Space m := ((blocks m 1 w).2 0)⁻¹ • (blocks m 1 w).1

theorem gnomon_blocks (v : Space m) :
    blocks m 1 (gnomon v) = ((Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • v, (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ • unitLast) := by
  simp [gnomon]

theorem gnomon_scale_pos (v : Space m) : 0 < (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹ := by
  have : 0 < 1 + ‖v‖ ^ 2 := by positivity
  exact inv_pos.mpr (Real.sqrt_pos.mpr this)

theorem norm_gnomon (v : Space m) : ‖gnomon v‖ = 1 := by
  have hsq := blocks_norm_sq (left := m) (right := 1) (gnomon v)
  rw [gnomon_blocks] at hsq
  have hpos : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hs : Real.sqrt (1 + ‖v‖ ^ 2) ^ 2 = 1 + ‖v‖ ^ 2 := Real.sq_sqrt hpos.le
  have hsp : 0 < Real.sqrt (1 + ‖v‖ ^ 2) := Real.sqrt_pos.mpr hpos
  rw [norm_smul, norm_smul, unitLast_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsp)] at hsq
  have h1 : ‖gnomon v‖ ^ 2 = 1 := by
    rw [hsq]
    field_simp
    nlinarith [hs]
  have h2 := norm_nonneg (gnomon v)
  nlinarith [h1, h2]

theorem ungnomon_gnomon (v : Space m) : ungnomon (gnomon v) = v := by
  have hp := gnomon_scale_pos v
  simp only [ungnomon, gnomon_blocks, PiLp.smul_apply, unitLast_zero, smul_eq_mul, mul_one]
  rw [smul_smul, inv_mul_cancel₀ hp.ne', one_smul]

theorem gnomon_zero : gnomon (0 : Space m) = (blocks m 1).symm (0, unitLast) := by
  simp [gnomon]

theorem gnomon_ungnomon {w : Space (m + 1)} (hw : ‖w‖ = 1) (hpos : 0 < (blocks m 1 w).2 0) :
    gnomon (ungnomon w) = w := by
  set s := (blocks m 1 w).2 0 with hs_def
  set a := (blocks m 1 w).1 with ha_def
  have hsq := blocks_norm_sq (left := m) (right := 1) w
  have hb : (blocks m 1 w).2 = s • unitLast := eq_smul_unitLast _
  have hbn : ‖(blocks m 1 w).2‖ = s := by
    rw [hb, norm_smul, unitLast_norm, mul_one, Real.norm_eq_abs, abs_of_pos hpos]
  rw [hw, hbn] at hsq
  have hnorm : ‖ungnomon w‖ ^ 2 = s⁻¹ ^ 2 * ‖a‖ ^ 2 := by
    simp only [ungnomon, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rfl
  have hroot : Real.sqrt (1 + ‖ungnomon w‖ ^ 2) = s⁻¹ := by
    rw [hnorm]
    have : 1 + s⁻¹ ^ 2 * ‖a‖ ^ 2 = s⁻¹ ^ 2 := by
      field_simp
      linarith
    rw [this, Real.sqrt_sq (inv_pos.mpr hpos).le]
  apply (blocks m 1).injective
  rw [gnomon_blocks, hroot, inv_inv]
  apply Prod.ext
  · simp only [ungnomon, smul_smul]
    rw [← hs_def, mul_inv_cancel₀ hpos.ne', one_smul]
  · exact hb.symm

theorem gnomon_smooth : ContDiff ℝ ∞ (gnomon (m := m)) := by
  have h1 : ContDiff ℝ ∞ (fun v : Space m => 1 + ‖v‖ ^ 2) := contDiff_const.add (contDiff_norm_sq ℝ)
  have h2 : ContDiff ℝ ∞ (fun v : Space m => Real.sqrt (1 + ‖v‖ ^ 2)) :=
    h1.sqrt (fun v => by positivity)
  have h3 : ContDiff ℝ ∞ (fun v : Space m => (Real.sqrt (1 + ‖v‖ ^ 2))⁻¹) :=
    h2.inv (fun v => (Real.sqrt_pos.mpr (by positivity)).ne')
  exact h3.smul ((blocks m 1).symm.contDiff.comp (contDiff_id.prodMk contDiff_const))

def lastBlock (w : Space (m + 1)) : ℝ := (blocks m 1 w).2 0

theorem lastBlock_contDiff : ContDiff ℝ ∞ (lastBlock (m := m)) :=
  (EuclideanSpace.proj (0 : Fin 1)).contDiff.comp (contDiff_snd.comp (blocks m 1).contDiff)

theorem ungnomon_smooth {w : Space (m + 1)} (hw : lastBlock w ≠ 0) :
    ContDiffAt ℝ ∞ (ungnomon (m := m)) w := by
  have h1 : ContDiffAt ℝ ∞ (fun w : Space (m + 1) => (lastBlock w)⁻¹) w :=
    lastBlock_contDiff.contDiffAt.inv hw
  exact h1.smul (contDiff_fst.comp (blocks m 1).contDiff).contDiffAt

def rotation (direction : Space (m + 1)) : Space (m + 1) ≃ₗᵢ[ℝ] Space (m + 1) :=
  (ℝ ∙ ((blocks m 1).symm (0, unitLast) - direction))ᗮ.reflection

def fiberChart (direction : Space (m + 1)) (v : Space m) : Space (m + 1) :=
  rotation direction (gnomon v)

def fiberInverse (direction : Space (m + 1)) (w : Space (m + 1)) : Space m :=
  ungnomon ((rotation direction).symm w)

def fiberRegion (direction : Space (m + 1)) : Set (Space (m + 1)) :=
  {w | 0 < lastBlock ((rotation direction).symm w)}

theorem fiberChart_zero {direction : Space (m + 1)} (hu : ‖direction‖ = 1) :
    fiberChart direction 0 = direction := by
  have hn : ‖(blocks m 1).symm (0, unitLast)‖ = ‖direction‖ := by
    rw [hu]
    have := blocks_norm_sq (left := m) (right := 1) ((blocks m 1).symm (0, unitLast))
    rw [ContinuousLinearEquiv.apply_symm_apply] at this
    simp only [norm_zero, unitLast_norm] at this
    nlinarith [norm_nonneg ((blocks m 1).symm (0, unitLast))]
  rw [fiberChart, gnomon_zero, rotation]
  exact Submodule.reflection_sub hn

theorem fiberChart_smooth (direction : Space (m + 1)) : ContDiff ℝ ∞ (fiberChart direction) :=
  (rotation direction).toContinuousLinearEquiv.contDiff.comp gnomon_smooth

theorem norm_fiberChart (direction : Space (m + 1)) (v : Space m) : ‖fiberChart direction v‖ = 1 := by
  rw [fiberChart, LinearIsometryEquiv.norm_map, norm_gnomon]

theorem fiberInverse_fiberChart (direction : Space (m + 1)) (v : Space m) :
    fiberInverse direction (fiberChart direction v) = v := by
  rw [fiberInverse, fiberChart, LinearIsometryEquiv.symm_apply_apply, ungnomon_gnomon]

theorem fiberRegion_open (direction : Space (m + 1)) : IsOpen (fiberRegion direction) :=
  isOpen_lt continuous_const
    (lastBlock_contDiff.continuous.comp (rotation direction).symm.continuous)

theorem fiberInverse_smooth {direction w : Space (m + 1)} (hw : w ∈ fiberRegion direction) :
    ContDiffAt ℝ ∞ (fiberInverse direction) w :=
  (ungnomon_smooth (ne_of_gt hw)).comp w
    (rotation direction).symm.toContinuousLinearEquiv.contDiff.contDiffAt

theorem fiberChart_mem_region (direction : Space (m + 1)) (v : Space m) :
    fiberChart direction v ∈ fiberRegion direction := by
  change 0 < lastBlock ((rotation direction).symm (rotation direction (gnomon v)))
  rw [LinearIsometryEquiv.symm_apply_apply, lastBlock, gnomon_blocks]
  simp only [PiLp.smul_apply, unitLast_zero, smul_eq_mul, mul_one]
  exact gnomon_scale_pos v

theorem fiberChart_image (direction : Space (m + 1)) :
    fiberChart direction '' univ = sphere 0 1 ∩ fiberRegion direction := by
  ext w
  constructor
  · rintro ⟨v, -, rfl⟩
    exact ⟨mem_sphere_zero_iff_norm.mpr (norm_fiberChart direction v), fiberChart_mem_region direction v⟩
  · rintro ⟨hw, hr⟩
    refine ⟨fiberInverse direction w, mem_univ _, ?_⟩
    have hn : ‖(rotation direction).symm w‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map]; exact mem_sphere_zero_iff_norm.mp hw
    rw [fiberChart, fiberInverse, gnomon_ungnomon hn hr, LinearIsometryEquiv.apply_symm_apply]

theorem fiberChart_fderiv_injective (direction : Space (m + 1)) (v : Space m) :
    Function.Injective (fderiv ℝ (fiberChart direction) v) := by
  apply fderiv_injective_of_comp (g := fiberInverse direction) (h := id)
    ((fiberChart_smooth direction).differentiable (by simp) v)
    ((fiberInverse_smooth (fiberChart_mem_region direction v)).differentiableAt (by simp))
  · exact Eventually.of_forall fun x => fiberInverse_fiberChart direction x
  · rw [fderiv_id]
    exact fun a b h => h

theorem fiber_at {direction : Space (m + 1)} (hu : ‖direction‖ = 1) :
    (⟨fiberChart direction, 0⟩ : Patch m (m + 1)).At (sphere 0 1) direction := by
  refine ⟨fiberChart_zero hu, univ, mem_univ _, isOpen_univ, (fiberChart_smooth direction).contDiffOn,
    fun v _ => fiberChart_fderiv_injective direction v, ?_, fiberRegion direction,
    fiberRegion_open direction, ?_⟩
  · apply isEmbedding_of_leftInvOn (fiberInverse direction)
      (fiberChart_smooth direction).continuous.continuousOn
    · rintro _ ⟨v, -, rfl⟩
      exact (fiberInverse_smooth (fiberChart_mem_region direction v)).continuousAt.continuousWithinAt
    · intro v _
      exact fiberInverse_fiberChart direction v
  · exact fiberChart_image direction

end Fiber

/-! ### Recovering source point and direction from a lifted point -/

section Recover

variable {k : ℕ}

def frontBlock (z : Space (k + 6)) : Space k := (blocks k 6 z).1

def sourceOf (z : Space (k + 6)) : Space 7 := recover k (fold k z)

def directionOf (z : Space (k + 6)) : Space k := ‖frontBlock z‖⁻¹ • frontBlock z

def goodRegion (k : ℕ) : Set (Space (k + 6)) :=
  {z | frontBlock z ≠ 0 ∧ valid (factor k)⁻¹ (fold k z).1}

theorem frontBlock_contDiff : ContDiff ℝ ∞ (frontBlock (k := k)) :=
  contDiff_fst.comp (blocks k 6).contDiff

theorem goodRegion_open : IsOpen (goodRegion k) :=
  (isOpen_ne_fun frontBlock_contDiff.continuous continuous_const).inter
    (valid_open.preimage (fold_continuous k))

theorem fold_smooth {z : Space (k + 6)} (hz : frontBlock z ≠ 0) : ContDiffAt ℝ ∞ (fold k) z :=
  ((contDiffAt_norm ℝ hz).comp z frontBlock_contDiff.contDiffAt).prodMk
    (contDiff_snd.comp (blocks k 6).contDiff).contDiffAt

theorem sourceOf_smooth {z : Space (k + 6)} (hz : z ∈ goodRegion k) : ContDiffAt ℝ ∞ (sourceOf (k := k)) z :=
  (recover_smooth hz.2).comp z (fold_smooth hz.1)

theorem directionOf_smooth {z : Space (k + 6)} (hz : frontBlock z ≠ 0) :
    ContDiffAt ℝ ∞ (directionOf (k := k)) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z : Space (k + 6) => ‖frontBlock z‖) z :=
    (contDiffAt_norm ℝ hz).comp z frontBlock_contDiff.contDiffAt
  exact (h1.inv (norm_ne_zero_iff.mpr hz)).smul frontBlock_contDiff.contDiffAt

theorem forward_recover (hd : 4 ≤ k) {arg : Meridian} (hv : valid (factor k)⁻¹ arg.1) :
    forward k (recover k arg) = arg := by
  have positive : 0 < factor k := zero_lt_one.trans_le (factor_data hd).1
  have := (stretch_inverse_data (inv_pos.mpr positive) hv).2
  rw [inv_inv] at this
  simpa [forward, recover] using this

theorem sectionMap_fold {z : Space (k + 6)} (hz : frontBlock z ≠ 0) :
    sectionMap (directionOf z) (fold k z) = z := by
  have hn : ‖frontBlock z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [sectionMap]
  apply (blocks k 6).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply Prod.ext
  · change ‖frontBlock z‖ • (‖frontBlock z‖⁻¹ • frontBlock z) = frontBlock z
    rw [smul_smul, mul_inv_cancel₀ hn, one_smul]
  · rfl

theorem norm_directionOf {z : Space (k + 6)} (hz : frontBlock z ≠ 0) : ‖directionOf z‖ = 1 := by
  have hn : ‖frontBlock z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [directionOf, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]

theorem frontBlock_sectionMap (direction : Space k) (arg : Meridian) :
    frontBlock (sectionMap direction arg) = arg.1 • direction := by
  rw [frontBlock, sectionMap, ContinuousLinearEquiv.apply_symm_apply]

theorem forward_pos (hd : 4 ≤ k) {point : Space 7} (hp : 0 < axial point) : 0 < (forward k point).1 :=
  lt_of_le_of_ne (forward_nonneg hd hp.le) (fun h => hp.ne' (forward_first_zero hd h.symm))

end Recover

/-! ### The product patch -/

section Product

theorem blocks_join {left right : ℕ} (front : Space left) (back : Space right) :
    blocks left right (join front back) = (front, back) :=
  congrArg WithLp.ofLp (Cartan.Polar.split_join_blocks front back)

theorem product_at {m : ℕ} (hd : 4 ≤ m + 1) {surface : Set (Cartan.Sphere 6)} {point : Space 7}
    (hpos : 0 < axial point) {source : Patch 5 7} (hsource : source.At (inSpace surface) point)
    {direction : Space (m + 1)} (hu : ‖direction‖ = 1) :
    (AxialTraceCharts.productPatch (parameter (m + 1)) source
      (⟨fiberChart direction, 0⟩ : Patch m (m + 1))).At (inSpace (lift (m + 1) surface))
      (liftPoint (parameter (m + 1)) point direction) := by
  obtain ⟨hbase, DX, hbDX, hXopen, hXsmooth, hXinj, hXemb, NX, hNXopen, hXimage⟩ := hsource
  set X := source.chart with hX_def
  set W := fiberChart direction with hW_def
  set chart := (AxialTraceCharts.productPatch (parameter (m + 1)) source
      (⟨fiberChart direction, 0⟩ : Patch m (m + 1))).chart with hchart_def
  let B := blocks m 5
  let D' : Set (Space 5) := DX ∩ X ⁻¹' {p | 0 < axial p}
  let D : Set (Space (m + 5)) := {c | (B c).2 ∈ D'}
  have haxial_cont : Continuous (fun p : Space 7 => axial p) := by unfold axial; fun_prop
  have hD'open : IsOpen D' :=
    hXsmooth.continuousOn.isOpen_inter_preimage hXopen (isOpen_lt continuous_const haxial_cont)
  have hDopen : IsOpen D := hD'open.preimage (continuous_snd.comp B.continuous)
  have hchart_lift : ∀ c, chart c = liftPoint (parameter (m + 1)) (X (B c).2) (W (B c).1) :=
    fun c => rfl
  have hchart_sec : ∀ c, chart c = sectionMap (W (B c).1) (forward (m + 1) (X (B c).2)) := fun c => by
    rw [hchart_lift, liftPoint_section hd]
    rfl
  have hposD : ∀ c ∈ D, 0 < axial (X (B c).2) := fun c hc => hc.2
  have hfoldD : ∀ c ∈ D, fold (m + 1) (chart c) = forward (m + 1) (X (B c).2) := fun c hc => by
    rw [hchart_lift]
    exact fold_liftPoint hd (hposD c hc).le (norm_fiberChart direction _)
  have hsrcD : ∀ c ∈ D, sourceOf (chart c) = X (B c).2 := fun c hc => by
    rw [sourceOf, hfoldD c hc, recover_forward hd]
  have hfrontD : ∀ c ∈ D, frontBlock (chart c) = (forward (m + 1) (X (B c).2)).1 • W (B c).1 :=
    fun c hc => by rw [hchart_sec, frontBlock_sectionMap]
  have hWne : ∀ v, W v ≠ 0 := fun v hv => by
    have := norm_fiberChart direction v
    rw [← hW_def, hv, norm_zero] at this
    exact zero_ne_one this
  have hfront_ne : ∀ c ∈ D, frontBlock (chart c) ≠ 0 := fun c hc => by
    rw [hfrontD c hc]
    exact smul_ne_zero (forward_pos hd (hposD c hc)).ne' (hWne _)
  have hdirD : ∀ c ∈ D, directionOf (chart c) = W (B c).1 := fun c hc => by
    have hr := forward_pos hd (hposD c hc)
    rw [directionOf, hfrontD c hc, norm_smul, hW_def, norm_fiberChart, mul_one, Real.norm_eq_abs,
      abs_of_pos hr, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have hgoodD : ∀ c ∈ D, chart c ∈ goodRegion (m + 1) := fun c hc =>
    ⟨hfront_ne c hc, by rw [hfoldD c hc]; exact forward_valid hd _⟩
  have hXmem : ∀ u ∈ DX, X u ∈ inSpace surface ∩ NX := fun u hu => hXimage ▸ mem_image_of_mem X hu
  have hXc : ContDiffOn ℝ ∞ (fun c => X (B c).2) D :=
    hXsmooth.comp (contDiff_snd.comp B.contDiff).contDiffOn (fun c hc => hc.1)
  have hchart_smooth : ContDiffOn ℝ ∞ chart D := by
    have hF : ContDiffOn ℝ ∞ (fun c => forward (m + 1) (X (B c).2)) D :=
      (forward_smooth hd).comp_contDiffOn hXc
    have hWc : ContDiff ℝ ∞ (fun c => W (B c).1) :=
      (fiberChart_smooth direction).comp (contDiff_fst.comp B.contDiff)
    have heq : chart = fun c => (blocks (m + 1) 6).symm
        ((forward (m + 1) (X (B c).2)).1 • W (B c).1, (forward (m + 1) (X (B c).2)).2) := by
      funext c
      rw [hchart_sec]
      rfl
    rw [heq]
    exact (blocks (m + 1) 6).symm.contDiff.comp_contDiffOn
      (((contDiff_fst.comp_contDiffOn hF).smul hWc.contDiffOn).prodMk (contDiff_snd.comp_contDiffOn hF))
  have hbaseB : B (join (0 : Space m) source.base) = (0, source.base) := blocks_join _ _
  refine ⟨?_, D, ?_, hDopen, hchart_smooth, ?_, ?_, ?_⟩
  · change chart (join 0 source.base) = _
    rw [hchart_lift, hbaseB]
    change liftPoint (parameter (m + 1)) (X source.base) (W 0) = _
    rw [hbase, hW_def, fiberChart_zero hu]
  · change (B (join 0 source.base)).2 ∈ D'
    rw [hbaseB]
    refine ⟨hbDX, ?_⟩
    change 0 < axial (X source.base)
    rw [hbase]
    exact hpos
  · intro c hc
    have hcdiff : DifferentiableAt ℝ chart c :=
      (hchart_smooth.contDiffAt (hDopen.mem_nhds hc)).differentiableAt (by simp)
    have hu' : (B c).2 ∈ DX := hc.1
    let L1 : Space (m + 5) →L[ℝ] Space m :=
      (ContinuousLinearMap.fst ℝ (Space m) (Space 5)).comp (B : Space (m + 5) →L[ℝ] Space m × Space 5)
    let L2 : Space (m + 5) →L[ℝ] Space 5 :=
      (ContinuousLinearMap.snd ℝ (Space m) (Space 5)).comp (B : Space (m + 5) →L[ℝ] Space m × Space 5)
    have hWd : HasFDerivAt (fiberChart direction) (fderiv ℝ (fiberChart direction) (L1 c)) (L1 c) :=
      ((fiberChart_smooth direction).differentiable (by simp) _).hasFDerivAt
    have hXd : HasFDerivAt X (fderiv ℝ X (L2 c)) (L2 c) :=
      ((hXsmooth.contDiffAt (hXopen.mem_nhds hu')).differentiableAt (by simp)).hasFDerivAt
    have e1 : fderiv ℝ (fiberChart direction ∘ L1) c = (fderiv ℝ (fiberChart direction) (L1 c)).comp L1 :=
      (hWd.comp c L1.hasFDerivAt).fderiv
    have e2 : fderiv ℝ (X ∘ L2) c = (fderiv ℝ X (L2 c)).comp L2 :=
      (hXd.comp c L2.hasFDerivAt).fderiv
    apply fderiv_injective_of_pair hcdiff
      ((directionOf_smooth (hfront_ne c hc)).differentiableAt (by simp))
      ((sourceOf_smooth (hgoodD c hc)).differentiableAt (by simp))
      (h1 := fiberChart direction ∘ L1) (h2 := X ∘ L2)
    · filter_upwards [hDopen.mem_nhds hc] with c' hc'
      change directionOf (chart c') = fiberChart direction (B c').1
      rw [hdirD c' hc']
    · filter_upwards [hDopen.mem_nhds hc] with c' hc'
      change sourceOf (chart c') = X (B c').2
      rw [hsrcD c' hc']
    · intro a b ha hb
      rw [e1] at ha
      rw [e2] at hb
      apply B.injective
      exact Prod.ext (fiberChart_fderiv_injective direction _ ha) (hXinj _ hu' hb)
  · obtain ⟨gX, hgXcont, hgX⟩ := exists_leftInvOn hXemb
    apply isEmbedding_of_leftInvOn
      (fun z => B.symm (fiberInverse direction (directionOf z), gX (sourceOf z)))
      hchart_smooth.continuousOn
    · apply B.symm.continuous.comp_continuousOn
      apply ContinuousOn.prodMk
      · rintro _ ⟨c, hc, rfl⟩
        apply ContinuousAt.continuousWithinAt
        exact ContinuousAt.comp_of_eq (g := fiberInverse direction) (f := directionOf)
          (fiberInverse_smooth (fiberChart_mem_region direction (B c).1)).continuousAt
          (directionOf_smooth (hfront_ne c hc)).continuousAt (hdirD c hc)
      · apply hgXcont.comp
        · rintro _ ⟨c, hc, rfl⟩
          exact (sourceOf_smooth (hgoodD c hc)).continuousAt.continuousWithinAt
        · rintro _ ⟨c, hc, rfl⟩
          rw [hsrcD c hc]
          exact mem_image_of_mem X hc.1
    · intro c hc
      rw [hdirD c hc, hsrcD c hc, hW_def, fiberInverse_fiberChart, hgX _ hc.1]
      exact B.symm_apply_apply c
  · let T : Set (Space 7) := NX ∩ {p | 0 < axial p}
    have hTopen : IsOpen T := hNXopen.inter (isOpen_lt continuous_const haxial_cont)
    have hsrc_cont : ContinuousOn (sourceOf (k := m + 1)) (goodRegion (m + 1)) :=
      fun z hz => (sourceOf_smooth hz).continuousAt.continuousWithinAt
    have hdir_cont : ContinuousOn (directionOf (k := m + 1)) (goodRegion (m + 1)) :=
      fun z hz => (directionOf_smooth hz.1).continuousAt.continuousWithinAt
    refine ⟨(goodRegion (m + 1) ∩ sourceOf ⁻¹' T) ∩
        (goodRegion (m + 1) ∩ directionOf ⁻¹' fiberRegion direction),
      (hsrc_cont.isOpen_inter_preimage goodRegion_open hTopen).inter
        (hdir_cont.isOpen_inter_preimage goodRegion_open (fiberRegion_open direction)), ?_⟩
    ext z
    constructor
    · rintro ⟨c, hc, rfl⟩
      have hmem := hXmem _ hc.1
      refine ⟨?_, ⟨hgoodD c hc, ?_⟩, ⟨hgoodD c hc, ?_⟩⟩
      · rw [membership hd hu (hgoodD c hc).2]
        change sourceOf (chart c) ∈ _
        rw [hsrcD c hc]
        exact hmem.1
      · change sourceOf (chart c) ∈ T
        rw [hsrcD c hc]
        exact ⟨hmem.2, hposD c hc⟩
      · change directionOf (chart c) ∈ fiberRegion direction
        rw [hdirD c hc]
        exact fiberChart_mem_region direction _
    · rintro ⟨hz, ⟨hgood, hsT⟩, ⟨-, hdR⟩⟩
      have hsurf : sourceOf z ∈ inSpace surface := (membership hd hu hgood.2).mp hz
      obtain ⟨u, huDX, hXu⟩ : sourceOf z ∈ X '' DX := by
        rw [hXimage]
        exact ⟨hsurf, hsT.1⟩
      have hdS : directionOf z ∈ fiberChart direction '' univ := by
        rw [fiberChart_image]
        exact ⟨mem_sphere_zero_iff_norm.mpr (norm_directionOf hgood.1), hdR⟩
      obtain ⟨v, -, hWv⟩ := hdS
      refine ⟨B.symm (v, u), ?_, ?_⟩
      · change (B (B.symm (v, u))).2 ∈ D'
        rw [ContinuousLinearEquiv.apply_symm_apply]
        refine ⟨huDX, ?_⟩
        change 0 < axial (X u)
        rw [hXu]
        exact hsT.2
      · change chart (B.symm (v, u)) = z
        rw [hchart_sec, ContinuousLinearEquiv.apply_symm_apply]
        change sectionMap (fiberChart direction v) (forward (m + 1) (X u)) = z
        rw [hWv, hXu, sourceOf, forward_recover hd hgood.2, sectionMap_fold hgood.1]

end Product

end Cartan.AxialInteriorProductPatch

namespace Cartan.Proof

open Cartan.Round Cartan.Axial Cartan.AxialInteriorProductPatch

theorem axial_interior_product_patch : Cartan.Spec.axial_interior_product_patch := by
  intro m hm surface point hpos source hsource direction hu
  exact ⟨⟨fiberChart direction, 0⟩, fiber_at hu, product_at hm hpos hsource hu⟩

end Cartan.Proof
