import Cartan.Lib.ReflectedAxialLift

noncomputable section

open Set Metric
open Cartan.Round Cartan.Axial

namespace Cartan.CompactAxialLiftImage

theorem parameter_bounds {dim : ℕ} (hdim : 4 ≤ dim) :
    0 < parameter dim ∧ parameter dim ≤ 1 := by
  have hreal : (4 : ℝ) ≤ dim := by exact_mod_cast hdim
  unfold parameter
  constructor
  · exact div_pos (by norm_num) (by linarith)
  · apply (div_le_iff₀ (by linarith : 0 < (dim : ℝ) - 1)).mpr
    linarith

theorem dilation_pos {scale : ℝ} (hpos : 0 < scale) (hle : scale ≤ 1) (height : ℝ) :
    0 < dilationLength scale height := by
  have hcoef : 0 ≤ scale⁻¹ - 1 := sub_nonneg.mpr ((one_le_inv₀ hpos).mpr hle)
  exact Real.sqrt_pos.mpr (by nlinarith [mul_nonneg hcoef (sq_nonneg height)])

theorem norm_liftPoint {dim : ℕ} {scale : ℝ} (hpos : 0 < scale) (hle : scale ≤ 1)
    {point : Space 7} {direction : Space dim} (hp : ‖point‖ = 1) (hw : ‖direction‖ = 1) :
    ‖liftPoint scale point direction‖ = 1 := by
  have join_sq {frontSize backSize : ℕ} (front : Space frontSize) (back : Space backSize) :
      ‖join front back‖ ^ 2 = ‖front‖ ^ 2 + ‖back‖ ^ 2 := by
    simp [EuclideanSpace.real_norm_sq_eq, join, Fin.sum_univ_add]
  have split_sq : ‖horizontal point‖ ^ 2 + (axial point) ^ 2 = 1 := by
    have heq := EuclideanSpace.real_norm_sq_eq point
    rw [Fin.sum_univ_castSucc, hp] at heq
    simpa [EuclideanSpace.real_norm_sq_eq, horizontal, axial] using heq.symm
  have hlength := dilation_pos hpos hle (axial point)
  have hsqrt := Real.sq_sqrt hpos.le
  have hlength_sq : dilationLength scale (axial point) ^ 2 =
      1 + (scale⁻¹ - 1) * (axial point) ^ 2 := by
    exact Real.sq_sqrt ((Real.sqrt_pos.mp hlength).le)
  have hjoin := join_sq ((axial point / Real.sqrt scale) • direction) (horizontal point)
  rw [norm_smul, hw, mul_one, Real.norm_eq_abs, sq_abs, div_pow, hsqrt] at hjoin
  have hnorm : ‖join ((axial point / Real.sqrt scale) • direction) (horizontal point)‖ =
      dilationLength scale (axial point) := by
    apply (sq_eq_sq₀ (norm_nonneg _) hlength.le).mp
    rw [hjoin, hlength_sq, div_eq_mul_inv]
    linarith only [split_sq, mul_comm ((axial point) ^ 2) scale⁻¹]
  simp [liftPoint, norm_smul, Real.norm_eq_abs, abs_of_pos hlength, hnorm,
    hlength.ne']

theorem continuous_liftPoint {dim : ℕ} {scale : ℝ} (hpos : 0 < scale) (hle : scale ≤ 1) :
    Continuous (fun pair : Space 7 × Space dim => liftPoint scale pair.1 pair.2) := by
  have hax : Continuous (fun pair : Space 7 × Space dim => axial pair.1) := by
    unfold axial
    fun_prop
  have hlen : Continuous (fun pair : Space 7 × Space dim => dilationLength scale (axial pair.1)) := by
    unfold dilationLength
    fun_prop
  apply (hlen.inv₀ (fun pair => (dilation_pos hpos hle _).ne')).smul
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro index
  refine Fin.addCases (fun front => ?_) (fun back => ?_) index
  · simp only [Fin.addCases_left]
    change Continuous (fun pair : Space 7 × Space dim => (axial pair.1 / √scale) * pair.2 front)
    fun_prop
  · simp only [Fin.addCases_right]
    change Continuous (fun pair : Space 7 × Space dim => pair.1 back.castSucc)
    fun_prop

theorem inSpace_liftPoint {dim : ℕ} (hdim : 4 ≤ dim) {surface : Set (Sphere 6)}
    {point : Space 7} (hpoint : point ∈ inSpace surface) (hheight : 0 ≤ axial point)
    (direction : Space dim) (hdir : ‖direction‖ = 1) :
    liftPoint (parameter dim) point direction ∈ inSpace (lift dim surface) := by
  obtain ⟨source, hs, rfl⟩ := hpoint
  obtain ⟨hpos, hle⟩ := parameter_bounds hdim
  have hnorm := norm_liftPoint hpos hle (mem_sphere_zero_iff_norm.mp source.property) hdir
  exact ⟨⟨_, mem_sphere_zero_iff_norm.mpr hnorm⟩,
    ⟨source.val, ⟨source, hs, rfl⟩, hheight, direction, hdir, rfl⟩, rfl⟩

theorem compact_nonempty_lift {dim : ℕ} (hdim : 4 ≤ dim) {surface : Set (Sphere 6)}
    {normal : Space 7 → Space 7} (href : Reflected surface normal)
    (hne : surface.Nonempty) (hcompact : IsCompact surface) :
    (lift dim surface).Nonempty ∧ IsCompact (lift dim surface) := by
  let source := inSpace surface ∩ {point | 0 ≤ axial point}
  let fiber := Metric.sphere (0 : Space dim) 1
  let rotate := fun pair : Space 7 × Space dim => liftPoint (parameter dim) pair.1 pair.2
  have image_eq : inSpace (lift dim surface) = rotate '' (source ×ˢ fiber) := by
    ext target
    constructor
    · rintro ⟨sp, ⟨point, hs, hh, direction, hw, heq⟩, rfl⟩
      exact ⟨(point, direction), ⟨⟨hs, hh⟩, mem_sphere_zero_iff_norm.mpr hw⟩, heq.symm⟩
    · rintro ⟨⟨point, direction⟩, ⟨⟨hs, hh⟩, hw⟩, rfl⟩
      exact inSpace_liftPoint hdim hs hh direction (mem_sphere_zero_iff_norm.mp hw)
  have hax : Continuous axial := by unfold axial; fun_prop
  have hscompact : IsCompact source :=
    (hcompact.image continuous_subtype_val).inter_right (isClosed_le continuous_const hax)
  have hfcompact : IsCompact fiber := isCompact_sphere _ _
  have hsnonempty : source.Nonempty := by
    obtain ⟨point, hp⟩ := hne
    have hs : point.val ∈ inSpace surface := ⟨point, hp, rfl⟩
    by_cases h : 0 ≤ axial point.val
    · exact ⟨point.val, hs, h⟩
    · refine ⟨axisReflection point.val, href.2.2.1 ▸ mem_image_of_mem _ hs, ?_⟩
      change 0 ≤ Fin.snoc (α := fun _ : Fin 7 => ℝ) (fun index => horizontal point.val index)
        (-axial point.val) (Fin.last 6)
      rw [Fin.snoc_last]
      exact neg_nonneg.mpr (le_of_not_ge h)
  let index : Fin dim := ⟨0, by omega⟩
  have hfnonempty : fiber.Nonempty := ⟨axis index, mem_sphere_zero_iff_norm.mpr (by simp [axis])⟩
  have hnon := (hsnonempty.prod hfnonempty).image rotate
  rw [← image_eq] at hnon
  refine ⟨Set.image_nonempty.mp hnon, Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr ?_⟩
  change IsCompact (inSpace (lift dim surface))
  rw [image_eq]
  exact (hscompact.prod hfcompact).image (continuous_liftPoint (parameter_bounds hdim).1
    (parameter_bounds hdim).2)

end Cartan.CompactAxialLiftImage
