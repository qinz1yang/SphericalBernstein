import Cartan.Lib.LevelCylinderGeometry
import Cartan.Lib.PolarSectionBlocks

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.Cylinder

open Cartan.Round

private def frontBlock (dim : ℕ) (target : Space (dim + 6)) := (Cartan.split dim 6 target).fst

private def backBlock (dim : ℕ) (target : Space (dim + 6)) := (Cartan.split dim 6 target).snd

def liftProjection (dim : ℕ) (target : Space (dim + 6)) : Space 7 :=
  let time := Real.artanh ‖frontBlock dim target‖
  appendReal (Real.cosh time • backBlock dim target) time

def liftBand (dim : ℕ) : Set (Space (dim + 6)) := {target | ‖frontBlock dim target‖ ∈ Ioo 0 1}

def fiberSection {dim : ℕ} (direction : Space dim) (pos : Space 7) : Space (dim + 6) :=
  location (axial pos) (horizontal pos) direction

private theorem frontSmooth (dim : ℕ) : ContDiff ℝ ∞ (frontBlock dim) := by
  apply contDiff_euclidean.mpr
  intro index
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.castAdd 6 index)).contDiff

private theorem backSmooth (dim : ℕ) : ContDiff ℝ ∞ (backBlock dim) := by
  apply contDiff_euclidean.mpr
  intro index
  exact (EuclideanSpace.proj (𝕜 := ℝ) (Fin.natAdd dim index)).contDiff

theorem isOpen_liftBand (dim : ℕ) : IsOpen (liftBand dim) :=
  isOpen_Ioo.preimage (frontSmooth dim).continuous.norm

private theorem axial_append (vec : Space 6) (value : ℝ) : axial (appendReal vec value) = value := by
  simp only [axial, appendReal, WithLp.ofLp_toLp, Fin.snoc_last]

private theorem horizontal_append (vec : Space 6) (value : ℝ) : horizontal (appendReal vec value) = vec := by
  apply PiLp.ext
  intro index
  simp [horizontal, appendReal]

private theorem append_components (pos : Space 7) : appendReal (horizontal pos) (axial pos) = pos := by
  apply PiLp.ext
  intro index
  refine Fin.lastCases ?_ (fun entry => ?_) index
  · exact axial_append _ _
  · simp [appendReal, horizontal]

private theorem smoothedAppend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {angle : E → Space 6} {time : E → ℝ} {base : E} (ha : ContDiffAt ℝ ∞ angle base)
    (ht : ContDiffAt ℝ ∞ time base) : ContDiffAt ℝ ∞ (fun pos => appendReal (angle pos) (time pos)) base := by
  apply contDiffAt_euclidean.mpr
  intro index
  refine Fin.lastCases ?_ (fun entry => ?_) index
  · simpa only [appendReal, WithLp.ofLp_toLp, Fin.snoc_last] using ht
  · simpa [appendReal] using (contDiffAt_euclidean.mp ha entry)

theorem contDiffAt_liftProjection {dim : ℕ} {target : Space (dim + 6)} (member : target ∈ liftBand dim) :
    ContDiffAt ℝ ∞ (liftProjection dim) target := by
  change ‖frontBlock dim target‖ ∈ Ioo 0 1 at member
  have radiusSmooth := (frontSmooth dim).contDiffAt.norm ℝ (norm_pos_iff.mp member.1)
  have timeSmooth : ContDiffAt ℝ ∞ Real.artanh ‖frontBlock dim target‖ := by
    have positive : 0 < (1 + ‖frontBlock dim target‖) / (1 - ‖frontBlock dim target‖) :=
      div_pos (by positivity) (sub_pos.mpr member.2)
    unfold Real.artanh
    fun_prop (disch := first | exact (Real.sqrt_pos.mpr positive).ne' | exact positive.ne' | exact (sub_pos.mpr member.2).ne')
  have time := timeSmooth.comp target radiusSmooth
  exact smoothedAppend ((Real.contDiff_cosh.contDiffAt.comp _ time).smul (backSmooth dim).contDiffAt) time

theorem contDiff_fiberSection {dim : ℕ} (direction : Space dim) : ContDiff ℝ ∞ (fiberSection direction) := by
  apply contDiff_euclidean.mpr
  intro index
  refine Fin.addCases (m := dim) (n := 6) (fun entry => ?_) (fun entry => ?_) index
  · simp [fiberSection, location, Cartan.Round.join, PiLp.smul_apply, Real.tanh_eq_sinh_div_cosh, axial]
    fun_prop (disch := exact fun _ => (Real.cosh_pos _).ne')
  · simp [fiberSection, location, Cartan.Round.join, PiLp.smul_apply, horizontal, axial]
    fun_prop (disch := exact fun _ => (Real.cosh_pos _).ne')

private theorem front_section {dim : ℕ} (direction : Space dim) (pos : Space 7) :
    frontBlock dim (fiberSection direction pos) = Real.tanh (axial pos) • direction := by
  unfold frontBlock fiberSection location
  rw [Cartan.Polar.split_join_blocks]
  rfl

private theorem back_section {dim : ℕ} (direction : Space dim) (pos : Space 7) :
    backBlock dim (fiberSection direction pos) = (Real.cosh (axial pos))⁻¹ • horizontal pos := by
  unfold backBlock fiberSection location
  rw [Cartan.Polar.split_join_blocks]
  rfl

private theorem section_radius {dim : ℕ} {direction : Space dim} {pos : Space 7}
    (unit : ‖direction‖ = 1) (positive : 0 < axial pos) :
    ‖frontBlock dim (fiberSection direction pos)‖ = Real.tanh (axial pos) := by
  have ht : 0 < Real.tanh (axial pos) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr positive) (Real.cosh_pos _)
  rw [front_section, norm_smul, Real.norm_eq_abs, abs_of_pos ht, unit, mul_one]

theorem fiberSection_mem_band {dim : ℕ} {direction : Space dim} {pos : Space 7}
    (unit : ‖direction‖ = 1) (positive : 0 < axial pos) : fiberSection direction pos ∈ liftBand dim := by
  change ‖frontBlock dim _‖ ∈ Ioo 0 1
  rw [section_radius unit positive]
  refine ⟨?_, Real.tanh_lt_one _⟩
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr positive) (Real.cosh_pos _)

theorem liftProjection_section {dim : ℕ} {direction : Space dim} {pos : Space 7}
    (unit : ‖direction‖ = 1) (positive : 0 < axial pos) : liftProjection dim (fiberSection direction pos) = pos := by
  simp [liftProjection, section_radius unit positive, Real.artanh_tanh, back_section, smul_smul,
    (Real.cosh_pos _).ne', append_components]

theorem liftedLevel_iff_projection {dim : ℕ} {domain : Set (Space 7)} {equation : Space 7 → ℝ}
    {target : Space (dim + 6)} (member : target ∈ liftBand dim) :
    target ∈ liftedLevel dim domain equation ↔ liftProjection dim target ∈ levels domain equation := by
  constructor
  · rintro ⟨pos, hp, direction, hu, rfl⟩
    rw [show location (axial pos) (horizontal pos) direction = fiberSection direction pos from rfl,
      liftProjection_section hu hp.2.1]
    exact hp
  · intro hlevel
    change ‖frontBlock dim target‖ ∈ Ioo 0 1 at member
    let axisBlock := frontBlock dim target
    have hn : ‖axisBlock‖ ≠ 0 := member.1.ne'
    have hunit : ‖‖axisBlock‖⁻¹ • axisBlock‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ hn]
    refine ⟨liftProjection dim target, hlevel, ‖axisBlock‖⁻¹ • axisBlock, hunit, ?_⟩
    apply (Cartan.split dim 6).injective
    unfold location
    rw [Cartan.Polar.split_join_blocks]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change axisBlock = Real.tanh (axial (liftProjection dim target)) • (‖axisBlock‖⁻¹ • axisBlock)
      rw [liftProjection, axial_append, Real.tanh_artanh ⟨by linarith [member.1], member.2⟩, smul_smul]
      simp [axisBlock, hn, ne_of_gt member.1]
    · change backBlock dim target = (Real.cosh (axial (liftProjection dim target)))⁻¹ • horizontal (liftProjection dim target)
      simp [liftProjection, axial_append, horizontal_append, smul_smul, (Real.cosh_pos _).ne']

theorem liftProjection_full_section {dim : ℕ} {direction : Space dim} {pos : Space 7}
    (unit : ‖direction‖ = 1) (positive : 0 < axial pos) :
    Function.Surjective (fderiv ℝ (liftProjection dim) (fiberSection direction pos)) := by
  have timeNear : ∀ᶠ nearby in 𝓝 pos, 0 < axial nearby :=
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (Fin.last 6)).continuous).mem_nhds positive
  have recover : liftProjection dim ∘ fiberSection direction =ᶠ[𝓝 pos] id :=
    timeNear.mono fun _ hn => liftProjection_section unit hn
  have hd := recover.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((contDiffAt_liftProjection (fiberSection_mem_band unit positive)).differentiableAt (by simp))
    ((contDiff_fiberSection direction).differentiable (by simp) _), fderiv_id] at hd
  intro vel
  exact ⟨fderiv ℝ (fiberSection direction) pos vel, DFunLike.congr_fun hd vel⟩

end Cartan.Cylinder
