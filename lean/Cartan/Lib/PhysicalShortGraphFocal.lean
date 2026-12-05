import Cartan.Lib.PhysicalShortGraphSymmetry
import Cartan.Lib.PhysicalSectionRealization
import Cartan.Lib.FoldedSliceFrame
import Cartan.Lib.EquatorLatitudeSymmetry
import Cartan.Lib.InvariantGreatSphereClassification

noncomputable section

open Set Metric Filter Topology
open scoped Matrix.Norms.Frobenius

namespace Cartan.PhysicalShortGraphFocal

open PhysicalSignedTube PhysicalSectionRealization Round

private def rawHeight (center : PhysicalCenter) (beta label : ℝ) : ℝ :=
  Real.sin beta ^ 3 * Real.sin (3 * label) * radialRowAt center.baseStretch center.base.height (Real.sin beta ^ 2)

private theorem exists_large_raw {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center) :
    ∃ beta label, interior beta label ∧ 1 / 2 < rawHeight center beta label := by
  have stretchNe : stretch center.baseStretch 1 ≠ 0 := by simp [stretch]
  have radial : ContinuousAt (radialRowAt center.baseStretch center.base.height) 1 := by
    unfold radialRowAt cheb native stretch
    fun_prop (disch := exact stretchNe)
  have radialSin : ContinuousAt (fun beta => radialRowAt center.baseStretch center.base.height
      (Real.sin beta ^ 2)) (Real.pi / 2) := by
    exact ContinuousAt.comp (g := radialRowAt center.baseStretch center.base.height)
      (by simpa using radial) (Real.continuous_sin.continuousAt.pow 2)
  have cont : ContinuousAt (fun beta => rawHeight center beta (Real.pi / 12)) (Real.pi / 2) :=
    ((Real.continuous_sin.continuousAt.pow 3).mul continuousAt_const).mul radialSin
  have high : 1 / 2 < rawHeight center (Real.pi / 2) (Real.pi / 12) := by
    simp only [rawHeight, Real.sin_pi_div_two, one_pow, one_mul,
      show 3 * (Real.pi / 12) = Real.pi / 4 by ring, Real.sin_pi_div_four]
    have height := bounds.2.1
    nlinarith [mul_pos (sub_pos.mpr Real.one_lt_sqrt_two) (by linarith :
      0 < radialRowAt center.baseStretch center.base.height 1)]
  have edge : Real.pi / 2 ∈ closure (Ioo (0 : ℝ) (Real.pi / 2)) := by
    rw [closure_Ioo (by linarith [Real.pi_pos])]
    exact ⟨by positivity, le_rfl⟩
  obtain ⟨beta, large, member⟩ := mem_closure_iff_nhds.mp edge _ (cont (Ioi_mem_nhds high))
  exact ⟨beta, Real.pi / 12, ⟨member, by constructor <;> linarith [Real.pi_pos]⟩, large⟩

private theorem base_scalar_large (center : PhysicalCenter) (beta label : ℝ)
    (large : 1 / 2 < rawHeight center beta label) : 1 / 4 < (physicalFrame center beta label).1 3 := by
  let scalar := rawHeight center beta label
  let ray : Vec 4 := !₂[Real.sin beta, 0, Real.cos beta, scalar]
  have square : ‖ray‖ ^ 2 = 1 + scalar ^ 2 := by
    rw [FoldedSlice.norm4_sq]
    simp [ray]
  have normPos : 0 < ‖ray‖ := by nlinarith [norm_nonneg ray, sq_nonneg scalar]
  have scalarPos : 0 < scalar := by change 1 / 2 < scalar at large; linarith
  have upper : ‖ray‖ ≤ 1 + scalar := by
    apply (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 1 + scalar)).mp
    nlinarith
  change 1 / 4 < ‖ray‖⁻¹ * scalar
  rw [← div_eq_inv_mul, lt_div_iff₀ normPos]
  change 1 / 2 < scalar at large
  linarith

private theorem normal_scalar_bound (center : PhysicalCenter) (beta label : ℝ) :
    |(physicalFrame center beta label).2 3| ≤ 1 := by
  suffices ∀ angle (raw : Vec 4), |rotateSection angle (‖raw‖⁻¹ • raw) 3| ≤ 1 by exact this _ _
  intro angle raw
  change |(‖raw‖⁻¹ • raw) 3| ≤ 1
  rw [← Real.norm_eq_abs]
  apply (PiLp.norm_apply_le _ _).trans
  by_cases zero : raw = 0
  · simp [zero]
  · simp [norm_smul, norm_ne_zero_iff.mpr zero]

private theorem mix_lower {value velocity angle : ℝ} (positive : 0 ≤ value)
    (bound : |velocity| ≤ 1) (short : |angle| < 1 / 32) :
    3 / 4 * value - 1 / 32 ≤ Real.cos angle * value + Real.sin angle * velocity := by
  have square := (sq_lt_sq₀ (abs_nonneg angle) (by norm_num : (0 : ℝ) ≤ 1 / 32)).mpr short
  rw [sq_abs] at square
  have cosine : 3 / 4 ≤ Real.cos angle := by linarith [Real.one_sub_sq_div_two_le_cos (x := angle)]
  have sine : |Real.sin angle * velocity| ≤ |angle| := by
    rw [abs_mul]
    exact (mul_le_mul Real.abs_sin_le_abs bound (abs_nonneg velocity) (abs_nonneg angle)).trans_eq (mul_one _)
  linarith [mul_le_mul_of_nonneg_right cosine positive, (abs_le.mp sine).1]

theorem center_scalar_witness {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (base : baseBounds dim center)
    (bounds : physicalBounds dim center) (tube : SignedTube dim center normal) :
    ∃ point ∈ inSpace (surface dim center), 1 / 8 < Polar.Latitude.scalar point := by
  obtain ⟨beta, label, member, large⟩ := exists_large_raw base
  have start := base_scalar_large center beta label large
  have small : |physicalAngle center beta label| < 1 / 32 := by
    have sq := (bounds beta label member).1
    apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 32)).mp
    rw [sq_abs]
    split at sq <;> norm_num at sq ⊢ <;> linarith
  have mix := mix_lower (by linarith : 0 ≤ (physicalFrame center beta label).1 3)
    (normal_scalar_bound center beta label) small
  have raised : 1 / 8 < physicalPoint center beta label 3 := by
    change 1 / 8 < Real.cos (physicalAngle center beta label) * (physicalFrame center beta label).1 3 +
      Real.sin (physicalAngle center beta label) * (physicalFrame center beta label).2 3
    linarith
  obtain ⟨parametrize, _, covers, realizes, _⟩ := tube.parametrization
  let foot := sourceFoot dim (beta, label)
  have onCenter : parametrize foot ∈ surface dim center := covers ▸ mem_range_self foot
  refine ⟨(parametrize foot).val, ⟨_, onCenter, rfl⟩, ?_⟩
  rw [realizes beta ⟨member.1.1.le, member.1.2.le⟩ label ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩
    1 (sectionAxis dim) (sectionAxis_unit dim) foot rfl, action_identity, ← Polar.Latitude.scalar_block,
    Folded.meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  exact raised

theorem not_great {dim : ℕ} (dimension : 2 ≤ dim) {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} {height : Vec (dim + 6) → ℝ}
    (base : baseBounds dim center) (bounds : physicalBounds dim center) (tube : SignedTube dim center normal)
    (short : ShortSignedHeight dim center height) (symmetry : invariant (graph (surface dim center) normal height)) :
    ¬ greatSphere (graph (surface dim center) normal height) := by
  let : NeZero dim := ⟨by omega⟩
  obtain ⟨point, member, large⟩ := center_scalar_witness base bounds tube
  have bound : |Polar.Latitude.scalar (normal point)| ≤ 1 := by
    rw [← (tube.unit point member).1, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le _ _
  have mix := mix_lower (by linarith : 0 ≤ Polar.Latitude.scalar point) bound
    (lt_trans (short.2.1 point member) (by norm_num : (1 / 320000 : ℝ) < 1 / 32))
  have graphMember : normalPoint point (normal point) (height point) ∈ inSpace (graph (surface dim center) normal height) :=
    PhysicalShortGraphSymmetry.graph_vectors tube height ▸ ⟨point, member, rfl⟩
  intro great
  rw [Polar.invariant_greatSphere_eq_equator dimension symmetry great] at graphMember
  have vanish := (Polar.Latitude.mem_base.mp graphMember).2
  change Real.cos (height point) * Polar.Latitude.scalar point +
    Real.sin (height point) * Polar.Latitude.scalar (normal point) = 0 at vanish
  linarith

end Cartan.PhysicalShortGraphFocal
