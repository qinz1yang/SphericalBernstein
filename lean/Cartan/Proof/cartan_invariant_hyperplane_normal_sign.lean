import Cartan.Spec.cartan_invariant_hyperplane_normal_sign
import Cartan.Lib.PolarActionLinearIsometry

open scoped InnerProductSpace

namespace Cartan.Proof

theorem cartan_invariant_hyperplane_normal_sign : Cartan.Spec.cartan_invariant_hyperplane_normal_sign := by
  intro dim normal hnormal hinv rotation orthogonal
  let motion := Polar.actLinearIsometry rotation orthogonal
  change motion normal = normal ∨ motion normal = -normal
  have hline : motion normal ∈ ℝ ∙ normal := by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ normal)]
    apply (Submodule.mem_orthogonal' _ _).mpr
    intro vector hvector
    by_cases hzero : vector = 0
    · simp [hzero]
    have hperp := Submodule.mem_orthogonal_singleton_iff_inner_right.mp hvector
    let unit : Sphere (dim + 5) := ⟨NormedSpace.normalize vector,
      mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hzero)⟩
    have hunit : inner ℝ normal unit.val = 0 := by
      change inner ℝ normal (‖vector‖⁻¹ • vector) = 0
      rw [real_inner_smul_right, hperp, mul_zero]
    have hmem : unit.val ∈ Round.inSpace {point : Sphere (dim + 5) | inner ℝ normal point.val = 0} :=
      ⟨unit, hunit, rfl⟩
    rw [← hinv rotation orthogonal] at hmem
    obtain ⟨_, ⟨origin, horigin, rfl⟩, hact⟩ := hmem
    have himage : inner ℝ (motion normal) unit.val = 0 := by
      rw [← hact]
      exact (motion.inner_map_map normal origin.val).trans horigin
    calc
      inner ℝ (motion normal) vector = inner ℝ (motion normal) (‖vector‖ • unit.val) :=
        congrArg (inner ℝ (motion normal)) (NormedSpace.norm_smul_normalize vector).symm
      _ = 0 := by rw [real_inner_smul_right, himage, mul_zero]
  obtain ⟨scale, hscale⟩ := Submodule.mem_span_singleton.mp hline
  have hlength := motion.norm_map normal
  rw [← hscale, norm_smul, Real.norm_eq_abs] at hlength
  have habs : |scale| = 1 := (mul_left_inj' (norm_ne_zero_iff.mpr hnormal)).mp (by simpa using hlength)
  rcases le_or_gt 0 scale with hpos | hneg
  · rw [abs_of_nonneg hpos] at habs
    left
    simpa [habs] using hscale.symm
  · rw [abs_of_neg hneg] at habs
    right
    have hminus : scale = -1 := by linarith
    simpa [hminus] using hscale.symm

end Cartan.Proof
