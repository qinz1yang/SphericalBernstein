import Cartan.Lib.PhysicalMeridianTangentBounds
import Cartan.Lib.PhysicalChamberOrbitSigns
import Cartan.Lib.FoldedEndpointOrbits

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.RoundMeridianCalibration

open PhysicalChamberOrbitChords PhysicalChamberOrbitSigns PhysicalChamberJets
  PhysicalMeridianTangentBounds PhysicalChamberForms

private theorem smooth : ContDiff ℝ 2 reference := by
  apply (contDiff_piLp 2).mpr
  intro slot
  fin_cases slot
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_cos.comp contDiff_snd)
  · exact (Real.contDiff_sin.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)
  · exact Real.contDiff_cos.comp contDiff_fst
  · exact contDiff_const

set_option maxHeartbeats 800000 in
private theorem gram_det (site : ℝ × ℝ) :
    (Matrix.gram ℝ (fun index : Fin 2 =>
      derivAxis index (Function.curry reference) site.1 site.2)).det = Real.sin site.1 ^ 2 := by
  let rate := fderiv ℝ reference site
  have diff : DifferentiableAt ℝ reference site := smooth.differentiable (by decide) site
  have energy (velocity : ℝ × ℝ) :
      ‖rate velocity‖ ^ 2 = velocity.1 ^ 2 + Real.sin site.1 ^ 2 * velocity.2 ^ 2 := by
    obtain ⟨tangent, ht, square⟩ := reference_velocity site velocity
    have lineDeriv : HasDerivAt (line site velocity) velocity 0 := by
      change HasDerivAt (fun time : ℝ => site + time • velocity) velocity 0
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const velocity).const_add site
    have base : HasFDerivAt reference rate (line site velocity 0) := by
      simpa [line, rate] using diff.hasFDerivAt
    rw [(base.comp_hasDerivAt 0 lineDeriv).unique ht]
    exact square
  have radial : ‖rate (1, 0)‖ ^ 2 = 1 := by simpa using energy (1, 0)
  have angular : ‖rate (0, 1)‖ ^ 2 = Real.sin site.1 ^ 2 := by simpa using energy (0, 1)
  have combined : ‖rate (1, 0) + rate (0, 1)‖ ^ 2 = 1 + Real.sin site.1 ^ 2 := by
    rw [← map_add]
    have total := energy ((1, 0) + (0, 1))
    change _ = ((1 : ℝ) + 0) ^ 2 + Real.sin site.1 ^ 2 * (0 + 1) ^ 2 at total
    simpa only [add_zero, zero_add, one_pow, mul_one] using total
  rw [norm_add_sq_real, radial, angular] at combined
  have orth : ⟪rate (1, 0), rate (0, 1)⟫_ℝ = 0 := by linarith
  have axes (index : Fin 2) : derivAxis index (Function.curry reference) site.1 site.2 =
      rate (axis index) := axis_eq_fderiv (field := Function.curry reference) (pair := site) diff index
  simp only [Matrix.det_fin_two, Matrix.gram_apply, axes]
  change ⟪rate (1, 0), rate (1, 0)⟫_ℝ * ⟪rate (0, 1), rate (0, 1)⟫_ℝ -
    ⟪rate (1, 0), rate (0, 1)⟫_ℝ * ⟪rate (0, 1), rate (1, 0)⟫_ℝ = _
  simp [radial, angular, orth]

theorem regular : FoldedEndpointOrbits.RegularMeridian (Function.curry reference) := by
  intro beta label inside
  refine ⟨smooth.contDiffAt, ?_, ?_, cos_beta_pos inside.1,
    reference_gaps_pos inside.1 ⟨inside.2.1.le, inside.2.2⟩⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Function.curry, reference, Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs]
    linear_combination Real.sin beta ^ 2 * Real.sin_sq_add_cos_sq label + Real.sin_sq_add_cos_sq beta
  · apply Matrix.linearIndependent_of_det_gram_ne_zero
    rw [gram_det (beta, label)]
    exact pow_ne_zero _ (sin_beta_pos inside.1).ne'

theorem density (dim : ℕ) (beta label : ℝ) (hb : beta ∈ Icc 0 (Real.pi / 2)) :
    (physicalGeometry dim (Function.curry reference) beta label).density = sourceDensity dim beta label := by
  have sine : 0 ≤ Real.sin beta := Real.sin_nonneg_of_nonneg_of_le_pi hb.1 (by linarith [hb.2, Real.pi_pos])
  change √(Matrix.gram ℝ (fun index => derivAxis index (Function.curry reference) beta label)).det *
    (∏ index, gap (reference (beta, label)).ofLp index) * Real.cos beta ^ (dim - 1) = _
  rw [gram_det (beta, label), Real.sqrt_sq sine, reference_gap_product]
  unfold sourceDensity
  ring

end Cartan.RoundMeridianCalibration
