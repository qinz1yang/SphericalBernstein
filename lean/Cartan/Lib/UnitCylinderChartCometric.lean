import Cartan.Lib.SectionTangentCometric
import Cartan.Lib.CylinderLiftDefining
import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.CylinderProjectedVectors

noncomputable section

open Set Filter Topology Matrix Submodule
open scoped InnerProductSpace

namespace Cartan.UnitCylinderChartCometric

open AngularCylinder

def pack (vec : Point 6) : Vec 7 := Round.appendReal vec.2 vec.1

theorem pack_pair (first second : Point 6) : ⟪pack first, pack second⟫_ℝ = pairing first second := by
  rw [pack, pack, Cylinder.inner_appendReal, pairing, add_comm]

theorem line_rate {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
    {chart : Coords 6 → Target} {site : Coords 6} (diff : DifferentiableAt ℝ chart site) (index : Fin 6) :
    HasDerivAt (fun arg => chart (Function.update site index arg)) (coordinateDeriv chart site index) (site index) := by
  have updateDiff : DifferentiableAt ℝ (Function.update site index) (site index) := by
    apply differentiableAt_pi.mpr
    intro slot
    by_cases same : slot = index <;> simp [Function.update, same]
  exact ((show DifferentiableAt ℝ chart (Function.update site index (site index)) by simpa using diff).comp
    (site index) updateDiff).hasDerivAt

theorem squared_gradient {chart : Coords 6 → Point 6} {site : Coords 6} {field : Point 6 → ℝ}
    {metric : SqMat 6} (chartDiff : DifferentiableAt ℝ chart site)
    (unit : ∀ᶠ coord in 𝓝 site, ‖(chart coord).2‖ = 1)
    (fieldDiff : DifferentiableAt ℝ field (chart site))
    (entries : ∀ row col, metric row col = pairing (coordinateDeriv chart site row) (coordinateDeriv chart site col))
    (positive : metric.PosDef) :
    length (grad field (chart site)) ^ 2 = quadratic metric⁻¹ (coordinateDeriv (field ∘ chart) site) := by
  let velocity := coordinateDeriv chart site
  let columns := fun index => pack (velocity index)
  let radial := pack ((0, (chart site).2) : Point 6)
  let projected := grad field (chart site)
  have gramEq : gram ℝ columns = metric := by
    ext row col
    exact (pack_pair (velocity row) (velocity col)).trans (entries row col).symm
  have perps (index : Fin 6) : IsCylTangent (chart site) (velocity index) := by
    have rate := (ContinuousLinearMap.snd ℝ ℝ (Vec 6)).hasFDerivAt.comp_hasDerivAt _ (line_rate chartDiff index)
    have near : Tendsto (Function.update site index) (𝓝 (site index)) (𝓝 site) := by
      simpa using (continuous_const.update index continuous_id : Continuous (Function.update site index)).tendsto (site index)
    have sphere : (fun arg => ⟪(chart (Function.update site index arg)).2, (chart (Function.update site index arg)).2⟫_ℝ) =ᶠ[𝓝 (site index)] fun _ => (1 : ℝ) :=
      (near.eventually unit).mono fun arg h => by simp [h]
    have zero := (rate.inner ℝ rate).unique ((hasDerivAt_const _ _).congr_of_eventuallyEq sphere)
    change ⟪(chart (Function.update site index (site index))).2,(velocity index).2⟫_ℝ +
      ⟪(velocity index).2,(chart (Function.update site index (site index))).2⟫_ℝ = 0 at zero
    simp only [Function.update_eq_self, real_inner_comm (velocity index).2] at zero
    unfold IsCylTangent; linarith only [zero,real_inner_comm (velocity index).2 (chart site).2]
  have sphereAt := unit.self_of_nhds
  have radialSq : ⟪radial,radial⟫_ℝ = 1 := by
    rw [pack_pair]; simp [pairing, sphereAt]
  have radialNe : radial ≠ 0 := by intro vanish; simp [vanish] at radialSq
  have low : span ℝ (range columns) ≤ (ℝ ∙ radial)ᗮ := by
    apply span_le.mpr
    rintro _ ⟨index,rfl⟩
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪pack (0,(chart site).2), pack (velocity index)⟫_ℝ = 0
    rw [pack_pair]; simpa only [pairing,IsCylTangent,zero_mul,zero_add] using perps index
  have detUnit : IsUnit (gram ℝ columns).det := gramEq ▸ isUnit_iff_ne_zero.mpr positive.det_pos.ne'
  have rank : Module.finrank ℝ (span ℝ (range columns)) = 6 :=
    finrank_span_eq_card (det_gram_ne_zero_iff_linearIndependent.mp detUnit.ne_zero)
  have ranks := finrank_add_finrank_orthogonal (ℝ ∙ radial)
  rw [finrank_span_singleton radialNe] at ranks
  have ambientRank : Module.finrank ℝ (Vec 7) = 7 := by simp [Vec]
  have full := Submodule.eq_of_le_of_finrank_le low (by omega)
  have member : pack projected ∈ span ℝ (range columns) := by
    rw [full]; apply mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪pack (0,(chart site).2), pack projected⟫_ℝ = 0
    rw [pack_pair]; simpa only [pairing, IsCylTangent, projected, zero_mul, zero_add] using grad_mem sphereAt field
  have pairs (index : Fin 6) : ⟪pack projected, columns index⟫_ℝ = coordinateDeriv (field ∘ chart) site index := by
    rw [pack_pair, dot_grad fieldDiff (perps index)]
    have start : chart (Function.update site index (site index)) = chart site := by simp
    exact (fieldDiff.hasFDerivAt.comp_hasDerivAt_of_eq _ (line_rate chartDiff index) start.symm).deriv.symm
  have formula := SectionTangentCometric.squared_norm member detUnit _ pairs
  rw [gramEq, ← real_inner_self_eq_norm_sq, pack_pair] at formula
  exact (length_sq _).trans formula

theorem scaled_readout {chart : Coords 6 → Point 6} {site : Coords 6} {field : Point 6 → ℝ}
    {metric : SqMat 6} {model : Coords 6 → ℝ} {factor : ℝ}
    (chartDiff : DifferentiableAt ℝ chart site) (unit : ∀ᶠ coord in 𝓝 site, ‖(chart coord).2‖ = 1)
    (fieldDiff : DifferentiableAt ℝ field (chart site))
    (entries : ∀ row col, metric row col = pairing (coordinateDeriv chart site row) (coordinateDeriv chart site col))
    (positive : metric.PosDef) (agrees : field ∘ chart =ᶠ[𝓝 site] fun coord => factor * model coord) :
    length (grad field (chart site)) = |factor| * Real.sqrt (quadratic metric⁻¹ (coordinateDeriv model site)) := by
  have jets : coordinateDeriv (field ∘ chart) site = factor • coordinateDeriv model site := by
    funext index
    have near : Tendsto (Function.update site index) (𝓝 (site index)) (𝓝 site) := by
      simpa using (continuous_const.update index continuous_id : Continuous (Function.update site index)).tendsto (site index)
    exact (agrees.comp_tendsto near).deriv_eq.trans (deriv_const_mul_field _)
  have formula := squared_gradient chartDiff unit fieldDiff entries positive
  rw [jets] at formula
  have scaled (vec : Coords 6) : quadratic metric⁻¹ (factor • vec) = factor ^ 2 * quadratic metric⁻¹ vec := by
    simp [quadratic, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, pow_two, mul_assoc]
  rw [scaled] at formula
  rw [← Real.sqrt_sq (length_nonneg (grad field (chart site))), formula, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]

end Cartan.UnitCylinderChartCometric
