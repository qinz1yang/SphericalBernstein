import Cartan.Lib.HolderFieldCalculus
import Cartan.Lib.LocalHolderJetCalculus

noncomputable section

namespace Cartan.HolderLinearSampling

open Set Filter HolderFieldCalculus PhysicalHolderAmbient PhysicalHolderJetBounds DivergenceJets
open scoped Topology NNReal

variable {Param Site Value : Type*} [NormedAddCommGroup Param] [NormedSpace ℝ Param] [CompleteSpace Param]
  [NormedAddCommGroup Site] [NormedSpace ℝ Site] [NormedAddCommGroup Value] [NormedSpace ℝ Value]

def derivativeEval [CompleteSpace Value] (eval : Site → Param →L[ℝ] Value) (x : Site)
    (diff : ∀ p, DifferentiableAt ℝ (fun y => eval y p) x) : Param →L[ℝ] Site →L[ℝ] Value := by
  let deriv (p : Param) := fderiv ℝ (fun y => eval y p) x
  let directional (v : Site) : Param →L[ℝ] Value := continuousLinearMapOfTendsto
    (l := 𝓝[>] (0 : ℝ)) (fun t : ℝ => t⁻¹ • (eval (x + t • v) - eval x))
    (f := fun p => deriv p v) (tendsto_pi_nhds.mpr (fun p => ((diff p).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right))
  let linear : Param →ₗ[ℝ] Site →L[ℝ] Value :=
    {toFun := deriv
     map_add' := fun left right => ContinuousLinearMap.ext fun v => (directional v).map_add left right
     map_smul' := fun scalar p => ContinuousLinearMap.ext fun v => (directional v).map_smul scalar p}
  exact ContinuousLinearMap.ofSeqClosedGraph (g := linear) (by
    intro seq p op hp ho
    ext v
    symm
    exact tendsto_nhds_unique ((directional v).continuous.continuousAt.tendsto.comp hp)
      (((ContinuousLinearMap.apply ℝ Value v).continuous.continuousAt.tendsto).comp ho))

theorem derivativeEval_apply [CompleteSpace Value] (eval : Site → Param →L[ℝ] Value) (x : Site)
    (diff : ∀ p, DifferentiableAt ℝ (fun y => eval y p) x) (p : Param) :
    derivativeEval eval x diff p = fderiv ℝ (fun y => eval y p) x := rfl

section Sampling

variable {Sample Geo Target : Type} [NormedAddCommGroup Sample] [NormedSpace ℝ Sample]
  [NormedAddCommGroup Geo] [NormedSpace ℝ Geo] [NormedAddCommGroup Target] [NormedSpace ℝ Target]

theorem sample_holder {loc : Sample → Geo} {constant : ℝ≥0} (lip : LipschitzWith constant loc)
    {compact : Set Geo} (compactness : IsCompact compact) (inside : ∀ x, loc x ∈ compact)
    {func : Geo → Target} (holder : LocalHolder 0 (1/8) func univ) :
    ∃ result : Fields Sample Target, ∀ x, result x = func (loc x) := by
  obtain ⟨bound, hb⟩ := compactness.exists_bound_of_continuousOn (holder.1.continuousOn.mono (subset_univ _))
  obtain ⟨cap, hc⟩ := holder.2 compact compactness (subset_univ _)
  let total := max (max bound 0) (max cap 0 * (constant : ℝ) ^ (1/8 : ℝ))
  have nonneg : 0 ≤ total := (le_max_right bound 0).trans (le_max_left ..)
  refine ⟨pack (bound := total) nonneg (fun x => ((hb _ (inside x)).trans (le_max_left ..)).trans (le_max_left ..)) ?_, fun _ => rfl⟩
  intro x y
  have original := hc _ (inside x) _ (inside y)
  simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] at original
  have distortion : ‖loc x - loc y‖ ≤ constant * ‖x - y‖ := by simpa only [dist_eq_norm] using lip.dist_le_mul x y
  have pow := Real.rpow_le_rpow (norm_nonneg _) distortion (by norm_num : 0 ≤ (1/8 : ℝ))
  rw [Real.mul_rpow constant.coe_nonneg (norm_nonneg _)] at pow
  exact (original.trans (mul_le_mul (le_max_left cap 0) pow (Real.rpow_nonneg (norm_nonneg _) _) (le_max_right ..))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_right ..) (weight_nonneg x y))

def sampleLinear [CompleteSpace Target] (eval : Geo → Param →L[ℝ] Target)
    {loc : Sample → Geo} {constant : ℝ≥0} (lip : LipschitzWith constant loc)
    {compact : Set Geo} (compactness : IsCompact compact) (inside : ∀ x, loc x ∈ compact)
    (holder : ∀ p, LocalHolder 0 (1/8) (fun x => eval x p) univ) : Param →L[ℝ] Fields Sample Target := by
  let existsField (p : Param) := sample_holder lip compactness inside (holder p)
  let linear : Param →ₗ[ℝ] Fields Sample Target :=
    {toFun := fun p => (existsField p).choose
     map_add' := fun p q => contDiffHolderSpace_ext fun x => ((existsField (p+q)).choose_spec x).trans <|
       ((eval (loc x)).map_add p q).trans (congrArg₂ (·+·) ((existsField p).choose_spec x).symm ((existsField q).choose_spec x).symm)
     map_smul' := fun scalar p => contDiffHolderSpace_ext fun x => ((existsField (scalar • p)).choose_spec x).trans <|
       ((eval (loc x)).map_smul scalar p).trans (congrArg (scalar • ·) ((existsField p).choose_spec x).symm)}
  exact ContinuousLinearMap.ofSeqClosedGraph (g := linear) (by
    intro seq p out hp ho
    apply contDiffHolderSpace_ext
    intro x
    symm
    rw [show linear p x = _ from (existsField p).choose_spec x]
    apply tendsto_nhds_unique ((eval (loc x)).continuous.continuousAt.tendsto.comp hp)
    apply (((pointEval x : Fields Sample Target →L[ℝ] Target).continuous.continuousAt.tendsto).comp ho).congr
    intro idx
    exact (existsField (seq idx)).choose_spec x)

theorem sampleLinear_apply [CompleteSpace Target] (eval : Geo → Param →L[ℝ] Target)
    {loc : Sample → Geo} {constant : ℝ≥0} (lip : LipschitzWith constant loc)
    {compact : Set Geo} (compactness : IsCompact compact) (inside : ∀ x, loc x ∈ compact)
    (holder : ∀ p, LocalHolder 0 (1/8) (fun x => eval x p) univ) (p : Param) (x : Sample) :
    sampleLinear eval lip compactness inside holder p x = eval (loc x) p :=
  (sample_holder lip compactness inside (holder p)).choose_spec x

end Sampling
end Cartan.HolderLinearSampling
