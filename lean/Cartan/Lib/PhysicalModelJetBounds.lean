import Cartan.Lib.PhysicalEndpointSecondVariation
import Cartan.Lib.AngularFrameArea
import Cartan.Lib.PhysicalChamberJets
import Cartan.Lib.PolarSectionCoordinateBlocks

noncomputable section

open Set Matrix Metric
open scoped ContDiff Matrix InnerProductSpace

namespace Cartan.PhysicalModelJetBounds

open PhysicalDistanceMassForms PhysicalDistanceHomotopy PhysicalChamberForms PhysicalTrialQuadrature

theorem gram_covector_bound {size ambient : ℕ} (frame : Fin size → Vec ambient) (linear : Vec ambient →L[ℝ] ℝ) :
    quadratic (gram ℝ frame)⁻¹ (fun index => linear (frame index)) ≤ ‖linear‖ ^ 2 := by
  let covector := fun index => linear (frame index)
  let metric := gram ℝ frame
  change quadratic metric⁻¹ covector ≤ _
  by_cases hu : IsUnit metric.det
  · let weights := metric⁻¹ *ᵥ covector
    let tangent := Angular.synth frame weights
    have solve : metric *ᵥ weights = covector := by
      rw [show weights = _ from rfl, mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    have applied : linear tangent = weights ⬝ᵥ covector := by
      simp [tangent, Angular.synth, covector, dotProduct]
    have square : ‖tangent‖ ^ 2 = weights ⬝ᵥ covector := by
      rw [← real_inner_self_eq_norm_sq]
      exact (Angular.synth_inner frame weights tangent).trans (congrArg (weights ⬝ᵥ ·)
        ((Angular.pairings_synth frame weights).trans solve))
    have normBound : ‖tangent‖ ≤ ‖linear‖ := by
      have hh := (le_abs_self (linear tangent)).trans (linear.le_opNorm tangent)
      rw [applied, ← square] at hh
      by_cases positive : 0 < ‖tangent‖
      · exact (mul_le_mul_iff_left₀ positive).mp (by simpa only [sq] using hh)
      · exact (le_of_not_gt positive).trans (norm_nonneg _)
    rw [quadratic, dotProduct_comm]
    exact square.symm.le.trans (pow_le_pow_left₀ (norm_nonneg _) normBound 2)
  · simp [quadratic, nonsing_inv_apply_not_isUnit _ hu]

theorem sectionJet_bound {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (height : SignedHeight dim center) {point : ℝ × ℝ} (member : point ∈ chamber) :
    quadratic (geometry dim center point.1 point.2).metric⁻¹ (sectionJet dim center height.val point.1 point.2) ≤
      ‖fderiv ℝ (height.val ∘ Polar.sectionPoint dim) (physicalPoint center point.1 point.2)‖ ^ 2 := by
  let points := Function.uncurry (physicalPoint center)
  let scalar := height.val ∘ Polar.sectionPoint dim
  let frame := fun index => derivAxis index (physicalPoint center) point.1 point.2
  have reg : DifferentiableAt ℝ points point := (PhysicalSectionRealization.section_contDiffAt tube member).differentiableAt (by decide)
  have signed : SignedC2 dim center height.val := height.property
  have ds : Differentiable ℝ scalar := (signed.regular.differentiable (by decide)).comp
    ((Polar.contDiff_sectionPoint dim).differentiable (by decide))
  have chain : Function.uncurry (sectionHeight dim center height.val) = scalar ∘ points := rfl
  have row : sectionJet dim center height.val point.1 point.2 = fun index => fderiv ℝ scalar (points point) (frame index) := by
    ext index
    change derivAxis index (sectionHeight dim center height.val) point.1 point.2 = _
    rw [PhysicalChamberJets.axis_eq_fderiv (chain ▸ (ds (points point)).comp point reg), chain,
      fderiv_comp point (ds (points point)) reg]
    dsimp only [frame, ContinuousLinearMap.comp_apply]
    rw [PhysicalChamberJets.axis_eq_fderiv reg]
  rw [row]
  exact gram_covector_bound frame (fderiv ℝ scalar (points point))

theorem uniform_model_jet {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (model : FiberModel dim) (agrees : ModelAgrees model center) (height : SignedHeight dim center) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ point ∈ chamber, ‖model.jet center height.val point.1 point.2‖ ≤ bound := by
  let scalar := height.val ∘ Polar.sectionPoint dim
  have signed : SignedC2 dim center height.val := height.property
  have smooth : ContDiff ℝ 2 scalar := signed.regular.comp ((Polar.contDiff_sectionPoint dim).of_le (by decide))
  let unitSphere := sphere (0 : Vec 4) 1
  have compact : IsCompact unitSphere := isCompact_sphere ..
  obtain ⟨bound, cap⟩ := compact.exists_bound_of_continuousOn
    (f := fun vec => (scalar vec, fderiv ℝ scalar vec))
    (smooth.continuous.prodMk (smooth.continuous_fderiv (by decide))).continuousOn
  refine ⟨max bound 0, le_max_right .., ?_⟩
  intro point member
  let coord := physicalPoint center point.1 point.2
  have sectionMem := PhysicalHeightSection.section_mem tube (Ioo_subset_Icc_self member.1)
    (show point.2 ∈ Icc (-(Real.pi / 6)) (Real.pi / 6) from ⟨by linarith [member.2.1, Real.pi_pos], member.2.2.le⟩)
  obtain ⟨pos, _, equiv⟩ := sectionMem
  have inside : coord ∈ unitSphere := mem_sphere_zero_iff_norm.mpr <|
    (Polar.norm_sectionPoint (Nat.pos_of_ne_zero (NeZero.ne dim)) coord).symm.trans <|
      equiv ▸ mem_sphere_zero_iff_norm.mp pos.property
  have hb := cap coord inside
  rw [Prod.norm_def, max_le_iff] at hb
  have energy := sectionJet_bound tube height member
  have lift := (agrees _ _ member).2.2.1 (sectionJet dim center height.val point.1 point.2)
  rw [← lift] at energy
  apply le_trans _ (le_max_left ..)
  rw [Prod.norm_def, max_le_iff]
  exact ⟨hb.1, ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp energy).trans hb.2⟩

end Cartan.PhysicalModelJetBounds
