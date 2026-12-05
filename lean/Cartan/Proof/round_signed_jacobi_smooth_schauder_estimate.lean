import Cartan.Spec.round_signed_jacobi_smooth_schauder_estimate
import Cartan.Lib.RoundRegularSchauderAtlas
import Cartan.Lib.RoundJacobiSchauderCoefficients
import Cartan.Lib.SchauderWeightedChartLoad
import Cartan.Lib.SignedCollarAtlasEstimate

noncomputable section

open Set Metric
open scoped ContDiff

namespace Cartan.Proof

open SignedNormalHolderChart FoldedGateNormalChart RoundJacobiSchauderCoefficients

private theorem jacobi_patch_bound {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    {normal : Vec (dim + 6) → Vec (dim + 6)} {force : Vec (dim + 6) → ℝ} {time : unitInterval}
    (hyp : SignedHypersurface dim surface normal) (forceSmooth : ContDiff ℝ ∞ force)
    (collar : Collar dim surface) {operator : collar.sections 2 →L[ℝ] collar.sections 0}
    (action : JacobiAction collar normal force time operator)
    (patch : PhysicalSchauderAtlas.Patch (dim + 4) (dim + 6) (Round.inSpace surface)) :
    ∃ cap : ℝ, ∀ height : collar.sections 2,
      ContDiff ℝ Round.smoothOrder (collar.rep height) → ‖operator height‖ ≤ 1 →
      (∀ point ∈ Round.inSpace surface, |collar.rep height point| ≤ 1) →
      EllipticRegularity.HolderJetBound (ball 0 1) 2 (1 / 8) cap (collar.rep height ∘ patch.chart) := by
  have geometry : NormalTube.IsNormalChart (Round.inSpace surface) normal patch.chart (ball 0 3) :=
    ⟨RoundRegularSchauderAtlas.parametrizes hyp.closed.2.2 patch,
      by rintro _ ⟨point, _, rfl⟩; exact mem_sphere_zero_iff_norm.mp point.property, hyp.unit⟩
  let weight := fun pos => -(GaussianSection.gaussDensity patch.chart pos)
  obtain ⟨size, loadBounds⟩ := SchauderWeightedChartLoad.weighted_load_bound (dim := dim)
    geometry.contDiffOn_X (density_smooth geometry).neg
  obtain ⟨cap, estimate⟩ := SmoothBallSchauderSupremum.interior (by omega : 2 < dim + 4)
    (principal_smooth geometry) (potential_smooth geometry forceSmooth (time : ℝ)) (fun pos _ => principal_symmetric patch.chart pos)
    (fun _ mem _ nonzero => principal_positive geometry mem nonzero) size
  refine ⟨cap, ?_⟩
  intro height smooth loadSmall traceSmall
  let field := collar.rep height ∘ patch.chart
  have fieldReg : ContDiffOn ℝ ∞ field (ball 0 3) := smooth.comp_contDiffOn geometry.contDiffOn_X
  let rhs := SmoothBallSchauderSupremum.residual (RoundJacobiChartDivergence.principal patch.chart)
    (potential patch.chart normal force time) field
  have rhsEq (pos) (mem : pos ∈ ball (0 : Vec (dim + 4)) 2) : rhs pos =
      weight pos * collar.rep (operator height) (patch.chart pos) := by
    have innerMem := (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3)) mem
    have eqn := action height _ ⟨patch.chart, pos⟩ (geometry.patchAt innerMem)
    exact (residual_eq geometry fieldReg force (time : ℝ) innerMem).trans (congrArg (weight pos * ·) eqn.symm)
  obtain ⟨rhsBound, rhsOsc⟩ := loadBounds (operator height).val loadSmall
  apply estimate field fieldReg
  · intro pos mem
    exact traceSmall _ (geometry.mem (ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) mem))
  · intro pos mem
    change |rhs pos| ≤ size
    rw [rhsEq pos mem]
    exact rhsBound pos mem
  · intro pos mem other otherMem
    change |rhs pos - rhs other| ≤ _
    rw [rhsEq pos mem, rhsEq other otherMem]
    exact rhsOsc pos mem other otherMem

theorem round_signed_jacobi_smooth_schauder_estimate : Cartan.Spec.round_signed_jacobi_smooth_schauder_estimate := by
  classical
  intro dim surface normal force time hyp forceHyp collar operator action
  obtain ⟨atlas⟩ := RoundRegularSchauderAtlas.exists_atlas (hyp.closed.2.1.image continuous_subtype_val) hyp.closed.2.2
  choose caps patchBound using fun index => jacobi_patch_bound hyp forceHyp.1 collar action (atlas.patch index)
  obtain ⟨total, each⟩ := Finite.bddAbove_range caps
  obtain ⟨constant, _, uniform⟩ := SignedCollarAtlasEstimate.norm_bound_of_atlas collar atlas (le_max_left 0 total)
  apply SignedCollarAtlasEstimate.estimate_of_unit_bound collar (hyp.closed.1.image _) (cap := constant)
  intro height smooth loadSmall traceSmall
  apply uniform height
  intro index
  exact SchauderJetFamilyBounds.increase_bound (patchBound index height smooth loadSmall traceSmall)
    ((each (mem_range_self index)).trans (le_max_right ..))

end Cartan.Proof
