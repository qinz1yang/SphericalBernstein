import Cartan.Lib.RoundSignedJacobiGreen
import Cartan.Lib.RoundSignedJacobiMassShift
import Cartan.Lib.RoundSignedJacobiProjectedTest
import Cartan.Lib.SchauderPatchIntrinsicEnergy
import Cartan.Lib.ClosedChartWeakBracket

noncomputable section

open Set MeasureTheory Filter Topology InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

namespace Cartan.RoundSignedJacobiVariationalForm

open FoldedGateNormalChart SignedNormalHolderChart RoundSignedJacobiWeakAction RoundSignedJacobiProjectedTest
open RoundSignedJacobiGreen EuclidVar.Analysis.GeometricMeasure.Submanifold SchauderIntrinsicEnergyDensity
open PhysicalSchauderAtlas (ball Atlas)

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}
  {force : Vec (dim + 6) → ℝ} {collar : Collar dim surface} {time : unitInterval}
  {operator : collar.sections 2 →L[ℝ] collar.sections 0}

abbrev carrier (surface : Set (Sphere (dim + 5))) := Round.inSpace surface
abbrev haus (dim : ℕ) := (μH[((dim + 4 : ℕ) : ℝ)] : Measure (Vec (dim + 6)))
abbrev ChartAtlas (surface : Set (Sphere (dim + 5))) := Atlas (dim + 4) (dim + 6) (carrier surface)

theorem integrable {field : Vec (dim + 6) → ℝ} (atlas : ChartAtlas surface) (cont : ContinuousOn field (carrier surface)) :
    IntegrableOn field (carrier surface) (haus dim) :=
  cont.integrableOn_of_subset_isCompact (SchauderAtlasIntrinsicGeometry.compact_carrier atlas)
    (SchauderAtlasIntrinsicGeometry.compact_carrier atlas).measurableSet Subset.rfl
    (SchauderAtlasIntrinsicGeometry.hausdorff_finite_carrier atlas).ne

theorem rep_regular {order : ℕ} (height : collar.sections order) : ContDiff ℝ order (collar.rep height) :=
  contDiffOn_univ.mp (PhysicalHolderJetBounds.jetBound_norm height.val).regular

def pair (atlas : ChartAtlas surface) (collar : Collar dim surface) (leftOrder rightOrder : ℕ) :
    collar.sections leftOrder →ₗ[ℝ] collar.sections rightOrder →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun left right => surfaceIntegral surface (fun point => collar.rep left point * collar.rep right point))
    (by
      intro left other right
      change (∫ point in carrier surface, (collar.rep left point + collar.rep other point) * collar.rep right point ∂haus dim) = _
      simp only [add_mul]
      exact integral_add (integrable atlas ((rep_regular left).continuous.continuousOn.mul (rep_regular right).continuous.continuousOn))
        (integrable atlas ((rep_regular other).continuous.continuousOn.mul (rep_regular right).continuous.continuousOn)))
    (by
      intro scalar left right
      change (∫ point in carrier surface, scalar * collar.rep left point * collar.rep right point ∂haus dim) = _
      simp_rw [mul_assoc]
      exact integral_const_mul ..)
    (by
      intro left right other
      change (∫ point in carrier surface, collar.rep left point * (collar.rep right point + collar.rep other point) ∂haus dim) = _
      simp only [mul_add]
      exact integral_add (integrable atlas ((rep_regular left).continuous.continuousOn.mul (rep_regular right).continuous.continuousOn))
        (integrable atlas ((rep_regular left).continuous.continuousOn.mul (rep_regular other).continuous.continuousOn)))
    (by
      intro scalar left right
      change (∫ point in carrier surface, collar.rep left point * (scalar * collar.rep right point) ∂haus dim) = _
      simp_rw [mul_left_comm (collar.rep left _) scalar]
      exact integral_const_mul ..)

def form (atlas : ChartAtlas surface) (operator : collar.sections 2 →L[ℝ] collar.sections 0) (mass : ℝ) :=
  -((pair atlas collar 0 2).comp (shifted operator mass).toLinearMap)

abbrev energy (height : collar.sections 2) := surfaceIntegral surface (surfaceDensity (carrier surface) (collar.rep height))

structure BoundedPotential (surface : Set (Sphere (dim + 5))) (normal : Vec (dim + 6) → Vec (dim + 6))
    (force : Vec (dim + 6) → ℝ) (time : unitInterval) where
  bound : ℝ
  potential : Vec (dim + 6) → ℝ
  bounded : ∀ point ∈ carrier surface, potential point ≤ bound
  realizes : ∀ point ∈ carrier surface, ∃ patch : Round.Patch (dim + 4) (dim + 6),
    patch.At (carrier surface) point ∧ RoundJacobiChartCoefficients.potential patch.chart normal force time patch.base = potential point

theorem bounded_potential (signed : SignedHypersurface dim surface normal) (forceSmooth : ContDiff ℝ ∞ force) (time : unitInterval) :
    Nonempty (BoundedPotential surface normal force time) := by
  classical
  obtain ⟨bound, allowed⟩ := RoundSignedJacobiMassShift.exists_patch_potential_bound signed.closed signed.unit forceSmooth (time : ℝ)
  let patch (point) (hp : point ∈ carrier surface) := (allowed point hp).choose
  let coeff := fun point => if hp : point ∈ carrier surface then RoundJacobiChartCoefficients.potential
    (patch point hp).chart normal force time (patch point hp).base else 0
  exact ⟨⟨bound, coeff, fun point hp => by simpa [coeff, hp] using (allowed point hp).choose_spec.2,
    fun point hp => ⟨patch point hp, (allowed point hp).choose_spec.1, by simp [coeff, hp]⟩⟩⟩

def density (coeff : BoundedPotential surface normal force time) (mass : ℝ) (left right : collar.sections 2)
    (point : Vec (dim + 6)) := ⟪tangGrad (carrier surface) (collar.rep left) point,
        tangGrad (carrier surface) (collar.rep right) point⟫_ℝ +
      (mass - coeff.potential point) * collar.rep left point * collar.rep right point

theorem represents (signed : SignedHypersurface dim surface normal) (action : JacobiAction collar normal force time operator)
    (atlas : ChartAtlas surface) (coeff : BoundedPotential surface normal force time) (mass : ℝ) (left right : collar.sections 2) :
    IntegrableOn (density coeff mass left right) (carrier surface) (haus dim) ∧
      form atlas operator mass left right = surfaceIntegral surface (density coeff mass left right) := by
  let strong := collar.rep left
  let test := collar.rep right
  let output := collar.rep (shifted operator mass left)
  let main := fun point => - (output point * test point)
  obtain ⟨flux, fluxReg, fluxRep⟩ := exists_flux signed.closed signed.unit (rep_regular left)
  let divergence := tangentialDivergenceT (carrier surface) flux
  let correction := fun point => test point * divergence point + fderiv ℝ test point (flux point)
  have tangent (point) (hp : point ∈ carrier surface) : flux point ∈ tangentSpaceT (carrier surface) point :=
    fluxRep hp ▸ Submodule.starProjection_apply_mem _ _
  have testReg : ContDiff ℝ 1 test := (rep_regular right).of_le (by decide)
  have zero := integral_green_zero signed.closed fluxReg tangent testReg
  have divCont : ContinuousOn divergence (carrier surface) := by
    have traceCont : Continuous (fun op : Vec (dim + 6) →L[ℝ] Vec (dim + 6) => LinearMap.trace ℝ (Vec (dim + 6)) op.toLinearMap) :=
      ((LinearMap.trace ℝ (Vec (dim + 6))).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional
    exact (traceCont.comp_continuousOn ((fluxReg.continuous_fderiv one_ne_zero).continuousOn.clm_comp
      (tangent_basics.2 _ _ _ _ (SchauderAtlasIntrinsicGeometry.atlas_submanifold atlas)).2)).congr
        fun point _ => (ClosedChartWeakBracket.trace_projected (carrier surface) point _).symm
  have correctionInt : IntegrableOn correction (carrier surface) (haus dim) := integrable atlas
    ((testReg.continuous.continuousOn.mul divCont).add ((testReg.continuous_fderiv one_ne_zero).continuousOn.clm_apply fluxReg.continuous.continuousOn))
  have mainInt : IntegrableOn main (carrier surface) (haus dim) := integrable atlas
    (((rep_regular (shifted operator mass left)).continuous.continuousOn.mul testReg.continuous.continuousOn).neg)
  have equality : EqOn (fun point => main point + correction point) (density coeff mass left right) (carrier surface) := by
    intro point hp
    obtain ⟨⟨chart, base⟩, atPatch, pot⟩ := coeff.realizes point hp
    obtain ⟨rfl, domain, hb, param⟩ := atPatch
    have lap := laplace_eq_div signed.closed (rep_regular left) fluxReg fluxRep param hb
    have applied := action left (chart base) ⟨chart, base⟩ (RoundVar.chart_patchAt param hb)
    have eqn : output (chart base) = divergence (chart base) + (coeff.potential (chart base) - mass) * strong (chart base) := by
      change collar.rep (operator left) _ + (-mass) * strong _ = _
      rw [applied, ← pot]
      simp only [Round.jacobi, RoundJacobiChartCoefficients.potential, map_smul, smul_eq_mul] at *
      change _ = tangentialDivergenceT _ _ _ + _
      rw [← lap]
      dsimp only [Function.comp_apply, strong]
      ring
    have derivative : fderiv ℝ test (chart base) (flux (chart base)) =
        ⟪tangGrad (carrier surface) (collar.rep left) (chart base), tangGrad (carrier surface) test (chart base)⟫_ℝ := by
      rw [← inner_gradient_left, real_inner_comm (flux (chart base)) (gradient test (chart base))]
      rw [← fluxRep hp]
      have projected := (tangentSpaceT (carrier surface) (chart base)).inner_starProjection_left_eq_right
        (flux (chart base)) (gradient test (chart base))
      rwa [Submodule.starProjection_eq_self_iff.mpr (tangent _ hp)] at projected
    change -(output _ * test _) + (test _ * divergence _ + fderiv ℝ test _ (flux _)) = _
    rw [eqn, derivative]
    dsimp only [density, strong, test]
    ring
  have ae := (ae_restrict_mem (μ := haus dim) (SchauderAtlasIntrinsicGeometry.compact_carrier atlas).measurableSet).mono equality
  refine ⟨(mainInt.add correctionInt).congr ae, ?_⟩
  change -(∫ point in carrier surface, output point * test point ∂haus dim) = _
  rw [← integral_neg]
  calc
    _ = (∫ point in carrier surface, main point ∂haus dim) + ∫ point in carrier surface, correction point ∂haus dim :=
      by rw [show (∫ point in carrier surface, correction point ∂haus dim) = 0 from zero, add_zero]
    _ = _ := (integral_add mainInt correctionInt).symm.trans (integral_congr_ae ae)

theorem symmetric_coercive (signed : SignedHypersurface dim surface normal) (action : JacobiAction collar normal force time operator)
    (atlas : ChartAtlas surface) (coeff : BoundedPotential surface normal force time) {mass : ℝ} (large : coeff.bound + 1 ≤ mass) :
    (∀ left right, form atlas operator mass left right = form atlas operator mass right left) ∧
    ∀ field, energy field ≤ form atlas operator mass field field := by
  have represents' := represents signed action atlas coeff mass
  constructor
  · intro left right
    rw [(represents' left right).2, (represents' right left).2]
    apply setIntegral_congr_fun (SchauderAtlasIntrinsicGeometry.compact_carrier atlas).measurableSet
    intro point _
    simp only [density, real_inner_comm (tangGrad _ (collar.rep left) _)]
    ring
  · intro field
    rw [(represents' field field).2]
    apply setIntegral_mono_on (integrable atlas (surfaceDensity_continuousOn atlas (rep_regular field)))
      (represents' field field).1 (SchauderAtlasIntrinsicGeometry.compact_carrier atlas).measurableSet
    intro point hp
    simp only [surfaceDensity, density, real_inner_self_eq_norm_sq, tangGrad]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (show coeff.potential point + 1 ≤ mass by linarith [coeff.bounded point hp]))
      (sq_nonneg (collar.rep field point))]

end Cartan.RoundSignedJacobiVariationalForm
