import Cartan.Lib.PlaneParametricEulerEquation
import Cartan.Lib.TerminalChamberTestEquation
import Cartan.Proof.physical_short_displaced_meridian_regular

noncomputable section

open Set Filter
open scoped Topology ContDiff InnerProductSpace

namespace Cartan.PhysicalMeridianEulerEquation

open PlaneParametricEulerEquation PhysicalChamberForms PhysicalDistanceHomotopy
open MeridianAreaBivector hiding Plane

def meridianArea (dim : ℕ) (data : Jet) := orbitWeight dim data.1 * ‖blade data.2.1 data.2.2‖

theorem area_regular {data : Jet} (dim : ℕ) (nonzero : blade data.2.1 data.2.2 ≠ 0) : ContDiffAt ℝ ∞ (meridianArea dim) data :=
  ((orbitWeight_smooth dim).contDiffAt.comp _ contDiffAt_fst).mul ((blade_smooth.contDiffAt.comp _ contDiffAt_snd).norm ℝ nonzero)

theorem area_derivative {data : Jet} (dim : ℕ) (nonzero : blade data.2.1 data.2.2 ≠ 0) (change : Jet) :
    fderiv ℝ (meridianArea dim) data change = SymmetricWeightedNormVariation.rate (blade data.2.1 data.2.2)
      (fderiv ℝ (Function.uncurry blade) data.2 change.2) (orbitWeight dim data.1)
      (fderiv ℝ (orbitWeight dim) data.1 change.1) := by
  let line := fun step : ℝ => data + step • change
  have atZero : line 0 = data := by simp [line]
  have stepDer : HasDerivAt line change 0 := by simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const change).const_add data
  have columns : HasDerivAt (fun step => (line step).2) change.2 0 := by
    simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const change.2).const_add data.2
  have pointDer : HasDerivAt (fun step => (line step).1) change.1 0 := by
    simpa [line] using ((hasDerivAt_id' (0 : ℝ)).smul_const change.1).const_add data.1
  have bladeDer := (blade_smooth.differentiable (by simp) (line 0).2).hasFDerivAt.comp_hasDerivAt 0 columns
  have weightDer := ((orbitWeight_smooth dim).differentiable (by simp) (line 0).1).hasFDerivAt.comp_hasDerivAt 0 pointDer
  have normDer := bladeDer.norm_sq.sqrt (by simpa [atZero, Function.uncurry] using (pow_ne_zero 2 (norm_ne_zero_iff.mpr nonzero)))
  simp only [Function.comp_apply, Real.sqrt_sq (norm_nonneg _), atZero] at normDer
  have computed := weightDer.mul normDer
  have actual := ((area_regular dim (atZero.symm ▸ nonzero)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 stepDer
  have eqn := actual.unique (show HasDerivAt ((meridianArea dim) ∘ line) _ 0 from computed)
  rw [atZero] at eqn
  rw [eqn]
  simp only [Function.comp_apply, atZero, SymmetricWeightedNormVariation.rate,
    show Function.uncurry blade data.2 = blade data.2.1 data.2.2 from rfl]
  ring

theorem blade_nonzero {physical : Field Point} {site : Plane} (reg : ContDiffAt ℝ 2 (Function.uncurry physical) site)
    (independent : LinearIndependent ℝ (fun index => derivAxis index physical site.1 site.2)) :
    blade (jet (Function.uncurry physical) site).2.1 (jet (Function.uncurry physical) site).2.2 ≠ 0 := by
  apply PhysicalChamberAreaBlade.minors_ne_zero
  apply (PhysicalChamberAreaBlade.det_ne_zero_iff _).mp
  apply Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
  simpa only [PhysicalChamberJets.axis_eq_fderiv (reg.differentiableAt (by decide))] using independent

theorem rate_eq_variation {physical velocity : Field Point} {site : Plane} (dim : ℕ)
    (reg : ContDiffAt ℝ 2 (Function.uncurry physical) site)
    (independent : LinearIndependent ℝ (fun index => derivAxis index physical site.1 site.2))
    (velReg : DifferentiableAt ℝ (Function.uncurry velocity) site) :
    fderiv ℝ (meridianArea dim) (jet (Function.uncurry physical) site) (jet (Function.uncurry velocity) site) =
      PhysicalChamberRayFirstVariation.variation dim physical velocity site := by
  rw [area_derivative dim (blade_nonzero reg independent)]
  simp only [PhysicalChamberRayFirstVariation.variation, PhysicalChamberRayFirstVariation.tangentPair,
    PhysicalChamberJets.axis_eq_fderiv (reg.differentiableAt (by decide)), PhysicalChamberJets.axis_eq_fderiv velReg]
  rfl

theorem regular_meridian {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (small : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) {height : Height dim} (signed : SignedC2 dim center height)
    (gate : Gate dim center height (1 / 2000)) : FoldedEndpointOrbits.RegularMeridian (displacedSection dim center height) :=
  Proof.physical_short_displaced_meridian_regular dim center normal small tube bounds height signed
    (fun value member => by linarith [gate.1 value member])

theorem direction_regular {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) {height : Height dim} (signed : SignedC2 dim center height)
    {site : Plane} (member : site ∈ chamber) : ContDiffAt ℝ 1 (Function.uncurry (TerminalChamberTestEquation.direction dim center height)) site := by
  have position := (PhysicalSectionRealization.section_contDiffAt tube member).of_le (by decide : (1 : ℕ∞ω) ≤ 4)
  have normalReg := (PhysicalSectionRayDifferential.section_data tube member).1.of_le (by decide : (1 : ℕ∞ω) ≤ 3)
  have heightReg : ContDiffAt ℝ 1 (Function.uncurry (sectionHeight dim center height)) site :=
    ((signed.regular.of_le (by decide)).contDiffAt.comp _ (((Polar.contDiff_sectionPoint dim).of_le (by decide)).contDiffAt.comp _ position))
  exact (heightReg.sin.neg.smul position).add (heightReg.cos.smul normalReg)

theorem terminal_ray_equation {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (small : dim = 4 ∨ dim = 6) (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)
    {height : Height dim} (solution : Solves dim center 1 height) (gate : Gate dim center height (1 / 2000)) :
    ∀ site ∈ chamber, residual (meridianArea dim) (Function.uncurry (displacedSection dim center height)) site
      (TerminalChamberTestEquation.direction dim center height site.1 site.2) = 0 := by
  let _ : NeZero dim := ⟨by omega⟩
  have meridian := regular_meridian small tube bounds solution.1 gate
  let physical := displacedSection dim center height
  let speed := Function.uncurry (TerminalChamberTestEquation.direction dim center height)
  apply tested_residual (speed := speed) (isOpen_Ioo.prod isOpen_Ioo)
    (fun loc member => (meridian _ _ member).1)
    (fun loc member => (area_regular dim (blade_nonzero (meridian _ _ member).1 (meridian _ _ member).2.2.1)).of_le (by simp))
    (fun loc member => direction_regular tube solution.1 member)
  intro test smooth compact inside
  refine (MeasureTheory.setIntegral_congr_fun PhysicalTrialQuadrature.chamber_measurable ?_).trans
    (TerminalChamberTestEquation.terminal_chamber_tests tube solution test smooth compact inside)
  intro site member
  exact rate_eq_variation (velocity := TerminalChamberTestEquation.speedField dim center height test) dim
    (meridian _ _ member).1 (meridian _ _ member).2.2.1
    ((smooth.differentiable (by simp) site).smul ((direction_regular tube solution.1 member).differentiableAt one_ne_zero))

end Cartan.PhysicalMeridianEulerEquation
