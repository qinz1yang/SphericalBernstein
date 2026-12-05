import Cartan.Lib.PhysicalMeridianVariationTrace
import Cartan.Lib.PhysicalSignedTestExtension

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Cartan.TerminalChamberTestEquation

open PhysicalDistanceHomotopy PhysicalChamberForms PhysicalChamberRayFirstVariation MeridianAreaBivector

def direction (dim : ℕ) (center : PhysicalCenter) (height : Height dim) : Field (Vec 4) := fun beta label =>
  Round.normalDirection (physicalPoint center beta label) (compactNormal (physicalPoint center) beta label)
    (sectionHeight dim center height beta label)

def speedField (dim : ℕ) (center : PhysicalCenter) (height : Height dim) (test : Plane → ℝ) : Field (Vec 4) :=
  fun beta label => test (beta, label) • direction dim center height beta label

theorem speed_variation_congr (dim : ℕ) (points : Field (Vec 4)) {left right : Field (Vec 4)} {site : Plane}
    (agree : Function.uncurry left =ᶠ[𝓝 site] Function.uncurry right) : variation dim points left site = variation dim points right site := by
  have row (index) : derivAxis index left site.1 site.2 = derivAxis index right site.1 site.2 := by
    unfold derivAxis
    split_ifs
    · apply Filter.EventuallyEq.deriv_eq
      have line : Tendsto (fun arg : ℝ => (arg, site.2)) (𝓝 site.1) (𝓝 site) :=
        continuous_id.continuousAt.prodMk continuousAt_const
      exact agree.comp_tendsto line
    · apply Filter.EventuallyEq.deriv_eq
      have line : Tendsto (fun arg : ℝ => (site.1, arg)) (𝓝 site.2) (𝓝 site) :=
        continuousAt_const.prodMk continuous_id.continuousAt
      exact agree.comp_tendsto line
  unfold variation tangentPair
  have atSite : left site.1 site.2 = right site.1 site.2 := agree.eq_of_nhds
  rw [row 0, row 1, atSite]

theorem terminal_chamber_tests {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    {height : Height dim} (solution : Solves dim center 1 height) (test : Plane → ℝ)
    (smooth : ContDiff ℝ ∞ test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ chamber) :
    (∫ site in chamber, variation dim (displacedSection dim center height) (speedField dim center height test) site) = 0 := by
  let probe : tests := ⟨test, Submodule.subset_span ⟨smooth, compact, inside⟩⟩
  obtain ⟨ambient, agrees⟩ := PhysicalSignedTestExtension.lift_test tube probe
  refine (setIntegral_congr_fun PhysicalTrialQuadrature.chamber_measurable ?_).trans
    (terminal_integral_zero tube solution ambient.property)
  intro site member
  apply speed_variation_congr
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds member] with loc locMem
  have atSite := agrees locMem
  change sectionHeight dim center ambient.val loc.1 loc.2 = test (loc.1, loc.2) at atSite
  change test (loc.1, loc.2) • direction dim center height loc.1 loc.2 =
    sectionHeight dim center ambient.val loc.1 loc.2 • direction dim center height loc.1 loc.2
  rw [atSite]

end Cartan.TerminalChamberTestEquation
