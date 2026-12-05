import Cartan.Lib.PhysicalAreaJetDensity

noncomputable section

open Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace Cartan.MeridianAreaBivector

abbrev Plane := ℝ × ℝ

abbrev blade := PhysicalChamberAreaBlade.minors

abbrev orbitWeight := PhysicalAreaJetDensity.orbitWeight

theorem blade_smooth : ContDiff ℝ ∞ (Function.uncurry blade) := PhysicalChamberAreaBlade.minors_smooth

theorem orbitWeight_smooth (dim : ℕ) : ContDiff ℝ ∞ (orbitWeight dim) := by
  unfold orbitWeight PhysicalAreaJetDensity.orbitWeight
  simp [Fin.prod_univ_three, gap]
  fun_prop

theorem physical_density (dim : ℕ) (points : Field (Vec 4)) (beta label : ℝ) :
    (physicalGeometry dim points beta label).density =
      ‖blade (derivAxis 0 points beta label) (derivAxis 1 points beta label)‖ * orbitWeight dim (points beta label) := by
  change √(Matrix.gram ℝ (fun index => derivAxis index points beta label)).det * _ * _ = _
  rw [PhysicalChamberAreaBlade.gram_sqrt, mul_assoc]
  rfl

def spatial (family : ℝ × Plane → Vec 4) (index : Fin 2) (data : ℝ × Plane) : Vec 4 :=
  fderiv ℝ family data (0, PhysicalChamberJets.axis index)

def oriented (family : ℝ × Plane → Vec 4) (data : ℝ × Plane) : Vec 6 :=
  blade (spatial family 0 data) (spatial family 1 data)

theorem oriented_regular {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) : ContDiff ℝ 1 (oriented family) := by
  have vel (index) : ContDiff ℝ 1 (spatial family index) :=
    (reg.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const
  exact (blade_smooth.of_le (by simp)).comp ((vel 0).prodMk (vel 1))

theorem tangent_eq {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) (step : ℝ)
    {points : Field (Vec 4)} {pair : Plane} (agree : Function.uncurry points =ᶠ[𝓝 pair] fun loc => family (step, loc))
    (index : Fin 2) : derivAxis index points pair.1 pair.2 = spatial family index (step, pair) := by
  have inclusion := (hasFDerivAt_const (𝕜 := ℝ) step pair).prodMk (hasFDerivAt_id pair (𝕜 := ℝ))
  have chain := ((reg.differentiable (by decide) (step, pair)).hasFDerivAt.comp pair inclusion).congr_of_eventuallyEq agree
  rw [PhysicalChamberJets.axis_eq_fderiv chain.differentiableAt index, chain.fderiv]
  simp [spatial]

theorem family_density {family : ℝ × Plane → Vec 4} (reg : ContDiff ℝ 2 family) (dim : ℕ) (step : ℝ)
    {points : Field (Vec 4)} {pair : Plane} (agree : Function.uncurry points =ᶠ[𝓝 pair] fun loc => family (step, loc)) :
    (physicalGeometry dim points pair.1 pair.2).density =
      ‖oriented family (step, pair)‖ * orbitWeight dim (family (step, pair)) := by
  rw [physical_density, tangent_eq reg step agree 0, tangent_eq reg step agree 1]
  change _ * orbitWeight dim (Function.uncurry points pair) = _
  rw [agree.eq_of_nhds]
  rfl

end Cartan.MeridianAreaBivector
