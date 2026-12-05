import Cartan.Lib.FoldedEnergyTestRealization

noncomputable section

open Set Filter MeasureTheory Function
open scoped ContDiff Topology

namespace Cartan.FoldedMixedTestForms

open Folded SharpContinuation FoldedEnergyTesting FoldedContactWeakVariation FoldedEnergyJetSpace FoldedGatedEnergyIntegrability
open FoldedPrescribedVolumePairing FoldedAreaJetVariations FoldedEnergyTestRealization

structure RegularBase (param : ℝ) (sectionMap : Field (Vec 4)) (base : Field ℝ) : Prop where
  smooth : ChamberSmooth base
  joint : ∀ site ∈ chamber, ContDiffAt ℝ ∞ (uncurry (density (sectionSlice sectionMap) param)) (site,jetAt base site)

variable {param : ℝ} {sectionMap : Field (Vec 4)} {base : Field ℝ}

private theorem lift_add (first second : Jet) : ((0, first + second) : Joint) = (0,first) + (0,second) := by simp
private theorem lift_sub (first second : Jet) : ((0, first - second) : Joint) = (0,first) - (0,second) := by simp
private theorem lift_smul (coeff : ℝ) (first : Jet) : ((0, coeff • first) : Joint) = coeff • (0,first) := by simp

theorem curvature_add_left (lag : Integrand) (point : Joint) (first second test : Jet) :
    curvature lag point (first + second) test = curvature lag point first test + curvature lag point second test := by
  simp only [curvature, lift_add, map_add, ContinuousLinearMap.add_apply]

theorem curvature_sub_left (lag : Integrand) (point : Joint) (first second test : Jet) :
    curvature lag point (first - second) test = curvature lag point first test - curvature lag point second test := by
  simp only [curvature, lift_sub, map_sub, ContinuousLinearMap.sub_apply]

theorem curvature_smul_left (lag : Integrand) (point : Joint) (coeff : ℝ) (first test : Jet) :
    curvature lag point (coeff • first) test = coeff * curvature lag point first test := by
  simp only [curvature, lift_smul, map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem mixed_add_left (reg : RegularBase param sectionMap base) {first second : Field ℝ} (hf : ChamberSmooth first)
    (hs : ChamberSmooth second) (test : chamberTests) : mixed param sectionMap base (first + second) (testField test) =
      mixed param sectionMap base first (testField test) + mixed param sectionMap base second (testField test) := by
  let lag := uncurry (density (sectionSlice sectionMap) param)
  unfold mixed
  rw [← integral_add (mixed_integral reg.smooth hf reg.joint test).1 (mixed_integral reg.smooth hs reg.joint test).1]
  apply integral_congr_ae
  filter_upwards [ae_interior] with site inside
  have member : site ∈ chamber := ⟨mem_univ _,inside⟩
  simp only [mixedDensity, jet_add (chamber_diff hf member) (chamber_diff hs member), curvature_add_left, mul_add]

theorem mixed_sub_left (reg : RegularBase param sectionMap base) {first second : Field ℝ} (hf : ChamberSmooth first)
    (hs : ChamberSmooth second) (test : chamberTests) : mixed param sectionMap base (first - second) (testField test) =
      mixed param sectionMap base first (testField test) - mixed param sectionMap base second (testField test) := by
  unfold mixed
  rw [← integral_sub (mixed_integral reg.smooth hf reg.joint test).1 (mixed_integral reg.smooth hs reg.joint test).1]
  apply integral_congr_ae
  filter_upwards [ae_interior] with site inside
  have member : site ∈ chamber := ⟨mem_univ _,inside⟩
  simp only [mixedDensity, jet_sub (chamber_diff hf member) (chamber_diff hs member), curvature_sub_left, mul_sub]

theorem mixed_smul_left (coeff : ℝ) (first : Field ℝ) (test : chamberTests) :
    mixed param sectionMap base (coeff • first) (testField test) = coeff * mixed param sectionMap base first (testField test) := by
  unfold mixed; rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with site
  simp only [mixedDensity, jet_smul, curvature_smul_left]; ring

theorem mixed_comm (reg : RegularBase param sectionMap base) (first second : Field ℝ) :
    mixed param sectionMap base first second = mixed param sectionMap base second first := by
  apply integral_congr_ae
  filter_upwards [ae_interior] with site inside
  exact congrArg (fun x : ℝ => 3 * x) (curvature_symmetric (reg.joint site ⟨mem_univ _,inside⟩) ..)

def form (reg : RegularBase param sectionMap base) : chamberTests →ₗ[ℝ] chamberTests →ₗ[ℝ] ℝ where
  toFun left := {
    toFun := fun right => mixed param sectionMap base (testField left) (testField right)
    map_add' := fun first second => by
      rw [mixed_comm reg _ (testField (first + second)), mixed_comm reg _ (testField first), mixed_comm reg _ (testField second)]
      exact mixed_add_left reg (test_smooth first) (test_smooth second) left
    map_smul' := fun coeff right => by
      rw [mixed_comm reg _ (testField (coeff • right)), mixed_comm reg _ (testField right)]
      exact mixed_smul_left coeff (testField right) left }
  map_add' first second := LinearMap.ext fun test => mixed_add_left reg (test_smooth first) (test_smooth second) test
  map_smul' coeff left := LinearMap.ext fun test => mixed_smul_left coeff (testField left) test

theorem change_bound {moving : MovingData} {rows : BandRows} (chart : Prepared moving param rows)
    {first second : Field ℝ} (hf : RegularBase param (roundSection moving rows) first) (hs : RegularBase param (roundSection moving rows) second)
    {loss : ℝ} (lossPos : 0 ≤ loss) (diagonal : ∀ test : chamberTests,
      |areaHessian param (roundSection moving rows) first test - areaHessian param (roundSection moving rows) second test| ≤
        loss * energySq param (roundSection moving rows) (testField test)) (left right : chamberTests) :
    |mixed param (roundSection moving rows) first (testField left) (testField right) -
      mixed param (roundSection moving rows) second (testField left) (testField right)| ≤ loss * ‖testMap chart left‖ * ‖testMap chart right‖ := by
  apply diagonal_to_mixed (testMap chart) (form hf - form hs) _ lossPos _ left right
  · intro left right
    exact congrArg₂ (· - ·) (mixed_comm hf _ _) (mixed_comm hs _ _)
  · intro test
    have bound := diagonal test
    rw [hessian_eq_mixed hf.smooth hf.joint, hessian_eq_mixed hs.smooth hs.joint] at bound
    rw [norm_testMap, energyNorm, Real.sq_sqrt (FoldedBufferedEnergyMass.energySq_nonneg chart.buffer chart.positive.le _)]
    exact bound

end Cartan.FoldedMixedTestForms
