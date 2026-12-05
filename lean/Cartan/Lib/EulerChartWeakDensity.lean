import Cartan.Lib.PhysicalEulerAtlas
import Cartan.Lib.SchauderPhysicalFluxDerivatives
import Cartan.Lib.PhysicalJetWeakEquation
import Cartan.Proof.schauder_patch_area_variation_formula
import Cartan.Proof.schauder_tube_density_regular

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Cartan.EulerChartWeakDensity

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas PhysicalSchauderVariation
  DivergenceJets PhysicalSignedTube

variable {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  (patch : Patch (dim + 4) (dim + 6) (centerSet dim center)) (time : ℝ) {height : Height dim}

def numerator (height : Height dim) (site : Vec (dim + 4)) : ℝ :=
  source patch.chart normal time (firstJet (height ∘ patch.chart) site) -
    divergence (flux patch.chart normal time) (height ∘ patch.chart) site

variable (tube : SignedTube dim center normal) (regular : ContDiff ℝ 2 height)
  (short : inTube dim center height)

include tube regular short in
theorem regular_terms {site : Vec (dim + 4)} (inside : site ∈ ball (dim + 4) 2) :
    ContDiffAt ℝ 1 (flux patch.chart normal time ∘ firstJet (height ∘ patch.chart)) site ∧
    ContinuousAt (source patch.chart normal time ∘ firstJet (height ∘ patch.chart)) site := by
  have inThree : site ∈ ball (dim + 4) 3 := Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 3) inside
  have chartReg := (patch.regular.contDiffAt (Metric.isOpen_ball.mem_nhds inThree)).of_le
    (by decide : (2 : ℕ∞ω) ≤ 4)
  have jetReg : ContDiffAt ℝ 1 (firstJet (height ∘ patch.chart)) site :=
    contDiffAt_firstJet (regular.contDiffAt.comp site chartReg)
  have bound := short _ (SchauderShortGraphPatchGeometry.chart_mem patch inThree)
  have data := SchauderPhysicalFluxDerivatives.patch_data tube patch (jet := firstJet (height ∘ patch.chart) site)
    inThree bound.le time
  have arg := (contDiffAt_const (c := time)).prodMk jetReg
  have fluxReg := (data.1.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).comp site arg
  have sourceReg := data.2.1.comp site arg
  exact ⟨fluxReg, sourceReg.continuousAt⟩

include tube regular short in
theorem numerator_cont : ContinuousOn (numerator (normal := normal) patch time height) (ball (dim + 4) 2) := by
  let field := flux patch.chart normal time ∘ firstJet (height ∘ patch.chart)
  have divCont : ContinuousOn (fieldDivergence field) (ball (dim + 4) 2) := by
    apply continuousOn_finsetSum
    intro index _ point inside
    have hc := (regular_terms patch time tube regular short inside).1.continuousAt_fderiv one_ne_zero
    exact ((EuclideanSpace.proj index (𝕜 := ℝ)).continuous.continuousAt.comp
      (hc.clm_apply (continuousAt_const (y := axis index)))).continuousWithinAt
  have rhsCont : ContinuousOn (source patch.chart normal time ∘ firstJet (height ∘ patch.chart)) (ball (dim + 4) 2) :=
    fun _ hp => (regular_terms patch time tube regular short hp).2.continuousWithinAt
  apply (rhsCont.sub divCont).congr
  intro point inside
  change _ - divergence _ _ _ = _ - fieldDivergence field point
  rw [divergence_eq_fieldDivergence ((regular_terms patch time tube regular short inside).1.differentiableAt one_ne_zero)]
  rfl

include tube regular short in
theorem tested_numerator {test : Vec (dim + 4) → ℝ} {extension : Height dim}
    (ht : ContDiff ℝ 2 test) (compact : HasCompactSupport test) (inside : tsupport test ⊆ ball (dim + 4) 2)
    (extReg : ContDiff ℝ 2 extension)
    (liftTest : LiftsTest (centerSet dim center) patch.chart (ball (dim + 4) 2) test extension) :
    (∫ site in ball (dim + 4) 2, numerator (normal := normal) patch time height site * test site) =
      fullFirstArea dim center normal height extension - (1 - time) * fullFirstArea dim center normal 0 extension := by
  let domain := ball (dim + 4) 2
  let graph := height ∘ patch.chart
  let field := flux patch.chart normal time ∘ firstJet graph
  let rhs := source patch.chart normal time ∘ firstJet graph
  have fieldReg : ContDiffOn ℝ 1 field domain := fun _ hs =>
    (regular_terms patch time tube regular short hs).1.contDiffWithinAt
  have rhsCont : ContinuousOn rhs domain := fun _ hs =>
    (regular_terms patch time tube regular short hs).2.continuousWithinAt
  have divCont : ContinuousOn (fieldDivergence field) domain := by
    apply continuousOn_finsetSum
    intro index _ point hs
    exact ((EuclideanSpace.proj index (𝕜 := ℝ)).continuous.continuousAt.comp
      (((fieldReg.contDiffAt (Metric.isOpen_ball.mem_nhds hs)).continuousAt_fderiv one_ne_zero).clm_apply
        (continuousAt_const (y := axis index)))).continuousWithinAt
  have htOne := ht.of_le (by decide : (1 : ℕ∞ω) ≤ 2)
  have rhsInt := (integrable_mul_local_test rhsCont ht.continuous compact inside).integrableOn (s := domain)
  have divInt := (integrable_mul_local_test divCont ht.continuous compact inside).integrableOn (s := domain)
  have gradInt : Integrable (fun point => fderiv ℝ test point (field point)) := by
    apply IntegrableOn.integrable_of_forall_notMem_eq_zero (s := tsupport test)
    · exact ContinuousOn.integrableOn_compact compact
        ((htOne.continuous_fderiv one_ne_zero).continuousOn.clm_apply (fieldReg.continuousOn.mono inside))
    · intro point outside
      simp [fderiv_of_notMem_tsupport ℝ outside]
  rw [← Proof.schauder_patch_area_variation_formula dim center normal tube patch
    (Proof.schauder_tube_density_regular dim center normal tube patch) time height regular short test extension
    ht compact inside extReg liftTest]
  change _ = ∫ site in domain, rhs site * test site + fderiv ℝ test site (field site)
  rw [integral_add rhsInt gradInt.integrableOn, fieldDivergence_weak Metric.isOpen_ball fieldReg htOne compact inside,
    ← sub_eq_add_neg, ← integral_sub rhsInt divInt]
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro point hs
  change (_ - divergence _ _ _) * _ = _
  rw [divergence_eq_fieldDivergence ((regular_terms patch time tube regular short hs).1.differentiableAt one_ne_zero), sub_mul]
  rfl

end Cartan.EulerChartWeakDensity
