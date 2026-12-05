import Cartan.Lib.PhysicalSchauderVariation
import Cartan.Lib.NormalGraphJets
import Cartan.Lib.EmbeddedPatchWeightedHausdorff

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped ContDiff InnerProductSpace ENNReal

namespace Cartan.SchauderCompactGraphArea

open Round PhysicalSchauderAtlas DivergenceJets PatchHausdorffArea

variable {dim amb : ℕ} {chart : Vec dim → Vec amb} {normal : Vec amb → Vec amb}
  {graph : Vec dim → ℝ}

theorem gram_density {point : Vec dim} (hc : DifferentiableAt ℝ chart point)
    (hn : DifferentiableAt ℝ (normal ∘ chart) point) (hg : DifferentiableAt ℝ graph point) :
    Axial.areaElement (graphChart chart (normal ∘ chart) graph) point =
      density chart normal (firstJet graph point) := by
  let field := normal ∘ chart
  have slope (index : Fin dim) : first graph point index = gradient graph point index := by
    calc
      _ = inner ℝ (gradient graph point) (EuclideanSpace.single index 1) := inner_gradient_left.symm
      _ = _ := by rw [EuclideanSpace.inner_single_right]; simp
  have horiz (index : Fin dim) := NormalTube.first_graphChart (u := fun _ => graph point) hc hn
    (differentiableAt_const _) index
  have frame (index : Fin dim) : first (graphChart chart field graph) point index =
      fderiv ℝ (fun pos => normalPoint (chart pos) (normal (chart pos)) (graph point)) point (Round.axis index) +
        gradient graph point index • normalDirection (chart point) (normal (chart point)) (graph point) := by
    have h := horiz index
    have zeroFirst : first (fun _ : Vec dim => graph point) point index = 0 := by
      have hd : HasFDerivAt (fun _ : Vec dim => graph point) (0 : Vec dim →L[ℝ] ℝ) point := hasFDerivAt_const _ _
      rw [first, hd.fderiv, zero_apply]
    rw [zeroFirst, zero_smul, add_zero] at h
    rw [NormalTube.first_graphChart hc hn hg, slope]
    exact congrArg (· + gradient graph point index • normalDirection (chart point) (normal (chart point)) (graph point)) h.symm
  unfold Axial.areaElement density
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext row col
  rw [metric, frame, frame]
  rfl

theorem compact_graph_mass {support : Set (Vec dim)} (hk : IsCompact support)
    (hc : ∀ point ∈ support, ContDiffAt ℝ 1 chart point)
    (hn : ∀ point ∈ support, ContDiffAt ℝ 1 (normal ∘ chart) point)
    (hg : ∀ point ∈ support, ContDiffAt ℝ 1 graph point)
    (rank : ∀ point ∈ support, Function.Injective (fderiv ℝ (graphChart chart (normal ∘ chart) graph) point))
    (inj : InjOn (graphChart chart (normal ∘ chart) graph) support) :
    μH[(dim : ℝ)] (graphChart chart (normal ∘ chart) graph '' support) =
      ENNReal.ofReal ((normalization dim : ℝ) * ∫ point in support, density chart normal (firstJet graph point)) := by
  let moved := graphChart chart (normal ∘ chart) graph
  have regular (point) (hp : point ∈ support) : ContDiffAt ℝ 1 moved point :=
    ((hg point hp).cos.smul (hc point hp)).add ((hg point hp).sin.smul (hn point hp))
  have eqn (point) (hp : point ∈ support) : Axial.areaElement moved point = density chart normal (firstJet graph point) :=
    gram_density ((hc point hp).differentiableAt (by decide)) ((hn point hp).differentiableAt (by decide))
      ((hg point hp).differentiableAt (by decide))
  have continuousArea : ContinuousOn (Axial.areaElement moved) support := by
    rw [show Axial.areaElement moved = fun point => (fderiv ℝ moved point).normDet from
      funext fun point => (normDet_eq_areaElement moved point).symm]
    intro point hp
    exact (continuous_normDet.continuousAt.comp ((regular point hp).continuousAt_fderiv (by decide))).continuousWithinAt
  have nonneg (point : Vec dim) : 0 ≤ Axial.areaElement moved point := Real.sqrt_nonneg _
  rw [EmbeddedPatchWeightedHausdorff.chart_mass hk.measurableSet (fun point hp => (regular point hp).differentiableAt (by decide)) rank inj,
    integral_normDet_eq_gram]
  rw [← setIntegral_congr_fun hk.measurableSet eqn, ← integral_const_mul]
  exact (ofReal_integral_eq_lintegral_ofReal ((continuousOn_const.mul continuousArea).integrableOn_compact hk)
    (Eventually.of_forall fun point => mul_nonneg (normalization dim).coe_nonneg (nonneg point))).symm

end Cartan.SchauderCompactGraphArea
