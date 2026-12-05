import Cartan.Lib.PhysicalSecantUniformData
import Cartan.Lib.SchauderPhysicalFluxDerivatives
import Cartan.Lib.SchauderCompactEllipticity

noncomputable section

open Set Metric InnerProductSpace
open scoped ContDiff NNReal

namespace Cartan.PhysicalSecantPatchData

open DivergenceJets PhysicalSecantUniformData SchauderCompactJetPullback
open PhysicalSchauderAtlas PhysicalDistanceSchauder

private theorem compact_bounds {Base Target : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Target] [NormedSpace ℝ Target] {domain : Set Base} {field : Base → Target}
    (compact : IsCompact domain) (regular : ∀ point ∈ domain, ContDiffAt ℝ 1 field point) :
    ∃ cap : ℝ, 0 ≤ cap ∧ (∀ point ∈ domain, ‖field point‖ ≤ cap) ∧
      ∀ left ∈ domain, ∀ right ∈ domain, ‖field left - field right‖ ≤ cap * ‖left-right‖ := by
  have localLip : LocallyLipschitzOn domain field := by
    intro point member
    obtain ⟨constant, region, near, lip⟩ := (regular point member).exists_lipschitzOnWith
    exact ⟨constant, region, mem_nhdsWithin_of_mem_nhds near, lip⟩
  obtain ⟨constant, lip⟩ := localLip.exists_lipschitzOnWith_of_compact compact
  obtain ⟨size, bounded⟩ := compact.exists_bound_of_continuousOn (fun point member => (regular point member).continuousAt.continuousWithinAt)
  refine ⟨max size (constant : ℝ), constant.coe_nonneg.trans (le_max_right ..), fun point hm => (bounded point hm).trans (le_max_left ..), ?_⟩
  intro left hl right hr
  simpa only [dist_eq_norm] using (lip.dist_le_mul left hl right hr).trans
    (mul_le_mul_of_nonneg_right (le_max_right size (constant : ℝ)) (dist_nonneg ..))

theorem patch_box {dim : ℕ} {center : PhysicalCenter} {normal : Vec (dim+6) → Vec (dim+6)}
    (tube : PhysicalSignedTube.SignedTube dim center normal) (patch : Patch (dim+4) (dim+6) (centerSet dim center))
    (bound : ℝ) : ∃ lower cap : ℝ, 0 < lower ∧ 0 ≤ cap ∧ ∀ time : Icc (0 : ℝ) 1,
      BoxData (jetBox (dim+4) (1/320000) bound) lower cap (flux patch.chart normal time) (source patch.chart normal time) := by
  let box := jetBox (dim+4) (1/320000) bound
  let domain := Icc (0 : ℝ) 1 ×ˢ box
  let fluxMap := flux patch.chart normal
  let sourceMap := source patch.chart normal
  let derivatives := fun pair : ℝ × Jet (dim+4) => fderiv ℝ (fluxMap pair.1) pair.2
  let coefficient := fun pair : ℝ × Jet (dim+4) => slopeDerivative (fluxMap pair.1) pair.2
  have compact : IsCompact domain := isCompact_Icc.prod (compact_jetBox ..)
  have data (pair) (hm : pair ∈ domain) := SchauderPhysicalFluxDerivatives.patch_data tube patch
    (jet := pair.2) (closedBall_subset_ball (by norm_num : (2 : ℝ) < 3) hm.2.1)
    ((abs_le.mpr hm.2.2.1).trans (by norm_num : (1 / 320000 : ℝ) ≤ 1 / 1024)) pair.1
  have regular (pair) (hm : pair ∈ domain) : ContDiffAt ℝ 1 derivatives pair := by
    let params := fun arg : (ℝ × Jet (dim+4)) × Jet (dim+4) => (arg.1.1,arg.2)
    have paramsReg : ContDiff ℝ 2 params := by dsimp [params]; fun_prop
    have jetReg := (data pair hm).1.comp (f := params) (pair,pair.2) paramsReg.contDiffAt
    exact jetReg.fderiv (f := fun (pair : ℝ × Jet (dim+4)) jet => fluxMap pair.1 jet)
      (g := Prod.snd) (contDiffAt_snd (n := 1)) (by decide)
  have coeffCont : ContinuousOn coefficient domain := by
    intro pair hm
    let includeSlope := PhysicalSecantJetEquation.insertSlope (dim+4)
    have agree (other) (ho : other ∈ domain) : coefficient other = (derivatives other).comp includeSlope := by
      ext1 vector
      exact slopeDerivative_apply (((data other ho).1.comp (f := fun jet : Jet (dim+4) => (other.1, jet)) other.2
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by decide)) vector
    exact (((regular pair hm).continuousAt.clm_comp continuousAt_const).continuousWithinAt).congr_of_mem
      (fun point hpoint => agree point hpoint) hm
  obtain ⟨lower, _, lowerPos, _, elliptic⟩ := SchauderCompactEllipticity.uniform_bounds compact coeffCont
    (fun pair hm => (data pair hm).2.2.2)
  obtain ⟨firstCap, firstPos, firstSize, firstLip⟩ := compact_bounds compact regular
  obtain ⟨secondCap, _, _, secondLip⟩ := compact_bounds compact (fun pair hm => (data pair hm).2.1)
  refine ⟨lower, max firstCap secondCap, lowerPos, firstPos.trans (le_max_left ..), ?_⟩
  intro time
  have mem (jet) (hm : jet ∈ box) : ((time : ℝ), jet) ∈ domain := ⟨time.property, hm⟩
  refine ⟨fun jet hm => ((data _ (mem jet hm)).1.comp (f := fun jet : Jet (dim+4) => ((time : ℝ),jet)) jet
      (contDiffAt_const.prodMk contDiffAt_id)).of_le (by decide),
    fun jet hm => (data _ (mem jet hm)).2.1.comp (f := fun jet : Jet (dim+4) => ((time : ℝ),jet)) jet
      (contDiffAt_const.prodMk contDiffAt_id),
    fun jet hm => (firstSize _ (mem jet hm)).trans (le_max_left ..), ?_, ?_,
    fun jet hm vector => (elliptic _ (mem jet hm) vector).1⟩
  · intro left hl right hr
    simpa [derivatives, fluxMap, Prod.norm_def] using (firstLip _ (mem left hl) _ (mem right hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_left firstCap secondCap) (norm_nonneg _))
  · intro left hl right hr
    simpa [Function.uncurry, Prod.norm_def] using (secondLip _ (mem left hl) _ (mem right hr)).trans
      (mul_le_mul_of_nonneg_right (le_max_right firstCap secondCap) (norm_nonneg _))

end Cartan.PhysicalSecantPatchData
