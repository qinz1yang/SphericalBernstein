import Cartan.Lib.ScalarGraphFrameEquation

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace Cartan.DenseFrameGraphSmoothness

open EuclideanScalarGraphCoordinates SphericalConeCurveFrames EuclideanGraphSlopeEnergy DivergenceJets

theorem smooth_on_chart {dim : ℕ} (dimPos : 1 ≤ dim) {surface sample : Set (Vec (dim+1))}
    (dense : surface ⊆ closure sample) (frames : ∀ point ∈ sample, FlatFrame dim surface point)
    (index : Fin (dim+1)) {graph : Vec dim → ℝ} {domain : Set (Vec dim)} {region : Set (Vec (dim+1))}
    (opened : IsOpen domain) (openRegion : IsOpen region) (reg : ContDiffOn ℝ 2 graph domain)
    (values : ∀ base ∈ domain, insert index base (graph base) ∈ surface ∩ region)
    (equation : ∀ value ∈ surface ∩ region, value index = graph (drop index value)) : ContDiffOn ℝ ∞ graph domain := by
  let velocity := flux ∘ gradient graph
  have jetReg : ContDiffOn ℝ 1 (firstJet graph) domain := fun point member =>
    (contDiffAt_firstJet (reg.contDiffAt (opened.mem_nhds member))).contDiffWithinAt
  have gradReg : ContDiffOn ℝ 1 (gradient graph) domain := contDiff_snd.comp_contDiffOn (contDiff_snd.comp_contDiffOn jetReg)
  have velReg : ContDiffOn ℝ 1 velocity domain := (flux_smooth.of_le (by simp)).comp_contDiffOn gradReg
  have divCont : ContinuousOn (fieldDivergence velocity) domain := continuousOn_finsetSum _ (fun slot _ =>
    (EuclideanSpace.proj slot (𝕜 := ℝ)).continuous.comp_continuousOn
      ((velReg.continuousOn_fderiv_of_isOpen opened le_rfl).clm_apply continuousOn_const))
  have zero (base) (member : base ∈ domain) : fieldDivergence velocity base = 0 := by
    let point := insert index base (graph base)
    have center : drop index point = base := drop_insert ..
    have near : ∀ᶠ value in 𝓝 point, value ∈ region ∧ drop index value ∈ domain :=
      (openRegion.eventually_mem (values base member).2).and ((drop index).continuous.continuousAt.eventually
        (opened.eventually_mem (center.symm ▸ member)))
    have often := (mem_closure_iff_frequently.mp (dense (values base member).1)).and_eventually near
    have equal : ∃ᶠ value in 𝓝 point, (fieldDivergence velocity ∘ drop index) value = 0 := by
      refine often.mono fun value h => ScalarGraphFrameEquation.point_equation (frames _ h.1) index
        (reg.contDiffAt (opened.mem_nhds h.2.2)) ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (openRegion.mem_nhds h.2.1)] with next hs hr
      exact equation next ⟨hs, hr⟩
    have cont := (divCont.continuousAt (opened.mem_nhds (center.symm ▸ member))).comp (drop index).continuous.continuousAt
    have result : (fieldDivergence velocity ∘ drop index) point ∈ ({0} : Set ℝ) := isClosed_singleton.mem_of_frequently_of_tendsto equal cont
    simpa only [Function.comp_apply, mem_singleton_iff, center] using result
  apply ConformalMinimalGraphRegularity.smooth_of_weighted_area_tests (weight := fun _ => 1) dimPos opened contDiff_const (fun _ => zero_lt_one) reg
  intro test smooth compact inside
  have ibp := fieldDivergence_weak opened velReg (smooth.of_le (by simp)) compact inside
  simp only [one_mul, fderiv_const_apply, _root_.zero_apply, zero_mul, integral_zero, neg_zero]
  change (∫ point in domain, fderiv ℝ test point (velocity point)) = 0
  rw [ibp]; simp [setIntegral_congr_fun opened.measurableSet (fun loc hl =>
    show fieldDivergence velocity loc * test loc = (0 : ℝ) from by rw [zero loc hl, zero_mul])]

end Cartan.DenseFrameGraphSmoothness
