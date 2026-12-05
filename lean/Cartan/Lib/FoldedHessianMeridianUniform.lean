import Cartan.Lib.FoldedHessianMeridianCharts
import Cartan.Proof.folded_square_radial_stability
import Cartan.Proof.folded_square_reference_chart

noncomputable section

namespace Cartan.FoldedHessianMeridianUniform

open Set Filter Topology Folded FoldedCenterPreparation FoldedSquareTube FoldedRowBanachParameter
open SquarePerturbedInverseChart SquarePerturbedCapLevels FoldedHessianMeridianJet
open FoldedHessianMeridianComparison FoldedHessianMeridianCharts

def logTime (square : ℝ) := Real.log (square / (1 - square)) / 2

theorem logTime_target (time : ℝ) : logTime (FoldedSlice.targetLevel time) = time := by
  have hp := Real.exp_pos (2 * time)
  unfold logTime FoldedSlice.targetLevel
  rw [show Real.exp (2*time) / (1 + Real.exp (2*time)) / (1 - Real.exp (2*time) / (1 + Real.exp (2*time))) = Real.exp (2*time) by field_simp; ring,Real.log_exp]
  ring

theorem uniform_good {data : MovingData} {param eps : ℝ} (hp : 0 ≤ param) (tube : BufferedTube data param)
    (desc : RadialDescent (roundSection data (fittedRows data param))) (chart : FittedChart data param)
    (he : 0 < eps) : ∀ᶠ change : Parameter in 𝓝 0, Allowed data param change → ∀ site : Site,
      site.2 ∈ labels → Good (angularSlice data param) (chartPoints data param change) param eps site := by
  let middle := middleLevels data param
  have compact := compact_levels tube
  have logCont : ContinuousOn logTime middle := by
    intro square hs
    obtain ⟨hs₀,hs₁⟩ := levels_interior desc hs
    apply ContinuousAt.continuousWithinAt
    unfold logTime
    fun_prop (disch := first | positivity | linarith | exact div_ne_zero hs₀.ne' (sub_ne_zero.mpr hs₁.ne'))
  have compactSites : IsCompact ((logTime '' middle) ×ˢ labels) := (compact.image_of_continuousOn logCont).prod isCompact_Icc
  have near := compactSites.eventually_forall_of_forall_eventually (P := fun change site =>
    Allowed data param change → Good (angularSlice data param) (chartPoints data param change) param eps site)
    (fun site hsite => local_good hp tube desc chart he hsite.2)
  filter_upwards [near] with change hnear allowed site hl
  by_cases hm : FoldedSlice.targetLevel site.1 ∈ middle
  · exact hnear site ⟨⟨_,hm,logTime_target _⟩,hl⟩ allowed
  · have cont : ContinuousAt (fun arg : Site => FoldedSlice.targetLevel arg.1) site := by
      unfold FoldedSlice.targetLevel; fun_prop (disch := positivity)
    have stay := cont.eventually_mem (compact.isClosed.isOpen_compl.mem_nhds hm)
    have same : Function.uncurry (chartPoints data param change) =ᶠ[𝓝 site] Function.uncurry (angularSlice data param) := by
      filter_upwards [stay] with pos hpos
      have level := FoldedSlice.targetLevel_mem pos.1
      have eqn := cap_slice (square := FoldedSlice.targetLevel pos.1) desc allowed ⟨level.1.le,level.2.le⟩ hpos
      change sectionSlice (Section data param change) pos.1 pos.2 = angularSlice data param pos.1 pos.2
      rw [at_log]
      exact congrFun (eqn.trans (chart.atLog pos.1)) pos.2
    have en := (entries_germ (left := chartPoints data param change) (right := angularSlice data param) param same).eq_of_nhds
    have len := fitted_length (site := site) chart hl
    refine ⟨(FoldedFittedCenterHessian.fitted_smooth tube site).congr_of_eventuallyEq same,
      (congrArg norm same.eq_of_nhds).trans (fitted_unit data tube site), en.symm ▸ len, ?_⟩
    intro index
    rw [en,errors_self len]; simpa using he.le

theorem rows_good {data : MovingData} {param eps : ℝ} (hp : 0 ≤ param) (tube : BufferedTube data param)
    (he : 0 < eps) : ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ rows,
    SmoothCapRows (fittedRows data param) rows → SixJetClose (fittedRows data param) rows cutoff →
    ∀ site : Site, site.2 ∈ labels → Good (angularSlice data param) (sectionSlice (roundSection data rows)) param eps site := by
  obtain ⟨desc,bnd,hb,radial⟩ := Proof.folded_square_radial_stability data param tube
  have chart := Proof.folded_square_reference_chart data param tube desc
  obtain ⟨radius,hr,ball⟩ := Metric.eventually_nhds_iff.mp (uniform_good hp tube desc chart he)
  let cutoff := min bnd (radius/2)
  have hc : 0 < cutoff := lt_min hb (half_pos hr)
  refine ⟨cutoff,hc,?_⟩
  intro rows caps close
  have smaller : SixJetClose (fittedRows data param) rows bnd := fun band order bound value hv =>
    (close band order bound value hv).trans_le (min_le_left ..)
  obtain ⟨change,normBound,reps⟩ := represents_rows hc caps close
  have secEq : Section data param change = roundSection data rows :=
    funext fun angle => funext fun label => SquareRoundSpatialModel.round_model_eq reps angle label
  have allowed : Allowed data param change := ⟨secEq.symm ▸ radial rows caps smaller,
    fun band value hv hcap => (reps band value hv).trans ((caps band).2 value hv hcap)⟩
  have near : dist change 0 < radius := by rw [dist_zero_right]; exact normBound.trans_lt ((min_le_right ..).trans_lt (half_lt_self hr))
  simpa only [chartPoints,secEq] using ball (y := change) near allowed

end Cartan.FoldedHessianMeridianUniform
