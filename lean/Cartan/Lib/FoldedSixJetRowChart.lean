import Cartan.Lib.FinitePrimitiveRowEvaluation
import Cartan.Lib.FoldedMeridianFrameRegularity
import Cartan.Lib.SquarePerturbedInverseChart

noncomputable section

namespace Cartan.FoldedSixJetRowChart

open Function Set Filter Topology Folded FoldedSlice FoldedSquareTube FoldedCenterPreparation
open SquareRadialSelector FinitePrimitiveRowEvaluation
open scoped ContDiff

abbrev Parameter := FoldedRowBanachParameter.Parameter

def rowsAt (data : MovingData) (param : ℝ) (change : Parameter) : BandRows := fun band value =>
  fittedRows data param band value + valueAt 6 value (change band)

@[simp] theorem rowsAt_zero (data : MovingData) (param : ℝ) : rowsAt data param 0 = fittedRows data param := by
  funext band value
  simp [rowsAt, valueAt]

theorem represents_rows {data : MovingData} {param bound : ℝ} (positive : 0 < bound) {rows : BandRows}
    (caps : SmoothCapRows (fittedRows data param) rows) (close : SixJetClose (fittedRows data param) rows bound) :
    ∃ change : Parameter, ‖change‖ ≤ bound ∧ ∀ band value, value ∈ Icc (0 : ℝ) 1 →
      rowsAt data param change band value = rows band value := by
  classical
  let original := fittedRows data param
  let collar := clampedKnot 512 14 / 2
  have hc : 0 < collar := by dsimp [collar]; linarith [(ClampedKnotGeometry.caps (index := 14) le_rfl (by decide)).1]
  let err := fun band : Fin 96 => (Ioo (0 : ℝ) 1).indicator (rows band - original band)
  have inGerm (band) {arg : ℝ} (hi : arg ∈ Ioo (0 : ℝ) 1) : err band =ᶠ[𝓝 arg] rows band - original band := by
    filter_upwards [Ioo_mem_nhds hi.1 hi.2] with x hx using indicator_of_mem hx _
  have capZero (band) (arg : ℝ) (harg : arg ≤ collar ∨ 1 - collar ≤ arg) : err band arg = 0 := by
    by_cases hi : arg ∈ Ioo (0 : ℝ) 1
    · rw [show err band arg = _ from indicator_of_mem hi _, Pi.sub_apply, (caps band).2 _ (Ioo_subset_Icc_self hi) harg, sub_self]
    · exact indicator_of_notMem hi _
  have outGerm (band) {arg : ℝ} (hi : arg ∉ Ioo (0 : ℝ) 1) : err band =ᶠ[𝓝 arg] 0 := by
    by_cases left : arg ≤ 0
    · filter_upwards [gt_mem_nhds (left.trans_lt hc)] with x hx using capZero band x (Or.inl hx.le)
    · have right : 1 ≤ arg := le_of_not_gt (fun h => hi ⟨lt_of_not_ge left, h⟩)
      filter_upwards [lt_mem_nhds (show 1 - collar < arg by linarith)] with x hx using capZero band x (Or.inr hx.le)
  have regular (band) : ContDiff ℝ 6 (err band) := by
    rw [contDiff_iff_contDiffAt]; intro arg
    by_cases hi : arg ∈ Ioo (0 : ℝ) 1
    · exact (((caps band).1.of_le (by simp)).contDiffAt.sub (FoldedRowBanachParameter.fitted_regular data param band hi)).congr_of_eventuallyEq (inGerm band hi)
    · exact contDiffAt_const.congr_of_eventuallyEq (outGerm band hi)
  have bounded (band arg) : ‖iteratedDeriv 6 (err band) arg‖ ≤ bound := by
    by_cases hi : arg ∈ Ioo (0 : ℝ) 1
    · rw [((inGerm band hi).iteratedDeriv 6).eq_of_nhds, iteratedDeriv_sub
        (((caps band).1.of_le (by simp)).contDiffAt) (FoldedRowBanachParameter.fitted_regular data param band hi)]
      exact (close band 6 le_rfl arg hi).le
    · rw [((outGerm band hi).iteratedDeriv 6).eq_of_nhds, iteratedDeriv_const_zero]; simpa using positive.le
  let change : Parameter := fun band => BoundedContinuousFunction.ofNormedAddCommGroup
    (iteratedDeriv 6 (err band)) ((regular band).continuous_iteratedDeriv 6 le_rfl) bound (bounded band)
  refine ⟨change, (pi_norm_le_iff_of_nonneg positive.le).2 (fun band => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ positive.le _), ?_⟩
  intro band value hv
  have he := represents (regular band) (outGerm band (arg := 0) (by simp)) (row := change band) rfl value
  change original band value + _ = _
  rw [he]
  by_cases hi : value ∈ Ioo (0 : ℝ) 1
  · rw [(inGerm band hi).eq_of_nhds, Pi.sub_apply]; ring
  · rw [(outGerm band hi).eq_of_nhds, Pi.zero_apply, add_zero]
    apply Eq.symm ((caps band).2 _ hv ?_)
    change value ≤ collar ∨ 1 - collar ≤ value
    rcases lt_or_ge 0 value with h | h
    · right; have := not_lt.mp (fun hl => hi ⟨h, hl⟩); linarith
    · exact Or.inl (h.trans hc.le)

abbrev sectionAt (data : MovingData) (param : ℝ) (change : Parameter) := roundSection data (rowsAt data param change)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem section_regular {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space] {site : Space}
    {data : MovingData} {param : ℝ} (tube : BufferedTube data param) {rad label : Space → ℝ} {change : Space → Parameter}
    (hs : ContDiffAt ℝ 6 rad site) (hl : ContDiffAt ℝ 6 label site) (hc : ContDiffAt ℝ 6 change site)
    (hr : rad site ∈ Ioo (0 : ℝ) 1) :
    ContDiffAt ℝ 6 (fun arg => sectionAt data param (change arg) (beta (rad arg)) (label arg)) site := by
  let angle := fun arg => beta (rad arg)
  let radial := fun arg => Real.sin (angle arg) ^ 2
  let sine := fun arg => Real.sin (3 * label arg)
  have ha : ContDiffAt ℝ 6 angle site := (Real.contDiffAt_arcsin
    (by linarith [Real.sqrt_nonneg (rad site)] : √(rad site) ≠ -1)
    (by nlinarith [Real.sq_sqrt hr.1.le, hr.2] : √(rad site) ≠ 1)).comp site (hs.sqrt hr.1.ne')
  have hrad : ContDiffAt ℝ 6 radial site := ha.sin.pow 2
  have hsin : ContDiffAt ℝ 6 sine site := by dsimp [sine]; fun_prop
  have mem : radial site ∈ Ioo (0 : ℝ) 1 := by simpa only [radial, angle, sin_beta_sq (Ioo_subset_Icc_self hr)] using hr
  have hnormal : baseNormal data.base (angle site) (label site) ≠ 0 := by
    intro eqn
    have hsq := baseNormal_norm_sq data.base (angle site) (label site)
    rw [eqn, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hsq
    exact (SquareRoundSpatialModel.factor_pos tube (Ioo_subset_Icc_self mem) (label site)).ne hsq
  have frame := ((FoldedMeridianFrameRegularity.smooth_frame data.base (angle site,label site) hnormal).of_le
    (show (6 : WithTop ℕ∞) ≤ ∞ by simp)).comp site (ha.prodMk hl)
  let val := fun arg => native splineScale (radial arg)
  have sp : 0 < splineScale := by norm_num [splineScale]
  have hv : ContDiffAt ℝ 6 val site := native_regular _ sp hrad mem
  have vi := (native_interior sp mem).2
  have piece (band : Fin 96) : ContDiffAt ℝ 6 (fun arg => rowsAt data param (change arg) band (val arg)) site := by
    unfold rowsAt
    apply ContDiffAt.add
    · exact (FoldedRowBanachParameter.fitted_regular data param band vi).comp (f := val) site hv
    · exact (evaluation_regular 6).contDiffAt.comp (f := fun arg => (val arg, change arg band)) site
        (hv.prodMk ((contDiffAt_pi.mp hc) band))
  have hfirst : 0 < firstScale := by norm_num [firstScale]
  have hsecond : 0 < secondScale := by norm_num [secondScale]
  have nonzero := (native_interior hsecond mem).2.1.ne'
  have vn : val site ≠ 0 := vi.1.ne'
  have theta : ContDiffAt ℝ 6 (fun arg => seedAngle firstScale secondScale data.seed (radial arg) (sine arg) +
      (√(val arg)) ^ 3 * ∑ band : Fin 96, legendre (2 * band.val + 1) (sine arg) * rowsAt data param (change arg) band (val arg)) site := by
    unfold seedAngle
    fun_prop (disch := assumption)
  exact (theta.cos.smul frame.fst).add (theta.sin.smul frame.snd)

end Cartan.FoldedSixJetRowChart
