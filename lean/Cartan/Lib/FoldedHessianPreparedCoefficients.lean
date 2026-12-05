import Cartan.Lib.FoldedHessianMeridianUniform
import Cartan.Lib.FoldedHessianWallGap
import Cartan.Lib.FoldedHessianGapAlgebra
import Cartan.Proof.folded_square_parallel_perturbation
import Cartan.Proof.folded_square_parallel_gaps
import Cartan.Spec.folded_prepared_slice_hessian_coefficients

noncomputable section

namespace Cartan.FoldedHessianPreparedCoefficients

open Set Folded FoldedCenterPreparation FoldedSquareTube FoldedChamberHessianFiber
open FoldedHessianMeridianJet FoldedHessianMeridianComparison FoldedHessianGapAlgebra

def GapErrors (ref actual : Field (Vec 3)) (eps time label : ℝ) : Prop :=
  ∀ index, let base := sliceGap (ref time label) index
    |sliceGap (actual time label) index - base| ≤ eps * base ∧
    |sliceGap (sliceNormal actual time label) index - sliceGap (sliceNormal ref time label) index| ≤ eps * base

private theorem normal_congr {left right : Field (Vec 3)} {time other : ℝ} (eqn : left time = right other) (label : ℝ) :
    sliceNormal left time label = sliceNormal right other label := by
  change direction (crossVec (left time label) (deriv (left time) label)) =
    direction (crossVec (right other label) (deriv (right other) label))
  rw [eqn]

theorem rows_gaps {data : MovingData} {param eps : ℝ} (tube : BufferedTube data param) (he : 0 < eps) :
    ∃ cutoff : ℝ, 0 < cutoff ∧ ∀ rows, SmoothCapRows (fittedRows data param) rows →
    SixJetClose (fittedRows data param) rows cutoff → ∀ time label, label ∈ labels →
    GapErrors (angularSlice data param) (sectionSlice (roundSection data rows)) eps time label := by
  obtain ⟨desc,bnd,hb,radial⟩ := Proof.folded_square_radial_stability data param tube
  have chart := Proof.folded_square_reference_chart data param tube desc
  obtain ⟨lower,hl,gaps⟩ := Proof.folded_square_parallel_gaps data param tube chart
  obtain ⟨tolerance,ht,transfer⟩ := FoldedHessianWallGap.point_normal_threshold hl gaps he
  obtain ⟨cut,hc,stable⟩ := Proof.folded_square_parallel_perturbation data param tube desc chart tolerance ht
  refine ⟨min bnd cut,lt_min hb hc,?_⟩
  intro rows caps close time label hlab
  have weak {large : ℝ} (le : min bnd cut ≤ large) : SixJetClose (fittedRows data param) rows large :=
    fun band order bound value hv => (close band order bound value hv).trans_le le
  have stripClose := stable rows caps (weak (min_le_right ..)) (radial rows caps (weak (min_le_left ..)))
  let square := FoldedSlice.targetLevel time
  have level := FoldedSlice.targetLevel_mem time
  have refEq := FittedSquareLevels.fitted_at_log data param time
  have actEq : sliceAtSquare (roundSection data rows) square = sectionSlice (roundSection data rows) time := rfl
  intro index
  have bounds := transfer stripClose square ⟨level.1.le,level.2⟩ label hlab index
  dsimp only at bounds ⊢
  rw [normal_congr refEq,normal_congr actEq,refEq,actEq] at bounds
  exact bounds

theorem coefficients_at {ref actual : Field (Vec 3)} {param time label eps : ℝ}
    (small : eps ≤ 1 / 2000000) (he : 0 ≤ eps) (good : Good ref actual param eps (time,label))
    (gapErrors : GapErrors ref actual eps time label)
    (length : 0 < (measureSlice ref param time label).length) (cosPos : 0 < Real.cos (3 * label))
    (gaps : ∀ index, 0 < sliceGap (ref time label) index)
    (shape : (∑ idx, (dataAt ref param time label).curv idx ^ 2) ≤ 25)
    (speed : √(1 + (dataAt ref param time label).speed ^ 2) ≤ 13 / 10)
    (grad : |(dataAt ref param time label).gradient| ≤ 2) :
    let old := measureSlice ref param time label
    let new := measureSlice actual param time label
    (∀ index, 0 < sliceGap (actual time label) index) ∧ (dataAt actual param time label).WithinBudget ∧
    (∀ index, |new.curv index - old.curv index| ≤ 15 * eps) ∧ |new.speed - old.speed| ≤ 15 * eps ∧
    |(dataAt actual param time label).gradient - (dataAt ref param time label).gradient| ≤ 15 * eps ∧
    |massRatio new - massRatio old| ≤ 15 * eps * massRatio old ∧ ∀ radial angular,
      ‖normalizedSlope new radial angular - normalizedSlope old radial angular‖ ≤ 15 * eps * ‖normalizedSlope old radial angular‖ := by
  let old := measureSlice ref param time label
  let new := measureSlice actual param time label
  have each (idx : Fin 3) : 0 < sliceGap (actual time label) idx ∧ |new.curv idx.succ - old.curv idx.succ| ≤ 12 * eps := by
    have curv := curvature_entry shape idx.succ
    change |-sliceGap (sliceNormal ref time label) idx / sliceGap (ref time label) idx| ≤ 5 at curv
    rw [neg_div,abs_neg] at curv
    exact ratio_error (gaps idx) (by linarith only [small]) curv (gapErrors idx).1 (gapErrors idx).2
  have cs : ∀ idx, |new.curv idx - old.curv idx| ≤ 12 * eps := Fin.cases
    (by have h : |new.curv 0 - old.curv 0| ≤ eps := good.2.2.2 0; linarith only [h,he]) (fun idx => (each idx).2)
  have sp : |new.speed - old.speed| ≤ eps := good.2.2.2 1
  have gr : |(dataAt actual param time label).gradient - (dataAt ref param time label).gradient| ≤ eps := good.2.2.2 2
  have le : 12 * eps ≤ 1 / 100000 := by linarith only [small]
  have enlarged := within_of_close shape speed grad (actual := dataAt actual param time label)
    (fun idx => (cs idx).trans le) (sp.trans (by linarith only [small])) (gr.trans (by linarith only [small]))
  have m := mass_error (old := old) (new := new) (by linarith only [small] : eps ≤ 1) length cosPos gaps rfl rfl
    (fun idx => (gapErrors idx).1) (good.2.2.2 3)
  refine ⟨fun idx => (each idx).1, enlarged, fun idx => (cs idx).trans (by linarith only [he]),
    sp.trans (by linarith only [he]), gr.trans (by linarith only [he]), m, ?_⟩
  intro radial angular
  exact (slope_error (old := old) (new := new) he length.ne' good.2.2.1.ne'
    (good.2.2.2 4) (good.2.2.2 5) (good.2.2.2 6) radial angular).trans
    (mul_le_mul_of_nonneg_right (by linarith only [he]) (norm_nonneg _))

set_option maxHeartbeats 1600000 in
theorem prepared_coefficients : Spec.folded_prepared_slice_hessian_coefficients := by
  intro data dim dimension
  let param := SharpContinuation.parameter dim
  have hp : 0 < param := by
    have size : (8 : ℝ) ≤ (dim : ℝ) := by exact_mod_cast dimension
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  dsimp only
  intro tube cylinder tol ht
  let eps := min (tol / 15) (1 / 2000000)
  have he : 0 < eps := lt_min (by positivity) (by norm_num)
  have le : 15 * eps ≤ tol := by linarith only [show eps ≤ tol / 15 from min_le_left ..]
  obtain ⟨cutM,hm,meridian⟩ := FoldedHessianMeridianUniform.rows_good hp.le tube he
  obtain ⟨cutG,hg,geometry⟩ := rows_gaps tube he
  refine ⟨min cutM cutG,lt_min hm hg,?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows data param) rows := fun band => ⟨(ready.1 band).1,(ready.1 band).2.1⟩
  have weak {large : ℝ} (bound : min cutM cutG ≤ large) : SixJetClose (fittedRows data param) rows large :=
    fun band order ord value hv => ((ready.1 band).2.2 order ord value hv).trans_le bound
  let actual := sectionSlice (roundSection data rows)
  let ref := angularSlice data param
  change Regular ref ∧ Regular actual ∧ CoefficientsClose param ref actual tol ∧ _
  have interior {label : ℝ} (hl : label ∈ Ioo (0:ℝ) (Real.pi/6)) : label ∈ labels :=
    ⟨by linarith [hl.1, Real.pi_pos],hl.2.le⟩
  have good (time label : ℝ) (hl : label ∈ Ioo (0:ℝ) (Real.pi/6)) : Good ref actual param eps (time,label) :=
    meridian rows caps (weak (min_le_left ..)) (time,label) (interior hl)
  have atSite (time label : ℝ) (hl : label ∈ Ioo (0:ℝ) (Real.pi/6)) :=
    @coefficients_at ref actual param time label eps (min_le_right ..) he.le (good time label hl)
      (geometry rows caps (weak (min_le_right ..)) time label (interior hl))
      (tube.regular time label 0 hl (by norm_num)).1.1
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hl.1,Real.pi_pos],by linarith [hl.2]⟩)
      (tube.regular time label 0 hl (by norm_num)).1.2.2.1
      (cylinder.slice time label hl).1.le (cylinder.slice time label hl).2.1.le (cylinder.slice time label hl).2.2.1.le
  refine ⟨⟨fun site _ => (FoldedFittedCenterHessian.fitted_smooth tube site).contDiffWithinAt, ?_⟩,
    ⟨fun site hs => (good site.1 site.2 hs.2).1.contDiffWithinAt, ?_⟩, ?_,fun time label hl => (atSite time label hl).2.1⟩
  · intro time label hl
    have sheet := (tube.regular time label 0 hl (by norm_num)).1
    exact ⟨FoldedHessianMeridianCharts.fitted_unit data tube (time,label), sheet.1,sheet.2.2.1⟩
  · intro time label hl
    exact ⟨(good time label hl).2.1,(good time label hl).2.2.1,(atSite time label hl).1⟩
  · intro time label hl
    obtain ⟨cc,ss,gg,mm,sl⟩ := (atSite time label hl).2.2
    have mass : 0 ≤ massRatio (measureSlice ref param time label) :=
      mul_nonneg (tube.regular time label 0 hl (by norm_num)).1.2.1.le (Real.sqrt_nonneg _)
    exact ⟨fun idx => (cc idx).trans le,ss.trans le,gg.trans le,mm.trans (mul_le_mul_of_nonneg_right le mass),
      fun radial angular => (sl radial angular).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))⟩

end Cartan.FoldedHessianPreparedCoefficients
