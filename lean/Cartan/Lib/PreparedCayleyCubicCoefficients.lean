import Cartan.Lib.FoldedCubicLevelInverse
import Cartan.Lib.FoldedSixJetInverseChart
import Cartan.Lib.FoldedCapRowCurvatureControl

noncomputable section

open Set Function Real Filter Topology
open scoped ContDiff

namespace Cartan.PreparedCayleyCubicCoefficients

open Folded FoldedCenterPreparation FoldedSixJetRowChart FoldedCubicMeridianFrame
open FoldedMatrixCoefficients hiding Plane
open FoldedCubicLevelInverse SquareRadialSelector

abbrev Joint := Parameter × Plane

private theorem base_factors (base : FoldedBase) {pos : Plane} (inside : radial pos ∈ Ioo (0 : ℝ) 1)
    (angularBound : angular pos ≤ 1) (normalPos : 0 < normalSq base pos) :
    ContDiffAt ℝ ∞ (height base) pos ∧ ContDiffAt ℝ ∞ (turn base) pos ∧
    ContDiffAt ℝ ∞ (tangent base) pos ∧ ContDiffAt ℝ ∞ (meridian base) pos ∧
    ContDiffAt ℝ ∞ (axialNormal base) pos ∧ ContDiffAt ℝ ∞ (fun arg => (√(raySq base arg))⁻¹) pos ∧
    ContDiffAt ℝ ∞ (fun arg => (√(normalSq base arg))⁻¹) pos ∧ ContDiffAt ℝ ∞ (fun arg => (√(turnSq base arg))⁻¹) pos := by
  have hrs : ContDiffAt ℝ ∞ radial pos := by unfold radial; fun_prop
  have has : ContDiffAt ℝ ∞ angular pos := by unfold angular; fun_prop
  have hps : ContDiffAt ℝ ∞ productSq pos := by unfold productSq; fun_prop
  have hrow := MovingSplineSpans.row_smooth (by norm_num [firstScale] : 0 < firstScale) inside base.height
  have hturn := MovingSplineSpans.turn_smooth (by norm_num [firstScale] : 0 < firstScale)
    (by norm_num [secondScale] : 0 < secondScale) base (radial pos, angular pos) inside
  have ht : ContDiffAt ℝ ∞ (turn base) pos := hturn.comp (f := fun arg => (radial arg, angular arg)) pos (hrs.prodMk has)
  have hh : ContDiffAt ℝ ∞ (height base) pos := hrow.comp pos hrs
  have hdheight := (hrow.derivWithin (m := ∞) (by simp)).comp pos hrs
  change ContDiffAt ℝ ∞ (fun arg => deriv (radialRowAt firstScale base.height) (radial arg)) pos at hdheight
  have hda : ContDiffAt ℝ ∞ (fun arg => deriv (turnField firstScale secondScale base (radial arg)) (angular arg)) pos := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg val => turnField firstScale secondScale base (radial arg) val) (input := has)
    exact hturn.comp (f := fun arg : Plane × ℝ => (radial arg.1, arg.2)) (pos, angular pos)
      ((hrs.comp (pos, angular pos) contDiffAt_fst).prodMk contDiffAt_snd)
  have hdr : ContDiffAt ℝ ∞ (fun arg => deriv (fun val => turnField firstScale secondScale base val (angular arg)) (radial arg)) pos := by
    apply MovingFoldedFrameSmooth.partial_smooth (family := fun arg val => turnField firstScale secondScale base val (angular arg)) (input := hrs)
    exact hturn.comp (f := fun arg : Plane × ℝ => (arg.2, angular arg.1)) (pos, radial pos)
      (contDiffAt_snd.prodMk (has.comp (pos, radial pos) contDiffAt_fst))
  have hp : 0 ≤ productSq pos := mul_nonneg (sq_nonneg _) (sub_nonneg.mpr angularBound)
  have tsPos : 0 < turnSq base pos := by unfold turnSq; positivity
  have ts : ContDiffAt ℝ ∞ (turnSq base) pos := by unfold turnSq; fun_prop
  have tanS : ContDiffAt ℝ ∞ (tangent base) pos := by unfold tangent; fun_prop (disch := positivity)
  have slopeS : ContDiffAt ℝ ∞ (FoldedMatrixCoefficients.slope base) pos := by unfold FoldedMatrixCoefficients.slope; fun_prop (disch := positivity)
  have rayS : ContDiffAt ℝ ∞ (raySq base) pos := by unfold raySq; fun_prop
  have normS : ContDiffAt ℝ ∞ (normalSq base) pos := by unfold normalSq; fun_prop
  have rayPos : 0 < raySq base pos := by
    have ha : 0 ≤ angular pos := sq_nonneg _
    have hr := inside.1
    unfold raySq; positivity
  exact ⟨hh, ht, tanS, by unfold meridian; fun_prop, by unfold axialNormal; fun_prop,
    (rayS.sqrt rayPos.ne').inv (sqrt_pos.mpr rayPos).ne', (normS.sqrt normalPos.ne').inv (sqrt_pos.mpr normalPos).ne',
    (ts.sqrt tsPos.ne').inv (sqrt_pos.mpr tsPos).ne'⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
theorem coefficients {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space] {site : Space}
    (data : MovingData) (param : ℝ) {pos : Space → Plane} {change : Space → Parameter}
    (ps : ContDiffAt ℝ 6 pos site) (cs : ContDiffAt ℝ 6 change site) (inside : radial (pos site) ∈ Ioo (0 : ℝ) 1)
    (angularBound : angular (pos site) ≤ 1) (normalPos : 0 < normalSq data.base (pos site)) :
    let rows := fun arg => rowsAt data param (change arg)
    ContDiffAt ℝ 6 (fun arg => radialCoeff data (rows arg) (pos arg)) site ∧
    ContDiffAt ℝ 6 (fun arg => transverseCoeff data (rows arg) (pos arg)) site ∧
    ContDiffAt ℝ 6 (fun arg => axialCoeff data (rows arg) (pos arg)) site ∧
    ContDiffAt ℝ 6 (fun arg => heightCoeff data (rows arg) (pos arg)) site := by
  intro rows
  have up (func : Plane → ℝ) (reg : ContDiffAt ℝ ∞ func (pos site)) :
      ContDiffAt ℝ 6 (fun arg => func (pos arg)) site := (reg.of_le (by simp)).comp site ps
  obtain ⟨heightS, turnS, tangentS, meridianS, axialS, rayS, normalS, rootS⟩ := base_factors data.base inside angularBound normalPos
  have heightC := up _ heightS
  have turnC := up _ turnS
  have tangentC := up _ tangentS
  have meridianC := up _ meridianS
  have axialC := up _ axialS
  have rayC := up _ rayS
  have normalC := up _ normalS
  have rootC := up _ rootS
  have radialS : ContDiffAt ℝ 6 (fun arg => radial (pos arg)) site := ps.fst.pow 2
  have angularS : ContDiffAt ℝ 6 (fun arg => angular (pos arg)) site := ps.snd.pow 2
  let val := fun arg => native splineScale (radial (pos arg))
  have hs : 0 < splineScale := by norm_num [splineScale]
  have valS : ContDiffAt ℝ 6 val site := FoldedSlice.native_regular _ hs radialS inside
  have valIn := (FoldedSlice.native_interior hs inside).2
  have piece (band : Fin 96) : ContDiffAt ℝ 6 (fun arg => rows arg band (val arg)) site := by
    dsimp only [rows,rowsAt]
    apply ContDiffAt.add
    · exact (FoldedRowBanachParameter.fitted_regular data param band valIn).comp (f := val) site valS
    · exact (FinitePrimitiveRowEvaluation.evaluation_regular 6).contDiffAt.comp (f := fun arg => (val arg, change arg band)) site
        (valS.prodMk ((contDiffAt_pi.mp cs) band))
  have seed := ((MovingSplineSpans.seed_smooth data.seed (_, _) inside).of_le (by simp : (6 : WithTop ℕ∞) ≤ ∞)).comp (f := fun arg => (radial (pos arg), (pos arg).2)) site (radialS.prodMk ps.snd)
  have theta : ContDiffAt ℝ 6 (fun arg => rowAngle data (rows arg) (pos arg)) site := by
    apply seed.add
    apply ((valS.sqrt valIn.1.ne').pow 3).mul
    exact ContDiffAt.sum (fun band _ => (((MovingSplineSpans.legendre_smooth _).of_le (by simp)).contDiffAt.comp site ps.snd).mul (piece band))
  have rwgt : ContDiffAt ℝ 6 (fun arg => rayWeight data (rows arg) (pos arg)) site := theta.cos.mul rayC
  have nwgt : ContDiffAt ℝ 6 (fun arg => normalWeight data (rows arg) (pos arg)) site := theta.sin.mul normalC
  have alongS : ContDiffAt ℝ 6 (fun arg => along data (rows arg) (pos arg)) site :=
    (ps.fst.mul rwgt).add (((radialS.mul ps.snd).mul meridianC).mul nwgt)
  have acrossS : ContDiffAt ℝ 6 (fun arg => across data (rows arg) (pos arg)) site :=
    ((contDiffAt_const.mul radialS).mul heightC).mul nwgt
  exact ⟨(alongS.sub (((ps.snd.mul (contDiffAt_const.sub angularS)).mul turnC).mul acrossS)).mul rootC,
    (((ps.snd.mul turnC).mul alongS).add acrossS).mul rootC,
    rwgt.add ((((ps.fst.pow 3).mul ps.snd).mul axialC).mul nwgt),
    ((((ps.fst.pow 3).mul ps.snd).mul heightC).mul rwgt).add (tangentC.mul nwgt)⟩

end Cartan.PreparedCayleyCubicCoefficients
