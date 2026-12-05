import Cartan.Lib.FoldedCompactCurvatureJets
import Cartan.Lib.FoldedFrozenTubeLocalChart

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedWindowCurvatureBounds

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart
open FoldedCompactCurvatureJets FoldedInvariantTubeJetMetric
open FoldedFrozenTubeLocalChart (Joint project)
open FoldedBarrierRawEuler (wall)

attribute [local irreducible] Folded.roundSection Folded.fittedRows

private def Holds (moving : MovingData) (param : ℝ) (index : Fin 4) (bound : ℝ)
    (change : Parameter) (site : Triple) : Prop :=
  RadialDescent (sectionAt moving param change) → site 1 ∈ Ioo 0 wall →
    FirstJetBoundAt (curvature param (sectionAt moving param change) index) site bound

private theorem local_bound {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    (index : Fin 4) {site : Triple} (label : site 1 ∈ Icc 0 wall) :
    ∃ bound : ℝ, ∀ᶠ arg : Joint in 𝓝 (0,site), Holds moving param index bound arg.1 arg.2 := by
  let origin : Joint := (0,site)
  obtain ⟨_, _, shape, _, _, smooth, agree⟩ :=
    FoldedFrozenSliceJets.slice_chart (site := (site 0,site 1)) tube label
  have coord (axis : Fin 3) : ContDiffAt ℝ 1 (fun arg : Joint => arg.2 axis) origin :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) axis).contDiff.contDiffAt.comp
      (f := Prod.snd) origin contDiffAt_snd
  have projReg : ContDiffAt ℝ 1 project origin := contDiffAt_fst.prodMk ((coord 0).prodMk (coord 1))
  let value := fun arg : Joint => shape (project arg) index
  have valueReg : ContDiffAt ℝ 1 value origin := (smooth index).comp (f := project) origin projReg
  let size := fun arg : Joint => max |value arg| ‖velocity value arg‖
  have sizeCont : ContinuousAt size origin := valueReg.continuousAt.abs.max
    (continuousAt_pi.mpr (velocity_cont valueReg)).norm
  have bounded : ∀ᶠ arg in 𝓝 origin, size arg < size origin + 1 :=
    sizeCont.eventually (gt_mem_nhds (lt_add_one _))
  have agreement := projReg.continuousAt.tendsto agree
  refine ⟨size origin + 1, ?_⟩
  filter_upwards [bounded, valueReg.eventually (by decide), eventually_eventually_nhds.mpr agreement]
    with arg sizeBound regular near descent inside
  let field := curvature param (sectionAt moving param arg.1) index
  have incl : ContinuousAt (fun pos : Triple => (arg.1,pos)) arg.2 :=
    continuousAt_const.prodMk continuousAt_id
  have germ : (fun pos => value (arg.1,pos)) =ᶠ[𝓝 arg.2] field := by
    filter_upwards [incl.tendsto near,
      (continuous_apply (1 : Fin 3)).continuousAt.eventually_mem (Ioo_mem_nhds inside.1 inside.2)]
      with pos equal valid
    exact congrFun ((equal descent).2.2 valid) index
  have diff := regular.differentiableAt (by decide)
  refine ⟨(diff.comp (f := fun pos : Triple => (arg.1,pos)) arg.2
    (differentiableAt_const _ |>.prodMk differentiableAt_id)).congr_of_eventuallyEq germ.symm, ?_, ?_⟩
  · change |field arg.2| ≤ _
    rw [← germ.self_of_nhds]
    exact (le_max_left ..).trans sizeBound.le
  · intro axis
    change |coordinateDeriv field arg.2 axis| ≤ _
    rw [show coordinateDeriv field arg.2 axis = velocity value arg axis from
      (velocity_deriv diff germ axis).deriv]
    exact (Real.norm_eq_abs _ ▸ norm_le_pi_norm (velocity value arg) axis).trans
      ((le_max_right ..).trans sizeBound.le)

private theorem compact_bound {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    (index : Fin 4) {box : Set Triple} (compact : IsCompact box)
    (labels : ∀ site ∈ box, site 1 ∈ Icc 0 wall) :
    ∃ bound : ℝ, ∀ᶠ change in 𝓝 (0 : Parameter), ∀ site ∈ box, Holds moving param index bound change site := by
  apply compact.induction_on (p := fun region => ∃ bound : ℝ, ∀ᶠ change in 𝓝 (0 : Parameter),
    ∀ site ∈ region, Holds moving param index bound change site)
  · exact ⟨0, Eventually.of_forall (by simp)⟩
  · rintro small large subset ⟨bound, good⟩
    exact ⟨bound, good.mono fun _ holds site member => holds site (subset member)⟩
  · rintro first second ⟨left, firstBound⟩ ⟨right, secondBound⟩
    refine ⟨max left right, ?_⟩
    filter_upwards [firstBound, secondBound] with change firstGood secondGood site member descent valid
    rcases member with inside | inside
    · exact (firstGood site inside descent valid).mono (le_max_left ..)
    · exact (secondGood site inside descent valid).mono (le_max_right ..)
  · intro site member
    obtain ⟨bound, near⟩ := local_bound tube index (labels site member)
    obtain ⟨params, hp, sites, hs, good⟩ := mem_nhds_prod_iff.mp near
    refine ⟨sites, mem_nhdsWithin_of_mem_nhds hs, bound, ?_⟩
    filter_upwards [hp] with change allowed pos inside
    exact good (a := (change,pos)) ⟨allowed,inside⟩

theorem compact_curvature_jet_bound {moving : MovingData} {dim : ℕ}
    (tube : BufferedTube moving (SharpContinuation.parameter dim)) (radius : ℝ) (index : Fin 4) :
    ∃ bound : ℝ, 0 ≤ bound ∧ SharpContinuation.FineCenters moving dim (fun rows _ =>
      ∀ site ∈ FoldedFrozenJetWindow.window radius,
        FirstJetBoundAt (curvature (SharpContinuation.parameter dim) (roundSection moving rows) index) site bound) := by
  let param := SharpContinuation.parameter dim
  let intervals : Fin 3 → Set ℝ := ![Icc (-radius) radius, Icc 0 wall, Icc (-(1/2^22 : ℝ)) (1/2^22)]
  let box : Set Triple := univ.pi intervals
  have compact : IsCompact box := isCompact_univ_pi (fun axis => by fin_cases axis <;> exact isCompact_Icc)
  obtain ⟨bound, uniform⟩ := compact_bound tube index compact (fun site member => member 1 (mem_univ _))
  obtain ⟨ballRadius, positive, inBall⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨_, radialCut, radialPos, radial⟩ := Proof.folded_square_radial_stability moving param tube
  let cutoff := min radialCut (ballRadius / 2)
  have cutoffPos : 0 < cutoff := lt_min radialPos (half_pos positive)
  refine ⟨max bound 0, le_max_right .., cutoff, cutoffPos, ?_⟩
  intro rows force ready site member
  have caps : SmoothCapRows (fittedRows moving param) rows :=
    fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have descent := radial rows caps (FoldedCapRowCurvatureControl.enlarge close (min_le_left ..))
  obtain ⟨change, size, represents⟩ := FoldedSixJetRowChart.represents_rows cutoffPos caps close
  have sectionEq : sectionAt moving param change = roundSection moving rows := by
    funext angle label
    exact SquareRoundSpatialModel.round_congr _ _ fun band => represents band _
      (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem angle))
  have near : dist change 0 < ballRadius := by
    rw [dist_zero_right]
    exact size.trans_lt ((min_le_right ..).trans_lt (half_lt_self positive))
  have inBox : site ∈ box := by
    intro axis _
    fin_cases axis
    · exact abs_le.mp member.1
    · exact Ioo_subset_Icc_self member.2.1
    · exact abs_le.mp member.2.2.le
  have jet := inBall (y := change) near site inBox (sectionEq.symm ▸ descent) member.2.1
  rw [sectionEq] at jet
  exact jet.mono (le_max_left ..)

end Cartan.FoldedWindowCurvatureBounds
