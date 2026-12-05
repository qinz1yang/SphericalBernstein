import Cartan.Lib.FoldedCompactCurvatureJets
import Cartan.Lib.FoldedFrozenTubeLocalChart

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedShapeJetCompactBounds

open Folded FoldedSquareTube FoldedCenterPreparation FoldedSixJetRowChart
open FoldedInvariantTubeJetMetric FoldedCompactCurvatureJets
open FoldedFrozenTubeLocalChart (Joint project)
open FoldedBarrierRawEuler (wall)

attribute [local irreducible] Folded.roundSection Folded.fittedRows

private def holds (moving : MovingData) (param : ℝ) (index : Fin 4) (bound : ℝ)
    (change : Parameter) (site : Triple) : Prop :=
  RadialDescent (sectionAt moving param change) → site 1 ∈ Ioo 0 wall →
    FirstJetBoundAt (curvature param (sectionAt moving param change) index) site bound

private theorem local_bound {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    (index : Fin 4) {site : Triple} (label : site 1 ∈ Icc 0 wall) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ᶠ arg : Joint in 𝓝 (0,site), holds moving param index bound arg.1 arg.2 := by
  let origin : Joint := (0,site)
  obtain ⟨_, _, shape, _, _, smooth, agree⟩ :=
    FoldedFrozenSliceJets.slice_chart tube (site := (site 0,site 1)) label
  have coord (axis : Fin 3) : ContDiffAt ℝ 1 (fun arg : Joint => arg.2 axis) origin :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) axis).contDiff.contDiffAt.comp
      (f := Prod.snd) origin contDiffAt_snd
  have projection : ContDiffAt ℝ 1 project origin := contDiffAt_fst.prodMk ((coord 0).prodMk (coord 1))
  let value := fun arg : Joint => shape (project arg) index
  have regular : ContDiffAt ℝ 1 value origin := (smooth index).comp (f := project) origin projection
  have same : ∀ᶠ arg : Joint in 𝓝 origin, RadialDescent (sectionAt moving param arg.1) →
      arg.2 1 ∈ Ioo 0 wall → value arg = curvature param (sectionAt moving param arg.1) index arg.2 := by
    filter_upwards [projection.continuousAt.tendsto agree] with arg here descent inside
    exact congrFun ((here descent).2.2 inside) index
  let jet := fun arg : Joint => (value arg, velocity value arg)
  have continuous : ContinuousAt jet origin :=
    regular.continuousAt.prodMk (continuousAt_pi.mpr (velocity_cont regular))
  let bound := ‖jet origin‖ + 1
  have bounded : ∀ᶠ arg in 𝓝 origin, ‖jet arg‖ < bound :=
    continuous.norm.eventually (gt_mem_nhds (lt_add_one _))
  refine ⟨bound, by dsimp [bound]; positivity, ?_⟩
  filter_upwards [bounded, regular.eventually (by decide), eventually_eventually_nhds.mpr same]
    with arg small reg near descent inside
  have inclusion : ContinuousAt (fun pos : Triple => (arg.1,pos)) arg.2 :=
    continuousAt_const.prodMk continuousAt_id
  have germ : (fun pos => value (arg.1,pos)) =ᶠ[𝓝 arg.2] curvature param (sectionAt moving param arg.1) index := by
    filter_upwards [inclusion.tendsto near, (continuous_apply (1 : Fin 3)).continuousAt.eventually_mem
      (Ioo_mem_nhds inside.1 inside.2)] with pos here interior
    exact here descent interior
  have diff := reg.differentiableAt (by decide)
  have fiber : DifferentiableAt ℝ (fun pos : Triple => value (arg.1,pos)) arg.2 :=
    diff.comp (f := fun pos : Triple => (arg.1,pos)) arg.2 ((differentiableAt_const _).prodMk differentiableAt_id)
  refine ⟨fiber.congr_of_eventuallyEq germ.symm, ?_, ?_⟩
  · rw [← germ.self_of_nhds]
    exact (norm_fst_le (jet arg)).trans small.le
  · intro axis
    rw [coordinateDeriv, (velocity_deriv diff germ axis).deriv]
    exact (norm_le_pi_norm (velocity value arg) axis).trans ((norm_snd_le (jet arg)).trans small.le)

private theorem compact_bound {moving : MovingData} {param : ℝ} (tube : BufferedTube moving param)
    (index : Fin 4) {box : Set Triple} (compact : IsCompact box) (labels : ∀ site ∈ box, site 1 ∈ Icc 0 wall) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ᶠ change : Parameter in 𝓝 0, ∀ site ∈ box, holds moving param index bound change site := by
  apply compact.induction_on (p := fun region => ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ᶠ change : Parameter in 𝓝 0, ∀ site ∈ region, holds moving param index bound change site)
  · exact ⟨0, le_rfl, Eventually.of_forall (by simp)⟩
  · rintro smaller larger subset ⟨bound, positive, near⟩
    exact ⟨bound, positive, near.mono fun _ good site member => good site (subset member)⟩
  · rintro left right ⟨boundL, nonnegL, nearL⟩ ⟨boundR, _, nearR⟩
    refine ⟨max boundL boundR, nonnegL.trans (le_max_left ..), ?_⟩
    filter_upwards [nearL, nearR] with change goodL goodR site member descent interior
    rcases member with memL | memR
    · exact (goodL site memL descent interior).mono (le_max_left ..)
    · exact (goodR site memR descent interior).mono (le_max_right ..)
  · intro site member
    obtain ⟨bound, nonneg, near⟩ := local_bound tube index (labels site member)
    obtain ⟨params, hp, sites, hs, within⟩ := mem_nhds_prod_iff.mp near
    refine ⟨sites, mem_nhdsWithin_of_mem_nhds hs, bound, nonneg, ?_⟩
    filter_upwards [hp] with change allowed probe inside
    exact within (show (change,probe) ∈ params ×ˢ sites from ⟨allowed,inside⟩)

theorem fine_shape_jet_bound {moving : MovingData} {dim : ℕ}
    (tube : BufferedTube moving (SharpContinuation.parameter dim)) (radius : ℝ) (index : Fin 4) :
    ∃ bound : ℝ, 0 ≤ bound ∧ SharpContinuation.FineCenters moving dim (fun rows _ =>
      ∀ site ∈ FoldedFrozenJetWindow.window radius, FirstJetBoundAt
        (curvature (SharpContinuation.parameter dim) (roundSection moving rows) index) site bound) := by
  let param := SharpContinuation.parameter dim
  let intervals : Fin 3 → Set ℝ := ![Icc (-radius) radius, Icc 0 wall, Icc (-(1/2^22 : ℝ)) (1/2^22)]
  let box : Set Triple := univ.pi intervals
  have compact : IsCompact box := isCompact_univ_pi fun axis => by fin_cases axis <;> exact isCompact_Icc
  obtain ⟨bound, nonneg, uniform⟩ := compact_bound tube index compact (fun site member => member 1 (mem_univ _))
  obtain ⟨ballRadius, ballPos, ball⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨_, radialCut, radialPos, radial⟩ := Proof.folded_square_radial_stability moving param tube
  let cutoff := min radialCut (ballRadius / 2)
  have positive : 0 < cutoff := lt_min radialPos (half_pos ballPos)
  refine ⟨bound, nonneg, cutoff, positive, ?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows moving param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows moving param) rows cutoff := fun band => (ready.1 band).2.2
  have descent := radial rows caps (FoldedCapRowCurvatureControl.enlarge close (min_le_left ..))
  obtain ⟨change, normBound, represents⟩ := represents_rows positive caps close
  have eqSection : sectionAt moving param change = roundSection moving rows := by
    funext angle label
    apply SquareRoundSpatialModel.round_congr
    exact fun band => represents band _ (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem angle))
  have small : dist change 0 < ballRadius := by
    rw [dist_zero_right]
    exact normBound.trans_lt ((min_le_right ..).trans_lt (half_lt_self ballPos))
  intro site member
  have inside : site ∈ box := by
    intro axis _
    fin_cases axis
    · exact abs_le.mp member.1
    · exact Ioo_subset_Icc_self member.2.1
    · exact abs_le.mp member.2.2.le
  have jet := ball (y := change) small site inside (eqSection.symm ▸ descent) member.2.1
  simpa only [eqSection, param] using jet

end Cartan.FoldedShapeJetCompactBounds
