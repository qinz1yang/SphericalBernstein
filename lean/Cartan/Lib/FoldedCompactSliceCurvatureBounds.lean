import Cartan.Lib.FoldedCompactCurvatureJets
import Cartan.Lib.FoldedFrozenTubeLocalChart

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedCompactSliceCurvatureBounds

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart
open FoldedCompactCurvatureJets FoldedInvariantTubeJetMetric
open FoldedFrozenTubeLocalChart (Joint project)
open FoldedBarrierRawEuler (wall)

attribute [local irreducible] Folded.roundSection Folded.fittedRows
set_option maxRecDepth 5000

private def ModelBound (data : MovingData) (param bound : ℝ) (change : Parameter) (site : Triple) : Prop :=
  RadialDescent (sectionAt data param change) → site 1 ∈ Ioo 0 wall →
    ∀ index : Fin 4, FirstJetBoundAt (curvature param (sectionAt data param change) index) site bound

private theorem local_bound {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {site : Triple} (label : site 1 ∈ Icc 0 wall) : ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ᶠ arg : Joint in 𝓝 (0,site), ModelBound data param bound arg.1 arg.2 := by
  let origin : Joint := (0,site)
  obtain ⟨_, _, shape, _, _, smooth, agree⟩ :=
    FoldedFrozenSliceJets.slice_chart (site := (site 0,site 1)) tube label
  have coord (axis : Fin 3) : ContDiffAt ℝ 1 (fun arg : Joint => arg.2 axis) origin :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) axis).contDiff.contDiffAt.comp
      (f := Prod.snd) origin contDiffAt_snd
  have projReg : ContDiffAt ℝ 1 project origin := contDiffAt_fst.prodMk ((coord 0).prodMk (coord 1))
  let field := fun (index : Fin 4) (arg : Joint) => shape (project arg) index
  have fieldReg (index : Fin 4) : ContDiffAt ℝ 1 (field index) origin :=
    (smooth index).comp (f := project) origin projReg
  let jet := fun (arg : Joint) (index : Fin 4) => (field index arg, velocity (field index) arg)
  have jetCont : ContinuousAt jet origin := continuousAt_pi.mpr fun index =>
    (fieldReg index).continuousAt.prodMk (continuousAt_pi.mpr (velocity_cont (fieldReg index)))
  let bound := ‖jet origin‖ + 1
  have bounded : ∀ᶠ arg in 𝓝 origin, ‖jet arg‖ < bound :=
    jetCont.norm.eventually (gt_mem_nhds (lt_add_one _))
  have nearby : ∀ᶠ arg in 𝓝 origin, ∀ index, ContDiffAt ℝ 1 (field index) arg :=
    eventually_all.mpr fun index => (fieldReg index).eventually (by decide)
  refine ⟨bound, by dsimp [bound]; positivity, ?_⟩
  filter_upwards [bounded, nearby, eventually_eventually_nhds.mpr (projReg.continuousAt.tendsto agree)]
    with arg size regular neighborhood descent inside index
  have incl : ContinuousAt (fun pos : Triple => (arg.1,pos)) arg.2 := continuousAt_const.prodMk continuousAt_id
  have germ : (fun pos => field index (arg.1,pos)) =ᶠ[𝓝 arg.2] curvature param (sectionAt data param arg.1) index := by
    filter_upwards [incl.tendsto neighborhood,
      (continuous_apply (1 : Fin 3)).continuousAt.eventually_mem (Ioo_mem_nhds inside.1 inside.2)]
      with pos eqn valid using congrFun ((eqn descent).2.2 valid) index
  have diff := (regular index).differentiableAt (by decide)
  have entry := (norm_le_pi_norm (jet arg) index).trans size.le
  have fiber : DifferentiableAt ℝ (fun pos : Triple => (arg.1,pos)) arg.2 :=
    (differentiableAt_const _).prodMk differentiableAt_id
  refine ⟨(diff.comp (f := fun pos : Triple => (arg.1,pos)) arg.2 fiber).congr_of_eventuallyEq germ.symm, ?_, ?_⟩
  · rw [← germ.self_of_nhds]
    exact (norm_fst_le (jet arg index)).trans entry
  · intro axis
    change |deriv _ _| ≤ bound
    rw [(velocity_deriv diff germ axis).deriv]
    exact (norm_le_pi_norm (velocity (field index) arg) axis).trans ((norm_snd_le (jet arg index)).trans entry)

private theorem compact_bound {data : MovingData} {param : ℝ} (tube : BufferedTube data param)
    {region : Set Triple} (compact : IsCompact region) (labels : ∀ site ∈ region, site 1 ∈ Icc 0 wall) :
    ∃ bound : ℝ, 0 ≤ bound ∧ ∀ᶠ change : Parameter in 𝓝 0, ∀ site ∈ region,
      ModelBound data param bound change site := by
  apply compact.induction_on (p := fun part => ∃ bound : ℝ, 0 ≤ bound ∧
    ∀ᶠ change : Parameter in 𝓝 0, ∀ site ∈ part, ModelBound data param bound change site)
  · exact ⟨0, le_rfl, Eventually.of_forall (by simp)⟩
  · rintro _ _ sub ⟨bound, nonneg, estimate⟩
    exact ⟨bound, nonneg, estimate.mono fun _ good site member => good site (sub member)⟩
  · rintro _ _ ⟨left, leftNonneg, leftBound⟩ ⟨right, _, rightBound⟩
    refine ⟨max left right, leftNonneg.trans (le_max_left ..), ?_⟩
    filter_upwards [leftBound,rightBound] with change first second site member descent inside index
    rcases member with inLeft | inRight
    · exact (first site inLeft descent inside index).mono (le_max_left ..)
    · exact (second site inRight descent inside index).mono (le_max_right ..)
  · intro site member
    obtain ⟨bound, nonneg, near⟩ := local_bound tube (labels site member)
    rw [nhds_prod_eq] at near
    obtain ⟨sites, hood, estimate⟩ := Filter.mem_prod_iff_right.mp near
    exact ⟨sites, mem_nhdsWithin_of_mem_nhds hood, bound, nonneg, estimate⟩

theorem fine_first_jets {data : MovingData} {dim : ℕ} (tube : BufferedTube data (SharpContinuation.parameter dim))
    (radius : ℝ) : ∃ bound : ℝ, 0 ≤ bound ∧ SharpContinuation.FineCenters data dim (fun rows _ =>
      ∀ site ∈ FoldedFrozenJetWindow.window radius, ∀ index : Fin 4,
        FirstJetBoundAt (curvature (SharpContinuation.parameter dim) (roundSection data rows) index) site bound) := by
  let param := SharpContinuation.parameter dim
  let intervals : Fin 3 → Set ℝ := ![Icc (-radius) radius, Icc 0 wall, Icc (-(1/2^22 : ℝ)) (1/2^22)]
  let box : Set Triple := univ.pi intervals
  have compact : IsCompact box := isCompact_univ_pi fun index => by fin_cases index <;> exact isCompact_Icc
  obtain ⟨bound, nonneg, uniform⟩ := compact_bound tube compact (fun _ member => member 1 (mem_univ _))
  obtain ⟨delta, deltaPos, ball⟩ := Metric.eventually_nhds_iff.mp uniform
  obtain ⟨_, radialCut, radialPos, radial⟩ := Proof.folded_square_radial_stability data param tube
  let cutoff := min radialCut (delta/2)
  have positive : 0 < cutoff := lt_min radialPos (half_pos deltaPos)
  refine ⟨bound, nonneg, cutoff, positive, ?_⟩
  intro rows force ready site member
  have caps : SmoothCapRows (fittedRows data param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have close : SixJetClose (fittedRows data param) rows cutoff := fun band => (ready.1 band).2.2
  obtain ⟨change, amount, reps⟩ := FoldedSixJetRowChart.represents_rows positive caps close
  have sectionEq : sectionAt data param change = roundSection data rows := by
    funext beta label
    exact SquareRoundSpatialModel.round_congr _ _ fun band =>
      reps band _ (SquareRoundSpatialModel.native_mem (FoldedBufferRadialRecovery.radius_mem beta))
  have near : dist change 0 < delta := by
    rw [dist_zero_right]
    exact amount.trans_lt ((min_le_right ..).trans_lt (half_lt_self deltaPos))
  have inBox : site ∈ box := by
    intro index _
    fin_cases index
    · exact abs_le.mp member.1
    · exact Ioo_subset_Icc_self member.2.1
    · exact abs_le.mp member.2.2.le
  have descent := radial rows caps (FoldedCapRowCurvatureControl.enlarge close (min_le_left ..))
  have good := ball (y := change) near site inBox (sectionEq.symm ▸ descent) member.2.1
  rw [← sectionEq]
  exact good

end Cartan.FoldedCompactSliceCurvatureBounds
