import Cartan.Lib.FoldedFrozenTubeLocalChart
import Cartan.Lib.FoldedCenterRowCapGerms

noncomputable section

open Set Filter Function Topology
open scoped ContDiff InnerProductSpace

namespace Cartan.FoldedCenterRowProfileChart

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart FoldedHessianMeridianJet
open FoldedFrozenTubeSamples FoldedInvariantTubeJetMetric FoldedFrozenTubeLocalChart
open FoldedSlabTraceCoordinates FoldedSharpCenterForceCoordinates
open FoldedBarrierRawEuler (wall)

abbrev valueAtPos (dim : ℕ) (sectionMap : Field (Vec 4)) (pos : Triple) :=
  weightedCenter dim (SharpContinuation.parameter dim) sectionMap (pos 0) (pos 1)

abbrev slopeAtPos (dim : ℕ) (sectionMap : Field (Vec 4)) (pos : Triple) :=
  chartSlope (SharpContinuation.parameter dim) sectionMap
    (weightedCenter dim (SharpContinuation.parameter dim) sectionMap) (pos 0) (pos 1) (pos 2)

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem local_profile {data : MovingData} {dim : ℕ} (hp : 0 < SharpContinuation.parameter dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) :
    ∃ (ray : Joint → Vec 3) (value : Joint → ℝ), ContDiffAt ℝ 1 ray (0,pos) ∧ ContDiffAt ℝ 1 value (0,pos) ∧
      ∀ᶠ arg in 𝓝 (0,pos), SectionBuffer (Section data dim arg.1) →
        ray arg = rayAt (Section data dim arg.1) arg.2 ∧
        (regular arg.2 → value arg = valueAtPos dim (Section data dim arg.1) arg.2) := by
  let param := SharpContinuation.parameter dim
  let site : Site := (pos 0,pos 1)
  let origin : Joint := (0,pos)
  let base : FoldedFrozenSliceJets.Args := (0,site)
  obtain ⟨field,fs,agree⟩ := FoldedSixJetInverseChart.local_chart tube (FoldedRadialRowSection.fitted_descent tube)
    (site := site) (FoldedBarrierFittedRegularity.chamber_mem label)
  obtain ⟨point,normal,_,ps,ns,_,se⟩ := FoldedFrozenSliceJets.slice_chart tube (site := site) label
  obtain ⟨density,ds,de⟩ := FoldedFrozenDensityJet.weighted_chart hp tube (site := site) label
  have coord (index : Fin 3) : ContDiffAt ℝ 1 (fun arg : Joint => arg.2 index) origin :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) index).contDiff.contDiffAt.comp (f := Prod.snd) origin contDiffAt_snd
  have projReg : ContDiffAt ℝ 1 project origin := contDiffAt_fst.prodMk ((coord 0).prodMk (coord 1))
  let ray := fun arg : Joint => Real.cos (arg.2 2) • point (project arg) + Real.sin (arg.2 2) • normal (project arg)
  have rs : ContDiffAt ℝ 1 ray origin := ((coord 2).cos.smul (ps.comp (f := project) origin projReg)).add
    ((coord 2).sin.smul (ns.comp (f := project) origin projReg))
  let vel := fun arg : FoldedFrozenSliceJets.Args => derivAxis 0 (fiberField field arg.1) arg.2.1 arg.2.2
  have vs : ContDiffAt ℝ 1 vel base := axis_joint (field := field) (order := 1) 0 (fs.of_le (by decide))
  have tr : ContDiffAt ℝ 1 (fun arg : FoldedFrozenSliceJets.Args => timeRate param arg.2.1) base := by
    unfold timeRate; fun_prop (disch := positivity)
  let speed := fun arg : FoldedFrozenSliceJets.Args => ⟪timeRate param arg.2.1 • vel arg,normal arg⟫_ℝ
  have ss : ContDiffAt ℝ 1 speed base := (tr.smul vs).inner ℝ ns
  let value := fun arg : FoldedFrozenSliceJets.Args => √(1 + (speed arg)^2) * density arg
  have vr : ContDiffAt ℝ 1 value base := ((contDiffAt_const.add (ss.pow 2)).sqrt (by positivity)).mul ds
  refine ⟨ray,value ∘ project,rs,vr.comp (f := project) origin projReg,?_⟩
  filter_upwards [projReg.continuousAt.tendsto agree,projReg.continuousAt.tendsto se,
    projReg.continuousAt.tendsto de] with arg germ slices dens buf
  obtain ⟨pe,ne,_⟩ := slices buf.radial
  refine ⟨congrArg₂ (· + ·) (congrArg (Real.cos (arg.2 2) • ·) pe) (congrArg (Real.sin (arg.2 2) • ·) ne),?_⟩
  intro interior
  have ve := (axis_germ (germ buf.radial) 0).eq_of_nhds
  have sp : speed (project arg) = (measureSlice (sectionSlice (Section data dim arg.1)) param (arg.2 0) (arg.2 1)).speed :=
    congrArg₂ (fun velocity normalVec : Vec 3 => ⟪timeRate param (arg.2 0) • velocity,normalVec⟫_ℝ) ve ne
  exact (congrArg₂ (fun speed value : ℝ => √(1 + speed^2) * value) sp (dens buf.radial interior)).trans
    (FoldedCenterRowCapGerms.weighted_at ..).symm

end Cartan.FoldedCenterRowProfileChart
