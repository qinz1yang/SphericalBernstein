import Cartan.Lib.FoldedFrozenDensityJet
import Cartan.Lib.FoldedFrozenSliceJets
import Cartan.Lib.FoldedFrozenTubeSamples

noncomputable section

open Set Filter Function Topology
open scoped ContDiff

namespace Cartan.FoldedFrozenTubeLocalChart

open Folded FoldedCenterPreparation FoldedSquareTube FoldedSixJetRowChart FoldedInvariantTubeJetMetric FoldedFrozenTubeSamples
open FoldedBarrierFittedRegularity
open FoldedBarrierRawEuler (wall)

abbrev Joint := Parameter × Triple
abbrev Section (data : MovingData) (dim : ℕ) := sectionAt data (SharpContinuation.parameter dim)
def project (arg : Joint) : FoldedFrozenSliceJets.Args := (arg.1,arg.2 0,arg.2 1)

set_option maxHeartbeats 1400000
set_option maxRecDepth 5000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem local_chart {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (SharpContinuation.parameter dim)) (cylinder : CylinderBounds data (SharpContinuation.parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0:ℝ) wall) (small : |pos 2| ≤ 1 / 2^22) :
    ∃ (ray : Joint → Vec 3) (value : Joint → ℝ), ContDiffAt ℝ 1 ray (0,pos) ∧ ContDiffAt ℝ 1 value (0,pos) ∧
      ∀ᶠ arg in 𝓝 (0,pos), SectionBuffer (Section data dim arg.1) →
        ray arg = rayAt (Section data dim arg.1) arg.2 ∧
        (regular arg.2 → value arg = valueAt dim (Section data dim arg.1) arg.2) := by
  let param := SharpContinuation.parameter dim
  let origin : Joint := (0,pos)
  let site := (pos 0,pos 1)
  have hp : 0 < param := (FoldedBracketingCoefficients.parameters dimension).1
  obtain ⟨point,normal,shape,ps,ns,ss,se⟩ := FoldedFrozenSliceJets.slice_chart tube (site := site) label
  obtain ⟨density,ds,de⟩ := FoldedFrozenDensityJet.weighted_chart hp tube (site := site) label
  have coord (index : Fin 3) : ContDiffAt ℝ 1 (fun arg : Joint => arg.2 index) origin :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) index).contDiff.contDiffAt.comp (f := Prod.snd) origin contDiffAt_snd
  have projReg : ContDiffAt ℝ 1 project origin := contDiffAt_fst.prodMk ((coord 0).prodMk (coord 1))
  let ray := fun arg : Joint => Real.cos (arg.2 2) • point (project arg) + Real.sin (arg.2 2) • normal (project arg)
  have raySmooth : ContDiffAt ℝ 1 ray origin := ((coord 2).cos.smul (ps.comp (f := project) origin projReg)).add
    ((coord 2).sin.smul (ns.comp (f := project) origin projReg))
  have zeroBuffer : SectionBuffer (Section data dim 0) := by
    simpa only [Section,sectionAt,rowsAt_zero] using FoldedCapRowCurvatureControl.fitted_section_buffer tube
  have shapeBound (index : Fin 4) : |shape (project origin) index| ≤ 5 := by
    let _ := label_limit label
    let line := fun z : ℝ => ((0:Parameter),pos 0,z)
    have lc : ContinuousAt line (pos 1) := by dsimp [line]; fun_prop
    apply le_of_tendsto (x := 𝓝[Ioo 0 wall] (pos 1)) (((ss index).continuousAt.comp (f := line) lc).abs.continuousWithinAt)
    filter_upwards [lc.continuousWithinAt.tendsto se,self_mem_nhdsWithin] with z eqn iz
    have he := (eqn zeroBuffer.radial).2.2 iz
    change |shape (line z) index| ≤ 5
    rw [he,FoldedSixJetInverseChart.points_zero]
    exact FoldedHessianGapAlgebra.curvature_entry
      (fiber := FoldedChamberHessianFiber.dataAt (angularSlice data param) param (pos 0) z) (cylinder.slice _ _ iz).1.le index
  let stretch := fun (index : Fin 4) (arg : Joint) => Real.cos (arg.2 2) - shape (project arg) index * Real.sin (arg.2 2)
  have stretchReg (index : Fin 4) : ContDiffAt ℝ 1 (stretch index) origin := (coord 2).cos.sub
    (((ss index).comp (f := project) origin projReg).mul (coord 2).sin)
  have stretchPos (index : Fin 4) : 0 < stretch index origin := by
    have hc : |Real.cos (pos 2) - 1| ≤ |pos 2| := by simpa only [Real.cos_zero,sub_zero] using Real.abs_cos_sub_cos_le (pos 2) 0
    have hm := (le_abs_self (shape (project origin) index * Real.sin (pos 2))).trans ((abs_mul _ _).le.trans
      (mul_le_mul (shapeBound index) Real.abs_sin_le_abs (abs_nonneg _) (by norm_num)))
    change 0 < Real.cos (pos 2) - shape (project origin) index * Real.sin (pos 2)
    linarith only [(abs_le.mp hc).1,hm,small]
  let jac := fun arg : Joint => ∏ index, stretch index arg
  have js : ContDiffAt ℝ 1 jac origin := by
    simp only [jac,Fin.prod_univ_succ,Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    exact (stretchReg 0).mul ((stretchReg 1).mul ((stretchReg 2).mul (stretchReg 3)))
  have jz : jac origin ≠ 0 := (Finset.prod_pos fun index _ => stretchPos index).ne'
  refine ⟨ray,fun arg => density (project arg) / jac arg,raySmooth,(ds.comp (f := project) origin projReg).div js jz,?_⟩
  filter_upwards [projReg.continuousAt.tendsto se,projReg.continuousAt.tendsto de] with arg eg ed buffer
  obtain ⟨ep,en,esh⟩ := eg buffer.radial
  refine ⟨congrArg₂ (· + ·) (congrArg (Real.cos (arg.2 2) • ·) ep) (congrArg (Real.sin (arg.2 2) • ·) en),?_⟩
  intro inside
  rw [ed buffer.radial inside]
  simp only [valueAt,FoldedSlabPrescribedForce.frozenForce,
    FoldedPrescribedIncrementBalance.weighted_zero_graph dimension tube buffer _ _ inside,jac,stretch,esh inside]
  rfl

end Cartan.FoldedFrozenTubeLocalChart
