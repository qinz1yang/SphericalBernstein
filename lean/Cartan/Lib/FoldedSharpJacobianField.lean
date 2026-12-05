import Cartan.Lib.FoldedFrozenTubeLocalChart
import Cartan.Lib.FoldedTubeVolumeJets

noncomputable section

open Set Filter Topology

namespace Cartan.FoldedSharpJacobianField

open Folded FoldedCenterPreparation FoldedSquareTube FoldedInvariantTubeJetMetric
open FoldedFrozenTubeSamples FoldedFrozenTubeLocalChart
open FoldedBarrierRawEuler (wall)
open SharpContinuation (parameter)

abbrev jacobian (param : ℝ) (sectionMap : Field (Vec 4)) (pos : Triple) :=
  FoldedAngularSpliceAssembly.ratio param sectionMap (pos 0) (pos 1) (pos 2)

def slope (param : ℝ) (sectionMap : Field (Vec 4)) (pos : Triple) :=
  FoldedTubeVolumeJets.jetLength (sectionSlice sectionMap) param (full pos)
    (coordinateDeriv (jacobian param sectionMap ∘ read) (full pos))

set_option maxHeartbeats 1000000
attribute [local irreducible] Folded.roundSection Folded.fittedRows

theorem chart {data : MovingData} {dim : ℕ} (tube : BufferedTube data (parameter dim))
    {pos : Triple} (label : pos 1 ∈ Icc (0 : ℝ) wall) :
    ∃ (ray : Joint → Vec 3) (value : Joint → ℝ),
      ContDiffAt ℝ 1 ray (0, pos) ∧ ContDiffAt ℝ 1 value (0, pos) ∧
      ∀ᶠ arg in 𝓝 ((0 : FoldedSixJetRowChart.Parameter), pos), SectionBuffer (Section data dim arg.1) →
        ray arg = rayAt (Section data dim arg.1) arg.2 ∧
        (regular arg.2 → value arg = jacobian (parameter dim) (Section data dim arg.1) arg.2) := by
  let origin : Joint := (0, pos)
  obtain ⟨point, normal, shape, pointReg, normalReg, shapeReg, agree⟩ :=
    FoldedFrozenSliceJets.slice_chart tube (site := (pos 0, pos 1)) label
  have coord (index : Fin 3) : ContDiffAt ℝ 1 (fun arg : Joint => arg.2 index) origin :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) index).contDiff.contDiffAt.comp
      (f := Prod.snd) origin contDiffAt_snd
  have projReg : ContDiffAt ℝ 1 project origin := contDiffAt_fst.prodMk ((coord 0).prodMk (coord 1))
  let ray := fun arg : Joint => Real.cos (arg.2 2) • point (project arg) + Real.sin (arg.2 2) • normal (project arg)
  let stretch := fun (index : Fin 4) (arg : Joint) => Real.cos (arg.2 2) - shape (project arg) index * Real.sin (arg.2 2)
  have rayReg : ContDiffAt ℝ 1 ray origin :=
    ((coord 2).cos.smul (pointReg.comp (f := project) origin projReg)).add
      ((coord 2).sin.smul (normalReg.comp (f := project) origin projReg))
  have stretchReg (index : Fin 4) : ContDiffAt ℝ 1 (stretch index) origin :=
    (coord 2).cos.sub (((shapeReg index).comp (f := project) origin projReg).mul (coord 2).sin)
  refine ⟨ray, fun arg => ∏ index, stretch index arg, rayReg, ?_, ?_⟩
  · simp only [Fin.prod_univ_succ, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    exact (stretchReg 0).mul ((stretchReg 1).mul ((stretchReg 2).mul (stretchReg 3)))
  · filter_upwards [projReg.continuousAt.tendsto agree] with arg equality buffer
    obtain ⟨pointEq, normalEq, shapeEq⟩ := equality buffer.radial
    refine ⟨congrArg₂ (· + ·) (congrArg (Real.cos (arg.2 2) • ·) pointEq)
      (congrArg (Real.sin (arg.2 2) • ·) normalEq), ?_⟩
    intro valid
    simp only [stretch, jacobian, FoldedAngularSpliceAssembly.ratio, shapeEq valid]
    rfl

end Cartan.FoldedSharpJacobianField
