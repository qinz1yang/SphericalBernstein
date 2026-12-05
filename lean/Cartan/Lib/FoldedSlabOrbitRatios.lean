import Cartan.Lib.FoldedSlabPhysicalJets
import Cartan.Lib.FoldedBarrierWallRatio

noncomputable section

open Set Filter Function Topology

namespace Cartan.FoldedSlabOrbitRatios

open Folded FoldedTraceMotion FoldedBarrierRawEuler FoldedBarrierFittedRegularity FoldedSlabPhysicalJets

theorem wall_fixed_gaps (data : MovingData) (rows : BandRows) (param angle : ℝ) :
    let physical := dilatedSection param (roundSection data rows)
    gap (compactNormal physical angle wall).ofLp 2 = 0 ∧ gap (physical angle wall).ofLp 2 = 0 := by
  let physical := dilatedSection param (roundSection data rows)
  have fixed (vec : Vec 4) (eqn : vec = Mirror.wall.apply vec) : gap vec.ofLp 2 = 0 := by
    have entry : vec 0 = (vec 0 + √3 * vec 1) / 2 := congrArg (fun point : Vec 4 => point 0) eqn
    change vec 0 - √3 * vec 1 = 0
    linarith
  have reflected := Mirror.wall.physical_normal data rows param angle wall
  change compactNormal physical angle (2 * wall - wall) = (1 : ℝ) • Mirror.wall.apply (compactNormal physical angle wall) at reflected
  have foot := Mirror.wall.physical data rows param angle wall
  change physical angle (2 * wall-wall) = Mirror.wall.apply (physical angle wall) at foot
  rw [show 2 * wall-wall = wall by ring,one_smul] at reflected
  rw [show 2 * wall-wall = wall by ring] at foot
  exact ⟨fixed _ reflected,fixed _ foot⟩

variable {Base : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]

theorem orbit_extension {foot normal : Base × ℝ → Vec 4} {base : Base} {label reserve : ℝ}
    (inside : label ∈ Icc (0 : ℝ) wall) (positive : 0 < reserve)
    (ps : ContDiffAt ℝ 1 foot (base,label)) (ns : ContDiffAt ℝ 1 normal (base,label))
    (lower : ∀ᶠ val in 𝓝[Ioo 0 wall] label, reserve ≤ gap (foot (base,val)).ofLp 0 ∧
        reserve ≤ gap (foot (base,val)).ofLp 1 ∧ reserve * Real.cos (3 * val) ≤ gap (foot (base,val)).ofLp 2)
    (wallZero : ∀ arg : Base, gap (normal (arg,wall)).ofLp 2 = 0 ∧ gap (foot (arg,wall)).ofLp 2 = 0) :
    ∃ orbit : Base × ℝ → ℝ, ContinuousAt orbit (base,label) ∧ ∀ arg : Base × ℝ, arg.2 ∈ Ioo 0 wall →
      orbit arg = ∑ index : Fin 3, -(gap (normal arg).ofLp index / gap (foot arg).ofLp index) := by
  let top := fun (index : Fin 3) (arg : Base × ℝ) => gap (normal arg).ofLp index
  let bottom := fun (index : Fin 3) (arg : Base × ℝ) => gap (foot arg).ofLp index
  let _ := label_limit inside
  have atLabel (index : Fin 3) (bound : ∀ᶠ val in 𝓝[Ioo 0 wall] label, reserve ≤ bottom index (base,val)) :
      bottom index (base,label) ≠ 0 := by
    have cont : ContinuousAt (fun val : ℝ => bottom index (base,val)) label :=
      ((gap_joint ps index).continuousAt.comp (f := fun val : ℝ => (base,val)) (by fun_prop))
    exact (positive.trans_le (ge_of_tendsto cont.continuousWithinAt bound)).ne'
  have first := atLabel 0 (lower.mono fun _ h => h.1)
  have second := atLabel 1 (lower.mono fun _ h => h.2.1)
  obtain ⟨ratio,cont,agree⟩ := FoldedBarrierWallRatio.continuous_ratio (top := top 2) (bottom := bottom 2)
    inside positive (gap_joint ns 2) (gap_joint ps 2) (lower.mono fun _ h => h.2.2) (fun _ => (wallZero base).2)
  let raw := fun (index : Fin 3) (arg : Base × ℝ) => -(top index arg / bottom index arg)
  have good (index : Fin 3) (nz : bottom index (base,label) ≠ 0) : ContinuousAt (raw index) (base,label) :=
    (((gap_joint ns index).continuousAt.div (gap_joint ps index).continuousAt nz)).neg
  refine ⟨fun arg => raw 0 arg + raw 1 arg + -(ratio arg), ((good 0 first).add (good 1 second)).add cont.neg, ?_⟩
  intro arg ha
  dsimp only
  rw [Fin.sum_univ_three,agree arg ha (fun _ => wallZero arg.1)]

end Cartan.FoldedSlabOrbitRatios
