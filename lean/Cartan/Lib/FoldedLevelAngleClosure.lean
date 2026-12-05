import Cartan.Lib.FoldedSharpLevelCoordinates
import Cartan.Lib.CylinderOrthogonalTrace
import Cartan.Lib.AngularCylinderGradientCalculus

noncomputable section

namespace Cartan.FoldedLevelAngleClosure

open Set AngularCylinder FoldedSharpLevelCoordinates SharpContinuation

def discrepancy {size : ℕ} (graph : LevelGraph size) (point : Point size) :=
  grad graph.distance point - grad graph.defining point

theorem discrepancy_continuous {size : ℕ} (graph : LevelGraph size) {point : Point size}
    (inside : point ∈ graph.tube) : ContinuousAt (fun pos => length (discrepancy graph pos)) point := by
  have first := (gradSmoothAt (graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds inside))).continuousAt
  have second := (gradSmoothAt (graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds inside))).continuousAt
  have both := first.sub second
  change ContinuousAt (fun pos => Real.sqrt ((discrepancy graph pos).1 * (discrepancy graph pos).1 +
    inner ℝ (discrepancy graph pos).2 (discrepancy graph pos).2)) point
  exact Real.continuous_sqrt.continuousAt.comp ((both.fst.mul both.fst).add (both.snd.inner both.snd))

theorem angle_of_discrepancy {size : ℕ} {graph : LevelGraph size} {point : Point size}
    (member : point ∈ graph.carrier) (close : length (discrepancy graph point) ≤ 1 / 4) :
    graph.positivePairing point ∧ graph.slope point ≤ 1 / 4 := by
  let distGrad := grad graph.distance point
  let defGrad := grad graph.defining point
  have large : 1 ≤ length distGrad := angular_unit_length member
  have small := (sq_le_sq₀ (length_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 4)).2 close
  change length (distGrad - defGrad) ^ 2 ≤ _ at small
  rw [length_sq, dot_sub_left, dot_sub_right, dot_sub_right, dot_comm defGrad distGrad,
    ← length_sq, ← length_sq] at small
  have pos : 0 < pairing distGrad defGrad := by nlinarith [sq_nonneg (length defGrad)]
  have mag : 0 < length defGrad := by
    by_contra! nonpos
    have zero := le_antisymm nonpos (length_nonneg _)
    have vec := eq_zero_of_dot_self (vec := defGrad) (by rw [← length_sq, zero]; norm_num)
    simp [vec, pairing] at pos
  let normal := unitNormal graph.defining point
  have unit : pairing normal normal = 1 := normal_length_one mag
  constructor
  · change 0 < pairing distGrad ((length defGrad)⁻¹ • defGrad)
    rw [dot_smul_right]
    exact mul_pos (inv_pos.mpr mag) pos
  · have eqn : cutNormal normal (distGrad - defGrad) = cutNormal normal distGrad := by
      have split : defGrad = length defGrad • normal := grad_eq_length_normal mag
      unfold cutNormal
      rw [dot_sub_left, show pairing defGrad normal = length defGrad by conv_lhs => rw [split, dot_smul_left, unit, mul_one]]
      rw [sub_smul, ← split]
      abel
    change length (cutNormal normal (tangent point distGrad)) ≤ _
    rw [tangent_fixed (grad_mem member.2.1 _), ← eqn]
    exact (cut_le unit).trans close

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}

theorem distance_bound (presentation : Presentation param sectionMap height graph)
    (jet : ClosedJet param sectionMap height) {bound : ℝ}
    (upper : ∀ time label, label ∈ labels → |height time label| ≤ bound)
    {point : Point 6} (member : point ∈ graph.carrier) : |graph.distance point| ≤ bound := by
  have smooth := graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds member.1)
  rw [presentation.carrier_eq] at member
  refine ContinuousWithinAt.closure_le member smooth.continuousAt.abs.continuousWithinAt continuousWithinAt_const ?_
  rintro pos ⟨time, label, rotation, hl, ht, hang⟩
  have band := (jet.1 time label hl).trans_lt (by norm_num : (1 : ℝ) / 2 ^ 23 < 1 / 2 ^ 22)
  have eqn := (presentation.on_ray time label hl _ band rotation pos.1 ht).2.2.1
  rw [← hang, Prod.mk.eta] at eqn
  exact eqn ▸ upper time label hl

theorem discrepancy_on_carrier (presentation : Presentation param sectionMap height graph)
    (jet : ClosedJet param sectionMap height)
    (atRay : ∀ logq label, label ∈ labels → ∀ amplitude : ℝ, |amplitude| ≤ 1 / 2 ^ 23 →
      ∀ rotation time, |time| = stripTime param (Real.exp logq) →
        length (discrepancy graph (time, orbitRay sectionMap rotation logq label amplitude)) ≤ 1 / 4)
    {point : Point 6} (member : point ∈ graph.carrier) : length (discrepancy graph point) ≤ 1 / 4 := by
  have cont := discrepancy_continuous graph member.1
  rw [presentation.carrier_eq] at member
  refine ContinuousWithinAt.closure_le member cont.continuousWithinAt continuousWithinAt_const ?_
  rintro pos ⟨time, label, rotation, hl, ht, hang⟩
  simpa only [← hang, Prod.mk.eta] using atRay time label hl _ (jet.1 time label hl) rotation pos.1 ht

end Cartan.FoldedLevelAngleClosure
