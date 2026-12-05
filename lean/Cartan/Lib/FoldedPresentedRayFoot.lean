import Cartan.Lib.BindingLevelRayDifferential
import Cartan.Lib.FoldedDoubledRayAtlas
import Cartan.Lib.FoldedRoundSectionRegularity

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedPresentedRayFoot

open AngularCylinder FoldedSharpLevelCoordinates FoldedDoubledRayAtlas BindingLevelRayDifferential

variable {param : ℝ} {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}

def normalized (point : Point 6) : Point 6 := (point.1, direction point.2)

def foot (graph : LevelGraph 6) (point : Point 6) : Point 6 :=
  let base := normalized point
  let angle := graph.distance base
  (base.1, Real.cos angle • base.2 - Real.sin angle • (grad graph.distance base).2)

theorem foot_smooth (pres : Presentation param sectionMap height graph) {point : Point 6}
    (inside : point ∈ graph.tube) : ContDiffAt ℝ ∞ (foot graph) point := by
  obtain ⟨nz, member⟩ := pres.normalize point inside
  have rescale : ContDiffAt ℝ ∞ normalized point := contDiffAt_fst.prodMk
    (FoldedRoundSectionRegularity.direction_smooth contDiffAt_snd nz)
  have smooth : ContDiffAt ℝ ∞ graph.distance (normalized point) :=
    graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds member)
  have angle := smooth.comp point rescale
  exact rescale.fst.prodMk ((angle.cos.smul rescale.snd).sub
    (angle.sin.smul (((gradSmoothAt smooth).comp point rescale).snd)))

private theorem undo_turn (center normal : Vec 6) (angle : ℝ) :
    Real.cos angle • (Real.cos angle • center + Real.sin angle • normal) -
      Real.sin angle • (-Real.sin angle • center + Real.cos angle • normal) = center := by
  ext index
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination center index * Real.sin_sq_add_cos_sq angle

theorem foot_on_ray (pres : Presentation param sectionMap height graph) (logq : ℝ) {label angle : ℝ}
    (valid : label ∈ SharpContinuation.labels) (small : |angle| < 1 / 2 ^ 22)
    (rotation : FoldedBindingDisk.Rotation) {time : ℝ} (clock : |time| = stripTime param (Real.exp logq))
    (turnUnit : ‖orbitRay sectionMap rotation logq label (angle + Real.pi / 2)‖ = 1) :
    foot graph (time, orbitRay sectionMap rotation logq label angle) =
      (time, orbitRay sectionMap rotation logq label 0) := by
  obtain ⟨_, unit, value, _⟩ := pres.on_ray logq label valid angle small rotation time clock
  have normal := (at_ray pres logq valid small rotation clock turnUnit).1
  have normEq : normalized (time, orbitRay sectionMap rotation logq label angle) =
      (time, orbitRay sectionMap rotation logq label angle) := by
    change (time, ‖_‖⁻¹ • _) = _
    rw [show ‖orbitRay sectionMap rotation logq label angle‖ = 1 from unit, inv_one, one_smul]
  simp only [foot, normEq, value, normal, Prod.mk.injEq, true_and]
  simp only [orbit_eq, parallelSlice, map_add, map_smul, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  exact undo_turn _ _ angle

theorem foot_mem_closed_center (pres : Presentation param sectionMap height graph)
    (turnUnit : ∀ logq label, label ∈ SharpContinuation.labels → ∀ (rotation : FoldedBindingDisk.Rotation) angle,
      ‖orbitRay sectionMap rotation logq label angle‖ = 1) {point : Point 6} (inside : point ∈ graph.tube) :
    foot graph point ∈ closure (samples param sectionMap (fun _ _ => 0)) := by
  have nonzeroSample (site : Point 6) (member : site ∈ graph.tube) (off : site.1 ≠ 0) :
      foot graph site ∈ samples param sectionMap (fun _ _ => 0) := by
    obtain ⟨nz, normalizedMem⟩ := pres.normalize site member
    have unit : ‖direction site.2‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) nz
    obtain ⟨logq, label, angle, rotation, valid, small, clock, position⟩ :=
      pres.covers (normalized site) normalizedMem unit off
    change |site.1| = _ at clock
    have eqn : normalized site = (site.1, orbitRay sectionMap rotation logq label angle) := Prod.ext rfl position
    have same : normalized (normalized site) = normalized site := by
      change (site.1, ‖direction site.2‖⁻¹ • direction site.2) = _
      rw [unit, inv_one, one_smul]
      rfl
    have footEq : foot graph site = foot graph (normalized site) := by simp only [foot, same]
    rw [footEq, eqn, foot_on_ray pres logq valid small rotation clock (turnUnit logq label valid rotation _)]
    exact ⟨logq, label, rotation, valid, clock, rfl⟩
  let path := fun time : ℝ => (time, point.2)
  have continuousPath : Continuous path := continuous_id.prodMk continuous_const
  have near := (dense_compl_singleton (0 : ℝ)).open_subset_closure_inter
    (graph.tube_open.preimage continuousPath) (show point.1 ∈ path ⁻¹' graph.tube from inside)
  have continuousFoot := (foot_smooth pres inside).continuousAt.comp (f := path) continuousPath.continuousAt
  exact continuousFoot.continuousWithinAt.mem_closure near (fun time member => nonzeroSample _ member.1 member.2)

end Cartan.FoldedPresentedRayFoot
