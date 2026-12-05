import Cartan.Lib.SlabDistanceMeridian
import Cartan.Lib.SlabDistanceSymmetry

noncomputable section

open Set Filter Topology Real
open scoped ContDiff InnerProductSpace

namespace Cartan.ClosedMeridianDistanceGradient

open AngularCylinder FoldedLevelRayMotions

private theorem along_within {field : Point 6 → ℝ} {clock start value : ℝ} {curve : ℝ → Vec 6} {velocity : Vec 6}
    {allowed : Set ℝ} (unique : UniqueDiffWithinAt ℝ allowed start) (member : start ∈ allowed)
    (smooth : DifferentiableAt ℝ field (clock,curve start)) (rate : HasDerivAt curve velocity start)
    (sphere : ∀ arg ∈ allowed, ‖curve arg‖ = 1)
    (law : HasDerivWithinAt (fun arg => field (clock,curve arg)) value allowed start) :
    ⟪(grad field (clock,curve start)).2,velocity⟫_ℝ = value := by
  have constant : HasDerivWithinAt (fun arg => ⟪curve arg,curve arg⟫_ℝ) 0 allowed start :=
    (hasDerivAt_const start (1 : ℝ)).hasDerivWithinAt.congr_of_mem (fun arg inside => by simp [sphere arg inside]) member
  have zero := ((rate.inner ℝ rate).hasDerivWithinAt.derivWithin unique).symm.trans (constant.derivWithin unique)
  have perp : ⟪curve start,velocity⟫_ℝ = 0 := by linarith only [zero, real_inner_comm velocity (curve start)]
  have pair := pairing_grad_apply smooth ((0,velocity) : Point 6) perp
  simp only [pairing,mul_zero,zero_add] at pair
  exact pair.trans (((smooth.hasFDerivAt.comp_hasDerivAt start ((hasDerivAt_const start clock).prodMk rate)).hasDerivWithinAt.derivWithin unique).symm.trans (law.derivWithin unique))

theorem norm_at {field : Point 6 → ℝ} {clock param axis label height : ℝ} {points : Field (Vec 3)}
    (frame : FoldedContactGram.Frame points param axis label) (valid : label ∈ SharpContinuation.labels)
    (small : |height| < 1 / 2 ^ 22)
    (immerse : deriv (fun arg => parallelSlice points axis arg height) label ≠ 0)
    (unit : ∀ angle ∈ SharpContinuation.labels, ∀ offset, ‖parallelSlice points axis angle offset‖ = 1)
    (reads : ∀ angle ∈ SharpContinuation.labels, ∀ offset : ℝ, |offset| < 1 / 2 ^ 22 →
      field (clock,insert (parallelSlice points axis angle offset)) = offset)
    (smooth : DifferentiableAt ℝ field (clock,insert (parallelSlice points axis label height)))
    (inPlane : ∃ vec : Vec 3, insert vec = (grad field (clock,insert (parallelSlice points axis label height))).2) :
    ‖(grad field (clock,insert (parallelSlice points axis label height))).2‖ = 1 := by
  let pos := parallelSlice points axis label height
  let site : Point 6 := (clock,insert pos)
  obtain ⟨vec,rep⟩ := inPlane
  have normSite : ⟪site.2,site.2⟫_ℝ = 1 := by simp [site,pos,unit label valid height]
  have radialTest := grad_radial_inner (field := field) normSite
  change ⟪(grad field site).2,insert pos⟫_ℝ = 0 at radialTest
  rw [← rep,LinearIsometry.inner_map_map,real_inner_comm] at radialTest
  have test {path : ℝ → Vec 3} {start value : ℝ} {vel : Vec 3} {allowed : Set ℝ}
      (unique : UniqueDiffWithinAt ℝ allowed start) (member : start ∈ allowed) (atPos : path start = pos)
      (rate : HasDerivAt path vel start) (onSphere : ∀ arg ∈ allowed, ‖path arg‖ = 1)
      (law : HasDerivWithinAt (fun arg => field (clock,insert (path arg))) value allowed start) : ⟪vec,vel⟫_ℝ = value := by
    have motion : HasDerivAt (fun arg => insert (path arg)) (insert vel) start := insert.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt start rate
    have ds : DifferentiableAt ℝ field (clock,insert (path start)) := atPos ▸ smooth
    have sphere : ∀ arg ∈ allowed, ‖insert (path arg)‖ = 1 := by simpa only [insert.norm_map] using onSphere
    have measured := along_within unique member ds motion sphere law
    rw [atPos,← rep,LinearIsometry.inner_map_map] at measured
    exact measured
  let offsets := Ioo (-(1 / 2 ^ 22 : ℝ)) (1 / 2 ^ 22)
  have allowed : height ∈ offsets := abs_lt.mp small
  have normalTest := test (isOpen_Ioo.uniqueDiffOn height allowed) allowed rfl
    (FoldedLevelRayCalculus.amplitude_rate points axis label height) (fun arg _ => unit label valid arg)
    ((hasDerivAt_id height).hasDerivWithinAt.congr_of_mem (fun arg ha => reads label valid arg (abs_lt.mpr ha)) allowed)
  let stretch := (cos height - (measureSlice points param axis label).curv 0 * sin height) * (measureSlice points param axis label).length
  let along := FoldedContactGram.tangent points axis label
  have labelRate : HasDerivAt (fun arg => parallelSlice points axis arg height) (stretch • along) label :=
    FoldedLevelRayCalculus.fixed_label_rate frame height
  have nonzero : stretch ≠ 0 := fun zero => immerse (by rw [labelRate.deriv,zero,zero_smul])
  have unique := uniqueDiffOn_Icc (by linarith [pi_pos] : -(π / 6) < π / 6) label valid
  have tangentTest := test unique valid rfl labelRate (fun arg inside => unit arg inside height)
    ((hasDerivAt_const label height).hasDerivWithinAt.congr_of_mem (fun arg h => reads arg h height small) valid)
  rw [real_inner_smul_right,mul_eq_zero] at tangentTest
  rw [← rep,insert.norm_map]
  exact SlabDistanceMeridian.norm_of_tests frame radialTest ((real_inner_comm ..).trans normalTest)
    ((real_inner_comm ..).trans (tangentTest.resolve_left nonzero))

end Cartan.ClosedMeridianDistanceGradient
