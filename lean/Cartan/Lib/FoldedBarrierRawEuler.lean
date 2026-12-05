import Cartan.Lib.FoldedBindingBarrierComparison
import Cartan.Lib.FoldedAngularReflectionLaw
import Cartan.Lib.FoldedTraceReflectionLaw

noncomputable section

namespace Cartan.FoldedBarrierRawEuler

set_option maxRecDepth 4500
set_option maxHeartbeats 1000000

open Function Folded FoldedTraceMotion FoldedAngularReflectionLaw
open scoped InnerProductSpace

abbrev Site := ℝ × ℝ
abbrev wall : ℝ := Real.pi / 6
abbrev flip (label : ℝ) := 2 * wall - label
abbrev trial (amp : ℝ) : Field ℝ := fun _ label => amp * FoldedBindingBarrierComparison.shape label

def radialMomentum (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) : Field ℝ := fun time label =>
  deriv (fun slope => contactDensity points param time label (height time label) slope (derivAxis 1 height time label))
    (derivAxis 0 height time label)

def angularMomentum (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) : Field ℝ := fun time label =>
  deriv (contactDensity points param time label (height time label) (derivAxis 0 height time label)) (derivAxis 1 height time label)

def directTerm (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) : Field ℝ := fun time label =>
  deriv (fun angle => contactDensity points param time label angle (derivAxis 0 height time label) (derivAxis 1 height time label))
    (height time label)

def numerator (points : Field (Vec 3)) (param : ℝ) (height : Field ℝ) (site : Site) : ℝ :=
  derivAxis 0 (radialMomentum points param height) site.1 site.2 + derivAxis 1 (angularMomentum points param height) site.1 site.2 -
    directTerm points param height site.1 site.2

def mass (points : Field (Vec 3)) (param : ℝ) (site : Site) : ℝ :=
  timeWeight param site.1 / timeRate param site.1 * (‖derivAxis 1 points site.1 site.2‖ * ∏ idx, sliceGap (points site.1 site.2) idx)

theorem trace_eq {points : Field (Vec 3)} {param : ℝ} {site : Site} (height : Field ℝ) (offWall : Real.cos (3 * site.2) ≠ 0) :
    contactTrace points param height site.1 site.2 = numerator points param height site / mass points param site := by
  unfold contactTrace
  dsimp only [measureSlice, mass]
  field_simp [offWall]
  rw [mul_comm (timeRate param site.1)]; rfl

def Reflects (points : Field (Vec 3)) : Prop :=
  ∀ time label, points time (flip label) = transform .wall (points time label)

private theorem mirror_eq (vec : Vec 3) : FoldedParallelWallReflection.mirror wall vec = transform .wall vec :=
  congrArg dropLinear (Mirror.wall_eq (liftLinear vec))

theorem reflects_round (data : MovingData) (rows : BandRows) : Reflects (sectionSlice (roundSection data rows)) := by
  have phase : Real.cos (3 * wall) = 0 := by rw [show 3 * wall = Real.pi / 2 by ring, Real.cos_pi_div_two]
  intro time label
  have eqn := FoldedSectionWallReflection.square_reflect (FoldedSectionWallReflection.round_reflect data rows phase)
    (FoldedSlice.targetLevel time) label
  change FoldedCenterPreparation.sliceAtSquare (roundSection data rows) (FoldedSlice.targetLevel time) (flip label) = _
  exact eqn.trans (mirror_eq _)

theorem gap_product_flip (vec : Vec 3) :
    (∏ idx, sliceGap (transform .wall vec) idx) = -(∏ idx, sliceGap vec idx) := by
  have gap3 (idx : Fin 3) : sliceGap (transform .wall vec) idx = gap (Mirror.wall.linear (liftLinear vec)).ofLp idx := by fin_cases idx <;> rfl
  have same (idx : Fin 3) : gap (liftLinear vec).ofLp idx = sliceGap vec idx := by fin_cases idx <;> rfl
  simp [Fin.prod_univ_three, gap3, FoldedTraceReflectionLaw.gap_entry, same, Equiv.swap_apply_def]
  ring_nf
  simp

theorem mass_zero {points : Field (Vec 3)} (reflects : Reflects points) (param time : ℝ) : mass points param (time,wall) = 0 := by
  have eqn := gap_product_flip (points time wall)
  rw [← reflects, show flip wall = wall by ring] at eqn
  have zero : (∏ idx, sliceGap (points time wall) idx) = 0 := by linarith only [eqn]
  simp [mass, zero]

theorem density_flip {points : Field (Vec 3)} (reflects : Reflects points) (param time label angle radial angular : ℝ) :
    contactDensity points param time (flip label) angle radial (-angular) = -contactDensity points param time label angle radial angular := by
  have parallel (time label angle : ℝ) : parallelSlice points time (flip label) angle = transform .wall (parallelSlice points time label angle) := by
    have normal := normal_image .wall (next := points time) (orig := points time) (reflects time) label
    change sliceNormal points time (flip label) = (1 : ℝ) • transform .wall (sliceNormal points time label) at normal
    rw [one_smul] at normal
    simp only [parallelSlice, reflects time label, normal, map_add, map_smul]
  let surface := fun time label => parallelSlice points time label angle
  let ray := fun z => deriv (parallelSlice points time z) angle
  have vertical : ray (flip label) = transform .wall (ray label) := by
    rw [show ray (flip label) = deriv (fun a => transform .wall (parallelSlice points time label a)) angle from
      congrArg (fun curve => deriv curve angle) (funext (parallel time label)), transformed_deriv]
  have dx : derivAxis 0 surface time (flip label) = transform .wall (derivAxis 0 surface time label) := by
    change deriv (fun t => parallelSlice points t (flip label) angle) time = _
    simp only [parallel, transformed_deriv]; rfl
  have dz : derivAxis 1 surface time (flip label) = -(transform .wall (derivAxis 1 surface time label)) := by
    have hd := label_deriv .wall (next := surface time) (orig := surface time) (weight := 1)
      (fun z => (parallel time z angle).trans (one_smul ℝ _).symm) label
    change deriv (surface time) (Mirror.wall.label label) = -(transform .wall (deriv (surface time) label))
    simpa [Mirror.rate, Mirror.swapAxis] using hd
  let velocity := fun z => timeRate param time • (derivAxis 0 surface time z + radial • ray z)
  let tangent := fun (z slope : ℝ) => derivAxis 1 surface time z + slope • ray z
  have vx : velocity (flip label) = transform .wall (velocity label) := by simp only [velocity, dx, vertical, map_smul, map_add]
  have vz : tangent (flip label) (-angular) = -(transform .wall (tangent label angular)) := by
    simp only [tangent, dz, vertical, neg_smul, map_add, map_smul, neg_add_rev, add_comm]
  change _ * √((1 + ‖velocity (flip label)‖ ^ 2) * ‖tangent (flip label) (-angular)‖ ^ 2 -
    ⟪velocity (flip label), tangent (flip label) (-angular)⟫_ℝ ^ 2) * _ =
    -(_ * √((1 + ‖velocity label‖ ^ 2) * ‖tangent label angular‖ ^ 2 - ⟪velocity label, tangent label angular⟫_ℝ ^ 2) * _)
  simp only [vx, vz, norm_neg, three_norm, inner_neg_right, three_inner, neg_sq, parallel, gap_product_flip, mul_neg]

private theorem trial_flip (amp time label : ℝ) : trial amp time (flip label) = trial amp time label := by
  have phase : Real.cos (3 * wall) = 0 := by rw [show 3 * wall = Real.pi / 2 by ring, Real.cos_pi_div_two]
  simp only [trial, FoldedBindingBarrierComparison.shape, (FoldedSectionWallReflection.wall_phases phase label).1]

theorem numerator_zero {points : Field (Vec 3)} (reflects : Reflects points) (param time amp : ℝ) :
    numerator points param (trial amp) (time,wall) = 0 := by
  let height := trial amp
  let lag := contactDensity points param
  have xzero (time label : ℝ) : derivAxis 0 height time label = 0 := by change deriv (fun _ : ℝ => _) _ = 0; exact deriv_const ..
  have zneg (time label : ℝ) : derivAxis 1 height time (flip label) = -derivAxis 1 height time label := by
    have hd := congrArg (fun curve : ℝ → ℝ => deriv curve label) (funext (trial_flip amp time))
    change deriv (fun z => height time (2 * wall - z)) label = deriv (height time) label at hd
    rw [deriv_comp_const_sub] at hd
    exact neg_eq_iff_eq_neg.mp hd
  have mx (time label : ℝ) : radialMomentum points param height time (flip label) = -radialMomentum points param height time label := by
    simp only [radialMomentum, xzero, zneg, height, trial_flip, density_flip reflects]
    exact deriv.neg
  have direct (time label : ℝ) : directTerm points param height time (flip label) = -directTerm points param height time label := by
    simp only [directTerm, xzero, zneg, height, trial_flip, density_flip reflects]
    exact deriv.neg
  have mz (label : ℝ) : angularMomentum points param height time (flip label) = angularMomentum points param height time label := by
    let curve := lag time label (height time label) (0 : ℝ)
    have eqn : lag time (flip label) (height time (flip label)) (0 : ℝ) = fun slope => -curve (-slope) := by
      funext slope
      rw [show height time (flip label) = height time label from trial_flip ..]
      simpa only [neg_neg] using density_flip reflects param time label (height time label) 0 (-slope)
    change deriv (lag time (flip label) _ _) _ = deriv (lag time label _ _) _
    rw [xzero, xzero, eqn, zneg]
    change deriv (-(fun z => curve (-z))) _ = _
    rw [deriv.neg, deriv_comp_neg, neg_neg, neg_neg]
  have fixed : flip wall = wall := by ring
  have rx : (fun t => radialMomentum points param height t wall) = 0 := by
    funext t; have h := mx t wall; rw [fixed] at h; change _ = (0 : ℝ); linarith only [h]
  have az := congrArg (fun curve : ℝ → ℝ => deriv curve wall) (funext mz)
  change deriv (fun z => angularMomentum points param height time (2 * wall - z)) wall = deriv (angularMomentum points param height time) wall at az
  rw [deriv_comp_const_sub, show 2 * wall - wall = wall by ring] at az
  have dr := direct time wall; rw [fixed] at dr
  change deriv (fun t => radialMomentum points param height t wall) time + deriv (angularMomentum points param height time) wall - _ = 0
  rw [rx, deriv_zero]
  change (0 : ℝ) + deriv (angularMomentum points param height time) wall - directTerm points param height time wall = 0
  linarith only [az, dr]

end Cartan.FoldedBarrierRawEuler
