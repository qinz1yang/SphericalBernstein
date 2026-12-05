import Cartan.Lib.MovingAngularTubeJets

noncomputable section

open scoped ContDiff Topology

namespace Cartan.AngularCylinder.CenterDifferential

private theorem constantPairDerivative {dim size : ℕ} {left right : Point dim → Vector size}
    {base : Point dim} (dir : Point dim) {value : ℝ}
    (leftDiff : DifferentiableAt ℝ left base) (rightDiff : DifferentiableAt ℝ right base)
    (constantPair : (fun pos => inner ℝ (left pos) (right pos)) =ᶠ[𝓝 base] fun _ => value) :
    inner ℝ (left base) (fderiv ℝ right base dir) +
      inner ℝ (fderiv ℝ left base dir) (right base) = 0 := by
  rw [← fderiv_inner_apply ℝ leftDiff rightDiff, constantPair.fderiv_eq]
  simp

theorem frameDerivative {dim : ℕ} (tube : AngularTube dim) {base : Point dim}
    (inside : base ∈ tube.patch) (dir : Point dim) :
    inner ℝ (fderiv ℝ tube.center base dir) (tube.center base) = 0 ∧
    inner ℝ (fderiv ℝ tube.normal base dir) (tube.normal base) = 0 ∧
    inner ℝ (fderiv ℝ tube.normal base dir) (tube.center base) =
      -inner ℝ (fderiv ℝ tube.center base dir) (tube.normal base) := by
  have near := tube.patch_open.mem_nhds inside
  have eventuallyInside : ∀ᶠ pos in 𝓝 base, pos ∈ tube.patch := near
  have centerDiff := (tube.smooth_center.contDiffAt near).differentiableAt (by simp)
  have normalDiff := (tube.smooth_normal.contDiffAt near).differentiableAt (by simp)
  have centerPair := constantPairDerivative dir (value := 1) centerDiff centerDiff
    (eventuallyInside.mono fun pos hp => inner_self_eq_one_of_norm_eq_one (tube.frame pos hp).1)
  have normalPair := constantPairDerivative dir (value := 1) normalDiff normalDiff
    (eventuallyInside.mono fun pos hp => inner_self_eq_one_of_norm_eq_one (tube.frame pos hp).2.1)
  have crossPair := constantPairDerivative dir (value := 0) centerDiff normalDiff
    (eventuallyInside.mono fun pos hp => (tube.frame pos hp).2.2)
  rw [real_inner_comm _ (tube.center base)] at centerPair crossPair
  rw [real_inner_comm _ (tube.normal base)] at normalPair
  exact ⟨by linarith, by linarith, by linarith⟩

private def velocityPair {dim : ℕ} (tube : AngularTube dim) (dir pos : Point dim) : ℝ :=
  inner ℝ (fderiv ℝ tube.center pos dir) (tube.normal pos)

private theorem velocityPair_at {dim : ℕ} (tube : AngularTube dim) (dir pos : Point dim)
    (inside : pos ∈ tube.patch) : velocityPair tube dir pos = dir.1 • tube.normalSpeed pos := by
  have splitDir : dir.1 • ((1, 0) : Point dim) + (0, dir.2) = dir := by
    apply Prod.ext <;> simp
  have perp := tube.perpendicular pos inside dir.2
  change inner ℝ (fderiv ℝ tube.center pos (0, dir.2)) (tube.normal pos) = 0 at perp
  calc
    _ = inner ℝ (fderiv ℝ tube.center pos (dir.1 • ((1, 0) : Point dim) + (0, dir.2)))
        (tube.normal pos) := by rw [splitDir]; rfl
    _ = _ := by rw [map_add, map_smul, inner_add_left, real_inner_smul_left, perp, add_zero]; rfl

theorem mixedNormal {dim : ℕ} (tube : AngularTube dim) {base : Point dim}
    (inside : base ∈ tube.patch) (dir : Point dim) (spatial : Vector dim) :
    inner ℝ (angularDiff tube.center base spatial) (fderiv ℝ tube.normal base dir) =
      inner ℝ (fderiv ℝ tube.center base dir) (angularDiff tube.normal base spatial) -
        dir.1 * angularDiff tube.normalSpeed base spatial := by
  have near := tube.patch_open.mem_nhds inside
  have eventuallyInside : ∀ᶠ pos in 𝓝 base, pos ∈ tube.patch := near
  have smooth := tube.smooth_center.contDiffAt near
  have normalDiff := (tube.smooth_normal.contDiffAt near).differentiableAt (by simp)
  have centerTwice : DifferentiableAt ℝ (fderiv ℝ tube.center) base :=
    (smooth.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have diffPair (first second : Point dim) :
      inner ℝ (fderiv ℝ tube.center base first) (fderiv ℝ tube.normal base second) +
        inner ℝ (fderiv ℝ (fderiv ℝ tube.center) base second first) (tube.normal base) =
          first.1 * fderiv ℝ tube.normalSpeed base second := by
    have eqNear : velocityPair tube first =ᶠ[𝓝 base] first.1 • tube.normalSpeed :=
      eventuallyInside.mono fun pos hp => velocityPair_at tube first pos hp
    have derivEq := congrArg (fun derivMap : Point dim →L[ℝ] ℝ => derivMap second)
      (eqNear.fderiv_eq (𝕜 := ℝ))
    unfold velocityPair at derivEq
    rw [fderiv_inner_apply ℝ (centerTwice.clm_apply (differentiableAt_const first)) normalDiff,
      fderiv_clm_apply centerTwice (differentiableAt_const first), fderiv_const_smul_field] at derivEq
    simpa using derivEq
  have firstEq := diffPair (0, spatial) dir
  have secondEq := diffPair dir (0, spatial)
  rw [(smooth.isSymmSndFDerivAt (by simp)).eq dir (0, spatial)] at firstEq
  simp only [zero_mul] at firstEq
  unfold angularDiff
  linarith

end Cartan.AngularCylinder.CenterDifferential
