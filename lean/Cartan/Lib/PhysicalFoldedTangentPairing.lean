import Cartan.Lib.PhysicalFoldedRealizations
import Cartan.Lib.PhysicalFoldedOrbitDifferential

noncomputable section

open scoped ContDiff InnerProductSpace

namespace Cartan.PhysicalFoldedTangentPairing

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 900000

open FoldedBindingMatrix PhysicalFoldedBlockTests PhysicalFoldedOrbitDifferential
open PhysicalFoldedCoefficients PhysicalFoldedSectionJets PhysicalFoldedRealizations

def reference {dim : ℕ} (axis : Vec dim) (beta label : ℝ) : Vec dim × Vec 5 :=
  (Real.cos beta • axis, diagonal (Real.sin beta * Real.cos label) (Real.sin beta * Real.sin label))

def velocity {dim : ℕ} (axis : Vec dim) (beta label bv lv : ℝ) : Vec dim × Vec 5 :=
  ((-Real.sin beta * bv) • axis, diagonal
    (Real.cos beta * Real.cos label * bv - Real.sin beta * Real.sin label * lv)
    (Real.cos beta * Real.sin label * bv + Real.sin beta * Real.cos label * lv))

theorem reference_move {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    sourceMove dim rotation (reference axis beta label) = PhysicalSignedTube.sourceSample rotation axis beta label := by
  apply (FoldedBindingAmbient.sourceCoords dim).injective
  rw [sourceMove_blocks, source_blocks]; rfl

theorem reference_invariants {dim : ℕ} (axis : Vec dim) (beta label : ℝ) :
    invariants (reference axis beta label).2 = FoldedBindingFrame.parameters beta label := by
  have hh := invariants_plane (1 : Rotation) (Real.sin beta) label
  change invariants (action (1 : Rotation) (reference axis beta label).2) = _ at hh
  rwa [invariant_action] at hh

theorem test_reference {dim : ℕ} (center : PhysicalCenter) (axis : Vec dim) (unit : ‖axis‖ = 1) (test : Vec 4) (beta label : ℝ) :
    testFunction (ray center) axis test (reference axis beta label) = ⟪test,sectionRay center beta label⟫_ℝ := by
  rw [← test_ambient _ (1 : Rotation), reference_move]
  change ⟪placed 1 axis test, rawPosition dim center _⟫_ℝ = _
  rw [raw_position_sample center _ _ unit, placed_inner _ _ unit]

def diagonalMap : ℝ × ℝ →L[ℝ] Vec 5 := LinearMap.toContinuousLinearMap {
  toFun := fun pair => diagonal pair.1 pair.2
  map_add' := by intro first second; ext index; fin_cases index <;> simp [diagonal]
  map_smul' := by intro scalar pair; ext index; fin_cases index <;> simp [diagonal] }

theorem reference_derivative {dim : ℕ} (axis : Vec dim) {beta label : ℝ → ℝ} {bv lv time : ℝ}
    (db : HasDerivAt beta bv time) (dl : HasDerivAt label lv time) :
    HasDerivAt (fun val => reference axis (beta val) (label val)) (velocity axis (beta time) (label time) bv lv) time := by
  have hx := db.sin.mul dl.cos
  have hy := db.sin.mul dl.sin
  have dx : HasDerivAt (fun val => Real.sin (beta val) * Real.cos (label val))
      (Real.cos (beta time)*Real.cos (label time)*bv-Real.sin (beta time)*Real.sin (label time)*lv) time := by
    apply hx.congr_deriv; ring
  have dy : HasDerivAt (fun val => Real.sin (beta val) * Real.sin (label val))
      (Real.cos (beta time)*Real.sin (label time)*bv+Real.sin (beta time)*Real.cos (label time)*lv) time := by
    apply hy.congr_deriv; ring
  exact (db.cos.smul_const axis).prodMk (diagonalMap.hasFDerivAt.comp_hasDerivAt time (dx.prodMk dy))

theorem section_derivative_zero {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (axis : Vec dim) (unit : ‖axis‖ = 1) (beta label bv lv : ℝ) :
    fderiv ℝ (testFunction (ray center) axis (sectionNormal center beta label)) (reference axis beta label)
      (velocity axis beta label bv lv) = 0 := by
  let b (val : ℝ) := beta + val*bv
  let l (val : ℝ) := label + val*lv
  let test := sectionNormal center beta label
  have db : HasDerivAt b bv 0 := by simpa [b] using ((hasDerivAt_id (0:ℝ)).mul_const bv).const_add beta
  have dl : HasDerivAt l lv 0 := by simpa [l] using ((hasDerivAt_id (0:ℝ)).mul_const lv).const_add label
  have sm := (parameter_smooth bounds beta label).1
  rw [← reference_invariants axis] at sm
  have htest := (test_smooth (axis := axis) (test := test) (pos := reference axis beta label) sm).differentiableAt (by simp)
  have dref := reference_derivative axis (beta := b) (label := l) db dl
  have atStart : DifferentiableAt ℝ (testFunction (ray center) axis test) (reference axis (b 0) (l 0)) := by
    simpa [b,l] using htest
  have left := atStart.hasFDerivAt.comp_hasDerivAt 0 dref
  obtain ⟨vel, deriv, orth⟩ := ray_velocity (center := center) (beta := b) (label := l) (valid_sample bounds _) db dl
  have right := (hasDerivAt_const (0 : ℝ) test).inner ℝ deriv
  have zero : ⟪test,vel⟫_ℝ = 0 := by simpa [b,l,test] using orth
  simp only [inner_zero_left, add_zero, zero] at right
  have eq : testFunction (ray center) axis test ∘ (fun val => reference axis (b val) (l val)) =
      fun val => ⟪test,sectionRay center (b val) (l val)⟫_ℝ := funext fun _ => test_reference _ _ unit _ _ _
  rw [eq] at left
  simpa [b,l,test] using left.unique right

theorem velocities_span {radius axial cosine sine vx vy vz : ℝ} (nonzero : radius ≠ 0)
    (circle : radius^2 + axial^2 = 1) (angle : sine^2 + cosine^2 = 1)
    (tangent : axial*vz + (radius*cosine*vx + radius*sine*vy) = 0) :
    ∃ bv lv, -radius*bv = vz ∧ axial*cosine*bv - radius*sine*lv = vx ∧ axial*sine*bv + radius*cosine*lv = vy := by
  let along := cosine*vx + sine*vy
  let across := cosine*vy - sine*vx
  let bv := axial*along - radius*vz
  have hz : -radius*bv = vz := by unfold bv along; linear_combination vz*circle - axial*tangent
  have hrad : axial*bv = along := by unfold bv along; linear_combination (cosine*vx+sine*vy)*circle - radius*tangent
  have hang : radius * (across / radius) = across := by field_simp
  refine ⟨bv,across/radius,hz,?_,?_⟩
  · calc _ = cosine*(axial*bv) - sine*(radius*(across/radius)) := by ring
         _ = vx := by rw [hrad, hang]; unfold along across; linear_combination vx*angle
  · calc _ = sine*(axial*bv) + cosine*(radius*(across/radius)) := by ring
         _ = vy := by rw [hrad, hang]; unfold along across; linear_combination vy*angle

theorem binding_test {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center) (axis : Vec dim)
    (beta label : ℝ) (binding : Real.sin beta = 0) (vel : Vec dim × Vec 5) :
    fderiv ℝ (testFunction (ray center) axis (sectionNormal center beta label)) (reference axis beta label) vel = 0 := by
  let pos := reference axis beta label
  let test := sectionNormal center beta label
  have hz : pos.2 = 0 := by ext index; fin_cases index <;> simp [pos, reference, diagonal, binding]
  have tests : test 0 = 0 ∧ test 1 = 0 ∧ test 2 = 0 := by
    simp [test, sectionNormal, baseNormal, FoldedSlice.normalVec, rotateSection, binding]
  let scalar (pair : ℝ × ℝ) := test 3 * ray center pair 3
  have eq : testFunction (ray center) axis test = scalar ∘ fun pair : Vec dim × Vec 5 => invariants pair.2 := by
    funext pair
    simp [testFunction, scalar, diagonal_inner, tests.1, tests.2.1, tests.2.2]
  have sm := (parameter_smooth bounds beta label).1
  rw [← reference_invariants axis] at sm
  have hs : DifferentiableAt ℝ scalar (invariants pos.2) := (differentiableAt_const _).mul
    (((contDiffAt_piLp 2).mp sm 3).differentiableAt (by simp))
  have dinv : HasFDerivAt (fun pair : Vec dim × Vec 5 => invariants pair.2) (0 : (Vec dim × Vec 5) →L[ℝ] ℝ × ℝ) pos := by
    have hh : HasFDerivAt invariants 0 pos.2 := hz ▸ invariants_derivative
    convert hh.comp pos (ContinuousLinearMap.snd ℝ (Vec dim) (Vec 5)).hasFDerivAt using 1 <;> rfl
  change fderiv ℝ (testFunction (ray center) axis test) pos vel = 0
  rw [eq, (hs.hasFDerivAt.comp pos dinv).fderiv]; simp

theorem test_tangent_zero {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (beta label : ℝ) (vel : Vec dim × Vec 5)
    (orth : ⟪PhysicalSignedTube.sourceSample rotation axis beta label, sourceMove dim rotation vel⟫_ℝ = 0) :
    fderiv ℝ (testFunction (ray center) axis (sectionNormal center beta label)) (reference axis beta label) vel = 0 := by
  by_cases binding : Real.sin beta = 0
  · exact binding_test bounds axis beta label binding vel
  rw [source_inner, source_blocks, sourceMove_blocks, real_inner_smul_left, (action rotation).inner_map_map, diagonal_inner] at orth
  obtain ⟨bv,lv,hz,hx,hy⟩ := velocities_span binding (Real.sin_sq_add_cos_sq beta) (Real.sin_sq_add_cos_sq label) orth
  have hs := (parameter_smooth bounds beta label).1
  rw [← reference_invariants axis] at hs
  have reduces := read_derivative (ray center) axis unit (sectionNormal center beta label) (Real.cos beta)
    (Real.sin beta * Real.cos label) (Real.sin beta * Real.sin label) vel hs
  change fderiv ℝ _ (reference axis beta label) vel = _ at reduces
  rw [reduces]
  have eq : velocity axis beta label bv lv = (⟪axis,vel.1⟫_ℝ • axis,diagonal (vel.2 0) (vel.2 1)) := by
    rw [velocity,hz,hx,hy]
  rw [← eq]
  exact section_derivative_zero bounds axis unit beta label bv lv

theorem raw_perpendicular {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (rotation : Rotation) (axis : Vec dim) (unit : ‖axis‖ = 1) (beta label : ℝ) (vel : Vec (dim+5))
    (orth : ⟪PhysicalSignedTube.sourceSample rotation axis beta label,vel⟫_ℝ = 0) :
    let pos := PhysicalSignedTube.sourceSample rotation axis beta label
    ⟪rawNormal dim center pos, fderiv ℝ (rawPosition dim center) pos vel⟫_ℝ = 0 := by
  obtain ⟨vec,rfl⟩ := sourceMove_surjective rotation vel
  let pos := reference axis beta label
  let test := sectionNormal center beta label
  let atSource := sourceMove dim rotation pos
  have he : atSource = PhysicalSignedTube.sourceSample rotation axis beta label := reference_move ..
  have hp := (raw_smooth bounds rotation axis beta label).1.differentiableAt (by simp)
  rw [← he] at hp
  have dpos := hp.hasFDerivAt.comp pos (sourceMove dim rotation).hasFDerivAt
  have tested := (innerSL ℝ (placed rotation axis test)).hasFDerivAt.comp pos dpos
  have eq : ((innerSL ℝ (placed rotation axis test)) ∘ rawPosition dim center ∘ sourceMove dim rotation) =
      testFunction (ray center) axis test := funext fun _ => test_ambient ..
  have deq := tested.fderiv
  change fderiv ℝ ((innerSL ℝ (placed rotation axis test)) ∘ rawPosition dim center ∘ sourceMove dim rotation) pos = _ at deq
  rw [eq] at deq
  have hz := test_tangent_zero bounds rotation axis unit beta label vec orth
  change fderiv ℝ (testFunction (ray center) axis test) pos vec = 0 at hz
  rw [deq] at hz
  dsimp only
  rw [raw_normal_sample bounds _ _ unit, ← he]
  exact hz

end Cartan.PhysicalFoldedTangentPairing
