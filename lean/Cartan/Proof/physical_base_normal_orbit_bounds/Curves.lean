import Cartan.Spec.physical_base_normal_orbit_bounds
import Cartan.Lib.FoldedBindingAmbient

noncomputable section

open Set Metric Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Cartan.PhysicalNormalOrbitCurves

open PhysicalChamberOrbitChords PhysicalTubeTransfer FoldedBindingAmbient

def matrixCoords (rotation : Rotation) (coord : Vec 4) : Vec 5 :=
  frame.symm (block rotation coord)

private theorem placed_coords {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (coord : Vec 4) :
    placed rotation axis coord = (targetCoords dim).symm
      (coord 2 • axis, matrixCoords rotation coord, coord 3) := by
  rw [placed_blocks]
  change (coordinates dim).symm _ = (coordinates dim).symm
    (WithLp.toLp 2 (_, WithLp.toLp 2 (frame (frame.symm _), _)))
  rw [frame.apply_symm_apply]
  rfl

private instance dimensionFact (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) :=
  ⟨by simp⟩

private theorem shape_on_curve {dim : ℕ} {center : PhysicalCenter} {base : Parametrization dim}
    {normal : AmbientField dim} (geometry : BaseFrame dim center base normal)
    (curve : ℝ → Sphere (dim + 4))
    (smooth : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 (dim + 4)) curve 0)
    {pointSpeed normalSpeed : Vec (dim + 6)}
    (pointDeriv : HasDerivAt (fun time => (base (curve time)).val) pointSpeed 0)
    (normalDeriv : HasDerivAt (fun time => normal (base (curve time)).val) normalSpeed 0) :
    ‖normalSpeed‖ ≤ 48 * ‖pointSpeed‖ := by
  let point := fun foot : Sphere (dim + 4) => (base foot).val
  let field := fun foot : Sphere (dim + 4) => normal (base foot).val
  have pointSmooth : MDifferentiableAt (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) point (curve 0) :=
    ((contMDiff_coe_sphere (n := dim + 5) (m := ∞)).comp geometry.embedded.contMDiff).mdifferentiableAt (by simp)
  have fieldSmooth := geometry.smoothNormal.mdifferentiableAt (x := curve 0) (by simp)
  have velocity (map : Sphere (dim + 4) → Vec (dim + 6))
      (diff : MDifferentiableAt (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) map (curve 0))
      {speed : Vec (dim + 6)} (along : HasDerivAt (map ∘ curve) speed 0) :
      mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) map (curve 0)
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 (dim + 4)) curve 0 1) = speed := by
    rw [← mfderiv_comp_apply (x := (0 : ℝ)) diff smooth, mfderiv_eq_fderiv]
    change fderiv ℝ (map ∘ curve) 0 1 = speed
    exact along.deriv
  have bound := geometry.curvature (curve 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 (dim + 4)) curve 0 1)
  let length (vector : Vec (dim + 6)) := ‖vector‖
  change length (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) field (curve 0) _) ≤
    48 * length (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) point (curve 0) _) at bound
  rwa [velocity field fieldSmooth normalDeriv, velocity point pointSmooth pointDeriv] at bound

theorem curve_bound {dim : ℕ} {center : PhysicalCenter} {base : Parametrization dim}
    {normal : AmbientField dim} (geometry : BaseFrame dim center base normal)
    {site : ℝ × ℝ} (inside : site ∈ box) (rot : ℝ → Rotation) (axis : ℝ → Vec dim)
    (unit : ∀ time, ‖axis time‖ = 1) (axisSmooth : ContDiff ℝ 1 axis)
    (axisSpeed : Vec dim) (axisDeriv : HasDerivAt axis axisSpeed 0)
    (matrixSmooth : ∀ coord, ContDiff ℝ 1 (fun time => matrixCoords (rot time) coord))
    (matrixSpeed : Vec 4 → Vec 5)
    (matrixDeriv : ∀ coord, HasDerivAt (fun time => matrixCoords (rot time) coord) (matrixSpeed coord) 0) :
    let pair := physicalFrame center site.1 site.2
    let speed := fun coord : Vec 4 => (targetCoords dim).symm (coord 2 • axisSpeed, matrixSpeed coord, 0)
    ‖speed pair.2‖ ≤ 48 * ‖speed pair.1‖ := by
  let curve := fun time : ℝ => source (rot time) (axis time) (reference site)
  have member (time : ℝ) : curve time ∈ sphere (0 : Vec (dim + 5)) 1 :=
    mem_sphere_zero_iff_norm.mpr (source_norm _ (unit time) _)
  let foot : ℝ → Sphere (dim + 4) := fun time => ⟨curve time, member time⟩
  have curveSmooth : ContDiff ℝ 1 curve :=
    (sourceCoords dim).symm.contDiff.comp <|
      (axisSmooth.const_smul ((reference site) 2)).prodMk (matrixSmooth (reference site))
  have footSmooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 (dim + 4)) 1 foot :=
    curveSmooth.contMDiff.codRestrict_sphere member
  have placedDeriv (coord : Vec 4) : HasDerivAt (fun time => placed (rot time) (axis time) coord)
      ((targetCoords dim).symm (coord 2 • axisSpeed, matrixSpeed coord, 0)) 0 := by
    simp_rw [placed_coords]
    exact (targetCoords dim).symm.hasFDerivAt.comp_hasDerivAt 0 <|
      (axisDeriv.const_smul (coord 2)).prodMk ((matrixDeriv coord).prodMk (hasDerivAt_const 0 (coord 3)))
  let pair := physicalFrame center site.1 site.2
  have pointEq (time : ℝ) : (base (foot time)).val = placed (rot time) (axis time) pair.1 :=
    geometry.pointSamples _ inside.1 _ inside.2 _ _ (unit time) _ rfl
  have fieldEq (time : ℝ) : normal (base (foot time)).val = placed (rot time) (axis time) pair.2 :=
    geometry.normalSamples _ inside.1 _ inside.2 _ _ (unit time) _ rfl
  apply shape_on_curve geometry foot (footSmooth.mdifferentiableAt one_ne_zero)
  · simp_rw [pointEq]; exact placedDeriv _
  · simp_rw [fieldEq]; exact placedDeriv _

theorem cancel_speed {dim : ℕ} (axis : Vec dim) (matrix : Vec 5)
    (nonzero : (axis, matrix, (0 : ℝ)) ≠ 0) {left right : ℝ}
    (bound : ‖(targetCoords dim).symm (left • axis, left • matrix, 0)‖ ≤
      48 * ‖(targetCoords dim).symm (right • axis, right • matrix, 0)‖) : |left| ≤ 48 * |right| := by
  let speed := (targetCoords dim).symm (axis, matrix, 0)
  have factor (coeff : ℝ) : (targetCoords dim).symm (coeff • axis, coeff • matrix, 0) = coeff • speed := by
    rw [← map_smul]; simp [Prod.smul_mk]
  have positive : 0 < ‖speed‖ := norm_pos_iff.mpr (fun vanish => nonzero ((targetCoords dim).symm.injective
    (vanish.trans (map_zero _).symm)))
  simpa only [factor, norm_smul, Real.norm_eq_abs, ← mul_assoc, mul_le_mul_iff_left₀ positive,
    mul_le_mul_iff_right₀ positive] using bound

end Cartan.PhysicalNormalOrbitCurves
