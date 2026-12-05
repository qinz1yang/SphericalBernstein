import Cartan.Lib.PhysicalInvariantAngle
import Cartan.Lib.PhysicalGraphSampling
import Cartan.Lib.FoldedBindingAmbient

noncomputable section

open Set Manifold
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Cartan.PhysicalGraphHeight

open PhysicalSignedTube PhysicalGraphSampling FoldedGraphPresentation FoldedBindingMatrix

def site {dim : ℕ} (point : Vec (dim+5)) : ℝ × ℝ :=
  invariants (FoldedBindingAmbient.sourceCoords dim point).2

theorem site_smooth (dim : ℕ) : ContDiff ℝ ∞ (@site dim) :=
  invariants_smooth.comp (contDiff_snd.comp (FoldedBindingAmbient.sourceCoords dim).contDiff)

theorem site_sample {dim : ℕ} (rotation : Rotation) (axis : Vec dim) (beta label : ℝ) :
    site (sourceSample rotation axis beta label) = (Real.sin beta ^ 2, Real.sin beta ^ 3 * Real.sin (3*label)) := by
  change invariants (((split dim 5) ((split dim 5).symm _)).snd) = _
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact invariants_plane rotation (Real.sin beta) label

def height {dim : ℕ} (center : PhysicalCenter) (point : Sphere (dim+4)) :=
  PhysicalInvariantAngle.angle center (site point.val)

theorem height_samples {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    {beta : ℝ} (hb : beta ∈ Icc 0 (Real.pi/2)) (label : ℝ) (rotation : Rotation) (axis : Vec dim)
    (point : Sphere (dim+4)) (equal : point.val = sourceSample rotation axis beta label) :
    height center point = physicalAngle center beta label := by
  rw [height, equal, site_sample, PhysicalInvariantAngle.angle_sample bounds hb]

theorem height_smooth {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center) :
    ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, ℝ) 12 (@height dim center) := by
  let : Fact (Module.finrank ℝ (Vec (dim+5)) = dim+4+1) := ⟨finrank_euclideanSpace_fin⟩
  intro point
  have inside : (site point.val).1 ∈ Icc 0 1 := by
    change ‖((split dim 5) point.val).snd‖^2 ∈ Icc (0 : ℝ) 1
    have squares := WithLp.prod_norm_sq_eq_of_L2 ((split dim 5) point.val)
    rw [(split dim 5).norm_map, mem_sphere_zero_iff_norm.mp point.property, one_pow] at squares
    exact ⟨sq_nonneg _, by linarith [sq_nonneg ((‖((split dim 5) point.val).fst‖))]⟩
  exact (PhysicalInvariantAngle.angle_regular bounds inside).contMDiffAt.comp point
    (((site_smooth dim).of_le (by norm_num : (12 : ℕ∞ω) ≤ ∞)).contMDiff.comp
      (contMDiff_coe_sphere (n := dim+4) (E := Vec (dim+5)))).contMDiffAt

private theorem sq_mem (arg : ℝ) : Real.sin arg ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by nlinarith only [Real.sin_sq_add_cos_sq arg, sq_nonneg (Real.cos arg)]⟩

def chamber : Set (ℝ × ℝ) := Ioo (0 : ℝ) (Real.pi/2) ×ˢ Ioo (0 : ℝ) (Real.pi/6)

theorem chamber_closure : closure chamber = Icc 0 (Real.pi/2) ×ˢ Icc 0 (Real.pi/6) := by
  rw [chamber, closure_prod_eq, closure_Ioo (by linarith [Real.pi_pos]), closure_Ioo (by linarith [Real.pi_pos])]

theorem angle_closed {dim : ℕ} {center : PhysicalCenter} (bounds : baseBounds dim center)
    (checked : physicalBounds dim center) {beta label : ℝ} (hb : beta ∈ Icc 0 (Real.pi/2))
    (hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6)) : |physicalAngle center beta label| ≤ 17/1000 := by
  let coords := fun pair : ℝ × ℝ => (Real.sin pair.1 ^ 2, Real.sin pair.1 ^ 3 * Real.sin (3*pair.2))
  let field := fun pair => |PhysicalInvariantAngle.angle center (coords pair)|
  have contin : Continuous field := by
    apply Continuous.abs
    rw [continuous_iff_continuousAt]
    intro pair
    exact (PhysicalInvariantAngle.angle_regular bounds (site := coords pair) (sq_mem pair.1)).continuousAt.comp
      (show ContinuousAt coords pair by dsimp [coords]; fun_prop)
  have extendsBound : ∀ pair ∈ chamber, field pair ≤ 17/1000 := by
    rintro ⟨arg, ang⟩ ⟨ha, hz⟩
    change |PhysicalInvariantAngle.angle center (_, _)| ≤ _
    rw [PhysicalInvariantAngle.angle_sample bounds ⟨ha.1.le, ha.2.le⟩]
    exact angle_bound_interior checked ⟨ha, hz⟩
  have atAbs : (beta, |label|) ∈ closure chamber := by
    rw [chamber_closure]
    exact ⟨hb, abs_nonneg _, abs_le.mpr hl⟩
  have result := le_on_closure extendsBound contin.continuousOn continuousOn_const atAbs
  change |PhysicalInvariantAngle.angle center (_, _)| ≤ _ at result
  rw [PhysicalInvariantAngle.angle_sample bounds hb] at result
  rcases le_total 0 label with pos | neg
  · simpa only [abs_of_nonneg pos] using result
  · simpa only [abs_of_nonpos neg, angle_neg, abs_neg] using result

theorem height_bound {dim : ℕ} (positive : 0 < dim) {center : PhysicalCenter} (bounds : baseBounds dim center)
    (checked : physicalBounds dim center) (point : Sphere (dim+4)) : |height center point| ≤ 17/1000 := by
  obtain ⟨rep, member⟩ := exists_presentation positive point
  rw [height_samples bounds rep.beta_mem rep.label rep.rotation rep.axis point ((presents_iff_sample rep point).mp member)]
  exact angle_closed bounds checked rep.beta_mem rep.label_mem

end Cartan.PhysicalGraphHeight
