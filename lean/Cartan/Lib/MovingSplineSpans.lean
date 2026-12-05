import Cartan.Defs

noncomputable section

open Filter Set
open scoped ContDiff Topology Real

namespace Cartan.MovingSplineSpans

def knots : Set ℝ := insert 1 (range fun index : Fin 513 =>
  (1 - Real.cos ((index.val : ℝ) * π / 512)) / 2)

theorem knot_mem (index : ℕ) : clampedKnot 512 index ∈ knots := by
  apply Or.inr
  exact ⟨⟨min 512 (index-13), by omega⟩, rfl⟩

def badRadials : Set ℝ := (fun knot => knot * splineScale / (1 - (1 - splineScale) * knot)) '' knots

theorem finite_bad : badRadials.Finite := ((finite_range _).insert 1).image _

def chamber : Set (ℝ × ℝ) := (Ioo 0 1 \ badRadials) ×ˢ Ioo 0 1

theorem chamber_open : IsOpen chamber := (isOpen_Ioo.sdiff finite_bad.isClosed).prod isOpen_Ioo

theorem stretch_pos {scale radial : ℝ} (scale_pos : 0 < scale) (hr : radial ∈ Ioo 0 1) :
    0 < stretch scale radial := by
  unfold stretch
  nlinarith [mul_pos scale_pos (sub_pos.mpr hr.2), hr.1]

theorem native_regular {radial : ℝ} (hr : radial ∈ Ioo 0 1) (regular : radial ∉ badRadials) :
    native splineScale radial ∉ knots := by
  intro hk
  apply regular
  refine ⟨_, hk, ?_⟩
  have hp : 0 < splineScale := by norm_num [splineScale]
  have hs := (stretch_pos hp hr).ne'
  unfold native
  have eqn : 1 - (1 - splineScale) * (radial / stretch splineScale radial) =
      splineScale / stretch splineScale radial := by field_simp; unfold stretch; ring
  dsimp only
  rw [eqn]
  field_simp

theorem spline_smooth {value : ℝ} (regular : value ∉ knots) (degree index : ℕ) :
    ContDiffAt ℝ ∞ (splinePiece 512 degree index) value := by
  induction degree generalizing index with
  | zero =>
    have ne (idx : ℕ) : value ≠ clampedKnot 512 idx := fun eqn => regular (eqn ▸ knot_mem idx)
    by_cases low : clampedKnot 512 index < value
    · by_cases high : value < clampedKnot 512 (index + 1)
      · apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds low, gt_mem_nhds high] with pos hl hh
        simp [splinePiece, hl.le, hh]
      · have gt := lt_of_le_of_ne (le_of_not_gt high) (ne _).symm
        apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        filter_upwards [lt_mem_nhds gt] with pos hh
        simp [splinePiece, hh.not_gt]
    · have lt := lt_of_le_of_ne (le_of_not_gt low) (ne _)
      apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds lt] with pos hh
      simp [splinePiece, hh.not_ge]
  | succ degree ih =>
    change ContDiffAt ℝ ∞ (fun val => _ * splinePiece 512 degree index val +
      _ * splinePiece 512 degree (index+1) val) value
    exact ((by fun_prop : ContDiffAt ℝ ∞ (fun val : ℝ =>
        (val - clampedKnot 512 index) / (clampedKnot 512 (index+degree+1) - clampedKnot 512 index)) value).mul
      (ih index)).add ((by fun_prop : ContDiffAt ℝ ∞ (fun val : ℝ =>
        (clampedKnot 512 (index+degree+2) - val) / (clampedKnot 512 (index+degree+2) - clampedKnot 512 (index+1))) value).mul
      (ih (index+1)))

theorem basis_smooth {value : ℝ} (regular : value ∉ knots) (index : Fin 525) :
    ContDiffAt ℝ ∞ (basisSpline (spans := 512) index) value := by
  have ne : value ≠ 1 := fun h => regular (h ▸ Or.inl rfl)
  apply (spline_smooth regular 13 index).congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ne] with pos hp
  simp [basisSpline, hp]

theorem control_entire (profile : Profile) (band : Fin 96) (index : Fin 525) :
    Differentiable ℂ (fitControl profile band index) := by
  unfold fitControl
  split <;> fun_prop

theorem control_smooth (profile : Profile) (band : Fin 96) (index : Fin 525) :
    ContDiff ℝ ∞ (fitControl profile band index) := by
  unfold fitControl
  split <;> fun_prop

theorem cheb_smooth (order : ℕ) : ContDiff ℝ ∞ (cheb order) :=
  (Polynomial.Chebyshev.T ℝ (order : ℤ)).contDiff_aeval ∞

theorem legendre_smooth (order : ℕ) : ContDiff ℝ ∞ (legendre order) := by
  unfold legendre
  simp_rw [← Polynomial.eval_map]
  exact (((Polynomial.shiftedLegendre order).map (Int.castRingHom ℝ)).contDiff_aeval ∞).comp (by fun_prop)

theorem native_smooth {scale radial : ℝ} (hp : 0 < scale) (hr : radial ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (native scale) radial :=
  contDiffAt_id.div (by unfold stretch; fun_prop) (stretch_pos hp hr).ne'

theorem row_smooth {scale radial : ℝ} (hp : 0 < scale) (hr : radial ∈ Ioo 0 1) (coeff : List ℚ) :
    ContDiffAt ℝ ∞ (radialRowAt scale coeff) radial := by
  have hnat := native_smooth hp hr
  have hcheb := cheb_smooth
  unfold radialRowAt
  fun_prop

theorem turn_smooth {first second : ℝ} (hfirst : 0 < first) (hsecond : 0 < second)
    (base : FoldedBase) (pos : ℝ × ℝ) (hr : pos.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (fun pair : ℝ × ℝ => turnField first second base pair.1 pair.2) pos := by
  have hnat := native_smooth hsecond hr
  have hrow := row_smooth hfirst hr
  have hcheb := cheb_smooth
  unfold turnField
  fun_prop

theorem seed_smooth (seed : Seed) (pos : ℝ × ℝ) (hr : pos.1 ∈ Ioo 0 1) :
    ContDiffAt ℝ ∞ (fun pair : ℝ × ℝ => seedAngle firstScale secondScale seed pair.1 pair.2) pos := by
  have ht : 0 < secondScale := by norm_num [secondScale]
  have hnat := native_smooth ht hr
  have hn : 0 < native secondScale pos.1 := div_pos hr.1 (stretch_pos ht hr)
  have hrow := row_smooth (by norm_num [firstScale] : 0 < firstScale) hr
  have hcheb := cheb_smooth
  unfold seedAngle
  fun_prop (disch := positivity)

end Cartan.MovingSplineSpans
