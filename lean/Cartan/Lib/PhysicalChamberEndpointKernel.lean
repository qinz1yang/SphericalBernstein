import Cartan.Lib.PhysicalSignedChamberIndex
import Cartan.Lib.StrictFormBracketKernel

noncomputable section

open MeasureTheory

namespace Cartan.PhysicalChamberEndpointKernel

open PhysicalChamberForms PhysicalTrialQuadrature PhysicalDistanceHomotopy PhysicalSignedChamberIndex
open PhysicalDistanceMassForms (signedHeights)

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {normal : Vec (dim + 6) → Vec (dim + 6)}
  (tube : PhysicalSignedTube.SignedTube dim center normal) (bounds : ChamberBounds dim center)

include tube bounds in
theorem energy_shift (dim_ge : 2 ≤ dim) (scale : ℝ) (nonzero : 1 + scale ≠ 0) (field : Fields dim center) :
    (1 + scale) * value dim center ((1 - scale) / (1 + scale)) 0 field =
      value dim center 1 0 field + scale * value dim center (-1) 0 field := by
  obtain ⟨approx⟩ := field_approximation tube dim_ge field
  let density := fun alpha => pair dim center alpha 0 field.val field.val
  have hi (alpha : ℝ) : Integrable (density alpha) rectangle :=
    (PhysicalChamberCoreDensity.mixed_convergence dim_ge bounds alpha 0 approx approx).2.1
  change (1 + scale) * ∫ point, density ((1 - scale) / (1 + scale)) point ∂rectangle =
    (∫ point, density 1 point ∂rectangle) + scale * ∫ point, density (-1) point ∂rectangle
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hi 1) ((hi (-1)).const_mul scale)]
  apply integral_congr_ae
  filter_upwards [] with point
  dsimp only [density, pair]
  field_simp [nonzero]; ring

include tube bounds in
theorem trivialKernel_of_endpoint_estimate (dim_ge : 2 ≤ dim) {height : Height dim} {count : ℕ}
    (cap : Spectral.IndexAtMost (form dim center (65 / 63) 0) count)
    (trial : Spectral.HasNegativePlane (form dim center (63 / 65) 0) count)
    (realized : ∀ test : tests, test.val ∈ Fields dim center)
    (hessian : LinearMap.BilinForm ℝ (Fields dim center)) (symmetric : hessian.IsSymm)
    (derivative : ∀ direction test : signedHeights dim center, HasDerivAt
      (fun step : ℝ => firstArea dim center (height + step • direction.val) test.val)
      (calibration dim * hessian (restrict dim center direction) (restrict dim center test)) 0)
    (error : ∀ field : Fields dim center, field ≠ 0 →
      |hessian field field - value dim center 1 0 field| < value dim center (-1) 0 field / 64) :
    TrivialKernel dim center height := by
  let lower := fun field => (63 / 64 : ℝ) * value dim center (65 / 63) 0 field
  let upper := fun field => (65 / 64 : ℝ) * value dim center (63 / 65) 0 field
  have lowerCap : Spectral.IndexAtMost lower count := by
    rintro ⟨plane, finite, rank, neg⟩
    apply index_cap tube bounds dim_ge _ _ cap
    refine ⟨plane, finite, rank, fun field member hne => ?_⟩
    exact neg_of_mul_neg_right (neg field member hne) (by norm_num : (0 : ℝ) ≤ 63 / 64)
  have upperPlane : Spectral.HasNegativePlane upper count := by
    obtain ⟨plane, finite, rank, neg⟩ := lower_plane tube bounds dim_ge _ _ realized trial
    exact ⟨plane, finite, rank, fun field member hne => mul_neg_of_pos_of_neg (by norm_num : (0 : ℝ) < 65 / 64)
      (neg field member hne)⟩
  intro direction signed kernel
  let sectionDir : signedHeights dim center := ⟨direction, signed⟩
  apply center_zero_of_restrict_zero tube sectionDir
  apply StrictFormBracketKernel.eq_zero_of_strict_bracket hessian symmetric lowerCap upperPlane
  · intro field hne
    have eq := energy_shift tube bounds dim_ge (-(1 / 64)) (by norm_num) field
    norm_num at eq
    dsimp only [lower]
    linarith only [eq, (abs_lt.mp (error field hne)).1]
  · intro field hne
    have eq := energy_shift tube bounds dim_ge (1 / 64) (by norm_num) field
    norm_num at eq
    dsimp only [upper]
    linarith only [eq, (abs_lt.mp (error field hne)).2]
  · intro field
    obtain ⟨test, equal⟩ := field.property
    have eq : restrict dim center test = field := Subtype.ext equal
    rw [← eq]
    have zero := (derivative sectionDir test).unique (kernel test.val test.property)
    have positive : 0 < calibration dim := by unfold calibration; split <;> positivity
    exact (mul_eq_zero.mp zero).resolve_left positive.ne'

end Cartan.PhysicalChamberEndpointKernel
