import Cartan.Spec.folded_slab_fitted_force_margin
import Cartan.Lib.FoldedFittedForceSampling
import Cartan.Lib.FoldedForceRealCertificate
import Cartan.Lib.FoldedForceNormalizedLink

noncomputable section

namespace Cartan.Proof

open Set Folded FoldedFittedForceSampling FoldedForceRayAlgebra

theorem folded_slab_fitted_force_margin : Cartan.Spec.folded_slab_fitted_force_margin := by
  intro moving dim large param force tube cyl
  have hd : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
  have pos : 0 < param := div_pos (by norm_num) (sub_pos.mpr hd)
  have dimEq : (dim-1 : ℕ) * param = 3 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dim), Nat.cast_one]
    change ((dim : ℝ)-1) * (3 / ((dim : ℝ)-1)) = 3
    field_simp [(sub_pos.mpr hd).ne']
  apply margin_of_comparison moving dim param force tube cyl
  intro time _ label hlabel
  let beta := sourceBeta moving param time label
  let compact := compactPoint moving param
  let physical := dilatedSection param compact
  let radial := Real.sin beta ^ 2
  let angular := Real.sin (3*label) ^ 2
  let speed := √(1+(measureSlice (angularSlice moving param) param time label).speed^2)
  have fitted : roundSection moving (fittedRows moving param) = compact :=
    funext fun first => funext fun second => FittedSquareLevels.fitted_compact moving param first second
  have hb : beta ∈ Ioo (0 : ℝ) (Real.pi/2) := source_interior tube time label
  have hs := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,Real.pi_pos])
  have hu : ‖compact beta label‖ = 1 := by
    rw [← fitted]
    exact FoldedMeridianUndilation.roundSection_unit _ _ tube ⟨by linarith [hlabel.1,Real.pi_pos], hlabel.2.le⟩
  have reg := (compact_regular (label := label) tube hb).of_le (show (2 : WithTop ℕ∞) ≤ 4 by decide)
  have trace := FoldedForceNormalizedLink.converted_trace dim compact beta label pos dimEq hu reg hs
  unfold FoldedSlabTraceCoordinates.weightedCenter
  rw [fitted_beta, FoldedFittedCenterHessian.fitted_slice, fitted]
  change |speed * √(1 - physical beta label 2^2) * (physicalGeometry dim physical beta label).trace| ≤
    |conversion moving param false ![time,label,0,0,0,0] * (√(radial*angular) * strippedTrace moving param radial angular)|
  rcases trace with zero | ⟨hmass, transport⟩
  · rw [show (physicalGeometry dim physical beta label).trace = 0 from zero, mul_zero, abs_zero]
    exact abs_nonneg _
  · have coords := square_coords hb hlabel
    have axial : compactPoint moving param beta label 2 ≠ 0 := by
      rw [FoldedSlice.compactPoint_axial moving param beta label hs.le]
      exact (mul_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1,Real.pi_pos], hb.2⟩)
        (tube.radial label (Ioo_subset_Icc_self hlabel) radial (Ioo_subset_Icc_self coords.1)).2.1).ne'
    have cert := FoldedForceRealCertificate.certificate_eq ⟨hb,hlabel⟩ reg axial (compact_gaps tube hlabel) hmass
    change √(radial*angular) * strippedTrace moving param radial angular = _ at cert
    rw [cert, mul_assoc, show √(1 - physical beta label 2^2) * (physicalGeometry dim physical beta label).trace = _ from transport]
    apply le_of_eq
    apply congrArg abs
    exact (mul_assoc speed _ _).symm

end Cartan.Proof
