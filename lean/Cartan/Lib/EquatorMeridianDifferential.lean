import Cartan.Lib.EquatorMeridianNormalCalculus
import Cartan.Lib.EquatorMeridianSectionCalculus

noncomputable section

open Set Filter Topology NormedSpace

namespace Cartan.EquatorMeridianDifferential

open Round Polar Polar.Latitude EquatorChamber EquatorMeridianNormalCalculus EquatorMeridianSectionCalculus

variable {dim : ℕ} {speed : Vec (dim + 6) → ℝ}

theorem kill_radial (hs : SignedEquatorTest dim speed) {point : Vec (dim + 6)}
    (hp : point ∈ inSpace (equator dim)) : fderiv ℝ (normalExtension dim speed) point point = 0 := by
  have hline : HasDerivAt (fun t : ℝ => t • point) point 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const point
  have hc : (normalExtension dim speed ∘ (fun t : ℝ => t • point)) =ᶠ[𝓝 1] fun _ => speed point := by
    filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with time ht
    change normalExtension dim speed (time • point) = _
    rw [normalExtension_lift, show front (time • point) = time • front point from rfl,
      normalize_smul_of_pos ht, normalize_eq_self_of_norm_eq_one (norm_front hp), lift_front hp]
  have hd := (extDifferentiable hs hp).hasFDerivAt.comp_hasDerivAt_of_eq 1 hline (one_smul ℝ point).symm
  exact hd.deriv.symm.trans (hc.deriv_eq.trans (deriv_const _ _))

theorem kill_last (hs : SignedEquatorTest dim speed) {point : Vec (dim + 6)}
    (hp : point ∈ inSpace (equator dim)) :
    fderiv ℝ (normalExtension dim speed) point (axis (Fin.last (dim + 5))) = 0 := by
  let lastAxis : Vec (dim + 6) := axis (Fin.last (dim + 5))
  have hline : HasDerivAt (fun t : ℝ => point + t • lastAxis) lastAxis 0 := by
    simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) point).add ((hasDerivAt_id (0 : ℝ)).smul_const lastAxis)
  have hc : (normalExtension dim speed ∘ (fun t : ℝ => point + t • lastAxis)) = fun _ => speed point := by
    funext time
    change normalExtension dim speed (point + time • lastAxis) = _
    have he : front (point + time • lastAxis) = front point := by
      ext pos
      simp [front, lastAxis, axis]
    rw [normalExtension_lift, he, normalize_eq_self_of_norm_eq_one (norm_front hp), lift_front hp]
  have hd := (extDifferentiable hs hp).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  rw [hc] at hd
  exact hd.deriv.symm.trans (deriv_const _ _)

variable [NeZero dim]

theorem profile_beta (hs : SignedEquatorTest dim speed) (beta angle : ℝ) :
    derivAxis 0 (profile dim speed) beta angle =
      fderiv ℝ (normalExtension dim speed) (meridianPoint dim beta angle)
        (sectionCombination dim (-Real.sin beta) (Real.cos beta * Real.cos angle)
          (Real.cos beta * Real.sin angle)) := by
  have hd := (extDifferentiable hs (meridianPoint_mem dim beta angle)).hasFDerivAt.comp_hasDerivAt
    beta (radialTangent dim beta angle)
  have he : normalExtension dim speed ∘ (fun t => meridianPoint dim t angle) = fun t => profile dim speed t angle :=
    funext (fun t => normalExtension_base speed (meridianPoint_mem dim t angle))
  rw [he] at hd
  exact hd.deriv

theorem profile_angle (hs : SignedEquatorTest dim speed) (beta angle : ℝ) :
    derivAxis 1 (profile dim speed) beta angle =
      fderiv ℝ (normalExtension dim speed) (meridianPoint dim beta angle)
        (sectionCombination dim 0 (Real.sin beta * -Real.sin angle)
          (Real.sin beta * Real.cos angle)) := by
  have hd := (extDifferentiable hs (meridianPoint_mem dim beta angle)).hasFDerivAt.comp_hasDerivAt
    angle (angularTangent dim beta angle)
  have he : normalExtension dim speed ∘ meridianPoint dim beta = profile dim speed beta :=
    funext (fun t => normalExtension_base speed (meridianPoint_mem dim beta t))
  rw [he] at hd
  exact hd.deriv

end Cartan.EquatorMeridianDifferential
