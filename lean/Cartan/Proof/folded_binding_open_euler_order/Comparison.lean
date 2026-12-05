import Cartan.Proof.folded_binding_open_euler_order.Forms
import Cartan.Proof.folded_binding_open_euler_order.Momentum
import Cartan.Proof.folded_binding_open_euler_order.RawDensity

noncomputable section

open Function

namespace Cartan.BindingOpenEuler

open FoldedContactFrameCalculus FoldedContactEulerGerms FoldedBindingContactGerms

private theorem subtract_inputs (tensor : Jet →L[ℝ] Jet →L[ℝ] ℝ) (direction : Plane) (value : ℝ)
    (left right : Plane) (slot : Jet) :
    tensor (direction, value, left) slot - tensor (direction, value, right) slot =
      tensor (vertical (left - right)) slot := by
  have eqn : ((direction, value, left) : Jet) - (direction, value, right) = vertical (left - right) := by
    ext <;> simp [vertical]
  rw [← eqn, map_sub]
  rfl

theorem trace_order {points : Field (Vec 3)} {param : ℝ} {site : Plane} {upper lower : Field ℝ}
    (upperSmooth : ContDiffAt ℝ 2 (uncurry upper) site) (lowerSmooth : ContDiffAt ℝ 2 (uncurry lower) site)
    (same : upper site.1 site.2 = lower site.1 site.2) (maximum : IsLocalMax (uncurry upper - uncurry lower) site)
    (inside : site.2 < wall) (cosNe : Real.cos (3 * site.2) ≠ 0)
    (reg : RegularAt points param site.1 site.2 (upper site.1 site.2))
    (positive : NonnegativeSlopeHessianAt points param site.1 site.2 (upper site.1 site.2)) :
    contactTrace points param upper site.1 site.2 ≤ contactTrace points param lower site.1 site.2 := by
  obtain ⟨gradient, negative⟩ := maximum_jets upperSmooth lowerSmooth maximum
  have sameValue : uncurry upper site = uncurry lower site := same
  have sameJet : firstJet (uncurry upper) site = firstJet (uncurry lower) site := by
    simp only [firstJet, gradient, sameValue]
  have density : ContDiffAt ℝ 2 (raw points param) (firstJet (uncurry upper) site) := raw_smooth inside reg _
  have lowerDensity := sameJet ▸ density
  let tensor := Hess (raw points param) (firstJet (uncurry upper) site)
  let delta := Hess (uncurry upper) site - Hess (uncurry lower) site
  have mixed (axis : Fin 2) :
      derivAxis axis (momentum axis points param upper) site.1 site.2 -
        derivAxis axis (momentum axis points param lower) site.1 site.2 =
      tensor (vertical (delta (axisVector axis) radial, delta (axisVector axis) angular)) (vertical (axisVector axis)) := by
    rw [momentum_derivative upperSmooth density, momentum_derivative lowerSmooth lowerDensity, ← sameJet, gradient]
    exact subtract_inputs tensor _ _ _ _ _
  have heightSym : delta angular radial = delta radial angular := by
    change Hess (uncurry upper) site angular radial - Hess (uncurry lower) site angular radial = _
    rw [(upperSmooth.isSymmSndFDerivAt (by norm_num)).eq angular radial,
      (lowerSmooth.isSymmSndFDerivAt (by norm_num)).eq angular radial]
    rfl
  have contract := form_contraction tensor delta
    ((density.isSymmSndFDerivAt (by norm_num)).eq _ _) heightSym (raw_positive inside reg positive _) negative
  rw [← mixed 0, ← mixed 1] at contract
  have slopeEqual (axis : Fin 2) : derivAxis axis upper site.1 site.2 = derivAxis axis lower site.1 site.2 := by
    rw [partial_eq (upperSmooth.differentiableAt (by decide)), partial_eq (lowerSmooth.differentiableAt (by decide)), gradient]
  have directEqual : direct points param upper site.1 site.2 = direct points param lower site.1 site.2 := by
    simp only [direct, slopeEqual, same]
  rw [trace_eq upper cosNe, trace_eq lower cosNe, div_le_div_iff_of_pos_right (mass_positive inside reg)]
  unfold numerator
  linarith only [contract, directEqual]

end Cartan.BindingOpenEuler
