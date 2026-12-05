import Cartan.Spec.folded_lift_binding_differential
import Cartan.Lib.FoldedBindingAmbient
import Cartan.Lib.FoldedBindingSection
import Cartan.Lib.SphereAmbientGermDifferential

noncomputable section

open Set Filter
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace Cartan.Proof

open Folded FoldedBindingAmbient FoldedBindingMatrix FoldedOrbitLift

theorem folded_lift_binding_differential : Cartan.Spec.folded_lift_binding_differential := by
  intro data dim param positive _ rows cap lift graph point binding
  obtain ⟨coeff, smooth, origin, sectionEq⟩ := FoldedBindingSection.exists_coefficients data positive rows cap
  have zero : (sourceCoords dim point.val).2 = 0 := frame.injective (binding.trans (map_zero frame).symm)
  obtain ⟨ambientSmooth, ambientRank⟩ := ambient_jet smooth origin (Real.sqrt_pos.mpr positive).ne' zero
  apply SphereAmbientGermDifferential.of_ambient ambientSmooth ambientRank
  let radial := fun pos : Sphere (dim+4) => ‖(sourceCoords dim pos.val).2‖^2
  have radialCont : Continuous radial := ((sourceCoords dim).continuous.comp continuous_subtype_val).snd.norm.pow 2
  have atZero : radial point = 0 := by simp [radial, zero]
  have denom (pos : Sphere (dim+4)) : 0 < stretch splineScale (radial pos) := by
    have first : 0 < splineScale := by norm_num [splineScale]
    have second : 0 ≤ 1-splineScale := by norm_num [splineScale]
    unfold stretch radial; positivity
  have nativeCont : Continuous (fun pos => native splineScale (radial pos)) := by
    unfold native stretch
    exact radialCont.div (continuous_const.add (continuous_const.mul radialCont)) (fun pos => (denom pos).ne')
  have below : native splineScale (radial point) < clampedKnot 512 14 / 2 := by
    simpa [atZero, native] using FoldedBindingFirstSpan.collar_positive
  filter_upwards [nativeCont.continuousAt.eventually_lt continuousAt_const below] with pos small
  obtain ⟨beta, betaMem, label, _, axis, _, rotation, front, matrix, target⟩ := (graph pos (lift pos)).mp rfl
  have matEq : (sourceCoords dim pos.val).2 = plane rotation ((sourceSection beta label) 0,(sourceSection beta label) 1) :=
    (frame.symm_apply_apply _).symm.trans (congrArg frame.symm matrix)
  have radEq : radial pos = Real.sin beta^2 := by
    change ‖(sourceCoords dim pos.val).2‖^2 = _
    rw [matEq]; exact congrArg Prod.fst (invariants_plane rotation (Real.sin beta) label)
  have lower : 0 ≤ native splineScale (radial pos) := div_nonneg (sq_nonneg _) (denom pos).le
  have inside : native splineScale (Real.sin beta^2) ∈ Icc 0 (clampedKnot 512 14/2) := radEq ▸ And.intro lower small.le
  have nonneg := Real.sin_nonneg_of_nonneg_of_le_pi betaMem.1 (by linarith [betaMem.2, Real.pi_pos])
  change (lift pos).val = ambient dim coeff pos.val
  rw [ambient_on_presentation coeff pos beta label axis rotation front matrix, sectionEq beta label nonneg inside]
  exact target

end Cartan.Proof
