import Cartan.Lib.FoldedEndpointBindingLimit
import Cartan.Lib.FoldedGraphSection
import Cartan.Lib.FoldedPhysicalCenterFrame

noncomputable section

open Set Function
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace Cartan.FoldedSeedOrbitClosure

open Folded SharpContinuation FoldedCenterPreparation

private theorem binding_fixed {dim : ℕ} {point : Sphere (dim + 5)}
    (member : point ∈ meridianOrbit dim FoldedReflectionBinding.axialSample) : sigma point = point := by
  obtain ⟨axis, _, rotation, placed⟩ := member
  apply Subtype.ext
  change reflection dim point.val = point.val
  rw [placed, Polar.reflection_act]
  apply congrArg (act rotation 1)
  apply (coordinates dim).injective
  rw [Polar.coordinates_reflection, meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · rfl
  · change -WithLp.toLp 2 (frame !₂[0, 0, 0, 0, 0], (0 : ℝ)) = WithLp.toLp 2 (frame !₂[0, 0, 0, 0, 0], (0 : ℝ))
    have zero : (!₂[0, 0, 0, 0, 0] : Vec 5) = 0 := by ext index; fin_cases index <;> rfl
    rw [zero, map_zero]
    exact neg_zero

private theorem radial_continuous {physical : Field (Vec 4)} {beta label : ℝ}
    (continuous : ContinuousAt (uncurry physical) (beta, label)) : ContinuousAt (fun arg => physical arg label) beta :=
  continuous.comp (f := fun arg : ℝ => (arg, label)) (continuousAt_id.prodMk continuousAt_const)

set_option maxHeartbeats 1000000 in
theorem full_range {data : MovingData} {dim : ℕ} (positive : 0 < parameter dim)
    (tube : BufferedTube data (parameter dim)) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows)
    (agree : ∀ beta ∈ Ioo (0 : ℝ) (Real.pi / 2), ∀ label ∈ labels,
      physicalAngularGraph (parameter dim) (roundSection data rows) 0 beta label =
        dilatedSection (parameter dim) (roundSection data rows) beta label)
    (closed : IsClosed (orbitImage dim (dilatedSection (parameter dim) (roundSection data rows)))) :
    graphRange dim (roundSection data rows) 0 = orbitImage dim (dilatedSection (parameter dim) (roundSection data rows)) := by
  let physical := dilatedSection (parameter dim) (roundSection data rows)
  apply Subset.antisymm
  · apply closure_minimal _ closed
    rintro point ⟨beta, radial, label, valid, member⟩
    exact ⟨beta, Ioo_subset_Icc_self radial, label, valid, (agree beta radial label valid) ▸ member⟩
  · rintro point ⟨beta, radial, label, valid, member⟩
    by_cases atZero : beta = 0
    · subst beta
      change point ∈ meridianOrbit dim (FoldedGraphSection.physical data rows (parameter dim) 0 label) at member
      rw [FoldedGraphSection.binding data rows positive label] at member
      exact FoldedEndpointBindingLimit.fixed_in_graph data rows positive (fun _ _ _ => by simp) point (binding_fixed member)
    have sine := Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne radial.1 (Ne.symm atZero)) (by linarith [radial.2, Real.pi_pos])
    have smooth : ContDiffAt ℝ ∞ (uncurry physical) (beta, label) :=
      FoldedPhysicalCenterFrame.physical_smooth positive tube rows cap sine.ne'
    have cont : ContinuousAt (fun arg => physical arg label) beta :=
      radial_continuous (physical := physical) smooth.continuousAt
    obtain ⟨axis, unit, rotation, placed⟩ := member
    let place := fun sample : Vec 4 => act rotation 1 (meridianPoint axis sample)
    have isom : Isometry place := Isometry.of_dist_eq (FoldedOrbitChordTransfer.same_frame_placed rotation unit)
    let curve := fun arg => place (physical arg label)
    have atPoint : point.val = curve beta := placed
    have base : beta ∈ closure (Ioo (0 : ℝ) (Real.pi / 2)) := by
      rwa [closure_Ioo (by positivity : 0 < Real.pi / 2).ne]
    apply closure_subtype.mpr
    rw [atPoint]
    apply closure_mono _ (mem_closure_image (f := curve) (isom.continuous.continuousAt.comp cont) base)
    rintro _ ⟨arg, inside, rfl⟩
    have onSphere : curve arg ∈ Metric.sphere (0 : Vec (dim + 6)) 1 := mem_sphere_zero_iff_norm.mpr
      ((FoldedGraphTargets.target_norm rotation axis unit _).trans (FoldedGraphSection.physical_unit data rows positive tube arg label valid))
    refine ⟨⟨curve arg, onSphere⟩, ⟨arg, inside, label, valid, axis, unit, rotation, ?_⟩, rfl⟩
    rw [agree arg inside label valid]

end Cartan.FoldedSeedOrbitClosure
