import Cartan.Spec.folded_outer_orbit_readout_descent
import Cartan.Lib.FoldedAngularRayIsolation
import Cartan.Lib.FoldedSheetOrbitLocalization
import Cartan.Lib.FoldedSignedSpeedRaySymmetry

noncomputable section

open Set Function

namespace Cartan.Proof

open Folded SharpContinuation FoldedOuterMeridian FoldedLogMeridianModel FoldedLogOrbitPatches
open FoldedSheetOrbitLocalization FoldedAngularSpliceAssembly FoldedBindingCollar

private theorem outer_meridian_subset_of_hit {dim : ℕ} {surface : Set (Sphere (dim + 5))}
    {meridian : Vec 4} (rotations : invariant surface)
    (hit : (meridianOrbit dim meridian ∩ surface).Nonempty) : meridianOrbit dim meridian ⊆ surface := by
  obtain ⟨source, ⟨firstAxis, firstUnit, firstRot, firstEq⟩, member⟩ := hit
  rintro target ⟨lastAxis, lastUnit, lastRot, lastEq⟩
  obtain ⟨orthogonal, moves⟩ := Polar.exists_axial_orthogonal firstAxis lastAxis (firstUnit.trans lastUnit.symm)
  have sent : act (lastRot * firstRot⁻¹) orthogonal source.val = target.val := by
    simp only [firstEq, Polar.act_act, mul_assoc, inv_mul_cancel, mul_one]
    rw [FoldedOrbitSymmetries.act_meridian, moves, ← lastEq]
  have ambient : target.val ∈ Subtype.val '' surface := by
    rw [← rotations (lastRot * firstRot⁻¹) orthogonal, ← sent]
    exact mem_image_of_mem _ ⟨source, member, rfl⟩
  obtain ⟨other, inside, equal⟩ := ambient
  exact (Subtype.ext equal : other = target) ▸ inside

attribute [local irreducible] Folded.roundSection Folded.fittedRows FoldedLogMeridianModel.model

theorem folded_outer_orbit_readout_descent : Cartan.Spec.folded_outer_orbit_readout_descent := by
  intro moving dim large param tube rows caps sectionMap buffer surface cut _ angle closed symm covered reads
  have dimReal : (1 : ℝ) < dim := by exact_mod_cast (show 1 < dim by omega)
  have positive : 0 < param := div_pos (by norm_num) (sub_pos.mpr dimReal)
  have ray_model (time label : ℝ) (valid : label ∈ labels) :
      rayOrbit dim sectionMap time label (angle time label) = meridianOrbit dim (model param sectionMap angle time label) :=
    congrArg (meridianOrbit dim) (FoldedAngularRayIsolation.sample_model (dim := dim) (time := time) positive tube buffer valid angle)
  let samples := orbits dim (model param sectionMap angle) signedStrip
  have graphEq : graphRange dim sectionMap angle = closure samples := graph_closure positive tube buffer angle
  constructor
  · intro point exterior
    rw [graphEq]
    constructor
    · intro limit
      let region := pointRadius (dim := dim) ⁻¹' Ioi cut
      have opened : IsOpen region := isOpen_Ioi.preimage (pointRadius_continuous dim)
      have included : region ∩ samples ⊆ surface := by
        rintro target ⟨above, site, valid, orbit⟩
        have radius := orbit_radius positive (sectionMap := sectionMap) (height := angle) (site := site) orbit
        have zone : site.1 ∈ logZone dim cut := (show cut < pointRadius target from above).trans_eq radius
        obtain ⟨bound, unique⟩ := reads site.1 zone site.2 valid.2
        have hit := (unique _ bound).mpr rfl
        have entire : rayOrbit dim sectionMap site.1 site.2 (angle site.1 site.2) ⊆ surface :=
          outer_meridian_subset_of_hit symm.1 hit
        rw [ray_model _ _ valid.2] at entire
        exact entire orbit
      exact closure_minimal included closed (opened.inter_closure ⟨exterior, limit⟩)
    · intro member
      refine closure_mono ?_ (covered point member exterior)
      rintro target ⟨inside, time, zone, label, valid, amount, bound, orbit⟩
      obtain rfl : amount = angle time label := ((reads time zone label valid).2 amount bound).mp ⟨target, orbit, inside⟩
      rw [ray_model _ _ valid] at orbit
      exact ⟨(time, label), ⟨trivial, valid⟩, orbit⟩
  · intro time label zone valid
    have negValid := FoldedSignedSpeedRaySymmetry.neg_mem valid
    have sample_tube (label amount : ℝ) (inside : label ∈ labels) :
        sample param sectionMap time label amount = FoldedFocalMeridianCoordinates.tubeMap moving rows param ((time, label), amount) :=
      (FoldedAngularRayIsolation.sample_model (dim := dim) (time := time) positive tube buffer inside (fun _ _ => amount)).trans
        (FoldedSignedSpeedRayChart.model_eq_tube positive tube buffer (fun _ _ => amount) (time, label) inside)
    have reflected : sample param sectionMap time (-label) (-(angle time label)) =
        FoldedLabelReflection.mirror (sample param sectionMap time label (angle time label)) := by
      rw [sample_tube _ _ negValid, sample_tube _ _ valid]
      exact FoldedSignedSpeedRaySymmetry.tube_seam positive tube caps buffer time label (angle time label)
    obtain ⟨bound, unique⟩ := reads time zone label valid
    obtain ⟨point, orbit, member⟩ := (unique _ bound).mpr rfl
    have negOrbit : sigma point ∈ rayOrbit dim sectionMap time (-label) (-(angle time label)) := by
      unfold rayOrbit
      rw [reflected]
      exact sigma_mem point orbit
    have negMember : sigma point ∈ surface := symm.2 ▸ mem_image_of_mem sigma member
    exact (((reads time zone (-label) negValid).2 _ (by simpa only [abs_neg] using bound)).mp
      ⟨sigma point, negOrbit, negMember⟩).symm

end Cartan.Proof
