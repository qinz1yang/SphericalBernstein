import Cartan.Spec.axial_rotated_link_normal_trace
import Cartan.Lib.AxialInteriorPatchForm
import Cartan.Lib.AxialCollapseTrace

noncomputable section

open Cartan.Round Cartan.Axial Cartan.AxialStretch Cartan.PatchCoordinates Cartan.ConePatch Cartan.PatchTrace
open scoped InnerProductSpace

namespace Cartan.Proof

theorem axial_rotated_link_normal_trace : Cartan.Spec.axial_rotated_link_normal_trace := by
  intro dim hdim surface normalField reflected point member direction unit patch sourcePatch target targetPatch
  let scale := parameter dim
  let normal := normalField point
  let newNormal := liftNormal scale normal direction
  let newPoint := liftPoint scale point direction
  let height := axial point
  let component := axial normal
  let length := dilationLength scale height
  let denom := normalLength scale component
  let radius := orbitRadius scale height
  let form := ambientForm patch normal
  let linear := collapseLinear scale direction
  have sourceNormal : NormalAt patch normal := reflected.2.1.2 point patch sourcePatch
  obtain ⟨targetNormal, entries⟩ := interior_patch_form hdim member unit sourcePatch sourceNormal targetPatch
  refine ⟨targetNormal, ?_⟩
  have bounds := parameter_bounds hdim
  have pos : 0 < scale := bounds.1
  have lenPos : 0 < length := dilation_pos pos bounds.2.1 _
  have denPos : 0 < denom := normal_pos pos sourceNormal.1
  have radicand : denom ^ 2 = 1 - (1 - scale) * component ^ 2 := Real.sq_sqrt (normal_radicand pos sourceNormal.1).le
  have readPoint := reader_perp (radial_orthogonal sourcePatch)
  have readNormal := reader_perp sourceNormal.2.2
  have nullPoint : form point point = 0 := by
    change chartForm patch normal (tangentReader patch point) (tangentReader patch point) = 0
    simp only [readPoint, map_zero]
  have nullNormal : form normal normal = 0 := by
    change chartForm patch normal (tangentReader patch normal) (tangentReader patch normal) = 0
    simp only [readNormal, map_zero]
  have sourceTrace : ambientTrace form = mean patch.chart patch.base normal := by
    have result := mean_of_ambient_form sourcePatch sourceNormal (norm_of_member member.1) (radial_orthogonal sourcePatch)
      form (fun row col => (ambientForm_entry sourcePatch row col).symm)
    simpa only [nullPoint, nullNormal, sub_zero] using result.symm
  have axialBend : form axialAxis axialAxis = bending patch normal := ambientForm_vector sourcePatch axialAxis
  have tangentRad : form (linear newPoint) (linear newPoint) = 0 := by
    change form (collapseLinear scale direction (liftPoint scale point direction)) _ = _
    rw [collapseLinear_liftPoint pos point unit]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, nullPoint, mul_zero]
  have tangentNorm : form (linear newNormal) (linear newNormal) =
      (denom⁻¹ * ((1 - scale) * component)) ^ 2 * bending patch normal := by
    change ambientForm patch normal (collapseLinear scale direction (liftNormal scale normal direction))
      (collapseLinear scale direction (liftNormal scale normal direction)) = _
    rw [collapseLinear_liftNormal pos normal unit]
    change chartForm patch normal (tangentReader patch (denom⁻¹ • (normal - ((1 - scale) * component) • axialAxis)))
      (tangentReader patch (denom⁻¹ • (normal - ((1 - scale) * component) • axialAxis))) = _
    simp only [map_smul, map_sub, readNormal, zero_sub, map_neg, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
    change _ = (denom⁻¹ * ((1 - scale) * component)) ^ 2 * bending patch normal
    rw [← axialBend]
    change _ = _ * chartForm patch normal (tangentReader patch axialAxis) (tangentReader patch axialAxis)
    ring
  have orbitRad : orbitForm direction newPoint newPoint = 0 := orbit_zero unit (front_liftPoint ..)
  have orbitNorm : orbitForm direction newNormal newNormal = 0 := by
    apply orbit_zero unit (value := denom⁻¹ * (Real.sqrt scale * component))
    rw [show newNormal = liftNormal scale normal direction from rfl, liftNormal, map_smul, front_join, smul_smul]
  have targetUnit : ‖newPoint‖ = 1 := norm_of_member (targetPatch.1 ▸ (chart_mem targetPatch).self_of_nhds)
  have traceEq := mean_of_ambient_form targetPatch targetNormal targetUnit (radial_orthogonal targetPatch)
    (liftForm scale point normal direction form) entries
  have traceRad : liftForm scale point normal direction form newPoint newPoint = 0 := by
    rw [liftForm_apply, tangentRad, orbitRad]; ring
  have traceNorm : liftForm scale point normal direction form newNormal newNormal =
      length / denom * ((denom⁻¹ * ((1 - scale) * component)) ^ 2 * bending patch normal) := by
    rw [liftForm_apply, tangentNorm, orbitNorm, mul_zero, sub_zero]
  have traceFull : ambientTrace (liftForm scale point normal direction form) = length / denom *
      (mean patch.chart patch.base normal - (1 - scale) * bending patch normal) -
      Real.sqrt scale / radius * component / denom * ((dim : ℝ) - 1) := by
    rw [liftForm, ambientTrace_combination, collapse_trace pos unit form, orbit_trace unit, sourceTrace, axialBend]
  change mean target.chart target.base newNormal = _
  change mean target.chart target.base newNormal = ambientTrace _ -
    liftForm scale point normal direction form newPoint newPoint - liftForm scale point normal direction form newNormal newNormal at traceEq
  rw [traceEq, traceFull, traceRad, sub_zero, traceNorm]
  have heightPos : 0 < height := member.2
  have orbitCoeff : Real.sqrt scale / radius = length * scale / height := by
    change Real.sqrt scale / (length⁻¹ * (height / Real.sqrt scale)) = _
    field_simp [lenPos.ne', (Real.sqrt_pos.mpr pos).ne', heightPos.ne']
    linear_combination Real.sq_sqrt pos.le
  have fiber : Real.sqrt scale / radius * component / denom * ((dim : ℝ) - 1) =
      length / denom * (3 * component / height) := by
    rw [orbitCoeff]
    calc
      _ = length / denom * (((dim : ℝ) - 1) * scale * component / height) := by ring
      _ = _ := by rw [show ((dim : ℝ) - 1) * scale = 3 from bounds.2.2]
  have correction : (1 - scale) + (denom⁻¹ * ((1 - scale) * component)) ^ 2 =
      (1 - scale) / (1 - (1 - scale) * component ^ 2) := by
    calc
      _ = (1 - scale) * (denom ^ 2 + (1 - scale) * component ^ 2) / denom ^ 2 := by
        field_simp [denPos.ne'] <;> ring
      _ = _ := by rw [show denom ^ 2 + (1 - scale) * component ^ 2 = 1 by linarith [radicand], mul_one, radicand]
  rw [fiber, forceAt, sourcePatch.1]
  change _ = length * (mean patch.chart patch.base normal -
    (1 - scale) / (1 - (1 - scale) * component ^ 2) * bending patch normal - 3 * component / height) / denom
  rw [← correction]
  ring

end Cartan.Proof
