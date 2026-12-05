import Cartan.Lib.AxialCollapseJets
import Cartan.Lib.RoundConePatchJets

noncomputable section

open Cartan.Round Cartan.Axial Cartan.ConePatch Cartan.PatchCoordinates Filter
open scoped InnerProductSpace Topology ContDiff

namespace Cartan.AxialStretch

variable {dim : ℕ}

theorem normalized_collapse_mem {surface : Set (Cartan.Sphere 6)} (hdim : 4 ≤ dim)
    {vec : Space (dim + 6)} (member : vec ∈ inSpace (lift dim surface)) :
    ‖collapse dim (parameter dim) vec‖⁻¹ • collapse dim (parameter dim) vec ∈ inSpace surface := by
  obtain ⟨spherePoint, ⟨source, inside, height, direction, unit, eqn⟩, rfl⟩ := member
  have scalars := parameter_bounds hdim
  have lengthPos := dilation_pos scalars.1 scalars.2.1 (axial source)
  rw [eqn, collapse_liftPoint scalars.1 scalars.2.1 height unit, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr lengthPos), norm_of_member inside, mul_one, inv_inv, smul_smul,
    mul_inv_cancel₀ lengthPos.ne', one_smul]
  exact inside

theorem paired_collapse {scale : ℝ} (pos : 0 < scale) (direction : Space dim) {normal : Space 7} (unit : ‖normal‖ = 1)
    (vec : Space (dim + 6)) : ⟪collapseLinear scale direction vec, normal⟫_ℝ =
      normalLength scale (axial normal) * ⟪vec, liftNormal scale normal direction⟫_ℝ := by
  rw [collapseLinear_normal, liftNormal, real_inner_smul_right, ← mul_assoc,
    mul_inv_cancel₀ (normal_pos pos unit).ne', one_mul]

def liftForm (scale : ℝ) (point normal : Space 7) (direction : Space dim) (form : LinearMap.BilinForm ℝ (Space 7)) :
    LinearMap.BilinForm ℝ (Space (dim + 6)) :=
  let collapseMap := (collapseLinear scale direction).toLinearMap
  let normLen := normalLength scale (axial normal)
  (dilationLength scale (axial point) / normLen) • form.compl₁₂ collapseMap collapseMap -
    (Real.sqrt scale / orbitRadius scale (axial point) * axial normal / normLen) • orbitForm direction

theorem liftForm_apply (scale : ℝ) (point normal : Space 7) (direction : Space dim) (form : LinearMap.BilinForm ℝ (Space 7))
    (left right : Space (dim + 6)) : liftForm scale point normal direction form left right =
      dilationLength scale (axial point) / normalLength scale (axial normal) *
        form (collapseLinear scale direction left) (collapseLinear scale direction right) -
      Real.sqrt scale / orbitRadius scale (axial point) * axial normal / normalLength scale (axial normal) *
        orbitForm direction left right := rfl

theorem interior_patch_form (hdim : 4 ≤ dim) {surface : Set (Cartan.Sphere 6)} {point normal : Space 7}
    (member : point ∈ positivePart surface) {direction : Space dim} (unit : ‖direction‖ = 1)
    {patch : Patch 5 7} (sourcePatch : patch.At (inSpace surface) point) (sourceNormal : NormalAt patch normal)
    {target : Patch (dim + 4) (dim + 6)} (targetPatch :
      target.At (inSpace (lift dim surface)) (liftPoint (parameter dim) point direction)) :
    NormalAt target (liftNormal (parameter dim) normal direction) ∧ ∀ row col,
      secondForm target.chart target.base (liftNormal (parameter dim) normal direction) row col =
        liftForm (parameter dim) point normal direction (ambientForm patch normal)
          (first target.chart target.base row) (first target.chart target.base col) := by
  let scale := parameter dim
  let length := dilationLength scale (axial point)
  let denom := normalLength scale (axial normal)
  let radius := orbitRadius scale (axial point)
  let mapped := collapse dim scale ∘ target.chart
  let newPoint := liftPoint scale point direction
  let newNormal := liftNormal scale normal direction
  let linear := collapseLinear scale direction
  have bounds := parameter_bounds hdim
  have pos : 0 < scale := bounds.1
  have lenPos : 0 < length := dilation_pos pos bounds.2.1 _
  have denPos : 0 < denom := normal_pos pos sourceNormal.1
  have radPos : 0 < radius := mul_pos (inv_pos.mpr lenPos) (div_pos member.2 (Real.sqrt_pos.mpr pos))
  have center : target.chart target.base = newPoint := targetPatch.1
  have frontCenter : front dim (target.chart target.base) = radius • direction := center ▸ front_liftPoint ..
  have collapseRules := collapse_jets (scale := scale) (chart_smooth targetPatch) radPos unit frontCenter
  have mappedCenter : mapped target.base = length⁻¹ • point := by
    rw [show mapped target.base = collapse dim scale (target.chart target.base) from rfl, center]
    exact collapse_liftPoint pos bounds.2.1 member.2.le unit
  have coneRules := normalized_cone_jets sourcePatch sourceNormal (radial_orthogonal sourcePatch)
    (norm_of_member member.1) (inv_pos.mpr lenPos) mappedCenter collapseRules.1
    ((chart_mem targetPatch).mono (fun _ hv => normalized_collapse_mem hdim hv))
  have pairing (vec) : ⟪linear vec, normal⟫_ℝ = denom * ⟪vec, newNormal⟫_ℝ := paired_collapse pos direction sourceNormal.1 vec
  have radialSource : ⟪point, normal⟫_ℝ = 0 := sourcePatch.1 ▸ sourceNormal.2.1
  constructor
  · refine ⟨liftNormal_unit pos sourceNormal.1 unit, ?_, ?_⟩
    · rw [center]
      have obs := pairing newPoint
      change ⟪collapseLinear scale direction (liftPoint scale point direction), normal⟫_ℝ = _ at obs
      rw [collapseLinear_liftPoint pos point unit, real_inner_smul_left, radialSource, mul_zero] at obs
      exact (mul_eq_zero.mp obs.symm).resolve_left denPos.ne'
    · intro idx
      have obs := coneRules.1 idx
      rw [collapseRules.2.1 idx, pairing] at obs
      exact (mul_eq_zero.mp obs).resolve_left denPos.ne'
  · intro row col
    let lhs := second target.chart target.base row col
    let left := first target.chart target.base row
    let right := first target.chart target.base col
    let pulled := ambientForm patch normal (linear left) (linear right)
    let orbit := orbitForm direction left right
    have obs := coneRules.2 row col
    rw [collapseRules.2.2 row col, collapseRules.2.1 row, collapseRules.2.1 col, inner_add_left, real_inner_smul_left,
      axialAxis_inner, pairing] at obs
    change length⁻¹ * (denom * ⟪lhs, newNormal⟫_ℝ + (Real.sqrt scale / radius * orbit) * axial normal) = pulled at obs
    have entry := congrArg (fun val : ℝ => length * val) obs
    simp only [← mul_assoc length length⁻¹, mul_inv_cancel₀ lenPos.ne', one_mul] at entry
    change ⟪lhs, newNormal⟫_ℝ = length / denom * pulled - Real.sqrt scale / radius * axial normal / denom * orbit
    calc
      _ = (length * pulled - Real.sqrt scale / radius * orbit * axial normal) / denom :=
        (eq_div_iff denPos.ne').2 (by linarith)
      _ = _ := by ring

end Cartan.AxialStretch
