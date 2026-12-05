import Cartan.Lib.FoldedEndpointRotationArcs
import Cartan.Lib.PhysicalFoldedBlockTests
import Cartan.Lib.PhysicalGraphPlacement
import Cartan.Lib.CylinderLiftTestDirections
import Cartan.Lib.RoundPatchCurveTrace

noncomputable section

open Function Set Filter Topology Matrix
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedEndpointOrbitTangents

open Folded FoldedBindingAmbient Round FoldedEndpointRotationArcs

abbrev pack (dim : ℕ) := (targetCoords dim).symm

def offSlot (pole : Fin 3) : Fin 5 := Fin.natAdd 2 pole

def rotationTangent (dim : ℕ) (pole : Fin 3) := pack dim (0,axis (offSlot pole),0)

def rotationBend (dim : ℕ) (sample : Vec 4) (pole : Fin 3) :=
  pack dim (0,(difference pole (Polar.eigenvalues sample))⁻¹ • frameCoords (drift pole),0)

def axialVector {dim : ℕ} (vector : Vec dim) := pack dim (vector,0,0)

def ContainsOrbit {dim : ℕ} (surface : Set (Vec (dim+6))) (sample : Vec 4) : Prop :=
  ∀ vector : Vec dim, ‖vector‖ = 1 → ∀ rotation, act rotation 1 (meridianPoint vector sample) ∈ surface

theorem meridian_blocks {dim : ℕ} (vector : Vec dim) (point : Vec 4) :
    targetCoords dim (meridianPoint vector point) = (point 2 • vector,FoldedBindingMatrix.diagonal (point 0) (point 1),point 3) := by
  change ((coordinates dim (meridianPoint vector point)).fst,
    frame.symm (coordinates dim (meridianPoint vector point)).snd.fst,(coordinates dim (meridianPoint vector point)).snd.snd) = _
  simp only [meridianPoint, LinearIsometryEquiv.apply_symm_apply]
  change (_,frame.symm (frame _),_) = _
  rw [frame.symm_apply_apply]; rfl

theorem pack_inner {dim : ℕ} (first second : Vec dim × Vec 5 × ℝ) :
    ⟪pack dim first,pack dim second⟫_ℝ = ⟪first.1,second.1⟫_ℝ + (⟪first.2.1,second.2.1⟫_ℝ + first.2.2 * second.2.2) := by
  rw [PhysicalFoldedBlockTests.target_inner]; simp only [pack,ContinuousLinearEquiv.apply_symm_apply]

private def matrixCoords : Mat →L[ℝ] Vec 5 := LinearMap.toContinuousLinearMap
  { toFun := frameCoords
    map_add' := fun first second => by ext slot; fin_cases slot <;> simp [frameCoords] <;> ring
    map_smul' := fun scalar point => by ext slot; fin_cases slot <;> simp [frameCoords] <;> ring }

private theorem off_coords (pole : Fin 3) : frameCoords (offAxis pole) = √2 • axis (offSlot pole) := by
  ext slot; fin_cases pole <;> fin_cases slot <;> norm_num [frameCoords,offAxis,offSlot,axis,PiLp.single_apply]

theorem rotation_curve {dim : ℕ} (vector : Vec dim) {sample : Vec 4} (pole : Fin 3)
    (distinct : difference pole (Polar.eigenvalues sample) ≠ 0) {surface : Set (Vec (dim+6))}
    (inside : ContainsOrbit surface sample) (unit : ‖vector‖ = 1) :
    SurfaceCurveJet surface (meridianPoint vector sample) (rotationTangent dim pole) (rotationBend dim sample pole) := by
  let values := Polar.eigenvalues sample
  let delta := difference pole values
  let motion := fun step => rotation pole step
  let coeff := (√2 * delta)⁻¹
  have root : (√2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have rootNe : (√2:ℝ) ≠ 0 := by positivity
  have deltaNe : delta ≠ 0 := distinct
  have jet := (rotation_jet pole values).map matrixCoords
  have off : matrixCoords (offAxis pole) = √2 • axis (offSlot pole) := off_coords pole
  have start : matrixCoords (diagonal values) = FoldedBindingMatrix.diagonal (sample 0) (sample 1) := by
    rw [show diagonal values = (frame !₂[sample 0,sample 1,0,0,0]).val from (Polar.section_frame_diagonal sample).symm]
    exact frame.symm_apply_apply _
  have sampled (step : ℝ) : matrixCoords ((motion step).val * diagonal values * (motion step).valᵀ) =
      FoldedBindingMatrix.action (motion step) (FoldedBindingMatrix.diagonal (sample 0) (sample 1)) := by
    change frameCoords _ = frameCoords ((motion step).val * (frame !₂[sample 0,sample 1,0,0,0]).val * (motion step).valᵀ)
    rw [Polar.section_frame_diagonal]
  have actual : CurveJet (fun step => FoldedBindingMatrix.action (motion step) (FoldedBindingMatrix.diagonal (sample 0) (sample 1)))
      (FoldedBindingMatrix.diagonal (sample 0) (sample 1)) (delta • (√2 • axis (offSlot pole)))
      ((2 : ℝ) • (delta • frameCoords (drift pole))) := by
    have j := jet.congr (Eventually.of_forall fun step => (sampled step).symm)
    change CurveJet _ (matrixCoords (diagonal values)) (matrixCoords (delta • offAxis pole))
      (matrixCoords ((2 : ℝ) • (delta • drift pole))) at j
    rw [start,map_smul,map_smul,map_smul,off] at j
    exact j
  have js := actual.reparam coeff
  have one : coeff * (delta * √2) = 1 := by dsimp [coeff]; field_simp
  have scale : (coeff * coeff) * (2 * delta) = delta⁻¹ := by
    dsimp [coeff]; field_simp; nlinarith [root]
  simp only [smul_smul,one,scale,one_smul] at js
  let curve := fun step => act (motion (coeff*step)) 1 (meridianPoint vector sample)
  have blocks := ((CurveJet.const (sample 2 • vector)).prod (js.prod (CurveJet.const (sample 3)))).map
    (pack dim).toContinuousLinearMap
  have agree : ∀ step, curve step = pack dim (sample 2 • vector,
      FoldedBindingMatrix.action (motion (coeff*step)) (FoldedBindingMatrix.diagonal (sample 0) (sample 1)),sample 3) :=
    fun step => (targetCoords dim).eq_symm_apply.mpr (PhysicalFoldedBlockTests.placed_blocks ..)
  have atZero := (targetCoords dim).eq_symm_apply.mpr (meridian_blocks vector sample)
  refine ⟨curve,?_,Eventually.of_forall fun step => inside vector unit _⟩
  rw [atZero]
  exact blocks.congr (Eventually.of_forall agree)

theorem axial_curve {dim : ℕ} {vector fiber : Vec dim} (unit : ‖vector‖ = 1) (tangent : ‖fiber‖ = 1)
    (orth : ⟪fiber,vector⟫_ℝ = 0) {sample : Vec 4} (positive : 0 < sample 2) {surface : Set (Vec (dim+6))}
    (inside : ContainsOrbit surface sample) : SurfaceCurveJet surface (meridianPoint vector sample)
      (axialVector fiber) (axialVector (-(sample 2)⁻¹ • vector)) := by
  let size := sample 2
  have nz : size ≠ 0 := positive.ne'
  have circle := (Cylinder.greatCircle_jet vector fiber).reparam size⁻¹
  have scaled := (CurveJet.const size).smul circle
  have sc : size * (size⁻¹ * size⁻¹) = size⁻¹ := by field_simp
  simp only [zero_smul,add_zero,smul_smul,mul_inv_cancel₀ nz,one_smul,zero_mul,smul_neg,← neg_smul,mul_neg,sc] at scaled
  let curve := fun step => meridianPoint (Cylinder.greatCircle vector fiber (size⁻¹*step)) sample
  have blocks := (scaled.prod (CurveJet.const (FoldedBindingMatrix.diagonal (sample 0) (sample 1),sample 3))).map
    (pack dim).toContinuousLinearMap
  have agree (step : ℝ) := (targetCoords dim).eq_symm_apply.mpr
    (meridian_blocks (Cylinder.greatCircle vector fiber (size⁻¹*step)) sample)
  have atZero := (targetCoords dim).eq_symm_apply.mpr (meridian_blocks vector sample)
  refine ⟨curve,?_,Eventually.of_forall fun step => ?_⟩
  · rw [atZero]
    exact blocks.congr (Eventually.of_forall agree)
  · simpa only [FoldedOrbitSymmetries.act_identity] using inside _ (Cylinder.greatCircle_norm unit tangent orth (size⁻¹*step)) 1

theorem rotation_pair (dim : ℕ) (vector : Vec dim) (sample normal : Vec 4) (pole : Fin 3) :
    ⟪rotationBend dim sample pole,meridianPoint vector normal⟫_ℝ = -(gap normal.ofLp pole / gap sample.ofLp pole) := by
  rw [(targetCoords dim).eq_symm_apply.mpr (meridian_blocks vector normal),rotationBend,pack_inner]
  simp only [inner_zero_left,zero_mul,zero_add,add_zero,real_inner_smul_left]
  rw [real_inner_comm,PhysicalFoldedBlockTests.diagonal_inner]
  have driftEval : normal 0 * frameCoords (drift pole) 0 + normal 1 * frameCoords (drift pole) 1 = -difference pole (Polar.eigenvalues normal) := by
    fin_cases pole <;> norm_num [frameCoords,drift,difference,Polar.eigenvalues] <;> field_simp <;> ring_nf <;> norm_num <;> ring
  rw [driftEval, ← gap_ratio pole normal sample]; ring

theorem axial_pair {dim : ℕ} (vector : Vec dim) (unit : ‖vector‖ = 1) (sample normal : Vec 4) :
    ⟪axialVector (-(sample 2)⁻¹ • vector),meridianPoint vector normal⟫_ℝ = -normal 2 / sample 2 := by
  rw [(targetCoords dim).eq_symm_apply.mpr (meridian_blocks vector normal),axialVector,pack_inner]
  simp only [inner_zero_left,zero_mul,add_zero,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,unit,one_pow,mul_one]
  ring

end Cartan.FoldedEndpointOrbitTangents
