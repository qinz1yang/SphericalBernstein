import Cartan.Spec.folded_slab_regular_ray_increment
import Cartan.Lib.AngularCylinderAdaptedTrace
import Cartan.Lib.FoldedHessianPreparedCoefficients
import Cartan.Lib.SlabPresentedMeridianEntries
import Cartan.Lib.SlabPresentedOrbitEntries
import Cartan.Lib.SlabRayIncrementAlgebra

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.Proof

open AngularCylinder FoldedCoreSlab FoldedSlabTraceCoordinates FoldedChamberHessianFiber
open PresentedSlabRayFrame SlabPresentedMeridianEntries SlabPresentedOrbitEntries CoreSlabMeridianRates

set_option maxHeartbeats 1200000 in
private theorem presented_ray_trace_value {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param time label angle : ℝ} (model : Presents param sectionMap height graph) (positive : 0 < param)
    (regular : Regular (Folded.sectionSlice sectionMap)) (radial : Real.exp time ∈ Ioo (1/4 : ℝ) 13)
    (valid : label ∈ Ioo (0 : ℝ) (Real.pi/6)) (small : |angle| ≤ 1/2^23) (rot : FoldedBindingDisk.Rotation)
    (budget : (dataAt (Folded.sectionSlice sectionMap) param time label).WithinBudget) :
    let points := Folded.sectionSlice sectionMap
    let sl := measureSlice points param time label
    rayTrace param sectionMap graph time label angle rot = SlabRayIncrementAlgebra.value points param time label angle
      (speedTime points param time label / (1 + sl.speed ^ 2) + radialDrift param (timeAt param time) * sl.speed) := by
  let points := Folded.sectionSlice sectionMap
  let pos := site points param time label angle rot
  let normal := unitRay points time label angle rot
  let principal := axes points time label rot
  let sl := measureSlice points param time label
  let square := 1 + sl.speed ^ 2
  let slide := slideAt points param time label angle
  let stretch := stretchAt points param time label angle
  let gradZ := (dataAt points param time label).gradient
  let differential := fderiv ℝ (grad graph.distance) pos
  let fraction := fun idx => (Real.sin angle + sl.curv idx * Real.cos angle) / stretch idx
  have bound : |angle| < 1/2^22 := small.trans_lt (by norm_num)
  have frame := regular_frame regular param time valid
  have facts := ray_values model radial valid bound rot
  obtain ⟨nn,pn,tp,tn,_⟩ := placed_frame frame angle rot
  have pp : ⟪pos.2,pos.2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq,show ‖pos.2‖ = 1 from facts.2.1,one_pow]
  have axesPos : ∀ idx, ⟪principal idx,pos.2⟫_ℝ = 0 := Fin.cases tp (fun pole => SlabPrincipalOrbitRates.off_place ..)
  have axesNor : ∀ idx, ⟪principal idx,normal⟫_ℝ = 0 := Fin.cases tn (fun pole => SlabPrincipalOrbitRates.off_place ..)
  have trace := parallelTrace_adapted (dim := 4) graph.distance pos (radialDrift param) sl.speed normal principal
    (distance_gradient model positive regular radial valid bound rot) pp nn pn axesPos axesNor (axes_orthonormal frame rot)
  have merid := meridian_entries model positive regular radial valid bound rot
    (lt_of_lt_of_le (by norm_num) (half_stretch budget small 0)).ne'
  have diag : ∀ idx, pairing (differential (0,principal idx)) (0,principal idx) = -fraction idx := by
    refine Fin.cases ?_ (fun pole => ?_)
    · dsimp only [principal,axes,Fin.cons_zero,fraction]
      rw [← neg_div]; exact merid.1
    · dsimp only [principal,axes,Fin.cons_succ,fraction]
      rw [← neg_div]; exact orbit_entry model positive regular radial valid small rot budget pole
  change parallelTrace (radialDrift param) graph.distance pos = _
  rw [trace,merid.2]
  change -( (-speedTime points param time label + slide * gradZ / stretch 0) / square +
    ∑ idx : Fin 4, pairing (differential (0,principal idx)) (0,principal idx)) +
    radialDrift param (timeAt param time) * sl.speed = _
  simp_rw [diag]
  rw [Finset.sum_neg_distrib]
  change _ = speedTime points param time label / square + radialDrift param (timeAt param time) * sl.speed -
    slide * gradZ / (stretch 0 * square) + ∑ idx, fraction idx
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

theorem folded_slab_regular_ray_increment : Cartan.Spec.folded_slab_regular_ray_increment := by
  intro moving dim dimension param tube cylinder
  have positive : 0 < param := by
    have large : (1:ℝ) < (dim:ℝ) := by exact_mod_cast (show 1 < dim by omega)
    exact div_pos (by norm_num) (sub_pos.mpr large)
  obtain ⟨cut,small,prepared⟩ := FoldedHessianPreparedCoefficients.prepared_coefficients
    moving dim dimension tube cylinder 1 (by norm_num)
  refine ⟨cut,small,?_⟩
  intro rows force ready sectionMap height graph model time radial label valid angle bound rot
  obtain ⟨_,regular,_,budget⟩ := prepared rows force ready
  have inside : Real.exp time ∈ Ioo (1/4 : ℝ) 13 :=
    ⟨lt_of_lt_of_le (by norm_num) radial.1,lt_of_le_of_lt radial.2 (by norm_num)⟩
  have atAngle := presented_ray_trace_value model positive regular inside valid bound rot (budget time label valid)
  have atZero := presented_ray_trace_value model positive regular inside valid (angle := 0) (by norm_num) rot (budget time label valid)
  rw [atAngle,atZero]
  exact SlabRayIncrementAlgebra.increment _ bound (budget time label valid)

end Cartan.Proof
