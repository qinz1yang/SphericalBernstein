import Cartan.Lib.FoldedCoreSlabTraceForm
import Cartan.Lib.AngularCylinderAdaptedTrace
import Cartan.Lib.SlabPresentedMeridianEntries
import Cartan.Lib.SlabPresentedOrbitEntries
import Cartan.Lib.FoldedBracketingCoefficients
import Cartan.Proof.folded_slab_fitted_force_margin
import Cartan.Proof.folded_slab_weighted_center_stability
import Cartan.Proof.folded_slab_zero_ray_conversion
import Cartan.Lib.FoldedCoreSlabAdjacentSlices

noncomputable section

open Set
open scoped InnerProductSpace

namespace Cartan.FoldedCoreSlabCenterForm

open Folded FoldedCoreSlab AngularCylinder FoldedSlabTraceCoordinates FoldedChamberHessianFiber
open PresentedSlabRayFrame SlabPresentedMeridianEntries SlabPresentedOrbitEntries CoreSlabMeridianRates
open FoldedSlabDistanceFrame SharpContinuation

set_option maxHeartbeats 1000000 in
theorem center_trace {sectionMap : Field (Vec 4)} {height : Field ℝ} {graph : LevelGraph 6}
    {param time label : ℝ} (model : Presents param sectionMap height graph) (positive : 0 < param)
    (regular : Regular (sectionSlice sectionMap)) (band : Real.exp time ∈ Ioo (1 / 4 : ℝ) 13)
    (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) (rotation : FoldedBindingDisk.Rotation)
    (budget : (dataAt (sectionSlice sectionMap) param time label).WithinBudget) :
    rayTrace param sectionMap graph time label 0 rotation = FoldedZeroRayCalculus.traceJet (sectionSlice sectionMap) param time label := by
  let points := sectionSlice sectionMap
  let pos := site points param time label 0 rotation
  let sl := measureSlice points param time label
  let normal := unitRay points time label 0 rotation
  let principal := axes points time label rotation
  let field := fderiv ℝ (grad graph.distance) pos
  have frame := regular_frame regular param time inside
  have facts := ray_values model band inside (angle := 0) (by norm_num) rotation
  obtain ⟨nn,pn,tp,tn,_⟩ := placed_frame frame 0 rotation
  have pp : ⟪pos.2,pos.2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, show ‖pos.2‖ = 1 from facts.2.1, one_pow]
  have px : ∀ idx, ⟪principal idx,pos.2⟫_ℝ = 0 := Fin.cases tp (fun pole => SlabPrincipalOrbitRates.off_place ..)
  have nx : ∀ idx, ⟪principal idx,normal⟫_ℝ = 0 := Fin.cases tn (fun pole => SlabPrincipalOrbitRates.off_place ..)
  have trace := parallelTrace_adapted graph.distance pos (radialDrift param) sl.speed normal principal
    (distance_gradient model positive regular band inside (by norm_num) rotation) pp nn pn px nx (axes_orthonormal frame rotation)
  have meridian := meridian_entries model positive regular band inside (angle := 0) (by norm_num) rotation (by simp [stretchAt])
  have flux : ∀ index, pairing (field (0, principal index)) (0, principal index) = -sl.curv index := by
    refine Fin.cases ?_ (fun pole => ?_)
    · simpa only [principal, axes, Fin.cons_zero, stretchAt, Real.sin_zero, Real.cos_zero, mul_one,
        mul_zero, sub_zero, zero_add, div_one] using meridian.1
    · simpa only [principal, axes, Fin.cons_succ, stretchAt, Real.sin_zero, Real.cos_zero, mul_one,
        mul_zero, sub_zero, zero_add, div_one] using orbit_entry model positive regular band inside
          (angle := 0) (by norm_num) rotation budget pole
  change parallelTrace (radialDrift param) graph.distance pos = FoldedZeroRayCalculus.traceJet points param time label
  rw [trace, meridian.2]
  change -((-speedTime points param time label + slideAt points param time label 0 * (dataAt points param time label).gradient /
    stretchAt points param time label 0 0) / (1 + sl.speed ^ 2) + ∑ idx, pairing (field (0, principal idx)) (0, principal idx)) + _ = _
  simp_rw [flux]
  simp only [Finset.sum_neg_distrib, slideAt, stretchAt, Real.sin_zero, Real.cos_zero, mul_zero,
    zero_mul, sub_zero, div_one, one_mul, FoldedZeroRayCalculus.traceJet, dataAt, speedTime, derivAxis,
    ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, pos, site]
  have lengthNe : (measureSlice points param time label).length ≠ 0 := frame.positive.ne'
  dsimp only [sl]
  field_simp [lengthNe, show 1 + (measureSlice points param time label).speed ^ 2 ≠ 0 by positivity] <;> ring

theorem forms {moving : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (forces : compactForceBounds moving (parameter dim)) (tube : BufferedTube moving (parameter dim))
    (cylinder : CylinderBounds moving (parameter dim)) : FineCenters moving dim (fun rows _ =>
      let sectionMap := roundSection moving rows
      let points := sectionSlice sectionMap
      ∀ height graph, Presents (parameter dim) sectionMap height graph →
      ∀ logq, Real.exp logq ∈ Icc (1 / 3 : ℝ) 12 → ∀ label ∈ Ioo (0 : ℝ) (Real.pi / 6),
      ∀ angle : ℝ, |angle| ≤ 1 / 2 ^ 23 → parallelFormBound (dataAt points (parameter dim) logq label)
        (timeEntry points (parameter dim) logq label) angle 51) := by
  let param := parameter dim
  have positive := (FoldedBracketingCoefficients.parameters dimension).1
  obtain ⟨bound, margin, fitted⟩ := Proof.folded_slab_fitted_force_margin moving dim dimension forces tube cylinder
  have stable := Proof.folded_slab_weighted_center_stability moving dim dimension tube cylinder _ (sub_pos.mpr margin)
  have convertAt := Proof.folded_slab_zero_ray_conversion moving dim dimension tube cylinder
  have coeff := FoldedHessianPreparedCoefficients.prepared_coefficients moving dim dimension tube cylinder 1 zero_lt_one
  obtain ⟨cut, cutPos, common⟩ := stable.and (convertAt.and coeff)
  refine ⟨cut, cutPos, ?_⟩
  intro rows force ready sectionMap points height graph model logq radial label valid angle small
  obtain ⟨near, physical, _, regular, _, budgets⟩ := common rows force ready
  have band : Real.exp logq ∈ Ioo (1 / 4 : ℝ) 13 := ⟨lt_of_lt_of_le (by norm_num) radial.1, lt_of_le_of_lt radial.2 (by norm_num)⟩
  have bounded : timeAt param logq ∈ timeStrip param (1 / 3) 12 := by
    change radialVariable param (timeAt param logq) ∈ Icc (1 / 3 : ℝ) 12
    rwa [FoldedCoreSlabAdjacentSlices.radius_time positive]
  apply FoldedCoreSlabTraceForm.form_of_traceJet (budgets logq label valid) small (radialDrift_buffer_le positive.le bounded)
  rw [← center_trace model positive regular band valid 1 (budgets logq label valid), physical height graph model logq radial label valid 1]
  let actual := weightedCenter dim param sectionMap logq label
  let reference := weightedCenter dim param (roundSection moving (fittedRows moving param)) logq label
  change |actual| ≤ _
  have compare : |actual - reference| ≤ 1 / 2 ^ 30 - bound := near logq radial label valid
  have orig : |reference| ≤ bound := fitted logq radial label valid
  calc
    |actual| = |(actual - reference) + reference| := by rw [sub_add_cancel]
    _ ≤ |actual - reference| + |reference| := abs_add_le _ _
    _ ≤ (1 / 2 ^ 30 - bound) + bound := add_le_add compare orig
    _ = _ := sub_add_cancel _ _

end Cartan.FoldedCoreSlabCenterForm
