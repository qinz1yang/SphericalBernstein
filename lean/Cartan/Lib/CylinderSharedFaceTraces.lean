import Cartan.Lib.CylinderFluxInterpolation
import Cartan.Lib.CylinderSquareIntegration

noncomputable section

namespace Cartan.CylinderSharedFaceTraces

open MovingWindowForms CylinderCellPullback CylinderFluxInterpolation CylinderSquareIntegration
open CylinderMassTransport CylinderChamberDensity

def traceX (param ref upper : ℝ) (flux : Flux) (test : Folded.chamberTests) (face : Fin 257) (col : Fin 56) :=
  ∫ angle in (0:ℝ)..1, rho col angle * xFace param ref upper flux col face *
    lift param ref test (gridX upper face.val 0, gridZ col angle) ^ 2

def traceZ (param ref upper : ℝ) (flux : Flux) (test : Folded.chamberTests) (row : Fin 256) (face : Fin 57) :=
  ∫ time in (0:ℝ)..1, bare ref upper row time * zFace flux row face *
    lift param ref test (gridX upper row time, gridZ face.val 0) ^ 2

theorem xBoundary_eq {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (flux : Flux)
    (cell : Cell .cylinder) (test : Folded.chamberTests) : xBoundary param ref upper flux cell test =
    traceX param ref upper flux test cell.row.succ cell.col - traceX param ref upper flux test cell.row.castSucc cell.col := by
  have hc := (vx_cont param ref upper flux cell).mul ((cellHeight_cont hp hr upper cell test).pow 2)
  unfold xBoundary
  rw [intervalIntegral.integral_sub]
  · simp only [vx_one, vx_zero, traceX, cellHeight_eq, site, gridX, Fin.val_succ, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one, add_zero]
  · exact (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hc.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _

theorem zBoundary_eq {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (flux : Flux)
    (cell : Cell .cylinder) (test : Folded.chamberTests) : zBoundary param ref upper flux cell test =
    traceZ param ref upper flux test cell.row cell.col.succ - traceZ param ref upper flux test cell.row cell.col.castSucc := by
  have hc := (vz_cont hr upper flux cell).mul ((cellHeight_cont hp hr upper cell test).pow 2)
  unfold zBoundary
  rw [intervalIntegral.integral_sub]
  · simp only [vz_one, vz_zero, traceZ, cellHeight_eq, site, gridZ, Fin.val_succ, Fin.val_castSucc,
      Nat.cast_add, Nat.cast_one, add_zero]
  · exact (hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
  · exact (hc.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

theorem traceX_last (param ref upper : ℝ) (flux : Flux) (test : Folded.chamberTests) (col : Fin 56) :
    traceX param ref upper flux test (Fin.last 256) col = 0 := by
  simp [traceX, xFace]

theorem traceZ_zero (param ref upper : ℝ) (flux : Flux) (test : Folded.chamberTests) (row : Fin 256) :
    traceZ param ref upper flux test row 0 = 0 := by simp [traceZ, zFace]

theorem traceZ_last (param ref upper : ℝ) (flux : Flux) (test : Folded.chamberTests) (row : Fin 256) :
    traceZ param ref upper flux test row (Fin.last 56) = 0 := by simp [traceZ, zFace]

def leftDensity (upper : ℝ) (test : Folded.chamberTests) (label : ℝ) :=
  Real.cos (3 * label) * test.val (start upper, label) ^ 2

def leftWeight (param upper : ℝ) := tailExponent upper / 4 * timeWeight param (start upper)

theorem traceX_zero {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ)
    (flux : Flux) (test : Folded.chamberTests) (col : Fin 56) :
    traceX param ref upper flux test 0 col = -leftWeight param upper *
      ∫ angle in (0:ℝ)..1, stepZ * leftDensity upper test (gridZ col.val angle) := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro angle _
  simp only [rho, xFace, ↓reduceIte, Fin.val_zero, Nat.cast_zero, gridX, add_zero, mul_zero,
    lift, leftWeight, leftDensity]
  have hw := (CylinderTailWeight.mass_rate hp (start upper)).symm
  rw [hw, ← mass_mul_scale_sq hp hr (start upper)]; ring

theorem boundary_sum {param ref : ℝ} (hp : 0 ≤ param) (hr : 0 ≤ ref) (upper : ℝ) (flux : Flux)
    (test : Folded.chamberTests) : (∑ cell : Cell .cylinder, (xBoundary param ref upper flux cell test +
      zBoundary param ref upper flux cell test)) = leftWeight param upper *
        ∫ label in (0:ℝ)..(Real.pi / 6), leftDensity upper test label := by
  have htest := (test_properties test).1.continuous
  have hleft : Continuous (leftDensity upper test) := by unfold leftDensity; fun_prop
  let xtrace := traceX param ref upper flux test
  let ztrace := traceZ param ref upper flux test
  have angular (row : Fin 256) : ∑ col : Fin 56, (ztrace row col.succ - ztrace row col.castSucc) = 0 := by
    rw [sum_faces (ztrace row)]; unfold ztrace; rw [traceZ_last, traceZ_zero, sub_zero]
  have radial (col : Fin 56) : ∑ row : Fin 256, (xtrace row.succ col - xtrace row.castSucc col) =
      leftWeight param upper * ∫ angle in (0:ℝ)..1, stepZ * leftDensity upper test (gridZ col.val angle) := by
    rw [sum_faces (fun face => xtrace face col)]; unfold xtrace; rw [traceX_last, traceX_zero hp hr]
    ring
  rw [cells_sum]
  simp_rw [xBoundary_eq hp hr, zBoundary_eq hp hr, Finset.sum_add_distrib]
  change (∑ row : Fin 256, ∑ col : Fin 56, (xtrace row.succ col - xtrace row.castSucc col)) +
      (∑ row : Fin 256, ∑ col : Fin 56, (ztrace row col.succ - ztrace row col.castSucc)) = _
  simp_rw [angular]; rw [Finset.sum_const_zero, add_zero, Finset.sum_comm]
  simp_rw [radial]; rw [← Finset.mul_sum]
  have hgrid := partition_interval hleft 0 stepZ 56
  have hz : stepZ * (56 : ℝ) = Real.pi / 6 := by unfold stepZ CylinderWindowFlux.angularWidth; ring
  simp only [zero_add, Nat.cast_ofNat, hz] at hgrid
  exact congrArg (fun val => leftWeight param upper * val) hgrid

end Cartan.CylinderSharedFaceTraces
