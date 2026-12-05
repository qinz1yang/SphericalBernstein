import Cartan.Lib.FoldedCayleyMatrixScalarChart

noncomputable section

open Matrix
open scoped Matrix.Norms.Frobenius

namespace Cartan.CayleySourceHemisphere

open BindingCayleyColumns FoldedCayleyMatrixScalarChart

theorem smooth_at_center (time label height : ℝ) :
    ContDiffAt ℝ 3 sourceChart (center time label height) := by
  let base := center time label height
  have entries {field : Coords 6 → Mat}
      (reg : ∀ row col, ContDiffAt ℝ 3 (fun coord => field coord row col) base) :
      ContDiffAt ℝ 3 field base := by
    let pack : (Fin 3 → Fin 3 → ℝ) →L[ℝ] Mat :=
      (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
    exact pack.contDiff.contDiffAt.comp (f := fun coord row col => field coord row col) base
      (contDiffAt_pi.mpr fun row => contDiffAt_pi.mpr (reg row))
  have skewReg : ContDiffAt ℝ 3 skewOf base := by
    apply entries
    intro row col
    fin_cases row <;> fin_cases col <;> simp [skewOf] <;> fun_prop
  have zeroSkew : skewOf base = 0 := by
    ext row col
    fin_cases row <;> fin_cases col <;> simp [skewOf, base, center]
  let rotation := fun coord => cayley (skewOf coord)
  have rotReg : ContDiffAt ℝ 3 rotation base := by
    apply ((contDiffAt_const (c := (1 : Mat))).add skewReg).mul
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    apply ContDiffAt.comp (g := Ring.inverse) (f := fun coord => (1 : Mat) - skewOf coord) base _
      ((contDiffAt_const (c := (1 : Mat))).sub skewReg)
    simpa only [zeroSkew, sub_zero, Units.val_one] using
      (contDiffAt_ringInverse (𝕜 := ℝ) (n := 3) (1 : Matˣ))
  let diagonal := fun coord : Coords 6 => diagonalOf !₂[Real.cos (coord 1), Real.sin (coord 1), 0]
  have diagReg : ContDiffAt ℝ 3 diagonal base := by
    apply entries
    intro row col
    fin_cases row <;> fin_cases col <;> simp [diagonal, diagonalOf, frameMatrix] <;> fun_prop
  have trReg : ContDiffAt ℝ 3 (fun coord => (rotation coord)ᵀ) base :=
    (Matrix.transposeLinearEquiv (Fin 3) (Fin 3) ℝ ℝ).toLinearMap.toContinuousLinearMap.contDiff.contDiffAt.comp base rotReg
  have sampleReg : ContDiffAt ℝ 3 (fun coord =>
      observe (rotation coord * diagonal coord * (rotation coord)ᵀ, 0)) base :=
    observe.contDiff.contDiffAt.comp base (((rotReg.mul diagReg).mul trReg).prodMk contDiffAt_const)
  apply contDiffAt_pi.mpr
  intro slot
  fin_cases slot <;> first | exact (contDiffAt_piLp 2).mp sampleReg _ | exact contDiffAt_apply ℝ ℝ _ base

end Cartan.CayleySourceHemisphere
