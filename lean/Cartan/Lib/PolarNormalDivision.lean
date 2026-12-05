import Mathlib

noncomputable section

open Filter Asymptotics
open scoped Topology

namespace Cartan.PolarNormalDivision

theorem continuousAt_filled_div {Space : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    {flux normal : Space → ℝ} {point : Space} (coord : Space →L[ℝ] ℝ) (direction : Space)
    (unitCoord : coord direction = 1) (smooth : ContDiffAt ℝ 1 flux point)
    (normalCont : ContinuousAt normal point) (value : normal point = fderiv ℝ flux point direction)
    (vanishes : ∀ᶠ base in 𝓝 point, coord base = 0 → flux base = 0) :
    ContinuousAt (fun base => if coord base = 0 then normal base else flux base / coord base) point := by
  by_cases onFace : coord point = 0
  · let project := fun base : Space => base - coord base • direction
    have near : Tendsto project (𝓝 point) (𝓝 point) := by
      have projectCont : ContinuousAt project point := by dsimp [project]; fun_prop
      have fixed : project point = point := by simp [project, onFace]
      simpa only [fixed] using projectCont.tendsto
    have zeroNear : ∀ᶠ base in 𝓝 point, flux (project base) = 0 := by
      filter_upwards [near.eventually vanishes] with base hbase
      exact hbase (by simp [project, unitCoord])
    let linear := fderiv ℝ flux point
    have strict := hasStrictFDerivAt_iff_isLittleO.mp (smooth.hasStrictFDerivAt (by norm_num))
    have remainder : (fun base => flux base - flux (project base) - coord base * linear direction)
        =o[𝓝 point] (fun base => coord base • direction) := by
      simpa [Function.comp_def, project, linear, map_smul, smul_eq_mul] using
        strict.comp_tendsto (tendsto_id.prodMk_nhds near)
    have bound : (fun base => coord base • direction) =O[𝓝 point] (fun base => coord base) :=
      isBigO_of_le' (c := ‖direction‖) _ (fun base => by simp [norm_smul, mul_comm])
    have quotient := (remainder.trans_isBigO bound).tendsto_div_nhds_zero
    have shifted : Tendsto (fun base =>
        (flux base - flux (project base) - coord base * linear direction) / coord base + normal point)
        (𝓝 point) (𝓝 (normal point)) := by
      simpa using quotient.add (tendsto_const_nhds (x := normal point))
    unfold ContinuousAt
    simp only [ite_eq_left onFace]
    refine (normalCont.tendsto.if' (p := fun base => coord base = 0) shifted).congr' ?_
    filter_upwards [zeroNear] with base hzero
    by_cases face : coord base = 0
    · simp [face]
    · simp only [ite_eq_right face, hzero, sub_zero, value]
      dsimp [linear]
      field_simp [face]
      ring
  · refine (smooth.continuousAt.div coord.continuous.continuousAt onFace).congr ?_
    filter_upwards [coord.continuous.continuousAt.eventually_ne onFace] with base outside
    simp [outside]

end Cartan.PolarNormalDivision
