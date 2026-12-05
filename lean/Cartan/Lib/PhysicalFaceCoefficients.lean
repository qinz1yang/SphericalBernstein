import Cartan.Lib.FaceBoxAverages
import Cartan.Lib.PhysicalFaceCoordinates

noncomputable section

open Set Matrix
open scoped Matrix

namespace Cartan.PhysicalFaceCoefficients

open PhysicalChamberForms PhysicalFaceCoordinates FaceBoxAverages

theorem coord_inside {parts : ℕ} (row : Fin parts) {time scale : ℝ} (ht : time ∈ Ioo 0 1)
    (hs : 0 < scale) : coord scale parts row time ∈ Ioo 0 (scale * (Real.pi/4)) := by
  have hn : 0 < (parts : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt row.isLt)
  have hr : (row.val : ℝ) + 1 ≤ parts := by exact_mod_cast row.isLt
  have left : 0 < (row.val + time) / (parts : ℝ) := div_pos (add_pos_of_nonneg_of_pos (by positivity) ht.1) hn
  have right : (row.val + time) / (parts : ℝ) < 1 := (div_lt_one hn).mpr (by linarith [ht.2])
  exact ⟨mul_pos hs (Real.arctan_pos.mpr left), mul_lt_mul_of_pos_left
    (Real.arctan_one ▸ Real.arctan_strictMono right) hs⟩

theorem point_inside {dim : ℕ} (cell : Cell (.physical dim)) : MapsTo (fun pair : Point =>
    point cell pair.1 pair.2) box chamber := by
  intro pair inside
  obtain ⟨ht, ha⟩ := inside
  have hr := coord_inside (parts := 512) cell.row ht (by norm_num : (0 : ℝ) < 2)
  have hc := coord_inside (parts := 128) cell.col ha (by norm_num : (0 : ℝ) < 2/3)
  rw [show 2 * (Real.pi/4) = Real.pi/2 by ring] at hr
  rw [show (2/3) * (Real.pi/4) = Real.pi/6 by ring] at hc
  exact ⟨hr, hc⟩

theorem coefficients_continuous {dim : ℕ} {center : PhysicalCenter} (regular : ChamberBounds dim center)
    (cell : Cell (.physical dim)) (alpha shift : ℝ) :
    let field := physicalCellForm dim center alpha shift cell
    ContinuousOn (fun pair : Point => (field pair.1 pair.2).principal) box ∧
      ContinuousOn (fun pair : Point => (field pair.1 pair.2).potential) box := by
  let loc (pair : Point) := point cell pair.1 pair.2
  let geom (pair : Point) := geometry dim center (loc pair).1 (loc pair).2
  let radial (pair : Point) := jac 2 512 cell.row pair.1
  let angular (pair : Point) := 2 / (3 * 128 * (1 + ((cell.col.val + pair.2) / 128)^2))
  let fac (pair : Point) := (geom pair).density * radial pair * angular pair / cell.weight pair.1 pair.2
  let expression (pair : Point) (vel : Coords 2) (value : ℝ) := fac pair * (quadratic (geom pair).metric⁻¹
      ![vel 0 / radial pair, vel 1 / angular pair] - (alpha * (geom pair).potential + shift) * value^2)
  have continuous_loc : Continuous loc := ((coord_continuous ..).comp continuous_fst).prodMk
    ((coord_continuous ..).comp continuous_snd)
  obtain ⟨hd, hm, hp⟩ := regular.regular
  have density_reg : ContinuousOn (fun pair => (geom pair).density) box :=
    hd.comp continuous_loc.continuousOn (point_inside cell)
  have mass_reg : ContinuousOn (fun pair => (geom pair).potential) box :=
    hp.comp continuous_loc.continuousOn (point_inside cell)
  have matrix_reg : ContinuousOn (fun pair => (geom pair).metric⁻¹) box :=
    hm.comp continuous_loc.continuousOn (point_inside cell)
  have rc : Continuous radial := (jac_continuous 2 (by decide) _).comp continuous_fst
  have ac : Continuous angular := by unfold angular; fun_prop (disch := first | positivity | intro _; positivity)
  have rn (pair : Point) : radial pair ≠ 0 := by dsimp [radial, jac]; positivity
  have an (pair : Point) : angular pair ≠ 0 := by dsimp [angular]; positivity
  have fc : ContinuousOn fac box := ((density_reg.mul rc.continuousOn).mul ac.continuousOn).div
    (weight cell).property.1 (fun pair inside => (weight_pos cell inside).ne')
  have expression_reg (vel : Coords 2) (value : ℝ) : ContinuousOn (fun pair => expression pair vel value) box := by
    let speeds (pair : Point) : Coords 2 := ![vel 0 / radial pair, vel 1 / angular pair]
    have speed_reg (index : Fin 2) : Continuous (fun pair => speeds pair index) := by
      fin_cases index
      · exact continuous_const.div rc rn
      · exact continuous_const.div ac an
    apply fc.mul
    apply ContinuousOn.sub _ (((continuousOn_const.mul mass_reg).add continuousOn_const).mul continuousOn_const)
    change ContinuousOn (fun pair => ∑ first, speeds pair first * ∑ second,
      (geom pair).metric⁻¹ first second * speeds pair second) box
    exact continuousOn_finsetSum Finset.univ fun first _ => (speed_reg first).continuousOn.mul
      (continuousOn_finsetSum Finset.univ fun second _ => (continuousOn_pi.mp (continuousOn_pi.mp matrix_reg first) second).mul
        (speed_reg second).continuousOn)
  constructor
  · apply continuousOn_pi'
    intro first
    apply continuousOn_pi'
    intro second
    exact (((expression_reg (Pi.single first 1 + Pi.single second 1) 0).sub
      (expression_reg (Pi.single first 1) 0)).sub (expression_reg (Pi.single second 1) 0)).div_const 2
  · exact (expression_reg 0 1).neg

theorem inv_entry_le {matrix : SqMat 2} (positive : matrix.PosDef) (variance : ℝ)
    (upper : ∀ vec, quadratic matrix⁻¹ vec ≤ variance * ∑ idx, vec idx ^ 2 / (1/2 : ℝ))
    (row col : Fin 2) : |matrix⁻¹ row col| ≤ 2 * variance := by
  let inv := matrix⁻¹
  have diagonal (idx : Fin 2) : 0 ≤ inv idx idx := by
    have h := positive.inv.posSemidef.dotProduct_mulVec_nonneg (Pi.single idx (1 : ℝ))
    simpa [inv, star_trivial, mulVec_single_one, single_one_dotProduct] using h
  have bound (idx : Fin 2) : inv idx idx ≤ 2 * variance := by
    have h := upper (Pi.single idx 1)
    fin_cases idx <;> simpa [quadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Pi.single_apply, inv, mul_comm] using h
  have cs := positive.inv.star_dotProduct_mulVec_mul_le (Pi.single row (1 : ℝ)) (Pi.single col (1 : ℝ))
  simp only [star_trivial, mulVec_single_one, single_one_dotProduct] at cs
  have product := mul_le_mul (bound row) (bound col) (diagonal col) ((diagonal row).trans (bound row))
  change inv row col * inv row col ≤ inv row row * inv col col at cs
  have abs_sq := sq_abs (inv row col)
  change |inv row col| ≤ 2 * variance
  nlinarith only [cs.trans product, abs_sq, abs_nonneg (inv row col), (diagonal row).trans (bound row)]

theorem dual_entry_regular {dim : ℕ} {center : PhysicalCenter} (regular : ChamberBounds dim center)
    (cell : Cell (.physical dim)) (alpha shift : ℝ) (bounds : LocalBounds)
    (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) (row col : Fin 2) :
    (fun pair : Point => (physicalCellForm dim center alpha shift cell pair.1 pair.2).principal⁻¹ row col) ∈ algebra := by
  let field := physicalCellForm dim center alpha shift cell
  have reg := (coefficients_continuous regular cell alpha shift).1
  have invreg : ContinuousOn (fun pair : Point => (field pair.1 pair.2).principal⁻¹) box := by
    intro pair inside
    have pd := (valid.1 pair.1 pair.2 inside).1
    apply (continuousAt_matrix_inv _ _).comp_continuousWithinAt (reg pair inside)
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ pd.det_pos.ne'
  refine ⟨continuousOn_pi.mp (continuousOn_pi.mp invreg row) col, 2 * bounds.variance, ?_⟩
  intro pair inside
  obtain ⟨pd, _, _, upper⟩ := valid.1 pair.1 pair.2 inside
  exact inv_entry_le pd bounds.variance (by simpa using upper) row col

theorem potential_regular {dim : ℕ} {center : PhysicalCenter} (regular : ChamberBounds dim center)
    (cell : Cell (.physical dim)) (alpha shift : ℝ) (bounds : LocalBounds)
    (valid : bounds.valid cell (physicalCellForm dim center alpha shift cell)) :
    (fun pair : Point => (physicalCellForm dim center alpha shift cell pair.1 pair.2).potential) ∈ algebra := by
  obtain ⟨size, bound⟩ := valid.2.1
  exact ⟨(coefficients_continuous regular cell alpha shift).2, size, fun pair inside => (bound _ _ inside).1⟩

end Cartan.PhysicalFaceCoefficients
