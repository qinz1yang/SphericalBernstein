import Cartan.Lib.CylinderNodalTests
import Cartan.Lib.CylinderNodalTiling
import Cartan.Lib.CylinderNodalPolarization

noncomputable section

open Set Filter Topology

namespace Cartan.CylinderNodalJets

open CylinderNodalGrid CylinderNodalTests CylinderNodalTiling CylinderRadialConjugation CylinderNodalPolarization

def unitJet (cell : Cell .cylinder) (node : Fin 14280) (time angle : ℝ) : Jet :=
  (![slope (rowNode node) cell.row.val * shape (colNode node) cell.col.val angle,
      shape (rowNode node) cell.row.val time * slope (colNode node) cell.col.val], trialHat cell node time angle)

def transform (param ref upper radial : ℝ) (jet : Jet) : Jet :=
  (![timeRate param radial * (jet.1 0 / width upper - transport param ref radial * jet.2),
      jet.1 1 / height], jet.2)

def atPhysical (upper : ℝ) (cell : Cell .cylinder) (node : Fin 14280) (pos : ℝ × ℝ) :=
  unitJet cell node (localCoord (start upper) (width upper) cell.row.val pos.1)
    (localCoord 0 height cell.col.val pos.2)

def physicalJet (param ref upper : ℝ) (cell : Cell .cylinder) (node : Fin 14280) (pos : ℝ × ℝ) : Jet :=
  scale param ref pos.1 • transform param ref upper pos.1 (atPhysical upper cell node pos)

def testJet (param : ℝ) (test : ℝ × ℝ → ℝ) (pos : ℝ × ℝ) : Jet :=
  (![timeRate param pos.1 * deriv (fun radial => test (radial, pos.2)) pos.1,
    deriv (fun angle => test (pos.1, angle)) pos.2], test pos)

theorem hat_derivs (cell : Cell .cylinder) (node : Fin 14280) (time angle : ℝ) :
    (fun axis => derivAxis axis (trialHat cell node) time angle) = (unitJet cell node time angle).1 := by
  funext axis
  fin_cases axis
  · exact ((shape_deriv (rowNode node) cell.row.val time).mul_const (shape (colNode node) cell.col.val angle)).deriv
  · exact ((shape_deriv (colNode node) cell.col.val angle).const_mul (shape (rowNode node) cell.row.val time)).deriv

private theorem tent_local (origin : ℝ) {step : ℝ} (hs : 0 < step) (node index : ℕ) {pos : ℝ}
    (hp : pos ∈ spanAt origin step index) : tent origin step node pos = shape node index (localCoord origin step index pos) := by
  have h := tent_point origin hs.ne' node index (Ioo_subset_Icc_self ((local_mem origin hs index).mp hp))
  rwa [point_local origin hs.ne'] at h

private theorem tent_deriv (origin : ℝ) {step : ℝ} (hs : 0 < step) (node index : ℕ) {pos : ℝ}
    (hp : pos ∈ spanAt origin step index) : HasDerivAt (tent origin step node) (slope node index / step) pos := by
  have hh := ((shape_deriv node index _).comp pos ((((hasDerivAt_id' pos).sub_const origin).div_const step).sub_const (index : ℝ)))
  refine (hh.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [isOpen_Ioo.mem_nhds hp] with arg harg
  exact tent_local origin hs node index harg

theorem continuous_physicalJet {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (upper : ℝ)
    (cell : Cell .cylinder) (node : Fin 14280) : Continuous (physicalJet param ref upper cell node) := by
  have hs (node index : ℕ) : Continuous (shape node index) := continuous_iff_continuousAt.mpr
    fun coord => (shape_deriv node index coord).continuousAt
  have hc := (scale_contDiff hparam href).continuous
  have hx (par : ℝ) (hp : 0 ≤ par) (arg : ℝ) : Real.exp (2 * arg) + par ≠ 0 := by positivity
  have htrans : Continuous (transport param ref) := by unfold transport; fun_prop (disch := intros; positivity)
  unfold physicalJet transform atPhysical unitJet
  simp only [shape_nodeHat, rowNode, colNode]
  unfold localCoord timeRate
  fun_prop (disch := intros; positivity)

private theorem basis_derivatives {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (upper : ℝ)
    (cell : Cell .cylinder) (node : Fin 14280) (pos : ℝ × ℝ) (hp : pos ∈ box upper cell) :
    let jet := atPhysical upper cell node pos
    let scalar := scale param ref pos.1
    HasDerivAt (fun radial => basisHeight param ref upper node (radial, pos.2))
      (scalar * (jet.1 0 / width upper - transport param ref pos.1 * jet.2)) pos.1 ∧
    HasDerivAt (fun angle => basisHeight param ref upper node (pos.1, angle))
      (scalar * (jet.1 1 / height)) pos.2 ∧ basisHeight param ref upper node pos = scalar * jet.2 := by
  have hx := tent_local _ (width_pos upper) (rowNode node) _ hp.1
  have hz := tent_local 0 height_pos (colNode node) _ hp.2
  have hx' := tent_deriv _ (width_pos upper) (rowNode node) _ hp.1
  have hz' := tent_deriv 0 height_pos (colNode node) _ hp.2
  simp only [rowNode, colNode] at hx hz
  dsimp only
  refine ⟨(((scale_hasDerivAt hparam href pos.1).mul hx').mul_const (tent 0 height (colNode node) pos.2)).congr_deriv ?_,
    (hz'.const_mul (scale param ref pos.1 * tent (start upper) (width upper) (rowNode node) pos.1)).congr_deriv ?_, ?_⟩
  all_goals simp only [atPhysical, unitJet, basisHeight, shape_nodeHat,
    Matrix.cons_val_zero, Matrix.cons_val_one, hx, hz, rowNode, colNode]; ring

set_option maxRecDepth 65536 in
theorem testJet_inside {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (upper : ℝ)
    (cell : Cell .cylinder) (coeff : Coords 14280) (pos : ℝ × ℝ) (hp : pos ∈ box upper cell) :
    testJet param (trialMap hparam href upper coeff).val pos =
      ∑ node, coeff node • physicalJet param ref upper cell node pos := by
  have jet := basis_derivatives hparam href upper cell
  have hx := HasDerivAt.fun_sum (u := Finset.univ) (fun (node : Fin 14280) _ =>
    ((jet node pos hp).1.const_mul (coeff node)))
  have hz := HasDerivAt.fun_sum (u := Finset.univ) (fun (node : Fin 14280) _ =>
    ((jet node pos hp).2.1.const_mul (coeff node)))
  ext axis
  · have ha : axis = 0 ∨ axis = 1 := by omega
    rcases ha with h | h <;> subst axis
    · simp only [testJet, Matrix.cons_val_zero, trialMap_apply, hx.deriv, Finset.mul_sum, Prod.fst_sum,
        Finset.sum_apply, physicalJet, transform, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp only [testJet, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons, trialMap_apply, hz.deriv, Prod.fst_sum,
        Finset.sum_apply, physicalJet, transform, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  · simp only [testJet, trialMap_apply, Prod.snd_sum, physicalJet, transform, Prod.smul_snd, smul_eq_mul]
    exact Finset.sum_congr rfl fun node _ => by rw [(jet node pos hp).2.2]

theorem testJet_tail {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (upper : ℝ)
    (coeff : Coords 14280) (pos : ℝ × ℝ) (hout : pos.1 < start upper ∨ lastX upper < pos.1) :
    testJet param (trialMap hparam href upper coeff).val pos = 0 := by
  let region := Iio (start upper) ∪ Ioi (lastX upper)
  have hop : IsOpen region := isOpen_Iio.union isOpen_Ioi
  have hm : pos.1 ∈ region := hout
  have hz {radial : ℝ} (hr : radial ∈ region) (angle : ℝ) :
      (trialMap hparam href upper coeff).val (radial, angle) = 0 := by
    rw [trialMap_apply]
    apply Finset.sum_eq_zero
    intro node _
    rw [basisHeight, radial_outside upper node (hr.imp le_of_lt le_of_lt)]; ring
  have hdx : (fun radial => (trialMap hparam href upper coeff).val (radial, pos.2)) =ᶠ[𝓝 pos.1] (fun _ => 0) := by
    filter_upwards [hop.mem_nhds hm] with radial hr using hz hr _
  have hdz : (fun angle => (trialMap hparam href upper coeff).val (pos.1, angle)) = (fun _ => 0) :=
    funext (hz hm)
  ext axis
  · fin_cases axis <;> simp [testJet, hdx.deriv_eq, hdz, hz hm pos.2]
  · simp only [testJet, hz hm pos.2]; rfl

end Cartan.CylinderNodalJets
