import Cartan.Lib.PhysicalHolderJetBounds

noncomputable section

namespace Cartan.HolderFieldCalculus

open Set Filter PhysicalHolderAmbient PhysicalHolderJetBounds
open scoped ENNReal NNReal Topology

abbrev Fields (Space Value : Type*) [NormedAddCommGroup Space] [NormedSpace ℝ Space]
    [NormedAddCommGroup Value] [NormedSpace ℝ Value] := ContDiffHolderSpace (V := Space) (F := Value) 0 alpha

variable {Space Input Output : Type*} [NormedAddCommGroup Space] [NormedSpace ℝ Space]
  [NormedAddCommGroup Input] [NormedSpace ℝ Input] [NormedAddCommGroup Output] [NormedSpace ℝ Output]

def weight (x y : Space) := ‖x - y‖ ^ (alpha : ℝ)

omit [NormedSpace ℝ Space] in
theorem weight_nonneg (x y : Space) : 0 ≤ weight x y := Real.rpow_nonneg (norm_nonneg _) _

theorem oscillation (field : Fields Space Input) (x y : Space) :
    ‖field x - field y‖ ≤ ‖field‖ * weight x y := by
  have topBound := topSpatialJet_holderWith_restrict (C := ‖field‖₊)
    (by rw [eContDiffHolderGaugeOn_eq_ofReal_norm]; simp :
      eContDiffHolderGaugeOn 0 alpha univ (contDiffHolderSpaceFun field) ≤ ↑‖field‖₊)
  have eq := (HolderWith.restrict_iff.mp topBound).dist_le (mem_univ x) (mem_univ y)
  simpa only [dist_eq_norm, iteratedFDeriv_zero_eq_comp, Function.comp_apply, ← LinearIsometryEquiv.map_sub,
    LinearIsometryEquiv.norm_map, coe_nnnorm, weight] using eq

def pointEval (x : Space) : Fields Space Input →L[ℝ] Input :=
  ({toFun := fun field => field x, map_add' := fun _ _ => rfl,
    map_smul' := fun _ _ => rfl} : Fields Space Input →ₗ[ℝ] Input).mkContinuous 1
    fun field => by rw [one_mul]; exact norm_contDiffHolderSpace_apply_le field x

theorem pack_bounds {field : Space → Input} {bound : ℝ} (positive : 0 ≤ bound)
    (sup : ∀ x, ‖field x‖ ≤ bound) (osc : ∀ x y, ‖field x - field y‖ ≤ bound * weight x y) :
    ∃ packed : Fields Space Input, (∀ x, packed x = field x) ∧ ‖packed‖ ≤ 2 * bound := by
  let cap : ℝ≥0 := ⟨bound, positive⟩
  have holder : HolderWith cap alpha field := by
    intro x y
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg _) alpha.coe_nonneg, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul cap.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (osc x y)
  have jetHolder : HolderWith cap alpha (univ.domRestrict (iteratedFDeriv ℝ 0 field)) := by
    apply HolderWith.restrict_iff.mpr
    intro x _ y _
    rw [iteratedFDeriv_zero_eq_comp]
    simpa only [Function.comp_apply, LinearIsometryEquiv.edist_map] using holder x y
  have gauge := eContDiffHolderGaugeOn_le (k := 0) (fun _ => cap) cap (fun j hj x _ => by
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rw [norm_iteratedFDeriv_zero]; exact sup x) jetHolder
  have small : eContDiffHolderGaugeOn 0 alpha univ field ≤ ((cap + cap : ℝ≥0) : ENNReal) := by simpa using gauge
  have cont := holder.continuous (by apply NNReal.coe_lt_coe.mp; change (0 : ℝ) < 1 / 8; norm_num)
  let packed : Fields Space Input := ⟨field, ⟨⟨fun x _ => (contDiff_zero.mpr cont).contDiffAt,
    jetHolder.memHolder⟩, ne_top_of_le_ne_top ENNReal.coe_ne_top small⟩⟩
  refine ⟨packed, fun _ => rfl, ?_⟩
  change (eContDiffHolderGaugeOn 0 alpha univ field).toReal ≤ 2 * bound
  rw [two_mul]
  exact ENNReal.toReal_mono ENNReal.coe_ne_top small

theorem norm_bound (field : Fields Space Input) {bound : ℝ} (positive : 0 ≤ bound)
    (sup : ∀ x, ‖field x‖ ≤ bound) (osc : ∀ x y, ‖field x - field y‖ ≤ bound * weight x y) :
    ‖field‖ ≤ 2 * bound := by
  obtain ⟨packed, eq, h⟩ := pack_bounds positive sup osc
  exact (contDiffHolderSpace_ext eq : packed = field) ▸ h

def pack {field : Space → Input} {bound : ℝ} (positive : 0 ≤ bound)
    (sup : ∀ x, ‖field x‖ ≤ bound) (osc : ∀ x y, ‖field x - field y‖ ≤ bound * weight x y) : Fields Space Input :=
  ⟨field, by obtain ⟨packed, eq, _⟩ := pack_bounds positive sup osc; exact (funext eq : packed.val = field) ▸ packed.property⟩

theorem norm_pack_le {field : Space → Input} {bound : ℝ} (positive : 0 ≤ bound)
    (sup : ∀ x, ‖field x‖ ≤ bound) (osc : ∀ x y, ‖field x - field y‖ ≤ bound * weight x y) :
    ‖pack positive sup osc‖ ≤ 2 * bound := norm_bound _ positive sup osc

def applyField (coeff : Fields Space (Input →L[ℝ] Output)) (arg : Fields Space Input) : Fields Space Output :=
  pack (field := fun x => coeff x (arg x)) (bound := 2 * ‖coeff‖ * ‖arg‖) (by positivity) (fun x => by
    have bound := (coeff x).le_opNorm_of_le (norm_contDiffHolderSpace_apply_le arg x)
    nlinarith [mul_le_mul_of_nonneg_right (norm_contDiffHolderSpace_apply_le coeff x) (norm_nonneg arg),
      mul_nonneg (norm_nonneg coeff) (norm_nonneg arg)]) (fun x y => by
    have separate : coeff x (arg x) - coeff y (arg y) = (coeff x - coeff y) (arg x) + coeff y (arg x - arg y) := by
      simp only [sub_apply, map_sub]; abel
    rw [separate]
    apply (norm_add_le ..).trans
    calc
      _ ≤ (‖coeff‖ * weight x y) * ‖arg‖ + ‖coeff‖ * (‖arg‖ * weight x y) := add_le_add
        (((coeff x - coeff y).le_opNorm_of_le (norm_contDiffHolderSpace_apply_le arg x)).trans
          (mul_le_mul_of_nonneg_right (oscillation coeff x y) (norm_nonneg _)))
        (((coeff y).le_opNorm_of_le (oscillation arg x y)).trans
          (mul_le_mul_of_nonneg_right (norm_contDiffHolderSpace_apply_le coeff y)
            (mul_nonneg (norm_nonneg _) (weight_nonneg x y))))
      _ = _ := by ring)

def applyOperator : Fields Space (Input →L[ℝ] Output) →L[ℝ] Fields Space Input →L[ℝ] Fields Space Output := by
  let bilinear : Fields Space (Input →L[ℝ] Output) →ₗ[ℝ] Fields Space Input →ₗ[ℝ] Fields Space Output :=
    LinearMap.mk₂ ℝ applyField (fun _ _ _ => contDiffHolderSpace_ext fun _ => rfl)
      (fun _ _ _ => contDiffHolderSpace_ext fun _ => rfl)
      (fun coeff left right => contDiffHolderSpace_ext fun x => (coeff x).map_add (left x) (right x))
      (fun scalar coeff arg => contDiffHolderSpace_ext fun x => (coeff x).map_smul scalar (arg x))
  apply bilinear.mkContinuous₂ 4
  intro coeff arg
  change ‖applyField coeff arg‖ ≤ _
  unfold applyField
  exact (norm_pack_le _ _ _).trans_eq (by ring)

end Cartan.HolderFieldCalculus
