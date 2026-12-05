import Cartan.Lib.CylinderNodalGrid
import Cartan.Lib.CylinderRadialConjugation

noncomputable section

open Set

namespace Cartan.CylinderNodalTests

open CylinderNodalGrid CylinderRadialConjugation MovingWindowForms

def rowNode (node : Fin 14280) := node.val / 56 + 1
def colNode (node : Fin 14280) := node.val % 56 + 1

def basisHeight (param ref upper : ℝ) (node : Fin 14280) (pos : ℝ × ℝ) : ℝ :=
  scale param ref pos.1 * tent (start upper) (width upper) (rowNode node) pos.1 *
    tent 0 height (colNode node) pos.2

theorem tent_lipschitz (origin : ℝ) {step : ℝ} (hs : 0 < step) (node : ℕ) :
    LipschitzWith (Real.toNNReal step⁻¹) (tent origin step node) := by
  apply LipschitzWith.max_const (f := fun pos : ℝ => 1 - |(pos - origin) / step - node|)
  rw [lipschitzWith_iff_dist_le_mul]
  intro first second
  simp only [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hs.le)]
  rw [show 1 - |(first - origin) / step - node| - (1 - |(second - origin) / step - node|) =
    |(second - origin) / step - node| - |(first - origin) / step - node| by ring]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  rw [show (second - origin) / step - node - ((first - origin) / step - node) =
    (second - first) / step by ring, abs_div, abs_of_pos hs, abs_sub_comm second first]
  exact le_of_eq (by ring)

private theorem product_lipschitz {Space : Type*} [PseudoMetricSpace Space] {first second : Space → ℝ}
    {kf kg af ag : NNReal} (hf : LipschitzWith kf first) (hg : LipschitzWith kg second)
    (bf : ∀ pos, |first pos| ≤ af) (bg : ∀ pos, |second pos| ≤ ag) :
    LipschitzWith (af * kg + ag * kf) (fun pos => first pos * second pos) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro pos other
  have hd := hg.dist_le_mul pos other
  have he := hf.dist_le_mul pos other
  simp only [Real.dist_eq] at hd he ⊢
  rw [show first pos * second pos - first other * second other =
    first pos * (second pos - second other) + second other * (first pos - first other) by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, NNReal.coe_add, NNReal.coe_mul]
  calc
    _ ≤ (af : ℝ) * (kg * dist pos other) + (ag : ℝ) * (kf * dist pos other) :=
      add_le_add (mul_le_mul (bf pos) hd (abs_nonneg _) af.coe_nonneg)
        (mul_le_mul (bg other) he (abs_nonneg _) ag.coe_nonneg)
    _ = _ := by ring

theorem tent_bound (origin step : ℝ) (node : ℕ) (pos : ℝ) : |tent origin step node pos| ≤ 1 := by
  unfold tent
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [abs_nonneg ((pos - origin) / step - node)]) zero_le_one

theorem radial_outside (upper : ℝ) (node : Fin 14280) {pos : ℝ}
    (hout : pos ≤ start upper ∨ point (start upper) (width upper) 256 0 ≤ pos) :
    tent (start upper) (width upper) (rowNode node) pos = 0 := by
  rcases hout with h | h
  · exact tent_zero_left _ (width_pos _) (Nat.le_add_left ..) h
  · apply tent_zero_right _ (width_pos _)
    apply le_trans _ h
    have hn : rowNode node + 1 ≤ 256 := by unfold rowNode; have := node.isLt; omega
    have hn' : (rowNode node : ℝ) + 1 ≤ 256 := by exact_mod_cast hn
    unfold point
    simp only [Nat.cast_ofNat, add_zero]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hn' (width_pos _).le) _

theorem basis_mem {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (upper : ℝ) (node : Fin 14280) :
    basisHeight param ref upper node ∈ lipschitzTests := by
  let left := start upper
  let right := point left (width upper) 256 0
  have hlr : left ≤ right := by dsimp [right, point]; have := width_pos upper; linarith
  let clip := projIcc left right hlr
  let factor (pos : ℝ × ℝ) := scale param ref (clip pos.1).val
  let hats (pos : ℝ × ℝ) := tent left (width upper) (rowNode node) pos.1 * tent 0 height (colNode node) pos.2
  have formula : basisHeight param ref upper node = fun pos => factor pos * hats pos := by
    funext pos
    by_cases hm : pos.1 ∈ Icc left right
    · simp [factor, hats, clip, projIcc_of_mem hlr hm, basisHeight, left, mul_assoc]
    · have hz := radial_outside upper node (pos := pos.1) (by
          change pos.1 ≤ left ∨ right ≤ pos.1; simp only [mem_Icc, not_and_or, not_le] at hm
          exact hm.imp le_of_lt le_of_lt)
      simp [basisHeight, hats, left, hz]
  apply Submodule.subset_span
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨bound, hb⟩ := (scale_contDiff hparam href).contDiffOn.exists_lipschitzOnWith
      one_ne_zero (convex_Icc left right) isCompact_Icc
    obtain ⟨mag, hmag⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((scale_contDiff hparam href).continuous.continuousOn (s := Icc left right))
    have hf : LipschitzWith _ factor := ((lipschitzOnWith_iff_restrict.mp hb).comp
      (LipschitzWith.projIcc hlr)).comp LipschitzWith.prod_fst
    have hg := product_lipschitz (af := 1) (ag := 1)
      ((tent_lipschitz left (width_pos upper) (rowNode node)).comp (LipschitzWith.prod_fst (β := ℝ)))
      ((tent_lipschitz 0 height_pos (colNode node)).comp (LipschitzWith.prod_snd (α := ℝ)))
      (fun pos => tent_bound ..) (fun pos => tent_bound ..)
    rw [formula]
    exact ⟨_, product_lipschitz (af := Real.toNNReal mag) (ag := 1) hf hg
      (fun pos => (hmag _ (clip pos.1).property).trans (Real.le_coe_toNNReal _))
      (fun pos => by
        change |tent left _ _ _ * tent 0 _ _ _| ≤ 1
        rw [abs_mul]; exact mul_le_one₀ (tent_bound ..) (abs_nonneg _) (tent_bound ..))⟩
  · apply HasCompactSupport.intro (isCompact_Icc.prod (isCompact_Icc (a := 0) (b := point 0 height (colNode node) 1)))
      (K := Icc left right ×ˢ Icc 0 (point 0 height (colNode node) 1))
    intro pos hp
    simp only [mem_prod, mem_Icc, not_and_or, not_le] at hp
    rcases hp with (hl | hr) | (hl | hr)
    · simp [basisHeight, radial_outside upper node (Or.inl hl.le)]
    · simp [basisHeight, radial_outside upper node (Or.inr hr.le)]
    · simp [basisHeight, tent_zero_left 0 height_pos (show 1 ≤ colNode node by unfold colNode; omega) hl.le]
    · simp [basisHeight, tent_zero_right 0 height_pos _ hr.le]
  · intro radial
    simp [basisHeight, tent_zero_left 0 height_pos (show 1 ≤ colNode node by unfold colNode; omega) le_rfl]

private def coordinateMap {Index : Type*} [Fintype Index] (vectors : Index → lipschitzTests) :
    (Index → ℝ) →ₗ[ℝ] lipschitzTests where
  toFun coeff := ⟨fun pos => ∑ node, coeff node * (vectors node).val pos, by
    have hin := lipschitzTests.sum_mem (t := Finset.univ) (f := fun node => coeff node • (vectors node).val)
      (fun node _ => lipschitzTests.smul_mem _ (vectors node).property)
    convert hin using 1
    ext pos; simp [Finset.sum_apply]⟩
  map_add' first second := by
    apply Subtype.ext; funext pos
    change (∑ node, (first node + second node) * _) = _ + _
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' scalar coeff := by
    apply Subtype.ext; funext pos
    change (∑ node, (scalar * coeff node) * _) = scalar * _
    simp [Finset.mul_sum, mul_assoc]

def trialMap {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (upper : ℝ) :
    Coords 14280 →ₗ[ℝ] lipschitzTests := coordinateMap
    (fun node => ⟨basisHeight param ref upper node, basis_mem hparam href upper node⟩)

theorem trialMap_apply {param ref : ℝ} (hparam : 0 ≤ param) (href : 0 ≤ ref) (upper : ℝ)
    (coeff : Coords 14280) (pos : ℝ × ℝ) :
    (trialMap hparam href upper coeff).val pos = ∑ node, coeff node * basisHeight param ref upper node pos := by
  unfold trialMap coordinateMap
  simp only [LinearMap.coe_mk, AddHom.coe_mk]

end Cartan.CylinderNodalTests
