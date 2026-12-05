import Cartan.Lib.EllipticInteriorRegularity
import Cartan.Lib.SchauderJetProductBounds

noncomputable section

open Set Cartan.DivergenceJets Cartan.EllipticRegularity Cartan.SchauderJetProductBounds
open scoped ContDiff Topology BigOperators

namespace Cartan.SchauderCutoffProduct

theorem cutoff_product_bound {dim : ℕ} {domain : Set (Space dim)} {weight graph : Space dim → ℝ}
    (openSet : IsOpen domain) (inside : tsupport weight ⊆ domain) {beta weightCap graphCap : ℝ}
    (weightNonneg : 0 ≤ weightCap) (graphNonneg : 0 ≤ graphCap)
    (weightJets : ∀ index ≤ 2, HolderJetBound univ index beta weightCap weight)
    (graphJets : ∀ index ≤ 2, HolderJetBound domain index beta graphCap graph) :
    HolderJetBound univ 2 beta (8 * weightCap * graphCap) (weight * graph) := by
  have supp : tsupport (weight * graph) ⊆ tsupport weight := tsupport_mul_subset_left
  have zeroJet {value : Space dim → ℝ} {point : Space dim} (degree : ℕ) (outside : point ∉ tsupport value) :
      iteratedFDeriv ℝ degree value point = 0 := by
    by_contra nonzero
    exact outside (support_iteratedFDeriv_subset (𝕜 := ℝ) degree nonzero)
  have weightReg (point : Space dim) : ContDiffAt ℝ 2 weight point :=
    (contDiffOn_univ.mp (weightJets 2 le_rfl).regular).contDiffAt
  have graphReg (point : Space dim) (mem : point ∈ domain) : ContDiffAt ℝ 2 graph point :=
    (graphJets 2 le_rfl).regular.contDiffAt (openSet.mem_nhds mem)
  have weightBound (point : Space dim) (degree : ℕ) (degreeLe : degree ≤ 2) :=
    (weightJets 2 le_rfl).bounded degree degreeLe point (mem_univ _)
  have graphBound (point : Space dim) (mem : point ∈ domain) (degree : ℕ) (degreeLe : degree ≤ 2) :=
    (graphJets 2 le_rfl).bounded degree degreeLe point mem
  have fourLe : 4 * weightCap * graphCap ≤ 8 * weightCap * graphCap := by
    nlinarith [mul_nonneg weightNonneg graphNonneg]
  constructor
  · apply contDiffOn_univ.mpr
    apply contDiff_iff_contDiffAt.mpr
    intro point
    by_cases hp : point ∈ domain
    · exact (weightReg point).mul (graphReg point hp)
    · have outside : point ∉ tsupport (weight * graph) := fun mem => hp (inside (supp mem))
      exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp outside)
  · intro degree degreeLe point _
    by_cases hp : point ∈ domain
    · have castLe : (degree : ℕ∞ω) ≤ 2 := by exact_mod_cast degreeLe
      have est := product_jet_bound ((weightReg point).of_le castLe) ((graphReg point hp).of_le castLe)
        weightNonneg (fun index indexLe => weightBound point index (indexLe.trans degreeLe))
        (fun index indexLe => graphBound point hp index (indexLe.trans degreeLe))
      have powLe : (2 : ℝ) ^ degree ≤ 4 := by interval_cases degree <;> norm_num
      exact est.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right powLe weightNonneg)
        graphNonneg).trans fourLe)
    · rw [zeroJet degree (fun mem => hp (inside (supp mem))), norm_zero]
      positivity
  · have edge (point other : Space dim) (hp : point ∈ domain) (outside : other ∉ tsupport weight) :
        ‖iteratedFDeriv ℝ 2 (weight * graph) point - iteratedFDeriv ℝ 2 (weight * graph) other‖ ≤
        8 * weightCap * graphCap * ‖point - other‖ ^ beta := by
      rw [zeroJet 2 (fun mem => outside (supp mem)), sub_zero]
      have power := Real.rpow_nonneg (norm_nonneg (point - other)) beta
      have est := product_jet_bound (order := 2) (weightReg point) (graphReg point hp)
        (mul_nonneg weightNonneg power) (rightBound := graphBound point hp) (by
          intro index indexLe
          have diff := (weightJets index indexLe).holder point (mem_univ _) other (mem_univ _)
          rwa [zeroJet index outside, sub_zero] at diff)
      exact est.trans (by calc
        _ = (4 * weightCap * graphCap) * ‖point - other‖ ^ beta := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right fourLe power)
    intro point _ other _
    by_cases hp : point ∈ domain
    · by_cases ho : other ∈ domain
      · have power := Real.rpow_nonneg (norm_nonneg (point - other)) beta
        have est := product_jet_variation (order := 2) (weightReg point) (graphReg point hp)
          (weightReg other) (graphReg other ho) weightNonneg (mul_nonneg weightNonneg power)
          (weightBound other) (graphBound point hp)
          (fun index indexLe => (weightJets index indexLe).holder point (mem_univ _) other (mem_univ _))
          (fun index indexLe => (graphJets index indexLe).holder point hp other ho)
        exact est.trans_eq (by ring)
      · exact edge point other hp (fun mem => ho (inside mem))
    · by_cases ho : other ∈ domain
      · have est := edge other point ho (fun mem => hp (inside mem))
        rwa [norm_sub_rev (iteratedFDeriv ℝ 2 (weight * graph) other), norm_sub_rev other] at est
      · rw [zeroJet 2 (fun mem => hp (inside (supp mem))), zeroJet 2 (fun mem => ho (inside (supp mem))),
          sub_zero, norm_zero]
        positivity

theorem finite_sum_bound {dim order : ℕ} {beta : ℝ} {Index : Type*} [Fintype Index]
    {values : Index → Space dim → ℝ} {caps : Index → ℝ}
    (jets : ∀ key, HolderJetBound univ order beta (caps key) (values key)) :
    HolderJetBound univ order beta (∑ key, caps key) (fun point => ∑ key, values key point) := by
  classical
  have formula (degree : ℕ) (degreeLe : degree ≤ order) (point : Space dim) :
      iteratedFDeriv ℝ degree (fun arg => ∑ key, values key arg) point =
      ∑ key, iteratedFDeriv ℝ degree (values key) point := by
    apply iteratedFDeriv_fun_sum_apply
    intro key _
    exact ((contDiffOn_univ.mp (jets key).regular).of_le (by exact_mod_cast degreeLe)).contDiffAt
  refine ⟨ContDiffOn.sum (fun key _ => (jets key).regular), ?_, ?_⟩
  · intro degree degreeLe point member
    rw [formula degree degreeLe point]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun key _ => (jets key).bounded degree degreeLe point member)
  · intro point pointMem other otherMem
    rw [formula order le_rfl point, formula order le_rfl other, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact (norm_sum_le ..).trans (Finset.sum_le_sum fun key _ => (jets key).holder point pointMem other otherMem)

end Cartan.SchauderCutoffProduct
