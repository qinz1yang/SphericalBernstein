import Cartan.Lib.PhysicalHolderComplete
import Cartan.Lib.PhysicalDistanceSchauder

noncomputable section

namespace Cartan.PhysicalHolderJetBounds

open Set PhysicalHolderAmbient PhysicalDistanceSchauder PhysicalDistanceHomotopy
open scoped NNReal

abbrev alpha : ℝ≥0 := ⟨1 / 8, by norm_num⟩

abbrev Ambient (dim order : ℕ) := ContDiffHolderSpace (V := Vec (dim + 6)) (F := ℝ) order alpha

def valueMap {dim order : ℕ} : Ambient dim order →ₗ[ℝ] Height dim where
  toFun := contDiffHolderSpaceFun
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def evaluation {dim order : ℕ} (point : Vec (dim + 6)) : Ambient dim order →L[ℝ] ℝ :=
  ((LinearMap.proj point).comp valueMap).mkContinuous 1 fun value => by
    rw [one_mul]
    exact norm_contDiffHolderSpace_apply_le value point

theorem jetBound_norm {dim order : ℕ} (value : Ambient dim order) :
    jetBound dim order ‖value‖ (valueMap value) := by
  have topBound := topSpatialJet_holderWith_restrict (C := ‖value‖₊)
    (by rw [eContDiffHolderGaugeOn_eq_ofReal_norm]; simp :
      eContDiffHolderGaugeOn order alpha univ (contDiffHolderSpaceFun value) ≤ ↑‖value‖₊)
  refine ⟨fun x _ => (value.2.1.1 x (mem_univ _)).contDiffWithinAt,
    fun _ hj x _ => contDiffHolderSpace_iteratedFDeriv_norm_le value hj x, ?_⟩
  intro x _ y _
  change ‖iteratedFDeriv ℝ order (contDiffHolderSpaceFun value) x -
    iteratedFDeriv ℝ order (contDiffHolderSpaceFun value) y‖ ≤ ‖value‖ * ‖x - y‖ ^ (alpha : ℝ)
  simpa only [dist_eq_norm, coe_nnnorm] using
    (HolderWith.restrict_iff.mp topBound).dist_le (mem_univ x) (mem_univ y)

theorem ambient_of_jetBound {dim order : ℕ} {bound : ℝ} {field : Height dim}
    (h : jetBound dim order bound field) :
    ∃ value : Ambient dim order, valueMap value = field ∧ ‖value‖ ≤ (order + 2 : ℝ) * bound := by
  have nonneg : 0 ≤ bound := (norm_nonneg _).trans (h.bounded 0 (Nat.zero_le _) 0 (mem_univ _))
  let cap : ℝ≥0 := ⟨bound, nonneg⟩
  have topBound : HolderWith cap alpha (univ.domRestrict (iteratedFDeriv ℝ order field)) := by
    apply HolderWith.restrict_iff.mpr
    intro x hx y hy
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg _) alpha.coe_nonneg, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul cap.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (h.holder x hx y hy)
  have gauge := eContDiffHolderGaugeOn_le (fun _ => cap) cap h.bounded topBound
  have boundGauge : eContDiffHolderGaugeOn order alpha univ field ≤ (((order + 2 : ℕ) : ℝ≥0) * cap : ℝ≥0) := by
    refine gauge.trans_eq ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  let value : Ambient dim order := ⟨field, ⟨⟨fun x _ => (contDiffOn_univ.mp h.regular).contDiffAt,
    topBound.memHolder⟩, ne_top_of_le_ne_top ENNReal.coe_ne_top boundGauge⟩⟩
  refine ⟨value, rfl, ?_⟩
  have estimate := ENNReal.toReal_mono ENNReal.coe_ne_top boundGauge
  change (eContDiffHolderGaugeOn order alpha univ field).toReal ≤ _
  refine estimate.trans_eq ?_
  change (((order + 2 : ℕ) : ℝ≥0) : ℝ) * bound = _
  push_cast
  rfl

theorem norm_le_jetBound {dim order : ℕ} {bound : ℝ} (value : Ambient dim order)
    (h : jetBound dim order bound (valueMap value)) : ‖value‖ ≤ (order + 2 : ℝ) * bound := by
  obtain ⟨other, eq, hle⟩ := ambient_of_jetBound h
  have same : other = value := contDiffHolderSpace_ext (congrFun eq)
  simpa only [same] using hle

end Cartan.PhysicalHolderJetBounds
