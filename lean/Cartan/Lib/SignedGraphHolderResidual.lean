import Cartan.Lib.SignedGraphHolderLocalModel
import Cartan.Lib.RoundExtension
import Cartan.Lib.ClosedSubspaceLocalDifferentiability
import Cartan.Lib.PhysicalHolderLocalization

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.SignedGraphHolderResidual

open Round FoldedGateNormalChart SignedNormalHolderChart PhysicalHolderJetBounds SignedGraphResidualReadout
open SignedGraphHolderLocalModel SignedGraphReadingTransport

variable {dim : ℕ} {surface : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)} {force : Vec (dim+6) → ℝ}

private theorem multiplier {cut : Vec (dim+6) → ℝ} (reg : ContDiff ℝ ∞ cut) (compact : HasCompactSupport cut) :
    ∃ op : Ambient dim 0 →L[ℝ] Ambient dim 0, ∀ field x, valueMap (op field) x = cut x * valueMap field x := by
  have holder := DivergenceJets.localHolder_of_succ (order := 0) (exponent := (1/8:ℝ)) isOpen_univ (by norm_num)
    (by norm_num) (reg.of_le (by simp)).contDiffOn
  obtain ⟨_, estimate⟩ := PhysicalHolderLocalization.compact_local_jetBound (dim := dim) holder compact
  obtain ⟨weight, weightEq, _⟩ := ambient_of_jetBound estimate
  let scale : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
  refine ⟨HolderFieldCalculus.applyOperator (HolderSuperpositionDifferentiability.compose scale.lipschitzWith weight), fun field x => ?_⟩
  exact congrArg (· * valueMap field x) (congrFun weightEq x)

private theorem signed_output (hyp : SignedHypersurface dim surface normal) (prescribed : FoldedCenterPreparation.SignedForce dim force)
    (collar : Collar dim surface) (clock : ℝ) (height : collar.sections 2) (field : Ambient dim 0)
    (reads : ∀ point (patch : Patch (dim+4) (dim+6)), patch.At (inSpace surface) point →
      valueMap field point = reading patch normal force clock (collar.rep height)) : SignedOn dim surface (valueMap field) := by
  have regular : ContDiff ℝ 2 (collar.rep height) := contDiffOn_univ.mp (jetBound_norm height.val).regular
  have signed := height.property.1
  have transfer (motion : Vec (dim+6) ≃ₗᵢ[ℝ] Vec (dim+6)) (sign : ℝ) (character : sign = 1 ∨ sign = -1)
      (preserves : motion '' inSpace surface = inSpace surface)
      (normalSign : ∀ x ∈ inSpace surface, normal (motion x) = sign • motion (normal x))
      (heightSign : ∀ x ∈ inSpace surface, collar.rep height (motion x) = sign * collar.rep height x)
      (forceSign : ∀ x, force (motion x) = sign * force x) (point) (member : point ∈ inSpace surface) :
      valueMap field (motion point) = sign * valueMap field point := by
    obtain ⟨patch, here⟩ := hyp.closed.2.2 point member
    have moved := RoundIsometricPatchTrace.at_image motion here
    rw [preserves] at moved
    rw [reads _ _ moved, reads _ _ here]
    exact reading_motion motion character here hyp regular.contDiffAt normalSign heightSign forceSign clock
  constructor
  · intro rot orth point member
    let motion := (Polar.actLinearIsometry rot orth).toLinearIsometryEquiv rfl
    have eq := transfer motion 1 (Or.inl rfl) (hyp.invariantImage rot orth)
      (fun x hx => (hyp.rotated rot orth x hx).trans (one_smul _ _).symm)
      (fun x hx => (signed.1 rot orth x hx).trans (one_mul _).symm)
      (fun x => (prescribed.2.1 rot orth x).trans (one_mul _).symm) point member
    exact (eq.trans (one_mul _))
  · intro point member
    have preserves : reflection dim '' inSpace surface = inSpace surface := by
      calc
        _ = Subtype.val '' (sigma '' surface) := by rw [inSpace, image_image, image_image]; rfl
        _ = _ := congrArg (Subtype.val '' ·) hyp.reflectedImage
    have eq := transfer (reflection dim) (-1) (Or.inr rfl) preserves
      (by simpa using hyp.reflected) (by simpa using signed.2) (by simpa using prescribed.2.2) point member
    exact eq.trans (neg_one_mul _)

theorem residual_exists (hyp : SignedHypersurface dim surface normal) (prescribed : FoldedCenterPreparation.SignedForce dim force)
    (collar : Collar dim surface) (clock : ℝ) :
    ∃ residual : ℝ × collar.sections 2 → collar.sections 0, ContDiffAt ℝ 1 residual (clock, 0) ∧
      ∀ᶠ pair in 𝓝 (clock, (0 : collar.sections 2)), ∀ point (patch : Patch (dim+4) (dim+6)), patch.At (inSpace surface) point →
        collar.rep (residual pair) point = reading patch normal force pair.1 (collar.rep pair.2) := by
  classical
  let Param := ℝ × collar.sections 2
  let center : Param := (clock, 0)
  obtain ⟨count, weights, window, _, contains, sums, pieces⟩ := RoundVar.exists_finite_smooth_partition_near_compact
    (tsupport collar.cutoff) (LocalModel collar normal force clock) collar.compactCutoff
    (fun x member => near_foot hyp prescribed.1 collar clock x (collar.inside member))
  choose region info covers using fun i => (pieces i).2.2
  choose piece regular values using info
  choose scale scaleValue using fun i => multiplier ((pieces i).1.mul collar.cutoffSmooth) (pieces i).2.1.mul_right
  let field (pair : Param) : Ambient dim 0 := ∑ i, scale i (piece i pair)
  have fieldReg : ContDiffAt ℝ 1 field center := ContDiffAt.sum fun i _ => (scale i).contDiff.contDiffAt.comp center (regular i)
  have formula (pair : Param) (x : Vec (dim+6)) : valueMap (field pair) x =
      ∑ i, (weights i x * collar.cutoff x) * valueMap (piece i pair) x := by
    change (evaluation x) (∑ i, _) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => scaleValue i _ _
  have near : ∀ᶠ pair in 𝓝 center, ∀ point (patch : Patch (dim+4) (dim+6)), patch.At (inSpace surface) point →
      valueMap (field pair) point = reading patch normal force pair.1 (collar.rep pair.2) := by
    filter_upwards [eventually_all.mpr values] with pair good point patch here
    have member : point ∈ inSpace surface := here.1 ▸ here.locally_mem.self_of_nhds
    have fix := collar.fixes point member
    have cutNonzero : collar.cutoff point ≠ 0 := fix.2.trans_ne one_ne_zero
    have atFoot : patch.At (inSpace surface) (collar.foot point) := fix.1.symm ▸ here
    rw [formula]
    calc
      _ = ∑ i, weights i point * reading patch normal force pair.1 (collar.rep pair.2) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases zero : weights i point = 0
        · simp [zero]
        · rw [good i _ (covers i (subset_tsupport _ zero)) _ atFoot, fix.2, mul_one]
      _ = _ := by rw [← Finset.sum_mul, sums _ (contains (subset_tsupport _ cutNonzero)), one_mul]
  have membership : ∀ᶠ pair in 𝓝 center, field pair ∈ collar.sections 0 := by
    filter_upwards [near, eventually_all.mpr values] with pair reads good
    refine ⟨signed_output hyp prescribed collar pair.1 pair.2 _ reads, fun x => ?_⟩
    by_cases zero : collar.cutoff x = 0
    · rw [formula, zero]; simp
    · have support := subset_tsupport _ zero
      obtain ⟨patch, here⟩ := hyp.closed.2.2 _ (collar.maps (collar.inside support))
      rw [reads _ _ here, formula]
      calc
        _ = ∑ i, weights i x * (collar.cutoff x * reading patch normal force pair.1 (collar.rep pair.2)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases unused : weights i x = 0
          · simp [unused]
          · rw [good i _ (covers i (subset_tsupport _ unused)) _ here, mul_assoc]
        _ = _ := by rw [← Finset.sum_mul, sums _ (contains support), one_mul]
  obtain ⟨residual, smooth, agrees⟩ := ClosedSubspaceLocalDifferentiability.local_restriction (collar.sections_closed 0) fieldReg membership
  refine ⟨residual, smooth, ?_⟩
  filter_upwards [near, agrees] with pair reads same point patch here
  exact (congrArg (fun v : Ambient dim 0 => valueMap v point) same).trans (reads point patch here)

end Cartan.SignedGraphHolderResidual
