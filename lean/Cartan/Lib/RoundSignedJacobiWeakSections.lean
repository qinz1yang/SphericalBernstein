import Cartan.Lib.SignedGraphResidualReadout
import Cartan.Lib.PhysicalHolderLocalization
import Cartan.Lib.WeakTraceBallSubsequence
import Cartan.Lib.WeakTracePatchComparison
import Cartan.Lib.WeakTraceAtlasGluing
import Cartan.Lib.EquatorMeridianNormalCalculus
import Cartan.Proof.physical_weak_trace_ball_interior_schauder

noncomputable section

open Set Filter MeasureTheory Topology

namespace Cartan.RoundSignedJacobiWeakSections

open Round SignedNormalHolderChart FoldedGateNormalChart EllipticRegularity
open PhysicalHolderJetBounds PhysicalDistanceSchauder PhysicalWeakTraceLimit
open PhysicalSchauderAtlas (ball Atlas)

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}

theorem section_of_trace (signed : SignedHypersurface dim surface normal) (collar : Collar dim surface)
    {order : ℕ} (degree : order ≤ 2) {field : Vec (dim + 6) → ℝ} {bound : ℝ}
    (sign : SignedOn dim surface field) (jets : jetBound dim order bound field) :
    ∃ height : collar.sections order, EqOn (collar.rep height) field (inSpace surface) := by
  obtain ⟨_, control⟩ := PhysicalHolderLocalization.cutoff_comp_jetBound degree jets
    (collar.footSmooth.of_le (by simp [smoothOrder])) collar.cutoffSmooth collar.compactCutoff
  obtain ⟨value, valueEq, _⟩ := ambient_of_jetBound control
  have agrees : EqOn (valueMap value) field (inSpace surface) := by
    intro point member
    rw [valueEq]
    simp [(collar.fixes point member).1, (collar.fixes point member).2]
  refine ⟨⟨value, SignedGraphResidualReadout.signedOn_congr signed agrees sign, ?_⟩, agrees⟩
  intro point
  calc
    valueMap value point = collar.cutoff point * field (collar.foot point) := congrFun valueEq point
    _ = _ := by
      by_cases zero : collar.cutoff point = 0
      · simp [zero]
      · rw [agrees (collar.maps (collar.inside (subset_tsupport _ zero)))]

theorem section_of_chart_limits (signed : SignedHypersurface dim surface normal) (collar : Collar dim surface)
    (atlas : Atlas (dim + 4) (dim + 6) (inSpace surface)) (sequence : ℕ → Vec (dim + 6) → ℝ)
    (signedSeq : ∀ index, SignedOn dim surface (sequence index))
    (localValue : Fin atlas.count → Vec (dim + 4) → ℝ)
    (regular : ∀ index, ∃ bound, HolderJetBound (ball (dim + 4) (3 / 2)) 2 (1 / 8) bound (localValue index))
    (converges : ∀ index, ConvergesOnBall 1 (fun step => sequence step ∘ (atlas.patch index).chart)
      (localValue index) (gradient (localValue index))) :
    ∃ height : collar.sections 2, ∀ index,
      EqOn (collar.rep height ∘ (atlas.patch index).chart) (localValue index) (ball (dim + 4) 1) := by
  let carrier := inSpace surface
  let unit := ball (dim + 4) 1
  have cont (index) : ContinuousOn (localValue index) unit :=
    (regular index).choose_spec.regular.continuousOn.mono (Metric.ball_subset_ball (by norm_num))
  have compare (motion : Vec (dim + 6) ≃ₗᵢ[ℝ] Vec (dim + 6)) (preserves : MapsTo motion carrier carrier)
      (character : ℝ) (law : ∀ index point, point ∈ carrier → sequence index (motion point) = character * sequence index point)
      (left right : Fin atlas.count) {site other : Vec (dim + 4)} (hs : site ∈ unit) (ho : other ∈ unit)
      (matched : motion ((atlas.patch left).chart site) = (atlas.patch right).chart other) :
      localValue right other = character * localValue left site := by
    obtain ⟨first, firstMono, firstLimit⟩ := WeakTraceBallSubsequence.exists_value_subsequence (converges left) id tendsto_id
    obtain ⟨second, secondMono, secondLimit⟩ := WeakTraceBallSubsequence.exists_value_subsequence
      (converges right) first firstMono.tendsto_atTop
    apply WeakTracePatchComparison.signed_overlap (atlas.patch left) (atlas.patch right) motion preserves character
      (fun index => sequence (first (second index))) (fun index => law (first (second index)))
      (cont left) (cont right) _ secondLimit hs ho matched
    filter_upwards [firstLimit] with point limit using limit.comp secondMono.tendsto_atTop
  obtain ⟨field, bound, jets, charts⟩ := WeakTraceAtlasGluing.extend_compatible_values atlas localValue regular (by
    intro left right site other hs ho matched
    simpa only [one_mul] using compare (.refl ℝ _) (fun _ hp => hp) 1 (fun _ _ _ => (one_mul _).symm)
      left right hs ho matched)
  have cover {point} (hp : point ∈ carrier) : ∃ index, ∃ site ∈ unit, (atlas.patch index).chart site = point := by
    change point ∈ inSpace surface at hp
    rw [SchauderAtlasIntrinsicGeometry.radius_one_cover atlas] at hp
    exact mem_iUnion.mp hp
  have transform (motion : Vec (dim + 6) ≃ₗᵢ[ℝ] Vec (dim + 6)) (preserves : MapsTo motion carrier carrier)
      (character : ℝ) (law : ∀ index point, point ∈ carrier → sequence index (motion point) = character * sequence index point)
      (point) (hp : point ∈ carrier) : field (motion point) = character * field point := by
    obtain ⟨left, site, hs, rfl⟩ := cover hp
    obtain ⟨right, other, ho, targetEq⟩ := cover (preserves hp)
    have source := charts left hs
    have target := charts right ho
    change field ((atlas.patch right).chart other) = _ at target
    rw [targetEq] at target
    rw [target, show field ((atlas.patch left).chart site) = _ from source]
    exact compare motion preserves character law left right hs ho targetEq.symm
  have sign : SignedOn dim surface field := by
    constructor
    · intro rotation orthogonal point hp
      let motion := EquatorMeridianNormalCalculus.actionEquiv rotation orthogonal
      have preserves : MapsTo motion carrier carrier := by
        intro base hb
        change act rotation orthogonal base ∈ Subtype.val '' surface
        rw [← signed.invariantImage rotation orthogonal]
        exact mem_image_of_mem _ hb
      change field (motion point) = field point
      simpa only [one_mul] using transform motion preserves 1
        (fun index base hb => ((signedSeq index).1 rotation orthogonal base hb).trans (one_mul _).symm) point hp
    · intro point hp
      have preserves : MapsTo (reflection dim) carrier carrier := by
        rintro _ ⟨sample, member, rfl⟩
        exact ⟨sigma sample, signed.reflectedImage ▸ mem_image_of_mem sigma member, rfl⟩
      simpa only [neg_one_mul] using transform (reflection dim) preserves (-1)
        (fun index base hb => ((signedSeq index).2 base hb).trans (neg_one_mul _).symm) point hp
  obtain ⟨height, represents⟩ := section_of_trace signed collar le_rfl sign jets
  refine ⟨height, fun index site hs => (represents ?_).trans (charts index hs)⟩
  exact SchauderShortGraphPatchGeometry.chart_mem _ (Metric.ball_subset_ball (by norm_num : (1 : ℝ) ≤ 3) hs)

theorem section_of_weak_solutions (signed : SignedHypersurface dim surface normal) (collar : Collar dim surface)
    (atlas : Atlas (dim + 4) (dim + 6) (inSpace surface)) (sequence : ℕ → Vec (dim + 6) → ℝ)
    (signedSeq : ∀ index, SignedOn dim surface (sequence index))
    (coeff : Fin atlas.count → PhysicalHessianEnergyCore.BallCoefficients (dim + 4))
    (load value : Fin atlas.count → Vec (dim + 4) → ℝ)
    (derivative : Fin atlas.count → Vec (dim + 4) → Vec (dim + 4))
    (loadControl : ∀ index, ∃ bound, HolderJetBound (ball (dim + 4) 2) 0 (1 / 8) bound (load index))
    (weak : ∀ index, WeakPair 2 (value index) (derivative index) ∧ WeakEquation (coeff index) (load index) (value index) (derivative index))
    (converges : ∀ index, ConvergesOnBall 1 (fun step => sequence step ∘ (atlas.patch index).chart)
      (value index) (derivative index)) :
    ∃ height : collar.sections 2, ∀ index,
      (collar.rep height ∘ (atlas.patch index).chart =ᵐ[volume.restrict (ball (dim + 4) 1)] value index) ∧
      (gradient (collar.rep height ∘ (atlas.patch index).chart) =ᵐ[volume.restrict (ball (dim + 4) 1)] derivative index) := by
  have smaller : ball (dim + 4) 1 ⊆ ball (dim + 4) (3 / 2) := Metric.ball_subset_ball (by norm_num)
  choose rep cap control scalar vector using fun index =>
    Proof.physical_weak_trace_ball_interior_schauder (dim + 4) (by omega) (coeff index) (load index) (value index)
      (derivative index) _ (loadControl index).choose_spec (weak index).1 (weak index).2
  have scalarEq (index) := ae_restrict_of_ae_restrict_of_subset smaller (scalar index)
  have vectorEq (index) := ae_restrict_of_ae_restrict_of_subset smaller (vector index)
  obtain ⟨height, charts⟩ := section_of_chart_limits signed collar atlas sequence signedSeq rep
    (fun index => ⟨cap index, control index⟩) (fun index => (converges index).congr_ae (scalarEq index) (vectorEq index))
  refine ⟨height, fun index => ⟨?_, ?_⟩⟩
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball, scalarEq index] with site hs equal
    exact (charts index hs).trans equal.symm
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_ball, vectorEq index] with site hs equal
    exact ((charts index).eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hs)).gradient_eq.trans equal.symm

end Cartan.RoundSignedJacobiWeakSections
