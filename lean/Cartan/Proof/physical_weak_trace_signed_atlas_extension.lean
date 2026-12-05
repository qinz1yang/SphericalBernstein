import Cartan.Spec.physical_weak_trace_signed_atlas_extension
import Cartan.Lib.WeakTraceBallSubsequence
import Cartan.Lib.WeakTracePatchComparison
import Cartan.Lib.WeakTraceAtlasGluing
import Cartan.Lib.EquatorMeridianNormalCalculus

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Cartan.Proof

open PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalSchauderAtlas

theorem physical_weak_trace_signed_atlas_extension : Cartan.Spec.physical_weak_trace_signed_atlas_extension := by
  classical
  intro dim center normal atlas sequence localValue tube regular converges
  let carrier := centerSet dim center
  let unit := ball (dim + 4) 1
  have continuousValue (index) : ContinuousOn (localValue index) unit :=
    (regular index).choose_spec.regular.continuousOn.mono (Metric.ball_subset_ball (by norm_num))
  have compare (motion : Vec (dim + 6) ≃ₗᵢ[ℝ] Vec (dim + 6)) (preserves : MapsTo motion carrier carrier)
      (character : ℝ) (signLaw : ∀ index point, point ∈ carrier →
        (sequence index).val (motion point) = character * (sequence index).val point)
      (left right : Fin atlas.count) {site other : Vec (dim + 4)} (hs : site ∈ unit) (ho : other ∈ unit)
      (matched : motion ((atlas.patch left).chart site) = (atlas.patch right).chart other) :
      localValue right other = character * localValue left site := by
    obtain ⟨first, firstMono, firstLimit⟩ := WeakTraceBallSubsequence.exists_value_subsequence
      (converges left) id tendsto_id
    obtain ⟨second, secondMono, secondLimit⟩ := WeakTraceBallSubsequence.exists_value_subsequence
      (converges right) first firstMono.tendsto_atTop
    apply WeakTracePatchComparison.signed_overlap (atlas.patch left) (atlas.patch right) motion preserves
      character (fun index => (sequence (first (second index))).val) (fun index => signLaw (first (second index)))
      (continuousValue left) (continuousValue right) _ secondLimit hs ho matched
    filter_upwards [firstLimit] with point limit
    exact limit.comp secondMono.tendsto_atTop
  obtain ⟨field, bound, jets, charts⟩ := WeakTraceAtlasGluing.extend_compatible_values atlas localValue regular (by
    intro left right site other hs ho matched
    simpa only [one_mul] using compare (.refl ℝ _) (fun _ mem => mem) 1 (fun index point _ => (one_mul _).symm)
      left right hs ho matched)
  have cover {point} (hp : point ∈ carrier) :
      ∃ index, ∃ site ∈ unit, (atlas.patch index).chart site = point := by
    have member : point ∈ ⋃ index, (atlas.patch index).chart '' ball (dim + 4) 1 := by
      rw [← SchauderAtlasIntrinsicGeometry.radius_one_cover atlas]
      exact hp
    exact mem_iUnion.mp member
  have transform (motion : Vec (dim + 6) ≃ₗᵢ[ℝ] Vec (dim + 6)) (preserves : MapsTo motion carrier carrier)
      (character : ℝ) (signLaw : ∀ index point, point ∈ carrier →
        (sequence index).val (motion point) = character * (sequence index).val point)
      (point) (hp : point ∈ carrier) : field (motion point) = character * field point := by
    obtain ⟨left, site, hs, sourceEq⟩ := cover hp
    obtain ⟨right, other, ho, targetEq⟩ := cover (preserves hp)
    have leftEq : field ((atlas.patch left).chart site) = localValue left site := charts left hs
    have rightEq : field ((atlas.patch right).chart other) = localValue right other := charts right ho
    rw [sourceEq] at leftEq
    rw [targetEq] at rightEq
    rw [rightEq, leftEq]
    exact compare motion preserves character signLaw left right hs ho ((congrArg motion sourceEq).trans targetEq.symm)
  have tests (index) : SignedC2 dim center (sequence index).val := (sequence index).property
  refine ⟨field, bound, ⟨?_, ?_⟩, jets, charts⟩
  · intro rotation orthogonal point hp
    let motion := EquatorMeridianNormalCalculus.actionEquiv rotation orthogonal
    have preserves : MapsTo motion carrier carrier := by
      intro base hb
      change act rotation orthogonal base ∈ Subtype.val '' PhysicalSignedTube.surface dim center
      rw [← tube.invariantImage rotation orthogonal]
      exact mem_image_of_mem _ hb
    change field (motion point) = field point
    simpa only [one_mul] using transform motion preserves 1
      (fun index base hb => ((tests index).rotated rotation orthogonal base hb).trans (one_mul _).symm) point hp
  · intro point hp
    have preserves : MapsTo (reflection dim) carrier carrier := by
      rintro _ ⟨sample, member, rfl⟩
      exact ⟨sigma sample, tube.reflectedImage ▸ mem_image_of_mem sigma member, rfl⟩
    simpa only [neg_one_mul] using transform (reflection dim) preserves (-1)
      (fun index base hb => ((tests index).reflected base hb).trans (neg_one_mul _).symm) point hp

end Cartan.Proof
