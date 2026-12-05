import Cartan.Lib.PhysicalHolderJetBounds
import Cartan.Lib.PhysicalHolderLocalization
import Cartan.Lib.PhysicalHolderCenterCutoff

noncomputable section

namespace Cartan.PhysicalHolderTraceModel

open Set Function PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalHolderAmbient
open PhysicalHolderJetBounds PhysicalHolderLocalization Filter
open scoped ContDiff Topology

structure Geometry (dim : ℕ) (center : PhysicalCenter) where
  foot : Vec (dim + 6) → Vec (dim + 6)
  cut : Height dim
  footReg : ContDiff ℝ 4 foot
  cutReg : ContDiff ℝ ∞ cut
  compact : HasCompactSupport cut
  maps : MapsTo foot (support cut) (centerSet dim center)
  fixes : ∀ p ∈ centerSet dim center, foot p = p ∧ cut p = 1
  rotated : ∀ rotation orthogonal, MapsTo (act rotation orthogonal) (centerSet dim center) (centerSet dim center)
  reflected : MapsTo (reflection dim) (centerSet dim center) (centerSet dim center)

theorem geometry_exists {dim : ℕ} {center : PhysicalCenter} {normal}
    (tube : PhysicalSignedTube.SignedTube dim center normal) : Nonempty (Geometry dim center) := by
  obtain ⟨foot, cut, footReg, cutReg, compact, maps, fixes⟩ := PhysicalHolderCenterCutoff.exists_cutoff_retraction tube
  refine ⟨⟨foot, cut, footReg, cutReg, compact, maps, fixes, ?_, ?_⟩⟩
  · intro rot ortho p hp
    change act rot ortho p ∈ Subtype.val '' PhysicalSignedTube.surface dim center
    rw [← tube.invariantImage rot ortho]
    exact mem_image_of_mem _ hp
  · rintro p ⟨q, hq, rfl⟩
    exact ⟨sigma q, tube.reflectedImage ▸ mem_image_of_mem sigma hq, rfl⟩

variable {dim : ℕ} {center : PhysicalCenter} (geo : Geometry dim center)

def extend : Height dim →ₗ[ℝ] Height dim where
  toFun field point := geo.cut point * field (geo.foot point)
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

theorem extend_eqOn (field : Height dim) : EqOn (extend geo field) field (centerSet dim center) := by
  intro p hp
  change geo.cut p * field (geo.foot p) = _
  rw [(geo.fixes p hp).1, (geo.fixes p hp).2, one_mul]

theorem extend_congr {left right : Height dim} (eq : EqOn left right (centerSet dim center)) :
    extend geo left = extend geo right := by
  funext p
  change geo.cut p * left (geo.foot p) = geo.cut p * right (geo.foot p)
  by_cases zero : geo.cut p = 0
  · rw [zero, zero_mul, zero_mul]
  · rw [eq (geo.maps zero)]

theorem extend_signed {field : Height dim} (sign : SignedTrace dim center field) :
    SignedTrace dim center (extend geo field) := by
  have eq := extend_eqOn geo field
  exact ⟨fun r o p hp => (eq (geo.rotated r o hp)).trans ((sign.1 r o p hp).trans (eq hp).symm),
    fun p hp => (eq (geo.reflected hp)).trans ((sign.2 p hp).trans (congrArg Neg.neg (eq hp).symm))⟩

private theorem has_projected {order : ℕ} (degree : order ≤ 2) (v : Ambient dim order) :
    ∃ w : Ambient dim order, valueMap w = extend geo (valueMap v) := by
  obtain ⟨b, hb⟩ := cutoff_comp_jetBound degree (jetBound_norm v) geo.footReg geo.cutReg geo.compact
  obtain ⟨w, eq, _⟩ := ambient_of_jetBound hb
  exact ⟨w, eq⟩

def project {order : ℕ} (degree : order ≤ 2) : Ambient dim order →ₗ[ℝ] Ambient dim order where
  toFun v := (has_projected geo degree v).choose
  map_add' v w := by
    apply contDiffHolderSpace_ext
    intro x
    apply congrFun ((has_projected geo degree (v + w)).choose_spec.trans _) x
    rw [map_add, map_add]
    exact congrArg₂ (· + ·) (has_projected geo degree v).choose_spec.symm (has_projected geo degree w).choose_spec.symm
  map_smul' scalar v := by
    apply contDiffHolderSpace_ext
    intro x
    apply congrFun ((has_projected geo degree (scalar • v)).choose_spec.trans _) x
    rw [map_smul, map_smul]
    exact congrArg (scalar • ·) (has_projected geo degree v).choose_spec.symm

theorem project_eq {order : ℕ} (degree : order ≤ 2) (v : Ambient dim order) :
    valueMap (project geo degree v) = extend geo (valueMap v) := (has_projected geo degree v).choose_spec

def boundedProject {order : ℕ} (degree : order ≤ 2) : Ambient dim order →L[ℝ] Ambient dim order :=
  ContinuousLinearMap.ofSeqClosedGraph (g := project geo degree) (by
    intro seq v w hv hw
    apply contDiffHolderSpace_ext
    intro p
    have left := (evaluation p).continuous.continuousAt.tendsto.comp hw
    have right := ((evaluation (geo.foot p)).continuous.continuousAt.tendsto.comp hv).const_mul (geo.cut p)
    apply tendsto_nhds_unique left
    convert right using 1
    · ext n
      exact congrFun (project_eq geo degree (seq n)) p
    · rw [show (project geo degree v) p = _ from congrFun (project_eq geo degree v) p]
      rfl)

def fixedSigned (order : ℕ) : Submodule ℝ (Ambient dim order) where
  carrier := {v | SignedTrace dim center (valueMap v) ∧ valueMap v = extend geo (valueMap v)}
  zero_mem' := ⟨⟨fun _ _ _ _ => rfl, fun _ _ => (neg_zero (G := ℝ)).symm⟩, by rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro v w ⟨sv, fv⟩ ⟨sw, fw⟩
    refine ⟨⟨fun r o p hp => congrArg₂ (· + ·) (sv.1 r o p hp) (sw.1 r o p hp), ?_⟩, ?_⟩
    · intro p hp
      change valueMap v _ + valueMap w _ = -(valueMap v p + valueMap w p)
      rw [sv.2 p hp, sw.2 p hp, neg_add]
    · rw [map_add, map_add, ← fv, ← fw]
  smul_mem' := by
    rintro scalar v ⟨sv, fv⟩
    refine ⟨⟨fun r o p hp => congrArg (scalar * ·) (sv.1 r o p hp), ?_⟩, ?_⟩
    · intro p hp
      change scalar * valueMap v _ = -(scalar * valueMap v p)
      rw [sv.2 p hp, mul_neg]
    · rw [map_smul, map_smul, ← fv]

private theorem closed_all {X : Type*} {I : Sort*} [TopologicalSpace X] {p : I → X → Prop}
    (closed : ∀ i, IsClosed {x | p i x}) : IsClosed {x | ∀ i, p i x} := by
  rw [ofPred_forall]
  exact isClosed_iInter closed

theorem fixedSigned_closed (order : ℕ) : IsClosed (fixedSigned geo order : Set (Ambient dim order)) := by
  apply IsClosed.inter
  · apply IsClosed.inter
    · apply closed_all; intro r
      apply closed_all; intro o
      apply closed_all; intro p
      apply closed_all; intro _
      exact isClosed_eq (evaluation (act r o p)).continuous (evaluation p).continuous
    · apply closed_all; intro p
      apply closed_all; intro _
      exact isClosed_eq (evaluation (reflection dim p)).continuous (evaluation p).continuous.neg
  · simp_rw [funext_iff]
    apply closed_all; intro p
    exact isClosed_eq (evaluation p).continuous (continuous_const.mul (evaluation (geo.foot p)).continuous)

instance (order : ℕ) : CompleteSpace (fixedSigned geo order) :=
  @IsClosed.completeSpace_coe _ _ _ _ (fixedSigned_closed geo order)

def traceSpace {order : ℕ} (degree : order ≤ 2) : TraceSpace dim center order where
  Carrier := fixedSigned geo order
  rep := valueMap.comp (fixedSigned geo order).subtype
  signed v := v.2.1
  faithful := by
    intro v vanish
    apply Subtype.ext
    apply contDiffHolderSpace_ext
    intro p
    have eq := (v.2.2.trans (extend_congr geo vanish)).trans (map_zero _)
    exact congrFun eq p
  extensionBound := ⟨1, zero_lt_one, fun v => by rw [one_mul]; exact jetBound_norm v.val⟩
  traceBound := by
    let proj := boundedProject geo degree
    refine ⟨(‖proj‖ + 1) * (order + 2 : ℝ), by positivity, ?_⟩
    intro field bound sign hb
    obtain ⟨v, hv, vb⟩ := ambient_of_jetBound hb
    have hproj : valueMap (proj v) = extend geo field := (project_eq geo degree v).trans (congrArg _ hv)
    have same : EqOn (valueMap (proj v)) field (centerSet dim center) := hproj ▸ extend_eqOn geo field
    have mem : proj v ∈ fixedSigned geo order :=
      ⟨hproj ▸ extend_signed geo sign, hproj.trans (extend_congr geo same).symm⟩
    refine ⟨⟨proj v, mem⟩, same, ?_⟩
    change ‖proj v‖ ≤ _
    calc
      ‖proj v‖ ≤ ‖proj‖ * ‖v‖ := proj.le_opNorm v
      _ ≤ (‖proj‖ + 1) * ((order + 2 : ℝ) * bound) :=
        mul_le_mul (by linarith) vb (norm_nonneg _) (by positivity)
      _ = _ := (mul_assoc ..).symm

end Cartan.PhysicalHolderTraceModel
