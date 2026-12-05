import Cartan.Lib.RoundPatchNormalLine
import Cartan.Lib.RoundNormalSetup
import Cartan.Lib.RoundReflectionInvolution

noncomputable section

open Set Filter Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.RoundReflectionNormalSign

open Round RoundPatchNormalLine

theorem vector_involutive (dim : ℕ) : Function.Involutive (reflection dim) := by
  intro vec
  simp only [Polar.reflection_eq_reflectVector]
  ext index
  by_cases hi : index.val < dim <;> simp [Polar.reflectVector, hi]

private theorem sign_propagates {base vector : Type*} [TopologicalSpace base] [PreconnectedSpace base]
    [NormedAddCommGroup vector] {left right : base → vector} (hl : Continuous left) (hr : Continuous right)
    (distinct : ∀ point, right point ≠ -right point) (options : ∀ point, left point = right point ∨ left point = -right point)
    (witness : ∃ point, left point ≠ right point) : ∀ point, left point = -right point := by
  let negative := {point | left point = -right point}
  have closed : IsClosed negative := isClosed_eq hl hr.neg
  have other : negative = {point | left point = right point}ᶜ := by
    ext point
    exact ⟨fun eq same => distinct _ (same.symm.trans eq), (options point).resolve_left⟩
  have opened : IsOpen negative := other ▸ (isClosed_eq hl hr).isOpen_compl
  obtain ⟨point, unequal⟩ := witness
  have full := (show IsClopen negative from ⟨closed, opened⟩).eq_univ ⟨point, (options point).resolve_left unequal⟩
  exact fun sample => (Set.eq_univ_iff_forall.mp full) sample

variable {dim : ℕ} {surface : Set (Sphere (dim + 5))} {normal : Vec (dim + 6) → Vec (dim + 6)}

private theorem excludes_fixed_normal {point : Sphere (dim + 5)} (fixed : sigma point = point)
    (contains : ∀ sample : Sphere (dim + 5), sigma sample = sample → sample ∈ surface)
    (closed : ClosedSurface (dim + 4) surface) (unit : UnitNormal (dim + 4) (inSpace surface) normal) :
    normal point.val ≠ reflection dim (normal point.val) := by
  have member : point.val ∈ inSpace surface := ⟨point, contains point fixed, rfl⟩
  obtain ⟨patch, atPatch⟩ := closed.2.2 point.val member
  have hn := unit.2 _ _ atPatch
  have hp : ‖point.val‖ = 1 := mem_sphere_zero_iff_norm.mp point.property
  have orth : ⟪point.val, normal point.val⟫_ℝ = 0 := atPatch.1 ▸ hn.2.1
  intro same
  let arc := normalArc point.val (normal point.val)
  have start : arc 0 = point.val := by simp [arc, normalArc]
  have along (time : ℝ) : arc time ∈ inSpace surface := by
    let sample : Sphere (dim + 5) := ⟨arc time, mem_sphere_zero_iff_norm.mpr (norm_normalArc hp hn.1 orth time)⟩
    refine ⟨sample, contains sample (Subtype.ext ?_), rfl⟩
    change reflection dim (normalArc point.val (normal point.val) time) = _
    have pointEq : reflection dim point.val = point.val := congrArg Subtype.val fixed
    simp only [normalArc, map_add, map_smul, pointEq, ← same]
    rfl
  have speed : HasDerivAt arc (normal point.val) 0 := by
    change HasDerivAt (fun time : ℝ => Real.cos time • point.val + Real.sin time • normal point.val) _ 0
    simpa only [Pi.add_def, Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] using (((Real.hasDerivAt_cos 0).smul_const point.val).add
      ((Real.hasDerivAt_sin 0).smul_const (normal point.val)))
  have perp := orthogonal_derivative atPatch hn speed.differentiableAt start (Filter.Eventually.of_forall along) 1
  rw [fderiv_apply_one_eq_deriv, speed.deriv, real_inner_self_eq_norm_sq, hn.1] at perp
  norm_num at perp

theorem normal_reverses (closed : ClosedSurface (dim + 4) surface) (connected : IsConnected surface)
    (preserves : sigma '' surface = surface) (cont : ContinuousOn normal (inSpace surface))
    (unit : UnitNormal (dim + 4) (inSpace surface) normal)
    (contains : ∀ point : Sphere (dim + 5), sigma point = point → point ∈ surface)
    (fixed : ∃ point : Sphere (dim + 5), sigma point = point) :
    ∀ point ∈ surface, normal (sigma point).val = -Polar.reflectVector dim (normal point.val) := by
  letI : ConnectedSpace surface := isConnected_iff_connectedSpace.mp connected
  have onSurface {point} (hp : point ∈ surface) : sigma point ∈ surface := preserves ▸ mem_image_of_mem sigma hp
  have onCarrier {vec} (hv : vec ∈ inSpace surface) : reflection dim vec ∈ inSpace surface := by
    obtain ⟨point, hp, rfl⟩ := hv
    exact ⟨sigma point, onSurface hp, rfl⟩
  let foot : surface → Vec (dim + 6) := fun point => point.val.val
  let left : surface → Vec (dim + 6) := fun point => normal (reflection dim (foot point))
  let right : surface → Vec (dim + 6) := fun point => reflection dim (normal (foot point))
  have footCont : Continuous foot := continuous_subtype_val.comp continuous_subtype_val
  have member (point : surface) : foot point ∈ inSpace surface := ⟨point.val, point.property, rfl⟩
  have leftCont : Continuous left := cont.comp_continuous ((reflection dim).continuous.comp footCont) fun point => onCarrier (member point)
  have rightCont : Continuous right := (reflection dim).continuous.comp (cont.comp_continuous footCont member)
  have unitRight (point : surface) : ‖right point‖ = 1 :=
    ((reflection dim).norm_map _).trans (RoundVar.unitNormal_at closed.2.2 unit (member point)).1
  have distinct (point : surface) : right point ≠ -right point := by
    intro same
    have zero : ‖right point - (-right point)‖ = 0 := by rw [← same, sub_self, norm_zero]
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, unitRight] at zero
    norm_num at zero
  have options (point : surface) : left point = right point ∨ left point = -right point := by
    let pos := foot point
    let refl := reflection dim
    have hpos := member point
    have htar := onCarrier hpos
    obtain ⟨patch, hp⟩ := closed.2.2 _ hpos
    obtain ⟨target, ht⟩ := closed.2.2 _ htar
    have hn := unit.2 _ _ hp
    apply unit_unique (carrier := inSpace surface) (fun vec hv => RoundVar.norm_of_mem_inSpace hv) ht
        (right := left point) (left := right point) _ (unit.2 _ _ ht)
    refine ⟨unitRight point, ?_, ?_⟩
    · rw [ht.1]
      change ⟪refl pos, refl (normal pos)⟫_ℝ = 0
      rw [refl.inner_map_map]
      have atFoot := hn.2.1
      rw [hp.1] at atFoot
      exact atFoot
    · intro index
      let sample := refl ∘ target.chart
      have diff : DifferentiableAt ℝ sample target.base := refl.toContinuousLinearEquiv.differentiableAt.comp _
        (ht.smoothAt.differentiableAt (by simp))
      have center : sample target.base = pos := by
        change reflection dim (target.chart target.base) = _
        rw [ht.1]; exact vector_involutive dim pos
      have inside : ∀ᶠ arg in 𝓝 target.base, sample arg ∈ inSpace surface := ht.locally_mem.mono fun _ => onCarrier
      have perp := orthogonal_derivative hp hn diff center inside (axis index)
      have derivative : fderiv ℝ sample target.base (axis index) = refl (first target.chart target.base index) := by
        have derivative := refl.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp target.base
          (ht.smoothAt.differentiableAt (by simp)).hasFDerivAt
        exact congrArg (fun op : Space (dim+4) →L[ℝ] Space (dim+6) => op (axis index)) derivative.fderiv
      rw [derivative] at perp
      change ⟪first target.chart target.base index, refl (normal pos)⟫_ℝ = 0
      rw [← refl.inner_map_map, show refl (refl (normal pos)) = normal pos from vector_involutive dim _]
      exact perp
  obtain ⟨point, hfix⟩ := fixed
  have start : left ⟨point, contains point hfix⟩ ≠ right ⟨point, contains point hfix⟩ := by
    change normal (sigma point).val ≠ reflection dim (normal point.val)
    rw [hfix]; exact excludes_fixed_normal hfix contains closed unit
  have sign := sign_propagates leftCont rightCont distinct options ⟨_, start⟩
  intro point hp
  rw [← Polar.reflection_eq_reflectVector]
  exact sign ⟨point, hp⟩

end Cartan.RoundReflectionNormalSign
