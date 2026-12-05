import Mathlib

noncomputable section

open Set Topology Filter

namespace Cartan.PairedUnitFieldCover

variable {Base Vector : Type*} [TopologicalSpace Base] [NormedAddCommGroup Vector] [NormedSpace ℝ Vector]

def Total (fiber : Base → Set Vector) := {pair : Base × Vector // pair.2 ∈ fiber pair.1}

instance (fiber : Base → Set Vector) : TopologicalSpace (Total fiber) := inferInstanceAs (TopologicalSpace (Subtype _))

def projection {fiber : Base → Set Vector} (pair : Total fiber) : Base := pair.val.1

def HasLocalFields (fiber : Base → Set Vector) : Prop :=
  ∀ base, ∃ domain : Set Base, base ∈ domain ∧ IsOpen domain ∧ ∃ field : domain → Vector,
    Continuous field ∧ ∀ point, field point ≠ 0 ∧ fiber point.val = {field point, -field point}

theorem isCovering {fiber : Base → Set Vector} (localFields : HasLocalFields fiber) :
    IsCoveringMap (projection (fiber := fiber)) := by
  classical
  intro base
  obtain ⟨domain, inside, opened, field, smooth, values⟩ := localFields base
  let proj : Total fiber → Base := projection
  have hproj : Continuous proj := continuous_fst.comp continuous_subtype_val
  let Over := (proj ⁻¹' domain : Set (Total fiber))
  let foot : Over → domain := fun point => ⟨proj point.val, point.property⟩
  let vec : Over → Vector := fun point => point.val.val.2
  have hf : Continuous foot := (hproj.comp continuous_subtype_val).subtype_mk _
  have hv : Continuous vec := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have options (point : Over) : vec point = field (foot point) ∨ vec point = -field (foot point) := by
    have hin := point.val.property
    change vec point ∈ fiber (foot point).val at hin
    rwa [(values _).2] at hin
  have different (point : domain) : field point ≠ -field point := by
    intro same
    have cancel : (2 : ℝ) • field point = 0 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
      exact (congrArg (· + field point) same).trans (neg_add_cancel _)
    exact (values point).1 ((smul_eq_zero.mp cancel).resolve_left (by norm_num))
  let positive := {point : Over | vec point = field (foot point)}
  have closed : IsClosed positive := isClosed_eq hv (smooth.comp hf)
  have op : IsOpen positive := by
    have compl : positive = {point : Over | vec point = -field (foot point)}ᶜ := by
      ext point
      change (vec point = _) ↔ ¬vec point = _
      exact ⟨fun eq eq' => different _ (eq.symm.trans eq'), fun ne => (options point).resolve_right ne⟩
    rw [compl]
    exact (isClosed_eq hv (smooth.comp hf).neg).isOpen_compl
  let side : Over → Bool := fun point => decide (point ∈ positive)
  have hside : Continuous side := by
    apply (continuous_bool_rng true).mpr
    simpa [side, Set.preimage] using (show IsClopen positive from ⟨closed, op⟩)
  let select : domain × Bool → Vector := fun input => if input.2 = true then field input.1 else -field input.1
  have hselect : Continuous select := by
    apply continuous_prod_of_discrete_right.mpr
    intro value
    cases value
    · simp only [select, Bool.false_eq_true, if_false]
      exact smooth.neg
    · simpa [select] using smooth
  let back : domain × Bool → Over := fun input =>
    ⟨⟨(input.1.val, select input), by rw [(values _).2]; by_cases h : input.2 = true <;> simp [select, h]⟩, input.1.property⟩
  have hb : Continuous back :=
    (((continuous_subtype_val.comp continuous_fst).prodMk hselect).subtype_mk _).subtype_mk _
  let chart : Over ≃ₜ domain × Bool := {
    toFun := fun point => (foot point, side point)
    invFun := back
    left_inv := by
      intro point
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · rfl
      change select (foot point, side point) = vec point
      rcases options point with hp | hn
      · have hm : point ∈ positive := hp
        simp [select, side, hm, hp]
      · have hm : point ∉ positive := fun he => different _ (he.symm.trans hn)
        simp [select, side, hm, hn]
    right_inv := by
      rintro ⟨point, sideValue⟩
      refine Prod.ext ?_ ?_
      · rfl
      cases sideValue <;> simp [side, back, positive, vec, foot, proj, projection, select, Ne.symm (different point)]
    continuous_toFun := hf.prodMk hside
    continuous_invFun := hb }
  exact (show IsEvenlyCovered proj base Bool from
    ⟨inferInstance, domain, inside, opened, opened.preimage hproj, chart, fun _ => rfl⟩).to_isEvenlyCovered_preimage

theorem exists_section [SimplyConnectedSpace Base] [LocallyPathConnectedSpace Base]
    {fiber : Base → Set Vector} (localFields : HasLocalFields fiber) :
    ∃ field : Base → Vector, Continuous field ∧ ∀ point, field point ∈ fiber point := by
  classical
  let base : Base := Classical.arbitrary _
  obtain ⟨domain, inside, _, field, _, values⟩ := localFields base
  let origin : Total fiber := ⟨(base, field ⟨base, inside⟩), by rw [(values ⟨base, inside⟩).2]; simp⟩
  obtain ⟨lift, ⟨_, hright⟩, _⟩ := (isCovering localFields).existsUnique_continuousMap_lifts
    (ContinuousMap.id Base) base origin rfl
  refine ⟨fun point => (lift point).val.2, (continuous_snd.comp continuous_subtype_val).comp lift.continuous, ?_⟩
  intro point
  have eq : (lift point).val.1 = point := congrFun hright point
  have member := (lift point).property
  rw [eq] at member
  exact member

end Cartan.PairedUnitFieldCover
