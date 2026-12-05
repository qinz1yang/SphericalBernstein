import Cartan.Lib.FoldedSignedMeridianExtension
import Cartan.Lib.TracePlaneMatrixLift

noncomputable section

open Set Filter Function Manifold
open scoped ContDiff Topology Manifold

namespace Cartan.FoldedLocalMeridianPrescription

open Folded FoldedCenterPreparation FoldedSignedMeridianExtension Polar TracePlane

def LocalValues {Index : Type*} (position : Index → Vec 4) (value : Index → ℝ) : Prop :=
  ∀ point : Vec 4, ∃ region ∈ 𝓝 point, ∃ field : Vec 4 → ℝ,
    ContDiffOn ℝ ∞ field region ∧ ∀ index, position index ∈ region → field (position index) = value index

theorem localValues_of_closure {Index : Type*} {position : Index → Vec 4} {value : Index → ℝ}
    (onClosure : ∀ point ∈ closure (range position), ∃ region ∈ 𝓝 point, ∃ field : Vec 4 → ℝ,
      ContDiffOn ℝ ∞ field region ∧ ∀ index, position index ∈ region → field (position index) = value index) :
    LocalValues position value := by
  intro point
  by_cases near : point ∈ closure (range position)
  · exact onClosure point near
  · exact ⟨(closure (range position))ᶜ, isClosed_closure.isOpen_compl.mem_nhds near, fun _ => 0,
      contDiffOn_const, fun index outside => (outside (subset_closure (mem_range_self index))).elim⟩

theorem global_values {Index : Type*} {position : Index → Vec 4} {value : Index → ℝ}
    (germs : LocalValues position value) : ∃ field : Vec 4 → ℝ,
      ContDiff ℝ ∞ field ∧ ∀ index, field (position index) = value index := by
  let allowed := fun point : Vec 4 => {scalar : ℝ | ∀ index, position index = point → scalar = value index}
  have convex (point : Vec 4) : Convex ℝ (allowed point) := by
    intro left hl right hr a b _ _ total index eq
    rw [hl index eq, hr index eq, ← add_smul, total, one_smul]
  obtain ⟨field, fits⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤)
    (𝓘(ℝ, Vec 4)) convex (by
      intro point
      obtain ⟨region, near, field, smooth, values⟩ := germs point
      refine ⟨region, near, field, contMDiffOn_iff_contDiffOn.mpr smooth, ?_⟩
      intro p inside index eq
      subst p
      exact values index inside)
  exact ⟨field, contMDiff_iff_contDiff.mp field.contMDiff, fun index => fits (position index) index rfl⟩

theorem project_smooth : ContDiff ℝ ∞ project := by
  apply contDiff_pi.mpr
  intro index
  fin_cases index <;> simp [project, eigenvalues] <;> fun_prop

theorem project_fromPlane (point : Plane) : project (fromPlane point) = point := by
  have rootsEq : eigenvalues (fromPlane point) = roots point := eigenvalues_coordOfValues (sum_roots point) _ _
  ext index
  fin_cases index
  · exact congrFun rootsEq 0
  · exact congrFun rootsEq 1
  · rfl
  · rfl

def orbitPosition {Index : Type*} (sample : Index → Vec 4) (test : Index × Bool × Weyl) : Vec 4 :=
  fromPlane (move test.2.2 (project (if test.2.1 then reflectSample (sample test.1) else sample test.1)))

def orbitValue {Index : Type*} (prescribed : Index → ℝ) (test : Index × Bool × Weyl) : ℝ :=
  if test.2.1 then -prescribed test.1 else prescribed test.1

theorem signed_from_local_values {Index : Type*} {dim : ℕ} (hdim : 1 ≤ dim)
    (sample : Index → Vec 4) (prescribed : Index → ℝ)
    (germs : LocalValues (orbitPosition sample) (orbitValue prescribed)) :
    ∃ force, SignedForce dim force ∧ ∀ axis : Vec dim, ‖axis‖ = 1 →
      ∀ index, force (meridianPoint axis (sample index)) = prescribed index := by
  obtain ⟨field, smooth, values⟩ := global_values germs
  let avg := average (field ∘ fromPlane)
  let restricted := avg ∘ project
  have regular : ContDiff ℝ ∞ restricted := (contDiff_average (smooth.comp contDiff_fromPlane)).comp project_smooth
  have walls : WallSymmetries restricted := by
    intro coord perm sign signed
    obtain ⟨unit, hunit⟩ : ∃ unit : ℤˣ, ((unit : ℤ) : ℝ) = sign := by
      rcases signed with rfl | rfl
      · exact ⟨1, by simp⟩
      · exact ⟨-1, by simp⟩
    let symmetry : Weyl := (perm, unit)
    have reorderEq : reorder coord perm sign = fromPlane (move symmetry (project coord)) := by
      rw [fromPlane_move, fromPlane_project]
      exact congrArg (reorder coord perm) hunit.symm
    change avg (project (reorder coord perm sign)) = avg (project coord)
    rw [reorderEq, project_fromPlane]
    exact symmetric_average _ _ _
  obtain ⟨force, signed, part⟩ := extend_signed_part hdim restricted regular walls
  have averageValue (index : Index) (flip : Bool) :
      restricted (if flip then reflectSample (sample index) else sample index) =
        (if flip then -prescribed index else prescribed index) := by
    let coord := if flip then reflectSample (sample index) else sample index
    let target := if flip then -prescribed index else prescribed index
    have prescribedOrbit (symmetry : Weyl) : (field ∘ fromPlane) (move symmetry (project coord)) = target :=
      values (index, flip, symmetry)
    change (Fintype.card Weyl : ℝ)⁻¹ * (∑ symmetry : Weyl, (field ∘ fromPlane) (move symmetry (project coord))) = target
    simp only [prescribedOrbit, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  refine ⟨force, signed, fun axis unitAxis index => ?_⟩
  rw [part axis unitAxis, show restricted (sample index) = prescribed index from averageValue index false,
    show restricted (reflectSample (sample index)) = -prescribed index from averageValue index true]
  ring

end Cartan.FoldedLocalMeridianPrescription
