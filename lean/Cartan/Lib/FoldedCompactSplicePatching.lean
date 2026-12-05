import Cartan.Lib.FoldedSpliceSpectralActions

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Cartan.FoldedCompactSplicePatching

open FoldedSpliceSpectralActions FoldedLocalMeridianPrescription

theorem fibre_neighborhood {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {domain : Set X} (compact : IsCompact domain) {chart : X → Y} (continuity : ContinuousOn chart domain) {target : Y}
    {good : X → Prop} (atFibre : ∀ base ∈ domain, chart base = target → ∀ᶠ p in 𝓝 base, good p) :
    ∀ᶠ y in 𝓝 target, ∀ p ∈ domain, chart p = y → good p := by
  let inner := _root_.interior {p | good p}
  have closed := ((compact.diff (isOpen_interior (s := {p | good p}))).image_of_continuousOn (continuity.mono sdiff_subset)).isClosed
  have excludes : target ∉ chart '' (domain \ inner) := by
    rintro ⟨p, ⟨member, outside⟩, eq⟩
    exact outside (mem_interior_iff_mem_nhds.mpr (atFibre p member eq))
  filter_upwards [closed.isOpen_compl.mem_nhds excludes] with y hy p hp eq
  apply interior_subset (s := {p | good p})
  by_contra no
  exact hy ⟨p, ⟨hp,no⟩,eq⟩

variable {Source Tests : Type*} [TopologicalSpace Source] {domain : Set Source}

theorem patches (compact : IsCompact domain) (chart : Source → Vec 4) (continuity : ContinuousOn chart domain)
    (test : Tests → Source) (included : ∀ i, test i ∈ domain) (values : Tests → ℝ)
    (localPatch : ∀ base ∈ domain, ∃ field : Vec 4 → ℝ,
      (∀ᶠ p in 𝓝 (chart base), ContDiffAt ℝ ∞ field p) ∧
      ∀ g : Group, ∀ other ∈ domain, shift g (chart other) = chart base →
        ∀ᶠ q in 𝓝 other, ∀ i, test i = q → field (shift g (chart q)) = unitSign g.2 * values i) :
    LocalValues (orbitPosition (chart ∘ test)) (orbitValue values) := by
  apply localValues_of_closure
  intro pos inClosure
  let image := fun g : Group => (shift g ∘ chart) '' domain
  have cls (g : Group) : IsClosed (image g) :=
    (compact.image_of_continuousOn ((shift_smooth g).continuous.comp_continuousOn continuity)).isClosed
  have member : pos ∈ ⋃ g, image g := by
    apply closure_minimal _ (isClosed_iUnion_of_finite cls) inClosure
    rintro _ ⟨⟨i,b,w⟩,rfl⟩
    rw [orbit_eq]
    exact mem_iUnion.mpr ⟨groupOf b w, test i, included i, rfl⟩
  obtain ⟨origin,base,hbase,position⟩ := mem_iUnion.mp member
  change shift origin (chart base) = pos at position
  subst pos
  obtain ⟨field, regular, agreement⟩ := localPatch base hbase
  let undo := shift origin⁻¹
  have undo_self (x : Vec 4) : undo (shift origin x) = x := by simp [undo, shift_mul, shift_one]
  let answer := fun x => unitSign origin.2 * field (undo x)
  have pull : Continuous undo := (shift_smooth _).continuous
  have smooth : ∀ᶠ x in 𝓝 (shift origin (chart base)), ContDiffAt ℝ ∞ answer x := by
    have h := pull.continuousAt (x := shift origin (chart base))
    have pre := h.tendsto.eventually ((undo_self (chart base)).symm ▸ regular)
    filter_upwards [pre] with x hx
    exact contDiffAt_const.mul (hx.comp x (shift_smooth _).contDiffAt)
  have good (g : Group) : ∀ᶠ y in 𝓝 (shift origin (chart base)), ∀ p ∈ domain, shift g (chart p) = y →
      ∀ i, test i = p → answer (shift g (chart p)) = unitSign g.2 * values i := by
    apply fibre_neighborhood compact ((shift_smooth g).continuous.comp_continuousOn continuity)
    intro other ho eq
    change shift g (chart other) = shift origin (chart base) at eq
    have eq' : shift (g * origin⁻¹) (chart other) = chart base := by rw [← shift_mul, eq]; exact undo_self _
    filter_upwards [agreement (g * origin⁻¹) other ho eq'] with q h i hi
    change unitSign origin.2 * field (shift origin⁻¹ (shift g (chart q))) = _
    rw [shift_mul, h i hi, ← mul_assoc, ← FoldedSpliceSpectralActions.sign_mul]
    change unitSign (origin.2 * (g.2 * origin.2⁻¹)) * values i = _
    rw [mul_left_comm, mul_inv_cancel, mul_one]
  obtain ⟨region, shrunk, openSet, center⟩ := eventually_nhds_iff.mp (smooth.and (Filter.eventually_all.mpr good))
  refine ⟨region,openSet.mem_nhds center,answer,fun x hx => (shrunk x hx).1.contDiffWithinAt,?_⟩
  rintro ⟨i,b,w⟩ hi
  rw [orbit_eq] at hi ⊢
  have eq := (shrunk _ hi).2 (groupOf b w) (test i) (included i) rfl i rfl
  exact eq.trans (by cases b <;> simp [orbitValue, unitSign, groupOf])

end Cartan.FoldedCompactSplicePatching
