import Mathlib

noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

theorem exists_continuousOn_ae_eq_of_isLindelof
    {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (μ : Measure X) [μ.IsOpenPosMeasure] {Ω : Set X} {w : X → Y}
    (hΩ : IsLindelof Ω)
    (hloc : ∀ x ∈ Ω, ∃ (U : Set X) (f : X → Y),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ContinuousOn f U ∧ f =ᵐ[μ.restrict U] w) :
    ∃ v : X → Y, ContinuousOn v Ω ∧ v =ᵐ[μ.restrict Ω] w := by
  classical
  choose U f hU hxU hsub hcont hae using (fun x : Ω => hloc x x.property)
  let v : X → Y := fun x => if hx : x ∈ Ω then f ⟨x, hx⟩ x else w x
  have hoverlap (i j : Ω) : EqOn (f i) (f j) (U i ∩ U j) := by
    apply μ.eqOn_open_of_ae_eq _ ((hU i).inter (hU j))
      ((hcont i).mono inter_subset_left) ((hcont j).mono inter_subset_right)
    have hi : f i =ᵐ[μ.restrict (U i ∩ U j)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hae i)
    have hj : f j =ᵐ[μ.restrict (U i ∩ U j)] w :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hae j)
    exact hi.trans hj.symm
  have hvlocal (i : Ω) : EqOn v (f i) (U i) := by
    intro x hx
    have hxΩ := hsub i hx
    dsimp only [v]
    rw [dite_eq_left hxΩ]
    exact hoverlap ⟨x, hxΩ⟩ i ⟨hxU ⟨x, hxΩ⟩, hx⟩
  have hvc : ContinuousOn v Ω := by
    apply continuousOn_of_locally_continuousOn
    intro x hx
    let i : Ω := ⟨x, hx⟩
    refine ⟨U i, hU i, hxU i, ?_⟩
    exact ((hcont i).congr (hvlocal i)).mono inter_subset_right
  have hcover : (⋃ i : Ω, U i) = Ω := by
    apply Subset.antisymm
    · exact iUnion_subset hsub
    · intro x hx
      exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  obtain ⟨T, hT, hTcover⟩ := hΩ.elim_countable_subcover U hU (by rw [hcover])
  have hTU : (⋃ i ∈ T, U i) = Ω := hTcover.antisymm'
    (iUnion₂_subset fun i _ => hsub i)
  have hvae : v =ᵐ[μ.restrict (⋃ i ∈ T, U i)] w := by
    apply (ae_restrict_biUnion_iff U hT _).mpr
    intro i hi
    filter_upwards [hae i, ae_restrict_mem (hU i).measurableSet] with x hx hxU'
    exact (hvlocal i hxU').trans hx
  rw [hTU] at hvae
  exact ⟨v, hvc, hvae⟩

theorem exists_continuousOn_ae_eq_of_locally_continuousOn_ae_eq
    {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y]
    (μ : Measure X) [μ.IsOpenPosMeasure] {Ω : Set X} {w : X → Y}
    (hloc : ∀ x ∈ Ω, ∃ (U : Set X) (f : X → Y),
      IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧ ContinuousOn f U ∧ f =ᵐ[μ.restrict U] w) :
    ∃ v : X → Y, ContinuousOn v Ω ∧ v =ᵐ[μ.restrict Ω] w :=
  exists_continuousOn_ae_eq_of_isLindelof μ (HereditarilyLindelofSpace.isLindelof Ω) hloc

end MeasureTheory
