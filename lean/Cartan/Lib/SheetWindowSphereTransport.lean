import Cartan.Lib.SheetWindowRetraction
import Cartan.Lib.BoundarylessFullRankImmersion

noncomputable section

open Set Filter Metric Topology Function Manifold
open scoped ContDiff Manifold

namespace Cartan.SheetWindowSphereTransport

open FoldedGateImages FoldedCenterPreparation SheetWindowRetraction

def LiftAt {Ambient : Type*} [NormedAddCommGroup Ambient] [NormedSpace ℝ Ambient]
    (retract : Ambient → Ambient) (sheet : Set Ambient) (point : Ambient) : Prop :=
  ∃ lift : Ambient → Ambient, ContDiffAt ℝ ∞ lift point ∧ lift point ∈ sheet ∧
    retract (lift point) = point ∧
    ∀ᶠ arg in 𝓝 point, ∀ preimage ∈ sheet, retract preimage = arg → lift arg = preimage

private instance dimensionFact (dim : ℕ) : Fact (Module.finrank ℝ (Vec (dim + 1)) = dim + 1) := ⟨by simp⟩

theorem sphere_image_of_lifts {dim : ℕ} {surface limit : Surface dim}
    (parametrized : SphereImage dim (surface : Set _)) {retract : Vec (dim + 6) → Vec (dim + 6)}
    (regular : ContDiff ℝ ∞ retract) (maps : MapsTo retract (carrier surface) (carrier limit))
    (lifts : ∀ point ∈ carrier limit, LiftAt retract (carrier surface) point) :
    SphereImage dim (limit : Set _) := by
  obtain ⟨embedding, embedded, image⟩ := parametrized
  let raw : Sphere (dim + 4) → Vec (dim + 6) := Subtype.val ∘ embedding
  have rawMem (source) : raw source ∈ carrier surface := ⟨embedding source, image ▸ mem_range_self source, rfl⟩
  have enters (source) := maps (rawMem source)
  have unit (source) : retract (raw source) ∈ sphere (0 : Vec (dim + 6)) 1 := by
    obtain ⟨point, _, equal⟩ := enters source
    exact equal ▸ point.property
  let output : Sphere (dim + 4) → Sphere (dim + 5) := fun source => ⟨retract (raw source), unit source⟩
  have rawReg : ContMDiff (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) ∞ raw :=
    contMDiff_coe_sphere.comp embedded.contMDiff
  have outReg : ContMDiff (𝓡 (dim + 4)) (𝓡 (dim + 5)) ∞ output :=
    (regular.contMDiff.comp rawReg).codRestrict_sphere unit
  have outInjective : Injective output := by
    intro left right equal
    obtain ⟨lift, _, _, _, reads⟩ := lifts _ (enters left)
    have atPoint := mem_of_mem_nhds reads
    have readLeft := atPoint (raw left) (rawMem left) rfl
    have readRight := atPoint (raw right) (rawMem right) (congrArg Subtype.val equal.symm)
    exact embedded.isEmbedding.injective (Subtype.ext (readLeft.symm.trans readRight))
  have outRank (source) : Injective (mfderiv (𝓡 (dim + 4)) (𝓡 (dim + 5)) output source) := by
    obtain ⟨lift, liftReg, _, _, reads⟩ := lifts _ (enters source)
    let back : Sphere (dim + 5) → Vec (dim + 6) := lift ∘ Subtype.val
    have backDiff : MDifferentiableAt (𝓡 (dim + 5)) 𝓘(ℝ, Vec (dim + 6)) back (output source) := by
      change ContDiffAt ℝ ∞ lift ((output source).val) at liftReg
      exact (liftReg.comp_contMDiffAt (f := (Subtype.val : Sphere (dim + 5) → Vec (dim + 6)))
        (x := output source) (contMDiff_coe_sphere (n := dim + 5) (output source))).mdifferentiableAt (by simp)
    have agrees : raw =ᶠ[𝓝 source] back ∘ output := by
      have near := (regular.continuous.comp rawReg.continuous).tendsto source
      filter_upwards [near.eventually reads] with other ho
      exact (ho (raw other) (rawMem other) rfl).symm
    have injRaw : Injective (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) raw source) := by
      rw [show raw = Subtype.val ∘ embedding from rfl, mfderiv_comp _
        ((contMDiff_coe_sphere (m := ∞) (embedding source)).mdifferentiableAt (by simp))
        (embedded.contMDiff.mdifferentiableAt (by simp))]
      exact (injective_mvfderiv_subtypeVal_sphere (E := Vec (dim + 6)) (n := dim + 5) (embedding source)).comp
        (embedded.isImmersion.mfderiv_injective (by simp) source)
    have chain := agrees.mfderiv_eq (I := 𝓡 (dim + 4)) (I' := 𝓘(ℝ, Vec (dim + 6)))
    rw [mfderiv_comp source backDiff (outReg.mdifferentiableAt (by simp))] at chain
    intro left right equal
    apply injRaw
    rw [chain]
    simp only [ContinuousLinearMap.comp_apply, equal]
  refine ⟨output, ⟨BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv (by simp) outReg outRank,
    (outReg.continuous.isClosedEmbedding outInjective).isEmbedding⟩, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨source, rfl⟩
    obtain ⟨point, member, equal⟩ := enters source
    exact (show point = output source from Subtype.ext equal) ▸ member
  · intro point member
    obtain ⟨lift, _, ⟨preimage, hpre, equal⟩, mapsBack, _⟩ := lifts point.val ⟨point, member, rfl⟩
    obtain ⟨source, hs⟩ := image.symm ▸ hpre
    refine ⟨source, Subtype.ext ?_⟩
    change retract ((embedding source).val) = point.val
    rw [hs, equal, mapsBack]

end Cartan.SheetWindowSphereTransport
