import Cartan.Spec.physical_slab_weighted_half_reduction
import Cartan.Proof.physical_slab_weighted_half_reduction.Geometry
import Cartan.Proof.physical_slab_weighted_half_reduction.Integration

open Set MeasureTheory

namespace Cartan.Proof

open PhysicalChordGauge PhysicalDistanceHomotopy PhysicalGraphChamberProfile WeightedSlabHalves

theorem physical_slab_weighted_half_reduction : Cartan.Spec.physical_slab_weighted_half_reduction := by
  intro dim center normal height allowed tube signed short
  dsimp only
  intro charts null
  obtain ⟨insideFront, insideBack, frontMeas, backMeas, separate, principal⟩ := halves allowed tube signed short
  refine ⟨insideFront, ?_⟩
  intro weight profile continuous reads
  have degree : 2 * halfDim dim = dim + 4 := by rcases allowed with rfl | rfl <;> decide
  rw [principal] at null
  simpa only [sphere_integral, MeridianProfileLocalization.halfIntegral] using
    normalized_integral degree charts insideFront insideBack frontMeas backMeas separate null weight continuous
      (fun point member => profile_reflection reads (principal.symm ▸ Or.inl member))

end Cartan.Proof
