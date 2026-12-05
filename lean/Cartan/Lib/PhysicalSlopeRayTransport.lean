import Cartan.Lib.PhysicalSlopeCharts
import Cartan.Lib.PhysicalTubeTransfer
import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set Metric Manifold Topology Function
open scoped Manifold ContDiff

namespace Cartan.PhysicalSlopeRayTransport

open PhysicalSlopeCharts PhysicalTubeTransfer PhysicalSignedTube

theorem regular_of_decode {dim : ℕ} {base : Parametrization dim} {normal : AmbientField dim}
    (position_smooth : ContMDiff (𝓡 (dim + 4)) (𝓡 (dim + 6)) 4 (fun foot => (base foot).val))
    (field_smooth : ContMDiff (𝓡 (dim + 4)) (𝓡 (dim + 6)) 3 (fun foot => normal (base foot).val))
    (rank : FullRank base normal)
    (decode : PartialDiffeomorph (𝓡 (dim + 4)) (𝓡 (dim + 4)) (Vec (dim + 4)) (Sphere (dim + 4)) 4)
    (domain : ball (0 : Vec (dim + 4)) 4 ⊆ decode.source) :
    RegularRay (fun site => (base (decode site)).val) (fun site => normal (base (decode site)).val) := by
  refine ⟨(field_smooth.comp_contMDiffOn ((decode.contMDiffOn.mono domain).of_le (by decide))).contDiffOn, ?_⟩
  have ray_smooth : ContMDiff ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) (𝓡 (dim + 6)) 3 (rayMap base normal) :=
    ((Real.contDiff_cos.contMDiff.comp contMDiff_snd).smul
      ((position_smooth.of_le (by decide)).comp contMDiff_fst)).add
      ((Real.contDiff_sin.contMDiff.comp contMDiff_snd).smul (field_smooth.comp contMDiff_fst))
  intro site member time small
  have decode_diff := decode.mdifferentiableAt (by decide) (domain member)
  have decode_inj := ((decode.isLocalDiffeomorphAt _ _ _ (domain member)).isInvertible_mfderiv (by decide)).bijective.1
  have height_bounds := abs_lt.mp small
  have ray_inj := rank (decode site, time) ⟨mem_univ _, height_bounds.1.le, height_bounds.2.le⟩
  apply RoundVar.injective_of_mfderiv_eq
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  change Injective (mfderiv ((𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) (𝓡 (dim + 6))
    (rayMap base normal ∘ Prod.map decode (@id ℝ)) (site, time))
  rw [mfderiv_comp (I' := (𝓡 (dim + 4)).prod 𝓘(ℝ, ℝ)) _ (ray_smooth.mdifferentiableAt (by decide))
    (decode_diff.prodMap mdifferentiableAt_id), mfderiv_prodMap decode_diff mdifferentiableAt_id, mfderiv_id]
  apply ray_inj.comp
  intro first second equal
  have horizontal := congrArg Prod.fst equal
  have vertical := congrArg Prod.snd equal
  exact Prod.ext (decode_inj horizontal) vertical

end Cartan.PhysicalSlopeRayTransport
