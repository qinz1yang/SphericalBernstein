import Cartan.Lib.PhysicalDistanceHomotopy

noncomputable section

namespace Cartan.PhysicalMeridianRayData

open PhysicalChamberForms PhysicalSignedTube

structure ChamberRay (dim : ℕ) (center : PhysicalCenter) where
  sample : ℝ × ℝ → Vec (dim + 6)
  ray : (ℝ × ℝ) × ℝ → Vec 4
  sample_smooth : ContDiff ℝ 2 sample
  ray_smooth : ContDiff ℝ 2 ray
  sample_mem : ∀ site, sample site ∈ Round.inSpace (surface dim center)
  sample_eq : ∀ site ∈ chamber, sample site = Polar.sectionPoint dim (physicalPoint center site.1 site.2)
  ray_eq : ∀ site ∈ chamber, ∀ offset, ray (site, offset) = Round.normalPoint (physicalPoint center site.1 site.2)
    (compactNormal (physicalPoint center) site.1 site.2) offset
  ray_rank : ∀ site ∈ chamber, ∀ offset : ℝ, |offset| ≤ 1 / 1024 → Function.Injective (fderiv ℝ ray (site, offset))

end Cartan.PhysicalMeridianRayData
