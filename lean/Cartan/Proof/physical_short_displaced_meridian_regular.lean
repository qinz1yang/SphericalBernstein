import Cartan.Spec.physical_short_displaced_meridian_regular
import Cartan.Lib.PhysicalChamberRayGraphRank
import Cartan.Lib.PhysicalChamberRayOrbitPositivity
import Cartan.Lib.PhysicalSectionRayDifferential
import Cartan.Lib.NormalTubeLocal

namespace Cartan.Proof

open PhysicalChamberForms PhysicalDistanceHomotopy

theorem physical_short_displaced_meridian_regular : Cartan.Spec.physical_short_displaced_meridian_regular := by
  intro dim center normal dimension tube bounds height signed short beta label inside
  have dim_ge : 2 ≤ dim := by omega
  let _ : NeZero dim := ⟨by omega⟩
  let site : ℝ × ℝ := (beta, label)
  have member : site ∈ chamber := inside
  obtain ⟨data⟩ := PhysicalMeridianRayRank.exists_chamberRay tube bounds
  have small := (short (data.sample site) (data.sample_mem site)).le
  obtain ⟨regular, rank⟩ := PhysicalChamberRayGraphRank.graph_regular data signed.regular member small
  have actualSmall : |sectionHeight dim center height beta label| ≤ 1 / 1024 := by
    rwa [data.sample_eq site member] at small
  have frame := PhysicalSectionRayDifferential.rayFrame_at tube member
  exact ⟨regular, NormalTube.norm_normalPoint frame.point_unit frame.normal_unit frame.perpendicular _, rank,
    PhysicalChamberRayOrbitPositivity.positive_offsets dim_ge tube bounds member actualSmall⟩

end Cartan.Proof
