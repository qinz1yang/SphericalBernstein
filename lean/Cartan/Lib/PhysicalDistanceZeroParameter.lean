import Cartan.Lib.PhysicalDistanceAreaVariation
import Cartan.Lib.PhysicalDistanceMeridianRank

noncomputable section

open Set
open scoped ContDiff

namespace Cartan.PhysicalDistanceZeroParameter

open PhysicalDistanceHomotopy PhysicalChamberForms

theorem signed_zero (dim : ℕ) (center : PhysicalCenter) : SignedC2 dim center 0 := by
  exact ⟨contDiff_const, by simp, by simp⟩

theorem gate_zero (dim : ℕ) (center : PhysicalCenter) {radius : ℝ} (nonneg : 0 ≤ radius) :
    Gate dim center 0 radius := by
  constructor
  · intro point _
    simpa using nonneg
  · intro beta label _
    have zeroJet (index : Fin 2) : derivAxis index (sectionHeight dim center 0) beta label = 0 := by
      change derivAxis index (fun _ _ => (0 : ℝ)) beta label = 0
      simp [derivAxis]
    simp [distanceSquare, quadratic, zeroJet, sectionHeight, sq_nonneg]

theorem solves_zero {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) : Solves dim center 0 0 := by
  refine ⟨signed_zero dim center, ?_⟩
  intro test signed
  have regular (pair : ℝ × ℝ) (member : pair ∈ chamber) :
      (physicalGeometry dim (displacedSection dim center 0) pair.1 pair.2).metric.PosDef :=
    PhysicalDistanceMeridianRank.displaced_metric_posDef tube bounds (signed_zero dim center).regular member
      (by norm_num [sectionHeight])
  have variation := PhysicalDistanceAreaVariation.graphArea_hasDerivAt (height := 0) tube
    (signed_zero dim center).regular signed.regular regular
  simpa only [sub_zero, one_mul, firstArea] using variation.differentiableAt.hasDerivAt

theorem zero_mem_parameters {dim : ℕ} [NeZero dim] {center : PhysicalCenter}
    {normal : Vec (dim + 6) → Vec (dim + 6)} (tube : PhysicalSignedTube.SignedTube dim center normal)
    (bounds : ChamberBounds dim center) :
    (⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) ∈ parameters dim center :=
  ⟨0, solves_zero tube bounds, gate_zero dim center (by norm_num)⟩

end Cartan.PhysicalDistanceZeroParameter
