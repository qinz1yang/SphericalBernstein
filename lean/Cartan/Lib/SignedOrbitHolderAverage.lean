import Cartan.Lib.PhysicalPolarTestAverage
import Cartan.Lib.SignedNormalHolderChart
import Cartan.Lib.HolderFieldCalculus

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace Cartan.SignedOrbitHolderAverage

open PhysicalPolarTestAverage PhysicalDistanceHomotopy FoldedGateNormalChart HolderFieldCalculus

variable {dim : ℕ}

private theorem odd_continuous {field : Height dim} (regular : Continuous field) : Continuous (oddPart field) :=
  continuous_const.mul (regular.sub (regular.comp (reflection dim).continuous))

private theorem orbit_continuous {field : Height dim} (regular : Continuous field) (point : Vec (dim + 6)) :
    Continuous (fun element : Group dim => oddPart field (operator element point)) :=
  (odd_continuous regular).comp ((continuous_operator dim).clm_apply continuous_const)

theorem smooth {field : Height dim} (regular : ContDiff ℝ ∞ field) : ContDiff ℝ ∞ (projected field) := by
  have oddSmooth : ContDiff ℝ ∞ (oddPart field) :=
    contDiff_const.mul (regular.sub (regular.comp (reflection dim).contDiff))
  apply contDiff_infty.mpr
  intro order
  exact CompactOrbitTestIntegral.contDiff_integral (mass := mass dim) order
    (field := fun pair : Vec (dim + 6) × (Vec (dim + 6) →L[ℝ] Vec (dim + 6)) => oddPart field (pair.2 pair.1))
    (((contDiff_infty.mp oddSmooth) order).comp (contDiff_snd.clm_apply contDiff_fst)) (continuous_operator dim)

theorem signed (surface : Set (Sphere (dim + 5))) (field : Height dim) : SignedOn dim surface (projected field) := by
  refine ⟨fun rot orth point _ => average_rotated _ (rot, orth) point, ?_⟩
  intro point _
  change (∫ element : Group dim, oddPart field (act element.1 element.2 (reflection dim point)) ∂mass dim) =
    -(∫ element : Group dim, oddPart field (act element.1 element.2 point) ∂mass dim)
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with element
  rw [← Polar.reflection_act]
  let moved := act element.1 element.2 point
  have twice : reflection dim (reflection dim moved) = moved := by
    simp [reflection]
    exact (split dim 6).symm_apply_apply moved
  change 1 / 2 * (field (reflection dim moved) - field (reflection dim (reflection dim moved))) =
    -(1 / 2 * (field moved - field (reflection dim moved)))
  rw [twice]
  ring

theorem agrees {surface : Set (Sphere (dim + 5))} (invar : invariant surface) {field : Height dim}
    (sign : SignedOn dim surface field) : EqOn (projected field) field (Round.inSpace surface) := by
  intro point member
  have fixed (element : Group dim) : oddPart field (operator element point) = field point := by
    have maps : MapsTo (act element.1 element.2) (Round.inSpace surface) (Round.inSpace surface) :=
      mapsTo_iff_image_subset.mpr (invar element.1 element.2).le
    change 1 / 2 * (field (act element.1 element.2 point) - field (reflection dim (act element.1 element.2 point))) = _
    rw [sign.2 _ (maps member), sign.1 _ _ _ member]
    ring
  simp [projected, PhysicalPolarTestAverage.average, fixed]

private theorem half_sub_le {left right cap : ℝ} (first : ‖left‖ ≤ cap) (second : ‖right‖ ≤ cap) :
    ‖(1 / 2 : ℝ) * (left - right)‖ ≤ cap := by
  rw [norm_mul, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num]
  linarith [norm_sub_le left right]

private theorem odd_bound {field : Height dim} {cap : ℝ} (bound : ∀ point, ‖field point‖ ≤ cap)
    (point : Vec (dim + 6)) : ‖oddPart field point‖ ≤ cap := half_sub_le (bound _) (bound _)

private theorem mass_bound {term : Group dim → ℝ} {cap : ℝ} (bound : ∀ element, ‖term element‖ ≤ cap) :
    ‖∫ element, term element ∂mass dim‖ ≤ cap := by
  simpa using norm_integral_le_of_norm_le_const (μ := mass dim) (ae_of_all _ bound)

theorem norm_le {field : Height dim} {cap : ℝ} (bound : ∀ point, ‖field point‖ ≤ cap) (point : Vec (dim + 6)) :
    ‖projected field point‖ ≤ cap := mass_bound fun _ => odd_bound bound _

private theorem weight_isometry (motion : Vec (dim + 6) →ₗᵢ[ℝ] Vec (dim + 6)) (point other : Vec (dim + 6)) :
    weight (motion point) (motion other) = weight point other := by
  simp only [weight, ← motion.map_sub, motion.norm_map]

theorem oscillation_le {field : Height dim} {cap : ℝ} (regular : Continuous field)
    (bound : ∀ point other, ‖field point - field other‖ ≤ cap * weight point other) (point other : Vec (dim + 6)) :
    ‖projected field point - projected field other‖ ≤ cap * weight point other := by
  have integrableAt (base : Vec (dim + 6)) : Integrable (fun element => oddPart field (operator element base)) (mass dim) :=
    (orbit_continuous regular base).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold projected PhysicalPolarTestAverage.average
  rw [← integral_sub (integrableAt point) (integrableAt other)]
  apply mass_bound
  intro element
  let motion := Polar.actLinearIsometry element.1 element.2
  let left := motion point
  let right := motion other
  have moved : weight left right = weight point other := weight_isometry motion point other
  have mirrored : weight (reflection dim left) (reflection dim right) = weight left right :=
    weight_isometry (reflection dim).toLinearIsometry left right
  have combine : oddPart field left - oddPart field right = 1 / 2 *
      ((field left - field right) - (field (reflection dim left) - field (reflection dim right))) := by
    unfold oddPart
    ring
  change ‖oddPart field left - oddPart field right‖ ≤ _
  rw [combine]
  exact half_sub_le ((bound left right).trans_eq (by rw [moved]))
    ((bound _ _).trans_eq (by rw [mirrored, moved]))

theorem tendsto_projected {family : ℕ → Height dim} {field : Height dim} {cap : ℝ}
    (regular : ∀ index, Continuous (family index)) (bounded : ∀ index point, ‖family index point‖ ≤ cap)
    (converges : ∀ point, Tendsto (fun index => family index point) atTop (𝓝 (field point))) (point : Vec (dim + 6)) :
    Tendsto (fun index => projected (family index) point) atTop (𝓝 (projected field point)) := by
  unfold projected PhysicalPolarTestAverage.average
  apply tendsto_integral_of_dominated_convergence (fun _ => cap)
  · exact fun index => (orbit_continuous (regular index) point).aestronglyMeasurable
  · exact integrable_const _
  · exact fun index => ae_of_all _ fun _ => odd_bound (bounded index) _
  · exact ae_of_all _ fun _ => tendsto_const_nhds.mul ((converges _).sub (converges _))

end Cartan.SignedOrbitHolderAverage
