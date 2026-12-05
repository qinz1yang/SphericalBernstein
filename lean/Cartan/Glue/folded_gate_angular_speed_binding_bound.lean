import Cartan.Spec.folded_gate_angular_speed_binding_bound
import Cartan.Spec.folded_binding_center_frame_control
import Cartan.Spec.folded_binding_graph_ray_control
import Cartan.Spec.folded_binding_ray_conormal_lower_bound
import Cartan.Spec.folded_binding_compact_field_pullback
import Cartan.Spec.folded_binding_pairing_differential
import Cartan.Spec.folded_binding_weighted_product_jet

namespace Cartan.Glue

open BindingSpeedEstimates SharpContinuation
open scoped Matrix.Norms.Frobenius

theorem folded_gate_angular_speed_binding_bound :
    Cartan.Spec.folded_binding_center_frame_control →
    Cartan.Spec.folded_binding_graph_ray_control →
    Cartan.Spec.folded_binding_ray_conormal_lower_bound →
    Cartan.Spec.folded_binding_compact_field_pullback →
    Cartan.Spec.folded_binding_pairing_differential →
    Cartan.Spec.folded_binding_weighted_product_jet →
    Cartan.Spec.folded_gate_angular_speed_binding_bound := by
  intro frameBounds rayBounds transverse pullback innerBound productBound
  intro moving dim large param tube rows caps sectionMap buffer force time map height solution gate
    normal surface speed smooth signed angular regular represents
  have positive : 0 < param := by
    have dimension : (8 : ℝ) ≤ dim := by exact_mod_cast large
    exact div_pos (by norm_num) (by linarith : 0 < (dim : ℝ) - 1)
  let axis : Vec dim := EuclideanSpace.single ⟨0, by omega⟩ 1
  have unitAxis : ‖axis‖ = 1 := by simp [axis]
  let radius := FoldedLogMeridianWeights.radius param
  let pole := BindingSolutionNormalSecants.pole axis
  let point := sample axis sectionMap height
  let column := angleColumn axis sectionMap height
  let normals : Field (Vec (dim + 6)) := fun logq label => normal (point logq label)
  let numerator : Field ℝ := fun logq label => speed (point logq label)
  have center := frameBounds moving param positive tube rows caps buffer
  have rays : RayControl radius (Round.inSpace (Set.range map)) pole point column :=
    rayBounds moving dim large tube rows caps buffer center force time map height solution gate axis unitAxis
  have lower := transverse moving dim large tube rows caps buffer center force time map height
    solution gate normal surface axis unitAxis rays.samples
  have poleFixed : reflection dim pole = pole := by
    apply (coordinates dim).injective
    dsimp only [pole]
    rw [Polar.coordinates_reflection, BindingSolutionNormalSecants.pole_blocks]
    simp
  have speedZero : speed pole = 0 := by
    have signAtPole := signed.2 pole rays.pole_mem
    rw [poleFixed] at signAtPole
    linarith
  obtain ⟨valueBound, speedDeriv⟩ := pullback (dim + 4) (Set.range map) surface.closed ℝ speed
    smooth radius pole point rays.pole_mem rays.samples rays.displacement rays.motion
  have size : ScaledValue radius numerator := by simpa only [speedZero, sub_zero, numerator] using valueBound
  have normalDeriv := (pullback (dim + 4) (Set.range map) surface.closed (Vec (dim + 6)) normal
    surface.unit.1 radius pole point rays.pole_mem rays.samples rays.displacement rays.motion).2
  have coefficientDeriv : ScaledDifferential radius (pairing column normals) := by
    apply innerBound (dim + 6) radius column normals _ rays.column_motion normalDeriv
    intro logq nonneg label inside
    have valid : label ∈ labels := ⟨by linarith [inside.1, Real.pi_pos], inside.2.le⟩
    obtain ⟨patch, atPoint⟩ := surface.closed.2.2 _ (rays.samples logq label valid)
    exact ⟨rays.column_norm logq nonneg label inside, (surface.unit.2 _ patch atPoint).1.le⟩
  exact productBound param sectionMap center.metric radius (fun logq _ =>
    FoldedLogMeridianWeights.radius_pos positive logq) numerator (pairing column normals) angular
    regular (fun logq label valid => represents logq label valid axis unitAxis) size speedDeriv lower
    coefficientDeriv

end Cartan.Glue
