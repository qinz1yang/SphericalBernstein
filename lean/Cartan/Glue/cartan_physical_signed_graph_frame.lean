import Cartan.Spec.cartan_physical_signed_graph_frame
import Cartan.Spec.cartan_fitted_angle_sphere_regular
import Cartan.Spec.cartan_fitted_angle_uniform_tube_bound
import Cartan.Spec.round_positive_normal_on_height_graph
import Cartan.Spec.cartan_fitted_graph_closed_samples
import Cartan.Spec.cartan_fitted_graph_normal_character
import Cartan.Spec.cartan_fitted_graph_meridian_calibration

namespace Cartan.Glue

theorem cartan_physical_signed_graph_frame :
    Cartan.Spec.cartan_fitted_angle_sphere_regular →
    Cartan.Spec.cartan_fitted_angle_uniform_tube_bound →
    Cartan.Spec.round_positive_normal_on_height_graph →
    Cartan.Spec.cartan_fitted_graph_closed_samples →
    Cartan.Spec.cartan_fitted_graph_normal_character →
    Cartan.Spec.cartan_fitted_graph_meridian_calibration →
    Cartan.Spec.cartan_physical_signed_graph_frame := by
  intro lift bound build sample character calibrate k center base baseNormal hk hb hp frame tube
  obtain ⟨height, regular, angles⟩ := lift k center hk hb
  have small := bound k center height hk hp regular.continuous angles
  obtain ⟨graph, normal, embedded, position, positive⟩ := build k base baseNormal _ height
    frame.toNormalEmbedding tube regular (fun foot => (small foot).2)
  let ray := PhysicalGraphRaySamples.rayAlong base baseNormal height
  have rayContinuous : Continuous ray := by
    have pointContinuous : Continuous (fun foot => (base foot).val) :=
      continuous_subtype_val.comp frame.embedded.contMDiff.continuous
    have normalContinuous := frame.smoothNormal.continuous
    exact ((Real.continuous_sin.comp regular.continuous).neg.smul pointContinuous).add
      ((Real.continuous_cos.comp regular.continuous).smul normalContinuous)
  obtain ⟨points, rays, image⟩ := sample k center base baseNormal height graph hk frame angles position
  obtain ⟨invariant, reflected, rotatedNormal, reflectedNormal⟩ :=
    character k center graph normal ray hk embedded points rays image positive
  obtain ⟨sectionNormal, pairing⟩ := calibrate k center graph normal ray hk hp embedded points rays
    image rayContinuous positive rotatedNormal reflectedNormal
  exact ⟨graph, normal, ⟨embedded, image, points, invariant, reflected, rotatedNormal, reflectedNormal,
    sectionNormal⟩, fun foot => ⟨height foot, (small foot).1, position foot, pairing foot⟩⟩

end Cartan.Glue
