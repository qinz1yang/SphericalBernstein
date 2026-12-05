import Cartan.Spec.physical_distance_local_euler_residual
import Cartan.Spec.physical_schauder_finite_graph_atlas
import Cartan.Spec.physical_euler_atlas_signed_character
import Cartan.Spec.physical_euler_atlas_first_variation
import Cartan.Spec.physical_euler_atlas_holder_lift
import Cartan.Spec.physical_euler_mass_detects_solutions
import Cartan.Spec.physical_euler_tested_height_derivative

namespace Cartan.Glue

open PhysicalDistanceHomotopy PhysicalDistanceSchauder Filter Topology

private theorem signedIncrement {k : ℕ} {center : PhysicalCenter} {height : Height k}
    (base : SignedC2 k center height) (strong : TraceSpace k center 2) (increment : strong.Carrier) :
    SignedC2 k center (height + strong.rep increment) := by
  obtain ⟨_, _, bound⟩ := strong.extensionBound
  have regular : ContDiff ℝ 2 (strong.rep increment) := contDiffOn_univ.mp (bound increment).regular
  obtain ⟨rotated, reflected⟩ := strong.signed increment
  exact ⟨base.regular.add regular, fun rotation orthogonal point hp => by
    simp only [Pi.add_apply, base.rotated rotation orthogonal point hp, rotated rotation orthogonal point hp],
    fun point hp => by simp only [Pi.add_apply, base.reflected point hp, reflected point hp, neg_add]⟩

private theorem shortIncrements {k : ℕ} {center : PhysicalCenter} {height : Height k}
    (gate : Gate k center height (49 / 100000)) (strong : TraceSpace k center 2) (time : ℝ) :
    ∀ᶠ point : ℝ × strong.Carrier in 𝓝 (time, 0),
      ∀ foot ∈ centerSet k center, |(height + strong.rep point.2) foot| < 1 / 1024 := by
  obtain ⟨constant, _, bound⟩ := strong.firstJetBound
  have small : ∀ᶠ point : ℝ × strong.Carrier in 𝓝 (time, 0),
      constant * ‖point.2‖ < (1 / 2048 : ℝ) :=
    (isOpen_lt (continuous_const.mul continuous_snd.norm) continuous_const).mem_nhds (by norm_num)
  filter_upwards [small] with point estimate
  intro foot member
  calc
    |(height + strong.rep point.2) foot| ≤ |height foot| + |strong.rep point.2 foot| := abs_add_le ..
    _ < 1 / 1024 := by linarith [gate.1 foot member, (bound point.2 foot).1]

theorem physical_distance_local_euler_residual :
    Cartan.Spec.physical_schauder_finite_graph_atlas →
    Cartan.Spec.physical_euler_atlas_signed_character →
    Cartan.Spec.physical_euler_atlas_first_variation →
    Cartan.Spec.physical_euler_atlas_holder_lift →
    Cartan.Spec.physical_euler_mass_detects_solutions →
    Cartan.Spec.physical_euler_tested_height_derivative →
    Cartan.Spec.physical_distance_local_euler_residual := by
  intro atlasExists character variation liftField detect testedDerivative k center normal dim tube bounds
    time height solves gate holder strong target
  obtain ⟨atlas⟩ := atlasExists k center normal tube
  have signed := signedIncrement solves.1 strong
  have short := shortIncrements gate strong (time : ℝ)
  have baseShort : ∀ foot ∈ centerSet k center, |height foot| < 1 / 1024 := by
    intro foot member
    linarith [gate.1 foot member]
  have fieldSigned := short.mono fun point hp =>
    character k center normal dim tube atlas point.1 _ (signed point.2) hp
  obtain ⟨residual, smooth, agrees⟩ :=
    liftField k center normal tube atlas (time : ℝ) height strong target holder baseShort fieldSigned
  have paired : ∀ᶠ point : ℝ × strong.Carrier in 𝓝 ((time : ℝ), 0),
      RepresentsEulerValue k center point.1 (height + strong.rep point.2) (target.rep (residual point)) := by
    filter_upwards [short, agrees] with point hp eqOn
    exact variation k center normal dim tube bounds atlas point.1 _ _ (signed point.2) hp eqOn
  have zeros := paired.mono fun point hp =>
    detect k center normal dim tube bounds target point.1 _ (residual point) (signed point.2) hp
  refine ⟨residual, smooth, zeros.self_of_nhds.mpr ?_, paired.and zeros, ?_⟩
  · simpa only [map_zero, add_zero] using solves
  · exact testedDerivative k center normal dim tube bounds (time : ℝ) height strong target residual
      (smooth.differentiableAt (by decide)) paired

end Cartan.Glue
