import Cartan.Defs
import Cartan.Lib.EquatorChamberEnergy
import Cartan.Lib.EquatorStereographicPatches
import Cartan.Spec.cartan_equator_normal_extension_regular

noncomputable section

open Set Metric Filter Topology NormedSpace
open scoped ContDiff

namespace Cartan.Proof.EquatorNormalExtensionRegular

open Cartan.Round Cartan.Polar Cartan.Polar.Latitude

theorem sub_last_eq_lift {k : ℕ} (x : Vec (k + 6)) :
    x - x (Fin.last (k + 5)) • Round.axis (Fin.last (k + 5)) = lift (front x) := by
  apply Latitude.ext
  · rw [front_lift]
    apply PiLp.ext; intro i
    simp [front, Round.axis, Fin.castSucc_ne_last]
  · simp [scalar, lift, appendReal, Round.axis]

theorem lift_smul {size : ℕ} (c : ℝ) (v : Vec size) : lift (c • v) = c • lift v := by
  apply Latitude.ext
  · rw [front_lift]
    apply PiLp.ext; intro i
    simp [front, lift, appendReal]
  · simp [scalar, lift, appendReal]

theorem direction_lift {size : ℕ} (v : Vec size) : direction (lift v) = lift (normalize v) := by
  rw [direction, norm_lift, NormedSpace.normalize, lift_smul]

theorem normalExtension_eq {k : ℕ} (speed : Vec (k + 6) → ℝ) :
    EquatorChamber.normalExtension k speed = fun x => speed (lift (normalize (front x))) := by
  funext x
  simp only [EquatorChamber.normalExtension]
  rw [sub_last_eq_lift, direction_lift]

end Cartan.Proof.EquatorNormalExtensionRegular

namespace Cartan.Proof

open Cartan.Round Cartan.Polar Cartan.Polar.Latitude
open Cartan.Proof.EquatorNormalExtensionRegular

theorem cartan_equator_normal_extension_regular : Cartan.Spec.cartan_equator_normal_extension_regular := by
  intro k speed base field hsmooth
  have hfield : field = fun x => speed (lift (normalize (front x))) := normalExtension_eq speed
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [hfield]
    change speed (lift (normalize (front p))) = speed p
    rw [normalize_eq_self_of_norm_eq_one (norm_front hp), lift_front hp]
  · intro p hp
    rw [hfield]
    have hc : ‖front p‖ = 1 := norm_front hp
    have hc0 : front p ≠ 0 := by
      intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
    have hnc : normalize (front p) = front p := normalize_eq_self_of_norm_eq_one hc
    obtain ⟨patch, encode, hpatch, hbase, hencode, hchart⟩ :=
      stereographic_patch (dim := k) ⟨front p, mem_sphere_zero_iff_norm.mpr hc⟩
    have hbase' : encode (front p) = patch.base := hbase
    have hencode' : ContDiffAt ℝ ∞ encode (front p) := hencode
    have hchart' : ∀ᶠ x in 𝓝 (front p), ‖x‖ = 1 → patch.chart (encode x) = lift x := hchart
    have hlocal : ContDiffAt ℝ ∞ (speed ∘ patch.chart) patch.base := hsmooth _ patch hpatch
    have hinner : ContDiffAt ℝ ∞ (fun x => normalize (front x)) p :=
      (normalize_smooth hc0).comp p front_smooth.contDiffAt
    have hmap : ContDiffAt ℝ ∞ (fun x => encode (normalize (front x))) p := by
      have h2 : ContDiffAt ℝ ∞ encode (normalize (front p)) := by rw [hnc]; exact hencode'
      exact h2.comp p hinner
    have hlocal' : ContDiffAt ℝ ∞ (speed ∘ patch.chart) (encode (normalize (front p))) := by
      rw [hnc, hbase']; exact hlocal
    have hcomp := hlocal'.comp p hmap
    have ht : Tendsto (fun x => normalize (front x)) (𝓝 p) (𝓝 (front p)) := by
      have := hinner.continuousAt.tendsto
      rwa [hnc] at this
    have hfr : ∀ᶠ x in 𝓝 p, front x ≠ 0 :=
      front_smooth.continuous.continuousAt (isOpen_compl_singleton.mem_nhds hc0)
    have heq : (fun x => speed (lift (normalize (front x)))) =ᶠ[𝓝 p]
        ((speed ∘ patch.chart) ∘ fun x => encode (normalize (front x))) := by
      filter_upwards [ht hchart', hfr] with x ha hb
      simp only [Function.comp]
      rw [ha (norm_normalize hb)]
    exact (hcomp.congr_of_eventuallyEq heq).of_le (by norm_num)

end Cartan.Proof
