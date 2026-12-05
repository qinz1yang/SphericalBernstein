import Cartan.Spec.axial_compact_lift_stationarity_from_trace
import Cartan.Lib.CompactAxialLiftImage
import Cartan.Lib.AxialLiftChartDensity
import Cartan.Lib.RoundDenseNormalTrace

noncomputable section

open Set Filter Metric
open scoped Topology ContDiff
open Cartan.Round Cartan.Axial Cartan.CompactAxialLiftImage

namespace Cartan.Proof

theorem axial_compact_lift_stationarity_from_trace : Cartan.Spec.axial_compact_lift_stationarity_from_trace := by
  classical
  intro criterion dim hdim surface normal href hregular htrace hne hcompact
  obtain ⟨hliftne, hliftcompact⟩ := compact_nonempty_lift hdim href hne hcompact
  rw [criterion dim (lift dim surface) ⟨hliftne, hliftcompact, hregular⟩]
  have sourcePatch (point) (hp : point ∈ positivePart surface) :
      (patchAt 5 (inSpace surface) point).At (inSpace surface) point := by
    have hex := href.1 point hp.1
    simpa only [patchAt, dif_pos hex] using hex.choose_spec
  constructor
  · intro hmin point hp
    let direction : Space dim := axis ⟨0, by omega⟩
    have hdir : ‖direction‖ = 1 := by simp [direction, axis]
    have hmem := inSpace_liftPoint hdim hp.1 hp.2.le direction hdir
    obtain ⟨target, ht⟩ := hregular _ hmem
    obtain ⟨hn, hmean⟩ := htrace point hp direction hdir _ (sourcePatch point hp) target ht
    have hzero := hmean.symm.trans (hmin _ target ht _ hn)
    have hden : normalLength (parameter dim) (axial (normal point)) ≠ 0 := by
      intro hden
      have hnorm := hn.1
      simp [liftNormal, hden] at hnorm
    have hmul := (div_eq_zero_iff.mp hzero).resolve_right hden
    exact (mul_eq_zero.mp hmul).resolve_left
      (dilation_pos (parameter_bounds hdim).1 (parameter_bounds hdim).2 _).ne'
  · intro hforce point target ht test htest
    obtain ⟨_, domain, hb, hparam⟩ := ht
    have hopen := hparam.1
    have hs := hparam.2.1.contDiffAt (hopen.mem_nhds hb)
    have hu : ∀ᶠ coord in 𝓝 target.base, ‖target.chart coord‖ = 1 := by
      obtain ⟨_, _, _, _, neighborhood, _, himage⟩ := hparam
      filter_upwards [hopen.mem_nhds hb] with coord hc
      have hm : target.chart coord ∈ target.chart '' domain := ⟨coord, hc, rfl⟩
      rw [himage] at hm
      obtain ⟨sp, _, heq⟩ := hm.1
      rw [← heq]
      exact mem_sphere_zero_iff_norm.mp sp.property
    apply RoundDenseNormalTrace.mean_zero_of_frequently_normal hs (hparam.2.2.1 _ hb) hu _ test htest
    apply (AxialLiftChartDensity.frequently_positive_source hdim hb hparam).mono
    rintro coord ⟨hc, source, hp, direction, hdir, heq⟩
    let patch : Patch (dim + 4) (dim + 6) := ⟨target.chart, coord⟩
    have hpatch : patch.At (inSpace (lift dim surface)) (liftPoint (parameter dim) source direction) :=
      ⟨heq, domain, hc, hparam⟩
    obtain ⟨hn, hmean⟩ := htrace source hp direction hdir _ (sourcePatch source hp) patch hpatch
    refine ⟨_, hn, hmean.trans ?_⟩
    have hz : forceAt (parameter dim) (patchAt 5 (inSpace surface) source) (normal source) = 0 :=
      hforce source hp
    simp [hz]

end Cartan.Proof
