import Cartan.Lib.FoldedBindingSignedSource
import Cartan.Lib.UniformMeridianInverse

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.FoldedBindingRadialChart

open Folded FoldedSlice FoldedBindingCollar FoldedCenterPreparation FoldedBindingSignedSource
  FoldedMeridianSampling MovingFoldedFrameSmooth

def scaleSquare (param original : ℝ) : ℝ := original^2 + (1-original^2)/param

def gain (param : ℝ) (field : ℝ × ℝ → Vec 3) (p : ℝ × ℝ) : ℝ :=
  ‖field p‖ / √(scaleSquare param (Real.sin p.1 * ‖field p‖))

def signedRadius (param : ℝ) (field : ℝ × ℝ → Vec 3) (p : ℝ × ℝ) : ℝ :=
  Real.sin p.1 * gain param field p

theorem radial_inverse {param : ℝ} (hp : 0 < param) {field : ℝ × ℝ → Vec 3}
    (origin : ∀ z, field (0,z) = equator z)
    (regular : ∀ z, ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ field p) (lower upper : ℝ) :
    ∃ inverse : ℝ × ℝ → ℝ, ∀ z ∈ Icc lower upper, inverse (0,z) = 0 ∧
      ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ inverse p ∧ signedRadius param field (inverse p,p.2) = p.1 ∧
        (0 < p.1 → 0 < inverse p) := by
  apply UniformMeridianInverse.exists_inverse
  · intro z; simp [signedRadius]
  intro z
  have here : ContDiffAt ℝ ∞ field (0,z) := (regular z).self_of_nhds
  have nz : field (0,z) ≠ 0 := by intro h; have he := equator_norm z; rw [← origin, h, norm_zero] at he; norm_num at he
  let den := fun p : ℝ × ℝ => scaleSquare param (Real.sin p.1 * ‖field p‖)
  have d0 : 0 < den (0,z) := by simp [den,scaleSquare]; positivity
  have dreg {p : ℝ × ℝ} (hs : ContDiffAt ℝ ∞ field p) (hn : field p ≠ 0) : ContDiffAt ℝ ∞ den p := by
    have normReg := hs.norm ℝ hn
    dsimp [den, scaleSquare]; fun_prop
  have near : ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ (gain param field) p := by
    filter_upwards [regular z, here.continuousAt.eventually_ne nz,
      (dreg here nz).continuousAt.eventually_mem (Ioi_mem_nhds d0)] with p hs hn hden
    change 0 < den p at hden
    exact (hs.norm ℝ hn).div ((dreg hs hn).sqrt hden.ne') (Real.sqrt_pos.mpr hden).ne'
  have smooth : ∀ᶠ p in 𝓝 ((0 : ℝ),z), ContDiffAt ℝ ∞ (signedRadius param field) p := by
    filter_upwards [near] with p h using contDiffAt_fst.sin.mul h
  have reg := smooth.self_of_nhds
  have dGain : DifferentiableAt ℝ (fun arg => gain param field (arg,z)) 0 :=
    (near.self_of_nhds.comp (0 : ℝ) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have pos : 0 < deriv (fun arg => signedRadius param field (arg,z)) 0 := by
    have hd := ((Real.hasDerivAt_sin 0).mul dGain.hasDerivAt).deriv
    change 0 < deriv (Real.sin * fun arg => gain param field (arg,z)) 0
    rw [hd]; simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero]
    exact div_pos (norm_pos_iff.mpr nz) (Real.sqrt_pos.mpr d0)
  have cont : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => deriv (fun x => signedRadius param field (x,p.2)) p.1) (0,z) := by
    apply partial_smooth (family := fun p : ℝ × ℝ => fun x => signedRadius param field (x,p.2)) (input := contDiffAt_fst)
    exact reg.comp (((0 : ℝ),z),(0 : ℝ)) (by fun_prop : ContDiffAt ℝ ∞
      (fun q : (ℝ × ℝ) × ℝ => (q.2,q.1.2)) (((0 : ℝ),z),(0 : ℝ)))
  exact smooth.and (cont.continuousAt.eventually_mem (Ioi_mem_nhds pos))

theorem at_sample {param logq beta label : ℝ} (hp : 0 < param) (hb : beta ∈ Ioo 0 (Real.pi/2))
    (hl : label ∈ Icc (-(Real.pi/6)) (Real.pi/6)) {sectionMap : Field (Vec 4)}
    (buffer : SectionBuffer sectionMap) {field : ℝ × ℝ → Vec 3}
    (factor : nonaxial (sectionMap beta label) = Real.sin beta • field (beta,label))
    (unit : ‖sectionMap beta label‖ = 1) (level : signedRadius param field (beta,label) = radiusAt param logq) :
    sectionBeta sectionMap logq label = beta ∧ sectionSlice sectionMap logq label = direction (field (beta,label)) ∧
      dilatedSection param sectionMap beta label =
        let angular := direction (field (beta,label))
        let r := radiusAt param logq
        !₂[r * angular 0,r * angular 1,√(1-r^2),r * angular 2] := by
  let point := sectionMap beta label
  have hs : 0 < Real.sin beta := Real.sin_pos_of_pos_of_lt_pi hb.1 (by linarith [hb.2,Real.pi_pos])
  have hc : 0 < Real.cos beta := Real.cos_pos_of_mem_Ioo ⟨by linarith [hb.1,Real.pi_pos],hb.2⟩
  have hr : Real.sin beta ^ 2 ∈ Ioo (0 : ℝ) 1 := ⟨sq_pos_of_pos hs, by nlinarith [Real.sin_sq_add_cos_sq beta,sq_pos_of_pos hc]⟩
  have axis := (buffer.radial label hl).2.2.1 _ hr
  dsimp only at axis
  rw [Real.sqrt_sq hs.le,Real.arcsin_sin (by linarith [hb.1,Real.pi_pos]) hb.2.le] at axis
  have fn : ‖nonaxial point‖ = Real.sin beta * ‖field (beta,label)‖ := by rw [show nonaxial point = _ from factor,norm_smul,Real.norm_of_nonneg hs.le]
  have hu := meridian_norm_split point
  change ‖point‖ = 1 at unit
  rw [unit,one_pow] at hu
  have identify : √(scaleSquare param (Real.sin beta * ‖field (beta,label)‖)) = ‖scaled param point‖ := by
    rw [← fn, scaleSquare, show 1-‖nonaxial point‖^2 = point 2^2 by linarith,
      ← scaled_norm_split hp, Real.sqrt_sq (norm_nonneg _)]
  have ratio : ‖nonaxial point‖ / ‖scaled param point‖ = radiusAt param logq := by
    rw [fn,← identify, mul_div_assoc]
    exact level
  obtain ⟨target,physical⟩ := sample_coordinates hp unit axis ratio
  have selected := select_beta buffer hl (Ioo_subset_Icc_self hb) target
  have angular : direction (nonaxial point) = direction (field (beta,label)) := by
    rw [show nonaxial point = _ from factor]
    exact NormedSpace.normalize_smul_of_pos hs _
  refine ⟨selected, ?_, ?_⟩
  · unfold sectionSlice; rw [selected]; exact angular
  · change direction (scaled param point) = _
    simpa only [angular] using physical

end Cartan.FoldedBindingRadialChart
