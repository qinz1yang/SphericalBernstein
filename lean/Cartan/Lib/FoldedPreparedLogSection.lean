import Cartan.Proof.folded_round_section_offbinding_unit_c1
import Cartan.Lib.SquareRadialSelector
import Cartan.Lib.FoldedMeridianSampling
import Cartan.Lib.FoldedSliceRadial

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Cartan.FoldedPreparedLogSection

open Folded FoldedCenterPreparation FoldedSquareTube SquareRadialSelector

theorem targetLevel_smooth : ContDiff ℝ ∞ FoldedSlice.targetLevel := by
  unfold FoldedSlice.targetLevel
  fun_prop (disch := intro time; positivity)

def logRoot (sectionMap : Field (Vec 4)) (site : ℝ × ℝ) : ℝ :=
  root sectionMap (FoldedSlice.targetLevel site.1) site.2

private theorem beta_c1 {radial : ℝ} (inside : radial ∈ Ioo (0 : ℝ) 1) : ContDiffAt ℝ 1 beta radial := by
  have lo := Real.sqrt_nonneg radial
  have hi : √radial < 1 := by nlinarith [Real.sq_sqrt inside.1.le, inside.2]
  exact (Real.contDiffAt_arcsin (by linarith : √radial ≠ -1) hi.ne).comp radial (contDiffAt_id.sqrt inside.1.ne')

theorem logRoot_c1 {moving : MovingData} {param : ℝ} {rows : BandRows} (tube : BufferedTube moving param)
    (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band)) (desc : RadialDescent (roundSection moving rows))
    (site : ℝ × ℝ) (valid : site.2 ∈ labels) :
    ContDiffAt ℝ 1 (logRoot (roundSection moving rows)) site := by
  let sectionMap := roundSection moving rows
  let target := FoldedSlice.targetLevel site.1
  let radial := root sectionMap target site.2
  have inSquare : target ∈ Ioo (0 : ℝ) 1 := FoldedSlice.targetLevel_mem _
  have inRadial : radial ∈ Ioo (0 : ℝ) 1 := root_interior desc inSquare _
  have levelEq : level sectionMap radial site.2 = target := (root_spec desc (Ioo_subset_Icc_self inSquare) _).2
  have betaReg := beta_c1 inRadial
  have inChamber : (beta radial, site.2) ∈ FoldedLiftChords.chamber :=
    ⟨⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr inRadial.1), Real.arcsin_le_pi_div_two _⟩, valid⟩
  have spatial := (Proof.folded_round_section_offbinding_unit_c1 moving param tube rows smoothRows _ inChamber).2
  let residual := fun arg : (ℝ × ℝ) × ℝ => level sectionMap arg.2 arg.1.2 - FoldedSlice.targetLevel arg.1.1
  let base := (site, radial)
  have spatialComp : ContDiffAt ℝ 1 (fun arg : (ℝ × ℝ) × ℝ => sectionMap (beta arg.2) arg.1.2) base :=
    ContDiffAt.comp (g := Function.uncurry sectionMap) (f := fun arg : (ℝ × ℝ) × ℝ => (beta arg.2, arg.1.2))
      base spatial ((betaReg.comp base contDiffAt_snd).prodMk (contDiffAt_snd.comp base contDiffAt_fst))
  have reg : ContDiffAt ℝ 1 residual base := (((contDiffAt_piLp 2).mp spatialComp 2).pow 2).sub
    ((targetLevel_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffAt.comp base
      (contDiffAt_fst.comp base contDiffAt_fst))
  let diff := fderiv ℝ residual base ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  have partialDeriv : HasFDerivAt (fun value => residual (site,value)) diff radial :=
    (reg.differentiableAt (by decide)).hasFDerivAt.comp radial (hasFDerivAt_prodMk_right site radial)
  have hneg := (level_data desc site.2).2.2 radial (Ioo_subset_Icc_self inRadial)
  rw [derivWithin_of_mem_nhds (Icc_mem_nhds inRadial.1 inRadial.2)] at hneg
  have nonzero : deriv (fun value => residual (site,value)) radial ≠ 0 := by
    simpa only [residual, deriv_sub_const] using hneg.ne
  have equiv := partialDeriv.differentiableAt.hasDerivAt.hasFDerivAt_equiv nonzero
  have inv : diff.IsInvertible := ⟨_, equiv.unique partialDeriv⟩
  have order : (1 : ℕ∞ω) ≠ 0 := by decide
  let branch := reg.implicitFunction order inv
  have branchReg : ContDiffAt ℝ 1 branch site := reg.contDiffAt_implicitFunction order inv
  have center : branch site = radial := reg.implicitFunction_apply_self order inv
  have zero : residual base = 0 := sub_eq_zero.mpr levelEq
  have branchEq : ∀ᶠ arg in 𝓝 site, branch arg = root sectionMap (FoldedSlice.targetLevel arg.1) arg.2 := by
    have interior := branchReg.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds (center.symm ▸ inRadial))
    filter_upwards [interior, reg.eventually_apply_implicitFunction order inv] with arg member res
    exact eq_root desc (Ioo_subset_Icc_self (FoldedSlice.targetLevel_mem _)) (Ioo_subset_Icc_self member)
      (sub_eq_zero.mp (res.trans zero))
  exact branchReg.congr_of_eventuallyEq (branchEq.mono fun _ equal => equal.symm)

private theorem slice_from_root {sectionMap : Field (Vec 4)} {site : ℝ × ℝ}
    (sourceReg : ContDiffAt ℝ 1 (logRoot sectionMap) site)
    (inRadial : logRoot sectionMap site ∈ Ioo (0 : ℝ) 1)
    (levelAt : level sectionMap (logRoot sectionMap site) site.2 = FoldedSlice.targetLevel site.1)
    (unit : ‖sectionMap (beta (logRoot sectionMap site)) site.2‖ = 1)
    (spatial : ContDiffAt ℝ 1 (Function.uncurry sectionMap) (beta (logRoot sectionMap site), site.2)) :
    ContDiffAt ℝ 1 (Function.uncurry (sectionSlice sectionMap)) site := by
  let source := logRoot sectionMap
  let target := FoldedSlice.targetLevel site.1
  have inSquare : target ∈ Ioo (0 : ℝ) 1 := FoldedSlice.targetLevel_mem _
  let position := fun arg : ℝ × ℝ => sectionMap (beta (source arg)) arg.2
  have positionReg : ContDiffAt ℝ 1 position site :=
    ContDiffAt.comp (g := Function.uncurry sectionMap) (f := fun arg : ℝ × ℝ => (beta (source arg), arg.2)) site
      spatial (((beta_c1 inRadial).comp site sourceReg).prodMk contDiffAt_snd)
  let raw := fun arg => FoldedSlice.nonaxial (position arg)
  have rawReg : ContDiffAt ℝ 1 raw site := by
    apply (contDiffAt_piLp 2).mpr
    intro index
    fin_cases index <;> exact (contDiffAt_piLp 2).mp positionReg _
  have rawNe : raw site ≠ 0 := by
    intro vanish
    have split := FoldedMeridianSampling.meridian_norm_split (position site)
    change ‖position site‖ = 1 at unit
    change position site 2 ^ 2 = target at levelAt
    change FoldedSlice.nonaxial (position site) = 0 at vanish
    rw [unit, vanish, norm_zero, levelAt] at split
    linarith [inSquare.2]
  change ContDiffAt ℝ 1 (fun arg => direction (raw arg)) site
  exact ((rawReg.norm ℝ rawNe).inv (norm_ne_zero_iff.mpr rawNe)).smul rawReg

theorem sectionSlice_c1 {moving : MovingData} {param : ℝ} {rows : BandRows} (tube : BufferedTube moving param)
    (smoothRows : ∀ band, ContDiff ℝ ∞ (rows band)) (desc : RadialDescent (roundSection moving rows))
    (site : ℝ × ℝ) (valid : site.2 ∈ labels) :
    ContDiffAt ℝ 1 (Function.uncurry (sectionSlice (roundSection moving rows))) site := by
  let sectionMap := roundSection moving rows
  have inSquare := FoldedSlice.targetLevel_mem site.1
  have inRadial : logRoot sectionMap site ∈ Ioo (0 : ℝ) 1 := root_interior desc inSquare site.2
  have inChamber : (beta (logRoot sectionMap site), site.2) ∈ FoldedLiftChords.chamber :=
    ⟨⟨Real.arcsin_pos.mpr (Real.sqrt_pos.mpr inRadial.1), Real.arcsin_le_pi_div_two _⟩, valid⟩
  obtain ⟨unit, spatial⟩ := Proof.folded_round_section_offbinding_unit_c1 moving param tube rows smoothRows _ inChamber
  exact slice_from_root (logRoot_c1 tube smoothRows desc site valid) inRadial
    (root_spec desc (Ioo_subset_Icc_self inSquare) site.2).2 unit spatial

end Cartan.FoldedPreparedLogSection
