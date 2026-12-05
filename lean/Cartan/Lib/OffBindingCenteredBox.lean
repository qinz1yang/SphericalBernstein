import Cartan.Lib.OffBindingPhysicalRays
import Cartan.Lib.OffBindingMatrixStereo
import Cartan.Lib.OffBindingBoxWindows
import Cartan.Lib.OffBindingUniformHeights

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Cartan.OffBindingCenteredBox

open FoldedDoubledRayAtlas OffBindingPhysicalAxes OffBindingPhysicalRays OffBindingUniformHeights AxialMeridianStretch

structure Foot (dim : ℕ) where
  stereo : OffBindingMatrixStereo.Chart
  origin : Vec dim × Vec 4

namespace Foot

variable {dim : ℕ} (foot : Foot dim)

def shifted (base : Vec (dim+4)) := blocks dim 4 base + foot.origin
def unshift (pair : Vec dim × Vec 4) := (blocks dim 4).symm (pair - foot.origin)
def axis (base : Vec (dim+4)) := (foot.shifted base).1
def input (base : Vec (dim+4)) := foot.stereo.put (foot.shifted base).2

theorem shifted_smooth : ContDiff ℝ ∞ foot.shifted := (blocks dim 4).contDiff.add contDiff_const
theorem axis_smooth : ContDiff ℝ ∞ foot.axis := foot.shifted_smooth.fst
theorem input_smooth : ContDiff ℝ ∞ foot.input := foot.stereo.smooth.comp foot.shifted_smooth.snd
theorem unit (base) : ‖foot.input base‖ = 1 := foot.stereo.unit _

variable {ray : RayMap} (chart : Coordinates ray)

def place (ray : RayMap) (site : Vec (dim+4) × ℝ) :=
  put ray (foot.axis site.1, foot.input site.1, site.2 / scale)

def read (point : Vec (dim+6)) :=
  (foot.unshift (ratio point, foot.stereo.get (matrix chart point)), scale * amount chart point)

def region : Set (Vec (dim+6)) := domain chart dim ∩ matrix chart ⁻¹' foot.stereo.valid

theorem small {amp : ℝ} (inside : amp ∈ OffBindingBoxWindows.band) : |amp / scale| < 1 / 2^22 := by
  rw [abs_div, abs_of_pos scale_pos, div_lt_iff₀ scale_pos]
  exact (abs_lt.mpr inside).trans_eq (by norm_num [scale])

theorem left (site : Vec (dim+4) × ℝ) (inside : site.2 ∈ OffBindingBoxWindows.band) :
    foot.place ray site ∈ foot.region chart ∧ foot.read chart (foot.place ray site) = site := by
  obtain ⟨_, member, eqAx, eqMat, eqAmp, _⟩ := put_reads chart (foot.axis site.1) (foot.unit site.1) (small inside)
  have mvalid : matrix chart (foot.place ray site) ∈ foot.stereo.valid := by
    change matrix chart (put ray _) ∈ _
    rw [eqMat]
    exact foot.stereo.inside _
  refine ⟨⟨member, mvalid⟩, ?_⟩
  unfold read place
  rw [eqAx, eqMat, eqAmp]
  change (foot.unshift ((foot.shifted site.1).1, foot.stereo.get (foot.stereo.put (foot.shifted site.1).2)), _) = _
  rw [foot.stereo.left]
  apply Prod.ext
  · change (blocks dim 4).symm ((blocks dim 4 site.1 + foot.origin) - foot.origin) = site.1
    rw [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
  · change scale * (site.2 / scale) = site.2
    field_simp [scale_pos.ne']

theorem right {point : Sphere (dim+5)} (member : point.val ∈ foot.region chart) :
    (foot.read chart point.val).2 ∈ OffBindingBoxWindows.band ∧ foot.place ray (foot.read chart point.val) = point.val := by
  obtain ⟨unitMat, bound, eqn⟩ := put_recovers chart member.1
  have hband : |scale * amount chart point.val| < 2 := by
    rw [abs_mul, abs_of_pos scale_pos]
    exact (mul_lt_mul_of_pos_left bound scale_pos).trans_eq (by norm_num [scale])
  refine ⟨abs_lt.mp hband, ?_⟩
  have undo (p : Vec dim × Vec 4) : foot.shifted (foot.unshift p) = p := by simp [shifted, unshift]
  change put ray ((foot.shifted (foot.unshift _)).1,foot.stereo.put (foot.shifted (foot.unshift _)).2,
    scale * amount chart point.val / scale) = _
  rw [undo, foot.stereo.right unitMat member.2, mul_div_cancel_left₀ _ scale_pos.ne']
  exact eqn

def toChart {param : ℝ} {sectionMap : Field (Vec 4)} (positive : 1 ≤ dim) (forward : Forward param sectionMap ray) :
    OffBindingBoxWindows.Chart dim where
  place := foot.place ray
  read := foot.read chart
  region := foot.region chart
  opened := by
    apply isOpen_iff_mem_nhds.mpr
    intro point mem
    exact inter_mem ((domain_open chart dim).mem_nhds mem.1) ((readers_smooth positive chart mem.1).1.continuousAt.preimage_mem_nhds
      (foot.stereo.opened.mem_nhds mem.2))
  smooth := by
    intro site _
    let args := fun pair : Vec (dim+4) × ℝ => (foot.axis pair.1, foot.input pair.1, pair.2 / scale)
    have reg : ContDiff ℝ ∞ args := (foot.axis_smooth.comp contDiff_fst).prodMk
      ((foot.input_smooth.comp contDiff_fst).prodMk (contDiff_snd.div_const _))
    exact (put_smooth positive forward (site := args site) (norm_ne_zero_iff.mp ((foot.unit _).trans_ne one_ne_zero))).comp site reg.contDiffAt
  reg := by
    intro point mem
    obtain ⟨matReg, ampReg⟩ := readers_smooth positive chart mem.1
    have decode := (foot.stereo.get_smooth.contDiffAt (foot.stereo.opened.mem_nhds mem.2)).comp point matReg
    have pairReg := (ratio_smooth mem.1.1).prodMk decode
    exact ((blocks dim 4).symm.contDiff.contDiffAt.comp point (pairReg.sub contDiffAt_const)).prodMk (contDiffAt_const.mul ampReg)
  unit := fun site hs => (put_reads chart _ (foot.unit site.1) (small hs)).1
  left := foot.left chart
  right := fun _ member => foot.right chart member

end Foot

end Cartan.OffBindingCenteredBox
