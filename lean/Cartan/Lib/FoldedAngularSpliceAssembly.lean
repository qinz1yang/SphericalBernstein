import Cartan.Lib.FoldedForceRadialCutoff
import Cartan.Lib.FoldedSpliceRadius
import Cartan.Lib.FoldedSignedMeridianExtension

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace Cartan.FoldedAngularSpliceAssembly

open Folded FoldedCenterPreparation FoldedForceRadialCutoff FoldedSpliceRadius FoldedSignedMeridianExtension

def center (param : ℝ) (sectionMap : Field (Vec 4)) (time label : ℝ) :=
  dilatedSection param sectionMap (sectionBeta sectionMap time label) label

def sample (param : ℝ) (sectionMap : Field (Vec 4)) (time label height : ℝ) : Vec 4 :=
  let foot := center param sectionMap time label
  let radial := √(1 - foot 2 ^ 2)
  let angular := parallelSlice (sectionSlice sectionMap) time label height
  !₂[radial * angular 0, radial * angular 1, foot 2, radial * angular 2]

def ratio (param : ℝ) (sectionMap : Field (Vec 4)) (time label height : ℝ) :=
  ∏ index : Fin 4, (Real.cos height - (measureSlice (sectionSlice sectionMap) param time label).curv index * Real.sin height)

def trace (dim : ℕ) (param : ℝ) (sectionMap : Field (Vec 4)) (time label : ℝ) :=
  (physicalGeometry dim (dilatedSection param sectionMap) (sectionBeta sectionMap time label) label).trace

theorem germ_of_strip {dim : ℕ} {first second : Vec dim → Coords 6 → ℝ}
    (strip : ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ coord : Coords 6,
      coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) → |coord 2| < 1 / 2 ^ 20 → first axis coord = second axis coord) :
    EqualTubeGerms first second := by
  intro axis unitAxis time label height inLabel heightBound
  let point : Coords 6 := ![time, label, height, 0, 0, 0]
  have labelNear : ∀ᶠ coord in 𝓝 point, coord 1 ∈ Ioo (0 : ℝ) (Real.pi / 6) :=
    (isOpen_Ioo.preimage (continuous_apply (1 : Fin 6))).mem_nhds inLabel
  have heightNear : ∀ᶠ coord in 𝓝 point, |coord 2| < 1 / 2 ^ 20 :=
    (isOpen_lt (continuous_abs.comp (continuous_apply (2 : Fin 6))) continuous_const).mem_nhds
      (show |height| < 1 / 2 ^ 20 from heightBound.trans_lt (by norm_num))
  exact labelNear.and heightNear |>.mono fun coord test => strip axis unitAxis coord test.1 test.2

private theorem blend_value (radius multiplier stretch core outer curvature : ℝ)
    (covered : multiplier = 1 ∨ stretch * outer = curvature) :
    radius * (stretch * (multiplier * core + (1 - multiplier) * outer) - curvature) =
      multiplier * (radius * (stretch * core - curvature)) := by
  rcases covered with rfl | value
  · ring
  · linear_combination radius * (1 - multiplier) * value

theorem blend_germs {dim : ℕ} {param scale : ℝ} (scalePos : 0 < scale) (sectionMap : Field (Vec 4))
    (radii : ∀ time label : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
      1 - (center param sectionMap time label 2) ^ 2 = param / (param + Real.exp (2 * time)))
    (core outer : Vec (dim + 6) → ℝ)
    (frozen : ∀ axis : Vec dim, ‖axis‖ = 1 → ∀ time label height : ℝ,
      label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |height| < 1 / 2 ^ 20 →
      scale < √(param / (param + Real.exp (2 * time))) →
      ratio param sectionMap time label height * outer (meridianPoint axis (sample param sectionMap time label height)) =
        trace dim param sectionMap time label) :
    EqualTubeGerms (volumeError param sectionMap (blend scale core outer)) (bindingError param scale sectionMap core) := by
  apply germ_of_strip
  intro axis unitAxis coord inLabel inHeight
  let foot := center param sectionMap (coord 0) (coord 1)
  let pos := sample param sectionMap (coord 0) (coord 1) (coord 2)
  let stretch := ratio param sectionMap (coord 0) (coord 1) (coord 2)
  let curvature := trace dim param sectionMap (coord 0) (coord 1)
  let square := param / (param + Real.exp (2 * coord 0))
  have radiusEq : 1 - foot 2 ^ 2 = square := radii _ _ inLabel
  have w : ambientWeight dim scale (meridianPoint axis pos) = weight scale square := by
    rw [ambientWeight_meridian scale unitAxis]
    exact congrArg (weight scale) radiusEq
  change √(1 - foot 2 ^ 2) * (stretch * blend scale core outer (meridianPoint axis pos) - curvature) =
    weight scale square * (√(1 - foot 2 ^ 2) * (stretch * core (meridianPoint axis pos) - curvature))
  rw [blend, w, radiusEq]
  apply blend_value
  by_cases nearCore : √square ≤ scale
  · exact Or.inl (weight_one scalePos ((Real.sqrt_le_left scalePos.le).mp nearCore))
  · right
    exact
      frozen axis unitAxis _ _ _ inLabel inHeight (lt_of_not_ge nearCore)

theorem splice_of_section_field {dim : ℕ} (hdim : 1 ≤ dim) (data : MovingData) {param scale : ℝ}
    (paramPos : 0 < param) (scalePos : 0 < scale) (tube : BufferedTube data param) (rows : BandRows)
    (buffer : SectionBuffer (roundSection data rows)) (restricted : Vec 4 → ℝ)
    (smooth : ContDiff ℝ ∞ restricted) (walls : Polar.WallSymmetries restricted)
    (odd : ∀ point, restricted (reflectSample point) = -restricted point)
    (prescribed : ∀ time label height : ℝ, label ∈ Ioo (0 : ℝ) (Real.pi / 6) → |height| < 1 / 2 ^ 20 →
      scale < √(param / (param + Real.exp (2 * time))) →
      let sectionMap := roundSection data rows
      ratio param sectionMap time label height * restricted (sample param sectionMap time label height) =
        trace dim param sectionMap time label)
    (core : Vec (dim + 6) → ℝ) (coreSigned : SignedForce dim core) :
    ∃ force, SignedForce dim force ∧ EqualTubeGerms (volumeError param (roundSection data rows) force)
      (bindingError param scale (roundSection data rows) core) := by
  obtain ⟨outer, outerSigned, recover⟩ := extend_signed hdim restricted smooth walls odd
  refine ⟨blend scale core outer, blend_signed scalePos coreSigned outerSigned,
    blend_germs scalePos (roundSection data rows)
      (fun time _ inLabel => center_radius data paramPos tube rows buffer time (Ioo_subset_Icc_self inLabel)) core outer ?_⟩
  intro axis unitAxis time label height inLabel inHeight radial
  rw [recover axis unitAxis]
  exact prescribed time label height inLabel inHeight radial

theorem splice_large_scale {dim : ℕ} {param scale : ℝ} (paramPos : 0 < param) (large : 1 ≤ scale)
    (sectionMap : Field (Vec 4)) (core : Vec (dim + 6) → ℝ) (coreSigned : SignedForce dim core) :
    ∃ force, SignedForce dim force ∧ EqualTubeGerms (volumeError param sectionMap force)
      (bindingError param scale sectionMap core) := by
  refine ⟨core, coreSigned, germ_of_strip ?_⟩
  intro axis _ coord _ _
  have smaller : param / (param + Real.exp (2 * coord 0)) ≤ 1 :=
    (div_le_one (by positivity)).mpr (le_add_of_nonneg_right (Real.exp_pos _).le)
  have cut := weight_one (zero_lt_one.trans_le large)
    (smaller.trans (by nlinarith [sq_nonneg (scale - 1)] : 1 ≤ scale ^ 2))
  change _ = weight scale _ * _
  rw [cut, one_mul]

end Cartan.FoldedAngularSpliceAssembly
