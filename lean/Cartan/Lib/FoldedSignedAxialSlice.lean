import Cartan.Lib.FoldedCompactAxialInverse
import Cartan.Lib.FoldedSectionNormalization
import Cartan.Lib.FoldedSliceSymmetry

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedSignedAxialSlice

open Folded FoldedCenterPreparation FoldedSlice FoldedAxialRowCoordinates FoldedCompactAxialInverse FoldedRoundSectionRegularity

def flipAxis (vec : Vec 4) : Vec 4 := !₂[vec 0, vec 1, -vec 2, vec 3]

theorem flipAxis_norm (vec : Vec 4) : ‖flipAxis vec‖ = ‖vec‖ := by
  simp [flipAxis, EuclideanSpace.norm_eq, Fin.sum_univ_four]

theorem direction_flipAxis (vec : Vec 4) : direction (flipAxis vec) = flipAxis (direction vec) := by
  rw [direction, flipAxis_norm]
  ext index
  fin_cases index <;> simp [flipAxis, direction]

theorem roundSection_flipAxis (data : MovingData) (rows : BandRows) (beta label : ℝ) :
    roundSection data rows (Real.pi - beta) label = flipAxis (roundSection data rows beta label) := by
  have ray : baseRay data.base (Real.pi - beta) label = flipAxis (baseRay data.base beta label) := by
    ext index
    fin_cases index <;> simp [flipAxis, baseRay, rayVec]
  have normal : baseNormal data.base (Real.pi - beta) label = flipAxis (baseNormal data.base beta label) := by
    ext index
    fin_cases index <;> simp [flipAxis, baseNormal, normalVec]
  have angle : rotAngle data.base (Real.pi - beta) label = rotAngle data.base beta label := by simp [rotAngle]
  simp only [roundSection, frame_eq, Real.sin_pi_sub, ray, normal, direction_flipAxis, angle]
  ext index
  fin_cases index <;> simp [flipAxis, rotateSection] <;> ring

def sourceCos (data : MovingData) (rows : BandRows) (axis label : ℝ) :=
  axis / axialFactor data rows (source data rows axis label) label

def sourceBetaSigned (data : MovingData) (rows : BandRows) (axis label : ℝ) := Real.arccos (sourceCos data rows axis label)

theorem sourceCos_facts {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) :
    let cosine := sourceCos data rows axis label
    cosine ^ 2 = 1 - source data rows axis label ∧ cosine ∈ Ioo (-(1 : ℝ)) 1 := by
  obtain ⟨inside, value⟩ := source_facts buffer bound label
  have positive := axialFactor_positive tube rows cap buffer inside label
  have identity : sourceCos data rows axis label ^ 2 = 1 - source data rows axis label := by
    rw [sourceCos, div_pow, div_eq_iff (pow_ne_zero 2 positive.ne')]
    exact value.symm
  have lt : sourceCos data rows axis label ^ 2 < (1 : ℝ) ^ 2 := identity.trans_lt (by linarith [inside.1])
  exact ⟨identity, abs_lt.mp ((sq_lt_sq.mp lt).trans_eq abs_one)⟩

theorem sourceBetaSigned_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) : ContDiffAt ℝ ∞ (uncurry (sourceBetaSigned data rows)) (axis, label) := by
  have radialSmooth := source_smooth tube rows cap buffer bound label
  have inside := (source_facts buffer bound label).1
  have positive := axialFactor_positive tube rows cap buffer inside label
  have scaleSmooth := (axialFactor_smooth tube rows cap inside label).comp (axis, label) (radialSmooth.prodMk contDiffAt_snd)
  have hc : ContDiffAt ℝ ∞ (uncurry (sourceCos data rows)) (axis, label) := contDiffAt_fst.div scaleSmooth positive.ne'
  have cosIn := (sourceCos_facts tube rows cap buffer bound label).2
  exact (Real.contDiffAt_arccos cosIn.1.ne' cosIn.2.ne).comp (axis, label) hc

theorem sourceBetaSigned_sine {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) :
    Real.sin (sourceBetaSigned data rows axis label) = √(source data rows axis label) := by
  rw [sourceBetaSigned, Real.sin_arccos, (sourceCos_facts tube rows cap buffer bound label).1, sub_sub_cancel]

theorem sourceBeta_branch {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) :
    let beta := Real.arcsin (√(source data rows axis label))
    sourceBetaSigned data rows axis label = if 0 ≤ axis then beta else Real.pi - beta := by
  have ⟨inside, _⟩ := source_facts buffer bound label
  have positive := axialFactor_positive tube rows cap buffer inside label
  have eq := (sourceCos_facts tube rows cap buffer bound label).1
  dsimp only
  rw [Real.arcsin_eq_arccos (Real.sqrt_nonneg _), Real.sq_sqrt inside.1.le, ← eq, Real.sqrt_sq_eq_abs]
  by_cases sign : 0 ≤ axis
  · rw [if_pos sign, abs_of_nonneg (show 0 ≤ sourceCos data rows axis label from div_nonneg sign positive.le)]
    rfl
  · rw [if_neg sign, abs_of_neg (show sourceCos data rows axis label < 0 from div_neg_of_neg_of_pos (lt_of_not_ge sign) positive), Real.arccos_neg]
    unfold sourceBetaSigned
    ring

def signedFoot (data : MovingData) (rows : BandRows) (axis label : ℝ) :=
  roundSection data rows (sourceBetaSigned data rows axis label) label

theorem signedFoot_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) : ContDiffAt ℝ ∞ (uncurry (signedFoot data rows)) (axis, label) := by
  let beta := sourceBetaSigned data rows axis label
  have sinePos : 0 < Real.sin beta := (sourceBetaSigned_sine tube rows cap buffer bound label).symm ▸
    Real.sqrt_pos.mpr (source_facts buffer bound label).1.1
  have factor := factors_positive tube (square_mem (Real.sin beta) (Real.neg_one_le_sin _) (Real.sin_le_one _)) label
  have composed := (roundSection_smooth_of_factor data rows (fun band => (cap band).1) beta label sinePos.ne' factor).comp
    (axis, label) (f := fun arg : ℝ × ℝ => (sourceBetaSigned data rows arg.1 arg.2, arg.2))
    ((sourceBetaSigned_smooth tube rows cap buffer bound label).prodMk contDiffAt_snd)
  exact composed

theorem signedFoot_axial {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) : signedFoot data rows axis label 2 = axis := by
  let radial := source data rows axis label
  have inside := (source_facts buffer bound label).1
  have positive := axialFactor_positive tube rows cap buffer inside label
  have rootEq : √(1 - radial) = |sourceCos data rows axis label| := by
    rw [← (sourceCos_facts tube rows cap buffer bound label).1, Real.sqrt_sq_eq_abs]
  have axialEq := FoldedRadialRowSection.axial_eq data rows label ⟨inside.1.le, inside.2⟩
  change roundSection data rows (Real.arcsin (√radial)) label 2 = √(1 - radial) * axialFactor data rows radial label at axialEq
  rw [rootEq, sourceCos, abs_div, abs_of_pos positive, div_mul_cancel₀ _ positive.ne'] at axialEq
  rw [signedFoot, sourceBeta_branch tube rows cap buffer bound]
  split_ifs with sign
  · exact axialEq.trans (abs_of_nonneg sign)
  · rw [roundSection_flipAxis]
    change -(roundSection data rows (Real.arcsin (√radial)) label 2) = axis
    rw [axialEq, abs_of_neg (lt_of_not_ge sign), neg_neg]

def signedAngular (data : MovingData) (rows : BandRows) (axis label : ℝ) :=
  sliceAtSquare (roundSection data rows) (axis ^ 2) label

private theorem nonaxial_flip (vec : Vec 4) : nonaxial (flipAxis vec) = nonaxial vec := rfl

private theorem angular_def (sectionMap : Field (Vec 4)) (square label : ℝ) : sliceAtSquare sectionMap square label =
    direction (nonaxial (sectionMap (Real.arcsin (√(FoldedSmoothSquareInverse.sourceAt sectionMap (square, label)))) label)) := rfl

theorem angular_eq_direction {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) :
    signedAngular data rows axis label = direction (nonaxial (signedFoot data rows axis label)) := by
  rw [signedAngular, angular_def, signedFoot, sourceBeta_branch tube rows cap buffer bound]
  split_ifs
  · rfl
  · rw [roundSection_flipAxis, nonaxial_flip]
    rfl

theorem signedFoot_unit {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (axis label : ℝ) : ‖signedFoot data rows axis label‖ = 1 :=
  FoldedSectionNormalization.roundSection_unit _ _ _ _ (factors_positive tube
    (square_mem _ (Real.neg_one_le_sin _) (Real.sin_le_one _)) label)

theorem nonaxial_ne_zero {vec : Vec 4} (unit : ‖vec‖ = 1) (bound : vec 2 ^ 2 < 1) : nonaxial vec ≠ 0 := by
  intro zero
  have slots (index : Fin 3) := congrArg (fun point : Vec 3 => point index) zero
  have eq := norm4_sq vec
  rw [unit, show vec 0 = 0 from slots 0, show vec 1 = 0 from slots 1, show vec 3 = 0 from slots 2] at eq
  linarith

theorem signedAngular_smooth {data : MovingData} {param : ℝ} (tube : BufferedTube data param) (rows : BandRows)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    {axis : ℝ} (bound : axis ^ 2 < 1) (label : ℝ) :
    ContDiffAt ℝ ∞ (uncurry (signedAngular data rows)) (axis, label) := by
  have smooth := signedFoot_smooth tube rows cap buffer bound label
  have proj : ContDiff ℝ ∞ nonaxial := by
    apply (contDiff_piLp 2).mpr
    intro index
    fin_cases index <;> simp [nonaxial] <;> fun_prop
  have nonzero := nonaxial_ne_zero (signedFoot_unit tube rows axis label)
    (by rwa [signedFoot_axial tube rows cap buffer bound])
  apply (direction_smooth (proj.contDiffAt.comp (axis, label) smooth) nonzero).congr_of_eventuallyEq
  filter_upwards [(isOpen_lt (continuous_fst.pow 2) continuous_const).mem_nhds bound] with pos hpos
  exact angular_eq_direction tube rows cap buffer hpos pos.2

end Cartan.FoldedSignedAxialSlice
