import Cartan.Lib.FoldedCompactChartRecovery

noncomputable section

open Set Function Filter
open scoped ContDiff Topology

namespace Cartan.FoldedPhysicalParallelCoordinates

open Folded FoldedCenterPreparation FoldedAngularSpliceAssembly FoldedSquareInverse
open FoldedSignedAxialSlice FoldedSignedParallelCoordinates FoldedCompactChartRecovery

def denominator (param axis : ℝ) := √(param * (1 - axis ^ 2) + axis ^ 2)

def coordinate (param axis : ℝ) := axis / denominator param axis

def inverseCoordinate (param value : ℝ) := √param * value / √(1 - value ^ 2 + param * value ^ 2)

def unpack (param : ℝ) (point : Vec 4) : ℝ × Vec 3 :=
  (inverseCoordinate param (point 2), (√(1 - point 2 ^ 2))⁻¹ • FoldedSlice.nonaxial point)

def pack (param : ℝ) (point : ℝ × Vec 3) : Vec 4 :=
  let axial := coordinate param point.1
  let radius := √(1 - axial ^ 2)
  !₂[radius * point.2 0, radius * point.2 1, axial, radius * point.2 2]

theorem denominator_pos {param axis : ℝ} (hp : 0 < param) (bound : axis ^ 2 < 1) : 0 < denominator param axis :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr bound)) (sq_nonneg _))

theorem denominator_sq {param axis : ℝ} (hp : 0 < param) (bound : axis ^ 2 < 1) :
    denominator param axis ^ 2 = param * (1 - axis ^ 2) + axis ^ 2 :=
  Real.sq_sqrt (add_nonneg (mul_nonneg hp.le (sub_nonneg.mpr bound.le)) (sq_nonneg _))

theorem coordinate_sq_lt {param axis : ℝ} (hp : 0 < param) (bound : axis ^ 2 < 1) : coordinate param axis ^ 2 < 1 := by
  rw [coordinate, div_pow, div_lt_one (sq_pos_of_pos (denominator_pos hp bound)), denominator_sq hp bound]
  linarith only [mul_pos hp (sub_pos.mpr bound)]

theorem inverse_coordinate {param axis : ℝ} (hp : 0 < param) (bound : axis ^ 2 < 1) :
    inverseCoordinate param (coordinate param axis) = axis := by
  let den := denominator param axis
  have pos : 0 < den := denominator_pos hp bound
  have eq : den ^ 2 = param * (1 - axis ^ 2) + axis ^ 2 := denominator_sq hp bound
  have newDen : √(1 - (axis / den)^2 + param * (axis / den)^2) = √param / den := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) pos.le)).mp
    have bound' : (axis / den) ^ 2 < 1 := coordinate_sq_lt hp bound
    rw [Real.sq_sqrt (add_nonneg (sub_nonneg.mpr bound'.le) (mul_nonneg hp.le (sq_nonneg _)))]
    simp only [div_pow, Real.sq_sqrt hp.le]
    field_simp [pos.ne']
    nlinarith only [eq]
  change √param * (axis / den) / √(1 - (axis / den)^2 + param * (axis / den)^2) = axis
  rw [newDen]
  field_simp [pos.ne', (Real.sqrt_pos.mpr hp).ne']

theorem unpack_pack {param : ℝ} (hp : 0 < param) (point : ℝ × Vec 3) (bound : point.1 ^ 2 < 1) :
    unpack param (pack param point) = point := by
  apply Prod.ext
  · exact inverse_coordinate hp bound
  · let radius := √(1 - coordinate param point.1 ^ 2)
    have positive : 0 < radius := Real.sqrt_pos.mpr (sub_pos.mpr (coordinate_sq_lt hp bound))
    have right : FoldedSlice.nonaxial (pack param point) = radius • point.2 := by
      ext i
      fin_cases i <;> rfl
    change radius⁻¹ • FoldedSlice.nonaxial (pack param point) = point.2
    rw [right, inv_smul_smul₀ positive.ne']

theorem unpack_smooth {param : ℝ} (hp : 0 < param) (point : Vec 4) (bound : point 2 ^ 2 < 1) :
    ContDiffAt ℝ ∞ (unpack param) point := by
  have hd : 0 < 1 - point 2 ^ 2 + param * point 2 ^ 2 := add_pos_of_pos_of_nonneg (sub_pos.mpr bound) (mul_nonneg hp.le (sq_nonneg _))
  have hh := hd.ne'
  have hroot := (Real.sqrt_pos.mpr hd).ne'
  have hr := (sub_pos.mpr bound).ne'
  have hrr := (Real.sqrt_pos.mpr (sub_pos.mpr bound)).ne'
  have proj : ContDiff ℝ ∞ FoldedSlice.nonaxial := by
    apply (contDiff_piLp 2).mpr
    intro index
    fin_cases index <;> simp [FoldedSlice.nonaxial] <;> fun_prop
  unfold unpack inverseCoordinate
  fun_prop (disch := assumption)

theorem dilated_coordinate {param : ℝ} (hp : 0 < param) (sectionMap : Field (Vec 4)) (beta label : ℝ)
    (unit : ‖sectionMap beta label‖ = 1) (axBound : sectionMap beta label 2 ^ 2 < 1) :
    dilatedSection param sectionMap beta label 2 = coordinate param (sectionMap beta label 2) := by
  let point := sectionMap beta label
  let dilated : Vec 4 := !₂[point 0, point 1, point 2 / √param, point 3]
  let den := denominator param (point 2)
  have dpos : 0 < den := denominator_pos hp axBound
  have eq := FoldedSlice.norm4_sq point
  rw [show ‖point‖ = 1 from unit, one_pow] at eq
  have denEq : den ^ 2 = param * (1 - point 2 ^ 2) + point 2 ^ 2 := denominator_sq hp axBound
  have normEq : ‖dilated‖ = den / √param := by
    apply (sq_eq_sq₀ (norm_nonneg _) (div_nonneg dpos.le (Real.sqrt_nonneg _))).mp
    rw [FoldedSlice.norm4_sq, div_pow, denEq, Real.sq_sqrt hp.le]
    change point 0 ^ 2 + point 1 ^ 2 + (point 2 / √param) ^ 2 + point 3 ^ 2 = _
    rw [div_pow, Real.sq_sqrt hp.le]
    field_simp [hp.ne']
    linear_combination -param * eq
  change ‖dilated‖⁻¹ * (point 2 / √param) = point 2 / den
  rw [normEq]
  field_simp [dpos.ne', (Real.sqrt_pos.mpr hp).ne']

def timeAxis (time : ℝ) := √(logSquare time)

theorem timeAxis_sq (time : ℝ) : timeAxis time ^ 2 = logSquare time := Real.sq_sqrt (logSquare_mem time).1.le

theorem sample_packed {param : ℝ} (hp : 0 < param) (data : MovingData) (tube : BufferedTube data param)
    (rows : BandRows) (buffer : SectionBuffer (roundSection data rows)) (time label height : ℝ)
    (inside : label ∈ Ioo (0 : ℝ) (Real.pi / 6)) : sample param (roundSection data rows) time label height =
    pack param (chart (signedAngular data rows) (timeAxis time, label, height)) := by
  let sectionMap := roundSection data rows
  let beta := sectionBeta sectionMap time label
  have labels : label ∈ FoldedSquareTube.labels := ⟨by linarith [Real.pi_pos, inside.1], inside.2.le⟩
  obtain ⟨_, pos, value⟩ := sectionBeta_facts buffer time labels
  have unit := (FoldedInteriorAngularChart.foot_facts data tube rows buffer time label inside).2.1
  have rawAxis : sectionMap beta label 2 = timeAxis time := by rw [timeAxis, ← value, Real.sqrt_sq pos.le]
  have actual : center param sectionMap time label 2 = coordinate param (timeAxis time) :=
    (dilated_coordinate hp sectionMap beta label unit (value.trans_lt (logSquare_mem time).2)).trans (congrArg _ rawAxis)
  have angularPoint : parallelSlice (sectionSlice sectionMap) time = parallelSlice (signedAngular data rows) (timeAxis time) := by
    rw [FoldedInteriorAngularChart.parallel_at_logSquare, parallel_at_square, timeAxis_sq]
  change sample param sectionMap time label height = _
  simp only [sample, pack, chart, actual, angularPoint]

end Cartan.FoldedPhysicalParallelCoordinates
