import Cartan.Lib.SquarePerturbedInverseChart
import Cartan.Lib.FoldedRadialRowCollars

noncomputable section

namespace Cartan.SquarePerturbedCapLevels

open Set Folded FoldedCenterPreparation FoldedSquareTube FoldedRowBanachParameter
open SquareRadialSelector SquareRoundSpatialModel SquarePerturbedInverseChart FoldedRadialRowCollars

def middleLevels (data : MovingData) (param : ℝ) : Set ℝ :=
  (fun arg : ℝ × ℝ => level (roundSection data (fittedRows data param)) arg.1 arg.2) '' middle

theorem compact_levels {data : MovingData} {param : ℝ} (tube : BufferedTube data param) : IsCompact (middleLevels data param) := by
  apply middle_compact.image_of_continuousOn
  intro arg ha
  have ray := section_regular (site := arg) tube (rad := Prod.fst) (label := Prod.snd)
    (change := fun _ => 0) (by fun_prop) (by fun_prop) contDiffAt_const (middle_interior ha.1)
  simpa only [model_zero, level] using (((contDiffAt_piLp 2).mp ray 2).pow 2).continuousAt.continuousWithinAt (s := middle)

theorem levels_interior {data : MovingData} {param : ℝ} (desc : RadialDescent (roundSection data (fittedRows data param))) :
    middleLevels data param ⊆ Ioo 0 1 := by
  rintro square ⟨⟨radial,label⟩, mem, rfl⟩
  have hr := middle_interior mem.1
  obtain ⟨hzero,hone,_⟩ := level_data desc label
  have anti := strictAnti desc label
  exact ⟨hone ▸ anti (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr zero_le_one) hr.2,
    hzero ▸ anti (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hr) hr.1⟩

theorem cap_slice {data : MovingData} {param square : ℝ} {change : Parameter}
    (desc : RadialDescent (roundSection data (fittedRows data param))) (allowed : Allowed data param change)
    (hu : square ∈ Icc (0 : ℝ) 1) (outside : square ∉ middleLevels data param) :
    points data param change square = fittedPoints data param square := by
  funext label
  let section₀ := roundSection data (fittedRows data param)
  let radial := root section₀ square label
  obtain ⟨hr,he⟩ := root_spec desc hu label
  change radial ∈ Icc (0 : ℝ) 1 at hr
  change level section₀ radial label = square at he
  have inCap : InCap radial := by
    by_contra hn
    exact outside ⟨(radial,regularLabel label), middle_of_not_cap hr (regularLabel_mem _) hn,
      (level_regularLabel data (fittedRows data param) radial label).trans he⟩
  have eq : Section data param change (beta radial) label = section₀ (beta radial) label := by
    apply round_congr
    intro band; rw [sin_beta_sq hr]; exact allowed.2 band _ (native_closed_mem hr) (inCap.imp LT.lt.le LT.lt.le)
  have sameRoot := eq_root allowed.1 (label := label) hu hr (show level (Section data param change) radial label = square by rw [level,eq]; exact he)
  change sliceAtSquare (Section data param change) square label = sliceAtSquare section₀ square label
  simp only [slice_eq, ← sameRoot, eq]; rfl

end Cartan.SquarePerturbedCapLevels
