import Cartan.Lib.FittedSquareLevels
import Cartan.Lib.FoldedRadialRowCollars
import Cartan.Lib.FoldedRadialRowSection

noncomputable section

open Set

namespace Cartan.FoldedSquareCapFibers

open Folded FoldedSquareTube FoldedCenterPreparation FoldedRadialRowCollars
open FoldedRadialRowSection FoldedRadialRowModel FittedSquareLevels

theorem label_representative (label : ℝ) :
    ∃ other ∈ labels, Real.sin (3 * other) = Real.sin (3 * label) := by
  refine ⟨Real.arcsin (Real.sin (3 * label)) / 3, ⟨?_, ?_⟩, ?_⟩
  · linarith [Real.neg_pi_div_two_le_arcsin (Real.sin (3 * label))]
  · linarith [Real.arcsin_le_pi_div_two (Real.sin (3 * label))]
  · rw [show 3 * (Real.arcsin (Real.sin (3 * label)) / 3) = Real.arcsin (Real.sin (3 * label)) by ring]
    exact Real.sin_arcsin (Real.neg_one_le_sin _) (Real.sin_le_one _)

theorem axial_square_congr (data : MovingData) (rows : BandRows) {first second radial : ℝ}
    (same : Real.sin (3 * first) = Real.sin (3 * second)) (mem : radial ∈ Icc (0 : ℝ) 1) :
    axial data rows first radial ^ 2 = axial data rows second radial ^ 2 := by
  rw [axial_sq_eq data rows first mem, axial_sq_eq data rows second mem]
  simp only [square, scale, angle, rowState, same]

theorem axial_square_strictAnti {data : MovingData} {rows : BandRows}
    (desc : RadialDescent (roundSection data rows)) (label : ℝ) :
    StrictAntiOn (fun radial => axial data rows label radial ^ 2) (Icc (0 : ℝ) 1) := by
  obtain ⟨other, valid, same⟩ := label_representative label
  have neg := (desc other valid).2.2.2
  have anti : StrictAntiOn (fun radial => axial data rows other radial ^ 2) (Icc (0 : ℝ) 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc ..)
    · intro radial mem
      exact (differentiableWithinAt_of_derivWithin_ne_zero (neg radial mem).ne).continuousWithinAt
    · intro radial mem
      rw [interior_Icc] at mem
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds mem.1 mem.2)]
      exact neg radial (Ioo_subset_Icc_self mem)
  exact anti.congr fun _ mem => axial_square_congr data rows same mem

theorem cap_section_eq {data : MovingData} {original rows : BandRows}
    (caps : SmoothCapRows original rows) {radial : ℝ} (mem : radial ∈ Icc (0 : ℝ) 1)
    (cap : InCap radial) (label : ℝ) :
    roundSection data rows (betaAt radial) label = roundSection data original (betaAt radial) label := by
  have radius : Real.sin (betaAt radial) ^ 2 = radial := by rw [sin_betaAt mem, Real.sq_sqrt mem.1]
  let frame := foldedFrame firstScale secondScale data.base (betaAt radial) label
  let point := fun state : State => Real.cos (angle data state) • frame.1 + Real.sin (angle data state) • frame.2
  change point (rowState rows (Real.sin (betaAt radial) ^ 2) label) =
    point (rowState original (Real.sin (betaAt radial) ^ 2) label)
  rw [radius, cap_states_eq caps mem cap label]

theorem slice_eq_of_cap_root {data : MovingData} {param target label : ℝ} {rows : BandRows}
    (tube : BufferedTube data param) (caps : SmoothCapRows (fittedRows data param) rows)
    (desc : RadialDescent (roundSection data rows)) (mem : target ∈ Ico (0 : ℝ) 1)
    (cap : InCap (squareRoot data param target label)) :
    sliceAtSquare (roundSection data rows) target label = fittedPoints data param target label := by
  let root := squareRoot data param target label
  obtain ⟨interval, value, _⟩ := squareRoot_spec tube mem label
  have valid : root ∈ Icc (0 : ℝ) 1 := ⟨interval.1.le, interval.2⟩
  have pointEq : roundSection data rows (betaAt root) label = compactPoint data param (betaAt root) label :=
    (cap_section_eq caps valid cap label).trans (fitted_compact ..)
  have levelEq : axial data rows label root ^ 2 = target := by
    change (roundSection data rows (betaAt root) label 2) ^ 2 = target
    rw [pointEq, compact_axial_sq data param label valid]
    exact value
  have fiber : {radial ∈ Icc (0 : ℝ) 1 | axial data rows label radial ^ 2 = target} = {root} := by
    ext radial
    exact ⟨fun h => (axial_square_strictAnti desc label).injOn h.1 valid (h.2.trans levelEq.symm),
      fun h => by obtain rfl : radial = root := h; exact ⟨valid, levelEq⟩⟩
  rw [fitted_at_root]
  change direction (FoldedSlice.nonaxial (roundSection data rows (betaAt (sInf
    {radial ∈ Icc (0 : ℝ) 1 | axial data rows label radial ^ 2 = target})) label)) = _
  rw [fiber, csInf_singleton, pointEq]

end Cartan.FoldedSquareCapFibers
