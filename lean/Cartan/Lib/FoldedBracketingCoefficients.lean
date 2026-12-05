import Cartan.Lib.FoldedHessianPreparedCoefficients

noncomputable section

namespace Cartan.FoldedBracketingCoefficients

open Set Folded SharpContinuation FoldedChamberHessianFiber FoldedCenterPreparation
open FoldedHessianMeridianComparison

structure Bounds (param : ℝ) (sectionMap : Field (Vec 4)) : Prop where
  regular : Regular (sectionSlice sectionMap)
  slice : ∀ time label, label ∈ Ioo (0 : ℝ) (Real.pi / 6) →
    let sl := measureSlice (sectionSlice sectionMap) param time label
    sl.length ≤ 9 ∧ √(1 + sl.speed ^ 2) ≤ 2 ∧ sl.length ^ 2 ≤ (101 / 10) * massRatio sl

theorem parameters {dim : ℕ} (dimension : 8 ≤ dim) : 0 < parameter dim ∧ parameter dim ≤ 1 := by
  have size : (8 : ℝ) ≤ dim := by exact_mod_cast dimension
  have den : 0 < (dim : ℝ) - 1 := by linarith
  exact ⟨div_pos (by norm_num) den, (div_le_iff₀ den).2 (by linarith)⟩

set_option maxHeartbeats 1200000 in
theorem fine {data : MovingData} {dim : ℕ} (dimension : 8 ≤ dim)
    (tube : BufferedTube data (parameter dim)) (cylinder : CylinderBounds data (parameter dim)) :
    FineCenters data dim (fun rows _ => Bounds (parameter dim) (roundSection data rows)) := by
  let param := parameter dim
  let eps : ℝ := 1 / 1000
  have pos : 0 < eps := by norm_num [eps]
  obtain ⟨cutM, hm, meridian⟩ := FoldedHessianMeridianUniform.rows_good (parameters dimension).1.le tube pos
  obtain ⟨cutC, hc, coeff⟩ := FoldedHessianPreparedCoefficients.prepared_coefficients data dim dimension tube cylinder eps pos
  refine ⟨min cutM cutC, lt_min hm hc, ?_⟩
  intro rows force ready
  have caps : SmoothCapRows (fittedRows data param) rows := fun band => ⟨(ready.1 band).1, (ready.1 band).2.1⟩
  have jets : SixJetClose (fittedRows data param) rows cutM := fun band order ho value hv =>
    ((ready.1 band).2.2 order ho value hv).trans_le (min_le_left ..)
  obtain ⟨bands, embedding, symmetry, sides, smooth, rotations, reflection, error⟩ := ready
  have readyC : preparedCenter data dim cutC rows force := by
    refine ⟨fun band => ⟨(bands band).1,(bands band).2.1,?_⟩, embedding, symmetry, sides, smooth,
      rotations, reflection, ?_⟩
    · intro order ho value hv
      exact ((bands band).2.2 order ho value hv).trans_le (min_le_right ..)
    · intro axis unit time label height inside bound
      obtain ⟨center, scalar, gradient⟩ := error axis unit time label height inside bound
      have hs := min_le_right cutM cutC
      exact ⟨center,scalar.trans_le hs, gradient.trans_le (sq_le_sq₀ (lt_min hm hc).le hc.le |>.2 hs)⟩
  obtain ⟨_, regular, close, budget⟩ := coeff rows force readyC
  refine ⟨regular, ?_⟩
  intro time label hl
  let before := measureSlice (angularSlice data param) param time label
  let after := measureSlice (sectionSlice (roundSection data rows)) param time label
  have positive : 0 < after.length := (regular.2 time label hl).2.1
  have site := meridian rows caps jets (time,label) (show label ∈ FoldedSquareTube.labels from
    ⟨by linarith [hl.1, Real.pi_pos], hl.2.le⟩)
  have ratio : |before.length / after.length - 1| ≤ eps := site.2.2.2 4
  have small := (abs_le.mp ratio).1
  have rel : (999 / 1000) * after.length ≤ before.length := by
    apply (le_div_iff₀ positive).mp
    dsimp [eps] at small
    linarith
  have oldLength : before.length ≤ 8 := (tube.regular time label 0 hl (by norm_num)).2.2
  have mass : |massRatio after - massRatio before| ≤ eps * massRatio before := (close time label hl).2.2.2.1
  have oldCond : before.length ^ 2 ≤ 10 * massRatio before := by
    simpa only [massRatio, mul_assoc] using (cylinder.slice time label hl).2.2.2
  have massLower := (abs_le.mp mass).1
  dsimp only [eps] at massLower
  have speed : √(1 + after.speed ^ 2) ≤ 1301 / 1000 := (budget time label hl).2.1
  refine ⟨by linarith, by linarith, ?_⟩
  have square := (sq_le_sq₀ (by positivity) (le_trans (by positivity) rel)).2 rel
  nlinarith only [square, oldCond, massLower, sq_nonneg after.length]

end Cartan.FoldedBracketingCoefficients
