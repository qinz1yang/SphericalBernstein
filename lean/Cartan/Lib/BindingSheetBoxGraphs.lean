import Cartan.Lib.BindingSheetLiftBox

noncomputable section

open Set Metric Topology
open scoped ContDiff NNReal

namespace Cartan.BindingSheetBoxGraphs

open BindingSheetFrame BindingSheetLiftBox OffBindingGraphBoxes

def normalized {rank : ℕ} (horizontal vertical : ℝ) (height : Vec 5 → ℝ) (base : Vec (rank+5)) :=
  height (matrixAt horizontal base) / vertical

private theorem matrix_dist {rank : ℕ} {scale : ℝ} (pos : 0 < scale) (first second : Vec (rank+5)) :
    dist (matrixAt scale first) (matrixAt scale second) ≤ scale * dist first second := by
  rw [dist_eq_norm,dist_eq_norm]
  change ‖(pairSplit rank 5 (scale • first)).2 - (pairSplit rank 5 (scale • second)).2‖ ≤ _
  have diff : (pairSplit rank 5 (scale • (first-second))).2 = (pairSplit rank 5 (scale • first)).2 - (pairSplit rank 5 (scale • second)).2 := by
    rw [smul_sub, map_sub]; rfl
  rw [← diff, ← norm_smul_of_nonneg pos.le]; exact matrix_le _

private theorem scaled_mem {rank : ℕ} {radius : ℝ} (pos : 0 < radius) {base : Vec (rank+5)} (inBall : base ∈ ball 0 3) :
    matrixAt (radius/8) base ∈ ball 0 radius := by
  apply mem_ball_zero_iff.mpr
  apply (matrix_le ((radius/8) • base)).trans_lt
  rw [norm_smul_of_nonneg (by positivity : 0 ≤ radius/8)]
  nlinarith only [mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp inBall) pos, pos]

theorem charts {rank : ℕ} (turn : Turn rank) {radius slab : ℝ} (radPos : 0 < radius) (radSmall : radius < 1/4)
    (slabPos : 0 < slab) (slabSmall : slab < 1/4) (bound : ℝ≥0) :
    ∃ (physical : SphereBox (rank+1)) (slope : ℝ), ∀ (surface : FoldedGateImages.Surface (rank+1)) (height : Vec 5 → ℝ),
      BindingGateMatrixDisk.GraphOn surface radius slab height → ContDiffOn ℝ ∞ height (ball 0 radius) →
      LipschitzOnWith bound height (ball 0 radius) → let field := normalized (rank := rank) (radius/8) (slab/2) height
      physical.GraphOn surface field slope ∧ (window turn (radius/8) slab).Presents surface (physical.sheet field) := by
  let horizontal := radius/8
  let vertical := slab/2
  have hp : 0 < horizontal := by dsimp [horizontal]; positivity
  have vp : 0 < vertical := by dsimp [vertical]; positivity
  have hSmall : horizontal ≤ 1/8 := by dsimp [horizontal]; linarith
  have vSmall : vertical ≤ 1/4 := by dsimp [vertical]; linarith
  let physical := box turn hp vp hSmall vSmall
  let lip : ℝ≥0 := ⟨bound * horizontal / vertical, by positivity⟩
  refine ⟨physical,lip,?_⟩
  intro surface height graph regular bounded
  let field := normalized (rank := rank) horizontal vertical height
  have smooth : ContDiffOn ℝ ∞ field (ball 0 3) := by
    have mat : ContDiff ℝ ∞ (matrixAt (rank := rank) horizontal) := by unfold matrixAt; fun_prop
    exact (regular.comp mat.contDiffOn (fun _ inside => scaled_mem radPos inside)).div_const _
  have small (base : Vec (rank+5)) (member : base ∈ ball 0 3) : |field base| ≤ 1 := by
    change |height _ / vertical| ≤ 1
    rw [abs_div,abs_of_pos vp,div_le_one vp]
    exact graph.values _ (scaled_mem radPos member)
  have derivative : ∀ base ∈ ball (0 : Vec (rank+5)) 3, ‖gradient field base‖ ≤ lip := by
    have lipschitz : LipschitzOnWith lip field (ball 0 3) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro first left second right
      change dist (height _ / vertical) (height _ / vertical) ≤ ↑lip * _
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos vp, ← Real.dist_eq, div_le_iff₀ vp]
      have near := (bounded.dist_le_mul _ (scaled_mem radPos left) _ (scaled_mem radPos right)).trans
        (mul_le_mul_of_nonneg_left (matrix_dist hp first second) bound.coe_nonneg)
      calc
        _ ≤ (bound : ℝ) * (horizontal * dist first second) := near
        _ = _ := by change _ = ((bound : ℝ) * horizontal / vertical * dist first second) * vertical; field_simp
    intro base member
    simpa only [gradient,LinearIsometryEquiv.norm_map] using norm_fderiv_le_of_lipschitzOn (𝕜 := ℝ) (isOpen_ball.mem_nhds member) lipschitz
  have reads (base : Vec (rank+5)) (inside : base ∈ ball 0 3) (value : ℝ) (ok : value ∈ Ioo (-2:ℝ) 2) :
      place turn horizontal vertical (base,value) ∈ Round.inSpace (surface : Set _) ↔ value = field base := by
    have valid : (base,value) ∈ boxDomain rank := ⟨ball_subset_ball (by norm_num) inside,ok⟩
    obtain ⟨_,unit,positive⟩ := place_facts turn hp vp hSmall vSmall valid
    have depth := positive
    simp only [place,lift,read_pack] at depth
    have valSmall : |vertical*value| < slab := by
      rw [abs_mul,abs_of_pos vp]
      exact (mul_lt_mul_of_pos_left (abs_lt.mpr ok) vp).trans_eq (by dsimp [vertical]; ring)
    rw [show place turn horizontal vertical (base,value) = pack turn (horizontal • base) _ (vertical*value) from rfl,
      pack_mem_iff graph turn _ _ _ depth unit (scaled_mem radPos inside) valSmall]
    change vertical * value = _ ↔ value = _ / vertical
    rw [eq_div_iff vp.ne', mul_comm vertical value]; rfl
  have chartEq : physical.sheet field = chart turn horizontal height := by
    funext base
    change lift turn (horizontal • base, vertical * (height _ / vertical)) = _
    rw [show vertical * (height (matrixAt horizontal base) / vertical) = height (matrixAt horizontal base) by field_simp]; rfl
  have patch := section_patch turn hp vp hSmall vSmall surface smooth small reads
  have sheet : physical.GraphOn surface field lip := ⟨smooth,small,derivative,patch,reads⟩
  refine ⟨sheet, ?_⟩
  change (window turn horizontal slab).Presents surface (physical.sheet field)
  rw [chartEq]
  apply presents turn radPos radSmall slabPos slabSmall graph
  rw [← chartEq]
  exact patch.2.1.mono (ball_subset_ball (by norm_num))

end Cartan.BindingSheetBoxGraphs
