import Cartan.Lib.UnitCylinderCoordinateJets
import Cartan.Lib.UnitCylinderTangentFrameBounds
import Cartan.Lib.FoldedSharpDistanceCharts

noncomputable section

open Filter Topology Matrix
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.UnitCylinderHeightChristoffel

open AngularCylinder UnitCylinderCoordinateJets UnitCylinderTangentFrameBounds FoldedSharpDistanceCharts

variable {chart : Coords 6 → Point 6} {metric : Coords 6 → SqMat 6} {site : Coords 6} {field : Point 6 → ℝ}

theorem height_jets (smooth : ContDiffAt ℝ 2 chart site) (unit : ∀ᶠ coord in 𝓝 site, ‖(chart coord).2‖ = 1)
    (fieldSmooth : ContDiffAt ℝ ∞ field (chart site)) (reads : field ∘ chart =ᶠ[𝓝 site] fun coord => coord 2)
    (metricEq : metric =ᶠ[𝓝 site] gramField chart) (positive : (metric site).PosDef) :
    length (grad field (chart site)) ^ 2 = (metric site)⁻¹ 2 2 ∧
      ∀ row col, hessian field (chart site) (column chart site row) (column chart site col) = heightHessian metric site row col := by
  let columns := column chart site
  let normal := grad field (chart site)
  have diff := smooth.differentiableAt (by norm_num)
  have pairs (index : Fin 6) : pairing normal (columns index) = (axis 2) index :=
    height_pair diff (fieldSmooth.differentiableAt (by simp)) unit reads index
  have entries (row col : Fin 6) : metric site row col = pairing (columns row) (columns col) :=
    congrFun (congrFun metricEq.self_of_nhds row) col
  obtain ⟨weights,expansion⟩ := frame_expansion unit.self_of_nhds (column_tangent diff unit) entries positive
    (grad_mem unit.self_of_nhds field)
  change combine columns weights = normal at expansion
  have system : weights ᵥ* metric site = axis 2 := by
    funext col
    change (∑ row, weights row * metric site row col) = (axis 2) col
    simp_rw [entries]
    rw [← pair_combine_left,expansion,pairs]
  have detUnit := isUnit_iff_ne_zero.mpr positive.det_pos.ne'
  have solution : weights = (metric site)⁻¹.row 2 := by
    have multiplied := congrArg (fun vec : Coords 6 => vec ᵥ* (metric site)⁻¹) system
    simpa only [vecMul_vecMul, mul_nonsing_inv _ detUnit, vecMul_one, axis, single_vecMul, one_smul] using multiplied
  constructor
  · calc
      length normal ^ 2 = pairing normal normal := length_sq _
      _ = pairing (combine columns weights) normal := by rw [expansion]
      _ = weights ⬝ᵥ axis 2 := by
        rw [pair_combine_left]
        simp only [dot_comm (columns _) normal,pairs,dotProduct]
      _ = (metric site)⁻¹ 2 2 := by rw [axis,dotProduct_single,mul_one,solution]; rfl
  · intro row col
    have gamma : christoffel metric site 2 row col = pairing normal (acceleration chart site row col) := by
      rw [← expansion,pair_combine_left,christoffel]
      simp_rw [koszul smooth metricEq,solution]
      change (∑ lower, (metric site)⁻¹ 2 lower * (2 * pairing (columns lower) (acceleration chart site row col))) / 2 = _
      simp_rw [show ∀ first second : ℝ, first * (2 * second) = 2 * (first * second) by intros; ring]
      rw [← Finset.mul_sum]
      simp [Matrix.row]
    rw [hessian_column smooth fieldSmooth unit reads, heightHessian, Matrix.of_apply, gamma]

theorem height_tests (smooth : ContDiffAt ℝ 2 chart site) (unit : ∀ᶠ coord in 𝓝 site, ‖(chart coord).2‖ = 1)
    (fieldSmooth : ContDiffAt ℝ ∞ field (chart site)) (reads : field ∘ chart =ᶠ[𝓝 site] fun coord => coord 2)
    (metricEq : metric =ᶠ[𝓝 site] gramField chart) (positive : (metric site).PosDef) {speed bound : ℝ}
    (speedPos : 0 ≤ speed) (boundPos : 0 ≤ bound) (gradientBound : (metric site)⁻¹ 2 2 ≤ speed ^ 2)
    (quadraticBound : ∀ weights, |quadratic (heightHessian metric site) weights| ≤ bound * quadratic (metric site) weights) :
    length (grad field (chart site)) ≤ speed ∧ hessianBound field (chart site) bound := by
  obtain ⟨squared,values⟩ := height_jets smooth unit fieldSmooth reads metricEq positive
  refine ⟨(sq_le_sq₀ (length_nonneg _) speedPos).mp (squared.le.trans gradientBound), ?_⟩
  apply hessian_test unit.self_of_nhds (column_tangent (smooth.differentiableAt (by norm_num)) unit)
    (fun row col => congrFun (congrFun metricEq.self_of_nhds row) col) positive values _ boundPos quadraticBound
  intro row col
  rw [← values row col, ← values col row, hessian_column smooth fieldSmooth unit reads,
    hessian_column smooth fieldSmooth unit reads, acceleration_symm smooth row col]

end Cartan.UnitCylinderHeightChristoffel
