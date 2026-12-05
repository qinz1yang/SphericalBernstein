import Cartan.Lib.FoldedCayleyProfileColumns
import Cartan.Lib.CylinderTangentGramExpansion

noncomputable section

open Set Filter Topology Matrix Function
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.FoldedCayleyHeightBlockReadout

open AngularCylinder UnitCylinderCoordinateJets UnitCylinderTangentFrameBounds FoldedSharpDistanceCharts
open FoldedCayleyProfileColumns FoldedCayleyCompactMeridian FoldedInvariantTubeJetMetric FoldedCayleyOrbitPair
open FoldedTubeCayleyGapColumns BindingCayleyColumns FoldedPrescribedCayleyChart

private theorem read_height {chart dual : Coords 6 → Point 6} {field : Coords 6 → SqMat 6} {site : Coords 6}
    (cs : ContDiffAt ℝ 2 chart site) (ds : DifferentiableAt ℝ dual site) (unit : ∀ᶠ arg in 𝓝 site, ‖(chart arg).2‖ = 1)
    (tang : IsCylTangent (chart site) (dual site)) (positive : (field site).PosDef)
    (fields : field =ᶠ[𝓝 site] gramField chart) (reads : ∀ᶠ arg in 𝓝 site, ∀ idx, pairing (dual arg) (column chart arg idx) = axis 2 idx) (row col : Fin 6) :
    heightHessian field site row col = pairing (column dual site row) (column chart site col) := by
  let cols := column chart site
  have entries (first second : Fin 6) : field site first second = pairing (cols first) (cols second) := congrFun (congrFun fields.self_of_nhds first) second
  have diff := cs.differentiableAt (by decide)
  obtain ⟨weights,expansion⟩ := frame_expansion unit.self_of_nhds (column_tangent diff unit) entries positive tang
  have system : weights ᵥ* field site = axis 2 := by
    funext idx
    change (∑ i, weights i * field site i idx) = _
    simp_rw [entries]; rw [← pair_combine_left,expansion,reads.self_of_nhds idx]
  have solution : weights = (field site)⁻¹.row 2 := by
    have eqn := congrArg (fun vec : Coords 6 => vec ᵥ* (field site)⁻¹) system
    simpa only [vecMul_vecMul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr positive.det_pos.ne'),vecMul_one,axis,single_vecMul,one_smul] using eqn
  have gamma : christoffel field site 2 row col = pairing (dual site) (acceleration chart site row col) := by
    rw [← expansion,pair_combine_left,christoffel]
    simp_rw [koszul cs fields,solution]
    change (∑ lower, (field site)⁻¹ 2 lower * (2 * pairing (cols lower) (acceleration chart site row col))) / 2 = _
    simp_rw [show ∀ left right : ℝ, left * (2 * right) = 2 * (left * right) by intros; ring]
    rw [← Finset.mul_sum]; simp [Matrix.row,cols]
  have dj := ds.hasFDerivAt.comp_hasDerivAt_of_eq (site row) (hasDerivAt_update site row _) (by simp)
  have fixed : (fun arg => pairing (dual arg) (column chart arg col)) =ᶠ[𝓝 site] fun _ => axis 2 col := reads.mono fun arg h => h col
  have flat := (pairing_rate dj (column_rate cs row col)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq (fixed.comp_tendsto (coordinate_tendsto site row)))
  simp only [Function.comp_apply,update_eq_self] at flat
  rw [heightHessian,Matrix.of_apply,gamma]
  exact (eq_neg_of_add_eq_zero_left flat).symm

def block (base : SqMat 3) (diagonal : Fin 3 → ℝ) : SqMat 6 := Matrix.of fun first second =>
  Fin.addCases (m := 3) (n := 3) (fun row => Fin.addCases (m := 3) (n := 3) (fun col => base row col) (fun _ => 0) second)
    (fun row => Fin.addCases (m := 3) (n := 3) (fun _ => 0) (fun col => if row = col then diagonal row else 0) second) first

theorem quadratic_block (base : SqMat 3) (diagonal : Fin 3 → ℝ) (vec : Coords 6) :
    quadratic (block base diagonal) vec = quadratic base (read vec) + ∑ idx : Fin 3, diagonal idx * (vec (idx.natAdd 3))^2 := by
  simp only [quadratic,Matrix.mulVec,dotProduct,Fin.sum_univ_add (a := 3) (b := 3),block,Matrix.of_apply,
    Fin.addCases_left,Fin.addCases_right,ite_mul,zero_mul,mul_zero,Finset.sum_const_zero,add_zero,zero_add,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,FoldedInvariantTubeJetMetric.read]
  congr 1
  apply Finset.sum_congr rfl; intro idx _; ring

theorem block_pair {a b : Triple → ℝ} {left right : Triple → Vec 3} {pos : Triple}
    (ha : ContDiffAt ℝ 2 a pos) (hb : ContDiffAt ℝ 2 b pos) (hl : ContDiffAt ℝ 2 left pos) (hr : ContDiffAt ℝ 2 right pos) :
    (Matrix.of fun row col => pairing (column (profile a left) (full pos) row) (column (profile b right) (full pos) col)) =
      block (Matrix.of fun row col => coordinateDeriv a pos row * coordinateDeriv b pos col + ⟪coordinateDeriv left pos row,coordinateDeriv right pos col⟫_ℝ)
        (fun idx => factor idx^2 * (sliceGap (left pos) idx * sliceGap (right pos) idx)) := by
  rw [← read_full pos] at ha hb hl hr
  ext row col
  refine Fin.addCases (m := 3) (n := 3) (fun first => ?_) (fun first => ?_) row <;>
    refine Fin.addCases (m := 3) (n := 3) (fun second => ?_) (fun second => ?_) col
  all_goals
    simp only [block,Matrix.of_apply,Fin.addCases_left,Fin.addCases_right,profile_active ha hl,profile_active hb hr,
      profile_orbit ha hl,profile_orbit hb hr,lifted_orbit,read_full,show rotationAt (full pos) = 1 from rotation_center ..,place_one,pairing,inner_insert,
      orbit_insert,show ∀ v w i, ⟪insertMeridian v,orbitColumns w i⟫_ℝ = 0 from fun v w i => (real_inner_comm ..).trans (orbit_insert w v i),
      inner_orbit,zero_mul,mul_zero,zero_add]

theorem readout {pts : Field (Vec 3)} {param : ℝ} (hp : 0 < param) {pos : Triple}
    (fr : ∀ᶠ sample in 𝓝 pos, FoldedContactGram.Frame pts param (sample 0) (sample 1))
    (rs : ContDiffAt ℝ 2 (ray pts) pos) (vs : ContDiffAt ℝ 2 (vertical pts) pos) (ss : ContDiffAt ℝ 2 (speed pts param) pos)
    (positive : (tubeMetric pts param (full pos)).PosDef) :
    tubeMetric pts param (full pos) = block (metric pts param pos) (fun idx => factor idx ^ 2 * sliceGap (ray pts pos) idx ^ 2) ∧
    heightHessian (tubeMetric pts param) (full pos) = block (hessian pts param pos) (fun idx => factor idx^2 * (sliceGap (vertical pts pos) idx * sliceGap (ray pts pos) idx)) := by
  let site := full pos
  have pr : read site = pos := read_full _
  have near := read_smooth.continuous.continuousAt (x := site)
  have frames := near.tendsto.eventually (pr.symm ▸ fr)
  have smooth := near.tendsto.eventually (pr.symm ▸ rs.eventually (by decide))
  have fields : tubeMetric pts param =ᶠ[𝓝 site] gramField (source pts param) := smooth.mono fun coord h => gram_eq hp h
  have reads := (frames.and smooth).mono (fun coord h idx => dual_pairs hp h.2 h.1 idx)
  have unit : ∀ᶠ coord in 𝓝 site, ‖(source pts param coord).2‖ = 1 := by
    filter_upwards [frames] with coord h
    change FoldedContactGram.Frame pts param (coord 0) (coord 1) at h
    change ‖place _ (ray pts (read coord))‖ = 1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [← real_inner_self_eq_norm_sq,inner_place,real_inner_self_eq_norm_sq]
    change ‖Real.cos (coord 2) • pts (coord 0) (coord 1) + Real.sin (coord 2) • sliceNormal pts (coord 0) (coord 1)‖ ^ 2 = 1 ^ 2
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,h.pointNormal,norm_smul,norm_smul,h.pointUnit,h.normalUnit]
    simp [Real.norm_eq_abs,sq_abs]
  have tang : IsCylTangent (source pts param site) (normal pts param site) := by
    change ⟪place _ _,place _ _⟫_ℝ = 0
    rw [inner_place,pr]
    have h := fr.self_of_nhds
    simp only [ray,parallelSlice,vertical,FoldedContactGram.ray,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      h.pointNormal,(real_inner_comm ..).trans h.pointNormal,real_inner_self_eq_norm_sq,h.pointUnit,h.normalUnit]
    ring
  have cs := profile_smooth (time_smooth hp).contDiffAt (pr.symm ▸ rs)
  have ds := profile_smooth (pr.symm ▸ ss) (pr.symm ▸ vs)
  have hess := read_height cs (ds.differentiableAt (by decide)) unit tang positive fields reads
  constructor
  · rw [fields.self_of_nhds]
    change (Matrix.of _) = _
    rw [block_pair (time_smooth hp).contDiffAt (time_smooth hp).contDiffAt rs rs]
    congr 1
    · ext row col; simp only [Matrix.of_apply,metric,gramBlock,time_col hp,clock]
      split_ifs <;> simp_all [sq,add_comm]
    · funext idx; ring
  · rw [show heightHessian (tubeMetric pts param) (full pos) = Matrix.of (fun row col => pairing (column (normal pts param) (full pos) row) (column (source pts param) (full pos) col)) from Matrix.ext hess]
    rw [block_pair ss (time_smooth hp).contDiffAt vs rs]
    simp only [time_col hp,FoldedCayleyCompactMeridian.hessian]

end Cartan.FoldedCayleyHeightBlockReadout
