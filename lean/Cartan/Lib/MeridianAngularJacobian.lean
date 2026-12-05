import Cartan.Lib.MeridianAngularGram
import Cartan.Lib.MeridianChartColumns

noncomputable section

open Set Filter Topology Function Matrix
open scoped ContDiff InnerProductSpace

namespace Cartan.MeridianAngularJacobian

open MeridianProductChartMass MeridianAngularSampling MeridianAngularFiber MeridianChartColumns
open MeridianAngularGram MeridianSweepDifferential PhysicalFoldedBlockTests FoldedBindingAmbient
open FoldedBindingMatrix Round PhysicalChamberForms FoldedEndpointOrbits MeridianFlagDifferential

theorem axial_coordinates {count : ℕ} {axis : Vec (count+1)} (unit : ‖axis‖ = 1) {index : Type*}
    (vectors : index → Vec (count+1)) (perp : ∀ idx, ⟪axis, vectors idx⟫_ℝ = 0) :
    ∃ model : index → Vec count, ∀ row col, ⟪vectors row, vectors col⟫_ℝ = ⟪model row, model col⟫_ℝ := by
  let tangent := (ℝ ∙ axis)ᗮ
  have : Fact (Module.finrank ℝ (Vec (count + 1)) = count + 1) := ⟨finrank_euclideanSpace_fin⟩
  have nonzero : axis ≠ 0 := by intro h; simp [h] at unit
  have rank : Module.finrank ℝ tangent = count := Submodule.finrank_orthogonal_span_singleton nonzero
  let coords := ((stdOrthonormalBasis ℝ tangent).reindex (finCongr rank)).repr
  let entry (idx : index) : tangent := ⟨vectors idx, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (perp idx)⟩
  exact ⟨fun idx => coords (entry idx), fun row col => (coords.inner_map_map (entry row) (entry col)).symm⟩

theorem angular_blocks {dim dom : ℕ} {field : Field (Vec 4)} (reg : RegularMeridian field)
    {chart : Vec dom → Vec (dim+5)} {pos : Vec (dom+2)} {rot : Rotation} {axis axial : Vec dim} {mat : Vec 5}
    (valid : (productCoordinates dom pos).2 ∈ chamber) (diff : DifferentiableAt ℝ chart (productCoordinates dom pos).1)
    (angle : chart (productCoordinates dom pos).1 = angleOf axis rot) (idx : Fin dom)
    (vector : first chart (productCoordinates dom pos).1 idx = sourceMove dim rot (axial, mat)) :
    let point := uncurry field (productCoordinates dom pos).2
    targetCoords dim (first (chartOf (sweep dim field) chart) pos (idx.castAdd 2)) =
      (point 2 • axial, action rot (shifted point mat), 0) := by
  dsimp only
  rw [angular_column reg valid diff, angle, vector, sample_rate]
  have dz : FoldedBindingMatrix.diagonal 0 0 = 0 := by ext idx; fin_cases idx <;> rfl
  simp [dz, shifted]

theorem placed_column {dim dom : ℕ} {field : Field (Vec 4)} (reg : RegularMeridian field)
    {chart : Vec dom → Vec (dim+5)} {pos : Vec (dom+2)} {rot : Rotation} {axis : Vec dim}
    (valid : (productCoordinates dom pos).2 ∈ chamber) (diff : DifferentiableAt ℝ chart (productCoordinates dom pos).1)
    (angle : chart (productCoordinates dom pos).1 = angleOf axis rot) (idx : Fin 2) :
    let site := (productCoordinates dom pos).2
    first (chartOf (sweep dim field) chart) pos (idx.natAdd dom) = placed rot axis (derivAxis idx field site.1 site.2) := by
  dsimp only
  rw [site_column reg valid diff, angle]
  apply (targetCoords dim).injective
  have zero : sourceMove dim rot ((0 : Vec dim), (0 : Vec 5)) = 0 := (sourceMove dim rot).map_zero
  rw [← zero, sample_rate, placed_blocks]
  have rz : rate 0 = 0 := by ext idx; fin_cases idx <;> simp [rate]
  simp [rz]

set_option maxHeartbeats 1600000 in
theorem chart_jacobian (count : ℕ) {field : Field (Vec 4)} (reg : RegularMeridian field)
    {chart : Vec (count+3) → Vec (count+1+5)} {domain} (param : ParametrizesOn (angles (count+1)) chart domain)
    (pos : Vec (count+3+2)) (inside : (productCoordinates (count+3) pos).1 ∈ domain)
    (valid : (productCoordinates (count+3) pos).2 ∈ chamber) :
    let base := (productCoordinates (count+3) pos).1
    let site := (productCoordinates (count+3) pos).2
    (fderiv ℝ (chartOf (sweep (count+1) field) chart) pos).normDet =
      (fderiv ℝ chart base).normDet * (physicalGeometry (count+1) field site.1 site.2).density := by
  classical
  let base := (productCoordinates (count+3) pos).1
  let site := (productCoordinates (count+3) pos).2
  let point := uncurry field site
  let joint := chartOf (sweep (count+1) field) chart
  let geom := physicalGeometry (count+1) field site.1 site.2
  have diff : DifferentiableAt ℝ chart base := (param.2.1.contDiffAt (param.1.mem_nhds inside)).differentiableAt (by simp)
  obtain ⟨zone, _, image⟩ := param.2.2.2.2
  have imageSub : chart '' domain ⊆ angles (count+1) := image ▸ inter_subset_left
  have near : ∀ᶠ loc in 𝓝 base, chart loc ∈ angles (count+1) := mem_of_superset (param.1.mem_nhds inside) fun loc h => imageSub ⟨loc, h, rfl⟩
  obtain ⟨axis, unit, rot, angle⟩ := angle_rep (imageSub ⟨base, inside, rfl⟩)
  choose parts hparts using fun idx : Fin (count+3) => sourceMove_surjective rot (first chart base idx)
  let axial (idx : Fin (count+3)) := (parts idx).1
  let mat (idx : Fin (count+3)) := (parts idx).2
  have motion (idx : Fin (count+3)) : first chart base idx = sourceMove (count+1) rot (axial idx, mat idx) := (hparts idx).symm
  have tang (idx) := tangent_components diff near angle (motion idx)
  obtain ⟨model, hmodel⟩ := axial_coordinates unit axial (fun idx => (tang idx).1)
  let entries : SqMat (count+3) := Matrix.of fun slot idx => coeff (model idx) (mat idx) slot
  let angleGram : SqMat (count+3) := Matrix.of fun row col => ⟪first joint pos (row.castAdd 2), first joint pos (col.castAdd 2)⟫_ℝ
  have measured (idx) := angular_blocks reg valid diff angle idx (motion idx)
  have siteColumn (idx) := placed_column reg valid diff angle idx
  have initial (row col) : metric chart base row col = ∑ idx, entries idx row * entries idx col := by
    change ⟪first chart base row, first chart base col⟫_ℝ = _
    rw [motion row, motion col, source_inner, sourceMove_blocks, sourceMove_blocks, (action rot).inner_map_map]
    change ⟪axial row, axial col⟫_ℝ + ⟪mat row, mat col⟫_ℝ = _
    rw [hmodel]; exact split_pair _ _ _ _ (tang row).2.1 (tang row).2.2
  have adjusted (row col) : angleGram row col = ∑ idx, (weights count point idx * entries idx row) * (weights count point idx * entries idx col) := by
    change ⟪first (chartOf (sweep (count+1) field) chart) pos (row.castAdd 2), first (chartOf (sweep (count+1) field) chart) pos (col.castAdd 2)⟫_ℝ = _
    rw [target_inner, measured row, measured col]
    simp only [LinearIsometry.inner_map_map, mul_zero, add_zero, real_inner_smul_left, real_inner_smul_right]
    rw [hmodel]; exact weighted_pair _ _ _ _ _ (tang row).2.1 (tang row).2.2 (tang col).2.1 (tang col).2.2
  have siteBlock (row col : Fin 2) : metric joint pos (row.natAdd (count+3)) (col.natAdd (count+3)) = geom.metric row col := by
    change ⟪first (chartOf (sweep (count+1) field) chart) pos _, first (chartOf (sweep (count+1) field) chart) pos _⟫_ℝ = _
    rw [siteColumn row, siteColumn col, placed_inner rot axis unit]; rfl
  have cross (row : Fin (count+3)) (col : Fin 2) : metric joint pos (col.natAdd (count+3)) (row.castAdd 2) = 0 := by
    change ⟪first (chartOf (sweep (count+1) field) chart) pos _, first (chartOf (sweep (count+1) field) chart) pos _⟫_ℝ = _
    rw [real_inner_comm, siteColumn col, target_inner, measured row, placed_blocks]
    simp only [LinearIsometry.inner_map_map, real_inner_smul_left, real_inner_smul_right, zero_mul, add_zero]
    rw [real_inner_comm, (tang row).1, diagonal_shifted_inner _ _ _ (tang row).2.1 (tang row).2.2]; ring
  have detJoint := block_det (joint := metric joint pos) angleGram geom.metric (fun _ _ => rfl) siteBlock cross
  rw [weighted_gram_det _ initial adjusted] at detJoint
  have baseNN : 0 ≤ (metric chart base).det := (Matrix.posSemidef_gram ℝ (first chart base)).det_nonneg
  have axialPos := (reg site.1 site.2 valid).2.2.2.1
  have gapPos := (reg site.1 site.2 valid).2.2.2.2
  have weightEq : (∏ idx, weights count point idx) = point 2 ^ count * ∏ idx, gap point.ofLp idx := by
    rw [Fin.prod_univ_add]; simp [weights]
  have weightPos : 0 ≤ ∏ idx, weights count point idx := weightEq ▸ mul_nonneg (pow_nonneg axialPos.le _) (Finset.prod_nonneg (fun idx _ => (gapPos idx).le))
  change (fderiv ℝ joint pos).normDet = (fderiv ℝ chart base).normDet * geom.density
  simp only [PatchHausdorffArea.normDet_eq_areaElement, Axial.areaElement, detJoint,
    Real.sqrt_mul (mul_nonneg (sq_nonneg _) baseNN), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq weightPos]
  rw [weightEq]
  change _ = √(metric chart base).det * (√geom.metric.det * (∏ idx, gap point.ofLp idx) * point 2 ^ count)
  ring

end Cartan.MeridianAngularJacobian
