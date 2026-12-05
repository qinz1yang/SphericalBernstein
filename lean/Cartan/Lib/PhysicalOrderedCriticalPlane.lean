import Cartan.Lib.PhysicalBaseIntrinsicTravel
import Cartan.Lib.LocalProjectionContinuation
import Cartan.Lib.FoldedNormalSectionEstimate
import Cartan.Proof.cartan_folded_base_source_coverage
import Cartan.Proof.round_bounded_shape_ray_rank.Differential

noncomputable section

open Set Metric Filter Manifold Submodule
open scoped Topology ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.PhysicalOrderedCriticalPlane

open LocalProjectionContinuation PhysicalTubeTransfer PhysicalBaseIntrinsicTravel PhysicalSectionDistanceSupport
open PhysicalSectionRealization PhysicalGraphPlacement FoldedNormalOrbitComparison

theorem plane_expansion {dim : ℕ} (tangent : Vec dim →L[ℝ] Vec (dim + 2)) (rank : Function.Injective tangent)
    {point normal chord : Vec (dim + 2)} (hu : ‖point‖ = 1) (hn : ‖normal‖ = 1) (orth : ⟪point, normal⟫_ℝ = 0)
    (rp : ∀ vel, ⟪point, tangent vel⟫_ℝ = 0) (np : ∀ vel, ⟪normal, tangent vel⟫_ℝ = 0)
    (cp : ∀ vel, ⟪chord, tangent vel⟫_ℝ = 0) :
    chord = ⟪point, chord⟫_ℝ • point + ⟪normal, chord⟫_ℝ • normal := by
  let sub := LinearMap.range tangent.toLinearMap
  have mem {vec : Vec (dim + 2)} (h : ∀ vel, ⟪vec, tangent vel⟫_ℝ = 0) : vec ∈ subᗮ := by
    rintro _ ⟨vel, rfl⟩
    exact (real_inner_comm ..).trans (h vel)
  have linearly : LinearIndependent ℝ ![point, normal] := linearIndependent_of_ne_zero_of_inner_eq_zero (v := ![point, normal])
    (by intro index; fin_cases index <;> simp [norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero), norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)])
    (by intro first last ne; fin_cases first <;> fin_cases last <;> simp_all [real_inner_comm normal point])
  have incl : span ℝ (range ![point, normal]) ≤ subᗮ := by
    apply span_le.mpr
    rintro _ ⟨index, rfl⟩
    fin_cases index
    · exact mem rp
    · exact mem np
  have rsub : Module.finrank ℝ sub = dim := by rw [LinearMap.finrank_range_of_inj rank]; simp [Vec]
  have dims := finrank_add_finrank_orthogonal sub
  have dimE : Module.finrank ℝ (Vec (dim + 2)) = dim + 2 := by simp [Vec]
  have rspan : Module.finrank ℝ (span ℝ (range ![point, normal])) = 2 := finrank_span_eq_card linearly
  have eq := Submodule.eq_of_le_of_finrank_le incl (by omega)
  have hc := mem cp
  rw [← eq, Matrix.range_cons_cons_empty, Submodule.mem_span_pair] at hc
  obtain ⟨left, right, representation⟩ := hc
  rw [← representation]
  simp [inner_add_right, real_inner_smul_right, hu, hn, orth, (real_inner_comm point normal).trans orth]

variable {dim : ℕ} [NeZero dim] {center : PhysicalCenter} {base : Parametrization dim} {normal : AmbientField dim}

private theorem critical_chart {size ambient : ℕ} {point : Sphere size → Vec ambient} {foot : Sphere size} (target : Vec ambient)
    (smooth : MDifferentiableAt (𝓡 size) 𝓘(ℝ, Vec ambient) point foot)
    (minimum : IsLocalMin (square target ∘ point) foot) (vel : TangentSpace (𝓡 size) foot) :
    ⟪target - point foot, mfderiv (𝓡 size) 𝓘(ℝ, Vec ambient) point foot vel⟫_ℝ = 0 := by
  let chart := chartAt (Vec size) foot
  let site := chart foot
  have sourceMem : foot ∈ chart.source := mem_chart_source ..
  have targetMem : site ∈ chart.target := chart.map_source sourceMem
  have eq : chart.symm site = foot := chart.left_inv sourceMem
  have diff := (mdifferentiable_chart (I := 𝓡 size) foot).symm.mdifferentiableAt targetMem
  have sm : MDifferentiableAt (𝓡 size) 𝓘(ℝ, Vec ambient) point (chart.symm site) := eq ▸ smooth
  have loc : IsLocalMin (square target ∘ (point ∘ chart.symm)) site := by
    have cont : Tendsto chart.symm (𝓝 site) (𝓝 foot) := eq ▸ diff.continuousAt.tendsto
    simpa only [IsLocalMin, IsMinFilter, Function.comp_apply, eq] using cont.eventually minimum
  revert vel
  rw [← eq]
  intro vel
  obtain ⟨arg, rfl⟩ := (mdifferentiable_chart (I := 𝓡 size) foot).symm.mfderiv_surjective targetMem vel
  have localDiff := (sm.comp site diff).differentiableAt
  let field := point ∘ chart.symm
  have hd : HasFDerivAt (fun x => target - field x) (-fderiv ℝ field site) site := by
    simpa [field, Pi.sub_def] using (hasFDerivAt_const target site).sub localDiff.hasFDerivAt
  have value := DFunLike.congr_fun (hd.inner ℝ hd).fderiv arg
  have zero : fderiv ℝ (fun x => ⟪target - field x, target - field x⟫_ℝ) site = 0 := by
    apply IsLocalMin.fderiv_eq_zero
    convert loc using 1
    funext x
    rw [real_inner_self_eq_norm_sq, Function.comp_apply, square, dist_comm, dist_eq_norm]
  rw [zero] at value
  have chain := DFunLike.congr_fun (mfderiv_comp site sm diff) arg
  rw [mfderiv_eq_fderiv] at chain
  change fderiv ℝ field site arg = mfderiv (𝓡 size) 𝓘(ℝ, Vec ambient) point (chart.symm site)
    (mfderiv (𝓡 size) (𝓡 size) chart.symm site arg) at chain
  rw [← chain]
  change ⟪target - field site, fderiv ℝ field site arg⟫_ℝ = 0
  change 0 = ⟪target - field site, -(fderiv ℝ field site arg)⟫_ℝ + ⟪-(fderiv ℝ field site arg), target - field site⟫_ℝ at value
  rw [inner_neg_left, inner_neg_right, real_inner_comm (fderiv ℝ field site arg)] at value
  linarith only [value, real_inner_comm (target - field site) (fderiv ℝ field site arg)]

set_option maxRecDepth 16000 in
theorem critical_expansion (bounds : baseBounds dim center) (frame : BaseFrame dim center base normal)
    {pair : ℝ × ℝ} (hp : pair ∈ domain) {target : Vec 4} (ht : ordered target)
    (minimum : IsLocalMinOn (square target) (orderedImage center) (position center pair)) :
    let point := position center pair
    let unit := (frameAt center pair).2
    target - point = ⟪point, target - point⟫_ℝ • point + ⟪unit, target - point⟫_ℝ • unit := by
  let foot := sourceFoot dim pair
  let axis := sectionAxis dim
  have axisUnit := sectionAxis_unit dim
  let lift := place 1 axis axisUnit
  let map := fun x : Sphere (dim + 4) => (base x).val
  let tan := mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) map foot
  have pval : map foot = lift (position center pair) := frame.pointSamples _ hp.1 _ hp.2 _ _ axisUnit _ rfl
  have nval : normal (map foot) = lift (frameAt center pair).2 := frame.normalSamples _ hp.1 _ hp.2 _ _ axisUnit _ rfl
  have porder := Cartan.Proof.physical_base_section_order dim center bounds pair hp
  obtain ⟨radius, radiusPos, near⟩ := Metric.mem_nhdsWithin_iff.mp minimum
  have smooth := (FoldedNormalSectionSamples.ambient_smooth frame.toNormalEmbedding).1
  have germ := (smooth.continuous.continuousAt (x := foot)).tendsto.eventually (ball_mem_nhds (map foot) radiusPos)
  have loc : IsLocalMin (square (lift target) ∘ map) foot := by
    filter_upwards [germ] with arg close
    obtain ⟨beta, hb, label, hl, rotation, other, otherUnit, presented⟩ :=
      Cartan.Proof.cartan_folded_base_source_coverage dim (Nat.pos_of_ne_zero (NeZero.ne dim)) arg
    let next := (beta, label)
    have hn : next ∈ domain := ⟨hb, hl⟩
    have qval : map arg = place rotation other otherUnit (position center next) := frame.pointSamples beta hb label hl rotation other otherUnit arg presented
    have qorder := Cartan.Proof.physical_base_section_order dim center bounds next hn
    have compare (vec : Vec 4) (ho : ordered vec) : dist (position center next) vec ≤ dist (map arg) (lift vec) := by
      rw [qval]
      exact FoldedOrbitChordTransfer.section_chord_le otherUnit axisUnit rotation 1 qorder.1 ho.1 qorder.2 ho.2
    have close' : dist (position center next) (position center pair) < radius :=
      (compare _ porder).trans_lt (pval ▸ close)
    have localLe := near ⟨close', ⟨next, hn, rfl⟩⟩
    change square target (position center pair) ≤ square target (position center next) at localLe
    change dist (map foot) (lift target) ^ 2 ≤ dist (map arg) (lift target) ^ 2
    rw [pval, lift.dist_map]
    exact localLe.trans ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr (compare target ht))
  have data := frame.unit (map foot) ⟨_, ⟨foot,rfl⟩, rfl⟩
  have unit (x : Sphere (dim + 4)) : ‖map x‖ = 1 := mem_sphere_zero_iff_norm.mp (base x).property
  have sm := smooth.contMDiffAt (x := foot) |>.mdifferentiableAt (by norm_num)
  have radial := Cartan.Proof.BoundedShapeRay.unit_field_perpendicular map unit foot sm
  have baseDiff := frame.embedded.contMDiff.mdifferentiable (by simp) foot
  have inc := (contMDiff_coe_sphere (n := dim + 5) (E := Vec (dim+6)) (m := (1 : WithTop ℕ∞))).mdifferentiable one_ne_zero (base foot)
  have rank : Function.Injective tan := by
    change Function.Injective (mfderiv (𝓡 (dim + 4)) 𝓘(ℝ, Vec (dim + 6)) (Subtype.val ∘ base) foot)
    rw [mfderiv_comp foot inc baseDiff]
    exact (injective_mvfderiv_subtypeVal_sphere (n := dim + 5) (base foot)).comp (frame.embedded.isImmersion.mfderiv_injective (by simp) foot)
  have expansion := plane_expansion (dim := dim + 4) tan rank (unit foot) data.1 data.2 radial (frame.perpendicular foot)
    (critical_chart (lift target) sm loc)
  rw [nval, pval, ← map_sub, lift.inner_map_map, lift.inner_map_map, ← map_smul, ← map_smul, ← map_add] at expansion
  exact lift.injective expansion

end Cartan.PhysicalOrderedCriticalPlane
