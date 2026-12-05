import Cartan.Lib.PhysicalTubeGraphEmbedding

noncomputable section

open Set Manifold Metric Filter Function Topology
open scoped ContDiff Manifold Topology InnerProductSpace

namespace Cartan.PhysicalTubeDefiningFunction

open PhysicalTubeTransfer Round

def radialPoint {dim : ℕ} (input : Vec (dim+6)) : Sphere (dim+5) :=
  if nz : input ≠ 0 then ⟨‖input‖⁻¹ • input, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (𝕜 := ℝ) nz)⟩
  else ⟨EuclideanSpace.single 0 1, by simp⟩

theorem radialPoint_smul {dim : ℕ} (point : Sphere (dim+5)) {scale : ℝ} (pos : 0 < scale) :
    radialPoint (scale • point.val) = point := by
  have normOne := mem_sphere_zero_iff_norm.mp point.property
  have nz : point.val ≠ 0 := norm_ne_zero_iff.mp (by rw [normOne]; norm_num)
  apply Subtype.ext
  simp [radialPoint, smul_ne_zero pos.ne' nz, norm_smul, Real.norm_eq_abs, abs_of_pos pos, normOne, smul_smul, pos.ne']

theorem radialPoint_regular {dim : ℕ} {input : Vec (dim+6)} (nz : input ≠ 0) :
    ContMDiffAt 𝓘(ℝ, Vec (dim+6)) (𝓡 (dim+5)) 4 radialPoint input := by
  let : Fact (Module.finrank ℝ (Vec (dim+6)) = dim+5+1) := ⟨finrank_euclideanSpace_fin⟩
  have ambient : ContDiffAt ℝ 4 (Subtype.val ∘ (@radialPoint dim)) input := by
    apply ((contDiffAt_id.norm ℝ nz).inv (norm_ne_zero_iff.mpr nz) |>.smul contDiffAt_id).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds nz] with arg nonzero
    simp only [Function.comp_apply, radialPoint, dite_eq_left nonzero]; rfl
  apply (ContMDiffAt.iff_comp_isImmersionAt (BoundarylessFullRankImmersion.isImmersionAt_of_injective_mfderiv
    (by decide : (4 : ℕ∞ω) ≠ 0) (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6))) _
    (mfderiv_coe_sphere_injective _))).mpr
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.mpr ambient.continuousAt, ambient.contMDiffAt⟩

variable {dim : ℕ} {base : Parametrization dim} {normal : AmbientField dim}

def offset (base : Parametrization dim) (normal : AmbientField dim) (point : Sphere (dim+4)) (time : ℝ) :=
  normalPoint (base point).val (normal (base point).val) time

structure Defines (base : Parametrization dim) (normal : AmbientField dim) (radius : ℝ)
    (height : Sphere (dim+4) → ℝ) (level : Vec (dim+6) → ℝ) : Prop where
  reads : ∀ point time, |time| < radius → ∀ scale : ℝ, 0 < scale →
    level (scale • offset base normal point time) = time - height point
  regular : ∀ point time, |time| < radius → ContDiffAt ℝ 4 level (offset base normal point time)
  nearby : ∀ point time, |time| < radius → ∀ᶠ target in 𝓝 (offset base normal point time),
    ∃ other angle, |angle| < radius ∧ ∃ scale : ℝ, 0 < scale ∧ target = scale • offset base normal other angle

set_option maxHeartbeats 1800000 in
theorem exists_level (frame : NormalEmbedding ∞ ∞ base normal) {radius : ℝ}
    (tube : TubeCoordinates (range base) normal radius) {height : Sphere (dim+4) → ℝ}
    (smooth : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, ℝ) 4 height) : ∃ level, Defines base normal radius height level := by
  classical
  let : Fact (Module.finrank ℝ (Vec (dim+6)) = dim+5+1) := ⟨finrank_euclideanSpace_fin⟩
  let : Nonempty (Sphere (dim+4)) := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let raw : Sphere (dim+4) → Vec (dim+6) := fun point => (base point).val
  have emb : Topology.IsEmbedding raw := IsEmbedding.subtypeVal.comp frame.embedded.isEmbedding
  have rs : ContMDiff (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) 4 raw :=
    (contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6))).comp (frame.embedded.contMDiff.of_le (by norm_num))
  have imm : IsImmersion (𝓡 (dim+4)) 𝓘(ℝ, Vec (dim+6)) 4 raw := by
    apply BoundarylessFullRankImmersion.isImmersion_of_injective_mfderiv (by decide) rs
    intro point
    have chain := mfderiv_comp (I := 𝓡 (dim+4)) (I' := 𝓡 (dim+5)) (I'' := 𝓘(ℝ, Vec (dim+6))) point
      ((contMDiff_coe_sphere (n := dim+5) (E := Vec (dim+6)) (m := 1)).mdifferentiableAt (by decide))
      (frame.embedded.contMDiff.mdifferentiableAt (by simp))
    change Function.Injective (mfderiv _ _ (Subtype.val ∘ base) point)
    rw [chain]
    exact (mfderiv_coe_sphere_injective _).comp (frame.embedded.isImmersion.mfderiv_injective (by simp) point)
  let region := tubeRegion (range base) normal radius
  obtain ⟨regionOpen, foot, distance, fs, ds, reads⟩ := tube
  let pick := invFun raw ∘ foot
  have pickSpec (target : Sphere (dim+5)) (member : target ∈ region) : raw (pick target) = foot target := by
    obtain ⟨_, ⟨_, ⟨point, rfl⟩, rfl⟩, time, small, equal⟩ := member
    exact invFun_eq (f := raw) ⟨point, (reads _ ⟨_, mem_range_self point, rfl⟩ time small _ equal).1.symm⟩
  have pickReg (target : Sphere (dim+5)) (member : target ∈ region) : ContMDiffAt (𝓡 (dim+5)) (𝓡 (dim+4)) 4 pick target := by
    have rawReg : ContMDiffAt (𝓡 (dim+5)) 𝓘(ℝ, Vec (dim+6)) 4 (raw ∘ pick) target := by
      apply ((fs.contMDiffAt (regionOpen.mem_nhds member)).of_le (by norm_num)).congr_of_eventuallyEq
      filter_upwards [regionOpen.mem_nhds member] with nearby hn using pickSpec nearby hn
    exact (ContMDiffAt.iff_comp_isImmersionAt (imm.isImmersionAt _)).mpr
      ⟨emb.isInducing.continuousAt_iff.mpr rawReg.continuousAt, rawReg⟩
  let level := fun input : Vec (dim+6) => distance (radialPoint input) - height (pick (radialPoint input))
  have pointMem (point : Sphere (dim+4)) : raw point ∈ inSpace (range base) := ⟨_, mem_range_self point, rfl⟩
  let ray := fun point time => PhysicalTubeGraphEmbedding.graphMap frame (fun _ => time) point
  have unit (point : Sphere (dim+4)) (time : ℝ) : ‖offset base normal point time‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (ray point time).property
  have rp (point : Sphere (dim+4)) (time : ℝ) : radialPoint (offset base normal point time) = ray point time := by
    change radialPoint (ray point time).val = ray point time
    simpa only [one_smul] using radialPoint_smul (ray point time) zero_lt_one
  have rayIn (point : Sphere (dim+4)) {time : ℝ} (small : |time| < radius) : ray point time ∈ region :=
    ⟨_, pointMem point, time, small, rfl⟩
  refine ⟨level, ?_, ?_, ?_⟩
  · intro point time small scale pos
    have read := reads _ (pointMem point) time small (ray point time) rfl
    have chosen : pick (ray point time) = point := emb.injective ((pickSpec _ (rayIn point small)).trans read.1)
    change distance (radialPoint (scale • (ray point time).val)) - height (pick (radialPoint (scale • (ray point time).val))) = _
    rw [radialPoint_smul _ pos, read.2, chosen]
  · intro point time small
    have nz : offset base normal point time ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
    have member : radialPoint (offset base normal point time) ∈ region := (rp point time).symm ▸ rayIn point small
    have reg := radialPoint_regular nz
    have outer := ((ds.contMDiffAt (regionOpen.mem_nhds member)).of_le (by norm_num : (4 : ℕ∞ω) ≤ ∞)).sub
      (smooth.contMDiffAt.comp _ (pickReg _ member))
    exact contMDiffAt_iff_contDiffAt.mp (outer.comp _ reg)
  · intro point time small
    have nz : offset base normal point time ≠ 0 := norm_ne_zero_iff.mp (by rw [unit]; norm_num)
    have member : radialPoint (offset base normal point time) ∈ region := (rp point time).symm ▸ rayIn point small
    filter_upwards [eventually_ne_nhds nz, (radialPoint_regular nz).continuousAt (regionOpen.mem_nhds member)] with input nonzero inside
    obtain ⟨_, ⟨_, ⟨source, rfl⟩, rfl⟩, angle, short, equal⟩ := inside
    refine ⟨source, angle, short, ‖input‖, norm_pos_iff.mpr nonzero, ?_⟩
    change input = ‖input‖ • normalPoint _ _ _
    rw [← equal]
    simp [radialPoint, nonzero, smul_smul]

end Cartan.PhysicalTubeDefiningFunction
