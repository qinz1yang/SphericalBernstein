import Cartan.Lib.BindingDiskGraphAlgebra

noncomputable section

open Set Filter Topology Metric
open scoped InnerProductSpace ContDiff

namespace Cartan.BindingDiskCapCoordinates

open Round BindingGateMatrixDisk BindingDiskGraphAlgebra

def matrixRead (dim : ℕ) : Vec (dim + 6) →L[ℝ] Vec 5 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun point => WithLp.toLp 2 fun index : Fin 5 => point (Fin.natAdd dim index.castSucc)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def scalarRead (dim : ℕ) : Vec (dim + 6) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.natAdd dim (Fin.last 5))

def assemble {dim : ℕ} (front : Vec dim) (matrix : Vec 5) (value : ℝ) := join front (appendReal matrix value)

@[simp] theorem matrix_assemble {dim : ℕ} (front : Vec dim) (matrix : Vec 5) (value : ℝ) :
    matrixRead dim (assemble front matrix value) = matrix := by
  ext index
  change join front (appendReal matrix value) (Fin.natAdd dim index.castSucc) = _
  simp [appendReal]

@[simp] theorem scalar_assemble {dim : ℕ} (front : Vec dim) (matrix : Vec 5) (value : ℝ) :
    scalarRead dim (assemble front matrix value) = value := by
  change join front (appendReal matrix value) (Fin.natAdd dim (Fin.last 5)) = _
  rw [Cylinder.join_apply_natAdd']
  simp only [appendReal, PiLp.toLp_apply, Fin.snoc_last]

theorem assemble_eta {dim : ℕ} (point : Vec (dim + 6)) :
    assemble (Cylinder.axialPart dim point) (matrixRead dim point) (scalarRead dim point) = point := by
  refine Eq.trans (congrArg (join (Cylinder.axialPart dim point)) ?_) (Cylinder.join_axialPart_nonaxial' point)
  ext index
  refine Fin.lastCases ?_ (fun coord => ?_) index
  · simp only [appendReal, PiLp.toLp_apply, Fin.snoc_last]; rfl
  · simp only [appendReal, PiLp.toLp_apply, Fin.snoc_castSucc]; rfl

theorem assemble_inner {dim : ℕ} (front other : Vec dim) (matrix next : Vec 5) (value scalar : ℝ) :
    ⟪assemble front matrix value, assemble other next scalar⟫_ℝ =
    ⟪front, other⟫_ℝ + (⟪matrix, next⟫_ℝ + value * scalar) := by
  rw [assemble, assemble, Cylinder.inner_join', append_inner]

theorem assemble_cont {Base : Type*} [TopologicalSpace Base] {dim : ℕ}
    {front : Base → Vec dim} {matrix : Base → Vec 5} {value : Base → ℝ} {base : Base}
    (hf : ContinuousAt front base) (hm : ContinuousAt matrix base) (hv : ContinuousAt value base) :
    ContinuousAt (fun p => assemble (front p) (matrix p) (value p)) base := by
  have app : ContinuousAt (fun p => appendReal (matrix p) (value p)) base := by
    change ContinuousAt ((WithLp.toLp 2) ∘ fun p => Fin.snoc (α := fun _ : Fin 6 => ℝ) (fun index => matrix p index) (value p)) base
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 6 => ℝ)).continuousAt.comp
    apply continuousAt_pi.mpr
    intro index
    refine Fin.lastCases ?_ (fun pos => ?_) index
    · simpa only [Fin.snoc_last] using hv
    · simp only [Fin.snoc_castSucc]
      exact (PiLp.continuous_apply 2 (fun _ : Fin 5 => ℝ) pos).continuousAt.comp hm
  exact (Cylinder.joinL dim 6).continuous.continuousAt.comp (hf.prodMk app)

theorem cap_assemble {dim : ℕ} (direction : Vec dim) (matrix : Vec 5) (value : ℝ) :
    cap direction matrix value = assemble (√(radiusSq matrix value) • direction) matrix value := by
  simp only [cap, FoldedBindingScalarReadout.capPoint, assemble, append_sq, radiusSq, sub_add_eq_sub_sub]

theorem cap_cont {dim : ℕ} (direction : Vec dim) {height : Vec 5 → ℝ} {matrix : Vec 5}
    (hc : ContinuousAt height matrix) : ContinuousAt (fun pos => cap direction pos (height pos)) matrix := by
  simp_rw [cap_assemble]
  apply assemble_cont _ continuousAt_id hc
  exact (((continuousAt_const.sub (continuousAt_id.norm.pow 2)).sub (hc.pow 2)).sqrt).smul continuousAt_const

theorem read_graph {dim : ℕ} {surface : FoldedGateImages.Surface dim} {radius slab : ℝ} {height : Vec 5 → ℝ}
    (graph : GraphOn surface radius slab height) {point : Vec (dim + 6)}
    (hit : point ∈ inSpace (surface : Set _)) (inBall : matrixRead dim point ∈ ball 0 radius)
    (short : |scalarRead dim point| < slab) (inside : 0 < radiusSq (matrixRead dim point) (scalarRead dim point)) :
    scalarRead dim point = height (matrixRead dim point) := by
  let front := Cylinder.axialPart dim point
  let matrix := matrixRead dim point
  let value := scalarRead dim point
  have unit : ‖point‖ = 1 := mem_sphere_zero_iff_norm.mp (by obtain ⟨vec, _, rfl⟩ := hit; exact vec.property)
  have nrm : ‖front‖ ^ 2 = radiusSq matrix value := by
    have split := congrArg (fun p : Vec (dim + 6) => ‖p‖ ^ 2) (assemble_eta point)
    change ‖join front (appendReal matrix value)‖ ^ 2 = ‖point‖ ^ 2 at split
    rw [Cylinder.norm_join_sq', append_sq, unit] at split
    unfold radiusSq
    linarith
  have nz : ‖front‖ ≠ 0 := by intro zero; rw [zero, zero_pow (by decide : 2 ≠ 0)] at nrm; exact inside.ne nrm
  let direction := ‖front‖⁻¹ • front
  have length : ‖direction‖ = 1 := by simp [direction, norm_smul, nz]
  apply (graph.orbit _ inBall _ short direction length).mp
  have same : cap direction matrix value = point := by
    dsimp only [direction]
    rw [cap_assemble, ← nrm, Real.sqrt_sq (norm_nonneg _), smul_smul, mul_inv_cancel₀ nz, one_smul]
    exact assemble_eta point
  change cap direction matrix value ∈ _
  rwa [same]

theorem graph_germ {dim : ℕ} {surface : FoldedGateImages.Surface dim} {radius slab : ℝ} {height : Vec 5 → ℝ}
    (graph : GraphOn surface radius slab height) (positive : 0 < slab)
    {matrix : Vec 5} (member : matrix ∈ ball 0 radius) (inside : 0 < radiusSq matrix (height matrix))
    (direction : Vec dim) : ∀ᶠ point in 𝓝[inSpace (surface : Set _)] (cap direction matrix (height matrix)),
      scalarRead dim point = height (matrixRead dim point) := by
  let point := cap direction matrix (height matrix)
  have hm : matrixRead dim point = matrix := by simp [point, cap_assemble]
  have hv : scalarRead dim point = height matrix := by simp [point, cap_assemble]
  have hrad : Continuous (fun pos => radiusSq (matrixRead dim pos) (scalarRead dim pos)) :=
    (continuous_const.sub ((matrixRead dim).continuous.norm.pow 2)).sub ((scalarRead dim).continuous.pow 2)
  have obs : |scalarRead dim point| < slab := hv ▸ (graph.values _ member).trans_lt (by linarith)
  have nb := (matrixRead dim).continuous.continuousAt (x := point) |>.tendsto
  have nearM := nb (isOpen_ball.mem_nhds (hm ▸ member))
  have nearV := ((scalarRead dim).continuous.abs.continuousAt (x := point)).tendsto (Iio_mem_nhds obs)
  have nearR := (hrad.continuousAt (x := point)).tendsto (Ioi_mem_nhds (show 0 < radiusSq _ _ by rwa [hm, hv]))
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds nearM,
    eventually_nhdsWithin_of_eventually_nhds nearV, eventually_nhdsWithin_of_eventually_nhds nearR]
    with other hit hm' hv' hr'
  exact read_graph graph hit hm' hv' hr'

def raw {dim : ℕ} (slope : Vec 5) : Vec (dim + 6) := assemble 0 (-slope) 1

theorem raw_inner {dim : ℕ} (slope : Vec 5) (point : Vec (dim + 6)) :
    ⟪raw slope, point⟫_ℝ = scalarRead dim point - ⟪slope, matrixRead dim point⟫_ℝ := by
  conv_lhs => rw [← assemble_eta point]
  simp [raw, assemble_inner, sub_eq_add_neg, add_comm]

def up {dim : ℕ} (direction : Vec dim) (matrix : Vec 5) (value : ℝ) (slope : Vec 5) :=
  (√(lengthSq matrix value slope))⁻¹ •
    (raw slope - radialPair matrix value slope • cap direction matrix value)

theorem read_up {dim : ℕ} (direction : Vec dim) (matrix : Vec 5) (value : ℝ) (slope : Vec 5) :
    matrixRead dim (up direction matrix value slope) =
    -(√(lengthSq matrix value slope))⁻¹ • tilt matrix value slope := by
  simp only [up, map_smul, map_sub, raw, matrix_assemble, cap_assemble, tilt]
  simp [sub_eq_add_neg, smul_add, neg_smul]

theorem read_axis_sum {dim : ℕ} (form : Vec 5 →L[ℝ] Vec 5) :
    ∑ index : Fin (dim + 6), ⟪form (matrixRead dim (axis index)), matrixRead dim (axis index)⟫_ℝ =
    ∑ index : Fin 5, ⟪form (axis index), axis index⟫_ℝ := by
  have vanish (index : Fin dim) : matrixRead dim (axis (Fin.castAdd 6 index)) = 0 := by
    ext pos
    change (axis (Fin.castAdd 6 index)) (Fin.natAdd dim pos.castSucc) = _
    simp [axis, EuclideanSpace.single_apply]
    intro eqn
    have := congrArg Fin.val eqn
    simp at this
    omega
  have last : matrixRead dim (axis (Fin.natAdd dim (Fin.last 5))) = 0 := by
    ext pos
    change axis (Fin.natAdd dim (Fin.last 5)) (Fin.natAdd dim pos.castSucc) = _
    change EuclideanSpace.single (Fin.natAdd dim (Fin.last 5)) (1 : ℝ) (Fin.natAdd dim pos.castSucc) = 0
    rw [EuclideanSpace.single_apply, if_neg]
    intro eqn
    have := congrArg Fin.val eqn
    simp at this
    omega
  have keep (index : Fin 5) : matrixRead dim (axis (Fin.natAdd dim index.castSucc)) = axis index := by
    ext pos
    change axis (Fin.natAdd dim index.castSucc) (Fin.natAdd dim pos.castSucc) = _
    simp [axis, EuclideanSpace.single_apply]
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc (f := fun index : Fin 6 => _)]
  simp only [vanish, last, keep, map_zero, inner_zero_right, Finset.sum_const_zero, zero_add, add_zero]

end Cartan.BindingDiskCapCoordinates
