import Cartan.Lib.EuclideanScalarGraphCoordinates
import Cartan.Lib.SphericalConeCurveFrames
import Cartan.Lib.EmbeddedSphereAmbientCoordinates
import Cartan.Lib.RoundSphereSimplyConnected

noncomputable section

open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold

namespace Cartan.LocalConeGraphCoordinates

open Round EuclideanScalarGraphCoordinates SphericalConeCurveFrames

structure GraphChart (dim : ℕ) (surface : Set (Vec (dim+1))) (point : Vec (dim+1)) where
  index : Fin (dim+1)
  graph : Vec dim → ℝ
  domain : Set (Vec dim)
  region : Set (Vec (dim+1))
  openDomain : IsOpen domain
  openRegion : IsOpen region
  inDomain : drop index point ∈ domain
  inRegion : point ∈ region
  regular : ContDiffOn ℝ 2 graph domain
  values : ∀ base ∈ domain, insert index base (graph base) ∈ surface ∩ region
  equation : ∀ value ∈ surface ∩ region, value index = graph (drop index value)

theorem chart_of_local_inverse {dim : ℕ} {surface : Set (Vec (dim+1))} {source : Vec dim} {mapping : Vec dim → Vec (dim+1)}
    {back : Vec (dim+1) → Vec dim} (smooth : ContDiffAt ℝ 2 mapping source)
    (backReg : DifferentiableAt ℝ back (mapping source)) (left : back ∘ mapping =ᶠ[𝓝 source] id)
    (into : ∀ᶠ coord in 𝓝 source, mapping coord ∈ surface)
    (right : ∀ᶠ value in 𝓝 (mapping source), value ∈ surface → mapping (back value) = value) :
    Nonempty (GraphChart dim surface (mapping source)) := by
  have sourceDer := smooth.differentiableAt (by decide)
  have deriv := left.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ backReg sourceDer, fderiv_id] at deriv
  have rank : Function.Injective (fderiv ℝ mapping source) := by
    intro first second equal
    have eqn := congrArg (fderiv ℝ back (mapping source)) equal
    change (_ ∘L _) first = (_ ∘L _) second at eqn; rwa [deriv] at eqn
  obtain ⟨index, bij⟩ := transverse_coordinate _ rank
  let coord := drop index ∘ mapping
  have coordReg : ContDiffAt ℝ 2 coord source := (drop index).contDiff.contDiffAt.comp _ smooth
  let iso := (LinearEquiv.ofBijective ((drop index).comp (fderiv ℝ mapping source)).toLinearMap bij).toContinuousLinearEquiv
  have coordDer : HasFDerivAt coord (iso : Vec dim →L[ℝ] Vec dim) source := (drop index).hasFDerivAt.comp source sourceDer.hasFDerivAt
  let patch := coordReg.toOpenPartialHomeomorph coord coordDer (by decide)
  have src : source ∈ patch.source := coordReg.mem_toOpenPartialHomeomorph_source coordDer (by decide)
  have tgt : coord source ∈ patch.target := patch.map_source src
  have inverseEq : patch.symm (coord source) = source := patch.left_inv src
  have inverseReg : ContDiffAt ℝ 2 patch.symm (coord source) := coordReg.to_localInverse coordDer (by decide)
  let graph := fun vec => mapping (patch.symm vec) index
  have smoothImage : ContDiffAt ℝ 2 (mapping ∘ patch.symm) (coord source) := (inverseEq.symm ▸ smooth).comp _ inverseReg
  have graphReg : ContDiffAt ℝ 2 graph (coord source) := (EuclideanSpace.proj index (𝕜 := ℝ)).contDiff.contDiffAt.comp _ smoothImage
  have backAt : back (mapping source) = source := left.self_of_nhds
  have backNear : ∀ᶠ value in 𝓝 (mapping source), back value ∈ patch.source :=
    backReg.continuousAt.eventually (backAt.symm ▸ patch.open_source.mem_nhds src)
  obtain ⟨region, regionSub, openRegion, pointInside⟩ := _root_.mem_nhds_iff.mp (right.and backNear)
  have agrees (value) (member : value ∈ surface ∩ region) : value index = graph (drop index value) := by
    obtain ⟨law, contains⟩ := regionSub member.2
    have xval := law member.1
    have written : drop index value = patch (back value) := (congrArg (drop index) xval).symm
    rw [written]; change value index = mapping (patch.symm (patch (back value))) index
    rw [patch.left_inv contains, xval]
  have stays : ∀ᶠ loc in 𝓝 (coord source), mapping (patch.symm loc) ∈ surface ∩ region :=
    inverseReg.continuousAt.eventually (inverseEq.symm ▸ into.and (smooth.continuousAt.eventually (openRegion.eventually_mem pointInside)))
  obtain ⟨domain, domainSub, openDomain, baseInside⟩ := _root_.mem_nhds_iff.mp ((graphReg.eventually (by decide)).and ((patch.open_target.eventually_mem tgt).and stays))
  refine ⟨⟨index, graph, domain, region, openDomain, openRegion, baseInside, pointInside,
    fun loc hl => (domainSub hl).1.contDiffWithinAt, ?_, agrees⟩⟩
  intro loc hl
  have fixed : drop index (mapping (patch.symm loc)) = loc := patch.right_inv (domainSub hl).2.1
  rw [show insert index loc (graph loc) = mapping (patch.symm loc) from ext_coordinates index (by rw [drop_insert, fixed]) (insert_at ..)]
  exact (domainSub hl).2.2

private def homogeneous {first second : ℕ} (field : Vec first → Vec second) (point : Vec first) := ‖point‖ • field (RoundTopology.radialProj point)

private theorem homogeneous_regular {first second : ℕ} {field : Vec first → Vec second} (regular : ContDiff ℝ 2 field)
    {point : Vec first} (nonzero : point ≠ 0) : ContDiffAt ℝ 2 (homogeneous field) point :=
  (contDiffAt_norm ℝ nonzero).smul (regular.contDiffAt.comp _ (((contDiffAt_norm ℝ nonzero).inv (norm_ne_zero_iff.mpr nonzero)).smul contDiffAt_id))

private theorem homogeneous_at_ray {first second : ℕ} (field : Vec first → Vec second) {point : Vec first}
    (unit : ‖point‖ = 1) {radius : ℝ} (positive : 0 < radius) : homogeneous field (radius • point) = radius • field point := by
  have size : ‖radius • point‖ = radius := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos positive, unit, mul_one]
  simp only [homogeneous, RoundTopology.radialProj, size, inv_smul_smul₀ positive.ne']

theorem cone_chart {dim : ℕ} {position : Sphere dim → Sphere (dim+1)} (embedding : IsSmoothEmbedding (𝓡 dim) (𝓡 (dim+1)) 2 position)
    {point : Vec (dim+2)} (member : point ∈ inSpace (range position)) : Nonempty (GraphChart (dim+1) (cone (inSpace (range position))) point) := by
  obtain ⟨forward, inverse, fwReg, _, invReg, _, agrees⟩ := EmbeddedSphereAmbientCoordinates.ambient_pair_two embedding
  let encoder := homogeneous forward
  let decoder := homogeneous inverse
  have unit (source : Sphere dim) : ‖source.val‖ = 1 := mem_sphere_zero_iff_norm.mp source.property
  have unitImage (source : Sphere dim) : ‖(position source).val‖ = 1 := mem_sphere_zero_iff_norm.mp (position source).property
  have enc (source : Sphere dim) (radius : ℝ) (pos : 0 < radius) : encoder (radius • source.val) = radius • (position source).val :=
    (homogeneous_at_ray forward (unit source) pos).trans (congrArg (radius • ·) (agrees source).1)
  have dec (source : Sphere dim) (radius : ℝ) (pos : 0 < radius) : decoder (radius • (position source).val) = radius • source.val :=
    (homogeneous_at_ray inverse (unitImage source) pos).trans (congrArg (radius • ·) (agrees source).2)
  have encodeRay {value : Vec (dim+1)} (positive : value ≠ 0) : ∃ (source : Sphere dim) (radius : ℝ), 0 < radius ∧ radius • source.val = value :=
    ⟨⟨RoundTopology.radialProj value, RoundTopology.radialProj_mem_sphere positive⟩, ‖value‖, norm_pos_iff.mpr positive,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr positive) value⟩
  obtain ⟨_, ⟨source, rfl⟩, rfl⟩ := member
  have writes : encoder source.val = (position source).val := by simpa using enc source 1 zero_lt_one
  have sourceNZ : source.val ≠ 0 := ne_zero_of_mem_unit_sphere source
  rw [← writes]
  apply chart_of_local_inverse (mapping := encoder) (back := decoder) (homogeneous_regular fwReg sourceNZ)
  · rw [writes]; exact (homogeneous_regular invReg (ne_zero_of_mem_unit_sphere (position source))).differentiableAt (by decide)
  · filter_upwards [isOpen_ne.eventually_mem sourceNZ] with value different
    obtain ⟨foot, radius, pos, rfl⟩ := encodeRay different
    change decoder (encoder _) = _; rw [enc foot radius pos, dec foot radius pos]; rfl
  · filter_upwards [isOpen_ne.eventually_mem sourceNZ] with value different
    obtain ⟨foot, radius, pos, rfl⟩ := encodeRay different
    exact ⟨_, ⟨_, mem_range_self foot, rfl⟩, radius, pos, (enc foot radius pos).symm⟩
  · apply Eventually.of_forall
    rintro _ ⟨_, ⟨_, ⟨foot, rfl⟩, rfl⟩, radius, pos, rfl⟩
    rw [dec foot radius pos, enc foot radius pos]

end Cartan.LocalConeGraphCoordinates
