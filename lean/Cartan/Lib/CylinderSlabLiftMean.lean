import Cartan.Lib.CylinderSlabPackedTrace
import Cartan.Lib.CylinderLiftPatchMean
import Cartan.Lib.CylinderLocationCoordinates
import Cartan.Proof.cylinder_level_and_lift_charts
import Cartan.Proof.cylinder_quotient_level_trace

noncomputable section

open Set Filter Topology Function
open scoped InnerProductSpace ContDiff

namespace Cartan.CylinderSlabLiftMean

open AngularCylinder Cylinder Round CylinderSlabPackedTrace

def domain (graph : LevelGraph 6) := unpack ⁻¹' graph.tube

def equation (graph : LevelGraph 6) := graph.distance ∘ unpack

def surface (dim : ℕ) (graph : LevelGraph 6) := liftedLevel dim (domain graph) (equation graph)

theorem domain_open (graph : LevelGraph 6) : IsOpen (domain graph) := graph.tube_open.preimage unpack.continuous

theorem smooth (graph : LevelGraph 6) : ContDiffOn ℝ ∞ (equation graph) (domain graph) :=
  graph.smooth_distance.comp unpack.contDiff.contDiffOn fun _ member => member

theorem data_at {graph : LevelGraph 6} {point : Space 7} (member : point ∈ levels (domain graph) (equation graph)) :
    ContDiffAt ℝ ∞ graph.distance (unpack point) ∧ length (grad graph.distance (unpack point)) ≠ 0 ∧
      productGradient (equation graph) point ≠ 0 := by
  have diff := (graph.smooth_distance _ member.1).contDiffAt (graph.tube_open.mem_nhds member.1)
  have normEq := graph.angular_unit (unpack point) member.1 member.2.2.1
  have bound := angular_le_length (grad graph.distance (unpack point))
  rw [normEq] at bound
  have nz : length (grad graph.distance (unpack point)) ≠ 0 := by linarith
  refine ⟨diff,nz,?_⟩
  intro zero
  have eqn := unpack_gradient (point := point) (diff.differentiableAt (by simp))
  change unpack (productGradient (equation graph) point) = _ at eqn
  rw [zero,map_zero] at eqn
  exact nz (by rw [← eqn]; simp [length,pairing])

theorem pack_mem {graph : LevelGraph 6} {pos : Point 6} (member : pos ∈ graph.tube) (positive : 0 < pos.1)
    (unit : ‖pos.2‖ = 1) (zero : graph.distance pos = 0) : pack pos ∈ levels (domain graph) (equation graph) := by
  have decode := unpack_pack pos
  refine ⟨?_,?_,?_,?_⟩
  · change unpack (pack pos) ∈ graph.tube; rwa [decode]
  · simpa only [pack,axial_appendReal] using positive
  · simpa only [pack,horizontal_appendReal] using unit
  · change graph.distance (unpack (pack pos)) = 0; rwa [decode]

theorem patches (dim : ℕ) (hd : 2 ≤ dim) (graph : LevelGraph 6) :
    Regular 5 (levels (domain graph) (equation graph)) ∧ Regular (dim+4) (surface dim graph) :=
  Proof.cylinder_level_and_lift_charts dim hd (coordinateGeometry_holds dim (by omega)) _ _ (domain_open graph)
    (smooth graph) fun _ good => (data_at good).2.2

theorem absolute_mean (dim : ℕ) (hd : 2 ≤ dim) {graph : LevelGraph 6} {point : Space 7}
    (member : point ∈ levels (domain graph) (equation graph)) {dir : Space dim} (unit : ‖dir‖ = 1)
    {patch : Patch (dim+4) (dim+6)} (here : patch.At (surface dim graph) (liftAt point dir))
    {normal : Space (dim+6)} (normalAt : NormalAt patch normal) :
    |parallelTrace (drift dim) graph.distance (unpack point)| =
      |length (grad graph.distance (unpack point)) * warp (axial point) * mean patch.chart patch.base normal| := by
  let eqn := equation graph
  let gradient := productGradient eqn point
  let carried := transport point dir gradient
  let size := length (grad graph.distance (unpack point))
  obtain ⟨diff,nonzero,regular⟩ := data_at member
  obtain ⟨base,atBase⟩ := (patches dim hd graph).1 point member
  obtain ⟨_,_,_,conversion,unique⟩ := lifted_patch_mean hd (domain_open graph) (smooth graph) member regular unit atBase here
  have quotient := (Proof.cylinder_quotient_level_trace _ _ (domain_open graph) (smooth graph) point member regular base atBase).1
  have traceEq := parallel_trace diff member.2.2.1 nonzero (drift dim)
  change parallelTrace (drift dim) graph.distance (unpack point) = -levelTrace eqn point - drift dim (axial point) * axial gradient at traceEq
  have transported : parallelTrace (drift dim) graph.distance (unpack point) = warp (axial point) * mean patch.chart patch.base carried := by
    rw [traceEq,conversion,quotient]
  have carriedSize : ‖carried‖ = size := by
    have tangent := productGradient_radial eqn member.2.2.1
    have both := transport_inner member.2.2.1 unit tangent tangent
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at both
    have first : ‖carried‖ = ‖gradient‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp both
    exact first.trans ((unpack_length gradient).symm.trans (congrArg length (unpack_gradient (diff.differentiableAt (by simp)))))
  obtain ⟨scalar,same⟩ := unique normal normalAt
  change scalar • carried = normal at same
  have scaleEq := normalAt.1
  rw [← same,norm_smul,Real.norm_eq_abs,carriedSize] at scaleEq
  rw [transported,← same,mean_smul_normal,abs_mul,abs_mul,abs_mul,abs_mul,abs_of_pos (warp_pos _),abs_of_nonneg (length_nonneg _)]
  change _ = size * _ * (|scalar| * _)
  calc
    _ = (|scalar| * size) * (warp (axial point) * |mean patch.chart patch.base carried|) := by rw [scaleEq,one_mul]
    _ = _ := by ring

end Cartan.CylinderSlabLiftMean
