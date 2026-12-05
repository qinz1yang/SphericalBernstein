import Cartan.Lib.CylinderSlabLiftMean
import Cartan.Lib.AngularCylinderGradientCalculus

noncomputable section

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

namespace Cartan.DefiningCylinderLiftMean

open Round Cylinder AngularCylinder CylinderSlabPackedTrace

def regularTube (graph : LevelGraph 6) := {pos ∈ graph.tube | grad graph.defining pos ≠ 0}

def region (graph : LevelGraph 6) := unpack ⁻¹' regularTube graph

def defining (graph : LevelGraph 6) := graph.defining ∘ unpack

def lifted (dim : ℕ) (graph : LevelGraph 6) := liftedLevel dim (region graph) (defining graph)

theorem region_open (graph : LevelGraph 6) : IsOpen (region graph) := by
  apply IsOpen.preimage unpack.continuous
  apply isOpen_iff_mem_nhds.mpr
  rintro pos ⟨mem,nonzero⟩
  have near := graph.tube_open.mem_nhds mem
  exact inter_mem near ((gradSmoothAt (graph.smooth_defining.contDiffAt near)).continuousAt.eventually_ne nonzero)

theorem regular_data {graph : LevelGraph 6} {point : Space 7} (member : point ∈ region graph) :
    ContDiffAt ℝ ∞ graph.defining (unpack point) ∧ length (grad graph.defining (unpack point)) ≠ 0 ∧
      productGradient (defining graph) point ≠ 0 := by
  obtain ⟨inside,nonzero⟩ := member
  have smooth := graph.smooth_defining.contDiffAt (graph.tube_open.mem_nhds inside)
  refine ⟨smooth,fun zero => nonzero (eq_zero_of_dot_self ?_),fun zero => nonzero ?_⟩
  · rw [← length_sq,zero]; norm_num
  · have eqn := unpack_gradient (point := point) (smooth.differentiableAt (by simp))
    change unpack (productGradient (defining graph) point) = _ at eqn
    rwa [zero,map_zero,eq_comm] at eqn

theorem defining_smooth (graph : LevelGraph 6) : ContDiffOn ℝ ∞ (defining graph) (region graph) :=
  graph.smooth_defining.comp unpack.contDiff.contDiffOn fun _ member => member.1

theorem pack_level {graph : LevelGraph 6} {pos : Point 6} (mem : pos ∈ graph.carrier)
    (positive : 0 < pos.1) (nonzero : grad graph.defining pos ≠ 0) :
    pack pos ∈ levels (region graph) (defining graph) := by
  refine ⟨?_,?_,?_,?_⟩
  · change unpack (pack pos) ∈ regularTube graph
    rw [unpack_pack]; exact ⟨mem.1,nonzero⟩
  · simpa only [pack,axial_appendReal] using positive
  · simpa only [pack,horizontal_appendReal] using mem.2.1
  · change graph.defining (unpack (pack pos)) = 0
    rw [unpack_pack]; exact mem.2.2

theorem patches (dim : ℕ) (hd : 2 ≤ dim) (graph : LevelGraph 6) :
    Regular 5 (levels (region graph) (defining graph)) ∧ Regular (dim+4) (lifted dim graph) :=
  Proof.cylinder_level_and_lift_charts dim hd (coordinateGeometry_holds dim (by omega)) _ _ (region_open graph)
    (defining_smooth graph) fun _ member => (regular_data member.1).2.2

theorem weighted_mean (dim : ℕ) (hd : 2 ≤ dim) {graph : LevelGraph 6} {point : Space 7}
    (member : point ∈ levels (region graph) (defining graph)) {dir : Space dim} (unit : ‖dir‖ = 1)
    {patch : Patch (dim+4) (dim+6)} (here : patch.At (lifted dim graph) (liftAt point dir))
    {normal : Space (dim+6)} (normalAt : NormalAt patch normal) :
    |weightedMean (drift dim) graph.defining (unpack point)| =
      |warp (axial point) * mean patch.chart patch.base normal| := by
  let gradient := productGradient (defining graph) point
  let carried := transport point dir gradient
  let size := length (grad graph.defining (unpack point))
  obtain ⟨diff,nonzero,regular⟩ := regular_data member.1
  obtain ⟨base,atBase⟩ := (patches dim hd graph).1 point member
  obtain ⟨_,_,_,conversion,unique⟩ := lifted_patch_mean hd (region_open graph) (defining_smooth graph) member regular unit atBase here
  have quotient := (Proof.cylinder_quotient_level_trace _ _ (region_open graph) (defining_smooth graph) point member regular base atBase).1
  have traceEq := parallel_trace diff member.2.2.1 nonzero (drift dim)
  have transported : size * weightedMean (drift dim) graph.defining (unpack point) = warp (axial point) * mean patch.chart patch.base carried := by
    change parallelTrace (drift dim) graph.defining (unpack point) = _
    rw [traceEq,conversion,quotient]; rfl
  have carriedSize : ‖carried‖ = size := by
    have both := transport_inner member.2.2.1 unit (productGradient_radial (defining graph) member.2.2.1)
      (productGradient_radial (defining graph) member.2.2.1)
    rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at both
    have first : ‖carried‖ = ‖gradient‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp both
    exact first.trans ((unpack_length gradient).symm.trans (congrArg length (unpack_gradient (diff.differentiableAt (by simp)))))
  obtain ⟨scalar,same⟩ := unique normal normalAt
  change scalar • carried = normal at same
  have scaleEq := normalAt.1
  rw [← same,norm_smul,Real.norm_eq_abs,carriedSize] at scaleEq
  have eqn := congrArg abs transported
  rw [abs_mul,abs_of_nonneg (length_nonneg _)] at eqn
  rw [← same,mean_smul_normal,show warp (axial point) * (scalar * _) = scalar * (warp (axial point) * mean patch.chart patch.base carried) by ring,abs_mul,← eqn,← mul_assoc,scaleEq,one_mul]

end Cartan.DefiningCylinderLiftMean
