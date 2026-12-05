import Cartan.Lib.TransverseTubeVelocity
import Cartan.Lib.TransverseRayBarrier

noncomputable section

open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.TransverseTubeContainment

open PhysicalTubeTransfer Round TransverseRayFrame TransverseTubeCoordinates TransverseRayEstimates
  TransverseTubeVelocity TransverseRayBarrier

abbrev radius := Real.arctan (1/49)

variable {dim : ℕ} {base param : Parametrization dim} {normal baseNormal : AmbientField dim}
  {baseEmb : NormalEmbedding ∞ ∞ base baseNormal}

theorem center_coordinates (coords : Coordinates baseEmb radius) (emb : NormalEmbedding 4 3 param normal)
    (graph : TransverseGraph base baseNormal param normal) (x : Sphere (dim + 4)) :
    let initial := sphereRay emb (x,0)
    initial ∈ region base baseNormal radius ∧ |coords.height initial| ≤ 17/1000 ∧ 3/4 ≤ pairing coords emb x 0 := by
  obtain ⟨height,small,eqn,hp⟩ := graph x
  have less : |height| < radius := small.trans_lt ((by norm_num : (17/1000 : ℝ) < 9/500).trans buffer_lt_radius)
  have same : sphereRay emb (x,0) = sphereRay baseEmb (x,height) := by
    apply Subtype.ext
    simpa [sphereRay, PhysicalSignedTube.rayMap, normalPoint] using eqn
  have read := coords.decode x height less
  dsimp only
  refine ⟨same ▸ mem_region baseEmb x less, ?_, ?_⟩
  · rwa [same,read.2]
  · simpa [pairing, baseDirection,rayDirection,same,read.1,read.2,normalDirection] using hp

theorem inside_slab (coords : Coordinates baseEmb radius) (emb : NormalEmbedding 4 3 param normal)
    (graph : TransverseGraph base baseNormal param normal) (x : Sphere (dim + 4)) {time : ℝ} (slabTime : |time| ≤ 1/1024) :
    sphereRay emb (x,time) ∈ region base baseNormal radius ∧ |coords.height (sphereRay emb (x,time))| < 9/500 := by
  let core := sphereRay baseEmb '' (univ ×ˢ Icc (-(9/500 : ℝ)) (9/500))
  let safe : Set (Sphere (dim + 5)) := region base baseNormal radius ∩ (fun q => |coords.height q|) ⁻¹' Iio (9/500)
  have hc : IsClosed core := ((isCompact_univ.prod isCompact_Icc).image (sphereRaySmooth baseEmb le_rfl le_rfl).continuous).isClosed
  have ho : IsOpen safe := by
    have cont : ContinuousOn (fun q => |coords.height q|) (region base baseNormal radius) :=
      continuous_abs.comp_continuousOn (fun q hq => (coords.smoothHeight q hq).continuousAt.continuousWithinAt)
    exact cont.isOpen_inter_preimage coords.openRegion isOpen_Iio
  have inCore : safe ⊆ core := by
    intro q hq
    exact ⟨(coords.foot q, coords.height q),⟨trivial,abs_le.mp (le_of_lt hq.2)⟩,(coords.encode q hq.1).2⟩
  have inRegion : core ⊆ region base baseNormal radius := by
    rintro _ ⟨⟨foot,h⟩,mem,rfl⟩
    exact mem_region baseEmb foot (lt_of_le_of_lt (abs_le.mpr mem.2) buffer_lt_radius)
  let path := fun u : ℝ => sphereRay emb (x,u*time)
  let value := fun s : ℝ => coords.height (sphereRay emb (x,s))
  have cont : Continuous path := (sphereRaySmooth emb (by decide : (1 : WithTop ℕ∞) ≤ 4) (by decide)).continuous.comp
    (continuous_const.prodMk (continuous_id.mul continuous_const))
  obtain ⟨zeroRegion,small,_⟩ := center_coordinates coords emb graph x
  have start : path 0 ∈ safe := by
    simpa only [path,zero_mul] using (show sphereRay emb (x,0) ∈ safe from ⟨zeroRegion,small.trans_lt (by norm_num)⟩)
  have finish : 1 ∈ path ⁻¹' safe := by
    apply endpoint_of_buffer (ho.preimage cont) (hc.preimage cont) (preimage_mono inCore) start
    intro stop hs upto
    have est := change_bound (value := value) (time := time) hs.1 (fun u hu => height_rate coords emb x (inRegion (upto hu)))
    have step : (1 * |time|) * stop ≤ 1/1024 := by rw [one_mul]; exact (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg time)).trans (by simpa using slabTime)
    have bound : |value (stop*time)| < 9/500 := by
      calc
        _ = |(value (stop*time) - value 0) + value 0| := by rw [sub_add_cancel]
        _ ≤ |value (stop*time) - value 0| + |value 0| := abs_add_le ..
        _ < _ := by change |value 0| ≤ 17/1000 at small; linarith
    exact ⟨inRegion (upto ⟨hs.1,le_rfl⟩),bound⟩
  change sphereRay emb (x,1*time) ∈ safe at finish
  rw [one_mul] at finish
  exact ⟨finish.1,finish.2⟩

theorem positive_pairing (coords : Coordinates baseEmb radius) (emb : NormalEmbedding 4 3 param normal)
    (graph : TransverseGraph base baseNormal param normal) (shape : ShapeBound base baseNormal 48)
    (x : Sphere (dim + 4)) {time : ℝ} (slabTime : |time| ≤ 1/1024) : 0 < pairing coords emb x time := by
  have reg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) := inside_slab coords emb graph x (time := u*time) (by
    rw [abs_mul,abs_of_nonneg hu.1]; exact (mul_le_mul_of_nonneg_right hu.2 (abs_nonneg time)).trans (by simpa using slabTime))
  have est := change_bound (time := time) (stop := 1) (by norm_num) fun u hu =>
    pairing_rate coords shape emb x (reg u hu).1 (reg u hu).2.le
  rw [one_mul,mul_one] at est
  have low := (abs_le.mp est).1
  linarith [(center_coordinates coords emb graph x).2.2]

end Cartan.TransverseTubeContainment
