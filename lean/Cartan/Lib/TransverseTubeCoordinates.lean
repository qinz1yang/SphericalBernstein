import Cartan.Lib.TransverseRayFrame
import Cartan.Lib.SphereAmbientGermDifferential

noncomputable section

open Set Filter Topology Manifold Function
open scoped ContDiff Manifold InnerProductSpace

namespace Cartan.TransverseTubeCoordinates

open Round PhysicalTubeTransfer TransverseRayFrame

variable {dim : ℕ} {base : Parametrization dim} {normal : AmbientField dim} {radius : ℝ}

abbrev region (base : Parametrization dim) (normal : AmbientField dim) (radius : ℝ) :=
  tubeRegion (range base) normal radius

structure Coordinates (emb : NormalEmbedding ∞ ∞ base normal) (radius : ℝ) where
  foot : Sphere (dim + 5) → Sphere (dim + 4)
  height : Sphere (dim + 5) → ℝ
  openRegion : IsOpen (region base normal radius)
  smoothFoot : ∀ q ∈ region base normal radius, ContMDiffAt (𝓡 (dim + 5)) (𝓡 (dim + 4)) ∞ foot q
  smoothHeight : ∀ q ∈ region base normal radius, ContMDiffAt (𝓡 (dim + 5)) 𝓘(ℝ, ℝ) ∞ height q
  decode : ∀ x t, |t| < radius →
    foot (sphereRay emb (x,t)) = x ∧ height (sphereRay emb (x,t)) = t
  encode : ∀ q ∈ region base normal radius, |height q| < radius ∧ sphereRay emb (foot q,height q) = q

theorem mem_region (emb : NormalEmbedding ∞ ∞ base normal) (p : Sphere (dim + 4)) {t : ℝ} (ht : |t| < radius) :
    sphereRay emb (p,t) ∈ region base normal radius := ⟨_, ⟨_, mem_range_self p, rfl⟩, t, ht, rfl⟩

theorem exists_coordinates (emb : NormalEmbedding ∞ ∞ base normal) (tube : TubeCoordinates (range base) normal radius) :
    Nonempty (Coordinates emb radius) := by
  classical
  let : Nonempty (Sphere (dim + 4)) := NormedSpace.sphere_nonempty_rclike (𝕜 := ℝ) (by norm_num)
  obtain ⟨opened, raw, height, sr, sh, inv⟩ := tube
  have injective := emb.embedded.isEmbedding.injective
  have induce : IsEmbedding (position base) := IsEmbedding.subtypeVal.comp emb.embedded.isEmbedding
  let foot := Function.invFun (position base) ∘ raw
  have decode (x : Sphere (dim + 4)) (t : ℝ) (ht : |t| < radius) :
      foot (sphereRay emb (x,t)) = x ∧ height (sphereRay emb (x,t)) = t := by
    have h := inv _ ⟨_, mem_range_self x, rfl⟩ t ht (sphereRay emb (x,t)) rfl
    exact ⟨(congrArg (invFun (position base)) h.1).trans (leftInverse_invFun induce.injective x), h.2⟩
  have represent (q : Sphere (dim + 5)) (hq : q ∈ region base normal radius) :
      ∃ x t, |t| < radius ∧ sphereRay emb (x,t) = q := by
    obtain ⟨_, ⟨_, ⟨x, rfl⟩, rfl⟩, t, ht, eqn⟩ := hq
    exact ⟨x,t,ht,Subtype.ext eqn.symm⟩
  have rawEq (q : Sphere (dim + 5)) (hq : q ∈ region base normal radius) : position base (foot q) = raw q := by
    obtain ⟨x,t,ht,rfl⟩ := represent q hq
    rw [(decode x t ht).1]
    exact (inv _ ⟨_, mem_range_self x, rfl⟩ t ht _ rfl).1.symm
  refine ⟨⟨foot, height, opened, ?_, fun q hq => (sh q hq).contMDiffAt (opened.mem_nhds hq), decode, ?_⟩⟩
  · intro q hq
    have hraw : ContMDiffAt (𝓡 (dim + 5)) 𝓘(ℝ, Vec (dim + 6)) ∞ (position base ∘ foot) q :=
      ((sr q hq).contMDiffAt (opened.mem_nhds hq)).congr_of_eventuallyEq
        (mem_of_superset (opened.mem_nhds hq) (fun q' hq' => rawEq q' hq'))
    apply (ContMDiffAt.iff_comp_isImmersionAt (emb.embedded.isImmersion.isImmersionAt (foot q))).mpr
    exact ⟨induce.isInducing.continuousAt_iff.mpr hraw.continuousAt, SphereAmbientGermDifferential.smooth_from_coe hraw⟩
  · intro q hq
    obtain ⟨x,t,ht,rfl⟩ := represent q hq
    obtain ⟨hx,hh⟩ := decode x t ht
    rw [hx,hh]
    exact ⟨ht,rfl⟩

theorem coordinate_nhds {emb : NormalEmbedding ∞ ∞ base normal} (coords : Coordinates emb radius)
    {q : Sphere (dim + 5)} (hq : q ∈ region base normal radius) :
    map (fun p => (coords.foot p,coords.height p)) (𝓝 q) = 𝓝 (coords.foot q, coords.height q) := by
  let read := fun p => (coords.foot p, coords.height p)
  have rep := coords.encode q hq
  have forward : Tendsto read (𝓝 q) (𝓝 (read q)) :=
    (coords.smoothFoot q hq).continuousAt.prodMk (coords.smoothHeight q hq).continuousAt
  apply le_antisymm forward
  have back : Tendsto (sphereRay emb) (𝓝 (read q)) (𝓝 q) := by
    simpa only [read, rep.2] using (sphereRaySmooth emb le_rfl le_rfl).continuous.continuousAt.tendsto (x := read q)
  have identity : (read ∘ sphereRay emb) =ᶠ[𝓝 (read q)] id := by
    filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds rep.1] with pair hp
    exact Prod.ext (coords.decode _ _ hp).1 (coords.decode _ _ hp).2
  calc
    𝓝 (read q) = map (read ∘ sphereRay emb) (𝓝 (read q)) := by rw [map_congr identity, Filter.map_id]
    _ ≤ map read (𝓝 q) := by rw [← map_map]; exact map_mono back

end Cartan.TransverseTubeCoordinates
