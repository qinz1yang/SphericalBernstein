import Cartan.Lib.EquatorNormalVariation

noncomputable section

open Set Metric Filter Topology NormedSpace
open scoped ContDiff

namespace Cartan.Polar.Latitude

open Cartan.Round

def front {size : ℕ} (point : Vec (size + 1)) : Vec size :=
  WithLp.toLp 2 (fun index => point index.castSucc)

def lift {size : ℕ} (point : Vec size) : Vec (size + 1) := appendReal point 0

def scalar {size : ℕ} (point : Vec (size + 1)) : ℝ := point (Fin.last size)

@[simp] theorem front_lift {size : ℕ} (point : Vec size) : front (lift point) = point := by
  ext index; simp [front, lift, appendReal]

@[simp] theorem scalar_lift {size : ℕ} (point : Vec size) : scalar (lift point) = 0 := by
  simp [scalar, lift, appendReal]

theorem ext {size : ℕ} {left right : Vec (size + 1)} (hf : front left = front right)
    (hs : scalar left = scalar right) : left = right := by
  apply PiLp.ext; intro index
  exact Fin.lastCases hs (fun pos => congrArg (fun x : Vec size => x pos) hf) index

theorem front_smooth {size : ℕ} : ContDiff ℝ ∞ (@front size) :=
  contDiff_euclidean.mpr fun pos => contDiff_euclidean.mp contDiff_id pos.castSucc

theorem lift_smooth {size : ℕ} : ContDiff ℝ ∞ (@lift size) := by
  apply contDiff_euclidean.mpr; intro pos
  refine Fin.lastCases ?_ (fun site => ?_) pos
  · simpa [lift, appendReal] using (contDiff_const (c := (0 : ℝ)) : ContDiff ℝ ∞ (fun _ : Vec size => (0 : ℝ)))
  · simpa [lift, appendReal] using (contDiff_euclidean.mp (contDiff_id (E := Vec size) (𝕜 := ℝ) (n := ∞)) site)

theorem scalar_smooth {size : ℕ} : ContDiff ℝ ∞ (@scalar size) :=
  contDiff_euclidean.mp contDiff_id (Fin.last size)

theorem norm_sq {size : ℕ} (point : Vec (size + 1)) :
    ‖point‖ ^ 2 = ‖front point‖ ^ 2 + scalar point ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp [front, scalar, Real.norm_eq_abs]

@[simp] theorem norm_lift {size : ℕ} (point : Vec size) : ‖lift point‖ = ‖point‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [norm_sq (lift point)]

theorem mem_base {dim : ℕ} {point : Vec (dim + 6)} :
    point ∈ inSpace (equator dim) ↔ ‖point‖ = 1 ∧ scalar point = 0 := by
  have hi : Fin.natAdd dim (Fin.last 5) = Fin.last (dim + 5) := Fin.ext (by simp)
  constructor
  · rintro ⟨x, hx, rfl⟩
    change x.val (Fin.natAdd dim (Fin.last 5)) = 0 at hx
    exact ⟨mem_sphere_zero_iff_norm.mp x.property, by rwa [hi] at hx⟩
  · rintro ⟨hn, hs⟩
    refine ⟨⟨point, mem_sphere_zero_iff_norm.mpr hn⟩, ?_, rfl⟩
    change point (Fin.natAdd dim (Fin.last 5)) = 0
    rw [hi]; exact hs

theorem lift_mem {dim : ℕ} {point : Vec (dim + 5)} (hp : ‖point‖ = 1) :
    lift point ∈ inSpace (equator dim) := mem_base.mpr (by simp [hp])

theorem lift_front {dim : ℕ} {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    lift (front point) = point := ext (front_lift _) (by simp [(mem_base.mp hp).2])

theorem norm_front {dim : ℕ} {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) :
    ‖front point‖ = 1 := by rw [← norm_lift, lift_front hp]; exact (mem_base.mp hp).1

theorem base_eq {dim : ℕ} : inSpace (equator dim) = lift '' sphere (0 : Vec (dim + 5)) 1 := by
  ext point; constructor
  · intro hp; exact ⟨_, mem_sphere_zero_iff_norm.mpr (norm_front hp), lift_front hp⟩
  · rintro ⟨x, hx, rfl⟩; exact lift_mem (mem_sphere_zero_iff_norm.mp hx)

theorem compact_base (dim : ℕ) : IsCompact (inSpace (equator dim)) := by
  rw [base_eq]; exact (isCompact_sphere _ _).image lift_smooth.continuous

theorem normalize_smooth {size : ℕ} {point : Vec size} (hp : point ≠ 0) :
    ContDiffAt ℝ ∞ NormedSpace.normalize point := by
  exact ((contDiffAt_id.norm ℝ hp).inv (norm_ne_zero_iff.mpr hp)).smul contDiffAt_id

theorem normalPoint_front {dim : ℕ} (point : Vec (dim + 6)) (ht : ℝ) :
    front (normalPoint point (equatorUnitNormal dim point) ht) = Real.cos ht • front point := by
  apply PiLp.ext; intro pos
  simp [front, normalPoint, equatorUnitNormal, axis, EuclideanSpace.single_apply]

theorem normalPoint_scalar {dim : ℕ} {point : Vec (dim + 6)} (hp : point ∈ inSpace (equator dim)) (ht : ℝ) :
    scalar (normalPoint point (equatorUnitNormal dim point) ht) = Real.sin ht := by
  have hs := (mem_base.mp hp).2
  simp [scalar, normalPoint, equatorUnitNormal, axis, EuclideanSpace.single_apply, scalar] at hs ⊢
  simp [hs]

theorem normalPoint_latitude {dim : ℕ} {point : Vec (dim + 6)} (hp : ‖point‖ = 1)
    (hfront : front point ≠ 0) :
    normalPoint (lift (normalize (front point))) (equatorUnitNormal dim point) (Real.arcsin (scalar point)) = point := by
  have hnorm := norm_sq point
  rw [hp, one_pow] at hnorm
  have hn := norm_nonneg (front point)
  have hcos : Real.cos (Real.arcsin (scalar point)) = ‖front point‖ := by
    rw [Real.cos_arcsin, show 1 - scalar point ^ 2 = ‖front point‖ ^ 2 by linarith, Real.sqrt_sq hn]
  have hbase := lift_mem (dim := dim) (norm_normalize hfront)
  apply ext
  · rw [show equatorUnitNormal dim point = equatorUnitNormal dim (lift (normalize (front point))) from rfl,
      normalPoint_front, front_lift, hcos, norm_smul_normalize]
  · rw [show equatorUnitNormal dim point = equatorUnitNormal dim (lift (normalize (front point))) from rfl,
      normalPoint_scalar hbase, Real.sin_arcsin] <;> nlinarith [sq_nonneg ‖front point‖]

end Cartan.Polar.Latitude
