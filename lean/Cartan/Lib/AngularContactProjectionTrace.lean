import Cartan.Lib.AngularContactMetric

noncomputable section

namespace Cartan.AngularCylinder.Contact

variable {size : ℕ}

def frameAxis : Option (Fin size) → Point size
  | none => timeAxis size
  | some i => (0, EuclideanSpace.single i 1)

theorem frame_repr (v : Point size) : ∑ i, pairing (frameAxis i) v • frameAxis i = v := by
  rw [Fintype.sum_option]
  apply Prod.ext
  · simp [frameAxis, timeAxis, Prod.fst_sum, pairing]
  · simpa [frameAxis, timeAxis, Prod.snd_sum, pairing, EuclideanSpace.inner_single_left,
      EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin size) ℝ).sum_repr v.2

def hessForm (a : Point size → ℝ) (x : Point size) : LinearMap.BilinForm ℝ (Point size) :=
  LinearMap.mk₂ ℝ (hessian a x) (by intros; simp [hessian]) (by intros; simp [hessian])
    (by intros; simp [hessian]) (by intros; simp [hessian])

def projectedTrace (x : Point size) (g : Point size → ℝ) (B : LinearMap.BilinForm ℝ (Point size)) : ℝ :=
  ∑ i, B (levelProjection g x (frameAxis i)) (levelProjection g x (frameAxis i))

theorem projectedTrace_eq (x : Point size) (g : Point size → ℝ) (B : LinearMap.BilinForm ℝ (Point size))
    (hx : ‖x.2‖ = 1) (hn : pairing (unitNormal g x) (unitNormal g x) = 1) :
    projectedTrace x g B = (∑ i : Option (Fin size), B (tangent x (frameAxis i)) (tangent x (frameAxis i))) -
      B (unitNormal g x) (unitNormal g x) := by
  let n := unitNormal g x
  let v := fun i => tangent x (frameAxis i)
  let s := fun i => pairing (frameAxis i) n
  change pairing n n = 1 at hn
  have htan : tangent x n = n := tan_normal x hx g
  have hcoef (i) : pairing (v i) n = s i := by simp [v,s,tan_pair,htan]
  have hp (i) : levelProjection g x (frameAxis i) = v i - s i • n := by
    change v i - pairing (v i) n • n = _
    rw [hcoef]
  have hr : ∑ i, s i • v i = n := by
    have h := congrArg (tanMap x) (frame_repr n)
    rw [map_sum] at h
    simpa only [map_smul, tanMap, LinearMap.coe_mk, AddHom.coe_mk, htan] using h
  have hsum (L : Point size →ₗ[ℝ] ℝ) : ∑ i, s i * L (v i) = L n := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg (fun z => L z) hr
  have hsq : ∑ i, s i * s i = 1 := by
    have h := hsum (pairMap n)
    change (∑ i, s i * pairing n (v i)) = pairing n n at h
    simpa only [pair_comm n (v _), hcoef, hn] using h
  have hleft : ∑ i, s i * B (v i) n = B n n := hsum (B.flip n)
  have hright := hsum (B n)
  have hd (i) : B (levelProjection g x (frameAxis i)) (levelProjection g x (frameAxis i)) =
      B (v i) (v i) - s i * B (v i) n - s i * B n (v i) + s i*s i*B n n := by
    rw [hp]
    simp [map_sub, map_smul] <;> ring
  unfold projectedTrace
  simp_rw [hd]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hleft, hright,
    ← Finset.sum_mul, hsq]
  change _ = (∑ i, B (v i) (v i)) - B n n
  ring

def timeForm (size : ℕ) : LinearMap.BilinForm ℝ (Point size) :=
  (LinearMap.fst ℝ ℝ (Vector size)).smulRight (LinearMap.fst ℝ ℝ (Vector size))

theorem time_trace (x : Point size) (g : Point size → ℝ)
    (hx : ‖x.2‖ = 1) (hn : pairing (unitNormal g x) (unitNormal g x) = 1) :
    (∑ i : Option (Fin size), (levelProjection g x (frameAxis i)).1 ^ 2) = ‖(unitNormal g x).2‖ ^ 2 := by
  have ht := projectedTrace_eq x g (timeForm size) hx hn
  have hbase : (∑ i : Option (Fin size), (tangent x (frameAxis i)).1 ^ 2) = 1 := by
    simp [Fintype.sum_option, frameAxis, timeAxis, tangent]
  change (∑ i : Option (Fin size), (levelProjection g x (frameAxis i)).1 * (levelProjection g x (frameAxis i)).1) =
    (∑ i : Option (Fin size), (tangent x (frameAxis i)).1 * (tangent x (frameAxis i)).1) -
      (unitNormal g x).1 * (unitNormal g x).1 at ht
  simp only [pow_two] at hbase ⊢
  rw [hbase] at ht
  rw [ht]
  rw [pair_self] at hn
  change 1 - (unitNormal g x).1 * _ = _
  linarith

theorem parallel_trace_eq (x : Point size) (a : Point size → ℝ) (drift : ℝ → ℝ)
    (ha : length (grad a x) ≠ 0) : parallelTrace drift a x =
      - projectedTrace x a (hessForm a x) - drift x.1 * (grad a x).1 := by
  unfold parallelTrace weightedMean projectedTrace
  rw [Fintype.sum_option]
  let entry := fun v => hessian a x (levelProjection a x v) (levelProjection a x v)
  let tr := entry (1,0) + ∑ i : Fin size, entry (0,EuclideanSpace.single i 1)
  change length (grad a x) * (0 - tr / length (grad a x) -
    drift x.1 * ((length (grad a x))⁻¹ * (grad a x).1)) = -tr - drift x.1 * (grad a x).1
  field_simp
  <;> ring

end Cartan.AngularCylinder.Contact
