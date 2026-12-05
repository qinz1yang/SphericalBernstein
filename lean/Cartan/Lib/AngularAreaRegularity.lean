import Cartan.Lib.MovingAngularHessian

noncomputable section

open Filter Set Topology Cartan.Round
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Angular

variable {dim amb : ℕ} {Source : Type*} [NormedAddCommGroup Source] [NormedSpace ℝ Source]

theorem contDiffAt_coordinateDet {field : Source → Square dim} {p : Source} {order : ℕ∞ω}
    (hc : ∀ row col, ContDiffAt ℝ order (fun x => field x row col) p) :
    ContDiffAt ℝ order (fun x => (field x).det) p := by
  simp_rw [Matrix.det_apply']
  exact ContDiffAt.sum fun perm _ => contDiffAt_const.mul (contDiffAt_prod fun index _ => hc _ _)

theorem contDiffAt_coordinateInv {field : Source → Square dim} {p : Source} {order : ℕ∞ω}
    (hc : ∀ row col, ContDiffAt ℝ order (fun x => field x row col) p)
    (hdet : (field p).det ≠ 0) (row col : Fin dim) :
    ContDiffAt ℝ order (fun x => (field x)⁻¹ row col) p := by
  have hd := contDiffAt_coordinateDet hc
  have hadj (i j : Fin dim) : ContDiffAt ℝ order (fun x => (field x).adjugate i j) p := by
    simp_rw [Matrix.adjugate_apply]
    apply contDiffAt_coordinateDet
    intro r c
    by_cases hr : r = j
    · subst r; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simpa [Matrix.updateRow_ne hr] using hc r c
  apply ((hd.inv hdet).mul (hadj row col)).congr_of_eventuallyEq
  filter_upwards [hd.continuousAt.eventually_ne hdet] with x hx
  simp [Matrix.nonsing_inv_apply _ (isUnit_iff_ne_zero.mpr hx), Units.val_inv_eq_inv_val]

theorem metric_det_pos {chart : Space dim → Space amb} {point : Space dim}
    (hinj : Function.Injective (fderiv ℝ chart point)) : 0 < (metric chart point).det := by
  apply Matrix.PosDef.det_pos
  apply Matrix.posDef_gram_of_linearIndependent (𝕜 := ℝ) (v := first chart point)
  change LinearIndependent ℝ ((fderiv ℝ chart point).toLinearMap ∘ axis)
  apply LinearIndependent.map' _ _ (LinearMap.ker_eq_bot.mpr hinj)
  have heq : axis = (EuclideanSpace.basisFun (Fin dim) ℝ : Fin dim → Space dim) :=
    funext fun i => (EuclideanSpace.basisFun_apply (Fin dim) ℝ i).symm
  rw [heq]; exact (EuclideanSpace.basisFun (Fin dim) ℝ).toBasis.linearIndependent

section Joint

variable {Target : Type*} [NormedAddCommGroup Target] [NormedSpace ℝ Target]
  {field : ℝ × Parameter dim → Target} {p : ℝ × Parameter dim}

theorem first_joint_eq (hd : DifferentiableAt ℝ field p) (i : Fin dim) :
    first (slice (fun x => field (p.1,x)) p.2.1) p.2.2 i = fderiv ℝ field p (0,0,axis i) := by
  rcases p with ⟨a,t,z⟩
  have h := hd.hasFDerivAt.comp z ((hasFDerivAt_prodMk_right (𝕜 := ℝ) a (t,z)).comp z
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z))
  exact congrArg (fun derivMap : Space dim →L[ℝ] Target => derivMap (axis i)) h.fderiv

theorem velocity_joint_eq (hd : DifferentiableAt ℝ field p) :
    velocity (fun x => field (p.1,x)) p.2 = fderiv ℝ field p (0,1,0) := by
  rcases p with ⟨a,t,z⟩
  have h := hd.hasFDerivAt.comp t ((hasFDerivAt_prodMk_right (𝕜 := ℝ) a (t,z)).comp t
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z))
  exact h.hasDerivAt.deriv

theorem contDiffAt_first_joint (hs : ContDiffAt ℝ ∞ field p) (i : Fin dim) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Parameter dim => first (slice (fun x => field (q.1,x)) q.2.1) q.2.2 i) p := by
  apply ((hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (0,0,axis i)))).congr_of_eventuallyEq
  filter_upwards [(hs.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)] with q hq
  exact first_joint_eq (hq.differentiableAt (by decide)) i

theorem contDiffAt_velocity_joint (hs : ContDiffAt ℝ ∞ field p) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Parameter dim => velocity (fun x => field (q.1,x)) q.2) p := by
  apply ((hs.fderiv_right (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := (0,1,0)))).congr_of_eventuallyEq
  filter_upwards [(hs.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)] with q hq
  exact velocity_joint_eq (hq.differentiableAt (by decide))

end Joint

theorem contDiffAt_productArea {field : ℝ × Parameter dim → Space (dim + 2)} {p : ℝ × Parameter dim}
    (hs : ContDiffAt ℝ ∞ field p) (hpos : 0 < (metric (slice (fun x => field (p.1,x)) p.2.1) p.2.2).det) :
    ContDiffAt ℝ ∞ (fun q : ℝ × Parameter dim => productArea (fun x => field (q.1,x)) q.2) p := by
  let vectors := fun (i : Fin dim) (q : ℝ × Parameter dim) => first (slice (fun x => field (q.1,x)) q.2.1) q.2.2 i
  let speed := fun q : ℝ × Parameter dim => velocity (fun x => field (q.1,x)) q.2
  let gram := fun q : ℝ × Parameter dim => metric (slice (fun x => field (q.1,x)) q.2.1) q.2.2
  have hv (i) : ContDiffAt ℝ ∞ (vectors i) p := contDiffAt_first_joint hs i
  have ht : ContDiffAt ℝ ∞ speed p := contDiffAt_velocity_joint hs
  have hg (i j) : ContDiffAt ℝ ∞ (fun q => gram q i j) p := (hv i).inner ℝ (hv j)
  have hproj : ContDiffAt ℝ ∞ (fun q : ℝ × Parameter dim =>
      tangentPart (slice (fun x => field (q.1,x)) q.2.1) q.2.2 (speed q)) p := by
    apply ContDiffAt.sum; intro i _
    exact (ContDiffAt.sum (s := Finset.univ) fun j _ => (contDiffAt_coordinateInv hg hpos.ne' i j).mul ((hv j).inner ℝ ht)).smul (hv i)
  apply ((contDiffAt_coordinateDet hg).sqrt hpos.ne').mul
  apply ContDiffAt.sqrt _ (by dsimp; positivity)
  exact contDiffAt_const.add ((ht.sub hproj).norm_sq (𝕜 := ℝ))

theorem productArea_congr_nhds {left right : Family dim} {p : Parameter dim}
    (heq : left =ᶠ[𝓝 p] right) : productArea left p = productArea right p := by
  have hz : slice left p.1 =ᶠ[𝓝 p.2] slice right p.1 :=
    heq.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt
  have ht : (fun t => left (t,p.2)) =ᶠ[𝓝 p.1] (fun t => right (t,p.2)) :=
    heq.comp_tendsto (continuous_id.prodMk continuous_const).continuousAt
  have hmetric : metric (slice left p.1) p.2 = metric (slice right p.1) p.2 := by
    ext i j; simp only [metric, first, hz.fderiv_eq]
  simp only [productArea, velocity, tangentPart, tangentCoeffs, hmetric, first, hz.fderiv_eq, ht.deriv_eq]

def displaced (position normal : Family dim) (height : Parameter dim → ℝ) (q : ℝ × Parameter dim) :=
  normalPoint (position q.2) (normal q.2) (q.1 * height q.2)

theorem displaced_zero (position normal : Family dim) (height : Parameter dim → ℝ) :
    (fun p => displaced position normal height (0,p)) = position := by
  funext p; simp [displaced, normalPoint]

theorem contDiffAt_displaced {domain : Set (Parameter dim)} {position normal : Family dim} {height : Parameter dim → ℝ}
    (ho : IsOpen domain) (hr : RegularFamily domain position normal) (hh : ContDiff ℝ ∞ height)
    {q : ℝ × Parameter dim} (hq : q.2 ∈ domain) : ContDiffAt ℝ ∞ (displaced position normal height) q := by
  have hx := (hr.1.contDiffAt (ho.mem_nhds hq)).comp q contDiffAt_snd
  have hn := (hr.2.1.contDiffAt (ho.mem_nhds hq)).comp q contDiffAt_snd
  have ha := (contDiffAt_fst (p := q)).mul (hh.contDiffAt.comp q contDiffAt_snd)
  exact (ha.cos.smul hx).add (ha.sin.smul hn)

end Cartan.Angular
