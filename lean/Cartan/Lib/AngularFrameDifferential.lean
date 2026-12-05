import Cartan.Lib.AngularFrameArea

noncomputable section

open Filter Topology Set Cartan.Round Matrix
open scoped ContDiff InnerProductSpace Matrix

namespace Cartan.Angular

variable {dim amb : ℕ}

private theorem inner_zero_span {size : ℕ} {v : Fin size → Space amb} {n : Space amb}
    (ho : ∀ i, ⟪n, v i⟫_ℝ = 0) {y : Space amb} (hy : y ∈ Submodule.span ℝ (range v)) : ⟪n, y⟫_ℝ = 0 := by
  have hle : Submodule.span ℝ (range v) ≤ (ℝ ∙ n)ᗮ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ho i)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hy)

private theorem cons_unit_li {size : ℕ} {v : Fin size → Space amb} {n : Space amb}
    (hli : LinearIndependent ℝ v) (hn : ‖n‖ = 1) (ho : ∀ i, ⟪n, v i⟫_ℝ = 0) :
    LinearIndependent ℝ (Fin.cons n v) := by
  refine linearIndependent_finCons.mpr ⟨hli, fun h => ?_⟩
  simpa [hn] using inner_zero_span ho h

theorem sphereFrame_ext {frame : Fin dim → Space (dim+2)} {x n a b : Space (dim+2)}
    (hg : 0 < (gram ℝ frame).det) (hx : ‖x‖ = 1) (hn : ‖n‖ = 1) (hxn : ⟪x,n⟫_ℝ = 0)
    (hxe : ∀ i, ⟪x,frame i⟫_ℝ = 0) (hne : ∀ i, ⟪n,frame i⟫_ℝ = 0)
    (hxa : ⟪x,a⟫_ℝ = ⟪x,b⟫_ℝ) (hna : ⟪n,a⟫_ℝ = ⟪n,b⟫_ℝ)
    (hfa : pairings frame a = pairings frame b) : a = b := by
  have hli := cons_unit_li (cons_unit_li (Matrix.linearIndependent_of_det_gram_ne_zero hg.ne') hn hne) hx
    (Fin.forall_fin_succ.mpr ⟨hxn,hxe⟩)
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simp)
  have hmem : a-b ∈ Submodule.span ℝ (range (Fin.cons x (Fin.cons n frame))) := by rw [htop]; trivial
  have hzero : ∀ i, ⟪a-b, (Fin.cons x (Fin.cons n frame) : Fin (dim+2) → Space (dim+2)) i⟫_ℝ = 0 := by
    intro i; rw [real_inner_comm, inner_sub_right, sub_eq_zero]
    refine Fin.cases hxa (fun j => ?_) i
    exact Fin.cases hna (fun k => congrFun hfa k) j
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (inner_zero_span hzero hmem))

def timeAxis (dim : ℕ) : Parameter dim := (1,0)
def spaceAxis (i : Fin dim) : Parameter dim := (0,axis i)

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def dAlong (f : E → F) (v p : E) := fderiv ℝ f p v

theorem first_eq_dAlong {f : Parameter dim → F} {p : Parameter dim} (hd : DifferentiableAt ℝ f p) (i : Fin dim) :
    first (slice f p.1) p.2 i = dAlong f (spaceAxis i) p := by
  rcases p with ⟨t,z⟩
  have h := hd.hasFDerivAt.comp z (hasFDerivAt_prodMk_right (𝕜 := ℝ) t z)
  exact congrArg (fun map : Space dim →L[ℝ] F => map (axis i)) h.fderiv

theorem velocity_eq_dAlong {f : Parameter dim → F} {p : Parameter dim} (hd : DifferentiableAt ℝ f p) :
    velocity f p = dAlong f (timeAxis dim) p := by
  rcases p with ⟨t,z⟩
  have h := hd.hasFDerivAt.comp t (hasFDerivAt_prodMk_left (𝕜 := ℝ) t z)
  exact h.hasDerivAt.deriv

theorem contDiffAt_dAlong {f : E → F} {p : E} (hs : ContDiffAt ℝ ∞ f p) (v : E) :
    ContDiffAt ℝ ∞ (dAlong f v) p := (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem dAlong_symm {f : E → F} {p : E} (hs : ContDiffAt ℝ ∞ f p) (u v : E) :
    dAlong (dAlong f u) v p = dAlong (dAlong f v) u p := by
  have h (a b : E) : dAlong (dAlong f a) b p = fderiv ℝ (fderiv ℝ f) p b a := by
    unfold dAlong
    rw [fderiv_clm_apply ((hs.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)) (differentiableAt_const a)]
    simp
  rw [h, h]; exact hs.isSymmSndFDerivAt (by simp) _ _

theorem second_eq_dAlong {f : Parameter dim → F} {p : Parameter dim} (hs : ContDiffAt ℝ ∞ f p) (i j : Fin dim) :
    second (slice f p.1) p.2 i j = dAlong (dAlong f (spaceAxis j)) (spaceAxis i) p := by
  have hloc : (fun z => first (slice f p.1) z j) =ᶠ[𝓝 p.2] slice (dAlong f (spaceAxis j)) p.1 := by
    have hall := (hs.of_le (show 1 ≤ (∞ : ℕ∞ω) by decide)).eventually (by decide)
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds hall] with z hz
    change ContDiffAt ℝ 1 f (p.1,z) at hz
    exact first_eq_dAlong (hz.differentiableAt (by decide)) j
  exact (congrArg (fun map : Space dim →L[ℝ] F => map (axis i)) hloc.fderiv_eq).trans
    (first_eq_dAlong ((contDiffAt_dAlong hs _).differentiableAt (by simp)) i)

theorem dAlong_inner {f g : E → Space amb} {p : E} (hf : DifferentiableAt ℝ f p)
    (hg : DifferentiableAt ℝ g p) (v : E) : dAlong (fun x => ⟪f x,g x⟫_ℝ) v p =
      ⟪f p,dAlong g v p⟫_ℝ + ⟪dAlong f v p,g p⟫_ℝ := fderiv_inner_apply ℝ hf hg v

theorem dAlong_of_const {f : E → F} {p : E} {c : F} (heq : f =ᶠ[𝓝 p] fun _ => c) (v : E) :
    dAlong f v p = 0 := by simp [dAlong, heq.fderiv_eq]

end Derivatives

def sliceFrame (position : Family dim) (p : Parameter dim) := first (slice position p.1) p.2

def sliceShape (position normal : Family dim) (p : Parameter dim) := shape (slice position p.1) p.2 (normal p)

def normalRate (position normal : Family dim) (p : Parameter dim) := ⟪velocity position p,normal p⟫_ℝ

def sliceShift (position : Family dim) (p : Parameter dim) := tangentCoeffs (slice position p.1) p.2 (velocity position p)

structure MovingFrameIdentities (position normal : Family dim) (p : Parameter dim) : Prop where
  gram_pos : 0 < (gram ℝ (sliceFrame position p)).det
  unit_pos : ‖position p‖ = 1
  unit_normal : ‖normal p‖ = 1
  orthogonal : ⟪position p,normal p⟫_ℝ = 0
  radial_pair : pairings (sliceFrame position p) (position p) = 0
  normal_pair : pairings (sliceFrame position p) (normal p) = 0
  position_rate : velocity position p = synth (sliceFrame position p) (sliceShift position p) + normalRate position normal p • normal p
  normal_first : ∀ i, first (slice normal p.1) p.2 i = -reframe (sliceFrame position p) (sliceShape position normal p) i
  normal_rate : velocity normal p = -(normalRate position normal p) • position p - synth (sliceFrame position p)
    (sliceShape position normal p *ᵥ sliceShift position p + (gram ℝ (sliceFrame position p))⁻¹ *ᵥ first (slice (normalRate position normal) p.1) p.2)

end Cartan.Angular
