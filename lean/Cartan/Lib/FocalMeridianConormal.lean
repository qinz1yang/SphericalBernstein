import Cartan.Lib.FoldedEndpointPrincipalFrame
import Cartan.Lib.RoundPatchNormalLine
import Cartan.Lib.EmbeddedPatchGerms
import Cartan.Lib.RoundEmbeddedSurface

noncomputable section

open Set Filter Function Topology
open scoped InnerProductSpace ContDiff

namespace Cartan.FocalMeridianConormal

open Round Folded FoldedEndpointOrbitTangents FoldedEndpointPrincipalFrame

theorem unit_equation {dim : ℕ} {surface : Set (Sphere (dim+1))} (closed : ClosedSurface dim surface)
    {point : Vec (dim+2)} (member : point ∈ inSpace surface) :
    ∃ equation : Vec (dim+2) → ℝ, ContDiffAt ℝ 2 equation point ∧
      (∀ᶠ vec in 𝓝 point, vec ∈ inSpace surface → equation vec = 0) ∧
      fderiv ℝ equation point ≠ 0 ∧ fderiv ℝ equation point point = 0 := by
  obtain ⟨patch, valid⟩ := closed.2.2 point member
  obtain ⟨domain, inside, param⟩ := valid.2
  let normal := RoundPatchNormalLine.patchNormal patch.chart patch.base
  have unit : NormalAt patch normal := RoundPatchNormalLine.patchNormal_at (fun _ hv => RoundVar.norm_of_mem_inSpace hv) valid
  obtain ⟨equation,smooth,vanish,linear⟩ := EmbeddedPatchGerms.conormal_equation param inside normal unit.2.2
  rw [valid.1] at smooth vanish linear
  refine ⟨equation,smooth.self_of_nhds.of_le (by simp),eventually_nhdsWithin_iff.mp vanish,?_,?_⟩
  · intro zero
    have pair := linear normal
    rw [zero, zero_apply, real_inner_self_eq_norm_sq, unit.1] at pair
    norm_num at pair
  · rw [linear, ← valid.1]; exact unit.2.1

theorem curve_annihilated {dim : ℕ} {surface : Set (Vec dim)} {point velocity acceleration : Vec dim}
    (curve : SurfaceCurveJet surface point velocity acceleration) {equation : Vec dim → ℝ}
    (smooth : DifferentiableAt ℝ equation point)
    (zero : ∀ᶠ vec in 𝓝 point, vec ∈ surface → equation vec = 0) : fderiv ℝ equation point velocity = 0 := by
  obtain ⟨path,jet,member⟩ := curve
  have tends : Tendsto path (𝓝 0) (𝓝 point) := jet.at_zero ▸ jet.velocity.continuousAt.tendsto
  have germ : equation ∘ path =ᶠ[𝓝 0] fun _ => 0 := member.mp (tends.eventually zero)
  have eqD : HasFDerivAt equation (fderiv ℝ equation point) (path 0) := by rw [jet.at_zero]; exact smooth.hasFDerivAt
  have rate := eqD.comp_hasDerivAt (0:ℝ) jet.velocity
  exact (rate.congr_of_eventuallyEq germ.symm).unique (hasDerivAt_const _ _)

theorem orbit_limit {size : ℕ} {surface : Set (Vec (size+1+6))} {sample : ℝ → Vec 4}
    {focus : Vec (size+1+6)} {along : Filter ℝ} [along.NeBot]
    (limit : Tendsto (fun val => meridianPoint (axis (0 : Fin (size+1))) (sample val)) along (𝓝 focus))
    (principal : ∀ᶠ val in along, ContainsOrbit surface (sample val) ∧ 0 < sample val 2 ∧ ∀ idx, 0 < gap (sample val).ofLp idx)
    {equation : Vec (size+1+6) → ℝ} (smooth : ContDiffAt ℝ 2 equation focus)
    (zero : ∀ᶠ vec in 𝓝 focus, vec ∈ surface → equation vec = 0) :
    (∀ idx, fderiv ℝ equation focus (rotationTangent (size+1) idx) = 0) ∧
    (∀ idx : Fin size, fderiv ℝ equation focus (axialVector (axis idx.succ)) = 0) := by
  let vector := axis (0 : Fin (size+1))
  have unit : ‖vector‖ = 1 := by simp [vector,axis]
  have near := limit.eventually ((smooth.eventually (by decide : (2:ℕ∞ω) ≠ ∞)).and (eventually_eventually_nhds.mpr zero))
  have pass (velocity : Vec (size+1+6)) (path : ∀ᶠ val in along,
      ∃ acc, SurfaceCurveJet surface (meridianPoint vector (sample val)) velocity acc) : fderiv ℝ equation focus velocity = 0 := by
    have conv := ((smooth.continuousAt_fderiv (by decide)).clm_apply (continuousAt_const (y := velocity))).tendsto.comp limit
    apply tendsto_nhds_unique conv
    apply tendsto_const_nhds.congr'
    filter_upwards [near,path] with val hs ⟨acc,hp⟩ using (curve_annihilated hp (hs.1.differentiableAt (by decide)) hs.2).symm
  constructor
  · intro idx; apply pass
    filter_upwards [principal] with val hp
    have nz : FoldedEndpointRotationArcs.difference idx (Polar.eigenvalues (sample val)) ≠ 0 := by
      intro equal
      have ratio := FoldedEndpointRotationArcs.gap_ratio idx (sample val) (sample val)
      rw [equal, zero_div, div_self (hp.2.2 idx).ne'] at ratio; norm_num at ratio
    exact ⟨_, rotation_curve vector idx nz hp.1 unit⟩
  · intro idx; apply pass
    filter_upwards [principal] with val hp using ⟨_,axial_curve unit (by simp [axis]) (successor_orthogonal idx) hp.2.1 hp.1⟩

theorem meridian_determines {size : ℕ} (linear : Vec (size+1+6) →L[ℝ] ℝ)
    (rotation : ∀ idx, linear (rotationTangent (size+1) idx) = 0)
    (axial : ∀ idx : Fin size, linear (axialVector (axis idx.succ)) = 0)
    (mer : ∀ point, linear (meridianPoint (axis (0 : Fin (size+1))) point) = 0) : linear = 0 := by
  let vector := axis (0 : Fin (size+1))
  have unit : ‖vector‖ = 1 := by simp [vector,axis]
  let place := PhysicalGraphPlacement.meridian vector unit
  let basis := EuclideanSpace.basisFun (Fin 4) ℝ
  let family := Sum.elim (fun idx : Fin 4 => place (basis idx))
    (Sum.elim (rotationTangent (size+1)) (fun idx : Fin size => axialVector (axis idx.succ)))
  have orth : Orthonormal ℝ family := by
    refine sum_orthonormal ?_ (sum_orthonormal (rotated_orthonormal _) (axial_orthonormal _) (fun idx _ => rotation_axial idx _)) ?_
    · apply orthonormal_iff_ite.mpr
      intro idx other
      rw [LinearIsometry.inner_map_map]; exact basis.inner_eq_ite idx other
    · rintro idx (rot | ax)
      · exact (real_inner_comm ..).trans (rotation_meridian _ rot _)
      · exact (real_inner_comm ..).trans (axial_meridian _ _ (successor_orthogonal ax) _)
  have full := orth.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [finrank_euclideanSpace_fin] <;> omega)
  have sub : Submodule.span ℝ (range family) ≤ LinearMap.ker linear.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨idx,rfl⟩
    rcases idx with idx | (idx | idx)
    · exact mer _
    · exact rotation _
    · exact axial _
  rw [full] at sub
  exact ContinuousLinearMap.ext fun vec => sub (Submodule.mem_top (R := ℝ) (x := vec))

theorem radial_spans {chart : ((ℝ × ℝ) × ℝ) → Vec 4} {site : (ℝ × ℝ) × ℝ}
    (smooth : DifferentiableAt ℝ chart site) (unit : ∀ᶠ point in 𝓝 site, ‖chart point‖ = 1)
    (rank : Injective (fderiv ℝ chart site)) (linear : Vec 4 →L[ℝ] ℝ) (radial : linear (chart site) = 0)
    (flat : ∀ vel, linear (fderiv ℝ chart site vel) = 0) : ∀ vec, linear vec = 0 := by
  let diff := fderiv ℝ chart site
  let extended := diff.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (chart site))
  have tangent (vel) : ⟪diff vel,chart site⟫_ℝ = 0 := by
    have germ : (fun src => ⟪chart src,chart src⟫_ℝ) =ᶠ[𝓝 site] fun _ => (1:ℝ) := by
      filter_upwards [unit] with src hs; simp [hs]
    have derivative := (smooth.hasFDerivAt.inner ℝ smooth.hasFDerivAt).fderiv
    rw [germ.fderiv_eq, fderiv_fun_const] at derivative
    have value := congrArg (fun derivation : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ => derivation vel) derivative
    change (0:ℝ) = ⟪chart site,diff vel⟫_ℝ + ⟪diff vel,chart site⟫_ℝ at value
    linarith only [value, real_inner_comm (chart site) (diff vel)]
  have injective : Injective extended := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨vel,scale⟩ vanish
    change diff vel + scale • chart site = 0 at vanish
    have dot := congrArg (fun vec => ⟪vec, chart site⟫_ℝ) vanish
    rw [inner_add_left, tangent, real_inner_smul_left, real_inner_self_eq_norm_sq,
      unit.self_of_nhds, inner_zero_left] at dot
    have eq : scale = 0 := by simpa using dot
    subst scale; simp only [zero_smul,add_zero] at vanish
    exact Prod.ext (rank (vanish.trans (map_zero _).symm)) rfl
  have surj : Surjective extended := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := extended.toLinearMap) (by simp [Module.finrank_prod,finrank_euclideanSpace_fin])).mp injective
  intro vec
  obtain ⟨⟨vel,scale⟩,rfl⟩ := surj vec
  change linear (diff vel + scale • chart site) = 0
  rw [map_add, map_smul, flat, radial, smul_zero, add_zero]

end Cartan.FocalMeridianConormal
