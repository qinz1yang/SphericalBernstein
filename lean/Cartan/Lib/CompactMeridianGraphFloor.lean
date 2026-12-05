import Cartan.Lib.FocalMeridianConormal

noncomputable section

open Set Filter Function Topology Metric
open scoped ContDiff InnerProductSpace

namespace Cartan.CompactMeridianGraphFloor

abbrev Plane := ℝ × ℝ
abbrev Input := Plane × ℝ

private theorem spans (derivative : Input →L[ℝ] Vec 4) (rank : Injective derivative)
    (position : Vec 4) (unit : ‖position‖ = 1)
    (perp : ∀ vel, ⟪position, derivative vel⟫_ℝ = 0) :
    Surjective (derivative.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight position)) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (derivative.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight position)).toLinearMap)
    (by simp [Module.finrank_prod])).mp
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨vel, scale⟩ vanish
  change derivative vel + scale • position = 0 at vanish
  have dot := congrArg (fun vec => ⟪position, vec⟫_ℝ) vanish
  rw [inner_add_right, perp, real_inner_smul_right, real_inner_self_eq_norm_sq, unit,
    inner_zero_right] at dot
  have zero : scale = 0 := by simpa using dot
  subst scale
  simp only [zero_smul, add_zero] at vanish
  exact Prod.ext (rank (vanish.trans (map_zero derivative).symm)) rfl

theorem floor {domain : Set Input} (compact : IsCompact domain) {chart : Input → Vec 4}
    (smooth : ∀ point ∈ domain, ContDiffAt ℝ ∞ chart point)
    (rank : ∀ point ∈ domain, Injective (fderiv ℝ chart point)) (bound : ℝ) :
    ∃ lower > (0 : ℝ), ∀ point ∈ domain, ∀ slope : Plane, |slope.1| ≤ bound → |slope.2| ≤ bound →
      ∀ normal : Vec 4, ‖normal‖ = 1 → (∀ᶠ arg in 𝓝 point, ‖chart arg‖ = 1) →
      ⟪normal, chart point⟫_ℝ = 0 →
      ⟪normal, fderiv ℝ chart point ((1,0),slope.1)⟫_ℝ = 0 →
      ⟪normal, fderiv ℝ chart point ((0,1),slope.2)⟫_ℝ = 0 →
      lower ≤ |⟪normal, fderiv ℝ chart point (0,1)⟫_ℝ| := by
  let data := Input × (Plane × Vec 4)
  let tests : Set data := domain ×ˢ ((Icc (-bound) bound ×ˢ Icc (-bound) bound) ×ˢ sphere 0 1)
  have compactTests : IsCompact tests := compact.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere ..))
  let position := fun test : data => chart test.1
  let linear := fun test : data => fderiv ℝ chart test.1
  let normal := fun test : data => test.2.2
  let first : data → Input := fun test => ((1,0),test.2.1.1)
  let second : data → Input := fun test => ((0,1),test.2.1.2)
  let score := fun test : data => |⟪normal test, position test⟫_ℝ| +
    |⟪normal test, linear test (first test)⟫_ℝ| + |⟪normal test, linear test (second test)⟫_ℝ| +
    |⟪normal test, linear test (0,1)⟫_ℝ| + |‖position test‖ - 1| +
    ‖(innerSL ℝ (position test)).comp (linear test)‖
  have cont : ContinuousOn score tests := by
    intro test hit
    have cp : ContinuousAt position test := (smooth _ hit.1).continuousAt.comp continuousAt_fst
    have cl : ContinuousAt linear test := ((smooth _ hit.1).continuousAt_fderiv (by simp)).comp continuousAt_fst
    have cn : ContinuousAt normal test := continuousAt_snd.snd
    have cf : ContinuousAt first test := continuousAt_const.prodMk continuousAt_snd.fst.fst
    have cs : ContinuousAt second test := continuousAt_const.prodMk continuousAt_snd.fst.snd
    exact ((((((cn.inner cp).abs.add (cn.inner (cl.clm_apply cf)).abs).add
      (cn.inner (cl.clm_apply cs)).abs).add (cn.inner (cl.clm_apply continuousAt_const)).abs).add
      (cp.norm.sub continuousAt_const).abs).add
      (((innerSL ℝ (E := Vec 4)).continuous.continuousAt.comp cp).clm_comp cl).norm).continuousWithinAt
  have positive : ∀ test ∈ tests, 0 < score test := by
    intro test member
    by_contra! small
    dsimp only [score] at small
    have vanish {val : ℝ} (term : |val| ≤ score test) : val = 0 := abs_nonpos_iff.mp (term.trans small)
    have rp := abs_nonneg ⟪normal test,position test⟫_ℝ
    have fp := abs_nonneg ⟪normal test,linear test (first test)⟫_ℝ
    have sp := abs_nonneg ⟪normal test,linear test (second test)⟫_ℝ
    have vp := abs_nonneg ⟪normal test,linear test (0,1)⟫_ℝ
    have up := abs_nonneg (‖position test‖-1)
    have tp := norm_nonneg ((innerSL ℝ (position test)).comp (linear test))
    have radial : ⟪normal test, position test⟫_ℝ = 0 := vanish (by dsimp only [score]; linarith only [fp,sp,vp,up,tp])
    have hf : ⟪normal test, linear test (first test)⟫_ℝ = 0 := vanish (by dsimp only [score]; linarith only [rp,sp,vp,up,tp])
    have hs : ⟪normal test, linear test (second test)⟫_ℝ = 0 := vanish (by dsimp only [score]; linarith only [rp,fp,vp,up,tp])
    have hv : ⟪normal test, linear test (0,1)⟫_ℝ = 0 := vanish (by dsimp only [score]; linarith only [rp,fp,sp,up,tp])
    have unit : ‖position test‖ = 1 := sub_eq_zero.mp (vanish (by dsimp only [score]; linarith only [rp,fp,sp,vp,tp]))
    have zr : (innerSL ℝ (position test)).comp (linear test) = 0 := norm_le_zero_iff.mp (by
      linarith only [small, abs_nonneg ⟪normal test,position test⟫_ℝ,
        abs_nonneg ⟪normal test,linear test (first test)⟫_ℝ, abs_nonneg ⟪normal test,linear test (second test)⟫_ℝ,
        abs_nonneg ⟪normal test,linear test (0,1)⟫_ℝ, abs_nonneg (‖position test‖-1)])
    have allZero (vel : Input) : ⟪normal test,linear test vel⟫_ℝ = 0 := by
      have split : vel = vel.1.1 • first test + vel.1.2 • second test +
          (vel.2 - vel.1.1 * test.2.1.1 - vel.1.2 * test.2.1.2) • (0,1) := by
        ext <;> simp [first,second] <;> ring
      rw [split, map_add, map_add, map_smul, map_smul, map_smul, inner_add_right, inner_add_right,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, hf, hs, hv]
      ring
    obtain ⟨⟨vel,scale⟩, eqn⟩ := spans (linear test) (rank _ member.1) (position test) unit
      (fun vel => DFunLike.congr_fun zr vel) (normal test)
    change linear test vel + scale • position test = normal test at eqn
    have dot := congrArg (fun vec => ⟪normal test,vec⟫_ℝ) eqn
    have un : ‖normal test‖ = 1 := mem_sphere_zero_iff_norm.mp member.2.2
    rw [inner_add_right, real_inner_smul_right, allZero, radial, real_inner_self_eq_norm_sq, un] at dot
    norm_num at dot
  obtain ⟨lower,hpos,estimate⟩ := compactTests.exists_forall_le' cont positive
  refine ⟨lower,hpos,?_⟩
  intro point inside slope slopeF slopeS vec normOne unit radial horizF horizS
  have testMem : (point,slope,vec) ∈ tests := ⟨inside,⟨abs_le.mp slopeF,abs_le.mp slopeS⟩,
    mem_sphere_zero_iff_norm.mpr normOne⟩
  have tangent : (innerSL ℝ (chart point)).comp (fderiv ℝ chart point) = 0 := by
    apply ContinuousLinearMap.ext
    intro vel
    have diff := (smooth _ inside).differentiableAt (by simp)
    have germ : (fun arg => ⟪chart arg,chart arg⟫_ℝ) =ᶠ[𝓝 point] fun _ => (1:ℝ) :=
      unit.mono fun _ hu => by simp [hu]
    have eqn := (diff.hasFDerivAt.inner ℝ diff.hasFDerivAt).fderiv
    rw [germ.fderiv_eq,fderiv_fun_const] at eqn
    have val := DFunLike.congr_fun eqn vel
    change 0 = ⟪chart point,fderiv ℝ chart point vel⟫_ℝ + ⟪fderiv ℝ chart point vel,chart point⟫_ℝ at val
    change ⟪chart point,fderiv ℝ chart point vel⟫_ℝ = 0
    linarith only [val,real_inner_comm (chart point) (fderiv ℝ chart point vel)]
  simpa only [score,normal,linear,position,first,second,radial,horizF,horizS,unit.self_of_nhds,
    tangent,norm_zero,sub_self,abs_zero,zero_add,add_zero] using estimate _ testMem

end Cartan.CompactMeridianGraphFloor
