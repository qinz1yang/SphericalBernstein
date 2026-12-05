import Cartan.Lib.AngularCylinderFrameBasis
import Cartan.Lib.AngularCylinderGradientCalculus
import Cartan.Lib.SmoothIntegralWallDivision
import Cartan.Lib.FoldedRoundSectionRegularity

noncomputable section

open Set Filter Topology Real Manifold
open scoped ContDiff InnerProductSpace

namespace Cartan.SharpLevelMixedContraction

open AngularCylinder

theorem extend_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {region carrier : Set E} (opened : IsOpen region) (closed : IsClosed carrier) (inside : carrier ⊆ region)
    {field : E → ℝ} (smooth : ContDiffOn ℝ ∞ field region) :
    ∃ extension : E → ℝ, ContDiff ℝ ∞ extension ∧ ∀ point ∈ carrier, extension =ᶠ[𝓝 point] field := by
  obtain ⟨cut,zeroNear,oneNear,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,E)
    opened.isClosed_compl closed (disjoint_left.mpr (fun _ out member => out (inside member))) (n := ⊤)
  refine ⟨fun point => cut point * field point,contDiff_iff_contDiffAt.mpr (fun point => ?_),?_⟩
  · by_cases member : point ∈ region
    · exact (contMDiff_iff_contDiff.mp cut.contMDiff).contDiffAt.mul (smooth.contDiffAt (opened.mem_nhds member))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [zeroNear.filter_mono (nhds_le_nhdsSet (show point ∈ regionᶜ from member))] with arg ha
      simp [ha]
  · intro point member
    filter_upwards [oneNear.filter_mono (nhds_le_nhdsSet member)] with arg ha
    simp [ha]

theorem smooth_prefactor : ∃ weight : ℝ → ℝ, ContDiff ℝ ∞ weight ∧ ∀ angle : ℝ, |angle| < 1 / 2 ^ 22 →
    weight angle = if angle = 0 then 1 else tan angle / angle := by
  obtain ⟨sine,reg,reads⟩ := Polar.smooth_divide_linear_wall (ContinuousLinearMap.id ℝ ℝ) 1 rfl
    contDiff_sin (fun arg eqn => by change arg = 0 at eqn; simp [eqn])
  change ∀ arg, sin arg = arg * sine arg at reads
  have atZero : sine 0 = 1 := by
    have eqn := (hasDerivAt_sin 0).unique (((hasDerivAt_id 0).mul
      ((reg.differentiable (by simp) 0).hasDerivAt)).congr_of_eventuallyEq (Eventually.of_forall reads))
    simpa using eqn.symm
  let region := Ioo (-(π/2)) (π/2)
  have regular : ContDiffOn ℝ ∞ (fun arg => sine arg / cos arg) region :=
    reg.contDiffOn.div contDiff_cos.contDiffOn fun _ member => (cos_pos_of_mem_Ioo member).ne'
  obtain ⟨weight,hs,agree⟩ := extend_germ (carrier := Icc (-1 : ℝ) 1) isOpen_Ioo isClosed_Icc
    (fun arg member => ⟨by linarith [member.1,pi_gt_three],by linarith [member.2,pi_gt_three]⟩) regular
  refine ⟨weight,hs,fun angle small => ?_⟩
  rw [(agree angle (abs_le.mp (small.le.trans (by norm_num)))).self_of_nhds]
  by_cases zero : angle = 0
  · simp [zero,atZero]
  · simp only [ite_eq_right zero,tan_eq_sin_div_cos,reads angle]
    field_simp

def radialPoint (point : Point 6) : Point 6 := (point.1,direction point.2)

def back (field : Point 6 → ℝ) (point : Point 6) : Point 6 :=
  (point.1, cos (field point) • point.2 - sin (field point) • (grad field point).2)

def project (radial normal vec : Vec 6) : Vec 6 :=
  vec - ⟪radial,vec⟫_ℝ • radial - ⟪normal,vec⟫_ℝ • normal

def mixed (first second : Point 6 →L[ℝ] Point 6) (radial normal : Vec 6) (factor : ℝ) (vec : Vec 6) :=
  let axis : Point 6 := (0,project radial normal vec)
  ⟪(first axis).2,(second axis).2⟫_ℝ + factor * (first axis).1 * (second axis).1

def contraction (first second : Point 6 →L[ℝ] Point 6) (radial normal : Vec 6) (factor : ℝ) :=
  ∑ index : Fin 6, mixed first second radial normal factor (EuclideanSpace.single index 1)

theorem in_frame (first second : Point 6 →L[ℝ] Point 6) {radial normal : Vec 6} (factor : ℝ)
    {axes : Fin 4 → Vec 6} (basis : Orthonormal ℝ (Fin.cons radial (Fin.cons normal axes))) :
    contraction first second radial normal factor = ∑ index,
      (⟪(first (0,axes index)).2,(second (0,axes index)).2⟫_ℝ + factor * (first (0,axes index)).1 * (second (0,axes index)).1) := by
  let projected : Vec 6 →ₗ[ℝ] Point 6 := {
    toFun := fun vec => (0, project radial normal vec)
    map_add' := by intro left right; ext1; · simp
                   change project _ _ (left + right) = _ + _
                   simp only [project,inner_add_right,add_smul]; abel
    map_smul' := by intro value vec; ext1; · simp
                    change project _ _ (value • vec) = value • _
                    simp only [project,real_inner_smul_right,smul_sub,smul_smul] }
  let left := first.toLinearMap.comp projected
  let right := second.toLinearMap.comp projected
  let form : Vec 6 →ₗ[ℝ] Vec 6 →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun aa bb => ⟪(left aa).2,(right bb).2⟫_ℝ + factor * (left aa).1 * (right bb).1)
    (by intros; simp [inner_add_left]; ring) (by intros; simp [real_inner_smul_left]; ring)
    (by intros; simp [inner_add_right]; ring) (by intros; simp [real_inner_smul_right]; ring)
  have eqn := sum_frame_diag (EuclideanSpace.basisFun (Fin 6) ℝ) (fullFrameBasis basis) form
  simp only [EuclideanSpace.basisFun_apply,fullFrameBasis,OrthonormalBasis.coe_mk] at eqn
  change contraction first second radial normal factor = _ at eqn
  rw [eqn,Fin.sum_univ_succ]
  conv_lhs => arg 2; rw [Fin.sum_univ_succ]
  have ort := orthonormal_iff_ite.mp basis
  have rr : ⟪radial,radial⟫_ℝ = 1 := by simpa using ort 0 0
  have nn : ⟪normal,normal⟫_ℝ = 1 := by simpa using ort 1 1
  have rn : ⟪radial,normal⟫_ℝ = 0 := by simpa using ort 0 1
  have nr := (real_inner_comm ..).trans rn
  have rad : projected radial = 0 := by change ((0 : ℝ),project radial normal radial) = 0; simp only [project,rr,nr,one_smul,zero_smul,sub_self]; rfl
  have nor : projected normal = 0 := by change ((0 : ℝ),project radial normal normal) = 0; simp only [project,nn,rn,one_smul,zero_smul,sub_self,sub_zero]; rfl
  have fixed (idx : Fin 4) : projected (axes idx) = (0,axes idx) := by
    have ha : ⟪radial,axes idx⟫_ℝ = 0 := by simpa [Ne.symm (Fin.succ_ne_zero idx.succ)] using ort 0 idx.succ.succ
    have hb : ⟪normal,axes idx⟫_ℝ = 0 := by simpa only [Fin.cons_succ,Fin.cons_zero,Fin.succ_inj,ite_eq_right (Ne.symm (Fin.succ_ne_zero idx))] using ort (0 : Fin 5).succ idx.succ.succ
    simp [projected,project,ha,hb]
  simp only [Fin.cons_zero,Fin.cons_succ,form,LinearMap.mk₂_apply,left,right,LinearMap.comp_apply,
    rad,nor,fixed,map_zero,Prod.snd_zero,Prod.fst_zero,inner_zero_left,mul_zero,add_zero,zero_add,
    ContinuousLinearMap.coe_coe]

def level (weight : ℝ → ℝ) (distance center : Point 6 → ℝ) (point : Point 6) :=
  let pos := radialPoint point
  let normal := grad distance pos
  let angle := distance pos
  weight angle * (4 + contraction (fderiv ℝ (grad distance) pos) (fderiv ℝ (grad center) (back distance pos))
    pos.2 normal.2 (cos angle / (1 + normal.1 ^ 2)))

theorem level_smooth {weight : ℝ → ℝ} (weightReg : ContDiff ℝ ∞ weight) {center : Point 6 → ℝ}
    (centerReg : ContDiff ℝ ∞ center) (graph : LevelGraph 6)
    (normalizes : ∀ point ∈ graph.tube, point.2 ≠ 0 ∧ radialPoint point ∈ graph.tube) :
    ContDiffOn ℝ 1 (level weight graph.distance center) graph.tube := by
  intro point member
  let loc := radialPoint point
  let distance := graph.distance
  have posReg : ContDiffAt ℝ ∞ radialPoint point := contDiffAt_fst.prodMk
    (FoldedRoundSectionRegularity.direction_smooth contDiffAt_snd (normalizes point member).1)
  have ds : ContDiffAt ℝ ∞ distance loc := graph.smooth_distance.contDiffAt (graph.tube_open.mem_nhds (normalizes point member).2)
  have gs := gradSmoothAt ds
  have backReg : ContDiffAt ℝ ∞ (back distance) loc :=
    contDiffAt_fst.prodMk ((ds.cos.smul contDiffAt_snd).sub (ds.sin.smul gs.snd))
  have centerGrad := gradSmoothAt (centerReg.contDiffAt (x := back distance loc))
  have derivCenter := (centerGrad.fderiv_right (m := ∞) (by simp)).comp loc backReg
  have derivative := gs.fderiv_right (m := ∞) (by simp)
  have factor : ContDiffAt ℝ ∞ (fun pos => cos (distance pos) / (1 + (grad distance pos).1 ^ 2)) loc :=
    ds.cos.div (contDiffAt_const.add (gs.fst.pow 2)) (by positivity)
  have term (vec : Vec 6) : ContDiffAt ℝ ∞ (fun pos => mixed (fderiv ℝ (grad distance) pos)
      (fderiv ℝ (grad center) (back distance pos)) pos.2 (grad distance pos).2
      (cos (distance pos) / (1 + (grad distance pos).1 ^ 2)) vec) loc := by
    have projection : ContDiffAt ℝ ∞ (fun pos : Point 6 => project pos.2 (grad distance pos).2 vec) loc :=
      (contDiffAt_const.sub ((contDiffAt_snd.inner ℝ contDiffAt_const).smul contDiffAt_snd)).sub
        ((gs.snd.inner ℝ contDiffAt_const).smul gs.snd)
    have axis := (contDiffAt_const (c := (0 : ℝ))).prodMk projection
    have first := derivative.clm_apply axis
    have second := derivCenter.clm_apply axis
    exact (first.snd.inner ℝ second.snd).add ((factor.mul first.fst).mul second.fst)
  have sumReg := ContDiffAt.sum (s := Finset.univ) (fun (idx : Fin 6) _ => term (EuclideanSpace.single idx 1))
  have localReg := (weightReg.contDiffAt.comp loc ds).mul ((contDiffAt_const (c := (4:ℝ))).add sumReg)
  have result := localReg.comp point posReg
  exact (result.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).contDiffWithinAt

end Cartan.SharpLevelMixedContraction
