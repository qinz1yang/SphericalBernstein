import Cartan.Lib.CompactBufferedRayStability
import Cartan.Lib.RoundBufferedGraphReader

noncomputable section

open Function Set Filter Topology Metric
open scoped ContDiff

namespace Cartan.RoundCompactRaySelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Round FoldedGateNormalChart RoundBufferedGraphReader CompactBufferedRayStability

variable {Site : Type*} [TopologicalSpace Site] [CompactSpace Site]
variable {dim : ℕ} {base : Set (Sphere (dim+5))} {normal : Vec (dim+6) → Vec (dim+6)}

theorem select (signed : SignedHypersurface dim base normal)
    (path velocity : Site × ℝ → Vec (dim+6)) (pathCont : Continuous path) (velCont : Continuous velocity)
    (rate : ∀ site amount, HasDerivAt (fun t => path (site,t)) (velocity (site,amount)) amount)
    (unit : ∀ site, ‖path site‖ = 1) (height : Site → ℝ) (heightCont : Continuous height)
    {bound buffer lower tolerance : ℝ} (margin : bound < buffer) (pos : 0 < lower) (tol : 0 < tolerance)
    (bounded : ∀ site, |height site| ≤ bound) (center : ∀ site, path (site,height site) ∈ inSpace base)
    (unique : ∀ site amount, |amount| ≤ buffer → path (site,amount) ∈ inSpace base → amount = height site) :
    ∃ radius > (0:ℝ), ∀ offset : Vec (dim+6) → ℝ, ContDiff ℝ ∞ offset → SmallJet dim base 2 radius offset →
      ∀ site, lower ≤ |inner ℝ (normal (path (site,height site))) (velocity (site,height site))| →
        ∃ root, |root| ≤ buffer ∧ |root-height site| ≤ tolerance ∧ ∀ amount, |amount| ≤ buffer →
          (path (site,amount) ∈ inSpace (graph base normal offset) ↔ amount = root) := by
  obtain ⟨reader⟩ := exists_data signed
  let shift := fun pair : Site × ℝ => (pair.1,height pair.1 + pair.2)
  have shCont : Continuous shift := continuous_fst.prodMk ((heightCont.comp continuous_fst).add continuous_snd)
  let point := path ∘ shift
  let speed := velocity ∘ shift
  let atZero := fun site : Site => (site,(0:ℝ))
  have zCont : Continuous atZero := continuous_id.prodMk continuous_const
  have inBase (site : Site) : point (site,0) ∈ inSpace base := by simpa [point,shift] using center site
  let slope := fun pair => fderiv ℝ reader.level (point pair) (speed pair)
  let footVel := fun pair => fderiv ℝ reader.foot (point pair) (speed pair)
  have levelReg (pair : Site × ℝ) (hp : point pair ∈ reader.region) := reader.regular _ hp (unit (shift pair))
  have slopeCont (site : Site) : ContinuousAt slope (site,0) := by
    have sm := (levelReg _ (reader.contains (inBase site))).1
    exact ((sm.fderiv_right (m := ∞) (by simp)).continuousAt.comp (f := point)
      (pathCont.comp shCont).continuousAt).clm_apply (velCont.comp shCont).continuousAt
  have footCont (site : Site) : ContinuousAt footVel (site,0) := by
    have sm := (levelReg _ (reader.contains (inBase site))).2.1
    exact ((sm.fderiv_right (m := ∞) (by simp)).continuousAt.comp (f := point)
      (pathCont.comp shCont).continuousAt).clm_apply (velCont.comp shCont).continuousAt
  obtain ⟨c,vc⟩ := isCompact_univ.exists_bound_of_continuousOn (f := footVel ∘ atZero)
    (fun site _ => ((footCont site).comp (f := atZero) zCont.continuousAt).continuousWithinAt)
  let C := max c 0 + 1
  have cPos : 0 < C := by dsimp [C]; linarith [le_max_right c 0]
  obtain ⟨strip,sp,band⟩ := uniform_band (property := fun pair => point pair ∈ reader.region ∧
      |slope pair - slope (pair.1,0)| < lower/4 ∧ ‖footVel pair‖ < C) (by
    intro site
    have inRegion := (pathCont.comp shCont).continuousAt.eventually (reader.opened.mem_nhds (reader.contains (inBase site)))
    have side : ContinuousAt (fun pair : Site × ℝ => slope (pair.1,0)) (site,0) :=
      (slopeCont site).comp (x := (site,(0:ℝ))) (f := fun pair : Site × ℝ => (pair.1,0)) (continuousAt_fst.prodMk continuousAt_const)
    have change := ((slopeCont site).sub side).abs.eventually_lt (g := fun _ : Site × ℝ => lower/4) continuousAt_const
      (by simpa only [Pi.sub_apply,sub_self,abs_zero] using (show (0:ℝ) < lower/4 by positivity))
    have feet := (footCont site).norm.eventually_lt continuousAt_const
      (show ‖footVel (site,0)‖ < C from (vc site (mem_univ _)).trans_lt (by dsimp [C]; linarith [le_max_left c 0]))
    exact inRegion.and (change.and feet))
  let size := min strip (min tolerance (buffer-bound))
  have sizePos : 0 < size := lt_min sp (lt_min tol (sub_pos.mpr margin))
  have stripLe : size ≤ strip := min_le_left ..
  have tolLe : size ≤ tolerance := (min_le_right ..).trans (min_le_left ..)
  have marginLe : size ≤ buffer-bound := (min_le_right ..).trans (min_le_right ..)
  let far := (univ ×ˢ Icc (-buffer) buffer) ∩ {pair : Site × ℝ | size ≤ |pair.2 - height pair.1|}
  have farCompact : IsCompact far := (isCompact_univ.prod isCompact_Icc).inter_right
    (isClosed_le continuous_const (continuous_snd.sub (heightCont.comp continuous_fst)).abs)
  have outside : inSpace base ⊆ (path '' far)ᶜ := by
    rintro _ member ⟨⟨site,amount⟩,⟨⟨_,ha⟩,gap⟩,rfl⟩
    have same := unique site amount (abs_le.mpr ha) member
    change size ≤ |amount-height site| at gap
    rw [same,sub_self,abs_zero] at gap
    exact sizePos.not_ge gap
  obtain ⟨sep,sepPos,separates⟩ := (RoundVar.inSpace_isCompact signed.closed.2.1).exists_thickening_subset_open
    (farCompact.image pathCont).isClosed.isOpen_compl outside
  let radius := min reader.width (min sep (min (lower / (4*C)) (lower/2*size)))
  have rpos : 0 < radius := lt_min reader.positive (lt_min sepPos (lt_min (by positivity) (by positivity)))
  have rwidth : radius ≤ reader.width := min_le_left ..
  have rsep : radius ≤ sep := (min_le_right ..).trans (min_le_left ..)
  have rsmall : radius ≤ min (lower/(4*C)) (lower/2*size) := (min_le_right ..).trans (min_le_right ..)
  have coeff : radius * C ≤ lower/4 := by
    have key := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (rsmall.trans (min_le_left ..))
    linarith
  refine ⟨radius,rpos,?_⟩
  intro offset smooth jet site transverse
  have short (x) (hx : x ∈ inSpace base) := (jet_bounds jet hx).1.trans_le rwidth
  have nearby {x} (member : x ∈ inSpace (graph base normal offset)) : x ∈ thickening sep (inSpace base) := by
    obtain ⟨target,⟨y,hy,placed⟩,rfl⟩ := member
    obtain ⟨uy,perp⟩ := RoundVar.unitNormal_at signed.closed.2.2 signed.unit hy
    apply Metric.mem_thickening_iff.mpr
    refine ⟨y,hy,?_⟩
    rw [dist_eq_norm,← placed]
    exact (NormalTube.dist_normalPoint_le (RoundVar.norm_of_mem_inSpace hy) uy perp _).trans_lt
      ((jet_bounds jet hy).1.trans_le rsep)
  let field := fun t : ℝ => reader.level (point (site,t)) - offset (reader.foot (point (site,t)))
  have info {t : ℝ} (ht : |t| ≤ size) := band site t (ht.trans stripLe)
  have steep : lower ≤ |slope (site,0)| := by
    change lower ≤ |fderiv ℝ reader.level (point (site,0)) (speed (site,0))|
    rw [reader.differential _ (inBase site)]
    simpa [point,speed,shift] using transverse
  have smallZero : |field 0| < lower/2*size := by
    dsimp only [field]
    rw [reader.zero _ (inBase site),zero_sub,abs_neg]
    exact (jet_bounds jet (levelReg _ (info (by simpa using sizePos.le : |(0:ℝ)| ≤ size)).1).2.2).1.trans_le
      (rsmall.trans (min_le_right ..))
  have localEq {t : ℝ} (ht : |t| ≤ size) : point (site,t) ∈ inSpace (graph base normal offset) ↔ field t = 0 :=
    (reader.detects _ (info ht).1 (unit _) offset short).trans sub_eq_zero.symm
  obtain ⟨step,stepIn,vanishes,only⟩ := interval_root pos sizePos steep smallZero (by
    intro t ht
    obtain ⟨inRegion,close,footBound⟩ := info (abs_le.mpr ht)
    obtain ⟨lev,foot,footIn⟩ := levelReg _ inRegion
    have speedAt : HasDerivAt (fun b => point (site,b)) (speed (site,t)) t := by
      change HasDerivAt (fun b : ℝ => path (site,height site+b)) (velocity (site,height site+t)) t
      simpa only [Function.comp_def,one_smul] using (rate site (height site+t)).scomp t ((hasDerivAt_id t).const_add (height site))
    have levelRate := (lev.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t speedAt
    have footRate := (foot.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t speedAt
    have pertRate := (smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t footRate
    have combined : HasDerivAt field (slope (site,t) - fderiv ℝ offset (reader.foot (point (site,t))) (footVel (site,t))) t := levelRate.sub pertRate
    refine ⟨combined.differentiableAt,?_⟩
    rw [combined.deriv,sub_right_comm]
    apply (abs_sub _ _).trans
    change |slope (site,t) - slope (site,0)| + ‖fderiv ℝ offset (reader.foot (point (site,t))) (footVel (site,t))‖ ≤ _
    have est := (fderiv ℝ offset (reader.foot (point (site,t)))).le_opNorm (footVel (site,t))
    have bound' := mul_le_mul (jet_bounds jet footIn).2.le footBound.le (norm_nonneg _) rpos.le
    linarith)
  refine ⟨height site+step, (abs_add_le ..).trans (by linarith [bounded site,abs_le.mpr stepIn]),
    by simpa only [add_sub_cancel_left] using (abs_le.mpr stepIn).trans tolLe,?_⟩
  intro amount allowed
  constructor
  · intro member
    have localBand : |amount-height site| ≤ size := by
      by_contra! off
      exact separates (nearby member) ⟨(site,amount),⟨⟨trivial,abs_le.mp allowed⟩,off.le⟩,rfl⟩
    have zero := (localEq localBand).mp (by simpa only [point,shift,comp_apply,add_sub_cancel] using member)
    have eqn := only _ (abs_le.mp localBand) zero
    linarith
  · rintro rfl
    exact (localEq (abs_le.mpr stepIn)).mpr vanishes

end Cartan.RoundCompactRaySelection
