import Cartan.Lib.BindingSpeedCompactFrame
import Cartan.Lib.BindingSpeedRadialDivision
import Cartan.Lib.FoldedSpeedRayReflection

noncomputable section

open Set Filter Function Topology Real
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace Cartan.BindingSpeedQuotientModel

open Folded SharpContinuation FoldedCenterPreparation FoldedGateNormalChart FoldedGateSpeedTransfer
  FoldedSpeedRayTransversality BindingSpeedCompactJets BindingSpeedCompactFrame BindingSolutionNormalSecants

set_option maxHeartbeats 1200000
set_option maxRecDepth 4200

abbrev axis (size : ℕ) := Round.axis (0 : Fin (size+1))
abbrev origin (size : ℕ) := pole (axis size)
abbrev inputBox : Set Box := baseBox ×ˢ Icc (-(1/2^23 : ℝ)) (1/2^23)

def angular {param sectionMap point} (frame : Frame param sectionMap point) (arg : Box) (amount : ℝ) :=
  cos amount • frame.center arg.1 + sin amount • frame.normal arg.1

def chord {size : ℕ} {sectionMap point} (frame : Frame (parameter (size+1)) sectionMap point) (arg : Box) :=
  placement size (FoldedLogMeridianModel.insert (scale (parameter (size+1)) arg.1.1 • angular frame arg arg.2,
    displacement (parameter (size+1)) arg.1.1))

def turn {size : ℕ} {sectionMap point} (frame : Frame (parameter (size+1)) sectionMap point) (arg : Box) :=
  placement size (FoldedLogMeridianModel.insert (scale (parameter (size+1)) arg.1.1 • angular frame arg (arg.2+π/2),0))

def physical {size : ℕ} {sectionMap point} (frame : Frame (parameter (size+1)) sectionMap point) (arg : Box) :=
  origin size + arg.1.1 • chord frame arg

theorem regular_models {size : ℕ} {sectionMap} (hp : 0 < parameter (size+1)) (arg : Box)
    (frame : Frame (parameter (size+1)) sectionMap arg.1) :
    ContDiffAt ℝ 1 (chord frame) arg ∧ ContDiffAt ℝ 1 (turn frame) arg ∧ ContDiffAt ℝ 1 (physical frame) arg := by
  have rad : ContDiffAt ℝ 1 (fun other : Box => other.1.1) arg := contDiffAt_fst.comp arg contDiffAt_fst
  have sc := ((scale_smooth hp).of_le (m := 1) (by simp)).contDiffAt.comp arg rad
  have dp := ((displacement_smooth hp).of_le (m := 1) (by simp)).contDiffAt.comp arg rad
  have angularReg (amp : Box → ℝ) (reg : ContDiffAt ℝ 1 amp arg) :
      ContDiffAt ℝ 1 (fun other => angular frame other (amp other)) arg :=
    (reg.cos.smul (frame.centerReg.comp arg contDiffAt_fst)).add (reg.sin.smul (frame.normalReg.comp arg contDiffAt_fst))
  have first : ContDiffAt ℝ 1 (chord frame) arg := (placement size).toContinuousLinearMap.contDiff.contDiffAt.comp arg
    (FoldedLogMeridianModel.insert.contDiff.contDiffAt.comp arg ((sc.smul (angularReg _ contDiffAt_snd)).prodMk dp))
  have second : ContDiffAt ℝ 1 (turn frame) arg := (placement size).toContinuousLinearMap.contDiff.contDiffAt.comp arg
    (FoldedLogMeridianModel.insert.contDiff.contDiffAt.comp arg ((sc.smul (angularReg _ (contDiffAt_snd.add contDiffAt_const))).prodMk contDiffAt_const))
  exact ⟨first,second,contDiffAt_const.add (rad.smul first)⟩

theorem model_at {size : ℕ} {sectionMap point} (hp : 0 < parameter (size+1))
    (frame : Frame (parameter (size+1)) sectionMap point) (site : Plane) (amount : ℝ)
    (center : sectionSlice sectionMap site.1 site.2 = frame.center (base site))
    (normal : sliceNormal (sectionSlice sectionMap) site.1 site.2 = frame.normal (base site)) :
    physical frame (base site,amount) = physicalRay (size := size) sectionMap site amount ∧
    (base site).1 • turn frame (base site,amount) = deriv (physicalRay (size := size) sectionMap site) amount := by
  let param := parameter (size+1)
  let coord := (base site).1
  have ac : FoldedLogMeridianWeights.axis param site.1 = axial param coord := (weights hp site.1).1
  have rc : FoldedLogMeridianWeights.radius param site.1 = coord * scale param coord := (weights hp site.1).2.1
  have sam (angle : ℝ) : parallelSlice (sectionSlice sectionMap) site.1 site.2 angle = angular frame (base site,amount) angle := by
    simp only [angular,parallelSlice,center,normal]
  have poleEq : origin size = placement size (FoldedLogMeridianModel.insert ((0:Vec 3),1)) := by
    apply congrArg (meridianPoint (axis size))
    ext idx; fin_cases idx <;> rfl
  constructor
  · change origin size + coord • placement size (FoldedLogMeridianModel.insert (_,displacement param coord)) =
      placement size (FoldedLogMeridianModel.insert (FoldedLogMeridianWeights.radius param site.1 • parallelSlice _ _ _ amount,_))
    rw [poleEq,ac,rc,sam,← map_smul,← map_add,← map_smul,← map_add]
    congr 2
    apply Prod.ext
    · change (0:Vec 3) + coord • scale param coord • _ = _
      rw [zero_add,smul_smul]
    · exact displacement_identity hp coord
  · rw [(FoldedSpeedRayReflection.ray_derivative (size := size) sectionMap site amount).deriv]
    unfold turn
    rw [rc,sam,← map_smul,← map_smul]
    congr 2
    apply Prod.ext
    · exact smul_smul ..
    · exact smul_zero _

theorem endpoint_turn {size : ℕ} {sectionMap} (hp : 0 < parameter (size+1)) (arg : Box)
    (frame : Frame (parameter (size+1)) sectionMap arg.1) (zero : arg.1.1 = 0) :
    scalar (size+1) (turn frame arg) = √(parameter (size+1)) * cos arg.2 := by
  obtain ⟨point,normal⟩ := frame.endpoint zero
  have scalarPlace (vec : Vec 4) : scalar (size+1) (placement size vec) = vec 3 := by
    rw [scalar_blocks]
    change ((coordinates (size+1)) (meridianPoint _ vec)).snd.snd = vec 3
    simp only [meridianPoint,LinearIsometryEquiv.apply_symm_apply]; rfl
  rw [turn,scalarPlace]
  change (scale (parameter (size+1)) arg.1.1 • angular frame arg (arg.2+π/2)) 2 = _
  simp [angular,point,normal,zero,scale,axial,root,PiLp.smul_apply,PiLp.add_apply,Real.sin_add_pi_div_two]

theorem off_graph {height : Field ℝ} (cont : ContinuousOn (uncurry height) (univ ×ˢ labels))
    (arg : Box) (label : arg.1.2 ∈ closedLabels) (positive : 0 < arg.1.1)
    (off : height (-log arg.1.1) arg.1.2 ≠ arg.2) (field : Field ℝ) :
    Models (graph height) closedSites (uncurry field) arg (fun _ => 0) := by
  let allowed := {other : Box | other.1.2 ∈ closedLabels}
  let read := fun other : Box => (-log other.1.1,other.1.2)
  have readCont : ContinuousAt read arg := by dsimp [read]; fun_prop (disch := exact positive.ne')
  have valid {angle : ℝ} (hl : angle ∈ closedLabels) : angle ∈ labels := ⟨by linarith [hl.1,pi_pos],hl.2⟩
  have readHeight : ContinuousWithinAt (uncurry height ∘ read) allowed arg :=
    (cont (read arg) ⟨trivial, valid label⟩).comp readCont.continuousWithinAt (fun _ hl => ⟨trivial,valid hl⟩)
  have diff := (readHeight.sub (continuous_snd.continuousWithinAt (s := allowed) (x := arg))).tendsto
  have near : ∀ᶠ other in 𝓝[allowed] arg, (uncurry height ∘ read) other ≠ other.2 :=
    (diff.eventually_ne (sub_ne_zero.mpr off)).mono fun _ ne => sub_ne_zero.mp ne
  filter_upwards [eventually_nhdsWithin_iff.mp near] with other exclude
  intro site hit eqn
  subst other
  have impossible := exclude (show graph height site ∈ allowed from hit.2)
  exact False.elim (impossible (by simp [BindingSpeedCompactJets.graph,base,read,uncurry]))

attribute [local irreducible] roundSection FoldedLogMeridianModel.model

theorem quotient_model {size : ℕ} {data : MovingData} {rows : BandRows} {force phase map height}
    (hp : 0 < parameter (size+1)) (tube : BufferedTube data (parameter (size+1)))
    (cap : SmoothCapRows (fittedRows data (parameter (size+1))) rows) (buffer : SectionBuffer (roundSection data rows))
    (sol : Solution (size+1) (roundSection data rows) force phase map height)
    (gate : ClosedJet (parameter (size+1)) (roundSection data rows) height) {normal speed field}
    (signed : SignedHypersurface (size+1) (range map) normal)
    (rep : Represents (size+1) (roundSection data rows) height normal speed field)
    {normalExt : Vec (size+1+6) → Vec (size+1+6)} (normalReg : ContDiff ℝ 1 normalExt)
    (normalEq : ∀ vec ∈ Round.inSpace (range map), normalExt vec = normal vec)
    {speedQuot : ℝ × Vec (size+1+6) → ℝ} (speedReg : ContDiff ℝ 1 speedQuot)
    (speedEq : ∀ radius vector, origin size + radius • vector ∈ Round.inSpace (range map) →
      speed (origin size + radius • vector) = radius * speedQuot (radius,vector))
    (poleMem : origin size ∈ Round.inSpace (range map)) {coeff : ℝ} (nonzero : coeff ≠ 0)
    (read : ∀ vector, ⟪vector,normal (origin size)⟫_ℝ = scalar (size+1) vector * coeff)
    (arg : Box) (member : arg ∈ inputBox) (frame : Frame (parameter (size+1)) (roundSection data rows) arg.1) :
    ∃ quotient : Box → ℝ, ContDiffAt ℝ 1 quotient arg ∧ Models (graph height) closedSites (uncurry field) arg quotient := by
  let denom := fun other : Box => ⟪turn frame other,normalExt (physical frame other)⟫_ℝ
  let numerator := fun other : Box => speedQuot (other.1.1,chord frame other)
  obtain ⟨chordReg,turnReg,physReg⟩ := regular_models hp arg frame
  have denReg : ContDiffAt ℝ 1 denom arg := turnReg.inner ℝ (normalReg.contDiffAt.comp arg physReg)
  have numReg : ContDiffAt ℝ 1 numerator arg := speedReg.contDiffAt.comp arg ((contDiffAt_fst.comp arg contDiffAt_fst).prodMk chordReg)
  have inside : arg.1 ∈ baseBox := member.1
  let clock := -log arg.1.1
  by_cases possible : arg.1.1 = 0 ∨ height clock arg.1.2 = arg.2
  · have away : denom arg ≠ 0 := by
      by_cases hz : arg.1.1 = 0
      · have atPole : physical frame arg = origin size := by simp [physical,hz]
        change ⟪turn frame arg,normalExt (physical frame arg)⟫_ℝ ≠ 0
        rw [atPole,normalEq _ poleMem,read,endpoint_turn hp arg frame hz]
        have cosPos : 0 < cos arg.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith [member.2.1,Real.pi_gt_three], by linarith [member.2.2,Real.pi_gt_three]⟩
        exact mul_ne_zero (mul_ne_zero (sqrt_pos.mpr hp).ne' cosPos.ne') nonzero
      · let site : Plane := (clock,arg.1.2)
        have amount : uncurry height site = arg.2 := possible.resolve_left hz
        have baseEq : base site = arg.1 := Prod.ext (by simp [base,site,clock,exp_log (lt_of_le_of_ne inside.1.1 (Ne.symm hz))]) rfl
        have hl : site.2 ∈ closedLabels := inside.2
        have valid : site.2 ∈ labels := ⟨by linarith [hl.1,pi_pos],hl.2⟩
        obtain ⟨centerEq,normEq⟩ := frame.represents.self_of_nhds site ⟨trivial,hl⟩ baseEq
        have dataAt := model_at hp frame site arg.2 (by rw [baseEq]; exact centerEq) (by rw [baseEq]; exact normEq)
        have harg : (base site,arg.2) = arg := Prod.ext baseEq rfl
        rw [harg] at dataAt
        have mem := ray_member hp tube cap buffer sol (site := site) valid
        rw [amount,← dataAt.1] at mem
        have nz := positive_coefficient hp tube cap buffer sol gate signed site.1 hl
        change ⟪deriv (physicalRay (size := size) _ site) (uncurry height site),normal (physicalRay (size := size) _ site (uncurry height site))⟫_ℝ ≠ 0 at nz
        rw [amount,← dataAt.1,← dataAt.2,real_inner_smul_left,← normalEq _ mem] at nz
        exact (mul_ne_zero_iff.mp nz).2
    refine ⟨fun other => numerator other / denom other,numReg.div denReg away,?_⟩
    have near := continuous_fst.continuousAt (x := arg) |>.tendsto |>.eventually frame.represents
    filter_upwards [near,denReg.continuousAt.eventually_ne away] with other same denNe
    intro site hit eqn
    subst other
    let sample := graph height site
    let ray := physicalRay (size := size) (roundSection data rows) site
    let amp := uncurry height site
    have hl : site.2 ∈ labels := ⟨by linarith [hit.2.1,pi_pos],hit.2.2⟩
    obtain ⟨cs,ns⟩ := same site hit rfl
    obtain ⟨posEq,rateEq⟩ := model_at hp frame site amp cs ns
    have onSurface := ray_member hp tube cap buffer sol (site := site) hl
    rw [← posEq] at onSurface
    change physical frame sample ∈ Round.inSpace (range map) at onSurface
    have speedAt := speedEq (base site).1 (chord frame sample) onSurface
    have represented := FoldedSpeedRayReflection.rep_at rep site hl
    change speed (ray amp) = _ * ⟪deriv ray amp,normal (ray amp)⟫_ℝ at represented
    change physical frame sample = ray amp at posEq
    change (base site).1 • turn frame sample = deriv ray amp at rateEq
    change speed (physical frame sample) = (base site).1 * numerator sample at speedAt
    rw [← posEq,← rateEq,real_inner_smul_left,← normalEq _ onSurface,speedAt] at represented
    apply (eq_div_iff denNe).mpr
    apply mul_left_cancel₀ (exp_pos (-site.1)).ne'
    change (base site).1 * (uncurry field site * denom sample) = (base site).1 * numerator sample
    linear_combination -represented
  · have nonzeroRad := fun hz => possible (Or.inl hz)
    refine ⟨fun _ => 0,contDiffAt_const,off_graph sol.continuousHeight arg inside.2
      (lt_of_le_of_ne inside.1.1 (Ne.symm nonzeroRad)) (fun eqn => possible (Or.inr eqn)) field⟩

end Cartan.BindingSpeedQuotientModel
