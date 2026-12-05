import Cartan.Lib.CompactParameterInverse
import Cartan.Lib.EquatorStereographicPatches

noncomputable section

open Set Metric Filter Topology NormedSpace
open scoped ContDiff

namespace Cartan.Polar.Latitude

open Cartan.Round

set_option maxHeartbeats 500000 in

theorem deformation_height {dim : ℕ} {family : ℝ × Vec (dim + 6) → Vec (dim + 6)}
    (hdef : SignedDeformation (equator dim) family) :
    ∃ height : ℝ × Vec (dim + 6) → ℝ,
      (∀ point ∈ inSpace (equator dim), height (0, point) = 0) ∧
      (∀ point ∈ inSpace (equator dim), ContDiffAt ℝ ∞ height (0, point)) ∧
      (variedSurface (equator dim) family =ᶠ[𝓝 (0 : ℝ)] fun time =>
        graph (equator dim) (equatorUnitNormal dim) (fun point => height (time, point))) := by
  let radial := radialFamily family
  let proj := fun arg : ℝ × Vec (dim + 5) => front (radial arg)
  let move := fun arg : ℝ × Vec (dim + 5) => ‖arg.2‖ • NormedSpace.normalize (proj arg)
  let region := {x : Vec (dim + 5) | 1 / 2 ≤ ‖x‖} ∩ closedBall 0 2
  have hcompact : IsCompact region := (isCompact_closedBall _ _).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall) inter_subset_right
  have hne {x : Vec (dim + 5)} (hx : x ∈ region) : x ≠ 0 := by
    intro hz; have h := hx.1; norm_num [hz] at h
  have hinter {x : Vec (dim + 5)} (hx : ‖x‖ = 1) : x ∈ _root_.interior region := by
    apply mem_interior_iff_mem_nhds.mpr
    apply inter_mem
    · change ∀ᶠ y in 𝓝 x, (1 / 2 : ℝ) ≤ ‖y‖
      have hh : (1 / 2 : ℝ) < ‖x‖ := by rw [hx]; norm_num
      exact (continuousAt_const.eventually_lt continuous_norm.continuousAt hh).mono fun _ h => h.le
    · apply closedBall_mem_nhds_of_mem; simp [mem_ball_zero_iff, hx]
  have hrad {x : Vec (dim + 5)} (hx : x ≠ 0) : radial (0, x) = lift (NormedSpace.normalize x) :=
    hdef.1 _ (lift_mem (norm_normalize hx))
  have hproj {x : Vec (dim + 5)} (hx : x ≠ 0) : proj (0, x) = NormedSpace.normalize x := by
    change front (radial (0, x)) = _; rw [hrad hx, front_lift]
  have hinit {x : Vec (dim + 5)} (hx : x ≠ 0) : move (0, x) = x := by
    change ‖x‖ • NormedSpace.normalize (proj (0, x)) = x
    rw [hproj hx, normalize_normalize, norm_smul_normalize]
  have hps {x : Vec (dim + 5)} (hx : x ≠ 0) : ContDiffAt ℝ ∞ proj (0, x) :=
    front_smooth.contDiffAt.comp (f := radial) (0, x) (radialFamily_smooth hdef hx)
  have hpn {x : Vec (dim + 5)} (hx : x ≠ 0) : proj (0, x) ≠ 0 := by simpa [hproj hx] using hx
  have hms (x) (hx : x ∈ region) : ContDiffAt ℝ ∞ move (0, x) := by
    have hsnd : ContDiffAt ℝ ∞ (@Prod.snd ℝ (Vec (dim + 5))) (0, x) := contDiffAt_snd
    have hnorm := hsnd.norm ℝ (hne hx)
    have hdir := (normalize_smooth (hpn (hne hx))).comp (f := proj) (0, x) (hps (hne hx))
    exact hnorm.fun_smul hdir
  have hmid (x) (hx : x ∈ region) : (fun y => move (0, y)) =ᶠ[𝓝 x] id := by
    filter_upwards [isOpen_compl_singleton.mem_nhds (hne hx)] with y hy using hinit hy
  obtain ⟨inverse, hleft, hright⟩ := compact_parameter_inverse hcompact hms hmid
  let transformed := fun arg : ℝ × Vec (dim + 6) => (arg.1, front arg.2)
  let label := fun arg : ℝ × Vec (dim + 6) => (arg.1, inverse (transformed arg))
  let height := fun arg => Real.arcsin (scalar (radial (label arg)))
  have horigin {x : Vec (dim + 6)} (hx : x ∈ inSpace (equator dim)) : label (0, x) = (0, front x) :=
    Prod.ext rfl (hright _ (hinter (norm_front hx))).1
  have hrzero {x : Vec (dim + 6)} (hx : x ∈ inSpace (equator dim)) : radial (label (0, x)) = x := by
    rw [horigin hx, hrad (norm_ne_zero_iff.mp (by rw [norm_front hx]; norm_num)),
      normalize_eq_self_of_norm_eq_one (norm_front hx), lift_front hx]
  refine ⟨height, fun x hx => ?_, fun x hx => ?_, ?_⟩
  · change Real.arcsin (scalar (radial (label (0, x)))) = 0
    rw [hrzero hx, (mem_base.mp hx).2, Real.arcsin_zero]
  · have hi := (hright _ (hinter (norm_front hx))).2.1
    have ht : ContDiffAt ℝ ∞ transformed (0, x) := contDiffAt_fst.prodMk
      (front_smooth.contDiffAt.comp (f := Prod.snd) (0, x) contDiffAt_snd)
    have hl : ContDiffAt ℝ ∞ label (0, x) := contDiffAt_fst.prodMk (hi.comp (f := transformed) (0, x) ht)
    have hr : ContDiffAt ℝ ∞ radial (label (0, x)) := by
      rw [horigin hx]; apply radialFamily_smooth hdef; exact norm_ne_zero_iff.mp (by rw [norm_front hx]; norm_num)
    have hs : scalar (radial (label (0, x))) = 0 := (congrArg scalar (hrzero hx)).trans (mem_base.mp hx).2
    exact (Real.contDiffAt_arcsin (by rw [hs]; norm_num) (by rw [hs]; norm_num)).comp
      (f := fun arg => scalar (radial (label arg))) (0, x)
      (scalar_smooth.contDiffAt.comp (f := fun arg => radial (label arg)) _ (hr.comp (f := label) _ hl))
  · let unit := sphere (0 : Vec (dim + 5)) 1
    have hunit : IsCompact unit := isCompact_sphere _ _
    have hnz {x : Vec (dim + 5)} (hx : x ∈ unit) : x ≠ 0 := norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; norm_num)
    have hsurj := hunit.eventually_forall_of_forall_eventually (P := fun t x => move (t, inverse (t, x)) = x)
      (fun x hx => (hright x (hinter (mem_sphere_zero_iff_norm.mp hx))).2.2)
    have hreg := hunit.eventually_forall_of_forall_eventually (P := fun t x => proj (t, x) ≠ 0)
      (fun x hx => (hps (hnz hx)).continuousAt.eventually_ne (hpn (hnz hx)))
    obtain ⟨_, _, _, radius, hr, htime⟩ := hdef.2.2
    have hradius : ∀ᶠ time : ℝ in 𝓝 0, |time| < radius := continuous_abs.continuousAt.eventually_lt
      continuousAt_const (by simpa using hr)
    filter_upwards [hleft, hsurj, hreg, hradius] with time hlt hst hpt hrt
    have hsphere := (htime time hrt).1
    have hrunit {x : Vec (dim + 5)} (hx : x ∈ unit) : radial (time, x) = family (time, lift x) := by
      simp only [radial, radialFamily, normalize_eq_self_of_norm_eq_one (mem_sphere_zero_iff_norm.mp hx)]
    have hmove {x : Vec (dim + 5)} (hx : x ∈ unit) : move (time, x) = NormedSpace.normalize (proj (time, x)) := by
      simp only [move, mem_sphere_zero_iff_norm.mp hx, one_smul]
    have hmoveunit {x : Vec (dim + 5)} (hx : x ∈ unit) : move (time, x) ∈ unit := by
      exact mem_sphere_zero_iff_norm.mpr (by rw [hmove hx]; exact norm_normalize (hpt x hx))
    have hpre {x : Vec (dim + 5)} (hx : x ∈ unit) : inverse (time, x) ∈ unit := by
      let pre := inverse (time, x)
      have he : ‖pre‖ • NormedSpace.normalize (proj (time, pre)) = x := hst _ hx
      have hn : proj (time, pre) ≠ 0 := by intro hz; exact hnz hx (by simpa [hz] using he.symm)
      have he' := congrArg norm he
      apply mem_sphere_zero_iff_norm.mpr
      simpa [norm_smul, norm_normalize hn, mem_sphere_zero_iff_norm.mp hx] using he'
    have hposition {x : Vec (dim + 5)} (hx : x ∈ unit) :
        normalPoint (lift (move (time, x))) (equatorUnitNormal dim (lift (move (time, x))))
          (height (time, lift (move (time, x)))) = family (time, lift x) := by
      have he := hlt x (interior_subset (hinter (mem_sphere_zero_iff_norm.mp hx)))
      have hl : label (time, lift (move (time, x))) = (time, x) := by
        change (time, inverse (time, front (lift (move (time, x))))) = (time, x)
        rw [front_lift, he]
      have hrn : ‖radial (time, x)‖ = 1 := (congrArg norm (hrunit hx)).trans (hsphere _ (lift_mem (mem_sphere_zero_iff_norm.mp hx)))
      unfold height
      rw [hl, hmove hx, ← hrunit hx]
      exact normalPoint_latitude hrn (hpt x hx)
    apply congrArg (fun s : Set (Vec (dim + 6)) => Subtype.val ⁻¹' s)
    apply Set.ext
    intro target
    constructor
    · rintro ⟨p, hp, he⟩
      let x := front p
      have hx : x ∈ unit := mem_sphere_zero_iff_norm.mpr (norm_front hp)
      refine ⟨lift (move (time, x)), lift_mem (mem_sphere_zero_iff_norm.mp (hmoveunit hx)), ?_⟩
      exact (hposition hx).trans ((congrArg (fun p => family (time, p)) (lift_front hp)).trans he)
    · rintro ⟨p, hp, he⟩
      let x := front p
      have hx : x ∈ unit := mem_sphere_zero_iff_norm.mpr (norm_front hp)
      let pre := inverse (time, x)
      have hq : lift (move (time, pre)) = p := (congrArg lift (hst _ hx)).trans (lift_front hp)
      refine ⟨lift pre, lift_mem (mem_sphere_zero_iff_norm.mp (hpre hx)), ?_⟩
      exact (hposition (x := pre) (hpre hx)).symm.trans
        ((congrArg (fun q => normalPoint q (equatorUnitNormal dim q) (height (time, q))) hq).trans he)

end Cartan.Polar.Latitude
