import Cartan.Lib.FoldedTestPackedPath
import Cartan.Lib.FoldedEndpointOrbitTangents
import Cartan.Lib.FoldedFocalGateSlopes

noncomputable section

open Set Filter Function Topology
open scoped ContDiff Matrix.Norms.Frobenius

set_option maxHeartbeats 1300000

namespace Cartan.FoldedFocalMeridianCoordinates

open Folded SharpContinuation FoldedCenterPreparation FoldedBindingContactGerms FoldedFocalGateSlopes
open FoldedAngularReflectionLaw FoldedTraceMotion FoldedTestPackedPath FoldedPhysicalParallelCoordinates
open FoldedSignedParallelCoordinates FoldedSignedAxialSlice FoldedCompactChartRecovery

abbrev Input := (ℝ × ℝ) × ℝ

def logInput (point : Input) : Parameter := (timeAxis point.1.1, point.1.2, point.2)

def tubeMap (data : MovingData) (rows : BandRows) (param : ℝ) : Input → Vec 4 :=
  packedChart data rows param ∘ logInput

theorem logInput_smooth : ContDiff ℝ ∞ logInput :=
  (axis_smooth.comp (contDiff_fst.comp contDiff_fst)).prodMk ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)

theorem logInput_rank (point : Input) : Injective (fderiv ℝ logInput point) := by
  let read := fun arg : Parameter => ((FoldedEndpointRadialWeights.logRadius arg.1, arg.2.1), arg.2.2)
  have left : read ∘ logInput = id := by funext arg; simp [read, logInput, log_axis]
  have inside := axis_inside point.1.1
  have pos : 0 < 1 - (logInput point).1 ^ 2 := by
    change 0 < 1 - timeAxis point.1.1 ^ 2
    linarith [timeAxis_sq point.1.1, (FoldedSquareInverse.logSquare_mem point.1.1).2]
  have rpos := Real.sqrt_pos.mpr pos
  have nz := (div_pos inside.1 rpos).ne'
  have dn : (logInput point).1 / √(1 - (logInput point).1 ^ 2) ≠ 0 := nz
  have readD : DifferentiableAt ℝ read (logInput point) := by
    unfold read FoldedEndpointRadialWeights.logRadius; fun_prop (disch := first | assumption | positivity)
  have derivEq := fderiv_comp point readD (logInput_smooth.differentiable (by simp) point)
  rw [left, fderiv_id] at derivEq
  exact (show Injective ((fderiv ℝ read (logInput point)) ∘ fderiv ℝ logInput point) by
    change Injective ((fderiv ℝ read (logInput point)).comp (fderiv ℝ logInput point))
    rw [← derivEq]; exact injective_id).of_comp

variable {data : MovingData} {param : ℝ} {rows : BandRows}

theorem tube_smooth (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (point : Input) (label : point.1.2 ∈ labels) : ContDiffAt ℝ ∞ (tubeMap data rows param) point :=
  (packed_smooth positive tube cap buffer (p := logInput point)
    ((timeAxis_sq point.1.1).trans_lt (FoldedSquareInverse.logSquare_mem _).2) label).comp point logInput_smooth.contDiffAt

theorem tube_rank (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (point : Input) (label : point.1.2 ∈ labels) (small : |point.2| ≤ 1/2^18) :
    Injective (fderiv ℝ (tubeMap data rows param) point) := by
  let pos := logInput point
  let frame := chart (signedAngular data rows)
  have bound : pos.1^2 < 1 := (timeAxis_sq point.1.1).trans_lt (FoldedSquareInverse.logSquare_mem _).2
  obtain ⟨smooth, rank⟩ := signed_chart_regular tube rows cap buffer pos bound label small
  have packD := (FoldedPhysicalCenterFrame.pack_smooth positive (p := frame pos) bound).differentiableAt (by simp)
  have frameD : DifferentiableAt ℝ frame pos := smooth.self_of_nhds.differentiableAt (by simp)
  change Injective (fderiv ℝ ((pack param ∘ frame) ∘ logInput) point)
  rw [fderiv_comp point (packD.comp pos frameD) (logInput_smooth.differentiable (by simp) point),
    fderiv_comp pos packD frameD]
  exact ((FoldedPhysicalCenterFrame.pack_injective_deriv (p := frame pos) positive bound).comp rank).comp (logInput_rank point)

theorem tube_reflect (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (time label height : ℝ) : tubeMap data rows param ((time,2*wall-label),height) =
      Mirror.wall.linear (tubeMap data rows param ((time,label),height)) := by
  have eqn := chart_image positive tube rows cap buffer .wall (p := logInput ((time,label),height))
    ((timeAxis_sq time).trans_lt (FoldedSquareInverse.logSquare_mem _).2)
  simpa only [tubeMap, comp_apply, logInput, action, axisImage, Mirror.swapAxis, Bool.false_eq_true,
    ite_false, Mirror.label, Mirror.labelOrigin, Mirror.sign, one_mul] using eqn

theorem fold_cases (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (site : ℝ × ℝ) (amount : ℝ) :
    tubeMap data rows param (site,amount) = tubeMap data rows param (foldedSite site,amount) ∨
    tubeMap data rows param (site,amount) = Mirror.wall.linear (tubeMap data rows param (foldedSite site,amount)) := by
  obtain ⟨time,angle⟩ := site
  rcases le_total angle wall with left | right
  · left
    have eq : foldedSite (time,angle) = (time,angle) := by simp [foldedSite,abs_of_nonpos (sub_nonpos.mpr left)]
    exact congrArg (fun base => tubeMap data rows param (base,amount)) eq.symm
  · right
    have eq : angle = 2*wall-(foldedSite (time,angle)).2 := by
      change angle = 2*wall-(wall - |angle-wall|); rw [abs_of_nonneg (sub_nonneg.mpr right)]; ring
    exact (congrArg (fun label => tubeMap data rows param ((time,label),amount)) eq).trans
      (tube_reflect positive tube cap buffer time (foldedSite (time,angle)).2 amount)

theorem tube_constant (site : ℝ × ℝ) (amount : ℝ) : tubeMap data rows param (site,amount) =
    meridian data rows param (fun _ _ => amount) site := by
  simp only [tubeMap, comp_apply, meridian, logInput, input, uncurry]

theorem folded_sample (height : Field ℝ) (site : ℝ × ℝ) :
    tubeMap data rows param (foldedSite site,reflectedHeight height site) = meridian data rows param height (foldedSite site) := by
  simp only [tubeMap, comp_apply, meridian, logInput, input, uncurry, reflectedHeight, foldedSite]

private theorem norm_fold {value folded : Vec 4} (cases : value = folded ∨ value = Mirror.wall.linear folded)
    (unit : ‖folded‖ = 1) : ‖value‖ = 1 := by
  rcases cases with rfl | rfl
  · exact unit
  · rw [Mirror.norm,unit]

attribute [local irreducible] tubeMap

theorem norm_near (positive : 0 < param) (tube : BufferedTube data param)
    (cap : SmoothCapRows (fittedRows data param) rows) (buffer : SectionBuffer (roundSection data rows))
    (time height : ℝ) : ∀ᶠ point in 𝓝 ((time,wall),height), ‖tubeMap data rows param point‖ = 1 := by
  have near := (continuous_fst (X := ℝ × ℝ) (Y := ℝ)).continuousAt (x := ((time,wall),height)) |>.tendsto.eventually (labels_near time)
  apply near.mono
  rintro ⟨site,amount⟩ hl
  apply norm_fold (fold_cases positive tube cap buffer site amount)
  rw [tube_constant]
  exact meridian_unit positive tube cap buffer (fun _ _ => amount) (foldedSite site) hl

theorem mirror_meridian {dim : ℕ} (axis : Vec dim) (point : Vec 4) : ∃ rotation : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    meridianPoint axis (Mirror.wall.linear point) = act rotation 1 (meridianPoint axis point) := by
  open Polar FoldedSpliceSpectralActions in
    obtain ⟨rotation, permutes⟩ := exists_rotation_permuting_diagonal (Equiv.swap (1 : Fin 3) 2)
    refine ⟨rotation, (coordinates dim).injective ?_⟩
    rw [coordinates_act]
    simp only [meridianPoint, LinearIsometryEquiv.apply_symm_apply]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change _ = WithLp.toLp 2 ((1 : Matrix _ _ ℝ).mulVec (point 2 • axis.ofLp))
      rw [Matrix.one_mulVec]; rfl
    · apply WithLp.ofLp_injective 2
      apply Prod.ext
      · apply Subtype.ext
        change (frame !₂[(Mirror.wall.linear point) 0,(Mirror.wall.linear point) 1,0,0,0]).val =
          rotation.val * (frame !₂[point 0,point 1,0,0,0]).val * rotation.val.transpose
        rw [section_frame_diagonal, section_frame_diagonal, permutes, ← mirror_group .wall]
        congr 1; funext index; rw [shift_eigen]; simp [wallGroup,unitSign]
      · rfl

theorem contains {dim : ℕ} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force time map} (solution : Solution dim (roundSection data rows) force time map height)
    (site : ℝ × ℝ) (label : site.2 ∈ labels) : FoldedEndpointOrbitTangents.ContainsOrbit (Round.inSpace (range map))
      (meridian data rows (parameter dim) height site) := by
  intro vector unit rotation
  let sample := meridian data rows (parameter dim) height site
  obtain ⟨beta,hb,equal⟩ := sample_beta positive tube buffer height site label
  have normOne := (FoldedGraphTargets.target_norm rotation vector unit sample).trans
    (meridian_unit positive tube cap buffer height site label)
  let point : Sphere (dim+5) := ⟨act rotation 1 (meridianPoint vector sample), mem_sphere_zero_iff_norm.mpr normOne⟩
  have orbit : point ∈ meridianOrbit dim (physicalAngularGraph (parameter dim) (roundSection data rows) height beta site.2) := by
    rw [equal]; exact ⟨vector,unit,rotation,rfl⟩
  have member : point ∈ graphRange dim (roundSection data rows) height := subset_closure ⟨beta,hb,site.2,label,orbit⟩
  exact ⟨point,solution.image.symm ▸ member,rfl⟩

theorem reflected_mem {dim : ℕ} (positive : 0 < parameter dim) (tube : BufferedTube data (parameter dim))
    (cap : SmoothCapRows (fittedRows data (parameter dim)) rows) (buffer : SectionBuffer (roundSection data rows))
    {height force time map} (solution : Solution dim (roundSection data rows) force time map height)
    {axis : Vec dim} (unit : ‖axis‖ = 1) (rad : ℝ) : ∀ᶠ site in 𝓝 (rad,wall),
      meridianPoint axis (tubeMap data rows (parameter dim) (site,reflectedHeight height site)) ∈ Round.inSpace (range map) := by
  apply (labels_near rad).mono
  intro site hl
  let amount := reflectedHeight height site
  let sample := tubeMap data rows (parameter dim) (foldedSite site,amount)
  have orbit : ∀ rotation, act rotation 1 (meridianPoint axis sample) ∈ Round.inSpace (range map) := by
    change ∀ rotation, act rotation 1 (meridianPoint axis (tubeMap data rows _ (foldedSite site,reflectedHeight height site))) ∈ _
    rw [folded_sample height site]
    exact contains positive tube cap buffer solution (foldedSite site) hl axis unit
  rcases fold_cases positive tube cap buffer site amount with eq | eq
  · have same : meridianPoint axis (tubeMap data rows (parameter dim) (site,amount)) = act 1 1 (meridianPoint axis sample) :=
      (congrArg (meridianPoint axis) eq).trans (FoldedOrbitSymmetries.act_identity _).symm
    rw [show meridianPoint axis (tubeMap data rows (parameter dim) (site,reflectedHeight height site)) = _ from same]
    exact orbit 1
  · obtain ⟨rotation, move⟩ := mirror_meridian axis sample
    have same := (congrArg (meridianPoint axis) eq).trans move
    rw [show meridianPoint axis (tubeMap data rows (parameter dim) (site,reflectedHeight height site)) = _ from same]
    exact orbit rotation

end Cartan.FoldedFocalMeridianCoordinates
