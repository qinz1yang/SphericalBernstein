import Cartan.Proof.binding_disk_graph_sheet_window.Presents
import Cartan.Lib.OffBindingGraphBoxes

noncomputable section

open Set Metric Topology
open scoped ContDiff

namespace Cartan.BindingSheetLiftBox

open BindingSheetFrame OffBindingGraphBoxes

def place {rank : ℕ} (turn : Turn rank) (horizontal vertical : ℝ) (site : Vec (rank+5) × ℝ) :=
  lift turn (horizontal • site.1, vertical * site.2)

def reader {rank : ℕ} (turn : Turn rank) (horizontal vertical : ℝ) (point : Vec ((rank+1)+6)) :=
  (horizontal⁻¹ • (read turn point).1, (read turn point).2.2 / vertical)

theorem reader_smooth {rank : ℕ} (turn : Turn rank) (horizontal vertical : ℝ) :
    ContDiff ℝ ∞ (reader turn horizontal vertical) :=
  ((read_smooth turn).fst.const_smul _).prodMk ((read_smooth turn).snd.snd.div_const _)

theorem left_inverse {rank : ℕ} (turn : Turn rank) {horizontal vertical : ℝ} (hp : 0 < horizontal) (vp : 0 < vertical) :
    Function.LeftInverse (reader turn horizontal vertical) (place turn horizontal vertical) := by
  rintro ⟨base, value⟩
  simp only [reader, place, lift, read_pack, inv_smul_smul₀ hp.ne', mul_div_cancel_left₀ _ vp.ne']

theorem right_inverse {rank : ℕ} (turn : Turn rank) {horizontal vertical : ℝ} (hp : 0 < horizontal) (vp : 0 < vertical)
    {point : Vec ((rank+1)+6)} (unit : ‖point‖ = 1) (depth : 0 < (read turn point).2.1) :
    place turn horizontal vertical (reader turn horizontal vertical point) = point := by
  let coord := read turn point
  have sq := pack_norm turn coord.1 coord.2.1 coord.2.2
  rw [show pack turn coord.1 coord.2.1 coord.2.2 = point from pack_read .., unit] at sq
  have root : √(1 - ‖coord.1‖ ^ 2 - coord.2.2 ^ 2) = coord.2.1 := by
    rw [show 1 - ‖coord.1‖ ^ 2 - coord.2.2 ^ 2 = coord.2.1 ^ 2 by linarith, Real.sqrt_sq depth.le]
  have scalar (value : ℝ) : vertical * (value / vertical) = value := by field_simp
  simp only [place, reader, lift, smul_inv_smul₀ hp.ne', scalar]
  rw [root]; exact pack_read ..

private theorem derivative_injective {Base Ambient : Type*} [NormedAddCommGroup Base] [NormedSpace ℝ Base]
    [NormedAddCommGroup Ambient] [NormedSpace ℝ Ambient] {map : Base → Ambient} {recover : Ambient → Base} {base : Base}
    (left : Function.LeftInverse recover map) (reg : DifferentiableAt ℝ map base)
    (recoverReg : DifferentiableAt ℝ recover (map base)) : Function.Injective (fderiv ℝ map base) := by
  have eqn := congrArg (fun fn : Base → Base => fderiv ℝ fn base) left.comp_eq_id
  rw [fderiv_comp base recoverReg reg, fderiv_id] at eqn
  intro first second same
  have applyEq (vec : Base) := DFunLike.congr_fun eqn vec
  exact (applyEq first).symm.trans <| (congrArg (fderiv ℝ recover (map base)) same).trans (applyEq second)

def boxDomain (rank : ℕ) : Set (Vec (rank+5) × ℝ) := ball 0 4 ×ˢ Ioo (-2) 2

theorem short {rank : ℕ} {horizontal vertical : ℝ} (hp : 0 < horizontal) (vp : 0 < vertical)
    (hSmall : horizontal ≤ 1/8) (vSmall : vertical ≤ 1/4) {site : Vec (rank+5) × ℝ} (member : site ∈ boxDomain rank) :
    ‖horizontal • site.1‖ ≤ 1/2 ∧ |vertical * site.2| ≤ 1/2 := by
  have first := mem_ball_zero_iff.mp member.1
  have second : |site.2| < 2 := abs_lt.mpr member.2
  rw [norm_smul_of_nonneg hp.le, abs_mul, abs_of_pos vp]
  constructor
  · linarith [mul_lt_mul_of_pos_left first hp]
  · linarith [mul_lt_mul_of_pos_left second vp]

theorem place_facts {rank : ℕ} (turn : Turn rank) {horizontal vertical : ℝ} (hp : 0 < horizontal) (vp : 0 < vertical)
    (hSmall : horizontal ≤ 1/8) (vSmall : vertical ≤ 1/4) {site : Vec (rank+5) × ℝ} (member : site ∈ boxDomain rank) :
    ContDiffAt ℝ ∞ (place turn horizontal vertical) site ∧ ‖place turn horizontal vertical site‖ = 1 ∧
    0 < (read turn (place turn horizontal vertical site)).2.1 := by
  obtain ⟨first, second⟩ := short hp vp hSmall vSmall member
  have inside : (horizontal • site.1, vertical * site.2) ∈ closedBall 0 (1/2) :=
    mem_closedBall_zero_iff.mpr (by simpa only [Prod.norm_def, Real.norm_eq_abs, max_le_iff] using And.intro first second)
  have reg := (lift_smooth turn inside).comp (f := fun base : Vec (rank+5) × ℝ => (horizontal • base.1, vertical * base.2)) site (by fun_prop)
  have radicand := radicand_pos first second
  refine ⟨reg, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [place, lift, pack_norm, Real.sq_sqrt radicand.le]; ring
  · simpa only [place, lift, read_pack] using Real.sqrt_pos.mpr radicand

def box {rank : ℕ} (turn : Turn rank) {horizontal vertical : ℝ} (hp : 0 < horizontal) (vp : 0 < vertical)
    (hSmall : horizontal ≤ 1/8) (vSmall : vertical ≤ 1/4) : SphereBox (rank+1) where
  place := place turn horizontal vertical
  smooth := fun _ member => (place_facts turn hp vp hSmall vSmall member).1.contDiffWithinAt
  unit := fun _ member => (place_facts turn hp vp hSmall vSmall member).2.1
  rank := fun _ member => derivative_injective (left_inverse turn hp vp)
    ((place_facts turn hp vp hSmall vSmall member).1.differentiableAt (by simp))
    ((reader_smooth turn _ _).differentiable (by simp) _)
  injective := (left_inverse turn hp vp).injective.injOn

theorem section_patch {rank : ℕ} (turn : Turn rank) {horizontal vertical : ℝ} (hp : 0 < horizontal) (vp : 0 < vertical)
    (hSmall : horizontal ≤ 1/8) (vSmall : vertical ≤ 1/4) (surface : FoldedGateImages.Surface (rank+1))
    {height : Vec (rank+5) → ℝ} (regular : ContDiffOn ℝ ∞ height (ball 0 3))
    (bounded : ∀ base ∈ ball 0 3, |height base| ≤ 1)
    (equation : ∀ base ∈ ball 0 3, ∀ value ∈ Ioo (-2:ℝ) 2,
      place turn horizontal vertical (base,value) ∈ Round.inSpace (surface : Set _) ↔ value = height base) :
    Round.ParametrizesOn (Round.inSpace (surface : Set _)) ((box turn hp vp hSmall vSmall).sheet height) (ball 0 3) := by
  let put := place turn horizontal vertical
  let extract := reader turn horizontal vertical
  let chart (base : Vec (rank+5)) := put (base,height base)
  have readReg : ContDiff ℝ ∞ extract := reader_smooth ..
  have left : Function.LeftInverse extract put := left_inverse turn hp vp
  have reread (base) : extract (chart base) = (base,height base) := left _
  have first : Function.LeftInverse (Prod.fst ∘ extract) chart := fun base => congrArg Prod.fst (reread base)
  have ht {base : Vec (rank+5)} (inside : base ∈ ball 0 3) : height base ∈ Ioo (-2:ℝ) 2 :=
    abs_lt.mp ((bounded base inside).trans_lt (by norm_num))
  have site {base : Vec (rank+5)} (inside : base ∈ ball 0 3) : (base,height base) ∈ boxDomain rank :=
    ⟨ball_subset_ball (by norm_num) inside, ht inside⟩
  have reg {base : Vec (rank+5)} (inside : base ∈ ball 0 3) : ContDiffAt ℝ ∞ chart base :=
    (place_facts turn hp vp hSmall vSmall (site inside)).1.comp (g := put) (f := fun point => (point, height point)) base
      (contDiffAt_id.prodMk (regular.contDiffAt (isOpen_ball.mem_nhds inside)))
  have continuous : ContinuousOn chart (ball 0 3) := fun _ inside => (reg inside).continuousAt.continuousWithinAt
  refine ⟨isOpen_ball, fun _ inside => (reg inside).contDiffWithinAt, fun _ inside => derivative_injective first
    ((reg inside).differentiableAt (by simp)) (readReg.fst.differentiable (by simp) _), ?_, ?_⟩
  · apply Topology.IsEmbedding.of_comp continuous.domRestrict readReg.fst.continuous
    convert (Topology.IsEmbedding.subtypeVal (X := Vec (rank+5)) (p := fun x => x ∈ ball 0 3)) using 1
    exact funext fun base => first base.val
  let zone := extract ⁻¹' (ball 0 3 ×ˢ Ioo (-2:ℝ) 2) ∩ (fun point => (read turn point).2.1) ⁻¹' Ioi 0
  refine ⟨zone, ((isOpen_ball.prod isOpen_Ioo).preimage readReg.continuous).inter
    (isOpen_Ioi.preimage (read_smooth turn).continuous.snd.fst), ?_⟩
  change chart '' ball 0 3 = _
  ext point
  constructor
  · rintro ⟨base, inside, rfl⟩
    refine ⟨(equation base inside _ (ht inside)).mpr rfl, ?_, (place_facts turn hp vp hSmall vSmall (site inside)).2.2⟩
    change extract (chart base) ∈ ball 0 3 ×ˢ Ioo (-2:ℝ) 2; rw [reread]; exact ⟨inside,ht inside⟩
  · rintro ⟨member, loc, depth⟩
    have unit : ‖point‖ = 1 := by obtain ⟨sp,_,rfl⟩ := member; exact mem_sphere_zero_iff_norm.mp sp.property
    have restore : put (extract point) = point := right_inverse turn hp vp unit depth
    have info : extract point ∈ ball 0 3 ×ˢ Ioo (-2:ℝ) 2 := loc
    have putMem : put (extract point) ∈ Round.inSpace (surface : Set _) := restore.symm ▸ member
    have eqn := (equation (extract point).1 info.1 (extract point).2 info.2).mp putMem
    exact ⟨(extract point).1,info.1,by change put ((extract point).1, height _) = point; rw [← eqn]; exact restore⟩

end Cartan.BindingSheetLiftBox
