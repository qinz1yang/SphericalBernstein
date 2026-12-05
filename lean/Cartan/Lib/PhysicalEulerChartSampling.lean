import Cartan.Lib.PhysicalEulerFiberFormula
import Cartan.Lib.HolderLinearSampling

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Cartan.PhysicalEulerChartSampling

open Set Filter DivergenceJets PhysicalDistanceHomotopy PhysicalDistanceSchauder PhysicalHolderJetBounds
open PhysicalHolderAmbient HolderFieldCalculus HolderLinearSampling PhysicalEulerFiberFormula
open DifferentialGeometry.Analysis.Schauder
open scoped ContDiff NNReal Topology

variable {dim axial : ℕ}

theorem graph_holder (chart : Vec dim → Vec (axial+6)) (reg : ContDiff ℝ 3 chart) (h : Ambient axial 2) :
    LocalHolder 2 (1/8) (valueMap h ∘ chart) univ := by
  have hj := jetBound_norm h
  have outer : LocalHolder 2 (1/8) (valueMap h) univ :=
    ⟨hj.regular, fun _ _ _ => ⟨_, fun x _ y _ => hj.holder x (mem_univ _) y (mem_univ _)⟩⟩
  have inner : LocalHolder 2 (1/8) chart univ := localHolder_of_succ isOpen_univ (by norm_num) (by norm_num) reg.contDiffOn
  exact isLocallyHolderCk_comp _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) isOpen_univ isOpen_univ
    (mapsTo_univ ..) (Or.inl (by decide)) inner.1 inner.2 outer.1 outer.2

theorem data_family (chart normalField : Vec dim → Vec (axial+6)) (reg : ContDiff ℝ 3 chart)
    (normalReg : ContDiff ℝ 3 normalField) {loc : Vec (axial+6) → Vec dim} {constant : ℝ≥0}
    (lip : LipschitzWith constant loc) {compact : Set (Vec dim)} (compactness : IsCompact compact)
    (inside : ∀ x, loc x ∈ compact) :
    ∃ data : ℝ × Ambient axial 2 → Fields (Vec (axial+6)) (Data dim (axial+6)), ContDiff ℝ ∞ data ∧
      ∀ p x, let args := arguments chart normalField p.1 (valueMap p.2 ∘ chart)
             data p x = (args (loc x), fderiv ℝ args (loc x)) := by
  letI : CompleteSpace (Timed dim (axial+6)) := inferInstance
  letI : CompleteSpace (Vec dim →L[ℝ] Timed dim (axial+6)) := inferInstance
  let Param := ℝ × (ℝ × Ambient axial 2)
  let scalar : Param →L[ℝ] ℝ := ContinuousLinearMap.fst ..
  let time : Param →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (Ambient axial 2)).comp (ContinuousLinearMap.snd ..)
  let height : Param →L[ℝ] Ambient axial 2 := (ContinuousLinearMap.snd ℝ ℝ (Ambient axial 2)).comp (ContinuousLinearMap.snd ..)
  let eval (x : Vec dim) : Param →L[ℝ] ℝ := (evaluation (chart x)).comp height
  have graphReg (p : Param) : LocalHolder 2 (1/8) (fun x => eval x p) univ := graph_holder chart reg (height p)
  let grad (x : Vec dim) := (InnerProductSpace.toDual ℝ (Vec dim)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp <|
    derivativeEval eval x fun p => (contDiffOn_univ.mp (graphReg p).1).differentiable (by decide) x
  let lin (x : Vec dim) : Param →L[ℝ] Timed dim (axial+6) := time.prod <|
    (scalar.smulRight (geometry chart normalField x)).prod ((eval x).prod (grad x))
  have geoReg : ContDiff ℝ 2 (geometry chart normalField) :=
    ((reg.of_le (by decide)).prodMk (normalReg.of_le (by decide))).prodMk
      ((reg.fderiv_right (by decide)).prodMk (normalReg.fderiv_right (by decide)))
  have linHolder (p : Param) : LocalHolder 1 (1/8) (fun x => lin x p) univ := by
    have jets := localHolder_firstJet (order := 1) isOpen_univ (by norm_num) (by norm_num) (graphReg p)
    have fiber := localHolder_smooth_comp (transform := Prod.snd) isOpen_univ isOpen_univ (mapsTo_univ ..)
      (by norm_num) (by norm_num) jets contDiffOn_snd
    have geom : LocalHolder 1 (1/8) (fun x => scalar p • geometry chart normalField x) univ :=
      localHolder_of_succ isOpen_univ (by norm_num) (by norm_num) (geoReg.const_smul (scalar p)).contDiffOn
    have tim : LocalHolder 1 (1/8) (fun _ : Vec dim => time p) univ :=
      localHolder_of_succ isOpen_univ (by norm_num) (by norm_num) contDiffOn_const
    exact localHolder_prod isOpen_univ tim (localHolder_prod isOpen_univ geom fiber)
  let full (x : Vec dim) := (lin x).prod (derivativeEval lin x fun p =>
    (contDiffOn_univ.mp (linHolder p).1).differentiable (by decide) x)
  have fullHolder (p : Param) : LocalHolder 0 (1/8) (fun x => full x p) univ := by
    have deriv := ((isLocallyHolderCk_succ_iff_fderiv dim _ 0 (1/8) (fun x => lin x p) univ isOpen_univ).1.1 (linHolder p)).2
    exact localHolder_prod isOpen_univ (localHolder_of_succ isOpen_univ (by norm_num) (by norm_num) (linHolder p).1) deriv
  let packed := sampleLinear full lip compactness inside fullHolder
  let take (p : ℝ × Ambient axial 2) : Param := (1,p)
  refine ⟨packed ∘ take, packed.contDiff.comp (contDiff_const.prodMk contDiff_id), ?_⟩
  intro p x
  have fixed (y : Vec dim) : lin y (take p) = arguments chart normalField p.1 (valueMap p.2 ∘ chart) y := by
    change (p.1, (1:ℝ) • geometry chart normalField y, _, _) = (p.1, geometry chart normalField y, _, _)
    rw [one_smul]
    rfl
  rw [Function.comp_apply, show packed (take p) x = _ from sampleLinear_apply full lip compactness inside fullHolder (take p) x]
  change (lin (loc x) (take p), fderiv ℝ (fun y => lin y (take p)) (loc x)) = _
  rw [fixed, funext fixed]

def ambientRep {center : PhysicalCenter} {order : ℕ} (space : TraceSpace axial center order) :
    space.Carrier →L[ℝ] Ambient axial order := by
  let cap := space.extensionBound.choose
  let bounded := space.extensionBound.choose_spec.2
  let packValue (v : space.Carrier) : Ambient axial order := ⟨space.rep v, by
    obtain ⟨found, eq, _⟩ := ambient_of_jetBound (bounded v)
    exact (eq : found.val = space.rep v) ▸ found.property⟩
  let linear : space.Carrier →ₗ[ℝ] Ambient axial order :=
    {toFun := packValue
     map_add' := fun v w => contDiffHolderSpace_ext (congrFun (space.rep.map_add v w))
     map_smul' := fun c v => contDiffHolderSpace_ext (congrFun (space.rep.map_smul c v))}
  apply linear.mkContinuous ((order + 2 : ℝ) * cap)
  intro v
  exact (norm_le_jetBound (packValue v) (bounded v)).trans_eq (mul_assoc ..).symm

theorem ambientRep_eq {center : PhysicalCenter} {order : ℕ} (space : TraceSpace axial center order) (v : space.Carrier) :
    valueMap (ambientRep space v) = space.rep v := rfl

end Cartan.PhysicalEulerChartSampling
