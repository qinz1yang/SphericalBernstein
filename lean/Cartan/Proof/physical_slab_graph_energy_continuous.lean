import Cartan.Spec.physical_slab_graph_energy_continuous
import Cartan.Lib.PhysicalGraphChamberProfile

open Set
open Cartan.EuclidVar.Analysis.GeometricMeasure.Submanifold

namespace Cartan.Proof

open PhysicalSignedTube PhysicalChordGauge

set_option maxHeartbeats 800000 in
theorem physical_slab_graph_energy_continuous : Cartan.Spec.physical_slab_graph_energy_continuous := by
  intro dim center normal height tube heightOn short charts
  obtain ⟨parametrize, embedded, covers, _, normalSmooth, _⟩ := tube.parametrization
  let position (source : Sphere (dim + 4)) := (parametrize source).val
  have positionMem (source) : position source ∈ Round.inSpace (surface dim center) :=
    ⟨parametrize source, covers ▸ mem_range_self source, rfl⟩
  have positionCont : Continuous position :=
    continuous_subtype_val.comp embedded.contMDiff.continuous
  have normalCont : Continuous (fun source => normal (position source)) := normalSmooth.continuous
  have heightCont : Continuous (fun source => height (position source)) :=
    heightOn.comp_continuous positionCont positionMem
  let plot (foot : Vec (dim + 6)) := Round.normalPoint foot (normal foot) (height foot)
  have graphImage : graphSet dim center normal height = plot '' Round.inSpace (surface dim center) :=
    PhysicalShortGraphSymmetry.graph_vectors tube height
  let place (source : Sphere (dim + 4)) : graphSet dim center normal height :=
    ⟨plot (position source), graphImage.symm ▸ ⟨position source, positionMem source, rfl⟩⟩
  have plotCont : Continuous (fun source => plot (position source)) :=
    ((Real.continuous_cos.comp heightCont).smul positionCont).add
      ((Real.continuous_sin.comp heightCont).smul normalCont)
  have placeCont : Continuous place := plotCont.subtype_mk _
  have onto : Function.Surjective place := by
    rintro ⟨point, member⟩
    obtain ⟨_, ⟨base, baseMem, rfl⟩, placed⟩ := graphImage.subset member
    obtain ⟨source, hsource⟩ := (covers.symm ▸ baseMem : base ∈ range parametrize)
    refine ⟨source, Subtype.ext ?_⟩
    change plot (parametrize source).val = point
    rw [hsource]
    exact placed
  have projCont : Continuous (fun point : graphSet dim center normal height =>
      tangentProjectionT (graphSet dim center normal height) point.val) :=
    charts.2.tangentProjection_continuous
  have rayCont : Continuous (fun source => Round.normalDirection (position source)
      (normal (position source)) (height (position source))) :=
    ((Real.continuous_sin.comp heightCont).neg.smul positionCont).add
      ((Real.continuous_cos.comp heightCont).smul normalCont)
  have scaleCont : Continuous (fun source => (160 : ℝ) * height (position source)) :=
    continuous_const.mul heightCont
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply (Topology.IsQuotientMap.of_surjective_continuous onto placeCont).continuous_iff.mpr
  apply ((((projCont.comp placeCont).clm_apply rayCont).norm.pow 2).add (scaleCont.pow 2)).congr
  intro source
  change _ = energy dim center normal height (plot (position source))
  unfold energy
  rw [(PhysicalGraphChamberProfile.graph_injOn tube short).leftInvOn_invFunOn (positionMem source)]
  rfl

end Cartan.Proof
