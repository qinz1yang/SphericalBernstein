import Cartan.Spec.compact_sheets_diagonal_extraction
import Cartan.Lib.BoundedSheetJetCompactness
import Cartan.Lib.SheetJetLimitCalculus
import Cartan.Lib.FoldedSheetWindowClosure

open Filter Set Metric Topology
open scoped ContDiff

namespace Cartan.Proof

open FoldedGateImages FoldedGateSheetLimits

theorem compact_sheets_diagonal_extraction : Cartan.Spec.compact_sheets_diagonal_extraction := by
  classical
  intro dim surfaces limit surfaceConv localSheets
  let sites := (limit : Set (Sphere (dim + 5)))
  choose window charts contains present bounds using fun site : sites => localSheets site.val site.property
  let region (site : sites) : Set (Sphere (dim + 5)) := Subtype.val ⁻¹' (window site).region
  have cover : sites ⊆ ⋃ site, region site := fun point member => mem_iUnion.mpr ⟨⟨point, member⟩, contains _⟩
  obtain ⟨atlas, finiteCover⟩ := limit.isCompact.elim_finite_subcover region
    (fun site => (window site).region_open.preimage continuous_subtype_val) cover
  obtain ⟨subseq, increasing, jets⟩ := BoundedSheetJetCompactness.subsequence
    (domain := ball (0 : Vec (dim + 4)) 2) isOpen_ball (convex_ball _ _)
    (fun site : atlas => charts site.val) (fun site => (present site.val).mono fun _ pres => pres.1)
    (fun site => bounds site.val)
  have conv := surfaceConv.comp increasing.tendsto_atTop
  refine ⟨subseq, increasing, conv, ?_⟩
  intro point member
  obtain ⟨site, covered⟩ := mem_iUnion.mp (finiteCover member)
  obtain ⟨included, inside⟩ := mem_iUnion.mp covered
  let sheet : atlas := ⟨site, included⟩
  choose jet jetConv using jets sheet
  have along := increasing.tendsto_atTop.eventually (present site)
  obtain ⟨chart, smooth, chartConv, equalJets⟩ := SheetJetLimitCalculus.identify
    (maps := fun index => charts site (subseq index)) isOpen_ball (along.mono fun _ pres => pres.1) jet jetConv
  refine ⟨window site, fun index => charts site (subseq index), chart, inside,
    FoldedSheetWindowClosure.presents conv along smooth chartConv, along, ?_⟩
  intro order
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
    ((jetConv order).congr_right (equalJets order).symm) _ (closedBall_subset_ball (by norm_num))
    (isCompact_closedBall _ _)

end Cartan.Proof
