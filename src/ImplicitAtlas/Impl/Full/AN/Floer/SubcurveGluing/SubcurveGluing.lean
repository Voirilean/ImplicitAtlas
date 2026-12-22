import ImplicitAtlas.Specs.Full.AN.Floer.SubcurveGluing
import ImplicitAtlas.Impl.Full.AN.Floer.SubcurvePieces.QuotientFibres
import ImplicitAtlas.Impl.Full.AN.Floer.SubcurvePieces.BlockMarking

/-! Pardon, Def. 10.3.2 (iii)–(v) and Appendix C.1.3–C.1.4. The canonical instance
`FloerSlices.subcurveGluing` of the marked subcurves `(C_α)_β`: the domain is the set of
parameters in `MarkRegion` (small gluing, extra marks smooth, retained, separated and unpaired),
and every field is read off from the earlier lemmas on the fibres of the glued quotient and on the
two ends of a block. No gluing existence, contraction or stabilization is used. -/

noncomputable section
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

namespace FloerSlices
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
  {u : FloerSmoothBuilding σ T p γminus γplus} {Dm : FloerMorseDeformation σ.Orbit p u.orbit st}
  {ι : Type} [Fintype ι] (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p)

/-- **The marked subcurves of the glued source** (Pardon C.1.4): the canonical instance of
`FloerSubcurveGluing`, on the domain `{z | S.MarkRegion D z}` of parameters. -/
def subcurveGluing : FloerSubcurveGluing S D where
  domain := {z | S.MarkRegion D z}
  domain_mem := fun _ hz => hz.mem
  origin_mem := S.markRegion_origin D
  small := fun _ hz => hz.small
  subcurve := fun z hz β =>
    {x | ∃ (q : T.Preimage) (hk : D.Kept (S.gluing D z hz.mem) q),
      q ∈ Dm.fit.subcurve T (S.block β) ∧
        Quotient.mk (D.sourceSetoid (S.gluing D z hz.mem)) ⟨q, hk⟩ = x}
  subcurve_image := fun _ _ _ _ => Iff.rfl
  endMark := fun z hz β s => Dm.blockEndClass D (S.gluing D z hz.mem) hz.mem.1 (S.block β) s
  endMark_eq := fun _ _ _ _ => rfl
  mark := fun z hz β a => S.markClass D z hz β a
  mark_eq := fun _ hz β a => ⟨hz.kept β a, rfl⟩
  endMark_mem := fun z hz β s =>
    ⟨Dm.blockEnd T (S.block β) s, Dm.blockEnd_kept D (S.gluing D z hz.mem) hz.mem.1 (S.block β) s,
      Dm.blockEnd_mem (S.block β) s, rfl⟩
  mark_mem := fun z hz β a =>
    ⟨S.movingMark D z β a, hz.kept β a, S.movingMark_mem D z β a, rfl⟩
  mark_injective := fun z hz β =>
    S.markClass_injective D z hz (D.gluingFibres _ hz.small) β
  mark_ne_endMark := fun z hz β a s h =>
    Dm.smooth_ne_blockEndClass D (S.gluing D z hz.mem) hz.mem.1
      (D.bubbleMatching _ hz.small) (D.gluingFibres _ hz.small) (S.block β) s
      (S.movingMark D z β a) (hz.kept β a) (hz.smooth β a) h
  endMark_injective := fun z hz β =>
    Dm.blockEndClass_injective D (S.gluing D z hz.mem) hz.mem.1
      (D.bubbleMatching _ hz.small) (D.gluingFibres _ hz.small) (S.block β)
  mark_smooth := fun _ hz β a => hz.smooth β a
  fibre_eq_iff := fun _ hz => (D.gluingFibres _ hz.small).eq_iff
  fibre_le_two := fun _ hz => (D.gluingFibres _ hz.small).le_two
  node_fibre := fun _ hz => (D.gluingFibres _ hz.small).node
  mainNode_fibre := fun _ hz => (D.gluingFibres _ hz.small).mainNode
  branchRel := fun z hz => T.neckRel (S.gluing D z hz.mem)
  branchRel_eq := fun _ _ => rfl
  branchRel_equiv := fun z hz => T.neckRel_equiv (S.gluing D z hz.mem)
  branchRel_origin := fun c c' => T.neckRel_zero _ rfl rfl c c'
  branchRel_block := fun z hz r _ _ h => Dm.neckRel_block (S.gluing D z hz.mem) hz.mem.1 r h

end FloerSlices
end ImplicitAtlas.Full.AN
