import ImplicitAtlas.Specs.Full.EQ.MixedComplex
import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Invariance
import ImplicitAtlas.Impl.Full.FA.RegularCounting.Basic

/-!
# EQ_CIRCLE_MIXED_DESCENT: the descent comparison statement of the mixed zig-zag

For a five-stage resolution zig-zag `zz` (Pardon §8.7, (8.7.44), (8.7.54)) the statement
`MixedDescentComparisonStatement zz` is equivalent to the trivial Kan condition together with
descent comparisons along the four horizontal maps.

The horizontal comparisons cannot be dropped: the trivial Kan condition constrains each of the five
diagrams separately, while the conclusion identifies their descents.
-/

noncomputable section
namespace ImplicitAtlas.Full.EQ.CircleMixedDescent

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.DgModule ImplicitAtlas.Full.FA.DescentAlgebra

universe uS uM

variable {Z : FA.SimpBase.{0}} {S : Type uS} [Ring S] {G : FA.GradedRingStr S}

/-- Lemma 7.7.5 for one projection: the degenerate-edge identity and boundary lifting give a
descended diagram which sends degenerate loops to the identity. -/
theorem exists_data {T : FA.SemiBase.{0}} (p : FA.SemiMap T Z.toSemiBase)
    (D : FA.DgNerveDiagram.{uS, 0, uM} T S G) (hp : FA.boundaryLifting p)
    (hD : DegenerateEdgeIdentity p D) :
    ∃ H : FA.H0Diagram.{uS, 0, uM} Z.toSemiBase S G,
      Nonempty (FA.DescentComparison p D H) ∧ DegTrivial H := by
  have hloop : ∀ (k : T.cell 1) (w : T.cell 0) (a : T.vertex k = w) (b : T.lastVertex k = w),
      (∃ v, p.app 1 k = degLoop Z v) →
      ChainHomotopic (edgeBetween D.toH0Diagram.obj D.toH0Diagram.edge k a b)
        (ChainMap.id (D.toH0Diagram.obj w)) := by
    rintro k w a b ⟨v, hv⟩
    have h : T.vertex k = T.lastVertex k := a.trans b.symm
    exact (loop_iff D.toH0Diagram.obj D.toH0Diagram.edge k h a b).mpr
      (hD k h (hv ▸ isDegenerate_degLoop Z v))
  obtain ⟨H, ⟨c⟩⟩ := exists_descent hp hloop
  exact ⟨H, ⟨toDescent c⟩, degTrivial_of_comparison hp hloop c⟩

/-- A horizontal comparison `h` along `u` gives a canonical isomorphism between the descended
diagrams which is compatible with the two descent comparisons through `h`. -/
theorem horizontal {T U : FA.SemiBase.{0}} (p : FA.SemiMap T Z.toSemiBase)
    (q : FA.SemiMap U Z.toSemiBase) (u : FA.SemiMap T U) (comm : q.comp u = p)
    (D : FA.DgNerveDiagram.{uS, 0, uM} T S G) (E : FA.DgNerveDiagram.{uS, 0, uM} U S G)
    (H K : FA.H0Diagram.{uS, 0, uM} Z.toSemiBase S G)
    (cD : FA.DescentComparison p D H) (cE : FA.DescentComparison q E K)
    (hp : FA.boundaryLifting p) (hH : DegTrivial H) (hK : DegTrivial K)
    (h : FA.DescentComparison u D E.toH0Diagram) :
    ∃ φ : FA.H0DiagramIso H K,
      MixedHorizontalCompatible p q u comm D E H K cD cE (fun v => (φ.vertexIso v).toFun) := by
  let compat : FA.H0DiagramIso D.toH0Diagram (E.toH0Diagram.pullback u) :=
    { vertexIso := h.vertexIso, edge_comm := h.edge_comm }
  have hπ : ∀ (n : ℕ) (τ : T.cell n), q.app n (u.app n τ) = p.app n τ :=
    fun n τ => congrArg (fun m : FA.SemiMap T Z.toSemiBase => m.app n τ) comm
  obtain ⟨φ, hφ, -⟩ := exists_unique_iso hp hH hK (ofDescent cD)
    ((ofDescent cE).reindex u hπ compat)
  refine ⟨φ, h, fun v => ?_⟩
  have e := (ofDescent cE).reindex_toFun u hπ compat v
  have key := hφ v
  rw [e] at key
  exact key

/-- **Pardon (8.7.44), (8.7.54)**: the mixed descent comparison statement holds exactly when the
five projections are trivial Kan fibrations with the degenerate-edge identity and the four
horizontal maps carry descent comparisons. -/
theorem proved {Z : FA.SimpBase.{0}} {S : Type uS} [Ring S] {G : FA.GradedRingStr S}
    (zz : MixedResolutionZigZag.{uS, uM} Z S G) :
    MixedDescentComparisonStatement zz ↔
      (MixedZigZagTrivialKanStatement zz ∧
        Nonempty (FA.DescentComparison zz.mapAToBase zz.diagA zz.diag.toH0Diagram) ∧
        Nonempty (FA.DescentComparison zz.mapAToB zz.diagA zz.diagB.toH0Diagram) ∧
        Nonempty (FA.DescentComparison zz.mapCToB zz.diagC zz.diagB.toH0Diagram) ∧
        Nonempty (FA.DescentComparison zz.mapCTo0 zz.diagC zz.diag0.toH0Diagram)) := by
  constructor
  · rintro ⟨hT, c, hc, -⟩
    obtain ⟨⟨hAbase, -⟩, ⟨hAB, -⟩, ⟨hCB, -⟩, ⟨hC0, -⟩⟩ := hc
    exact ⟨hT, ⟨hAbase⟩, ⟨hAB⟩, ⟨hCB⟩, ⟨hC0⟩⟩
  · rintro ⟨hT, ⟨hAbase⟩, ⟨hAB⟩, ⟨hCB⟩, ⟨hC0⟩⟩
    have hT' := hT
    obtain ⟨⟨hb, -, hd⟩, ⟨hbA, -, hdA⟩, ⟨hbB, -, hdB⟩, ⟨hbC, -, hdC⟩, ⟨hb0, -, hd0⟩⟩ := hT'
    obtain ⟨H, ⟨cH⟩, tH⟩ := exists_data zz.proj zz.diag hb hd
    obtain ⟨HA, ⟨cA⟩, tA⟩ := exists_data zz.projA zz.diagA hbA hdA
    obtain ⟨HB, ⟨cB⟩, tB⟩ := exists_data zz.projB zz.diagB hbB hdB
    obtain ⟨HC, ⟨cC⟩, tC⟩ := exists_data zz.projC zz.diagC hbC hdC
    obtain ⟨H0, ⟨c0⟩, t0⟩ := exists_data zz.proj0 zz.diag0 hb0 hd0
    obtain ⟨φA, kA⟩ := horizontal zz.projA zz.proj zz.mapAToBase zz.commA_left
      zz.diagA zz.diag HA H cA cH hbA tA tH hAbase
    obtain ⟨φAB, kAB⟩ := horizontal zz.projA zz.projB zz.mapAToB zz.commA_right
      zz.diagA zz.diagB HA HB cA cB hbA tA tB hAB
    obtain ⟨φCB, kCB⟩ := horizontal zz.projC zz.projB zz.mapCToB zz.commC_left
      zz.diagC zz.diagB HC HB cC cB hbC tC tB hCB
    obtain ⟨φC0, kC0⟩ := horizontal zz.projC zz.proj0 zz.mapCTo0 zz.commC_right
      zz.diagC zz.diag0 HC H0 cC c0 hbC tC t0 hC0
    exact ⟨hT,
      { H := H, HA := HA, HB := HB, HC := HC, H0 := H0
        comp := cH, compA := cA, compB := cB, compC := cC, comp0 := c0
        isoToA := φA.symm, isoAToB := φAB, isoBToC := φCB.symm, isoCTo0 := φC0
        isoTotal := ((φA.symm.trans φAB).trans φCB.symm).trans φC0
        cocycle_total := fun _ => chainHomotopic_refl _ },
      ⟨kA, kAB, kCB, kC0⟩, fun _ h => h⟩

end ImplicitAtlas.Full.EQ.CircleMixedDescent
end
