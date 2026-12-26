import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Compare

/-!
# XT3_FLOER_DESCENT: comparisons of dg-nerve diagrams and invariance (Pardon Lemmas 7.8.1–7.8.3)

A `DescentComparison` of a dg-nerve diagram is a `Comparison` of its `H⁰`-diagram.  Comparisons can
be moved along a map of resolutions which is compatible up to an isomorphism of `H⁰`-diagrams; the
three invariance lemmas are then instances of the uniqueness of descents.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.DescentAlgebra

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.DgModule

universe uT uT' uZ uS uM

variable {S : Type uS} [Ring S] {G : GradedRingStr S}

section Comparison

variable {T : SemiBase.{uT}} {T' : SemiBase.{uT'}} {X : SimpBase.{uZ}}

/-- A `DescentComparison` as a `Comparison` of the underlying `H⁰`-diagram. -/
def ofDescent {π : SemiMap T X.toSemiBase} {Htilde : DgNerveDiagram.{uS, uT, uM} T S G}
    {H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G} (c : DescentComparison π Htilde H) :
    Comparison π Htilde.toH0Diagram H where
  iso := c.vertexIso
  comm e := c.edge_comm e

/-- A `Comparison` of the underlying `H⁰`-diagram is a `DescentComparison`. -/
def toDescent {π : SemiMap T X.toSemiBase} {Htilde : DgNerveDiagram.{uS, uT, uM} T S G}
    {H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G} (c : Comparison π Htilde.toH0Diagram H) :
    DescentComparison π Htilde H where
  vertexIso := c.iso
  edge_comm e := c.comm e

lemma Comparison.isoAt_toFun {π : SemiMap T X.toSemiBase} {K : H0Diagram.{uS, uT, uM} T S G}
    {H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G} (c : Comparison π K H) (w : T.cell 0)
    {v : X.cell 0} (h : π.app 0 w = v) :
    (c.isoAt w h).toFun = (ChainMap.cast (congrArg H.obj h)).comp (c.iso w).toFun := by
  subst h
  exact (ChainMap.id_comp _).symm

/-- Move a comparison along a map `ι` of resolutions. -/
def Comparison.reindex {π : SemiMap T X.toSemiBase} {π' : SemiMap T' X.toSemiBase}
    {K : H0Diagram.{uS, uT, uM} T S G} {K' : H0Diagram.{uS, uT', uM} T' S G}
    {H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G} (c : Comparison π K H) (ι : SemiMap T' T)
    (hπ : ∀ (n : ℕ) (τ : T'.cell n), π.app n (ι.app n τ) = π'.app n τ)
    (compat : H0DiagramIso K' (K.pullback ι)) : Comparison π' K' H where
  iso w := (compat.vertexIso w).trans (c.isoAt (ι.app 0 w) (hπ 0 w))
  comm e := by
    have h1 : ChainHomotopic ((compat.vertexIso (T'.lastVertex e)).toFun.comp (K'.edge e))
        ((edgeBetween K.obj K.edge (ι.app 1 e) (app_vertex ι e).symm
          (app_lastVertex ι e).symm).comp (compat.vertexIso (T'.vertex e)).toFun) :=
      compat.edge_comm e
    have h2 := c.comm_at (ι.app 1 e) (app_vertex ι e).symm (app_lastVertex ι e).symm (hπ 1 e)
      (app_vertex π' e).symm (app_lastVertex π' e).symm (hπ 0 _) (hπ 0 _)
    show ChainHomotopic
      (((c.isoAt (ι.app 0 (T'.lastVertex e)) (hπ 0 _)).toFun.comp
        (compat.vertexIso (T'.lastVertex e)).toFun).comp (K'.edge e))
      ((edgeBetween H.obj H.edge (π'.app 1 e) (app_vertex π' e).symm
          (app_lastVertex π' e).symm).comp
        ((c.isoAt (ι.app 0 (T'.vertex e)) (hπ 0 _)).toFun.comp
          (compat.vertexIso (T'.vertex e)).toFun))
    rw [ChainMap.comp_assoc, ← ChainMap.comp_assoc (edgeBetween H.obj H.edge (π'.app 1 e) _ _)]
    refine chainHomotopic_trans (chainHomotopic_comp_left _ h1) ?_
    rw [← ChainMap.comp_assoc]
    exact chainHomotopic_comp_right h2 _

lemma Comparison.reindex_toFun {π : SemiMap T X.toSemiBase} {π' : SemiMap T' X.toSemiBase}
    {K : H0Diagram.{uS, uT, uM} T S G} {K' : H0Diagram.{uS, uT', uM} T' S G}
    {H : H0Diagram.{uS, uZ, uM} X.toSemiBase S G} (c : Comparison π K H) (ι : SemiMap T' T)
    (hπ : ∀ (n : ℕ) (τ : T'.cell n), π.app n (ι.app n τ) = π'.app n τ)
    (compat : H0DiagramIso K' (K.pullback ι)) (w : T'.cell 0) :
    ((c.reindex ι hπ compat).iso w).toFun =
      (ChainMap.cast (congrArg H.obj (hπ 0 w))).comp
        ((c.iso (ι.app 0 w)).toFun.comp (compat.vertexIso w).toFun) := by
  show (c.isoAt (ι.app 0 w) (hπ 0 w)).toFun.comp (compat.vertexIso w).toFun = _
  rw [c.isoAt_toFun, ChainMap.comp_assoc]

end Comparison

/-- The common form of Lemmas 7.8.1–7.8.3: the diagram `HB`, compared with `HtildeB`, is canonically
isomorphic to the diagram `HA`, compared with `HtildeA` and moved along `ι`. -/
theorem invariance {T : SemiBase.{uT}} {T' : SemiBase.{uT'}} {X : SimpBase.{0}}
    {πA : SemiMap T X.toSemiBase} {πB : SemiMap T' X.toSemiBase} (ι : SemiMap T' T)
    (hπ : ∀ {n : ℕ} (ρ : T'.cell n), πA.app n (ι.app n ρ) = πB.app n ρ)
    (hlift : boundaryLifting πB)
    {HtildeB : DgNerveDiagram.{uS, uT', uM} T' S G} {HtildeA : DgNerveDiagram.{uS, uT, uM} T S G}
    {HB HA : H0Diagram.{uS, 0, uM} X.toSemiBase S G}
    (cB : DescentComparison πB HtildeB HB) (cA : DescentComparison πA HtildeA HA)
    (hB : DegenerateEdgesTrivial HB) (hA : DegenerateEdgesTrivial HA)
    (compat : H0DiagramIso HtildeB.toH0Diagram (HtildeA.toH0Diagram.pullback ι)) :
    ∃ φ : H0DiagramIso HA HB,
      (∀ v : T'.cell 0,
        ChainHomotopic
          ((φ.vertexIso (πB.app 0 v)).toFun.comp
            ((ChainMap.cast (congrArg HA.obj (hπ v))).comp
              ((cA.vertexIso (ι.app 0 v)).toFun.comp (compat.vertexIso v).toFun)))
          (cB.vertexIso v).toFun) ∧
      (∀ ψ : H0DiagramIso HA HB,
        (∀ v : T'.cell 0,
          ChainHomotopic
            ((ψ.vertexIso (πB.app 0 v)).toFun.comp
              ((ChainMap.cast (congrArg HA.obj (hπ v))).comp
                ((cA.vertexIso (ι.app 0 v)).toFun.comp (compat.vertexIso v).toFun)))
            (cB.vertexIso v).toFun) →
        H0DiagramIso.Equiv φ ψ) := by
  set A := (ofDescent cA).reindex ι (fun n τ => hπ τ) compat with hAdef
  have hAfun : ∀ v : T'.cell 0, (A.iso v).toFun =
      (ChainMap.cast (congrArg HA.obj (hπ v))).comp
        ((cA.vertexIso (ι.app 0 v)).toFun.comp (compat.vertexIso v).toFun) :=
    fun v => (ofDescent cA).reindex_toFun ι (fun n τ => hπ τ) compat v
  obtain ⟨φ, hφ, huniq⟩ := exists_unique_iso hlift (degTrivial_of_degenerateEdgesTrivial hA)
    (degTrivial_of_degenerateEdgesTrivial hB) A (ofDescent cB)
  refine ⟨φ, fun v => ?_, fun ψ hψ => huniq ψ fun v => ?_⟩
  · rw [← hAfun]
    exact hφ v
  · rw [hAfun]
    exact hψ v

end ImplicitAtlas.Full.FA.DescentAlgebra
end
