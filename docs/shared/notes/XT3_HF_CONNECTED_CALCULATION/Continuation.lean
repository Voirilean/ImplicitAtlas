import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Assembly
import ImplicitAtlas.Impl.Full.FA.DescentAlgebra.Basic

/-!
# Continuation equivalences on contractible Kan bases

Derives `HF08ActualContinuation` for any MF model `V` over a contractible Kan simplicial base `Z`
whose descended `H⁰`-diagram sends degenerate 1-simplices to the identity up to chain homotopy.
-/

noncomputable section
open scoped Classical
namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation

open ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.FA.DescentAlgebra

section Continuation

private lemma skip_fin2_zero :
    skip (N := 1) (0 : Fin 2) = fun _ : Fin 1 => Fin.last 1 := by
  funext i; fin_cases i; rfl

private lemma skip_fin2_one :
    skip (N := 1) (1 : Fin 2) = fun _ : Fin 1 => (0 : Fin 2) := by
  funext i; fin_cases i; rfl

private lemma skip_fin3_eq_succAbove (i : Fin 3) :
    skip (N := 2) i = Fin.succAbove i := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

private lemma degenerateSimplex_isDegenerate (Z : SimpBase.{0}) (v : Z.cell 0) :
    IsDegenerate Z (degenerateSimplex Z v 1) :=
  ⟨0, Nat.zero_lt_one, fun _ => 0, monotone_const,
    fun i => ⟨0, (Fin.eq_zero i).symm⟩, v, rfl⟩

private lemma edgeBetween_degenerate_homotopic_id
    {Z : SimpBase.{0}} {S : Type} [Ring S] {G : GradedRingStr S}
    (H : H0Diagram.{0, 0, 0} Z.toSemiBase S G)
    (hdeg : DegenerateEdgesTrivial H)
    (e : Z.cell 1) (he : IsDegenerate Z e)
    (w : Z.cell 0) (h1 : Z.toSemiBase.vertex e = w) (h2 : Z.toSemiBase.lastVertex e = w) :
    DgModule.ChainHomotopic
      (edgeBetween H.obj H.edge e h1 h2)
      (DgModule.ChainMap.id (H.obj w)) := by
  have h0 := hdeg e (h1.trans h2.symm) he
  have haux : ∀ (a b : Z.cell 0) (ha : a = w) (hb : b = w)
      (f : DgModule.ChainMap (H.obj a) (H.obj b)),
      DgModule.ChainHomotopic
        ((DgModule.ChainMap.cast (congrArg H.obj (ha.trans hb.symm).symm)).comp f)
        (DgModule.ChainMap.id (H.obj a)) →
      DgModule.ChainHomotopic
        ((DgModule.ChainMap.cast (congrArg H.obj hb)).comp
          (f.comp (DgModule.ChainMap.cast (congrArg H.obj ha.symm))))
        (DgModule.ChainMap.id (H.obj w)) := by
    rintro a b rfl rfl f hf
    have hcast_id : DgModule.ChainMap.cast (rfl : H.obj b = H.obj b) = DgModule.ChainMap.id (H.obj b) :=
      DgModule.ChainMap.ext fun _ => rfl
    simpa only [hcast_id, DgModule.ChainMap.id_comp, DgModule.ChainMap.comp_id] using hf
  exact haux (Z.toSemiBase.vertex e) (Z.toSemiBase.lastVertex e) h1 h2 (H.edge e) h0

/-- Every pair of vertices in a contractible Kan simplicial base is connected by a 1-simplex
whose descended edge map is a chain homotopy equivalence, provided degenerate edges are
homotopic to the identity. -/
theorem hf08ActualContinuation_of_contractibleKan
    {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase}
    {H : Type} [Group H] {D : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
    {A : EquivariantCornerAtlas D} {oA : CornerAtlas.EquivariantCoherentOrientation D A}
    {Γ : GradedActionGroup H} {G : GradedRingStr (NovikovRing ℚ Γ)}
    (V : HF08MFModel Γ G D A oA)
    (hkan : ContractibleKan Z.toSemiBase)
    (hdeg : DegenerateEdgesTrivial V.descended)
    (w v : Z.cell 0) :
    HF08ActualContinuation V w v := by
  obtain ⟨τ, hτ_last, hτ_vert⟩ := hkan.2.1 v w
  obtain ⟨τ', hτ'_last, hτ'_vert⟩ := hkan.2.1 w v
  have hvτ : Z.toSemiBase.vertex τ = w := by
    simpa only [SemiBase.vertex, skip_fin2_one] using hτ_vert
  have hlτ : Z.toSemiBase.lastVertex τ = v := by
    simpa only [SemiBase.lastVertex, skip_fin2_zero] using hτ_last
  have hvτ' : Z.toSemiBase.vertex τ' = v := by
    simpa only [SemiBase.vertex, skip_fin2_one] using hτ'_vert
  have hlτ' : Z.toSemiBase.lastVertex τ' = w := by
    simpa only [SemiBase.lastVertex, skip_fin2_zero] using hτ'_last
  let dw : Z.cell 1 := degenerateSimplex Z w 1
  let dv : Z.cell 1 := degenerateSimplex Z v 1
  have hvdw : Z.toSemiBase.vertex dw = w := degenerateSimplex_vertex Z w 1
  have hldw : Z.toSemiBase.lastVertex dw = w := degenerateSimplex_lastVertex Z w 1
  have hvdv : Z.toSemiBase.vertex dv = v := degenerateSimplex_vertex Z v 1
  have hldv : Z.toSemiBase.lastVertex dv = v := degenerateSimplex_lastVertex Z v 1
  have hface_dw0 : Z.toSemiBase.face dw (skip (N := 1) (0 : Fin 2)) (skip_strictMono _) = w := by
    simpa only [SemiBase.lastVertex, skip_fin2_zero] using hldw
  have hface_dw1 : Z.toSemiBase.face dw (skip (N := 1) (1 : Fin 2)) (skip_strictMono _) = w := by
    simpa only [SemiBase.vertex, skip_fin2_one] using hvdw
  have hface_dv0 : Z.toSemiBase.face dv (skip (N := 1) (0 : Fin 2)) (skip_strictMono _) = v := by
    simpa only [SemiBase.lastVertex, skip_fin2_zero] using hldv
  have hface_dv1 : Z.toSemiBase.face dv (skip (N := 1) (1 : Fin 2)) (skip_strictMono _) = v := by
    simpa only [SemiBase.vertex, skip_fin2_one] using hvdv
  let s1 : Sphere Z.toSemiBase 0 :=
    { face := ![τ', dw, τ]
      compat := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · show Z.toSemiBase.face τ' (skip (N := 1) (0 : Fin 2)) (skip_strictMono _) =
            Z.toSemiBase.face dw (skip (N := 1) (0 : Fin 2)) (skip_strictMono _)
          rw [hτ'_last, hface_dw0]
        · show Z.toSemiBase.face τ' (skip (N := 1) (1 : Fin 2)) (skip_strictMono _) =
            Z.toSemiBase.face τ (skip (N := 1) (0 : Fin 2)) (skip_strictMono _)
          rw [hτ'_vert, hτ_last]
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)
        · show Z.toSemiBase.face dw (skip (N := 1) (1 : Fin 2)) (skip_strictMono _) =
            Z.toSemiBase.face τ (skip (N := 1) (1 : Fin 2)) (skip_strictMono _)
          rw [hface_dw1, hτ_vert]
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _) }
  let s2 : Sphere Z.toSemiBase 0 :=
    { face := ![τ, dv, τ']
      compat := by
        intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd hij (lt_irrefl _)
        · show Z.toSemiBase.face τ (skip (N := 1) (0 : Fin 2)) (skip_strictMono _) =
            Z.toSemiBase.face dv (skip (N := 1) (0 : Fin 2)) (skip_strictMono _)
          rw [hτ_last, hface_dv0]
        · show Z.toSemiBase.face τ (skip (N := 1) (1 : Fin 2)) (skip_strictMono _) =
            Z.toSemiBase.face τ' (skip (N := 1) (0 : Fin 2)) (skip_strictMono _)
          rw [hτ_vert, hτ'_last]
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _)
        · show Z.toSemiBase.face dv (skip (N := 1) (1 : Fin 2)) (skip_strictMono _) =
            Z.toSemiBase.face τ' (skip (N := 1) (1 : Fin 2)) (skip_strictMono _)
          rw [hface_dv1, hτ'_vert]
        · exact absurd hij (by decide)
        · exact absurd hij (by decide)
        · exact absurd hij (lt_irrefl _) }
  obtain ⟨σ1, hσ1⟩ := hkan.2.2 0 s1
  obtain ⟨σ2, hσ2⟩ := hkan.2.2 0 s2
  have hσ1' : ∀ i : Fin 3, face2 σ1 i = s1.face i := fun i => by
    have hi := hσ1 i
    simpa only [face2, skip_fin3_eq_succAbove] using hi
  have hσ2' : ∀ i : Fin 3, face2 σ2 i = s2.face i := fun i => by
    have hi := hσ2 i
    simpa only [face2, skip_fin3_eq_succAbove] using hi
  let f : DgModule.ChainMap (V.descended.obj w) (V.descended.obj v) :=
    edgeBetween V.descended.obj V.descended.edge τ hvτ hlτ
  let g : DgModule.ChainMap (V.descended.obj v) (V.descended.obj w) :=
    edgeBetween V.descended.obj V.descended.edge τ' hvτ' hlτ'
  have htri1 : DgModule.ChainHomotopic (g.comp f)
      (edgeBetween V.descended.obj V.descended.edge dw hvdw hldw) :=
    triangle V.descended σ1 (hσ1' 0) (hσ1' 1) (hσ1' 2) hvτ hlτ hvτ' hlτ' hvdw hldw
  have htri2 : DgModule.ChainHomotopic (f.comp g)
      (edgeBetween V.descended.obj V.descended.edge dv hvdv hldv) :=
    triangle V.descended σ2 (hσ2' 0) (hσ2' 1) (hσ2' 2) hvτ' hlτ' hvτ hlτ hvdv hldv
  have hdw_id : DgModule.ChainHomotopic
      (edgeBetween V.descended.obj V.descended.edge dw hvdw hldw)
      (DgModule.ChainMap.id (V.descended.obj w)) :=
    edgeBetween_degenerate_homotopic_id V.descended hdeg dw (degenerateSimplex_isDegenerate Z w) w hvdw hldw
  have hdv_id : DgModule.ChainHomotopic
      (edgeBetween V.descended.obj V.descended.edge dv hvdv hldv)
      (DgModule.ChainMap.id (V.descended.obj v)) :=
    edgeBetween_degenerate_homotopic_id V.descended hdeg dv (degenerateSimplex_isDegenerate Z v) v hvdv hldv
  let e : DgModule.H0Iso (V.descended.obj w) (V.descended.obj v) :=
    { toFun := f
      invFun := g
      left_inv := DgModule.chainHomotopic_trans htri1 hdw_id
      right_inv := DgModule.chainHomotopic_trans htri2 hdv_id }
  exact ⟨τ, hvτ, hlτ, e, DgModule.chainHomotopic_refl f⟩

end Continuation
end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation
end
