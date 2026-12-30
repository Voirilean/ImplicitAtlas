import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation.MFDescent
import ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.Basic
import ImplicitAtlas.Impl.Full.HF.MFNovikovCalculation.Assembly
import ImplicitAtlas.Impl.Full.EQ.FlowLocalization.DiagonalRegular

/-!
# Connected Calculation · MF Model Assembly, Degenerate Readout & Descent Comparisons

Reusable algebraic and descent-comparison infrastructure for `HF08ActualCalculation`
(Pardon §§7.7–7.8, §8.7.4, §10.7), completely independent of `MorseRevisedBReadout`:

1. `boundaryLifting_comp_proved`: composition of semi-simplicial boundary liftings.
2. `hf08ActualDegenerateReadout_of_diagonalRegular`: constructs `HF08ActualDegenerateReadout`
   directly from `FA.DegenerateDiagonalRegular`.
3. `hf08MFModel_of_resolution`: builds `HF08MFModel` from `HF08MFResolutionStatement`
   and `FA.DegenerateDiagonalRegular`, via `hf08MFDescentStatement_proved`.
4. `hf08MFChartComparison_of_common`: builds `HF08MFChartComparison V W` from a common
   refinement of two MF models with trivial degenerate edges (`old_revised_MF`,
   `revised_invariant_MF`).
5. `hf08MFPointComparison_of_common`: builds `HF08MFPointComparison V j W` from a common
   refinement over a degenerate-preserving base map `j` (`restrictMF`).
6. `rationalization_of_morseComparison` and `morseDescents_of_morseSmale`: extracts
   `MC.Comparison.Rationalization`, finiteness of `criticalLocus`, `MC.Comparison.Descents`,
   and `MC.Comparison.Computation` directly from mainline `MorseComparison.proved`.
-/

noncomputable section

open scoped Classical Manifold Topology ContDiff

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.DescentAlgebra

/-! ### Section 1: Composition of boundary liftings -/

section BoundaryComp

universe u v w

theorem boundaryLifting_comp_proved {T : SemiBase.{u}} {Z : SemiBase.{v}} {W : SemiBase.{w}}
    {π : SemiMap T Z} {χ : SemiMap Z W} (hπ : boundaryLifting π) (hχ : boundaryLifting χ) :
    boundaryLifting (χ.comp π) := by
  intro n σ b
  let bZ : LiftBoundary χ σ :=
    { part := fun m h f hf => π.app m (b.part m h f hf)
      part_app := fun m h f hf => b.part_app m h f hf
      part_face := fun h hk hmk f hf g hg =>
        (π.comm (b.part _ hk f hf) g hg).symm.trans
          (congrArg (π.app _) (b.part_face h hk hmk f hf g hg)) }
  obtain ⟨τZ, hτZ1, hτZ2⟩ := hχ n σ bZ
  let bT : LiftBoundary π τZ :=
    { part := b.part
      part_app := fun m h f hf => (hτZ2 m h f hf).symm
      part_face := b.part_face }
  obtain ⟨τT, hτT1, hτT2⟩ := hπ n τZ bT
  exact ⟨τT, by change χ.app n (π.app n τT) = σ; rw [hτT1, hτZ1], hτT2⟩

end BoundaryComp

/-! ### Section 2: `HF08ActualDegenerateReadout` from `FA.DegenerateDiagonalRegular` -/

section DegenerateReadout

variable {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase} {H : Type} [Group H]

/-- Every `FA.DegenerateDiagonalRegular` flow category atlas gives an `HF08ActualDegenerateReadout`
with `reg = Set.univ` and `sign = 1`. -/
def hf08ActualDegenerateReadout_of_diagonalRegular
    (E : EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (o : CornerAtlas.EquivariantCoherentOrientation E A)
    (hreg : DegenerateDiagonalRegular E A o) :
    HF08ActualDegenerateReadout E A o := by
  have heq_space : ∀ (v : Z.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex Z v)
          (degenerateSimplex_vertex Z v) (degenerateSimplex_lastVertex Z v) 1 p p =
        ↥(E.X.obj (hfDiagonalTriple (Z := Z) (P := P) v p)) := fun v p => by
    unfold degenerateFlowSpace FModule.space
    rw [dif_pos (Or.inl Nat.one_pos)]
    rfl
  refine
    { reg := fun _ _ => Set.univ
      sign := fun _ _ _ => 1
      actual := fun v p => Equiv.cast (heq_space v p)
      actual_eq := fun v p z => cast_heq (heq_space v p) z
      regular_orientation := fun v p z => ?_
      conditions := fun v => ?_ }
  · have hhp := hreg.2 v p
    have hs : E.X.Supp (hfDiagonalTriple (Z := Z) (P := P) v p) := by
      refine FModule.Supp.nonzero _ (fun hI => ?_)
      obtain ⟨hI⟩ := hI
      obtain ⟨x⟩ := hhp.1
      exact ((hI.to (TopCat.of PEmpty)) x : PEmpty).elim
    let top := FModule.Strata.top E.X (hfDiagonalTriple (Z := Z) (P := P) v p) hs
    have htop_le : (E.stratification (hfDiagonalTriple (Z := Z) (P := P) v p)).level
        (Equiv.cast (heq_space v p) z) ≤ top :=
      FModule.Strata.le_top E.X (hfDiagonalTriple (Z := Z) (P := P) v p) hs _
    let y : CornerSpace E.toFlowCategoryDiagram (hfDiagonalTriple (Z := Z) (P := P) v p) top :=
      ⟨Equiv.cast (heq_space v p) z, htop_le⟩
    refine ⟨hs, y, rfl, ?_, ?_⟩
    · refine ⟨fun _ => hhp.2.2.1 top ∅ ((A.atlas _ top).atlas.base y), fun _ => trivial⟩
    · obtain ⟨e, he⟩ := hhp.2.2.2 hs y
      exact ⟨e, by
        change (1 : ℚ) = (e (o.ω (diagTriple v p) hs y) : ℚ)
        rw [he, Int.cast_one]⟩
  · refine ⟨fun p => ?_, hreg.1 v⟩
    have hhp := hreg.2 v p
    refine ⟨?_, ?_, rfl, fun _ => rfl⟩
    · rw [heq_space v p]; exact hhp.1
    · rw [heq_space v p]; exact hhp.2.1

end DegenerateReadout

/-! ### Section 3: Building `HF08MFModel` from resolution + diagonal regularity -/

section ModelAssembly

variable {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase} {H : Type} [Group H]

/-- Assembles an `HF08MFModel` from `HF08MFResolutionStatement` and `FA.DegenerateDiagonalRegular`
using `hf08MFDescentStatement_proved`, simultaneously certifying `DegenerateEdgesTrivial`. -/
theorem hf08MFModel_of_resolution
    (D : EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : EquivariantCornerAtlas D)
    (o : CornerAtlas.EquivariantCoherentOrientation D A)
    (Γ : GradedActionGroup H) (G : GradedRingStr (NovikovRing ℚ Γ))
    (hres : HF08MFResolutionStatement D A o Γ G)
    (hΓ : Γ.gr = D.gen.gr ∧ Γ.a = D.gen.a)
    (hG : ∀ k (x : NovikovRing ℚ Γ), x ∈ G.piece k ↔ x.val ∈ novikovPiece ℚ Γ.gr Γ.a k)
    (hreg : DegenerateDiagonalRegular D A o) :
    ∃ V : HF08MFModel Γ G D A o, DegenerateEdgesTrivial V.descended := by
  obtain ⟨F, π, Ht, e, hπ, hbd, hhorn, hcarr, hmat⟩ := hres hΓ hG
  have hdesc := hf08MFDescentStatement_proved D A o Γ G F π Ht e
    (fun v => FlowLocalization.degenerateSystemConditions_of_diagonalRegular hreg ℚ v)
    hreg hΓ hπ hmat hbd hhorn
  obtain ⟨⟨Hdiag, ⟨comp⟩⟩, _⟩ := hdesc
  refine ⟨{ F := F
            π := π
            Ht := Ht
            carrier := e
            projection := hπ
            boundary := hbd
            horn := hhorn
            carrier_actual := hcarr
            matrix := hmat
            descended := Hdiag
            comparison := comp }, ?_⟩
  exact hf08MFDescent_degenerateEdgesTrivial D A o Γ G F π Ht e hreg hπ hmat hbd Hdiag comp

end ModelAssembly

/-! ### Section 4: `HF08MFChartComparison` and `HF08MFPointComparison` from common refinements -/

section Refinements

variable {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase} {H : Type} [Group H]
  {D : EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A B : EquivariantCornerAtlas D}
  {ωA : CornerAtlas.EquivariantCoherentOrientation D A}
  {ωB : CornerAtlas.EquivariantCoherentOrientation D B}
  {Γ : GradedActionGroup H} {G : GradedRingStr (NovikovRing ℚ Γ)}

private lemma chainMap_cast_comp {S : Type*} [Ring S] {G₀ : GradedRingStr S}
    {A B C : DgModule S G₀} (h₁ : A = B) (h₂ : B = C) :
    (ChainMap.cast h₂).comp (ChainMap.cast h₁) = ChainMap.cast (h₁.trans h₂) := by
  subst h₁; subst h₂; rfl

private lemma chainMap_cast_rfl {S : Type*} [Ring S] {G₀ : GradedRingStr S}
    {A : DgModule S G₀} : ChainMap.cast (rfl : A = A) = ChainMap.id A := rfl

private def h0IsoOfEq {S : Type*} [Ring S] {G₀ : GradedRingStr S}
    {A B : DgModule S G₀} (h : A = B) : H0Iso A B := by
  subst h
  exact H0Iso.refl A

private lemma h0IsoOfEq_toFun {S : Type*} [Ring S] {G₀ : GradedRingStr S}
    {A B : DgModule S G₀} (h : A = B) : (h0IsoOfEq h).toFun = ChainMap.cast h := by
  subst h; rfl

/-- Constructs an `HF08MFChartComparison V W` from a common refinement of two MF models whose
descended diagrams have trivial degenerate edges. -/
def hf08MFChartComparison_of_common
    (V : HF08MFModel Γ G D A ωA) (W : HF08MFModel Γ G D B ωB)
    (hV : DegenerateEdgesTrivial V.descended) (hW : DegenerateEdgesTrivial W.descended)
    (T : SemiBase.{1})
    (left : SemiMap T (mfResolutionSemiBase V.F))
    (right : SemiMap T (mfResolutionSemiBase W.F))
    (same_base : V.π.comp left = W.π.comp right)
    (left_boundary : boundaryLifting left) (left_horn : hornLifting left)
    (right_boundary : boundaryLifting right) (right_horn : hornLifting right)
    (common : H0DiagramIso (V.Ht.toH0Diagram.pullback left) (W.Ht.toH0Diagram.pullback right)) :
    HF08MFChartComparison V W := by
  let πT : SemiMap T Z.toSemiBase := V.π.comp left
  have hlift : boundaryLifting πT := boundaryLifting_comp_proved left_boundary V.boundary
  let cV : Comparison πT (V.Ht.toH0Diagram.pullback left) V.descended :=
    (ofDescent V.comparison).reindex (π' := πT) left (fun _ _ => rfl) (H0DiagramIso.refl _)
  let cW : Comparison πT (V.Ht.toH0Diagram.pullback left) W.descended :=
    (ofDescent W.comparison).reindex (π' := πT) right
      (fun n τ => congrArg (fun p => p.app n τ) same_base.symm) common
  have hdesc := exists_unique_iso hlift (degTrivial_of_degenerateEdgesTrivial hV)
    (degTrivial_of_degenerateEdgesTrivial hW) cV cW
  let φ : H0DiagramIso V.descended W.descended := Classical.choose hdesc
  have hφ : ∀ v : T.cell 0,
      ChainHomotopic ((φ.vertexIso (πT.app 0 v)).toFun.comp (cV.iso v).toFun) (cW.iso v).toFun :=
    (Classical.choose_spec hdesc).1
  refine
    { T := T
      left := left
      right := right
      same_base := same_base
      left_boundary := left_boundary
      left_horn := left_horn
      right_boundary := right_boundary
      right_horn := right_horn
      common := common
      descended := φ
      comm := fun v => ?_ }
  have hv := hφ v
  have hcV : (cV.iso v).toFun = (V.comparison.vertexIso (left.app 0 v)).toFun := by
    have h1 := (ofDescent V.comparison).reindex_toFun (π' := πT) left (fun _ _ => rfl)
      (H0DiagramIso.refl _) v
    change (cV.iso v).toFun = _ at h1
    rw [h1]
    change (ChainMap.id _).comp ((V.comparison.vertexIso (left.app 0 v)).toFun.comp (ChainMap.id _)) = _
    rw [ChainMap.id_comp, ChainMap.comp_id]
  have hcW : (cW.iso v).toFun =
      (ChainMap.cast (congrArg W.descended.obj (congrArg (fun p => p.app 0 v) same_base.symm))).comp
        ((W.comparison.vertexIso (right.app 0 v)).toFun.comp (common.vertexIso v).toFun) :=
    (ofDescent W.comparison).reindex_toFun (π' := πT) right
      (fun n τ => congrArg (fun p => p.app n τ) same_base.symm) common v
  rw [hcV, hcW] at hv
  let h : (V.π.comp left).app 0 v = (W.π.comp right).app 0 v := congrArg (fun p => p.app 0 v) same_base
  have hL : ChainHomotopic
      ((ChainMap.cast (congrArg W.descended.obj h)).comp
        ((φ.vertexIso (πT.app 0 v)).toFun.comp (V.comparison.vertexIso (left.app 0 v)).toFun))
      ((ChainMap.cast (congrArg W.descended.obj h)).comp
        ((ChainMap.cast (congrArg W.descended.obj h.symm)).comp
          ((W.comparison.vertexIso (right.app 0 v)).toFun.comp (common.vertexIso v).toFun))) :=
    chainHomotopic_comp_left _ hv
  have hcast :
      (ChainMap.cast (congrArg W.descended.obj h)).comp
        ((ChainMap.cast (congrArg W.descended.obj h.symm)).comp
          ((W.comparison.vertexIso (right.app 0 v)).toFun.comp (common.vertexIso v).toFun)) =
      (W.comparison.vertexIso (right.app 0 v)).toFun.comp (common.vertexIso v).toFun := by
    rw [← ChainMap.comp_assoc, chainMap_cast_comp, chainMap_cast_rfl, ChainMap.id_comp]
  rw [hcast] at hL
  exact hL

/-- Pulling back a `DegenerateEdgesTrivial` diagram along a map preserving degenerate 1-simplices
preserves `DegenerateEdgesTrivial`. -/
theorem degenerateEdgesTrivial_pullback {Y : SimpBase.{0}} {S : Type} [Ring S]
    {G₀ : GradedRingStr S} (Hdiag : H0Diagram.{0, 0, 0} Z.toSemiBase S G₀)
    (hH : DegenerateEdgesTrivial Hdiag) (j : SemiMap Y.toSemiBase Z.toSemiBase)
    (hj : ∀ e : Y.cell 1, IsDegenerate Y e → IsDegenerate Z (j.app 1 e)) :
    DegenerateEdgesTrivial (Hdiag.pullback j) := by
  intro e hvl hdeg
  have hdegZ : IsDegenerate Z (j.app 1 e) := hj e hdeg
  have hvlZ : Z.toSemiBase.vertex (j.app 1 e) = Z.toSemiBase.lastVertex (j.app 1 e) :=
    (app_vertex j e).symm.trans ((congrArg (j.app 0) hvl).trans (app_lastVertex j e))
  have hZ := hH (j.app 1 e) hvlZ hdegZ
  have hedge : ((ChainMap.cast (congrArg (Hdiag.pullback j).obj hvl.symm)).comp
      ((Hdiag.pullback j).edge e)) =
      (ChainMap.cast (congrArg Hdiag.obj (app_vertex j e).symm)).comp
        (((ChainMap.cast (congrArg Hdiag.obj hvlZ.symm)).comp (Hdiag.edge (j.app 1 e))).comp
          (ChainMap.cast (congrArg Hdiag.obj (app_vertex j e)))) := by
    change (ChainMap.cast (congrArg Hdiag.obj (congrArg (j.app 0) hvl.symm))).comp
        ((ChainMap.cast (congrArg Hdiag.obj (app_lastVertex j e).symm)).comp
          ((Hdiag.edge (j.app 1 e)).comp (ChainMap.cast (congrArg Hdiag.obj (app_vertex j e))))) = _
    rw [← ChainMap.comp_assoc, chainMap_cast_comp]
    symm
    rw [← ChainMap.comp_assoc, ← ChainMap.comp_assoc, chainMap_cast_comp]
    rfl
  have hid : ChainMap.id ((Hdiag.pullback j).obj (Y.toSemiBase.vertex e)) =
      (ChainMap.cast (congrArg Hdiag.obj (app_vertex j e).symm)).comp
        ((ChainMap.id (Hdiag.obj (Z.toSemiBase.vertex (j.app 1 e)))).comp
          (ChainMap.cast (congrArg Hdiag.obj (app_vertex j e)))) := by
    rw [ChainMap.id_comp, chainMap_cast_comp, chainMap_cast_rfl]
    rfl
  rw [hedge, hid]
  exact chainHomotopic_comp_left _ (chainHomotopic_comp_right hZ _)

/-- Constructs an `HF08MFPointComparison V j W` from a common refinement over a
degenerate-preserving base map `j`. -/
def hf08MFPointComparison_of_common
    {Y : SimpBase.{0}} (j : SemiMap Y.toSemiBase Z.toSemiBase)
    (hj : ∀ e : Y.cell 1, IsDegenerate Y e → IsDegenerate Z (j.app 1 e))
    {D₀ : EquivariantFlowCategoryDiagram Y.toSemiBase (Generators.pullback j.toHom P) H}
    {A₀ : EquivariantCornerAtlas D₀}
    {o₀ : CornerAtlas.EquivariantCoherentOrientation D₀ A₀}
    (V : HF08MFModel Γ G D A ωA) (W : HF08MFModel Γ G D₀ A₀ o₀)
    (hV : DegenerateEdgesTrivial V.descended) (hW : DegenerateEdgesTrivial W.descended)
    (T : SemiBase.{1})
    (left : SemiMap T (mfResolutionSemiBase V.F))
    (right : SemiMap T (mfResolutionSemiBase W.F))
    (projection : V.π.comp left = j.comp (W.π.comp right))
    (right_boundary : boundaryLifting right) (right_horn : hornLifting right)
    (common : H0DiagramIso (V.Ht.toH0Diagram.pullback left) (W.Ht.toH0Diagram.pullback right)) :
    HF08MFPointComparison V j W := by
  let πT : SemiMap T Y.toSemiBase := W.π.comp right
  have hlift : boundaryLifting πT := boundaryLifting_comp_proved right_boundary W.boundary
  have hVpull : DegenerateEdgesTrivial (V.descended.pullback j) :=
    degenerateEdgesTrivial_pullback V.descended hV j hj
  let cV : Comparison πT (V.Ht.toH0Diagram.pullback left) (V.descended.pullback j) :=
    { iso := fun w =>
        (V.comparison.vertexIso (left.app 0 w)).trans
          (h0IsoOfEq (congrArg V.descended.obj (congrArg (fun p => p.app 0 w) projection)))
      comm := fun e => by
        have hcomp := (ofDescent V.comparison).comm_at (left.app 1 e)
          (app_vertex left e).symm (app_lastVertex left e).symm
          (congrArg (fun p => p.app 1 e) projection)
          ((app_vertex j (πT.app 1 e)).symm.trans (congrArg (j.app 0) (app_vertex πT e).symm))
          ((app_lastVertex j (πT.app 1 e)).symm.trans (congrArg (j.app 0) (app_lastVertex πT e).symm))
          (congrArg (fun p => p.app 0 (T.vertex e)) projection)
          (congrArg (fun p => p.app 0 (T.lastVertex e)) projection)
        have hL : ∀ (w : T.cell 0),
            ((V.comparison.vertexIso (left.app 0 w)).trans
              (h0IsoOfEq (congrArg V.descended.obj (congrArg (fun p => p.app 0 w) projection)))).toFun =
            ((ofDescent V.comparison).isoAt (left.app 0 w)
              (congrArg (fun p => p.app 0 w) projection)).toFun := fun w => by
          rw [Comparison.isoAt_toFun]
          exact congrArg (fun f => f.comp (V.comparison.vertexIso (left.app 0 w)).toFun)
            (h0IsoOfEq_toFun _)
        have hE : edgeBetween (V.descended.pullback j).obj (V.descended.pullback j).edge
              (πT.app 1 e) (app_vertex πT e).symm (app_lastVertex πT e).symm =
            edgeBetween V.descended.obj V.descended.edge (j.app 1 (πT.app 1 e))
              ((app_vertex j (πT.app 1 e)).symm.trans (congrArg (j.app 0) (app_vertex πT e).symm))
              ((app_lastVertex j (πT.app 1 e)).symm.trans (congrArg (j.app 0) (app_lastVertex πT e).symm)) := by
          unfold edgeBetween
          change (ChainMap.cast (congrArg V.descended.obj (congrArg (j.app 0) (app_lastVertex πT e).symm))).comp
              (((ChainMap.cast (congrArg V.descended.obj (app_lastVertex j (πT.app 1 e)).symm)).comp
                ((V.descended.edge (j.app 1 (πT.app 1 e))).comp
                  (ChainMap.cast (congrArg V.descended.obj (app_vertex j (πT.app 1 e)))))).comp
                (ChainMap.cast (congrArg V.descended.obj (congrArg (j.app 0) (app_vertex πT e))))) = _
          rw [← ChainMap.comp_assoc, ← ChainMap.comp_assoc, chainMap_cast_comp,
            ChainMap.comp_assoc, ChainMap.comp_assoc, chainMap_cast_comp]
        show ChainHomotopic
          (((V.comparison.vertexIso (left.app 0 (T.lastVertex e))).trans _).toFun.comp
            ((V.Ht.toH0Diagram.pullback left).edge e))
          ((edgeBetween (V.descended.pullback j).obj (V.descended.pullback j).edge
              (πT.app 1 e) (app_vertex πT e).symm (app_lastVertex πT e).symm).comp
            ((V.comparison.vertexIso (left.app 0 (T.vertex e))).trans _).toFun)
        rw [hL, hL, hE]
        exact hcomp }
  let cW : Comparison πT (V.Ht.toH0Diagram.pullback left) W.descended :=
    (ofDescent W.comparison).reindex (π' := πT) right (fun _ _ => rfl) common
  have hdesc := exists_unique_iso hlift (degTrivial_of_degenerateEdgesTrivial hVpull)
    (degTrivial_of_degenerateEdgesTrivial hW) cV cW
  let φ : H0DiagramIso (V.descended.pullback j) W.descended := Classical.choose hdesc
  have hφ : ∀ v : T.cell 0,
      ChainHomotopic ((φ.vertexIso (πT.app 0 v)).toFun.comp (cV.iso v).toFun) (cW.iso v).toFun :=
    (Classical.choose_spec hdesc).1
  refine
    { T := T
      left := left
      right := right
      projection := projection
      right_boundary := right_boundary
      right_horn := right_horn
      common := common
      descended := φ
      commute := fun v => ?_ }
  have hv := hφ v
  have hcV : (cV.iso v).toFun =
      (ChainMap.cast (congrArg V.descended.obj (congrArg (fun p => p.app 0 v) projection))).comp
        (V.comparison.vertexIso (left.app 0 v)).toFun := by
    change (h0IsoOfEq (congrArg V.descended.obj (congrArg (fun p => p.app 0 v) projection))).toFun.comp
      (V.comparison.vertexIso (left.app 0 v)).toFun = _
    rw [h0IsoOfEq_toFun]
  have hcW : (cW.iso v).toFun =
      (W.comparison.vertexIso (right.app 0 v)).toFun.comp (common.vertexIso v).toFun := by
    have h1 := (ofDescent W.comparison).reindex_toFun (π' := πT) right (fun _ _ => rfl) common v
    change (cW.iso v).toFun = _ at h1
    rw [h1]
    exact ChainMap.id_comp _
  rw [hcV, hcW] at hv
  exact hv

end Refinements

/-! ### Section 5: Standard Morse comparison and rationalization from mainline `MorseComparison` -/

section MorseData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] (M : GW.ClosedSymplectic E X)

/-- Mainline `MC.Comparison.StandardMorse M` extracted from `MorseComparison.proved`. -/
theorem standardMorse_proved : MC.Comparison.StandardMorse M :=
  (ImplicitAtlas.Impl.Full.XP.Completion.MorseComparison.proved E X M).2.1

include M in
/-- Mainline `MC.Comparison.Rationalization` extracted from `MorseComparison.proved`. -/
theorem rationalization_proved : MC.Comparison.Rationalization :=
  (standardMorse_proved M).1

/-- For any Morse–Smale gradient flow `F` of `(J, f)` on `M`, mainline `MorseComparison.proved`
gives finiteness of `criticalLocus E f`, together with `MC.Comparison.Descents` and
`MC.Comparison.Computation` on any bijection `e : I ≃ criticalLocus E f` at a constant cap lift. -/
theorem morseDescents_and_computation_of_morseSmale
    (J : MC.CompatibleJ M) (f : X → ℝ) (F : MC.GradientFlow J f) (hF : MC.IsMorseSmale F) :
    (MC.criticalLocus E f).Finite ∧
      ∀ (I A : Type) [Fintype I] (lab : I → X × A) (e : I ≃ ↥(MC.criticalLocus E f)),
        (∀ i, (lab i).1 = (e i).val) → (∀ i j, (lab i).2 = (lab j).2) →
        ∃ T : MC.Comparison.Descents J f lab, MC.Comparison.Computation M T.data :=
  (standardMorse_proved M).2 J f F hF

end MorseData

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.ConnectedCalculation
end
