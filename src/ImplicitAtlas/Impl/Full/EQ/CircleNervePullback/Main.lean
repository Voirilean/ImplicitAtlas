import ImplicitAtlas.Specs.Full.EQ.MixedComplex
import ImplicitAtlas.Impl.Full.FA.CountingDiagram.Transport

/-!
# Pulling back a `DgNerveDiagram` along a semisimplicial map

Given `j : U → T` (`U : SemiBase.{0}`, `T : SemiBase.{uT}`) and `Ht : DgNerveDiagram T S G`,
the pulled-back diagram `comapDiagram j (fun v => Ht.obj (j.app 0 v)) Ht (fun _ => LinearEquiv.refl S _) _`
has vertex modules `Ht.obj (j.app 0 v)`, satisfies pointwise intertwining with `Ht.map (j.app n σ)`,
admits a canonical `DescentComparison j D Ht.toH0Diagram`, and preserves `DegenerateEdgeIdentity`.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.CircleNervePullback

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.CountingDiagram

universe uT

section Helpers

variable {S : Type} [Ring S] {G : GradedRingStr S}

private theorem dgModule_ext (M : GradedModule.{0, 0} S G) (d d' : GradedModule.Hom M M 1)
    (h : ∀ x, d.toLinearMap (d.toLinearMap x) = 0)
    (h' : ∀ x, d'.toLinearMap (d'.toLinearMap x) = 0)
    (hd : ∀ x, d.toLinearMap x = d'.toLinearMap x) :
    (⟨M, d, h⟩ : DgModule S G) = ⟨M, d', h'⟩ := by
  have e : d = d' := by
    cases d with
    | mk l hl =>
      cases d' with
      | mk l' hl' =>
        have e' : l = l' := LinearMap.ext hd
        subst e'
        rfl
  subst e
  rfl

private theorem chainMap_ext {A B : DgModule.{0, 0} S G} {f g : ChainMap A B}
    (h : ∀ x, f.toHom.toLinearMap x = g.toHom.toLinearMap x) : f = g := by
  cases f with
  | mk hf hcf =>
    cases g with
    | mk hg hcg =>
      cases hf with
      | mk lf hlf =>
        cases hg with
        | mk lg hlg =>
          have e : lf = lg := LinearMap.ext h
          subst e
          rfl

private theorem homotopic_heq {A B A' B' : DgModule.{0, 0} S G} (hA : A = A') (hB : B = B')
    {f g : ChainMap A B} {f' g' : ChainMap A' B'}
    (hf : ∀ (x : A.toGradedModule.carrier) (x' : A'.toGradedModule.carrier), HEq x x' →
      HEq (f.toHom.toLinearMap x) (f'.toHom.toLinearMap x'))
    (hg : ∀ (x : A.toGradedModule.carrier) (x' : A'.toGradedModule.carrier), HEq x x' →
      HEq (g.toHom.toLinearMap x) (g'.toHom.toLinearMap x'))
    (h : ChainHomotopic f g) : ChainHomotopic f' g' := by
  subst hA hB
  have ef : f = f' := chainMap_ext fun x => eq_of_heq (hf x x HEq.rfl)
  have eg : g = g' := chainMap_ext fun x => eq_of_heq (hg x x HEq.rfl)
  subst ef eg
  exact h

private theorem chainCast_heq {A B : DgModule.{0, 0} S G} (h : A = B)
    (x : A.toGradedModule.carrier) :
    HEq ((ChainMap.cast h).toHom.toLinearMap x) x := by
  subst h
  rfl

private theorem castHom_heq {ι : Type*} (obj : ι → GradedModule.{0, 0} S G) {a b : ι} (h : a = b)
    (x : (obj a).carrier) : HEq ((GradedModule.castHom (congrArg obj h)).toLinearMap x) x := by
  subst h
  rfl

private def isoCast {A B : DgModule.{0, 0} S G} (h : A = B) : H0Iso A B := by
  subst h
  exact
    { toFun := ChainMap.id A
      invFun := ChainMap.id A
      left_inv := chainHomotopic_refl _
      right_inv := chainHomotopic_refl _ }

private theorem isoCast_heq {A B : DgModule.{0, 0} S G} (h : A = B)
    (x : A.toGradedModule.carrier) :
    HEq ((isoCast h).toFun.toHom.toLinearMap x) x := by
  subst h
  rfl

end Helpers

/-- Pullback of a `DgNerveDiagram` along `j : U → T` (`T` in an arbitrary universe `uT`). -/
def pulled {T : SemiBase.{uT}} {U : SemiBase.{0}} {S : Type} [Ring S] {G : GradedRingStr S}
    (j : SemiMap U T) (Ht : DgNerveDiagram.{0, uT, 0} T S G) :
    DgNerveDiagram.{0, 0, 0} U S G :=
  comapDiagram j (fun v => Ht.obj (j.app 0 v)) Ht (fun _ => LinearEquiv.refl S _)
    (fun _ _ _ => Iff.rfl)

private theorem pulled_map_heq {T : SemiBase.{uT}} {U : SemiBase.{0}} {S : Type} [Ring S]
    {G : GradedRingStr S} (j : SemiMap U T) (Ht : DgNerveDiagram.{0, uT, 0} T S G)
    {n : ℕ} (σ : U.cell n)
    (x : ((pulled j Ht).obj (U.vertex σ)).carrier)
    (y : (Ht.obj (T.vertex (j.app n σ))).carrier) (hxy : HEq x y) :
    HEq (((pulled j Ht).map σ).toLinearMap x) ((Ht.map (j.app n σ)).toLinearMap y) := by
  have h := comapDiagram_intertwine j (fun v => Ht.obj (j.app 0 v)) Ht
    (fun _ => LinearEquiv.refl S _) (fun _ _ _ => Iff.rfl) σ x
  have e : objCongr Ht.obj (j.comm σ (fun _ => 0) (strictMono_fin_one _)) x = y :=
    eq_of_heq ((objCongr_heq _ _ _).trans hxy)
  rw [← e]
  exact h

private theorem pulled_vertexDg {T : SemiBase.{uT}} {U : SemiBase.{0}} {S : Type} [Ring S]
    {G : GradedRingStr S} (j : SemiMap U T) (Ht : DgNerveDiagram.{0, uT, 0} T S G)
    (v : U.cell 0) :
    (pulled j Ht).vertexDg v = Ht.vertexDg (j.app 0 v) := by
  refine dgModule_ext (Ht.obj (j.app 0 v)) ((pulled j Ht).vertexDiff v)
    (Ht.vertexDiff (j.app 0 v)) _ _ (fun x => eq_of_heq ?_)
  show HEq ((GradedModule.castHom (congrArg (pulled j Ht).obj (U.lastVertex_zero_eq v))).toLinearMap
      (((pulled j Ht).map (n := 0) v).toLinearMap
        ((GradedModule.castHom (congrArg (pulled j Ht).obj (U.vertex_zero v).symm)).toLinearMap x)))
    ((GradedModule.castHom (congrArg Ht.obj (T.lastVertex_zero_eq (j.app 0 v)))).toLinearMap
      ((Ht.map (n := 0) (j.app 0 v)).toLinearMap
        ((GradedModule.castHom (congrArg Ht.obj (T.vertex_zero (j.app 0 v)).symm)).toLinearMap x)))
  refine (castHom_heq (pulled j Ht).obj (U.lastVertex_zero_eq v) _).trans
    (HEq.trans ?_ (castHom_heq Ht.obj (T.lastVertex_zero_eq (j.app 0 v)) _).symm)
  exact pulled_map_heq j Ht (n := 0) v _ _
    ((castHom_heq (pulled j Ht).obj (U.vertex_zero v).symm x).trans
      (castHom_heq Ht.obj (T.vertex_zero (j.app 0 v)).symm x).symm)

private def pulledDescentComparison {T : SemiBase.{uT}} {U : SemiBase.{0}} {S : Type} [Ring S]
    {G : GradedRingStr S} (j : SemiMap U T) (Ht : DgNerveDiagram.{0, uT, 0} T S G) :
    DescentComparison j (pulled j Ht) Ht.toH0Diagram where
  vertexIso v := isoCast (pulled_vertexDg j Ht v)
  edge_comm e := by
    have heq : ((isoCast (pulled_vertexDg j Ht (U.lastVertex e))).toFun.comp
          ((pulled j Ht).edgeChainMap e)) =
        (((Ht.toH0Diagram.pullback j).edge e).comp
          (isoCast (pulled_vertexDg j Ht (U.vertex e))).toFun) := by
      refine chainMap_ext fun x => eq_of_heq ?_
      change HEq ((isoCast (pulled_vertexDg j Ht (U.lastVertex e))).toFun.toHom.toLinearMap
          (((pulled j Ht).map e).toLinearMap x))
        ((ChainMap.cast (congrArg Ht.vertexDg (j.comm e _ _).symm)).toHom.toLinearMap
          ((Ht.map (j.app 1 e)).toLinearMap
            ((ChainMap.cast (congrArg Ht.vertexDg (j.comm e _ _))).toHom.toLinearMap
              ((isoCast (pulled_vertexDg j Ht (U.vertex e))).toFun.toHom.toLinearMap x))))
      refine (isoCast_heq (pulled_vertexDg j Ht (U.lastVertex e)) _).trans ?_
      refine HEq.trans ?_ (chainCast_heq (congrArg Ht.vertexDg (j.comm e _ _).symm) _).symm
      exact pulled_map_heq j Ht e x _
        ((chainCast_heq (congrArg Ht.vertexDg (j.comm e _ _)) _).trans
          (isoCast_heq (pulled_vertexDg j Ht (U.vertex e)) x)).symm
    rw [heq]
    exact chainHomotopic_refl _

/-- Main theorem for `EQ_CIRCLE_NERVE_PULLBACK`. -/
theorem proved :
  ∀ (T : FA.SemiBase.{uT}) (U : FA.SemiBase.{0}) (S : Type) [Ring S] (G : FA.GradedRingStr S)
    (j : FA.SemiMap U T) (Ht : FA.DgNerveDiagram.{0, uT, 0} T S G),
    ∃ D : FA.DgNerveDiagram.{0, 0, 0} U S G,
      Nonempty (FA.DescentComparison j D Ht.toH0Diagram) ∧
      (∀ v : U.cell 0, D.obj v = Ht.obj (j.app 0 v)) ∧
      (∀ {n : ℕ} (σ : U.cell n) (x : (D.obj (U.vertex σ)).carrier)
          (y : (Ht.obj (T.vertex (j.app n σ))).carrier),
          HEq x y → HEq ((D.map σ).toLinearMap x) ((Ht.map (j.app n σ)).toLinearMap y)) ∧
      (∀ (Z : FA.SimpBase.{0}) (π : FA.SemiMap T Z.toSemiBase),
        (∀ (e : T.cell 1) (h : T.vertex e = T.lastVertex e),
          FA.IsDegenerate Z (π.app 1 e) →
          FA.DgModule.ChainHomotopic
            ((FA.DgModule.ChainMap.cast (congrArg Ht.vertexDg h.symm)).comp (Ht.edgeChainMap e))
            (FA.DgModule.ChainMap.id (Ht.vertexDg (T.vertex e)))) →
        DegenerateEdgeIdentity (π.comp j) D) := by
  intro T U S _ G j Ht
  refine ⟨pulled j Ht, ⟨pulledDescentComparison j Ht⟩, fun _ => rfl,
    fun σ x y hxy => pulled_map_heq j Ht σ x y hxy, ?_⟩
  intro Z π hHt e h hdeg
  have hv0 : T.vertex (j.app 1 e) = j.app 0 (U.vertex e) :=
    (j.comm e (fun _ => 0) (strictMono_fin_one _)).symm
  have hv1 : T.lastVertex (j.app 1 e) = j.app 0 (U.lastVertex e) :=
    (j.comm e (fun _ => Fin.last 1) (strictMono_fin_one _)).symm
  have h' : T.vertex (j.app 1 e) = T.lastVertex (j.app 1 e) :=
    hv0.trans ((congrArg (j.app 0) h).trans hv1.symm)
  have hbase := hHt (j.app 1 e) h' hdeg
  have hA : Ht.vertexDg (T.vertex (j.app 1 e)) = (pulled j Ht).vertexDg (U.vertex e) :=
    (congrArg Ht.vertexDg hv0).trans (pulled_vertexDg j Ht (U.vertex e)).symm
  refine homotopic_heq hA hA ?_ (fun x x' hx => hx) hbase
  intro x x' hx
  change HEq ((ChainMap.cast (congrArg Ht.vertexDg h'.symm)).toHom.toLinearMap
      ((Ht.map (j.app 1 e)).toLinearMap x))
    ((ChainMap.cast (congrArg (pulled j Ht).vertexDg h.symm)).toHom.toLinearMap
      (((pulled j Ht).map e).toLinearMap x'))
  refine (chainCast_heq (congrArg Ht.vertexDg h'.symm) _).trans ?_
  refine HEq.trans ?_ (chainCast_heq (congrArg (pulled j Ht).vertexDg h.symm) _).symm
  exact (pulled_map_heq j Ht e x' x hx.symm).symm

end ImplicitAtlas.Full.EQ.CircleNervePullback

end
