import ImplicitAtlas.Impl.Full.FA.ResolutionExistence.Assembly
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Main
import ImplicitAtlas.Impl.Full.EQ.MFReplacementLift.Main

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open scoped Classical
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem verify_EQ_MF_REPLACEMENT_LIFT :
  (∀ {Z : SemiBase.{0}}
      (P : Generators.{0,0} Z) (R : Type) [CommRing R],
    ∃ (K : FModule (SuperComplex R) P) (e : ∀ t, R ≃ₗ[R] (K.obj t).X 0),
      (∀ t (i : ℤ), i ≠ 0 → Subsingleton ↥((K.obj t).X i)) ∧
      (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (q : P.gen (Z.vertexAt t.σ k))
        (hl : 0 < k.val ∨ P.action _ t.p < P.action _ q)
        (hr : k.val < t.n ∨ P.action _ q < P.action _ t.q) (a b : R),
        ((K.prod t k q hl hr).f 0).hom
          (FreeResolution.tensorElem _ _ 0 0 0 rfl (e (t.left k q hl) a)
            (e (t.right k q hr) b)) = e t (a * b)) ∧
      (∀ (t : FlowTriple P) (k : Fin (t.n + 1)) (h0 : 0 < k.val) (hn : k.val < t.n) (a : R),
        ((K.face t k h0 hn).f 0).hom (e (t.omit k h0 hn) a) = e t a)) ∧
  (∀ {R : Type} [CommRing R]
      {S : Type} [PartialOrder S] [Fintype S] (D : HA.Diagram R S)
      (C : SuperComplex R) (B : S → SuperComplex R),
    (C ≅ HA.totalDiagram D) → (∀ s u (h : s ≤ u), D.obj s u h ≅ B u) →
    (∀ u (n : ℤ), Module.Free R ((B u).X n)) → Cofibrant R C) ∧
  (∀ {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {R : Type} [CommRing R]
      {V W : FModule (SuperComplex R) P} (sStar : FModule.Hom V W)
      (c : Resolution.ChainSystemData V FreeResolution.cochainDegree),
    (∀ t, Cofibrant R (W.obj t)) → (∀ t, Finite (W.Strata t)) →
    ∃ (r : W.CofibrantReplacement)
      (l : Resolution.ChainSystemData r.Q FreeResolution.cochainDegree),
      ∀ t, ((r.π.app t).f (FreeResolution.cochainDegree t)).hom (l.chain t) =
        ((sStar.app t).f (FreeResolution.cochainDegree t)).hom (c.chain t)) ∧
  (∀ {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {R : Type} [CommRing R] {H : Type} [Group H]
      (ρ : GeneratorAction Z P H)
      {V W : FModule (SuperComplex R) P} (sStar : FModule.Hom V W)
      (c : Resolution.ChainSystemData V FreeResolution.cochainDegree)
      (b : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t)),
    (∀ t, Cofibrant R (W.obj t)) → (∀ t, Finite (W.Strata t)) →
    (
      (∀ t, HEq (b 1 t) (𝟙 (W.obj t))) ∧
      (∀ g h t, HEq (b (g * h) t) (b h t ≫ b g (ρ.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
        W.toFModuleData.faceMap d ≫ b g T = b g U ≫ W.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
        W.toFModuleData.prodMap d ≫ b g T = (b g U ⊗ b g V) ≫ W.toFModuleData.prodMap d')) →
    (∀ g t, HEq (((b g t).f (FreeResolution.cochainDegree t)).hom
      ((ResolutionExistence.push sStar c).chain t))
      ((ResolutionExistence.push sStar c).chain (ρ.triple g t))) →
    (
      (∀ g : H, Even (ρ.gr g)) ∨
        ((∀ (T U V : FlowTriple P), ProdDatum T U V → (ResolutionExistence.push sStar c).chain U = 0 ∨ (ResolutionExistence.push sStar c).chain V = 0) ∧
          (∀ (T X : FlowTriple P), FaceDatum T X → (ResolutionExistence.push sStar c).chain X = 0))) →
    ∃ (r : W.CofibrantReplacement)
      (a : ∀ (g : H) (t : FlowTriple P), r.Q.obj t ⟶ r.Q.obj (ρ.triple g t))
      (l : Resolution.ChainSystemData r.Q FreeResolution.cochainDegree),
      (
      (∀ t, HEq (a 1 t) (𝟙 (r.Q.obj t))) ∧
      (∀ g h t, HEq (a (g * h) t) (a h t ≫ a g (ρ.triple h t))) ∧
      (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
        (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
        r.Q.toFModuleData.faceMap d ≫ a g T = a g U ≫ r.Q.toFModuleData.faceMap d') ∧
      (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
        (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
        d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
        r.Q.toFModuleData.prodMap d ≫ a g T = (a g U ⊗ a g V) ≫ r.Q.toFModuleData.prodMap d')) ∧
      (∀ g t, r.π.app t ≫ b g t = a g t ≫ r.π.app (ρ.triple g t)) ∧
      (∀ t, ((r.π.app t).f (FreeResolution.cochainDegree t)).hom (l.chain t) =
        ((sStar.app t).f (FreeResolution.cochainDegree t)).hom (c.chain t)) ∧
      (∀ g t, HEq (((a g t).f (FreeResolution.cochainDegree t)).hom (l.chain t))
        (l.chain (ρ.triple g t)))) :=
  @ImplicitAtlas.Full.EQ.MFReplacementLift.proved
