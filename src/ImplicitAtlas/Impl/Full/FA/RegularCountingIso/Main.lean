import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.DegenerateDescent.Basic
import ImplicitAtlas.Impl.Full.FA.CountingDiagram.Main

/-!
# `H(X) ≅ H'(X)` in the everywhere regular case (Pardon Proposition 7.8.4)

A semisimplicial section `s` of the resolution `π : Z̃• → Z•` pulls the twisted resolution diagram
back to a diagram `H'(X)` on `Z•`.  Since `π ∘ s = id`, the descent comparison of any descended
diagram `H(X)`, restricted along `s`, identifies `H(X)` with `H'(X)`, compatibly with the descent
and uniquely so.  The matrix coefficient identity (7.8.2) identifies the maps of `H'(X)` with the
counting maps.
-/

noncomputable section
open scoped Classical

namespace ImplicitAtlas.Full.FA.RegularCountingIso

open ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.CountingDiagram

/-! ## Transport and cancellation in `H⁰(Ch_S)` -/

section Algebra

variable {S : Type} [Ring S] {G : GradedRingStr S}

theorem dgModule_ext (M : GradedModule.{0, 0} S G) (d d' : GradedModule.Hom M M 1)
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

theorem homotopic_heq {A B A' B' : DgModule S G} (hA : A = A') (hB : B = B')
    {f g : ChainMap A B} {f' g' : ChainMap A' B'}
    (hf : ∀ (x : A.toGradedModule.carrier) (x' : A'.toGradedModule.carrier), HEq x x' →
      HEq (f.toHom.toLinearMap x) (f'.toHom.toLinearMap x'))
    (hg : ∀ (x : A.toGradedModule.carrier) (x' : A'.toGradedModule.carrier), HEq x x' →
      HEq (g.toHom.toLinearMap x) (g'.toHom.toLinearMap x'))
    (h : ChainHomotopic f g) : ChainHomotopic f' g' := by
  subst hA hB
  have ef : f = f' := ChainMap.ext fun x => eq_of_heq (hf x x HEq.rfl)
  have eg : g = g' := ChainMap.ext fun x => eq_of_heq (hg x x HEq.rfl)
  subst ef eg
  exact h

theorem chainCast_heq {A B : DgModule S G} (h : A = B) (x : A.toGradedModule.carrier) :
    HEq ((ChainMap.cast h).toHom.toLinearMap x) x := by
  subst h
  rfl

/-- The identity, as an isomorphism between equal dg-modules. -/
def isoCast {A B : DgModule S G} (h : A = B) : H0Iso A B := by
  subst h
  exact H0Iso.refl A

theorem isoCast_heq {A B : DgModule S G} (h : A = B) (x : A.toGradedModule.carrier) :
    HEq ((isoCast h).toFun.toHom.toLinearMap x) x := by
  subst h
  rfl

theorem square_symm {A B C D : DgModule S G} (κ0 : H0Iso A C) (κ1 : H0Iso B D)
    {f : ChainMap A B} {g : ChainMap C D}
    (h : ChainHomotopic (κ1.toFun.comp f) (g.comp κ0.toFun)) :
    ChainHomotopic (κ1.invFun.comp g) (f.comp κ0.invFun) := by
  have h1 : ChainHomotopic (κ1.invFun.comp g)
      ((κ1.invFun.comp (g.comp κ0.toFun)).comp κ0.invFun) := by
    have := chainHomotopic_comp_left (κ1.invFun.comp g) (chainHomotopic_symm κ0.right_inv)
    rw [ChainMap.comp_id] at this
    exact this
  have h2 : ChainHomotopic ((κ1.invFun.comp (g.comp κ0.toFun)).comp κ0.invFun)
      ((κ1.invFun.comp (κ1.toFun.comp f)).comp κ0.invFun) :=
    chainHomotopic_comp_right (chainHomotopic_comp_left _ (chainHomotopic_symm h)) _
  have h3 : ChainHomotopic ((κ1.invFun.comp (κ1.toFun.comp f)).comp κ0.invFun)
      (f.comp κ0.invFun) := by
    have := chainHomotopic_comp_right κ1.left_inv f
    rw [ChainMap.id_comp] at this
    exact chainHomotopic_comp_right this _
  exact chainHomotopic_trans h1 (chainHomotopic_trans h2 h3)

theorem cancel_right {A B C : DgModule S G} (κ : H0Iso A B) {f g : ChainMap B C}
    (h : ChainHomotopic (f.comp κ.toFun) (g.comp κ.toFun)) : ChainHomotopic f g := by
  have step : ∀ k : ChainMap B C, ChainHomotopic k ((k.comp κ.toFun).comp κ.invFun) := by
    intro k
    have := chainHomotopic_comp_left k (chainHomotopic_symm κ.right_inv)
    rw [ChainMap.comp_id] at this
    exact this
  exact chainHomotopic_trans (step f)
    (chainHomotopic_trans (chainHomotopic_comp_right h _) (chainHomotopic_symm (step g)))

/-- An isomorphism of `H⁰`-diagrams commutes with pulled-back edge maps. -/
theorem pullback_comm {T : SemiBase.{1}} {Z : SemiBase.{0}}
    {H₁ H₂ : H0Diagram.{0, 0, 0} Z S G} (φ : H0DiagramIso H₁ H₂) (π : SemiMap T Z)
    (t : T.cell 1) :
    ChainHomotopic
      ((φ.vertexIso (π.app 0 (T.lastVertex t))).toFun.comp ((H₁.pullback π).edge t))
      (((H₂.pullback π).edge t).comp (φ.vertexIso (π.app 0 (T.vertex t))).toFun) := by
  have key : ∀ (a b : Z.cell 0) (e : Z.cell 1) (ha : a = Z.vertex e) (hb : b = Z.lastVertex e),
      ChainHomotopic
        ((φ.vertexIso b).toFun.comp ((ChainMap.cast (congrArg H₁.obj hb.symm)).comp
          ((H₁.edge e).comp (ChainMap.cast (congrArg H₁.obj ha)))))
        (((ChainMap.cast (congrArg H₂.obj hb.symm)).comp
          ((H₂.edge e).comp (ChainMap.cast (congrArg H₂.obj ha)))).comp
            (φ.vertexIso a).toFun) := by
    rintro a b e rfl rfl
    exact φ.edge_comm e
  exact key _ _ _ (π.comm t _ _) (π.comm t _ _)

end Algebra

/-! ## The pulled-back diagram along a section -/

section Pulled

variable {Z : SemiBase.{0}} {T : SemiBase.{1}} {S : Type} [Ring S] {G : GradedRingStr S}
  (s : SemiMap Z T) (D : DgNerveDiagram.{0, 1, 0} T S G)

/-- The diagram `s^* D`. -/
def pulled : DgNerveDiagram.{0, 0, 0} Z S G :=
  comapDiagram s (fun z => D.obj (s.app 0 z)) D (fun _ => LinearEquiv.refl S _)
    (fun _ _ _ => Iff.rfl)

theorem pulled_map_heq {n : ℕ} (σ : Z.cell n) (x : (D.obj (s.app 0 (Z.vertex σ))).carrier)
    (y : (D.obj (T.vertex (s.app n σ))).carrier) (hxy : HEq x y) :
    HEq (((pulled s D).map σ).toLinearMap x) ((D.map (s.app n σ)).toLinearMap y) := by
  have h := comapDiagram_intertwine s (fun z => D.obj (s.app 0 z)) D
    (fun _ => LinearEquiv.refl S _) (fun _ _ _ => Iff.rfl) σ x
  have e : objCongr D.obj (s.comm σ (fun _ => 0) (strictMono_fin_one _)) x = y :=
    eq_of_heq ((objCongr_heq _ _ _).trans hxy)
  rw [← e]
  exact h

theorem castHom_heq {ι : Type*} (obj : ι → GradedModule.{0, 0} S G) {a b : ι} (h : a = b)
    (x : (obj a).carrier) : HEq ((GradedModule.castHom (congrArg obj h)).toLinearMap x) x := by
  subst h
  rfl

theorem pulled_vertexDg (z : Z.cell 0) :
    (pulled s D).vertexDg z = D.vertexDg (s.app 0 z) := by
  refine dgModule_ext (D.obj (s.app 0 z)) ((pulled s D).vertexDiff z)
    (D.vertexDiff (s.app 0 z)) _ _ (fun x => eq_of_heq ?_)
  show HEq ((GradedModule.castHom (congrArg (pulled s D).obj (Z.lastVertex_zero_eq z))).toLinearMap
      (((pulled s D).map (n := 0) z).toLinearMap
        ((GradedModule.castHom (congrArg (pulled s D).obj (Z.vertex_zero z).symm)).toLinearMap x)))
    ((GradedModule.castHom (congrArg D.obj (T.lastVertex_zero_eq (s.app 0 z)))).toLinearMap
      ((D.map (n := 0) (s.app 0 z)).toLinearMap
        ((GradedModule.castHom (congrArg D.obj (T.vertex_zero (s.app 0 z)).symm)).toLinearMap x)))
  refine (castHom_heq (pulled s D).obj (Z.lastVertex_zero_eq z) _).trans
    (HEq.trans ?_ (castHom_heq D.obj (T.lastVertex_zero_eq (s.app 0 z)) _).symm)
  exact pulled_map_heq s D (n := 0) z _ _
    ((castHom_heq (pulled s D).obj (Z.vertex_zero z).symm x).trans
      (castHom_heq D.obj (T.vertex_zero (s.app 0 z)).symm x).symm)

end Pulled

/-! ## Comparison with a descended diagram -/

section Compare

variable {X : SimpBase.{0}} {T : SemiBase.{1}} {S : Type} [Ring S] {G : GradedRingStr S}
  (π : SemiMap T X.toSemiBase) (s : SemiMap X.toSemiBase T)
  (hs : ∀ (n : ℕ) (σ : X.toSemiBase.cell n), π.app n (s.app n σ) = σ)
  (Htilde : DgNerveDiagram.{0, 1, 0} T S G) (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
  (cDesc : DescentComparison π Htilde Hdiag)

theorem desc_heq {v w : T.cell 0} (h : v = w) (x : (Htilde.obj v).carrier)
    (x' : (Htilde.obj w).carrier) (hx : HEq x x') :
    HEq ((cDesc.vertexIso v).toFun.toHom.toLinearMap x)
      ((cDesc.vertexIso w).toFun.toHom.toLinearMap x') := by
  subst h
  cases hx
  rfl

theorem edge_heq' {a b : X.toSemiBase.cell 1} (h : a = b)
    (y : (Hdiag.obj (X.toSemiBase.vertex a)).toGradedModule.carrier)
    (y' : (Hdiag.obj (X.toSemiBase.vertex b)).toGradedModule.carrier) (hy : HEq y y') :
    HEq ((Hdiag.edge a).toHom.toLinearMap y) ((Hdiag.edge b).toHom.toLinearMap y') := by
  subst h
  cases hy
  rfl

/-- The descent comparison restricted along the section. -/
def sectionIso (z : X.toSemiBase.cell 0) :
    H0Iso ((pulled s Htilde).vertexDg z) (Hdiag.obj z) :=
  (isoCast (pulled_vertexDg s Htilde z)).trans
    ((cDesc.vertexIso (s.app 0 z)).trans (isoCast (congrArg Hdiag.obj (hs 0 z))))

theorem sectionIso_heq (z : X.toSemiBase.cell 0) (x : (Htilde.obj (s.app 0 z)).carrier)
    (w : (Htilde.obj (s.app 0 z)).carrier) (h : HEq x w) :
    HEq ((sectionIso π s hs Htilde Hdiag cDesc z).toFun.toHom.toLinearMap x)
      ((cDesc.vertexIso (s.app 0 z)).toFun.toHom.toLinearMap w) := by
  refine (isoCast_heq (congrArg Hdiag.obj (hs 0 z)) _).trans ?_
  exact desc_heq π Htilde Hdiag cDesc rfl _ _
    ((isoCast_heq (pulled_vertexDg s Htilde z) x).trans h)

theorem sectionIso_comm (e : X.toSemiBase.cell 1) :
    ChainHomotopic
      ((sectionIso π s hs Htilde Hdiag cDesc (X.toSemiBase.lastVertex e)).toFun.comp
        ((pulled s Htilde).edgeChainMap e))
      ((Hdiag.edge e).comp
        (sectionIso π s hs Htilde Hdiag cDesc (X.toSemiBase.vertex e)).toFun) := by
  have h0 : T.vertex (s.app 1 e) = s.app 0 (X.toSemiBase.vertex e) :=
    (s.comm e (fun _ => 0) (strictMono_fin_one _)).symm
  have h1 : T.lastVertex (s.app 1 e) = s.app 0 (X.toSemiBase.lastVertex e) :=
    (s.comm e (fun _ => Fin.last 1) (strictMono_fin_one _)).symm
  have hA : Htilde.vertexDg (T.vertex (s.app 1 e)) =
      (pulled s Htilde).vertexDg (X.toSemiBase.vertex e) :=
    (congrArg Htilde.vertexDg h0).trans (pulled_vertexDg s Htilde _).symm
  have hB : Hdiag.obj (π.app 0 (T.lastVertex (s.app 1 e))) =
      Hdiag.obj (X.toSemiBase.lastVertex e) :=
    congrArg Hdiag.obj ((π.comm (s.app 1 e) (fun _ => Fin.last 1) (strictMono_fin_one _)).trans
      (congrArg X.toSemiBase.lastVertex (hs 1 e)))
  refine homotopic_heq hA hB (fun x x' hx => ?_) (fun x x' hx => ?_)
    (cDesc.edge_comm (s.app 1 e))
  · have hm : HEq (((pulled s Htilde).map e).toLinearMap x')
        ((Htilde.map (s.app 1 e)).toLinearMap x) :=
      pulled_map_heq s Htilde e x' x hx.symm
    let w : (Htilde.obj (s.app 0 (X.toSemiBase.lastVertex e))).carrier :=
      ((pulled s Htilde).map e).toLinearMap x'
    refine HEq.trans ?_ (sectionIso_heq π s hs Htilde Hdiag cDesc _ w w HEq.rfl).symm
    exact desc_heq π Htilde Hdiag cDesc h1 _ w hm.symm
  · refine (chainCast_heq _ _).trans ?_
    refine edge_heq' Hdiag (hs 1 e) _ _ ?_
    refine (chainCast_heq _ _).trans ?_
    let w : (Htilde.obj (s.app 0 (X.toSemiBase.vertex e))).carrier := x'
    refine HEq.trans ?_ (sectionIso_heq π s hs Htilde Hdiag cDesc _ w w HEq.rfl).symm
    exact desc_heq π Htilde Hdiag cDesc h0 x w hx

include hs in
/-- **Proposition 7.8.4**: a descended diagram is canonically isomorphic to `s^* H̃`. -/
theorem comparison :
    ∃ cCount : DescentComparison π Htilde (pulled s Htilde).toH0Diagram,
    ∃ φ : H0DiagramIso Hdiag (pulled s Htilde).toH0Diagram,
      (∀ v : T.cell 0,
        ChainHomotopic
          ((φ.vertexIso (π.app 0 v)).toFun.comp (cDesc.vertexIso v).toFun)
          (cCount.vertexIso v).toFun) ∧
      (∀ ψ : H0DiagramIso Hdiag (pulled s Htilde).toH0Diagram,
        (∀ v : T.cell 0,
          ChainHomotopic
            ((ψ.vertexIso (π.app 0 v)).toFun.comp (cDesc.vertexIso v).toFun)
            (cCount.vertexIso v).toFun) →
        H0DiagramIso.Equiv φ ψ) := by
  let φ : H0DiagramIso Hdiag (pulled s Htilde).toH0Diagram :=
    { vertexIso := fun z => (sectionIso π s hs Htilde Hdiag cDesc z).symm
      edge_comm := fun e => square_symm _ _ (sectionIso_comm π s hs Htilde Hdiag cDesc e) }
  let cCount : DescentComparison π Htilde (pulled s Htilde).toH0Diagram :=
    { vertexIso := fun v => (cDesc.vertexIso v).trans (φ.vertexIso (π.app 0 v))
      edge_comm := fun t => by
        have h1 := chainHomotopic_comp_left (φ.vertexIso (π.app 0 (T.lastVertex t))).toFun
          (cDesc.edge_comm t)
        have h2 := chainHomotopic_comp_right (pullback_comm φ π t)
          (cDesc.vertexIso (T.vertex t)).toFun
        rw [ChainMap.comp_assoc] at h2
        show ChainHomotopic
          (((φ.vertexIso (π.app 0 (T.lastVertex t))).toFun.comp
            (cDesc.vertexIso (T.lastVertex t)).toFun).comp (Htilde.edgeChainMap t))
          ((((pulled s Htilde).toH0Diagram.pullback π).edge t).comp
            ((φ.vertexIso (π.app 0 (T.vertex t))).toFun.comp
              (cDesc.vertexIso (T.vertex t)).toFun))
        rw [ChainMap.comp_assoc,
          ← ChainMap.comp_assoc (((pulled s Htilde).toH0Diagram.pullback π).edge t)]
        exact chainHomotopic_trans h1 h2 }
  refine ⟨cCount, φ, fun v => chainHomotopic_refl _, fun ψ hψ z => ?_⟩
  have key : ∀ a : X.toSemiBase.cell 0, a = z →
      ChainHomotopic (ψ.vertexIso a).toFun (φ.vertexIso a).toFun →
      ChainHomotopic (ψ.vertexIso z).toFun (φ.vertexIso z).toFun := by
    rintro a rfl h
    exact h
  have h' : ChainHomotopic
      ((ψ.vertexIso (π.app 0 (s.app 0 z))).toFun.comp (cDesc.vertexIso (s.app 0 z)).toFun)
      ((φ.vertexIso (π.app 0 (s.app 0 z))).toFun.comp (cDesc.vertexIso (s.app 0 z)).toFun) :=
    hψ (s.app 0 z)
  exact chainHomotopic_symm (key _ (hs 0 z) (cancel_right (cDesc.vertexIso (s.app 0 z)) h'))

end Compare

/-! ## Proposition 7.8.4 -/

theorem action_coord_cast {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {R : Type}
    [CommRing R] {v w : X.toSemiBase.cell 0} (h : v = w)
    (u : ↥(novikovSubmodule R (P.grade v) (P.action v))) (q : P.gen w) :
    ((Equiv.cast (congrArg (fun a => ↥(novikovSubmodule R (P.grade a) (P.action a))) h)) u).1 q =
      u.1 (cast (congrArg P.gen h.symm) q) := by
  subst h
  rfl

/-- **Proposition 7.8.4** (p. 73): in the everywhere regular case the descended diagram `H(X)` is
canonically isomorphic to the diagram `H'(X)` obtained by restricting along a section of the
resolution, and the maps of `H'(X)` are the counting maps. -/
theorem regularCounting (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type)
    [Group H] (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (_hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (_hX : Nonempty (X.cell 0))
    (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
    (hπ : ∀ (n : ℕ) (ρ : ResolutionData E A ω R n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    (hlift : boundaryLifting π)
    (S : Type) [Ring S] (G : GradedRingStr S)
    (Htilde : DgNerveDiagram.{0, 1, 0} (resolutionSemiBase F) S G)
    (carrierEquiv : ∀ v : (resolutionSemiBase F).cell 0,
      (Htilde.obj v).carrier ≃ novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (reg : ∀ (v : X.cell 0) (p : P.gen v),
      Set (degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p))
    (orient : ∀ (v : X.cell 0) (p : P.gen v),
      degenerateFlowSpace E (degenerateSimplex X v)
        (degenerateSimplex_vertex X v) (degenerateSimplex_lastVertex X v) 1 p p → R)
    (hfin : ZeroVirtualDimensionFinite E)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ) :
    (∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
      ∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
        (cDesc : DescentComparison π Htilde Hdiag),
        RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
          Hprime reg orient) ∧
    (IsResolutionDiagram Htilde carrierEquiv →
      IsEverywhereRegular A.toCornerAtlas →
      MatrixCoefficientStatement E A ω orientEval hfin R →
      ∃ Hprime : DgNerveDiagram.{0, 0, 0} X.toSemiBase S G,
      ∃ e : ∀ z : X.cell 0,
          (Hprime.obj z).carrier ≃ novikovSubmodule R (P.grade z) (P.action z),
        IsCountingDiagram E ω orientEval hfin R Hprime e ∧
        ∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
          (cDesc : DescentComparison π Htilde Hdiag),
          RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
            Hprime reg orient) := by
  obtain ⟨s, hs⟩ := exists_semiSection π hlift
  have main : ∀ (Hdiag : H0Diagram.{0, 0, 0} X.toSemiBase S G)
      (cDesc : DescentComparison π Htilde Hdiag),
      RegularCountingStatement E A ω orientEval hfin R Γ F π S G Htilde Hdiag cDesc
        (pulled s Htilde) reg orient := by
    intro Hdiag cDesc _ _ _ _ _ _
    exact comparison π s hs Htilde Hdiag cDesc
  refine ⟨⟨pulled s Htilde, main⟩, fun hres hreg hmatrix => ?_⟩
  have hρ : ∀ (n : ℕ) (σ : X.toSemiBase.cell n),
      (s.app n σ : ResolutionData E A ω R n).toSemiMap.app n (topStdSimplex n) = σ :=
    fun n σ => (hπ n _).symm.trans (hs n σ)
  have ev0 : ∀ z : X.toSemiBase.cell 0,
      (s.app 0 z : ResolutionData E A ω R 0).toSemiMap.app 0 (topStdSimplex 0) = z :=
    fun z => (hπ 0 _).symm.trans (hs 0 z)
  let e : ∀ z : X.cell 0,
      ((pulled s Htilde).obj z).carrier ≃ novikovSubmodule R (P.grade z) (P.action z) :=
    fun z => (carrierEquiv (s.app 0 z)).trans
      (Equiv.cast (congrArg (fun v => ↥(novikovSubmodule R (P.grade v) (P.action v))) (ev0 z)))
  refine ⟨pulled s Htilde, e, ?_, main⟩
  intro n σ x
  funext q
  have coordT : ∀ {v w : (resolutionSemiBase F).cell 0} (_ : v = w) {y : (Htilde.obj v).carrier}
      {y' : (Htilde.obj w).carrier} (_ : HEq y y')
      {p : P.gen (v.toSemiMap.app 0 (topStdSimplex 0))}
      {p' : P.gen (w.toSemiMap.app 0 (topStdSimplex 0))} (_ : HEq p p'),
      (carrierEquiv v y).1 p = (carrierEquiv w y').1 p' := by
    intro v w h y y' hy p p' hp
    subst h
    cases hy
    cases hp
    rfl
  let ρ : ResolutionData E A ω R n := s.app n σ
  have ev : ((resolutionSemiBase F).vertex (s.app n σ)).toSemiMap.app 0 (topStdSimplex 0) =
      X.toSemiBase.vertex σ :=
    (hπ 0 _).symm.trans ((π.comm (s.app n σ) (fun _ => 0) (strictMono_fin_one _)).trans
      (congrArg X.toSemiBase.vertex (hs n σ)))
  have el : ((resolutionSemiBase F).lastVertex (s.app n σ)).toSemiMap.app 0 (topStdSimplex 0) =
      X.toSemiBase.lastVertex σ :=
    (hπ 0 _).symm.trans ((π.comm (s.app n σ) (fun _ => Fin.last n) (strictMono_fin_one _)).trans
      (congrArg X.toSemiBase.lastVertex (hs n σ)))
  have h0 : (resolutionSemiBase F).vertex (s.app n σ) = s.app 0 (X.toSemiBase.vertex σ) :=
    (s.comm σ (fun _ => 0) (strictMono_fin_one _)).symm
  have h1 : (resolutionSemiBase F).lastVertex (s.app n σ) =
      s.app 0 (X.toSemiBase.lastVertex σ) :=
    (s.comm σ (fun _ => Fin.last n) (strictMono_fin_one _)).symm
  let x0 : (Htilde.obj ((resolutionSemiBase F).vertex (s.app n σ))).carrier :=
    objCongr Htilde.obj h0.symm x
  have hx0 : HEq x0 x := objCongr_heq _ _ _
  have hy : HEq (((pulled s Htilde).map σ).toLinearMap x)
      ((Htilde.map (s.app n σ)).toLinearMap x0) :=
    pulled_map_heq s Htilde σ x x0 hx0.symm
  have res := hres (s.app n σ) x0 (cast (congrArg P.gen el.symm) q)
  refine (action_coord_cast (ev0 _) _ q).trans ?_
  refine (coordT h1.symm hy (p' := cast (congrArg P.gen el.symm) q)
    ((cast_heq _ _).trans (cast_heq _ _).symm)).trans (res.trans ?_)
  refine (finsum_congr fun p => ?_).trans
    (finsum_comp_equiv (Equiv.cast (congrArg P.gen ev))
      (f := fun p => (e (X.toSemiBase.vertex σ) x).1 p *
        (regularCountAt E ω orientEval hfin σ p q : R)))
  simp only [Equiv.cast_apply]
  congr 1
  · refine Eq.trans ?_ (action_coord_cast (ev0 _) _ _).symm
    exact coordT h0 hx0 ((cast_heq _ _).trans (cast_heq _ _)).symm
  · exact (coeff_eq hmatrix hreg ρ _ _).trans
      (congrArg (fun k : ℤ => (k : R)) (regularCountAt_heq (hρ n σ)
        ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
        ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))))

end ImplicitAtlas.Full.FA.RegularCountingIso
end
