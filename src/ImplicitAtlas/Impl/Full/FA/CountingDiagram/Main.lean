import ImplicitAtlas.Specs.Full.FA.FlowDescent
import ImplicitAtlas.Impl.Full.FA.TwistedRelations.Main
import ImplicitAtlas.Impl.Full.FA.CountingDiagram.Section
import ImplicitAtlas.Impl.Full.FA.CountingDiagram.Transport

/-!
# The regular counting diagram `H'(X)` (Pardon Proposition 7.8.4, (7.8.1))

The counting maps over `Z•` are obtained from the twisted resolution diagram of Definition 7.7.3:
a semisimplicial section of the resolution `Z̃• → Z•` pulls that diagram back to `Z•`, and the
matrix coefficient identity (7.8.2) identifies the pulled-back maps with the counting maps.
-/

noncomputable section
open scoped Classical

namespace ImplicitAtlas.Full.FA.CountingDiagram

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

theorem action_cast {a b : X.toSemiBase.cell 0} (h : a = b) (x : P.gen a) :
    P.action b (cast (congrArg P.gen h) x) = P.action a x := by
  subst h
  rfl

/-- The action on the pulled-back generators is the action of `E`. -/
theorem pulled_action {n : ℕ} (ρ : ResolutionData E A ω R n)
    (v : (SemiBase.stdSimplex n).cell 0) :
    pullbackGenAction ρ v = diagramGenAction E (ρ.toSemiMap.app 0 v) := by
  obtain ⟨pid⟩ := ρ.pullback_pinned
  apply MulAction.ext
  funext g p
  exact pid.gen_act v g p

/-- Items 1–4 of the counting diagram statement, for a map between two vertex modules. -/
def EdgeProps (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (n : ℕ) (z0 zn : X.toSemiBase.cell 0)
    (f : (P.gen z0 → R) → (P.gen zn → R)) : Prop :=
  (∀ x ∈ novikovSubmodule R (P.grade z0) (P.action z0),
    f x ∈ novikovSubmodule R (P.grade zn) (P.action zn)) ∧
  (∀ x ∈ novikovSubmodule R (P.grade z0) (P.action z0),
    ∀ y ∈ novikovSubmodule R (P.grade z0) (P.action z0), f (x + y) = f x + f y) ∧
  (∀ (r : R), ∀ x ∈ novikovSubmodule R (P.grade z0) (P.action z0), f (r • x) = r • f x) ∧
  (∀ (d : ℤ) (x : P.gen z0 → R), x ∈ novikovPiece R (P.grade z0) (P.action z0) d →
    f x ∈ novikovPiece R (P.grade zn) (P.action zn) (d + (1 - (n : ℤ)))) ∧
  (∃ C : ℝ, ∀ M : ℝ, ∀ x ∈ novikovFiltration R (P.grade z0) (P.action z0) M,
    f x ∈ novikovFiltration R (P.grade zn) (P.action zn) (M - C)) ∧
  (letI : MulAction H (P.gen z0) := diagramGenAction E z0
   letI : MulAction H (P.gen zn) := diagramGenAction E zn
   ∀ c ∈ novikovSeries (R := R) Γ.gr Γ.a,
     ∀ x ∈ novikovSeries (R := R) (P.grade z0) (P.action z0),
       f (novikovAct c x) = novikovAct c (f x))

theorem edgeProps_transfer {Γ : GradedActionGroup H} {n : ℕ}
    {z0 zn w0 wn : X.toSemiBase.cell 0}
    {f : (P.gen z0 → R) → (P.gen zn → R)} {f' : (P.gen w0 → R) → (P.gen wn → R)}
    (h0 : z0 = w0) (hn : zn = wn) (hf : HEq f f') (h : EdgeProps E R Γ n z0 zn f) :
    EdgeProps E R Γ n w0 wn f' := by
  subst h0 hn
  rw [← eq_of_heq hf]
  exact h

theorem edge_heq {z0 zn w0 wn : X.toSemiBase.cell 0} (h0 : z0 = w0) (hn : zn = wn)
    (a : P.gen z0 → P.gen zn → R) (b : P.gen w0 → P.gen wn → R)
    (hab : ∀ p q, a p q = b (cast (congrArg P.gen h0) p) (cast (congrArg P.gen hn) q)) :
    HEq (fun (x : P.gen z0 → R) (q : P.gen zn) => ∑ᶠ p, x p * a p q)
      (fun (x : P.gen w0 → R) (q : P.gen wn) => ∑ᶠ p, x p * b p q) := by
  subst h0 hn
  have : a = b := funext fun p => funext fun q => hab p q
  subst this
  rfl

/-- (7.8.2) for the top simplex, in the form of `regularCountAt`. -/
theorem coeff_eq
    {orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ}
    {hfin : ZeroVirtualDimensionFinite E}
    (hmatrix : MatrixCoefficientStatement E A ω orientEval hfin R)
    (hreg : IsEverywhereRegular A.toCornerAtlas) {n : ℕ} (ρ : ResolutionData E A ω R n)
    (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
      ((SemiBase.stdSimplex n).vertex (topStdSimplex n)))
    (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
      ((SemiBase.stdSimplex n).lastVertex (topStdSimplex n))) :
    twistedCoefficientAt ρ (topStdSimplex n) p q =
      (regularCountAt E ω orientEval hfin (ρ.toSemiMap.app n (topStdSimplex n))
        (cast (congrArg P.gen
          (ρ.toSemiMap.comm (topStdSimplex n) (fun _ => 0) (strictMono_fin_one _))) p)
        (cast (congrArg P.gen
          (ρ.toSemiMap.comm (topStdSimplex n) (fun _ => Fin.last n) (strictMono_fin_one _))) q)
        : R) := by
  have h0 := ρ.toSemiMap.comm (topStdSimplex n) (fun _ => 0) (strictMono_fin_one _)
  have hn := ρ.toSemiMap.comm (topStdSimplex n) (fun _ => Fin.last n) (strictMono_fin_one _)
  unfold twistedCoefficientAt regularCountAt
  split_ifs with h h' h'
  · exact hmatrix hreg ρ ⟨n, topStdSimplex n, p, q, h⟩
  · exact absurd (h.imp id fun hlt => lt_of_eq_of_lt (action_cast h0 p)
      (lt_of_lt_of_eq hlt (action_cast hn q).symm)) h'
  · exact absurd (h'.imp id fun hlt => lt_of_eq_of_lt (action_cast h0 p).symm
      (lt_of_lt_of_eq hlt (action_cast hn q))) h
  · exact Int.cast_zero.symm

theorem regularCountAt_heq
    {orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ}
    {hfin : ZeroVirtualDimensionFinite E} {n : ℕ} {σ τ : X.toSemiBase.cell n} (h : σ = τ)
    {p : P.gen (X.toSemiBase.vertex σ)} {p' : P.gen (X.toSemiBase.vertex τ)}
    {q : P.gen (X.toSemiBase.lastVertex σ)} {q' : P.gen (X.toSemiBase.lastVertex τ)}
    (hp : HEq p p') (hq : HEq q q') :
    regularCountAt E ω orientEval hfin σ p q = regularCountAt E ω orientEval hfin τ p' q' := by
  subst h
  cases hp
  cases hq
  rfl

theorem coord_heq {S : Type} [Ring S] {G : GradedRingStr S}
    {obj : X.toSemiBase.cell 0 → GradedModule.{0, 0} S G}
    (carrierEquiv : ∀ v, (obj v).carrier ≃ novikovSubmodule R (P.grade v) (P.action v))
    {v w : X.toSemiBase.cell 0} (h : v = w) {y : (obj v).carrier} {y' : (obj w).carrier}
    (hy : HEq y y') {q : P.gen v} {q' : P.gen w} (hq : HEq q q') :
    (carrierEquiv v y).1 q = (carrierEquiv w y').1 q' := by
  subst h
  cases hy
  cases hq
  rfl

/-- **Proposition 7.8.4, (7.8.1)** (p. 73): the counting maps preserve the Novikov modules, are
linear, graded, action bounded and equivariant, and form a differential graded nerve diagram. -/
theorem countingDiagram (X : SimpBase.{0}) (P : Generators.{0, 0} X.toSemiBase) (H : Type)
    [Group H] (E : EquivariantFlowCategoryDiagram X.toSemiBase P H) (A : EquivariantCornerAtlas E)
    (ω : CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (Γ : GradedActionGroup H) (hΓ : Γ.gr = E.gen.gr ∧ Γ.a = E.gen.a)
    (hX : Nonempty (X.cell 0))
    (F : ResolutionFaceData E A ω R) (π : SemiMap (resolutionSemiBase F) X.toSemiBase)
    (hπ : ∀ (n : ℕ) (ρ : ResolutionData E A ω R n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    (hlift : boundaryLifting π)
    (hfin : ZeroVirtualDimensionFinite E)
    (orientEval : ∀ (t : FlowTriple P) (h : E.X.Supp t)
      (x : CornerSpace E.toFlowCategoryDiagram t (FModule.Strata.top E.X t h)),
      ↥((ω.O t (FModule.Strata.top E.X t h)).fiber x) →ₗ[ℤ] ℤ)
    (hmatrix : MatrixCoefficientStatement E A ω orientEval hfin R)
    (S : Type) [Ring S] (G : GradedRingStr S)
    (obj : X.cell 0 → GradedModule.{0, 0} S G)
    (carrierEquiv : ∀ v, (obj v).carrier ≃ novikovSubmodule R (P.grade v) (P.action v)) :
    CountingDiagramStatement E A ω orientEval hfin R Γ S G obj carrierEquiv := by
  intro _ hreg
  obtain ⟨s, hs⟩ := exists_semiSection π hlift
  let r : ∀ n, X.toSemiBase.cell n → ResolutionData E A ω R n := fun n σ => s.app n σ
  have hρ : ∀ (n : ℕ) (σ : X.toSemiBase.cell n),
      (r n σ).toSemiMap.app n (topStdSimplex n) = σ :=
    fun n σ => (hπ n _).symm.trans (hs n σ)
  have hι : ∀ z : X.toSemiBase.cell 0, z = (r 0 z).toSemiMap.app 0 (topStdSimplex 0) :=
    fun z => (hs 0 z).symm.trans (hπ 0 _)
  obtain ⟨h1, h2⟩ := TwistedRelations.twistedResolutionMaps X P H E A ω R Γ hΓ hX F S G
    (fun v => obj (v.toSemiMap.app 0 (topStdSimplex 0)))
    (fun v => carrierEquiv (v.toSemiMap.app 0 (topStdSimplex 0)))
  refine ⟨fun {n} σ => ?_, fun ⟨act, hpres⟩ => ?_⟩
  · have key : ∀ (ρ : ResolutionData E A ω R n), ρ.toSemiMap.app n (topStdSimplex n) = σ →
        EdgeProps E R Γ n (X.toSemiBase.vertex σ) (X.toSemiBase.lastVertex σ)
          (countingEdgeMapFun E ω orientEval hfin σ R) := by
      rintro ρ rfl
      have h0 := ρ.toSemiMap.comm (topStdSimplex n) (fun _ => 0) (strictMono_fin_one _)
      have hn := ρ.toSemiMap.comm (topStdSimplex n) (fun _ => Fin.last n) (strictMono_fin_one _)
      have hP : EdgeProps E R Γ n
          (ρ.toSemiMap.app 0 ((SemiBase.stdSimplex n).vertex (topStdSimplex n)))
          (ρ.toSemiMap.app 0 ((SemiBase.stdSimplex n).lastVertex (topStdSimplex n)))
          (resolutionEdgeMapFun ρ (topStdSimplex n)) := by
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1 ρ
        refine ⟨a1, a2, a3, a4, a5, ?_⟩
        rw [pulled_action, pulled_action] at a6
        exact a6
      have hf : HEq (resolutionEdgeMapFun ρ (topStdSimplex n))
          (countingEdgeMapFun E ω orientEval hfin
            (ρ.toSemiMap.app n (topStdSimplex n)) R) :=
        edge_heq (P := P) h0 hn
          (fun p q => twistedCoefficientAt ρ (topStdSimplex n) p q)
          (fun p q => (regularCountAt E ω orientEval hfin
            (ρ.toSemiMap.app n (topStdSimplex n)) p q : R))
          (fun p q => coeff_eq hmatrix hreg ρ p q)
      exact edgeProps_transfer h0 hn hf hP
    exact key (r n σ) (hρ n σ)
  · obtain ⟨Htilde, hobj, hres⟩ := h2 ⟨act, fun v => hpres _⟩
    obtain ⟨Hobj, Hmap, Hrel⟩ := Htilde
    change Hobj = fun v => obj (v.toSemiMap.app 0 (topStdSimplex 0)) at hobj
    subst hobj
    let D : DgNerveDiagram (resolutionSemiBase F) S G :=
      ⟨fun v => obj (v.toSemiMap.app 0 (topStdSimplex 0)), Hmap, Hrel⟩
    let φ : ∀ z : X.toSemiBase.cell 0, (obj z).carrier ≃ₗ[S] (D.obj (s.app 0 z)).carrier :=
      fun z => objCongr obj (hι z)
    have hφp : ∀ (z : X.toSemiBase.cell 0) (k : ℤ) (x : (obj z).carrier),
        x ∈ (obj z).piece k ↔ φ z x ∈ (D.obj (s.app 0 z)).piece k :=
      fun z k x => objCongr_mem_iff obj (hι z) k x
    let Hprime := comapDiagram s obj D φ hφp
    refine ⟨Hprime, rfl, ?_, fun σ => Hprime.relation σ⟩
    intro n σ x
    funext q
    show (carrierEquiv (X.toSemiBase.lastVertex σ) ((Hprime.map σ).toLinearMap x)).1 q =
      countingEdgeMapFun E ω orientEval hfin σ R (carrierEquiv (X.toSemiBase.vertex σ) x).1 q
    have ev : ((resolutionSemiBase F).vertex (s.app n σ)).toSemiMap.app 0 (topStdSimplex 0) =
        X.toSemiBase.vertex σ :=
      (hπ 0 _).symm.trans ((π.comm (s.app n σ) (fun _ => 0) (strictMono_fin_one _)).trans
        (congrArg X.toSemiBase.vertex (hs n σ)))
    have el : ((resolutionSemiBase F).lastVertex (s.app n σ)).toSemiMap.app 0 (topStdSimplex 0) =
        X.toSemiBase.lastVertex σ :=
      (hπ 0 _).symm.trans ((π.comm (s.app n σ) (fun _ => Fin.last n) (strictMono_fin_one _)).trans
        (congrArg X.toSemiBase.lastVertex (hs n σ)))
    let z := objCongr D.obj
      (s.comm σ (fun _ => 0) (strictMono_fin_one _)) (φ (X.toSemiBase.vertex σ) x)
    have hzx : HEq z x :=
      (objCongr_heq D.obj _ _).trans
        (objCongr_heq obj _ _)
    have hy : HEq ((Hprime.map σ).toLinearMap x) ((Hmap (s.app n σ)).toLinearMap z) :=
      (objCongr_heq obj (hι _) _).symm.trans
        (comapDiagram_intertwine s obj D φ hφp σ x)
    have res := hres (s.app n σ) z (cast (congrArg P.gen el.symm) q)
    simp only [Equiv.trans_apply, Equiv.cast_apply, cast_eq] at res
    refine (coord_heq carrierEquiv el.symm hy (cast_heq _ _).symm).trans (res.trans ?_)
    refine (finsum_congr fun p => ?_).trans
      (finsum_comp_equiv (Equiv.cast (congrArg P.gen ev))
        (f := fun p => (carrierEquiv (X.toSemiBase.vertex σ) x).1 p *
          (regularCountAt E ω orientEval hfin σ p q : R)))
    simp only [Equiv.cast_apply]
    congr 1
    · exact coord_heq carrierEquiv ev hzx (cast_heq _ _).symm
    · exact (coeff_eq hmatrix hreg (r n σ) _ _).trans
        (congrArg (fun k : ℤ => (k : R)) (regularCountAt_heq (hρ n σ)
          ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _).symm))
          ((cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)))))

end ImplicitAtlas.Full.FA.CountingDiagram
end
