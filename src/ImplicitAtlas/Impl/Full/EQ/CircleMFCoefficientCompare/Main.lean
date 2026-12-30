import ImplicitAtlas.Specs.Full.EQ.LocalizationStatement

/-!
Pardon arXiv:1309.2370v6, (8.7.44), (8.7.54).  If the coefficients of the mixed
resolution agree simplex by simplex with those of the ordinary MF resolution,
then the two chain diagrams are comparable: the vertex maps are strict
isomorphisms of graded modules which commute with every simplex map.
-/

open ImplicitAtlas.Full ImplicitAtlas.Full.EQ

namespace ImplicitAtlas.Impl.Full.EQ.CircleMFCoefficientCompare.Main

noncomputable section

/-- Two functions of two variables that are heterogeneously equal agree on
heterogeneously equal arguments. -/
theorem apply_eq_of_heq {α : Sort*} {A B : α → Type*} {C : Type*} {s t : α} (h : s = t)
    {F : A s → B s → C} {G : A t → B t → C} (hFG : HEq F G)
    {p : A s} {q : B s} {p' : A t} {q' : B t} (hp : HEq p p') (hq : HEq q q') :
    F p q = G p' q' := by
  subst h
  cases hFG
  cases hp
  cases hq
  rfl

section Graded

variable {S : Type*} [Ring S] {G : FA.GradedRingStr S}

theorem heq_castHom {A B : FA.GradedModule S G} (h : A = B) (x : A.carrier) :
    HEq ((FA.GradedModule.castHom h).toLinearMap x) x := by
  subst h
  rfl

theorem heq_chainCast {A B : FA.DgModule S G} (h : A = B) (x : A.toGradedModule.carrier) :
    HEq ((FA.DgModule.ChainMap.cast h).toHom.toLinearMap x) x := by
  subst h
  rfl

theorem chainHomotopic_of_eq {A B : FA.DgModule S G} (f g : FA.DgModule.ChainMap A B)
    (h : ∀ x, f.toHom.toLinearMap x = g.toHom.toLinearMap x) :
    FA.DgModule.ChainHomotopic f g := by
  refine ⟨0, fun {i} {x} _ => ?_, fun x => ?_⟩
  · simpa using (B.toGradedModule.piece (i + -1)).zero_mem
  · simp [h x]

/-- Transport a degree-preserving equivalence along equalities of graded modules. -/
theorem exists_equiv_of_eq {N₁ N₁' N₂ N₂' : FA.GradedModule.{_, 0} S G}
    (h₁ : N₁ = N₁') (h₂ : N₂ = N₂') (ψ : N₁'.carrier ≃ₗ[S] N₂'.carrier)
    (hψ : ∀ k x, x ∈ N₁'.piece k ↔ ψ x ∈ N₂'.piece k) :
    ∃ φ : N₁.carrier ≃ₗ[S] N₂.carrier, (∀ k x, x ∈ N₁.piece k ↔ φ x ∈ N₂.piece k) ∧
      ∀ (x : N₁.carrier) (x' : N₁'.carrier) (y' : N₂'.carrier),
        HEq x x' → HEq (φ x) y' → y' = ψ x' := by
  subst h₁
  subst h₂
  refine ⟨ψ, hψ, fun x x' y' hx hy => ?_⟩
  cases hx
  cases hy
  rfl

end Graded

section Carrier

variable {Z : FA.SemiBase.{0}} {P : FA.Generators.{0,0} Z} {H : Type} [Group H]
  {E E' : FA.EquivariantFlowCategoryDiagram Z P H} {R : Type} [CommRing R]
  {Γ : FA.GradedActionGroup H} {G : FA.GradedRingStr (FA.NovikovRing R Γ)}

theorem carrier_of_gen_eq (hE : E'.gen = E.gen) (v : Z.cell 0)
    (M : FA.GradedModule.{0,0} (FA.NovikovRing R Γ) G)
    (e : M.carrier ≃ FA.novikovSubmodule R (P.grade v) (P.action v))
    (h : IsMFNovikovCarrier E' v M e) : IsMFNovikovCarrier E v M e := by
  have key : ∀ (g : H) (p : P.gen v), E'.gen.act v g p = E.gen.act v g p := by
    intro g p
    exact congrArg (fun a => a.act v g p) hE
  refine ⟨h.1, h.2.1, fun c x => ?_⟩
  rw [h.2.2 c x]
  funext p
  exact finsum_congr fun g => congrArg (fun q => c.val g * (e x).val q) (key g⁻¹ p)

/-- Two MF Novikov carriers over the same base point are canonically isomorphic. -/
theorem exists_carrierEquiv (hE : E'.gen = E.gen) {w w' : Z.cell 0} (hw : w = w')
    {M₁ M₂ : FA.GradedModule.{0,0} (FA.NovikovRing R Γ) G}
    (e₁ : M₁.carrier ≃ FA.novikovSubmodule R (P.grade w) (P.action w))
    (h₁ : IsMFNovikovCarrier E w M₁ e₁)
    (e₂ : M₂.carrier ≃ FA.novikovSubmodule R (P.grade w') (P.action w'))
    (h₂ : IsMFNovikovCarrier E' w' M₂ e₂) :
    ∃ φ : M₁.carrier ≃ₗ[FA.NovikovRing R Γ] M₂.carrier,
      (∀ k x, x ∈ M₁.piece k ↔ φ x ∈ M₂.piece k) ∧
      ∀ x (p : P.gen w) (p' : P.gen w'), HEq p p' → (e₂ (φ x)).val p' = (e₁ x).val p := by
  subst hw
  have h₂' := carrier_of_gen_eq hE w M₂ e₂ h₂
  obtain ⟨add₁, piece₁, smul₁⟩ := h₁
  obtain ⟨add₂, piece₂, smul₂⟩ := h₂'
  let φ₀ : M₁.carrier ≃ M₂.carrier := e₁.trans e₂.symm
  have he : ∀ x, e₂ (φ₀ x) = e₁ x := fun x => e₂.apply_symm_apply _
  have hadd : ∀ x y, φ₀ (x + y) = φ₀ x + φ₀ y := by
    intro x y
    apply e₂.injective
    rw [he, add₁, add₂, he, he]
  have hsmul : ∀ (c : FA.NovikovRing R Γ) x, φ₀ (c • x) = c • φ₀ x := by
    intro c x
    apply e₂.injective
    apply Subtype.ext
    rw [he, smul₁, smul₂, he]
  refine ⟨{ toFun := φ₀, invFun := φ₀.symm, left_inv := φ₀.left_inv,
            right_inv := φ₀.right_inv, map_add' := hadd, map_smul' := hsmul }, ?_, ?_⟩
  · intro k x
    rw [piece₁, piece₂]
    show _ ↔ (e₂ (φ₀ x)).val ∈ _
    rw [he]
  · intro x p p' hp
    cases hp
    show (e₂ (φ₀ x)).val p = _
    rw [he]

end Carrier

section Compare

variable {Z : FA.SimpBase.{0}} {P : FA.Generators.{0,0} Z.toSemiBase} {H : Type} [Group H]
  {E E' : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H}
  {A : FA.EquivariantCornerAtlas E} {ω : FA.CornerAtlas.EquivariantCoherentOrientation E A}
  {A' : FA.EquivariantCornerAtlas E'} {ω' : FA.CornerAtlas.EquivariantCoherentOrientation E' A'}
  {C : CircleFlowStructure E A} {B : ClosedFlowPartition C} {R : Type} [CommRing R]
  {Γ : FA.GradedActionGroup H} {G : FA.GradedRingStr (FA.NovikovRing R Γ)}
  {zz : MixedResolutionZigZag.{0,0} Z (FA.NovikovRing R Γ) G}
  (M : MFMixedNerveData (ω := ω) B R zz)
  {F : MFResolutionFaceData (E := E') (A := A') (ω := ω') (R := R)}
  (Ht : FA.DgNerveDiagram.{0,1,0} (mfResolutionSemiBase F) (FA.NovikovRing R Γ) G)
  (ce : ∀ v : (mfResolutionSemiBase F).cell 0,
    (Ht.obj v).carrier ≃ FA.novikovSubmodule R
      (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
      (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0))))

/-- `y` and `x` have the same Novikov series. -/
def Match (t : (mfResolutionSemiBase F).cell 0) (u : zz.ZtildeB.cell 0)
    (y : (Ht.obj t).carrier) (x : (zz.diagB.obj u).carrier) : Prop :=
  ∀ (p : P.gen (t.toSemiMap.app 0 (FA.topStdSimplex 0))) (p' : P.gen (zz.projB.app 0 u)),
    HEq p p' → (ce t y).val p = (M.carrier u x).val p'

theorem match_congr {t t' : (mfResolutionSemiBase F).cell 0} {u u' : zz.ZtildeB.cell 0}
    (ht : t = t') (hu : u = u') {y : (Ht.obj t).carrier} {y' : (Ht.obj t').carrier}
    {x : (zz.diagB.obj u).carrier} {x' : (zz.diagB.obj u').carrier}
    (hy : HEq y y') (hx : HEq x x') (h : Match M Ht ce t u y x) : Match M Ht ce t' u' y' x' := by
  subst ht
  subst hu
  cases hy
  cases hx
  exact h

theorem match_unique {t : (mfResolutionSemiBase F).cell 0} {u : zz.ZtildeB.cell 0}
    (hbase : t.toSemiMap.app 0 (FA.topStdSimplex 0) = zz.projB.app 0 u)
    {y₁ y₂ : (Ht.obj t).carrier} {x : (zz.diagB.obj u).carrier}
    (h₁ : Match M Ht ce t u y₁ x) (h₂ : Match M Ht ce t u y₂ x) : y₁ = y₂ := by
  apply (ce t).injective
  apply Subtype.ext
  funext p
  have hp : HEq p (cast (congrArg P.gen hbase) p) := (cast_heq _ _).symm
  rw [h₁ p _ hp, h₂ p _ hp]

/-- Matching elements are carried to matching elements by the two nerve maps. -/
theorem match_map (hres : IsMFResolutionDiagram Ht ce) {n : ℕ}
    (ρ : (mfResolutionSemiBase F).cell n) (β : zz.ZtildeB.cell n)
    (hsm : ρ.toSemiMap = (M.cell β).toSemiMap)
    (hco : HEq (mfCoefficientAt ρ (FA.topStdSimplex n))
      (mfMixedCoefficientAt (M.mixed β) (FA.topStdSimplex n)))
    (y : (Ht.obj ((mfResolutionSemiBase F).vertex ρ)).carrier)
    (x : (zz.diagB.obj (zz.ZtildeB.vertex β)).carrier)
    (h : Match M Ht ce _ _ y x) :
    Match M Ht ce ((mfResolutionSemiBase F).lastVertex ρ) (zz.ZtildeB.lastVertex β)
      ((Ht.map ρ).toLinearMap y) ((zz.diagB.map β).toLinearMap x) := by
  have hv : ((mfResolutionSemiBase F).vertex ρ).toSemiMap.app 0 (FA.topStdSimplex 0)
      = zz.projB.app 0 (zz.ZtildeB.vertex β) := by
    refine Eq.trans ?_ (M.left_base β).symm
    rw [← hsm]
    exact F.base_face ρ (fun _ => 0) (FA.strictMono_fin_one _) (FA.topStdSimplex 0)
  intro q q' hq
  rw [hres ρ y q, M.nerve_eq β x q']
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.cast (congrArg P.gen hv)))
  refine finsum_congr fun p => ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · exact h p _ (cast_heq _ _).symm
  · refine apply_eq_of_heq
      (A := fun s : FA.SemiMap (FA.SemiBase.stdSimplex n) Z.toSemiBase =>
        (FA.Generators.pullback s.toHom P).gen
          ((FA.SemiBase.stdSimplex n).vertex (FA.topStdSimplex n)))
      (B := fun s : FA.SemiMap (FA.SemiBase.stdSimplex n) Z.toSemiBase =>
        (FA.Generators.pullback s.toHom P).gen
          ((FA.SemiBase.stdSimplex n).lastVertex (FA.topStdSimplex n)))
      hsm hco ?_ ?_
    · exact (cast_heq _ _).trans ((cast_heq _ _).trans (cast_heq _ _)).symm
    · exact (cast_heq _ _).trans (hq.trans (cast_heq _ _).symm)

end Compare

theorem proved :
  ∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0,0} Z.toSemiBase) (H : Type) [Group H]
    (E E' : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H), E'.gen = E.gen →
  ∀ (A : FA.EquivariantCornerAtlas E) (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (A' : FA.EquivariantCornerAtlas E') (ω' : FA.CornerAtlas.EquivariantCoherentOrientation E' A')
    (C : CircleFlowStructure E A) (B : ClosedFlowPartition C)
    (R : Type) [CommRing R] (Γ : FA.GradedActionGroup H)
    (G : FA.GradedRingStr (FA.NovikovRing R Γ))
    (zz : MixedResolutionZigZag.{0,0} Z (FA.NovikovRing R Γ) G)
    (M : MFMixedNerveData (ω := ω) B R zz),
    (∀ v, IsMFNovikovCarrier E (zz.projB.app 0 v) (zz.diagB.obj v) (M.carrier v)) →
  ∀ (F : MFResolutionFaceData (E := E') (A := A') (ω := ω') (R := R))
    (Ht : FA.DgNerveDiagram.{0,1,0} (mfResolutionSemiBase F) (FA.NovikovRing R Γ) G)
    (carrierEquiv : ∀ v : (mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ FA.novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
    (∀ v, IsMFNovikovCarrier E' (v.toSemiMap.app 0 (FA.topStdSimplex 0)) (Ht.obj v)
      (carrierEquiv v)) →
    IsMFResolutionDiagram Ht carrierEquiv →
  ∀ (T Y : FA.SemiBase.{0}) (j : FA.SemiMap T (mfResolutionSemiBase F))
    (f : FA.SemiMap Y T) (b : FA.SemiMap Y zz.ZtildeB),
    (∀ {n : ℕ} (v : Y.cell n),
      (j.app n (f.app n v)).toSemiMap = (M.cell (b.app n v)).toSemiMap ∧
      HEq (mfCoefficientAt (j.app n (f.app n v)) (FA.topStdSimplex n))
        (mfMixedCoefficientAt (M.mixed (b.app n v)) (FA.topStdSimplex n))) →
  ∀ (D : FA.DgNerveDiagram.{0,0,0} T (FA.NovikovRing R Γ) G)
    (DY : FA.DgNerveDiagram.{0,0,0} Y (FA.NovikovRing R Γ) G),
    (∀ v : T.cell 0, D.obj v = Ht.obj (j.app 0 v)) →
    (∀ {n : ℕ} (σ : T.cell n) (x : (D.obj (T.vertex σ)).carrier)
      (y : (Ht.obj ((mfResolutionSemiBase F).vertex (j.app n σ))).carrier),
      HEq x y → HEq ((D.map σ).toLinearMap x) ((Ht.map (j.app n σ)).toLinearMap y)) →
    (∀ v : Y.cell 0, DY.obj v = zz.diagB.obj (b.app 0 v)) →
    (∀ {n : ℕ} (σ : Y.cell n) (x : (DY.obj (Y.vertex σ)).carrier)
      (y : (zz.diagB.obj (zz.ZtildeB.vertex (b.app n σ))).carrier),
      HEq x y → HEq ((DY.map σ).toLinearMap x) ((zz.diagB.map (b.app n σ)).toLinearMap y)) →
    Nonempty (FA.DescentComparison f DY D.toH0Diagram) := by
  intro Z P H _ E E' hE A ω A' ω' C B R _ Γ G zz M hM F Ht ce hc hres T Y j f b hcoeff D DY
    hDobj hDmap hDYobj hDYmap
  -- both sides have the same base point over every vertex of `Y`
  have hbase : ∀ v : Y.cell 0,
      (j.app 0 (f.app 0 v)).toSemiMap.app 0 (FA.topStdSimplex 0) = zz.projB.app 0 (b.app 0 v) := by
    intro v
    rw [(hcoeff v).1]
    exact M.proj_eq _
  -- the vertex isomorphisms
  have hφ : ∀ v : Y.cell 0, ∃ φ : (DY.obj v).carrier ≃ₗ[FA.NovikovRing R Γ]
      (D.obj (f.app 0 v)).carrier,
      (∀ k x, x ∈ (DY.obj v).piece k ↔ φ x ∈ (D.obj (f.app 0 v)).piece k) ∧
      ∀ x (x' : (zz.diagB.obj (b.app 0 v)).carrier) (y' : (Ht.obj (j.app 0 (f.app 0 v))).carrier),
        HEq x x' → HEq (φ x) y' → Match M Ht ce (j.app 0 (f.app 0 v)) (b.app 0 v) y' x' := by
    intro v
    obtain ⟨ψ, hψp, hψv⟩ := exists_carrierEquiv hE (hbase v).symm
      (M.carrier (b.app 0 v)) (hM _) (ce (j.app 0 (f.app 0 v))) (hc _)
    obtain ⟨φ, hφp, hφv⟩ := exists_equiv_of_eq (hDYobj v) (hDobj (f.app 0 v)) ψ hψp
    refine ⟨φ, hφp, fun x x' y' hx hy => ?_⟩
    obtain rfl := hφv x x' y' hx hy
    intro p p' hp
    exact hψv x' p' p hp.symm
  choose φ hφp hφm using hφ
  have φcongr : ∀ (u u' : Y.cell 0) (x : (DY.obj u).carrier) (x' : (DY.obj u').carrier),
      u = u' → HEq x x' → HEq (φ u x) (φ u' x') := by
    intro u u' x x' h hx
    subst h
    cases hx
    rfl
  -- the vertex isomorphisms commute with every simplex map
  have nat : ∀ {n : ℕ} (σ : Y.cell n) (x : (DY.obj (Y.vertex σ)).carrier)
      (y : (D.obj (T.vertex (f.app n σ))).carrier), HEq y (φ (Y.vertex σ) x) →
      HEq ((D.map (f.app n σ)).toLinearMap y) (φ (Y.lastVertex σ) ((DY.map σ).toLinearMap x)) := by
    intro n σ x y hy
    have hfv : f.app 0 (Y.vertex σ) = T.vertex (f.app n σ) := f.comm σ _ _
    have hfl : f.app 0 (Y.lastVertex σ) = T.lastVertex (f.app n σ) := f.comm σ _ _
    have hjv : (mfResolutionSemiBase F).vertex (j.app n (f.app n σ))
        = j.app 0 (f.app 0 (Y.vertex σ)) := by
      rw [hfv]; exact (j.comm (f.app n σ) _ _).symm
    have hjl : (mfResolutionSemiBase F).lastVertex (j.app n (f.app n σ))
        = j.app 0 (f.app 0 (Y.lastVertex σ)) := by
      rw [hfl]; exact (j.comm (f.app n σ) _ _).symm
    have hbv : zz.ZtildeB.vertex (b.app n σ) = b.app 0 (Y.vertex σ) := (b.comm σ _ _).symm
    have hbl : zz.ZtildeB.lastVertex (b.app n σ) = b.app 0 (Y.lastVertex σ) := (b.comm σ _ _).symm
    have ex : DY.obj (Y.vertex σ) = zz.diagB.obj (zz.ZtildeB.vertex (b.app n σ)) := by
      rw [hbv]; exact hDYobj _
    have ey : D.obj (T.vertex (f.app n σ))
        = Ht.obj ((mfResolutionSemiBase F).vertex (j.app n (f.app n σ))) :=
      (hDobj _).trans (congrArg Ht.obj (j.comm (f.app n σ) _ _))
    obtain ⟨x', hxx'⟩ : ∃ x' : (zz.diagB.obj (zz.ZtildeB.vertex (b.app n σ))).carrier, HEq x x' :=
      ⟨cast (congrArg FA.GradedModule.carrier ex) x, (cast_heq _ _).symm⟩
    obtain ⟨y', hyy'⟩ : ∃ y' : (Ht.obj ((mfResolutionSemiBase F).vertex
        (j.app n (f.app n σ)))).carrier, HEq y y' :=
      ⟨cast (congrArg FA.GradedModule.carrier ey) y, (cast_heq _ _).symm⟩
    have h₁ := hDmap (f.app n σ) y y' hyy'
    have h₂ := hDYmap σ x x' hxx'
    have hm₀ : Match M Ht ce _ _ y' x' := by
      have ex₀ : DY.obj (Y.vertex σ) = zz.diagB.obj (b.app 0 (Y.vertex σ)) := hDYobj _
      have ey₀ : D.obj (f.app 0 (Y.vertex σ)) = Ht.obj (j.app 0 (f.app 0 (Y.vertex σ))) := hDobj _
      have m := hφm (Y.vertex σ) x (cast (congrArg FA.GradedModule.carrier ex₀) x)
        (cast (congrArg FA.GradedModule.carrier ey₀) (φ _ x)) (cast_heq _ _).symm
        (cast_heq _ _).symm
      exact match_congr M Ht ce hjv.symm hbv.symm ((cast_heq _ _).trans (hy.symm.trans hyy'))
        ((cast_heq _ _).trans hxx') m
    have hstep := match_map M Ht ce hres (j.app n (f.app n σ)) (b.app n σ) (hcoeff σ).1
      (hcoeff σ).2 y' x' hm₀
    refine h₁.trans ?_
    have ex₁ : DY.obj (Y.lastVertex σ) = zz.diagB.obj (b.app 0 (Y.lastVertex σ)) := hDYobj _
    have ey₁ : D.obj (f.app 0 (Y.lastVertex σ))
        = Ht.obj (j.app 0 (f.app 0 (Y.lastVertex σ))) := hDobj _
    have m := hφm (Y.lastVertex σ) ((DY.map σ).toLinearMap x)
      (cast (congrArg FA.GradedModule.carrier ex₁) ((DY.map σ).toLinearMap x))
      (cast (congrArg FA.GradedModule.carrier ey₁) (φ _ ((DY.map σ).toLinearMap x)))
      (cast_heq _ _).symm (cast_heq _ _).symm
    have ez := congrArg (fun t => (Ht.obj t).carrier) hjl
    have hstep' := match_congr M Ht ce hjl hbl
      (y' := cast ez ((Ht.map (j.app n (f.app n σ))).toLinearMap y'))
      (x' := cast (congrArg FA.GradedModule.carrier ex₁) ((DY.map σ).toLinearMap x))
      (cast_heq _ _).symm (h₂.symm.trans (cast_heq _ _).symm) hstep
    have huniq := match_unique M Ht ce (hbase _) hstep' m
    exact (cast_heq ez _).symm.trans ((heq_of_eq huniq).trans (cast_heq _ _))
  -- the differentials are the `0`-simplex maps
  have hd : ∀ (v : Y.cell 0) (x : (DY.obj v).carrier),
      φ v ((DY.vertexDiff v).toLinearMap x)
        = (D.vertexDiff (f.app 0 v)).toLinearMap (φ v x) := by
    intro v x
    apply eq_of_heq
    have e0 : Y.vertex v = v := Y.vertex_zero v
    have e1 : Y.lastVertex v = v := Y.lastVertex_zero_eq v
    obtain ⟨x₀, hx₀, hdx⟩ : ∃ x₀ : (DY.obj (Y.vertex v)).carrier, HEq x₀ x ∧
        HEq ((DY.vertexDiff v).toLinearMap x) ((DY.map v).toLinearMap x₀) :=
      ⟨_, heq_castHom (congrArg DY.obj (Y.vertex_zero v).symm) x, heq_castHom _ _⟩
    obtain ⟨y₀, hy₀, hdy⟩ : ∃ y₀ : (D.obj (T.vertex (f.app 0 v))).carrier, HEq y₀ (φ v x) ∧
        HEq ((D.vertexDiff (f.app 0 v)).toLinearMap (φ v x))
          ((D.map (f.app 0 v)).toLinearMap y₀) :=
      ⟨_, heq_castHom (congrArg D.obj (T.vertex_zero (f.app 0 v)).symm) (φ v x), heq_castHom _ _⟩
    have hn := nat v x₀ y₀ (hy₀.trans (φcongr v (Y.vertex v) x x₀ e0.symm hx₀.symm))
    exact (φcongr v (Y.lastVertex v) _ _ e1.symm hdx).trans (hn.symm.trans hdy.symm)
  -- assemble the comparison
  let toFun : ∀ v : Y.cell 0, FA.DgModule.ChainMap (DY.vertexDg v) (D.vertexDg (f.app 0 v)) :=
    fun v =>
      { toHom :=
          { toLinearMap := (φ v).toLinearMap
            homogeneous := fun {i} {x} hx => by simpa using (hφp v i x).1 hx }
        comm := fun x => hd v x }
  let invFun : ∀ v : Y.cell 0, FA.DgModule.ChainMap (D.vertexDg (f.app 0 v)) (DY.vertexDg v) :=
    fun v =>
      { toHom :=
          { toLinearMap := (φ v).symm.toLinearMap
            homogeneous := fun {i} {y} hy => by
              have := (hφp v i ((φ v).symm y)).2 (by rw [(φ v).apply_symm_apply]; exact hy)
              simpa using this }
        comm := fun y => by
          show (φ v).symm ((D.vertexDiff (f.app 0 v)).toLinearMap y)
            = (DY.vertexDiff v).toLinearMap ((φ v).symm y)
          apply (φ v).injective
          rw [(φ v).apply_symm_apply, hd, (φ v).apply_symm_apply] }
  refine ⟨{ vertexIso := fun v =>
              { toFun := toFun v
                invFun := invFun v
                left_inv := chainHomotopic_of_eq _ _ fun x => (φ v).symm_apply_apply x
                right_inv := chainHomotopic_of_eq _ _ fun y => (φ v).apply_symm_apply y }
            edge_comm := fun e => chainHomotopic_of_eq _ _ fun x => ?_ }⟩
  apply eq_of_heq
  refine HEq.trans ?_ (heq_chainCast _ _).symm
  exact (nat e x _ (heq_chainCast _ _)).symm

end

end ImplicitAtlas.Impl.Full.EQ.CircleMFCoefficientCompare.Main
