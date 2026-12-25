import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass

/-!
# The comparison (A.9.13) → (A.9.14) is a quasi-isomorphism

Pardon, arXiv:1309.2370v6, proof of Lemma A.9.12, p. 134.  The map `β` is in fact an
isomorphism in every degree: by (ShK3) a compact sheaf satisfies
`F(K) = colim F(N)` over the compact neighbourhoods `N` of `K`, and the thickened faces are
cofinal among the neighbourhoods of the faces of the pieces.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum

noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.Beta

open ImplicitAtlas.Full ImplicitAtlas.Full.SA

/-- `β` is a quasi-isomorphism for every finite local sheaf on a compact Hausdorff space. -/
def Statement : Prop :=
  ∀ {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.CompactModule R X), DR.finiteLocalSheaf F →
      HA.isQuasiIso (SA.beta (RigidCech.singleK F))

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-! ### Continuity of a compact sheaf -/

instance instDirectedOpenAround (S : Set X) : IsDirected (HA.OpenAround (X := X) S) (· ≥ ·) :=
  ⟨fun a b => ⟨⟨a.1 ⊓ b.1, Set.subset_inter a.2 b.2⟩, Subtype.coe_le_coe.mp inf_le_left,
    Subtype.coe_le_coe.mp inf_le_right⟩⟩

instance instNonemptyOpenAround (S : Set X) : Nonempty (HA.OpenAround (X := X) S) :=
  ⟨⟨⊤, Set.subset_univ _⟩⟩

theorem ext_nbhd (F : HA.CompactModule R X) (h3 : HA.shKThree F) (K : KSet X) (y : F.obj K) :
    ∃ (N : KSet X) (W : Set X), IsOpen W ∧ K.1 ⊆ W ∧ W ⊆ N.1 ∧
      ∃ (h : K ≤ N) (t : F.obj N), F.res N K h t = y := by
  have hiso : IsIso (HA.alphaCounitAt F K) := h3 K
  obtain ⟨z, hz⟩ := (ConcreteCategory.bijective_of_isIso (HA.alphaCounitAt F K)).2 y
  obtain ⟨j, σ, hσ⟩ := Concrete.colimit_exists_rep
    (HA.openAroundDiagram (HA.alphaToOpen F) K.1) z
  have hU : K.1 ⊆ j.unop.1.1 := j.unop.2
  have h1 : HA.insideπ F j.unop.1 K hU σ = y := by
    rw [← hz, ← hσ]
    exact (ConcreteCategory.congr_hom (HA.aroundι_alphaCounitAt F j.unop.1 K hU) σ).symm
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between K.2 j.unop.1.2 hU
  have hKN : K ≤ (⟨L, hL⟩ : KSet X) := hKL.trans interior_subset
  refine ⟨⟨L, hL⟩, interior L, isOpen_interior, hKL, interior_subset, hKN,
    HA.insideπ F j.unop.1 ⟨L, hL⟩ hLU σ, ?_⟩
  rw [← h1]
  exact ConcreteCategory.congr_hom (HA.insideπ_res F j.unop.1 ⟨L, hL⟩ K hLU hKN) σ

theorem vanish_nbhd (F : HA.CompactModule R X) (h3 : HA.shKThree F) (N K : KSet X) (h : K ≤ N)
    (W : Set X) (hW : IsOpen W) (hKW : K.1 ⊆ W) (hWN : W ⊆ N.1) (s : F.obj N)
    (hs : F.res N K h s = 0) :
    ∃ (N' : KSet X) (W' : Set X), IsOpen W' ∧ K.1 ⊆ W' ∧ W' ⊆ N'.1 ∧
      ∃ h' : N' ≤ N, F.res N N' h' s = 0 := by
  let U : Opens X := ⟨W, hW⟩
  have hUN : ∀ L : HA.CompactInside U, L.1 ≤ N := fun L => L.2.trans hWN
  let c : Cone (HA.compactInsideDiagram F U) :=
    { pt := F.obj N
      π :=
        { app := fun L => F.res N L.unop.1 (hUN L.unop)
          naturality := fun L M i => by
            refine (Category.id_comp _).trans ?_
            exact (F.res_comp N L.unop.1 M.unop.1 (hUN L.unop) (leOfHom i.unop)).symm } }
  set σ : HA.insideSections F U := limit.lift (HA.compactInsideDiagram F U) c s with hσdef
  have hσ : ∀ (L : KSet X) (hL : L.1 ⊆ U.1),
      HA.insideπ F U L hL σ = F.res N L (hL.trans hWN) s := fun L hL =>
    ConcreteCategory.congr_hom (limit.lift_π c (op (⟨L, hL⟩ : HA.CompactInside U))) s
  have hiso : IsIso (HA.alphaCounitAt F K) := h3 K
  have h0 : HA.aroundι (HA.alphaToOpen F) U K hKW σ = 0 := by
    apply (ConcreteCategory.bijective_of_isIso (HA.alphaCounitAt F K)).1
    change (HA.alphaCounitAt F K) (HA.aroundι (HA.alphaToOpen F) U K hKW σ) =
      (HA.alphaCounitAt F K) 0
    rw [map_zero]
    exact (ConcreteCategory.congr_hom (HA.aroundι_alphaCounitAt F U K hKW) σ).trans
      ((hσ K hKW).trans hs)
  obtain ⟨k, f, g, hfg⟩ := (Concrete.colimit_rep_eq_iff_exists
    (HA.openAroundDiagram (HA.alphaToOpen F) K.1) (i := op ⟨U, hKW⟩) (j := op ⟨U, hKW⟩)
    σ 0).mp (h0.trans (map_zero (HA.aroundι (HA.alphaToOpen F) U K hKW).hom).symm)
  have hfg' : ((HA.openAroundDiagram (HA.alphaToOpen F) K.1).map f).hom σ =
      ((HA.openAroundDiagram (HA.alphaToOpen F) K.1).map g).hom 0 := hfg
  rw [map_zero] at hfg'
  have hVU : k.unop.1 ≤ U := leOfHom f.unop
  have h4 : (HA.insideRes F hVU).hom σ = 0 := hfg'
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between K.2 k.unop.1.2 k.unop.2
  have hLU : L ⊆ U.1 := hLV.trans hVU
  refine ⟨⟨L, hL⟩, interior L, isOpen_interior, hKL, interior_subset,
    Set.Subset.trans hLU hWN, ?_⟩
  refine (hσ ⟨L, hL⟩ hLU).symm.trans ?_
  have h5 := ConcreteCategory.congr_hom (HA.insideRes_π F hVU ⟨L, hL⟩ hLV) σ
  have h6 : (HA.insideπ F U ⟨L, hL⟩ hLU) σ =
      (HA.insideπ F k.unop.1 ⟨L, hL⟩ hLV) ((HA.insideRes F hVU).hom σ) :=
    h5.symm.trans (ModuleCat.comp_apply _ _ _)
  rw [h4, map_zero] at h6
  exact h6

theorem single_subsingleton (M : ModuleCat.{0} R) (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M).X i) := by
  have h := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi).eq_of_src (𝟙 _) 0
  have h0 : ∀ x : ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M).X i,
      x = 0 := fun x => ConcreteCategory.congr_hom h x
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

theorem single_map_apply {M N : ModuleCat.{0} R} (g : M ⟶ N)
    (x : ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M).X 0) :
    ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map g).f 0 x =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv
        (g ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom x)) := by
  rw [HomologicalComplex.single_map_f_self]
  rfl

theorem singleK_ext (F : HA.CompactModule R X) (h3 : HA.shKThree F) (K : KSet X) (i : ℤ)
    (y : ((RigidCech.singleK F).obj K).X i) :
    ∃ (N : KSet X) (W : Set X), IsOpen W ∧ K.1 ⊆ W ∧ W ⊆ N.1 ∧
      ∃ (h : K.1 ⊆ N.1) (t : ((RigidCech.singleK F).obj N).X i),
        ((RigidCech.singleK F).res N K h).f i t = y := by
  by_cases hi : i = 0
  · subst hi
    obtain ⟨N, W, hW, hKW, hWN, hKN, t, ht⟩ := ext_nbhd F h3 K
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj K)).hom y)
    refine ⟨N, W, hW, hKW, hWN, hKN,
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj N)).inv t, ?_⟩
    refine (single_map_apply (F.res N K hKN) _).trans ?_
    have h1 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj N)).hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj N)).inv t) = t := by
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl
    rw [h1, ht, ← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  · have : Subsingleton (((RigidCech.singleK F).obj K).X i) := single_subsingleton (F.obj K) i hi
    exact ⟨⟨Set.univ, isCompact_univ⟩, Set.univ, isOpen_univ, Set.subset_univ _, subset_rfl,
      Set.subset_univ _, 0, Subsingleton.elim _ _⟩

theorem singleK_vanish (F : HA.CompactModule R X) (h3 : HA.shKThree F) (N K : KSet X)
    (h : K.1 ⊆ N.1) (W : Set X) (hW : IsOpen W) (hKW : K.1 ⊆ W) (hWN : W ⊆ N.1) (i : ℤ)
    (s : ((RigidCech.singleK F).obj N).X i)
    (hs : ((RigidCech.singleK F).res N K h).f i s = 0) :
    ∃ (N' : KSet X) (W' : Set X), IsOpen W' ∧ K.1 ⊆ W' ∧ W' ⊆ N'.1 ∧
      ∃ h' : N'.1 ⊆ N.1, ((RigidCech.singleK F).res N N' h').f i s = 0 := by
  by_cases hi : i = 0
  · subst hi
    have hs' : F.res N K h
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj N)).hom s) = 0 := by
      have h1 := congrArg (fun z => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (F.obj K)).hom z) ((single_map_apply (F.res N K h) s).symm.trans hs)
      simp only [map_zero] at h1
      rw [← ModuleCat.comp_apply, Iso.inv_hom_id] at h1
      exact h1
    obtain ⟨N', W', hW', hKW', hWN', h', hz⟩ := vanish_nbhd F h3 N K h W hW hKW hWN _ hs'
    refine ⟨N', W', hW', hKW', hWN', h', ?_⟩
    refine (single_map_apply (F.res N N' h') s).trans ?_
    rw [hz, map_zero]
  · have : Subsingleton (((RigidCech.singleK F).obj N).X i) := single_subsingleton (F.obj N) i hi
    refine ⟨N, W, hW, hKW, hWN, subset_rfl, ?_⟩
    rw [Subsingleton.elim s 0, map_zero]

/-! ### Directedness and shrinking of thickenings -/

instance instNonemptyPieces : Nonempty (Pieces X) :=
  ⟨{ parts := {Set.univ}
     pairwiseDisjoint := fun E hE F hF h =>
       absurd ((Finset.mem_singleton.mp hE).trans (Finset.mem_singleton.mp hF).symm) h
     covers := fun x => ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ x⟩ }⟩

instance instDirectedPieces : IsDirected (Pieces X) (· ≤ ·) :=
  ⟨fun P Q => ⟨P.commonRefinement Q, Pieces.le_commonRefinement_left P Q,
    Pieces.le_commonRefinement_right P Q⟩⟩

instance instNonemptyThickening : Nonempty (SA.Thickening X) := by
  obtain ⟨P⟩ := instNonemptyPieces (X := X)
  exact ⟨⟨P, fun _ => ⊤, fun _ => Set.subset_univ _⟩⟩

instance instDirectedThickening : IsDirected (SA.Thickening X) (· ≤ ·) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨Q, ha, hb⟩ : ∃ Q : SA.Pieces X, a.base ≤ Q ∧ b.base ≤ Q :=
    ⟨a.base.commonRefinement b.base, Pieces.le_commonRefinement_left _ _,
      Pieces.le_commonRefinement_right _ _⟩
  exact ⟨⟨Q, fun w => a.U (PieceLabel.coarse ha w) ⊓ b.U (PieceLabel.coarse hb w), fun w =>
    Set.subset_inter ((closure_mono (PieceLabel.subset_coarse ha w)).trans (a.sub _))
      ((closure_mono (PieceLabel.subset_coarse hb w)).trans (b.sub _))⟩,
    ⟨ha, fun _ => inf_le_left⟩, ⟨hb, fun _ => inf_le_right⟩⟩

theorem exists_sep {ι : Type} (S : Finset ι) (C : ι → Set X) (hC : ∀ i, IsClosed (C i))
    (W : Set X) (hW : IsOpen W) (h : (⋂ i ∈ S, C i) ⊆ W) :
    ∃ V : ι → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, C i ⊆ V i) ∧ (⋂ i ∈ S, closure (V i)) ⊆ W := by
  classical
  let u : Option ↥S → Set X := fun o => o.elim W (fun i => (C i.val)ᶜ)
  have uo : ∀ o, IsOpen (u o) := by
    rintro (_ | i)
    · exact hW
    · exact (hC _).isOpen_compl
  have uU : ⋃ o, u o = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x => Set.mem_iUnion.mpr ?_
    by_cases hx : x ∈ W
    · exact ⟨none, hx⟩
    · have : ¬ ∀ i ∈ S, x ∈ C i := fun hc => hx (h (Set.mem_iInter₂.mpr hc))
      push_neg at this
      obtain ⟨i, hi, hxi⟩ := this
      exact ⟨some ⟨i, hi⟩, hxi⟩
  obtain ⟨v, hv, hvo, hvc⟩ := exists_iUnion_eq_closure_subset uo (fun _ => Set.toFinite _) uU
  have h1 : ∀ i, ∃ V : Set X, IsOpen V ∧ C i ⊆ V ∧
      (∀ hi : i ∈ S, closure V ⊆ (closure (v (some ⟨i, hi⟩)))ᶜ) := by
    intro i
    by_cases hi : i ∈ S
    · have hsub : C i ⊆ (closure (v (some ⟨i, hi⟩)))ᶜ := fun x hx hc => hvc _ hc hx
      obtain ⟨V, hVo, hCV, hcl⟩ := normal_exists_closure_subset (hC i)
        isClosed_closure.isOpen_compl hsub
      exact ⟨V, hVo, hCV, fun _ => hcl⟩
    · exact ⟨Set.univ, isOpen_univ, Set.subset_univ _, fun hc => absurd hc hi⟩
  choose V hVo hCV hcl using h1
  refine ⟨V, hVo, hCV, fun x hx => ?_⟩
  have hx' : x ∈ ⋃ o, v o := by
    rw [hv]
    trivial
  obtain ⟨o, ho⟩ := Set.mem_iUnion.mp hx'
  rcases o with _ | ⟨i, hi⟩
  · exact hvc none (subset_closure ho)
  · exact absurd (subset_closure ho) (hcl i hi (Set.mem_iInter₂.mp hx i hi))

theorem exists_shrink (a : SA.Thickening X) (W : Finset (PieceLabel a.base) → Set X)
    (hW : ∀ S, IsOpen (W S)) (hP : ∀ S, (pieceFace a.base S).1 ⊆ W S) :
    ∃ (U : PieceLabel a.base → Opens X)
      (hsub : ∀ v : PieceLabel a.base, closure v.vertex.val ⊆ (U v : Set X)),
      a ≤ ⟨a.base, U, hsub⟩ ∧ ∀ S, (thickFace ⟨a.base, U, hsub⟩ S).1 ⊆ W S := by
  have := Fintype.ofFinite (PieceLabel a.base)
  have h1 := fun S : Finset (PieceLabel a.base) =>
    exists_sep S (fun v => closure v.vertex.val) (fun _ => isClosed_closure) (W S) (hW S) (hP S)
  choose V hVo hCV hVW using h1
  have hUo : ∀ v : PieceLabel a.base, IsOpen ((a.U v : Set X) ∩ ⋂ S, V S v) := fun v =>
    (a.U v).isOpen.inter (isOpen_iInter_of_finite fun S => hVo S v)
  have hsub : ∀ v : PieceLabel a.base,
      closure v.vertex.val ⊆ (a.U v : Set X) ∩ ⋂ S, V S v := fun v =>
    Set.subset_inter (a.sub v) (Set.subset_iInter fun S => hCV S v)
  refine ⟨fun v => ⟨_, hUo v⟩, hsub, ⟨le_refl _, fun w => ?_⟩, fun S x hx => ?_⟩
  · rw [PieceLabel.coarse_refl]
    exact fun x hx => hx.1
  · refine hVW S (Set.mem_iInter₂.mpr fun v hv => ?_)
    have h2 : x ∈ closure ((a.U v : Set X) ∩ ⋂ S, V S v) :=
      (mem_thickFace _ S x).mp hx v hv
    exact closure_mono (Set.inter_subset_right.trans (Set.iInter_subset _ S)) h2

/-! ### Face by face -/

theorem pullSign_id' {I : Type} [LinearOrder I] (S : Finset I) : pullSign (id : I → I) S = 1 := by
  have : inversions (id : I → I) S = 0 := by
    unfold inversions
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨a, b⟩ _ ⟨h1, h2⟩
    exact absurd h1 (not_lt.mpr h2.le)
  simp [pullSign, this]

theorem res_res (G : HA.KComplex R X) (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1) (i : ℤ)
    (x : (G.obj K).X i) :
    (G.res L M g).f i ((G.res K L h).f i x) = (G.res K M (g.trans h)).f i x := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, G.res_comp]

theorem faceDatum_column_id {J : Type} [LinearOrder J] (G : HA.KComplex R X)
    (φ : Finset J → KSet X) (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1)
    (ψ : Finset J → KSet X) (hψ : ∀ S T : Finset J, S ⊆ T → (ψ T).1 ⊆ (ψ S).1)
    (g : J → J) (hg : g = id) (h : ∀ S : Finset J, (ψ S).1 ⊆ (φ (S.image g)).1)
    (h' : ∀ S : Finset J, (ψ S).1 ⊆ (φ S).1) (p : ℕ) (i : ℤ)
    (x : (faceSys G φ hφ).Column p i) (S : {S : Finset J // S.card = p + 1}) :
    (faceDatum G φ hφ ψ hψ g h).column p i x S =
      (G.res (φ S.val) (ψ S.val) (h' S.val)).f i (x S) := by
  subst hg
  have key : ∀ (T : Finset J) (e : T.card = p + 1) (_ : T = S.val)
      (h'' : (ψ S.val).1 ⊆ (φ T).1),
      (G.res (φ T) (ψ S.val) h'').f i (x ⟨T, e⟩) =
        (G.res (φ S.val) (ψ S.val) (h' S.val)).f i (x S) := by
    intro T e hT h''
    subst hT
    rfl
  have e : (S.val.image id).card = p + 1 := by
    rw [Finset.image_id]
    exact S.property
  rw [PullDatum.column_apply, dif_pos e, pullSign_id', one_smul]
  exact key _ e Finset.image_id (h S.val)

theorem pullbackMap_apply {I J : Type} [LinearOrder I] [LinearOrder J] {g : I → J}
    {A : FaceSystem R I} {B : FaceSystem R J} (D : PullDatum g A B) (q : ℤ) (w : B.Cochains q)
    (p : ℕ) : D.pullbackMap q w p = D.column p (q - (p : ℤ)) (w p) := by
  induction w using DirectSum.induction_on with
  | H_zero => rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
  | H_basic p' x =>
    rw [← DirectSum.lof_eq_of R, D.pullbackMap_lof]
    by_cases h : p' = p
    · subst h
      rw [DirectSum.lof_apply, DirectSum.lof_apply]
    · rw [DirectSum.lof_eq_of, DirectSum.lof_eq_of, DirectSum.of_apply, DirectSum.of_apply,
        dif_neg h, dif_neg h, map_zero]
  | H_plus x y hx hy => rw [map_add, DirectSum.add_apply, DirectSum.add_apply, hx, hy, map_add]

theorem column_subsingleton {I : Type} [Fintype I] (A : FaceSystem R I) (p : ℕ) (i : ℤ)
    (hp : ¬ p < Fintype.card I) : Subsingleton (A.Column p i) := by
  refine ⟨fun x y => funext fun S => ?_⟩
  have h1 := Finset.card_le_univ S.val
  rw [S.property] at h1
  omega

theorem directSum_sum_apply {κ : Type} {β : ℕ → Type} [∀ i, AddCommMonoid (β i)] (s : Finset κ)
    (g : κ → ⨁ i, β i) (i : ℕ) : (∑ a ∈ s, g a) i = ∑ a ∈ s, (g a) i := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, DirectSum.zero_apply]
  | insert ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.add_apply, ih]

/-! ### The colimits, degree by degree -/

theorem part_exists_rep (G : HA.KComplex R X) (q : ℤ) (y : (partColim G).X q) :
    ∃ (P : Pieces X) (z : (partCech G P).X q), (partIn G P).f q z = y := by
  have hc := isColimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) q)
    (colimit.isColimit (partFunctor G))
  exact Concrete.isColimit_exists_rep _ hc y

theorem thick_exists_rep (G : HA.KComplex R X) (q : ℤ) (y : (thickColim G).X q) :
    ∃ (a : SA.Thickening X) (w : (thickCech G a).X q), (thickIn G a).f q w = y := by
  have hc := isColimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) q)
    (colimit.isColimit (thickFunctor G))
  exact Concrete.isColimit_exists_rep _ hc y

theorem part_eq_zero (G : HA.KComplex R X) (q : ℤ) (P : Pieces X) (z : (partCech G P).X q)
    (hz : (partIn G P).f q z = 0) :
    ∃ (Q : Pieces X) (h : P ≤ Q), (partStep G h).f q z = 0 := by
  have hc := isColimitOfPreserves
    (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) q)
    (colimit.isColimit (partFunctor G))
  obtain ⟨Q, f, g, hfg⟩ := Concrete.isColimit_exists_of_rep_eq
    (partFunctor G ⋙ HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.up ℤ) q) hc
    (i := P) (j := P) z 0 (hz.trans (map_zero ((partIn G P).f q).hom).symm)
  refine ⟨Q, leOfHom f, hfg.trans ?_⟩
  exact map_zero ((partStep G (leOfHom g)).f q).hom

theorem beta_in_apply (G : HA.KComplex R X) (q : ℤ) (a : SA.Thickening X)
    (w : (thickCech G a).X q) :
    (SA.beta G).f q ((thickIn G a).f q w) =
      (partIn G a.base).f q ((betaDatum G a).pullback.f q w) := by
  have h := congrArg (fun m => m.f q) (thickIn_beta G a)
  simp only [HomologicalComplex.comp_f] at h
  exact ConcreteCategory.congr_hom h w

theorem thickStep_in_apply (G : HA.KComplex R X) (q : ℤ) {a b : SA.Thickening X} (h : a ≤ b)
    (w : (thickCech G a).X q) :
    (thickIn G b).f q ((thickStep G h).f q w) = (thickIn G a).f q w := by
  have h1 : thickStep G h ≫ thickIn G b = thickIn G a := colimit.w (thickFunctor G) (homOfLE h)
  have h2 := congrArg (fun m => m.f q) h1
  simp only [HomologicalComplex.comp_f] at h2
  exact ConcreteCategory.congr_hom h2 w

/-! ### `β` is bijective in every degree -/

theorem beta_surjective (F : HA.CompactModule R X) (h3 : HA.shKThree F) (q : ℤ) :
    Function.Surjective ((SA.beta (RigidCech.singleK F)).f q) := by
  intro y
  obtain ⟨P, z, hPz⟩ := part_exists_rep (RigidCech.singleK F) q y
  have := Fintype.ofFinite (PieceLabel P)
  set n := Fintype.card (PieceLabel P) with hn
  let z' : (partSys (RigidCech.singleK F) P).Cochains q := z
  have h1 := fun c : Σ p : Fin n, {S : Finset (PieceLabel P) // S.card = (p : ℕ) + 1} =>
    singleK_ext F h3 (pieceFace P c.2.val) (q - ((c.1 : ℕ) : ℤ)) (z' (c.1 : ℕ) c.2)
  choose N W hW hKW hWN hKN t ht using h1
  let W' : Finset (PieceLabel P) → Set X := fun S => ⋂ c, ⋂ (_ : c.2.val = S), W c
  have hW'o : ∀ S, IsOpen (W' S) := fun S => isOpen_iInter_of_finite fun c =>
    isOpen_iInter_of_finite fun _ => hW c
  have hW'P : ∀ S, (pieceFace P S).1 ⊆ W' S := fun S => Set.subset_iInter fun c =>
    Set.subset_iInter fun hc => hc ▸ hKW c
  obtain ⟨U, hsub, _, hUW⟩ := exists_shrink
    (⟨P, fun _ => ⊤, fun _ => Set.subset_univ _⟩ : SA.Thickening X) W' hW'o hW'P
  set a : SA.Thickening X := ⟨P, U, hsub⟩ with ha
  have hN : ∀ c, (thickFace a c.2.val).1 ⊆ (N c).1 := fun c =>
    (hUW c.2.val).trans (((Set.iInter_subset _ c).trans (Set.iInter_subset _ rfl)).trans (hWN c))
  let wc : ∀ p : Fin n,
      (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).Column (p : ℕ) (q - ((p : ℕ) : ℤ)) :=
    fun p S => ((RigidCech.singleK F).res (N ⟨p, S⟩) (thickFace a S.val) (hN ⟨p, S⟩)).f _ (t ⟨p, S⟩)
  let w : (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).Cochains q :=
    ∑ p : Fin n, DirectSum.lof R ℕ (fun p : ℕ =>
      (faceSys (RigidCech.singleK F) (thickFace a) (thickFace_mono a)).Column p (q - (p : ℤ))) (p : ℕ) (wc p)
  have hwp : ∀ p : Fin n, w (p : ℕ) = wc p := by
    intro p
    refine (directSum_sum_apply _ _ _).trans ?_
    rw [Finset.sum_eq_single p]
    · rw [DirectSum.lof_apply]
    · intro p' _ hp'
      rw [DirectSum.lof_eq_of, DirectSum.of_apply, dif_neg (fun h => hp' (Fin.ext h))]
    · exact fun h => absurd (Finset.mem_univ p) h
  have hpb : (betaDatum (RigidCech.singleK F) a).pullbackMap q w = z' := by
    refine DFinsupp.ext fun p => ?_
    change (betaDatum (RigidCech.singleK F) a).pullbackMap q w p = z' p
    rw [pullbackMap_apply]
    by_cases hp : p < n
    · funext S
      have hw := hwp ⟨p, hp⟩
      refine (faceDatum_column_id (RigidCech.singleK F) (thickFace a) (thickFace_mono a) (pieceFace P)
        (pieceFace_mono P) id rfl (piece_thick a) (fun S => by
          have := piece_thick a S
          rwa [Finset.image_id] at this) p _ (w p) S).trans ?_
      rw [show w p = wc ⟨p, hp⟩ from hw]
      refine (res_res (RigidCech.singleK F) _ _ _ (hN ⟨⟨p, hp⟩, S⟩) _ _ (t ⟨⟨p, hp⟩, S⟩)).trans ?_
      exact ht ⟨⟨p, hp⟩, S⟩
    · exact @Subsingleton.elim _ (column_subsingleton (partSys (RigidCech.singleK F) P) p (q - (p : ℤ)) (hn ▸ hp)) _ _
  refine ⟨(thickIn (RigidCech.singleK F) a).f q w, ?_⟩
  refine (beta_in_apply (RigidCech.singleK F) q a w).trans ?_
  exact (congrArg (fun v => (partIn (RigidCech.singleK F) P).f q v) hpb).trans hPz

theorem beta_eq_zero (F : HA.CompactModule R X) (h3 : HA.shKThree F) (q : ℤ)
    (y : (thickColim (RigidCech.singleK F)).X q)
    (hy : (SA.beta (RigidCech.singleK F)).f q y = 0) : y = 0 := by
  obtain ⟨a, w, haw⟩ := thick_exists_rep (RigidCech.singleK F) q y
  rw [← haw] at hy ⊢
  obtain ⟨Q, hQ, h0⟩ := part_eq_zero (RigidCech.singleK F) q _ _ ((beta_in_apply (RigidCech.singleK F) q a w).symm.trans hy)
  -- pass to the refined thickening, where the pullback vanishes on the nose
  let b : SA.Thickening X := ⟨Q, fun v => a.U (PieceLabel.coarse hQ v), fun v =>
    (closure_mono (PieceLabel.subset_coarse hQ v)).trans (a.sub _)⟩
  have hab : a ≤ b := ⟨hQ, fun _ => le_rfl⟩
  have hpb : (betaDatum (RigidCech.singleK F) b).pullback.f q ((thickStep (RigidCech.singleK F) hab).f q w) = 0 := by
    have h := congrArg (fun m => m.f q) (betaDatum_step (RigidCech.singleK F) hab)
    simp only [HomologicalComplex.comp_f] at h
    exact (ConcreteCategory.congr_hom h w).trans h0
  rw [← thickStep_in_apply (RigidCech.singleK F) q hab w]
  generalize (thickStep (RigidCech.singleK F) hab).f q w = w' at hpb ⊢
  have := Fintype.ofFinite (PieceLabel b.base)
  set n := Fintype.card (PieceLabel b.base) with hn
  let v : (faceSys (RigidCech.singleK F) (thickFace b) (thickFace_mono b)).Cochains q := w'
  have hsubP : ∀ S : Finset (PieceLabel b.base),
      (pieceFace b.base S).1 ⊆ (thickFace b S).1 := fun S => by
    have := piece_thick b S
    rwa [Finset.image_id] at this
  have hres : ∀ (p : ℕ) (S : {S : Finset (PieceLabel b.base) // S.card = p + 1}),
      ((RigidCech.singleK F).res (thickFace b S.val) (pieceFace b.base S.val) (hsubP S.val)).f (q - (p : ℤ))
        (v p S) = 0 := by
    intro p S
    have h1 : (betaDatum (RigidCech.singleK F) b).pullbackMap q v = 0 := hpb
    have h2 : (betaDatum (RigidCech.singleK F) b).column p (q - (p : ℤ)) (v p) = 0 := by
      refine (pullbackMap_apply (betaDatum (RigidCech.singleK F) b) q v p).symm.trans ?_
      rw [h1]
      rfl
    have h3' := congrFun h2 S
    exact (faceDatum_column_id (RigidCech.singleK F) (thickFace b) (thickFace_mono b) (pieceFace b.base)
      (pieceFace_mono b.base) id rfl (piece_thick b) hsubP p _ (v p) S).symm.trans h3'
  have h1 := fun c : Σ p : Fin n, {S : Finset (PieceLabel b.base) // S.card = (p : ℕ) + 1} =>
    singleK_vanish F h3 (thickFace b c.2.val) (pieceFace b.base c.2.val) (hsubP c.2.val)
      (⋂ u ∈ c.2.val, (b.U u : Set X))
      (isOpen_biInter_finset fun u _ => (b.U u).isOpen)
      (fun x hx => Set.mem_iInter₂.mpr fun u hu =>
        b.sub u ((mem_pieceFace b.base _ x).mp hx u hu))
      (fun x hx => (mem_thickFace b _ x).mpr fun u hu =>
        subset_closure (Set.mem_iInter₂.mp hx u hu))
      (q - ((c.1 : ℕ) : ℤ)) (v (c.1 : ℕ) c.2) (hres _ _)
  choose N W hW hKW hWN hN hz using h1
  let W' : Finset (PieceLabel b.base) → Set X := fun S => ⋂ c, ⋂ (_ : c.2.val = S), W c
  have hW'o : ∀ S, IsOpen (W' S) := fun S => isOpen_iInter_of_finite fun c =>
    isOpen_iInter_of_finite fun _ => hW c
  have hW'P : ∀ S, (pieceFace b.base S).1 ⊆ W' S := fun S => Set.subset_iInter fun c =>
    Set.subset_iInter fun hc => hc ▸ hKW c
  obtain ⟨U, hsub, hle, hUW⟩ := exists_shrink b W' hW'o hW'P
  set b' : SA.Thickening X := ⟨b.base, U, hsub⟩ with hb'
  have hNb : ∀ c, (thickFace b' c.2.val).1 ⊆ (N c).1 := fun c =>
    (hUW c.2.val).trans (((Set.iInter_subset _ c).trans (Set.iInter_subset _ rfl)).trans (hWN c))
  have h0' : (thickStep (RigidCech.singleK F) hle).f q w' = 0 := by
    have hid : (PieceLabel.coarse hle.choose : PieceLabel b.base → PieceLabel b.base) = id :=
      PieceLabel.coarse_refl _
    have hsubf : ∀ S : Finset (PieceLabel b.base), (thickFace b' S).1 ⊆ (thickFace b S).1 := by
      intro S
      have h := thickFace_coarse hle S
      rw [hid] at h
      rwa [Finset.image_id] at h
    change (faceDatum (RigidCech.singleK F) (thickFace b) (thickFace_mono b) (thickFace b') (thickFace_mono b')
      (PieceLabel.coarse hle.choose) (thickFace_coarse hle)).pullbackMap q v = 0
    refine DFinsupp.ext fun p => ?_
    change (faceDatum (RigidCech.singleK F) (thickFace b) (thickFace_mono b) (thickFace b') (thickFace_mono b')
      (PieceLabel.coarse hle.choose) (thickFace_coarse hle)).pullbackMap q v p = 0
    rw [pullbackMap_apply]
    by_cases hp : p < n
    · funext S
      refine (faceDatum_column_id (RigidCech.singleK F) (thickFace b) (thickFace_mono b) (thickFace b')
        (thickFace_mono b') _ hid (thickFace_coarse hle) hsubf p _ (v p) S).trans ?_
      have h2 := res_res (RigidCech.singleK F) (thickFace b S.val) (N ⟨⟨p, hp⟩, S⟩) (thickFace b' S.val)
        (hN ⟨⟨p, hp⟩, S⟩) (hNb ⟨⟨p, hp⟩, S⟩) (q - (p : ℤ)) (v p S)
      rw [hz ⟨⟨p, hp⟩, S⟩, map_zero] at h2
      exact h2.symm
    · exact @Subsingleton.elim _ (column_subsingleton (faceSys (RigidCech.singleK F) (thickFace b')
        (thickFace_mono b')) p (q - (p : ℤ)) (hn ▸ hp)) _ _
  rw [← thickStep_in_apply (RigidCech.singleK F) q hle w', h0']
  exact map_zero ((thickIn (RigidCech.singleK F) b').f q).hom

theorem proved : Statement := by
  intro R _ X _ _ _ F hF q
  have h3 : HA.shKThree F := hF.1.2.2
  have hc : ∀ n, IsIso ((SA.beta (RigidCech.singleK F)).f n) := by
    intro n
    have hb : Function.Bijective ((SA.beta (RigidCech.singleK F)).f n).hom := by
      refine ⟨(injective_iff_map_eq_zero _).mpr fun y hy => ?_, beta_surjective F h3 n⟩
      exact beta_eq_zero F h3 n y hy
    exact (LinearEquiv.ofBijective _ hb).toModuleIso.isIso_hom
  have : IsIso (SA.beta (RigidCech.singleK F)) := HomologicalComplex.Hom.isIso_of_components _
  exact ConcreteCategory.bijective_of_isIso
    (HomologicalComplex.homologyMap (SA.beta (RigidCech.singleK F)) q)

end ImplicitAtlas.Full.DR.CompactDual.Beta
end
