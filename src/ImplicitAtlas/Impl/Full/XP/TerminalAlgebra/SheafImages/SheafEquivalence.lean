import ImplicitAtlas.Specs.Full.HA.OpenCechSupports
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.Neighborhoods

/-!
# Pardon A.1.8: sheaves on compact sets and sheaves on open sets

For a locally compact Hausdorff space the functors `alphaToCompact` and `alphaToOpen` restrict
to an equivalence between the sheaves on open sets and the sheaves on compact sets.

* `F` a sheaf on opens: the germs along compact sets satisfy (ShK1)–(ShK3), using A.1.7 and
  exactness of filtered colimits.
* `G` a sheaf on compacts: finitely many compact pieces glue (induction from (ShK1), (ShK2)),
  hence compatible families on the compact subsets of the members of an open cover glue.
* The unit is an isomorphism by local compactness and the two sheaf axioms; the counit is an
  isomorphism by (ShK3).
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped Topology

noncomputable section
namespace ImplicitAtlas.Full.XP.SheafImages

/-! ### Elementwise forms of the structure maps -/

section Elements

variable {R X : Type} [CommRing R] [TopologicalSpace X]

theorem diagram_res_res {I : Type} [Preorder I] (F : ModuleDiagram R I) {U V W : I}
    (h : V ≤ U) (k : W ≤ V) (x : F.obj U) :
    (F.res V W k).hom ((F.res U V h).hom x) = (F.res U W (k.trans h)).hom x :=
  F.res_res_apply h k x

theorem diagram_res_self {I : Type} [Preorder I] (F : ModuleDiagram R I) {U : I} (h : U ≤ U)
    (x : F.obj U) : (F.res U U h).hom x = x :=
  F.res_self_apply h x

theorem germ_res (F : OpenModule R X) (U V : Opens X) (i : V ≤ U) (K : KSet X)
    (h : K.1 ⊆ V.1) (x : F.obj U) :
    (aroundι F V K h).hom ((F.res U V i).hom x) = (aroundι F U K (h.trans i)).hom x :=
  congrArg (fun g => g.hom x) (res_aroundι F U V i K h)

theorem germ_compact_res (F : OpenModule R X) (U : Opens X) (K L : KSet X) (h : K.1 ⊆ U.1)
    (j : L ≤ K) (x : F.obj U) :
    ((alphaToCompact F).res K L j).hom ((aroundι F U K h).hom x) =
      (aroundι F U L (Set.Subset.trans j h)).hom x :=
  congrArg (fun g => g.hom x) (aroundι_res F U K L h j)

theorem inside_res_apply (G : CompactModule R X) {U V : Opens X} (h : V ≤ U) (K : KSet X)
    (k : K.1 ⊆ V.1) (x : insideSections G U) :
    (insideπ G V K k).hom ((insideRes G h).hom x) = (insideπ G U K (k.trans h)).hom x :=
  congrArg (fun f => f.hom x) (insideRes_π G h K k)

theorem inside_proj_res (G : CompactModule R X) (U : Opens X) (K L : KSet X) (h : K.1 ⊆ U.1)
    (i : L ≤ K) (x : insideSections G U) :
    (G.res K L i).hom ((insideπ G U K h).hom x) =
      (insideπ G U L (Set.Subset.trans i h)).hom x :=
  congrArg (fun f => f.hom x) (insideπ_res G U K L h i)

theorem inside_elem_ext (G : CompactModule R X) (U : Opens X) (x y : insideSections G U)
    (h : ∀ (K : KSet X) (hK : K.1 ⊆ U.1),
      (insideπ G U K hK).hom x = (insideπ G U K hK).hom y) : x = y :=
  Concrete.limit_ext (compactInsideDiagram G U) x y (fun j => h j.unop.1 j.unop.2)

/-- A compatible family on the compact subsets of `U` is an element of the limit. -/
theorem inside_mk (G : CompactModule R X) (U : Opens X)
    (g : ∀ K : CompactInside U, G.obj K.1)
    (hg : ∀ (K L : CompactInside U) (h : L.1 ≤ K.1), (G.res K.1 L.1 h).hom (g K) = g L) :
    ∃ t : insideSections G U, ∀ (K : KSet X) (hK : K.1 ⊆ U.1),
      (insideπ G U K hK).hom t = g ⟨K, hK⟩ := by
  let c : Cone (compactInsideDiagram G U) :=
    { pt := ModuleCat.of R R
      π :=
        { app := fun K => ModuleCat.ofHom (LinearMap.toSpanSingleton R (G.obj K.unop.1) (g K.unop))
          naturality := by
            intro K L i
            apply ModuleCat.hom_ext
            apply LinearMap.ext_ring
            show (1 : R) • g L.unop =
              (G.res K.unop.1 L.unop.1 (leOfHom i.unop)).hom ((1 : R) • g K.unop)
            rw [one_smul, one_smul, hg] } }
  refine ⟨(limit.lift (compactInsideDiagram G U) c).hom (1 : R), fun K hK => ?_⟩
  have h := congrArg (fun f => f.hom (1 : R))
    (limit.lift_π c (op (⟨K, hK⟩ : CompactInside U)))
  exact h.trans (one_smul R (g ⟨K, hK⟩))

instance (S : Set X) : IsDirected (OpenAround S) (· ≥ ·) :=
  ⟨fun U V => ⟨⟨U.1 ⊓ V.1, Set.subset_inter U.2 V.2⟩,
    show U.1 ⊓ V.1 ≤ U.1 from inf_le_left, show U.1 ⊓ V.1 ≤ V.1 from inf_le_right⟩⟩

instance (S : Set X) : Nonempty (OpenAround S) := ⟨⟨⊤, fun _ _ => trivial⟩⟩

theorem germ_rep (F : OpenModule R X) (K : KSet X) (z : aroundSections F K.1) :
    ∃ (U : Opens X) (h : K.1 ⊆ U.1) (x : F.obj U), (aroundι F U K h).hom x = z := by
  obtain ⟨j, x, hx⟩ := Concrete.colimit_exists_rep (openAroundDiagram F K.1) z
  exact ⟨j.unop.1, j.unop.2, x, hx⟩

/-- A vanishing germ vanishes on a smaller neighbourhood. -/
theorem germ_eq_zero (F : OpenModule R X) (K : KSet X) (U : Opens X) (h : K.1 ⊆ U.1)
    (x : F.obj U) (hx : (aroundι F U K h).hom x = 0) :
    ∃ (V : Opens X) (_ : K.1 ⊆ V.1) (i : V ≤ U), (F.res U V i).hom x = 0 := by
  have h0 : colimit.ι (openAroundDiagram F K.1) (op ⟨U, h⟩) x =
      colimit.ι (openAroundDiagram F K.1) (op ⟨U, h⟩) (0 : F.obj U) := by
    show (aroundι F U K h).hom x = (aroundι F U K h).hom 0
    rw [hx, map_zero]
  obtain ⟨k, f, g, hfg⟩ := Concrete.colimit_exists_of_rep_eq (openAroundDiagram F K.1)
    (show (openAroundDiagram F K.1).obj (op ⟨U, h⟩) from x)
    (show (openAroundDiagram F K.1).obj (op ⟨U, h⟩) from (0 : F.obj U)) h0
  have hfg' : (F.res U k.unop.1 (leOfHom f.unop)).hom x =
      (F.res U k.unop.1 (leOfHom g.unop)).hom 0 := hfg
  exact ⟨k.unop.1, k.unop.2, leOfHom f.unop, by rw [hfg', map_zero]⟩

end Elements

/-! ### The sheaf axiom on opens -/

section OpenSheaf

variable {R X : Type} [CommRing R] [TopologicalSpace X]

theorem sheaf_zero (F : OpenModule R X) (hF : OpenSheafCondition F) {A : Type}
    (C : A → Opens X) (W : Opens X) (hle : ∀ a, C a ≤ W) (hcov : W ≤ ⨆ a, C a)
    (t : F.obj W) (h : ∀ a, (F.res W (C a) (hle a)).hom t = 0) : t = 0 := by
  have e : (⨆ a, C a) = W := le_antisymm (iSup_le hle) hcov
  subst e
  obtain ⟨g, _, hu⟩ := hF A C (fun _ => 0) (fun a b => (map_zero _).trans (map_zero _).symm)
  have h1 : t = g := hu t h
  have h2 : (0 : F.obj (⨆ a, C a)) = g := hu 0 (fun a => map_zero _)
  rw [h1, h2]

theorem sheaf_glue (F : OpenModule R X) (hF : OpenSheafCondition F) {A : Type}
    (C : A → Opens X) (W : Opens X) (hW : (⨆ a, C a) = W) (hle : ∀ a, C a ≤ W)
    (s : ∀ a, F.obj (C a))
    (hs : ∀ a b, (F.res (C a) (C a ⊓ C b) inf_le_left).hom (s a) =
      (F.res (C b) (C a ⊓ C b) inf_le_right).hom (s b)) :
    ∃ t : F.obj W, ∀ a, (F.res W (C a) (hle a)).hom t = s a := by
  subst hW
  obtain ⟨t, ht, _⟩ := hF A C s hs
  exact ⟨t, ht⟩

theorem sheaf_glue_two (F : OpenModule R X) (hF : OpenSheafCondition F) (V W : Opens X)
    (x : F.obj V) (y : F.obj W)
    (h : (F.res V (V ⊓ W) inf_le_left).hom x = (F.res W (V ⊓ W) inf_le_right).hom y) :
    ∃ t : F.obj (V ⊔ W), (F.res (V ⊔ W) V le_sup_left).hom t = x ∧
      (F.res (V ⊔ W) W le_sup_right).hom t = y := by
  let C : Bool → Opens X := fun b => Bool.rec W V b
  let s : ∀ b, F.obj (C b) := fun b => Bool.rec (motive := fun b => F.obj (C b)) y x b
  have hle : ∀ b, C b ≤ V ⊔ W := fun b => by
    cases b
    · exact le_sup_right
    · exact le_sup_left
  have hW : (⨆ b, C b) = V ⊔ W := iSup_bool_eq
  have h' : (F.res W (W ⊓ V) inf_le_left).hom y = (F.res V (W ⊓ V) inf_le_right).hom x := by
    have := congrArg (fun z => (F.res (V ⊓ W) (W ⊓ V) (le_of_eq (inf_comm _ _))).hom z) h
    simp only [diagram_res_res] at this
    exact this.symm
  obtain ⟨t, ht⟩ := sheaf_glue F hF C (V ⊔ W) hW hle s (by
    intro a b
    cases a <;> cases b
    · rfl
    · exact h'
    · exact h
    · rfl)
  exact ⟨t, ht true, ht false⟩

end OpenSheaf

/-! ### Finitely many compact pieces -/

section FiniteCompacts

variable {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X]

/-- Locality for finitely many compact pieces, from (ShK1) and (ShK2). -/
theorem compact_ext {G : CompactModule R X} (h1 : shKOne G) (h2 : shKTwo G) {ι : Type}
    (C : ι → KSet X) (s : Finset ι) :
    ∀ (U : KSet X), U.1 ⊆ (⋃ i ∈ s, (C i).1) → ∀ x y : G.obj U,
      (∀ (M : KSet X) (h : M ≤ U), (∃ i ∈ s, M.1 ⊆ (C i).1) →
        (G.res U M h).hom x = (G.res U M h).hom y) → x = y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U hU x y _
    have hU0 : U = ⟨∅, isCompact_empty⟩ := Subtype.ext (Set.subset_empty_iff.1 (by simpa using hU))
    subst hU0
    exact @Subsingleton.elim _ h1 x y
  | @insert i s _ ih =>
    intro U hU x y h
    let A : KSet X := ⟨U.1 ∩ (C i).1, U.2.inter_right (C i).2.isClosed⟩
    let B : KSet X := ⟨U.1 ∩ ⋃ j ∈ s, (C j).1,
      U.2.inter_right (s.isCompact_biUnion fun j _ => (C j).2).isClosed⟩
    let D : KSet X := ⟨A.1 ∩ B.1, A.2.inter_right B.2.isClosed⟩
    have hUAB : U.1 = A.1 ∪ B.1 := by
      show U.1 = U.1 ∩ (C i).1 ∪ U.1 ∩ ⋃ j ∈ s, (C j).1
      rw [← Set.inter_union_distrib_left]
      rw [Finset.set_biUnion_insert] at hU
      exact (Set.inter_eq_left.2 hU).symm
    have hA : A ≤ U := show U.1 ∩ (C i).1 ⊆ U.1 from Set.inter_subset_left
    have hB : B ≤ U := show U.1 ∩ (⋃ j ∈ s, (C j).1) ⊆ U.1 from Set.inter_subset_left
    have dA : D ≤ A := show A.1 ∩ B.1 ⊆ A.1 from Set.inter_subset_left
    have dB : D ≤ B := show A.1 ∩ B.1 ⊆ B.1 from Set.inter_subset_right
    have eA : (G.res U A hA).hom x = (G.res U A hA).hom y :=
      h A hA ⟨i, Finset.mem_insert_self _ _, Set.inter_subset_right⟩
    have eB : (G.res U B hB).hom x = (G.res U B hB).hom y := by
      refine ih B Set.inter_subset_right _ _ fun M hM hs => ?_
      obtain ⟨j, hj, hMj⟩ := hs
      rw [diagram_res_res, diagram_res_res]
      exact h M (hM.trans hB) ⟨j, Finset.mem_insert_of_mem hj, hMj⟩
    obtain ⟨z, _, hz⟩ := h2 A B U D hUAB rfl hA hB dA dB
      ((G.res U A hA).hom x) ((G.res U B hB).hom x)
      (show (G.res A D dA).hom ((G.res U A hA).hom x) =
          (G.res B D dB).hom ((G.res U B hB).hom x) by rw [diagram_res_res, diagram_res_res])
    have hx : x = z := hz x ⟨rfl, rfl⟩
    have hy : y = z := hz y ⟨eA.symm, eB.symm⟩
    rw [hx, hy]

/-- Gluing for finitely many compact pieces, from (ShK1) and (ShK2). -/
theorem compact_glue {G : CompactModule R X} (h1 : shKOne G) (h2 : shKTwo G) {ι : Type}
    (C : ι → KSet X) (s : Finset ι) :
    ∀ (U : KSet X), U.1 ⊆ (⋃ i ∈ s, (C i).1) →
      ∀ (g : ∀ M : KSet X, M ≤ U → (∃ i ∈ s, M.1 ⊆ (C i).1) → G.obj M),
        (∀ (M N : KSet X) (hM : M ≤ U) (hN : N ≤ M) (sM : ∃ i ∈ s, M.1 ⊆ (C i).1)
          (sN : ∃ i ∈ s, N.1 ⊆ (C i).1),
          (G.res M N hN).hom (g M hM sM) = g N (hN.trans hM) sN) →
        ∃ x : G.obj U, ∀ (M : KSet X) (hM : M ≤ U) (sM : ∃ i ∈ s, M.1 ⊆ (C i).1),
          (G.res U M hM).hom x = g M hM sM := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro U _ g _
    refine ⟨0, fun M hM sM => ?_⟩
    obtain ⟨i, hi, _⟩ := sM
    exact absurd hi (Finset.not_mem_empty i)
  | @insert i s _ ih =>
    intro U hU g hg
    let A : KSet X := ⟨U.1 ∩ (C i).1, U.2.inter_right (C i).2.isClosed⟩
    let B : KSet X := ⟨U.1 ∩ ⋃ j ∈ s, (C j).1,
      U.2.inter_right (s.isCompact_biUnion fun j _ => (C j).2).isClosed⟩
    let D : KSet X := ⟨A.1 ∩ B.1, A.2.inter_right B.2.isClosed⟩
    have hUAB : U.1 = A.1 ∪ B.1 := by
      show U.1 = U.1 ∩ (C i).1 ∪ U.1 ∩ ⋃ j ∈ s, (C j).1
      rw [← Set.inter_union_distrib_left]
      have hU' := hU
      rw [Finset.set_biUnion_insert] at hU'
      exact (Set.inter_eq_left.2 hU').symm
    have hA : A ≤ U := show U.1 ∩ (C i).1 ⊆ U.1 from Set.inter_subset_left
    have hB : B ≤ U := show U.1 ∩ (⋃ j ∈ s, (C j).1) ⊆ U.1 from Set.inter_subset_left
    have dA : D ≤ A := show A.1 ∩ B.1 ⊆ A.1 from Set.inter_subset_left
    have dB : D ≤ B := show A.1 ∩ B.1 ⊆ B.1 from Set.inter_subset_right
    have sA : ∃ j ∈ insert i s, A.1 ⊆ (C j).1 :=
      ⟨i, Finset.mem_insert_self _ _, Set.inter_subset_right⟩
    have sD : ∃ j ∈ insert i s, D.1 ⊆ (C j).1 :=
      ⟨i, Finset.mem_insert_self _ _, Set.Subset.trans dA Set.inter_subset_right⟩
    have up : ∀ M : KSet X, (∃ j ∈ s, M.1 ⊆ (C j).1) → ∃ j ∈ insert i s, M.1 ⊆ (C j).1 :=
      fun M ⟨j, hj, hMj⟩ => ⟨j, Finset.mem_insert_of_mem hj, hMj⟩
    obtain ⟨b, hb⟩ := ih B Set.inter_subset_right
      (fun M hM sM => g M (hM.trans hB) (up M sM))
      (fun M N hM hN sM sN => hg M N (hM.trans hB) hN (up M sM) (up N sN))
    have hab : (G.res A D dA).hom (g A hA sA) = (G.res B D dB).hom b := by
      rw [hg A D hA dA sA sD]
      refine compact_ext h1 h2 C s D (Set.Subset.trans dB Set.inter_subset_right) _ _
        fun M hM sM => ?_
      rw [hg D M (dA.trans hA) hM sD (up M sM), diagram_res_res, hb M (hM.trans dB) sM]
    obtain ⟨x, ⟨xA, xB⟩, _⟩ := h2 A B U D hUAB rfl hA hB dA dB _ b hab
    refine ⟨x, fun M hM sM => ?_⟩
    refine compact_ext h1 h2 C (insert i s) M (Set.Subset.trans hM hU) _ _ fun N hN sN => ?_
    rw [diagram_res_res, hg M N hM hN sM sN]
    obtain ⟨j, hj, hNj⟩ := sN
    rcases Finset.mem_insert.1 hj with hji | hjs
    · have hNA : N ≤ A := Set.subset_inter (Set.Subset.trans hN hM) (hji ▸ hNj)
      have e := congrArg (fun z => (G.res A N hNA).hom z) xA
      simp only [diagram_res_res] at e
      rw [e, hg A N hA hNA sA]
    · have hNB : N ≤ B := Set.subset_inter (Set.Subset.trans hN hM)
        (hNj.trans (Set.subset_biUnion_of_mem (u := fun j => (C j).1) hjs))
      have e := congrArg (fun z => (G.res B N hNB).hom z) xB
      simp only [diagram_res_res] at e
      rw [e, hb N hNB ⟨j, hjs, hNj⟩]

omit [T2Space X] in
/-- A compact set in an open cover is covered by finitely many compact subsets of members. -/
theorem compact_cover [LocallyCompactSpace X] {A : Type} (U : A → Opens X) (K : KSet X)
    (hK : K.1 ⊆ (⨆ a, U a : Opens X).1) :
    ∃ (t : Finset K.1) (C : K.1 → KSet X), K.1 ⊆ (⋃ p ∈ t, (C p).1) ∧
      ∀ p, ∃ a, (C p).1 ⊆ (U a).1 := by
  have h : ∀ p ∈ K.1, ∃ C : Set X, IsCompact C ∧ p ∈ interior C ∧ ∃ a, C ⊆ (U a).1 := by
    intro p hp
    have hp' : p ∈ ⨆ a, U a := hK hp
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hp'
    obtain ⟨C, hC, hpC, hCU⟩ := exists_compact_subset (U a).2 ha
    exact ⟨C, hC, hpC, a, hCU⟩
  choose C hC hpC hCU using h
  obtain ⟨t, ht⟩ := K.2.elim_finite_subcover (fun p : K.1 => interior (C p.1 p.2))
    (fun _ => isOpen_interior) (fun p hp => Set.mem_iUnion.2 ⟨⟨p, hp⟩, hpC p hp⟩)
  exact ⟨t, fun p => ⟨C p.1 p.2, hC p.1 p.2⟩,
    ht.trans (Set.iUnion₂_mono fun p _ => interior_subset), fun p => hCU p.1 p.2⟩

end FiniteCompacts

/-! ### The four assertions of A.1.8 -/

section Equivalence

variable {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

omit [T2Space X] [LocallyCompactSpace X] in
theorem compact_shKOne (F : OpenModule R X) (hF : OpenSheafCondition F) :
    shKOne (alphaToCompact F) := by
  have hbot : ∀ t : F.obj ⊥, t = 0 := fun t =>
    sheaf_zero F hF (A := PEmpty) (fun a => a.elim) ⊥ (fun a => a.elim) bot_le t (fun a => a.elim)
  have key : ∀ z : aroundSections F (∅ : Set X), z = 0 := by
    intro z
    obtain ⟨U, h, x, rfl⟩ := germ_rep F ⟨∅, isCompact_empty⟩ z
    have e := germ_res F U ⊥ bot_le ⟨∅, isCompact_empty⟩ (Set.empty_subset _) x
    rw [hbot ((F.res U ⊥ bot_le).hom x), map_zero] at e
    exact e.symm
  exact ⟨fun a b => (key a).trans (key b).symm⟩

omit [LocallyCompactSpace X] in
theorem compact_shKTwo (F : OpenModule R X) (hF : OpenSheafCondition F) :
    shKTwo (alphaToCompact F) := by
  intro A B U D hU hD ha hb da db a b hab
  obtain ⟨V, hV, x, rfl⟩ := germ_rep F A a
  obtain ⟨W, hW, y, rfl⟩ := germ_rep F B b
  have hDV : D.1 ⊆ (V ⊓ W).1 := by
    rw [hD]
    exact fun p hp => ⟨hV hp.1, hW hp.2⟩
  have e : (aroundι F (V ⊓ W) D hDV).hom
      ((F.res V (V ⊓ W) inf_le_left).hom x - (F.res W (V ⊓ W) inf_le_right).hom y) = 0 := by
    rw [map_sub, germ_res, germ_res, sub_eq_zero]
    rw [germ_compact_res, germ_compact_res] at hab
    exact hab
  obtain ⟨N, hN, iN, hz⟩ := germ_eq_zero F D _ hDV _ e
  obtain ⟨V', W', hV'o, hW'o, hAV', hBW', hsub⟩ :=
    exists_open_neighborhoods_inter_subset (X := X) A.2 B.2 N.2 (hD ▸ hN)
  let V1 : Opens X := V ⊓ ⟨V', hV'o⟩
  let W1 : Opens X := W ⊓ ⟨W', hW'o⟩
  have hVW : V1 ⊓ W1 ≤ N := fun p hp => hsub ⟨hp.1.2, hp.2.2⟩
  have iV : V1 ≤ V := inf_le_left
  have iW : W1 ≤ W := inf_le_left
  have hxy : (F.res V1 (V1 ⊓ W1) inf_le_left).hom ((F.res V V1 iV).hom x) =
      (F.res W1 (V1 ⊓ W1) inf_le_right).hom ((F.res W W1 iW).hom y) := by
    have := congrArg (fun t => (F.res N (V1 ⊓ W1) hVW).hom t) hz
    simp only [map_zero, map_sub, diagram_res_res, sub_eq_zero] at this
    simp only [diagram_res_res]
    exact this
  obtain ⟨t, ht1, ht2⟩ := sheaf_glue_two F hF V1 W1 _ _ hxy
  have hA1 : A.1 ⊆ V1.1 := fun p hp => ⟨hV hp, hAV' hp⟩
  have hB1 : B.1 ⊆ W1.1 := fun p hp => ⟨hW hp, hBW' hp⟩
  have hUt : U.1 ⊆ (V1 ⊔ W1).1 := by
    rw [hU]
    rintro p (hp | hp)
    · exact Or.inl (hA1 hp)
    · exact Or.inr (hB1 hp)
  have rA : ((alphaToCompact F).res U A ha).hom ((aroundι F (V1 ⊔ W1) U hUt).hom t) =
      (aroundι F V A hV).hom x := by
    rw [germ_compact_res]
    have e1 := germ_res F (V1 ⊔ W1) V1 le_sup_left A hA1 t
    rw [ht1, germ_res] at e1
    exact e1.symm
  have rB : ((alphaToCompact F).res U B hb).hom ((aroundι F (V1 ⊔ W1) U hUt).hom t) =
      (aroundι F W B hW).hom y := by
    rw [germ_compact_res]
    have e1 := germ_res F (V1 ⊔ W1) W1 le_sup_right B hB1 t
    rw [ht2, germ_res] at e1
    exact e1.symm
  let w : (alphaToCompact F).obj U := (aroundι F (V1 ⊔ W1) U hUt).hom t
  have rA' : ((alphaToCompact F).res U A ha).hom w = (aroundι F V A hV).hom x := rA
  have rB' : ((alphaToCompact F).res U B hb).hom w = (aroundι F W B hW).hom y := rB
  refine ⟨w, ⟨rA', rB'⟩, fun z' hz' => ?_⟩
  -- uniqueness
  obtain ⟨M, hM, m, hm⟩ := germ_rep F U (z' - w)
  have dA : ((alphaToCompact F).res U A ha).hom ((aroundι F M U hM).hom m) = 0 := by
    rw [hm]
    erw [map_sub]
    rw [hz'.1, rA', sub_self]
  have dB : ((alphaToCompact F).res U B hb).hom ((aroundι F M U hM).hom m) = 0 := by
    rw [hm]
    erw [map_sub]
    rw [hz'.2, rB', sub_self]
  rw [germ_compact_res] at dA dB
  obtain ⟨MA, hMA, iA, zA⟩ := germ_eq_zero F A M _ m dA
  obtain ⟨MB, hMB, iB, zB⟩ := germ_eq_zero F B M _ m dB
  have hsup : MA ⊔ MB ≤ M := sup_le iA iB
  have hm0 : (F.res M (MA ⊔ MB) hsup).hom m = 0 := by
    let E : Bool → Opens X := fun b => Bool.rec MB MA b
    refine sheaf_zero F hF E (MA ⊔ MB) (fun b => ?_)
      (sup_le (le_iSup E true) (le_iSup E false)) _ (fun b => ?_)
    · cases b
      · exact le_sup_right
      · exact le_sup_left
    · cases b
      · rw [diagram_res_res]
        exact zB
      · rw [diagram_res_res]
        exact zA
  have hUM : U.1 ⊆ (MA ⊔ MB).1 := by
    rw [hU]
    rintro p (hp | hp)
    · exact Or.inl (hMA hp)
    · exact Or.inr (hMB hp)
  have e0 := germ_res F M (MA ⊔ MB) hsup U hUM m
  rw [hm0, map_zero] at e0
  have : z' - w = 0 := hm.symm.trans e0.symm
  exact sub_eq_zero.1 this

omit [T2Space X] in
/-- (ShK3) holds for the germs of any presheaf. -/
theorem compact_shKThree (F : OpenModule R X) :
    shKThree (alphaToCompact F) := by
  intro K
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
  · have key : ∀ z : aroundSections (alphaToOpen (alphaToCompact F)) K.1,
        ((alphaCounit (alphaToCompact F)).app (op K)).hom z = 0 → z = 0 := by
      intro z hz
      obtain ⟨U, h, s, rfl⟩ := germ_rep (alphaToOpen (alphaToCompact F)) K z
      have hsK : (insideπ (alphaToCompact F) U K h).hom s = 0 :=
        (congrArg (fun f => f.hom s) (aroundι_alphaCounit (alphaToCompact F) U K h)).symm.trans hz
      obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between K.2 U.2 h
      let L' : KSet X := ⟨L, hL⟩
      have hKL' : K ≤ L' := Set.Subset.trans hKL interior_subset
      obtain ⟨M, hM, x, hx⟩ := germ_rep F L' ((insideπ (alphaToCompact F) U L' hLU).hom s)
      have hxK : (aroundι F M K (Set.Subset.trans hKL' hM)).hom x = 0 := by
        have e := inside_proj_res (alphaToCompact F) U L' K hLU hKL' s
        rw [← hx, germ_compact_res] at e
        exact e.trans hsK
      obtain ⟨N, hN, iN, zN⟩ := germ_eq_zero F K M _ x hxK
      let W : Opens X := N ⊓ ⟨interior L, isOpen_interior⟩
      have hKW : K.1 ⊆ W.1 := fun p hp => ⟨hN hp, hKL hp⟩
      have hWU : W ≤ U := fun p hp => hLU (interior_subset hp.2)
      have hs0 : (insideRes (alphaToCompact F) hWU).hom s = 0 := by
        refine inside_elem_ext (alphaToCompact F) W _ _ fun M' hM' => ?_
        rw [inside_res_apply, map_zero]
        have hM'L : M' ≤ L' := fun p hp => interior_subset (hM' hp).2
        have e := inside_proj_res (alphaToCompact F) U L' M' hLU hM'L s
        rw [← hx, germ_compact_res] at e
        rw [← e]
        have hM'N : M'.1 ⊆ N.1 := fun p hp => (hM' hp).1
        have e2 := germ_res F M N iN M' hM'N x
        rw [zN, map_zero] at e2
        exact e2.symm
      have e := germ_res (alphaToOpen (alphaToCompact F)) U W hWU K hKW s
      change (aroundι (alphaToOpen (alphaToCompact F)) W K hKW).hom
        ((insideRes (alphaToCompact F) hWU).hom s) = _ at e
      rw [hs0, map_zero] at e
      exact e.symm
    intro a b hab
    have h0 := key (a - b : aroundSections (alphaToOpen (alphaToCompact F)) K.1) (by
      erw [map_sub]
      exact sub_eq_zero.2 hab)
    exact sub_eq_zero.1 h0
  · intro a
    have htri := congrArg (fun η => (η.app (op K)).hom a) (alpha_left_triangle F)
    exact ⟨_, htri⟩

theorem open_of_compact_sheaf (G : CompactModule R X) (h1 : shKOne G) (h2 : shKTwo G) :
    OpenSheafCondition (alphaToOpen G) := by
  intro A U s hs
  have compat : ∀ (a b : A) (M : KSet X) (ha : M.1 ⊆ (U a).1) (hb : M.1 ⊆ (U b).1),
      (insideπ G (U a) M ha).hom (s a) = (insideπ G (U b) M hb).hom (s b) := by
    intro a b M ha hb
    have hab : M.1 ⊆ (U a ⊓ U b).1 := Set.subset_inter ha hb
    have e := congrArg (fun z => (insideπ G (U a ⊓ U b) M hab).hom z) (hs a b)
    change (insideπ G (U a ⊓ U b) M hab).hom ((insideRes G inf_le_left).hom (s a)) =
      (insideπ G (U a ⊓ U b) M hab).hom ((insideRes G inf_le_right).hom (s b)) at e
    rw [inside_res_apply, inside_res_apply] at e
    exact e
  let γ : ∀ M : KSet X, (∃ a, M.1 ⊆ (U a).1) → G.obj M :=
    fun M h => (insideπ G (U h.choose) M h.choose_spec).hom (s h.choose)
  have γ_eq : ∀ (M : KSet X) (h : ∃ a, M.1 ⊆ (U a).1) (a : A) (ha : M.1 ⊆ (U a).1),
      γ M h = (insideπ G (U a) M ha).hom (s a) :=
    fun M h a ha => compat _ a M h.choose_spec ha
  have γ_res : ∀ (M N : KSet X) (hN : N ≤ M) (hM : ∃ a, M.1 ⊆ (U a).1)
      (hN' : ∃ a, N.1 ⊆ (U a).1), (G.res M N hN).hom (γ M hM) = γ N hN' := by
    intro M N hN hM hN'
    obtain ⟨a, ha⟩ := hM
    rw [γ_eq M _ a ha, γ_eq N _ a (Set.Subset.trans hN ha), inside_proj_res]
  have key : ∀ K : CompactInside (⨆ a, U a), ∃ x : G.obj K.1,
      ∀ (M : KSet X) (h : M ≤ K.1) (hM : ∃ a, M.1 ⊆ (U a).1), (G.res K.1 M h).hom x = γ M hM := by
    intro K
    obtain ⟨t, C, hcov, hC⟩ := compact_cover U K.1 K.2
    have small : ∀ M : KSet X, (∃ p ∈ t, M.1 ⊆ (C p).1) → ∃ a, M.1 ⊆ (U a).1 := by
      rintro M ⟨p, _, hp⟩
      obtain ⟨a, ha⟩ := hC p
      exact ⟨a, hp.trans ha⟩
    obtain ⟨x, hx⟩ := compact_glue h1 h2 C t K.1 hcov (fun M _ sM => γ M (small M sM))
      (fun M N _ hN sM sN => γ_res M N hN (small M sM) (small N sN))
    refine ⟨x, fun M hM hMa => ?_⟩
    refine compact_ext h1 h2 C t M (Set.Subset.trans hM hcov) _ _ fun N hN sN => ?_
    rw [diagram_res_res, hx N (hN.trans hM) sN, γ_res M N hN hMa (small N sN)]
  have uniq : ∀ (K : CompactInside (⨆ a, U a)) (x y : G.obj K.1),
      (∀ (M : KSet X) (h : M ≤ K.1) (hM : ∃ a, M.1 ⊆ (U a).1), (G.res K.1 M h).hom x = γ M hM) →
      (∀ (M : KSet X) (h : M ≤ K.1) (hM : ∃ a, M.1 ⊆ (U a).1), (G.res K.1 M h).hom y = γ M hM) →
      x = y := by
    intro K x y hx hy
    obtain ⟨t, C, hcov, hC⟩ := compact_cover U K.1 K.2
    refine compact_ext h1 h2 C t K.1 hcov x y fun M hM sM => ?_
    obtain ⟨p, _, hp⟩ := sM
    obtain ⟨a, ha⟩ := hC p
    rw [hx M hM ⟨a, hp.trans ha⟩, hy M hM ⟨a, hp.trans ha⟩]
  choose x hx using key
  obtain ⟨t, ht⟩ := inside_mk G (⨆ a, U a) x (by
    intro K L h
    refine uniq L _ _ (fun M hM hMa => ?_) (hx L)
    rw [diagram_res_res]
    exact hx K M (hM.trans h) hMa)
  refine ⟨t, fun a => ?_, fun t' ht' => ?_⟩
  · change (insideRes G (le_iSup U a)).hom t = s a
    refine inside_elem_ext G (U a) _ _ fun K hK => ?_
    rw [inside_res_apply, ht]
    have e := hx ⟨K, hK.trans (show U a ≤ ⨆ a, U a from le_iSup U a)⟩ K le_rfl ⟨a, hK⟩
    rw [diagram_res_self] at e
    rw [e, γ_eq K _ a hK]
  · refine inside_elem_ext G (⨆ a, U a) _ _ fun K hK => ?_
    rw [ht]
    refine uniq ⟨K, hK⟩ _ _ (fun M hM hMa => ?_) (hx ⟨K, hK⟩)
    obtain ⟨a, ha⟩ := hMa
    rw [inside_proj_res, γ_eq M _ a ha]
    have e : (insideRes G (le_iSup U a)).hom t' = s a := ht' a
    rw [← e, inside_res_apply]

omit [T2Space X] in
theorem unit_germ_injective (F : OpenModule R X) (hF : OpenSheafCondition F) (V : Opens X)
    (x : F.obj V) (h : ∀ (M : KSet X) (hM : M.1 ⊆ V.1), (aroundι F V M hM).hom x = 0) :
    x = 0 := by
  have nbhd : ∀ p : V.1, ∃ (C : KSet X) (N : Opens X) (i : N ≤ V),
      p.1 ∈ interior C.1 ∧ C.1 ⊆ N.1 ∧ C.1 ⊆ V.1 ∧ (F.res V N i).hom x = 0 := by
    intro p
    obtain ⟨C, hC, hpC, hCV⟩ := exists_compact_subset V.2 p.2
    obtain ⟨N, hN, iN, zN⟩ := germ_eq_zero F ⟨C, hC⟩ V hCV x (h ⟨C, hC⟩ hCV)
    exact ⟨⟨C, hC⟩, N, iN, hpC, hN, hCV, zN⟩
  choose C N iN hpC hCN hCV zN using nbhd
  let W : V.1 → Opens X := fun p => ⟨interior (C p).1, isOpen_interior⟩
  have hWN : ∀ p, W p ≤ N p := fun p q hq => hCN p (interior_subset hq)
  refine sheaf_zero F hF W V (fun p => (hWN p).trans (iN p))
    (fun q hq => Opens.mem_iSup.2 ⟨⟨q, hq⟩, hpC ⟨q, hq⟩⟩) x fun p => ?_
  have e := congrArg (fun z => (F.res (N p) (W p) (hWN p)).hom z) (zN p)
  simp only [diagram_res_res, map_zero] at e
  exact e

theorem unit_isIso (F : OpenModule R X) (hF : OpenSheafCondition F) : IsIso (alphaUnit F) := by
  have h1 := compact_shKOne F hF
  have h2 := compact_shKTwo F hF
  have main : ∀ U : (Opens X)ᵒᵖ, IsIso ((alphaUnit F).app U) := by
    intro V
    obtain ⟨U⟩ := V
    have proj : ∀ (x : F.obj U) (K : KSet X) (hK : K.1 ⊆ U.1),
        (insideπ (alphaToCompact F) U K hK).hom (((alphaUnit F).app (op U)).hom x) =
          (aroundι F U K hK).hom x :=
      fun x K hK => congrArg (fun f => f.hom x) (alphaUnit_π F U K hK)
    refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, ?_⟩
    · intro a b hab
      have hab' : ((alphaUnit F).app (op U)).hom a = ((alphaUnit F).app (op U)).hom b := hab
      refine sub_eq_zero.1 (unit_germ_injective F hF U (a - b : F.obj U) fun M hM => ?_)
      rw [map_sub, sub_eq_zero, ← proj a M hM, ← proj b M hM, hab']
    · change ∀ s : insideSections (alphaToCompact F) U,
        ∃ x : F.obj U, ((alphaUnit F).app (op U)).hom x = s
      intro s
      have nbhd : ∀ p : U.1, ∃ (C : KSet X) (hC : C.1 ⊆ U.1) (N : Opens X) (hN : C.1 ⊆ N.1)
          (y : F.obj N), p.1 ∈ interior C.1 ∧
          (aroundι F N C hN).hom y = (insideπ (alphaToCompact F) U C hC).hom s := by
        intro p
        obtain ⟨C, hC, hpC, hCU⟩ := exists_compact_subset U.2 p.2
        obtain ⟨N, hN, y, hy⟩ :=
          germ_rep F ⟨C, hC⟩ ((insideπ (alphaToCompact F) U ⟨C, hC⟩ hCU).hom s)
        exact ⟨⟨C, hC⟩, hCU, N, hN, y, hpC, hy⟩
      choose C hCU N hCN y hpC hy using nbhd
      let W : U.1 → Opens X := fun p => ⟨interior (C p).1, isOpen_interior⟩
      have hWN : ∀ p, W p ≤ N p := fun p q hq => hCN p (interior_subset hq)
      have hWU : ∀ p, W p ≤ U := fun p q hq => hCU p (interior_subset hq)
      let z : ∀ p, F.obj (W p) := fun p => (F.res (N p) (W p) (hWN p)).hom (y p)
      have germ_z : ∀ (p : U.1) (M : KSet X) (hM : M.1 ⊆ (W p).1) (hMU : M.1 ⊆ U.1),
          (aroundι F (W p) M hM).hom (z p) = (insideπ (alphaToCompact F) U M hMU).hom s := by
        intro p M hM hMU
        have hMC : M ≤ C p := Set.Subset.trans hM interior_subset
        rw [germ_res]
        have e := inside_proj_res (alphaToCompact F) U (C p) M (hCU p) hMC s
        rw [← hy p, germ_compact_res] at e
        exact e
      have compat : ∀ p q, (F.res (W p) (W p ⊓ W q) inf_le_left).hom (z p) =
          (F.res (W q) (W p ⊓ W q) inf_le_right).hom (z q) := by
        intro p q
        refine sub_eq_zero.1 (unit_germ_injective F hF (W p ⊓ W q) _ fun M hM => ?_)
        have hMp : M.1 ⊆ (W p).1 := fun r hr => (hM hr).1
        have hMq : M.1 ⊆ (W q).1 := fun r hr => (hM hr).2
        have hMU : M.1 ⊆ U.1 := fun r hr => hWU p (hMp hr)
        rw [map_sub, sub_eq_zero]
        exact (germ_res F (W p) (W p ⊓ W q) inf_le_left M hM (z p)).trans
          ((germ_z p M hMp hMU).trans ((germ_z q M hMq hMU).symm.trans
            (germ_res F (W q) (W p ⊓ W q) inf_le_right M hM (z q)).symm))
      have hsup : (⨆ p, W p) = U :=
        le_antisymm (iSup_le hWU) (fun q hq => Opens.mem_iSup.2 ⟨⟨q, hq⟩, hpC ⟨q, hq⟩⟩)
      obtain ⟨x, hx⟩ := sheaf_glue F hF W U hsup hWU z compat
      refine ⟨x, ?_⟩
      show ((alphaUnit F).app (op U)).hom x = s
      refine inside_elem_ext (alphaToCompact F) U _ _ fun K hK => ?_
      rw [proj]
      have hKW : K.1 ⊆ (⨆ p, W p : Opens X).1 := by
        rw [hsup]
        exact hK
      obtain ⟨t, D, hcov, hD⟩ := compact_cover W K hKW
      refine compact_ext h1 h2 D t K hcov _ _ fun M hM sM => ?_
      obtain ⟨q, _, hq⟩ := sM
      obtain ⟨p, hp⟩ := hD q
      have hMp : M.1 ⊆ (W p).1 := hq.trans hp
      have hMU : M.1 ⊆ U.1 := Set.Subset.trans hM hK
      rw [germ_compact_res, inside_proj_res, ← germ_z p M hMp hMU, ← hx p, germ_res]
  haveI : ∀ U, IsIso ((alphaUnit F).app U) := main
  exact NatIso.isIso_of_isIso_app (alphaUnit F)

omit [T2Space X] [LocallyCompactSpace X] in
theorem counit_isIso (G : CompactModule R X) (h3 : shKThree G) : IsIso (alphaCounit G) := by
  haveI : ∀ K : (KSet X)ᵒᵖ, IsIso ((alphaCounit G).app K) := fun K => h3 K.unop
  exact NatIso.isIso_of_isIso_app (alphaCounit G)

end Equivalence

/-- Pardon A.1.8. -/
theorem sheaf_equivalence {R X : Type} [CommRing R] [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] : SheafEquivalenceStatement R X :=
  ⟨fun F hF => ⟨compact_shKOne F hF, compact_shKTwo F hF, compact_shKThree F⟩,
    fun G hG => open_of_compact_sheaf G hG.1 hG.2.1,
    fun F hF => unit_isIso F hF,
    fun G hG => counit_isIso G hG.2.2⟩

end ImplicitAtlas.Full.XP.SheafImages
