import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology
import ImplicitAtlas.Impl.Full.HA.PureGluingDescent.Basic
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.FlagFiltration
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence


/-!
# Pardon, Lemma A.8.2 (`PureGluingStatement`)

The homotopy diagram consists of homotopy `K`-sheaves, and a homotopy `K`-sheaf exists only over
a locally compact space, so the statement over a Hausdorff space reduces to the setting of
Convention A.0.1. The total complex is a homotopy `K`-sheaf by the column filtration of
Lemma A.8.1, its stalks are computed column by column over the poset of indices whose open set
contains the point, the vertex inclusions are isomorphisms on `H⁰` over compact subsets of the
corresponding open set, and the global isomorphism is determined by its germs.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical Topology DirectSum
noncomputable section

namespace ImplicitAtlas.Full.HA.PureGluingProof

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X]

/-- The one point compact set. -/
abbrev ptK (x : X) : KSet X := ⟨{x}, isCompact_singleton⟩

/-! ## Homotopy K-sheaves -/

theorem locallyCompact_of_homK [T2Space X] (C : KComplex R X) (h : homK C) :
    LocallyCompactSpace X := by
  haveI : WeaklyLocallyCompactSpace X := ⟨fun x => by
    obtain ⟨L, hL, -, -, -⟩ := (h.2.2 (ptK x) 0).1 0
    exact ⟨L.1, L.2, mem_interior_iff_mem_nhds.1 (hL (Set.mem_singleton x))⟩⟩
  haveI : R1Space X := T2Space.r1Space
  exact WeaklyLocallyCompactSpace.locallyCompactSpace

theorem resH_resH (C : KComplex R X) (i : ℤ) (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1)
    (a : (C.obj K).homology i) :
    resH C i L M g (resH C i K L h a) = resH C i K M (g.trans h) a := by
  unfold resH
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, C.res_comp]

theorem resH_self (C : KComplex R X) (i : ℤ) (K : KSet X) (h : K.1 ⊆ K.1)
    (a : (C.obj K).homology i) : resH C i K K h a = a := by
  unfold resH
  rw [C.res_id, HomologicalComplex.homologyMap_id]
  rfl

/-- A section of a sheaf in degree `i` whose germs vanish is zero. -/
theorem eq_zero_of_germs [T2Space X] [LocallyCompactSpace X] (C : KComplex R X) (i : ℤ)
    (hC : sheafH C i) (K : KSet X) (h : (C.obj K).homology i)
    (hgerm : ∀ (x : X) (hx : x ∈ K.1),
      resH C i K (ptK x) (Set.singleton_subset_iff.2 hx) h = 0) : h = 0 := by
  obtain ⟨hempty, hglue, hcont⟩ := hC
  obtain ⟨L, hint, hKL, b, hb⟩ := (hcont K).1 h
  have local' : ∀ x : K.1, ∃ (M : KSet X) (g : M.1 ⊆ L.1), x.1 ∈ interior M.1 ∧
      resH C i L M g b = 0 := by
    intro x
    have hxL : ({x.1} : Set X) ⊆ L.1 := Set.singleton_subset_iff.2 (hKL x.2)
    have hbx : resH C i L (ptK x.1) hxL b = 0 := by
      have hxK : ({x.1} : Set X) ⊆ K.1 := Set.singleton_subset_iff.2 x.2
      have e := resH_resH C i L K (ptK x.1) hKL hxK b
      rw [hb] at e
      exact e.symm.trans (hgerm x.1 x.2)
    obtain ⟨M, hM, g, hg⟩ := (hcont (ptK x.1)).2 L
      (Set.singleton_subset_iff.2 (hint x.2)) hxL b hbx
    exact ⟨M, g, Set.singleton_subset_iff.1 hM, hg⟩
  choose M g hxM hM using local'
  obtain ⟨t, ht⟩ := K.2.elim_finite_subcover (fun x : K.1 => interior (M x).1)
    (fun _ => isOpen_interior) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hxM _⟩)
  have hclosed : ∀ s : Finset K.1, IsClosed (⋃ x ∈ s, (M x).1) := fun s =>
    s.finite_toSet.isClosed_biUnion fun x _ => (M x).2.isClosed
  let part : Finset K.1 → KSet X := fun s => ⟨K.1 ∩ ⋃ x ∈ s, (M x).1, K.2.inter_right (hclosed s)⟩
  have step : ∀ s : Finset K.1, resH C i K (part s) Set.inter_subset_left h = 0 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      have e : part ∅ = ⟨∅, isCompact_empty⟩ := Subtype.ext (by simp [part])
      have : Subsingleton ↥((C.obj (part ∅)).homology i) := by
        rw [e]
        exact hempty
      exact Subsingleton.elim _ _
    | insert hx ih =>
      rename_i x s
      let B : KSet X := ⟨K.1 ∩ (M x).1, K.2.inter_right (M x).2.isClosed⟩
      let I : KSet X := ⟨(part s).1 ∩ B.1, (part s).2.inter_right B.2.isClosed⟩
      have hU : (part (insert x s)).1 = (part s).1 ∪ B.1 := by
        show K.1 ∩ (⋃ y ∈ insert x s, (M y).1) =
          (K.1 ∩ ⋃ y ∈ s, (M y).1) ∪ (K.1 ∩ (M x).1)
        rw [Finset.set_biUnion_insert, Set.inter_union_distrib_left, Set.union_comm]
      have ha : (part s).1 ⊆ (part (insert x s)).1 := hU ▸ Set.subset_union_left
      have hbs : B.1 ⊆ (part (insert x s)).1 := hU ▸ Set.subset_union_right
      have huniq := hglue (part s) B (part (insert x s)) I hU rfl ha hbs
        Set.inter_subset_left Set.inter_subset_right 0 0 (by rw [map_zero, map_zero])
      refine huniq.unique ⟨?_, ?_⟩ ⟨map_zero _, map_zero _⟩
      · rw [resH_resH]
        exact ih
      · rw [resH_resH]
        have hBM : B.1 ⊆ (M x).1 := Set.inter_subset_right
        have hBK : B.1 ⊆ K.1 := Set.inter_subset_left
        have e1 := resH_resH C i L K B hKL hBK b
        rw [hb] at e1
        have e2 := resH_resH C i L (M x) B (g x) hBM b
        rw [hM x, map_zero] at e2
        exact e1.trans e2.symm
  have hK : K.1 ⊆ (part t).1 := by
    intro y hy
    refine ⟨hy, ?_⟩
    have := ht hy
    simp only [Set.mem_iUnion] at this ⊢
    obtain ⟨x, hx, hyx⟩ := this
    exact ⟨x, hx, interior_subset hyx⟩
  have e : part t = K := Subtype.ext (Set.Subset.antisymm Set.inter_subset_left hK)
  have hres := congrArg (resH C i (part t) K hK) (step t)
  rwa [resH_resH, resH_self, map_zero] at hres

/-- A pure complex has no cohomology in negative degrees. -/
theorem ex_neg [T2Space X] [LocallyCompactSpace X] (C : KComplex R X) (h : pureK C) (K : KSet X)
    (i : ℤ) (hi : i < 0) : Ex (C.obj K) i := by
  have := ((ImplicitAtlas.Full.XP.purity_proved (R := R) (X := X)).1 C h).1 K i hi
  exact ex_of_subsingleton (h := this) i

/-! ## The vertex inclusions of an edge are homotopic -/

section Edge

variable {S : Type} [PartialOrder S] [Fintype S] (D : Diagram R S)

/-- The chain `a < b`. -/
def edgeFlag {a b : S} (h : a < b) : BarFlag S 1 :=
  OrderEmbedding.ofStrictMono ![a, b] (fun i j hij => by
    have hi : i = 0 := by
      apply Fin.ext
      have h1 := i.isLt
      have h2 := j.isLt
      have h3 : i.val < j.val := hij
      simp only [Fin.val_zero]
      omega
    have hj : j = 1 := by
      apply Fin.ext
      have h2 := j.isLt
      have h3 : i.val < j.val := hij
      simp only [Fin.val_one]
      omega
    subst hi hj
    exact h)

omit [Fintype S] in
theorem edgeFace_zero {a b : S} (h : a < b) : flagFace (edgeFlag h) 0 = vertexFlag b :=
  DFunLike.ext _ _ fun k => by
    have hk : k = 0 := Fin.ext (by
      have := k.isLt
      simp only [Fin.val_zero]
      omega)
    subst hk
    rfl

omit [Fintype S] in
theorem edgeFace_one {a b : S} (h : a < b) : flagFace (edgeFlag h) 1 = vertexFlag a :=
  DFunLike.ext _ _ fun k => by
    have hk : k = 0 := Fin.ext (by
      have := k.isLt
      simp only [Fin.val_zero]
      omega)
    subst hk
    rfl

theorem vertexIncl_app_zero (s : S) (a : (D.obj s s le_rfl).X 0) :
    (vertexIncl D s).f 0 a = flagSumIn D 0 0 (flagIn D 0 0 (vertexFlag s) a) := rfl

theorem castD (C : ComplexOf R) {k n m : ℤ} (h : n = m) (y : C.X k) {Z : C.X n}
    (hy : C.d k m y = castX C h Z) : C.d k n y = Z := by
  subst h
  simpa [castX] using hy

theorem castX_refl (C : ComplexOf R) {a : ℤ} (h : a = a) (x : C.X a) : castX C h x = x := by
  simp [castX]

theorem cast_column_sub {p : ℕ} {m n : ℤ} (h : m = n) (u v : flagColumn D p m) :
    cast (congrArg (flagColumn D p) h) (u - v) =
      cast (congrArg (flagColumn D p) h) u - cast (congrArg (flagColumn D p) h) v := by
  subst h
  rfl

theorem cast_flagIn {p : ℕ} {m n : ℤ} (h : m = n) (σ : BarFlag S p) (v : (flagValue D σ).X m) :
    cast (congrArg (flagColumn D p) h) (flagIn D p m σ v) =
      flagIn D p n σ (castX (flagValue D σ) h v) := by
  subst h
  rw [castX_refl]
  rfl

theorem edge_cast (a b : S) (h : a < b) (w : (flagValue D (edgeFlag h)).X 0)
    (n m : ℤ) (h0 : (0 : ℤ) = n) (e : n = m + ((0 : ℕ) : ℤ)) (hm : (0 : ℤ) = m) :
    flagSumIn D 0 m (cast (congrArg (flagColumn D 0) e)
      (flagIn D 0 n (vertexFlag b)
          ((D.map h.le le_rfl h.le le_rfl).f n (castX (D.obj a b h.le) h0 w)) -
        flagIn D 0 n (vertexFlag a)
          ((D.map h.le le_rfl le_rfl h.le).f n (castX (D.obj a b h.le) h0 w)))) =
      castX (totalDiagram D) hm
        ((vertexIncl D b).f 0 ((D.map h.le le_rfl h.le le_rfl).f 0 w) -
          (vertexIncl D a).f 0 ((D.map h.le le_rfl le_rfl h.le).f 0 w)) := by
  subst h0
  subst hm
  rw [castX_refl (totalDiagram D), cast_column_sub D e, cast_flagIn D e, cast_flagIn D e, map_sub]
  have q : castX (D.obj a b h.le) (rfl : (0 : ℤ) = 0) w = w := castX_refl _ _ _
  rw [q]
  rfl

theorem edge_boundary (a b : S) (h : a < b) (w : (D.obj a b h.le).X 0)
    (hw : (D.obj a b h.le).d 0 1 w = 0) :
    ∃ y : (totalDiagram D).X (-1), (totalDiagram D).d (-1) 0 y =
      (vertexIncl D b).f 0 ((D.map h.le le_rfl h.le le_rfl).f 0 w) -
      (vertexIncl D a).f 0 ((D.map h.le le_rfl le_rfl h.le).f 0 w) := by
  let σ : BarFlag S 1 := edgeFlag h
  have h0 : (0 : ℤ) = -1 + ((0 + 1 : ℕ) : ℤ) := by norm_num
  have hm : (0 : ℤ) = -1 + 1 := by norm_num
  let x0 : (flagValue D σ).X 0 := w
  let x : (flagValue D σ).X (-1 + ((0 + 1 : ℕ) : ℤ)) := castX (flagValue D σ) h0 x0
  refine ⟨flagSumIn D 1 (-1) (flagIn D 1 _ σ x), ?_⟩
  have hd : (flagValue D σ).d (-1 + ((0 + 1 : ℕ) : ℤ)) (-1 + 1 + ((0 + 1 : ℕ) : ℤ)) x = 0 := by
    have hw0 : (flagValue D σ).d 0 1 x0 = 0 := hw
    have q := castX_d (flagValue D σ) h0
      (show (1 : ℤ) = -1 + 1 + ((0 + 1 : ℕ) : ℤ) by norm_num) x0
    rw [hw0, map_zero] at q
    exact q
  have h1 := totalDiagram_succ D (-1) 0 σ x
  rw [hd, map_zero, map_zero, smul_zero, add_zero] at h1
  have hz : ∀ (n : ℤ) (z : (flagValue D σ).X n),
      flagHorizontal D 0 n (flagIn D 1 n σ z) =
        flagIn D 0 n (vertexFlag b) ((D.map h.le le_rfl h.le le_rfl).f n z) -
        flagIn D 0 n (vertexFlag a) ((D.map h.le le_rfl le_rfl h.le).f n z) := by
    intro n z
    rw [flagHorizontal_in, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul]
    rw [sub_eq_add_neg]
    have e0 : flagIn D 0 n (flagFace σ 0) ((flagFaceMap D σ 0).f n z) =
        flagIn D 0 n (vertexFlag b) ((D.map h.le le_rfl h.le le_rfl).f n z) :=
      flagIn_map_congr D 0 n (edgeFace_zero h) h.le _ _ h.le le_rfl z
    have e1 : flagIn D 0 n (flagFace σ 1) ((flagFaceMap D σ 1).f n z) =
        flagIn D 0 n (vertexFlag a) ((D.map h.le le_rfl le_rfl h.le).f n z) :=
      flagIn_map_congr D 0 n (edgeFace_one h) h.le _ _ le_rfl h.le z
    rw [e0, e1]
  refine castD (totalDiagram D) hm _ (h1.trans ?_)
  rw [hz]
  exact edge_cast D a b h x0 _ _ h0
    (show (-1 + ((0 + 1 : ℕ) : ℤ)) = -1 + 1 + ((0 : ℕ) : ℤ) by norm_num) hm

theorem vertex_edge (a b : S) (h : a < b) (c : (D.obj a b h.le).homology 0) :
    HomologicalComplex.homologyMap (vertexIncl D b) 0
        (HomologicalComplex.homologyMap (D.map h.le le_rfl h.le le_rfl) 0 c) =
      HomologicalComplex.homologyMap (vertexIncl D a) 0
        (HomologicalComplex.homologyMap (D.map h.le le_rfl le_rfl h.le) 0 c) := by
  obtain ⟨z, rfl⟩ := homologyπ_surjective 0 c
  rw [map_homologyπ, map_homologyπ, map_homologyπ, map_homologyπ, ← sub_eq_zero, ← map_sub,
    homologyπ_eq_zero_iff]
  obtain ⟨y, hy⟩ := edge_boundary D a b h ((D.obj a b h.le).iCycles 0 z) (d_iCycles_apply _ _ _)
  refine ⟨y, hy.trans ?_⟩
  rw [map_sub, iCycles_map, iCycles_map, iCycles_map, iCycles_map]

end Edge

/-! ## Gluing pieces -/

variable {ι : Type} [DecidableEq ι] [Fintype ι] (U : Finset ι → Set X) (hU : gluingCover U)
  (G : OpenModule R X)

/-- The inclusion of a gluing piece into the sheaf. -/
def pieceIncl (I J : Finset ι) : (gluingPiece G U I J).Hom G where
  app O := ModuleCat.ofHom (vanishingSubmodule G (U I ∩ U J) O.unop).subtype
  naturality O V i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    rfl

omit [Fintype ι] in
theorem pieceMap_incl {I J I' J' : Finset ι} (h : I ⊆ I') (h' : I' ⊆ J') (h'' : J' ⊆ J) :
    gluingPieceMap G U hU h h' h'' ≫ pieceIncl U G I' J' = pieceIncl U G I J := by
  apply NatTrans.ext
  funext O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  rfl

theorem stalk_pieceIncl (I J : Finset ι) (S : Set X) (V : Opens X) (h : S ⊆ V.1)
    (b : (gluingPiece G U I J).obj V) :
    aroundStalkMap (pieceIncl U G I J) S
        (colimit.ι (openAroundDiagram (gluingPiece G U I J) S) (op ⟨V, h⟩) b) =
      colimit.ι (openAroundDiagram G S) (op ⟨V, h⟩) ((pieceIncl U G I J).app (op V) b) :=
  congrArg (fun f => f b) (aroundStalkMap_ι (pieceIncl U G I J) S (op ⟨V, h⟩))

theorem pieceIncl_bijective (I J : Finset ι) (hI : IsOpen (U I)) (hJ : IsOpen (U J)) (S : Set X)
    (hS : S ⊆ U I ∩ U J) : Function.Bijective (aroundStalkMap (pieceIncl U G I J) S) := by
  constructor
  · intro a a' haa
    rw [← sub_eq_zero]
    have h0 : aroundStalkMap (pieceIncl U G I J) S (a - a') = 0 := by
      rw [map_sub, haa, sub_self]
    generalize a - a' = c at h0 ⊢
    obtain ⟨V, hV, b, rfl⟩ := Impl.AroundKernel.exists_rep (gluingPiece G U I J) S c
    rw [stalk_pieceIncl] at h0
    obtain ⟨W, hW, hWV, hz⟩ := (Impl.AroundKernel.around_eq_zero_iff G S V hV _).1 h0
    exact (Impl.AroundKernel.around_eq_zero_iff (gluingPiece G U I J) S V hV b).2
      ⟨W, hW, hWV, Subtype.ext hz⟩
  · intro t
    obtain ⟨V, hV, b, rfl⟩ := Impl.AroundKernel.exists_rep G S t
    let W : Opens X := V ⊓ ⟨U I ∩ U J, hI.inter hJ⟩
    have hW : S ⊆ W.1 := Set.subset_inter hV hS
    have hWV : W ≤ V := inf_le_left
    have hm : G.res V W hWV b ∈ vanishingSubmodule G (U I ∩ U J) W :=
      fun y hy hn => absurd hy.2 hn
    refine ⟨colimit.ι (openAroundDiagram (gluingPiece G U I J) S) (op ⟨W, hW⟩) ⟨_, hm⟩, ?_⟩
    rw [stalk_pieceIncl]
    exact ConcreteCategory.congr_hom (colimit.w (openAroundDiagram G S)
      (homOfLE (show (⟨W, hW⟩ : OpenAround S) ≤ ⟨V, hV⟩ from hWV)).op) b

theorem stalk_piece_zero (I J : Finset ι) (x : X) (hx : x ∉ U I ∩ U J)
    (a : (alphaToCompact (gluingPiece G U I J)).obj (ptK x)) : a = 0 := by
  obtain ⟨V, hV, b, rfl⟩ := Impl.AroundKernel.exists_rep (gluingPiece G U I J) {x} a
  exact gluingPiece_openGerm_eq_zero G U I J x (hV (Set.mem_singleton x)) hx b

theorem alpha_res_ι (K L : KSet X) (h : L.1 ⊆ K.1) (V : Opens X) (hV : K.1 ⊆ V.1)
    (t : G.obj V) :
    (alphaToCompact G).res K L h (colimit.ι (openAroundDiagram G K.1) (op ⟨V, hV⟩) t) =
      colimit.ι (openAroundDiagram G L.1) (op ⟨V, h.trans hV⟩) t :=
  congrArg (fun f => f t) (aroundRes_ι G h (op ⟨V, hV⟩))

theorem alpha_res_res (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1)
    (s : (alphaToCompact G).obj K) :
    (alphaToCompact G).res L M g ((alphaToCompact G).res K L h s) =
      (alphaToCompact G).res K M (g.trans h) s :=
  ConcreteCategory.congr_hom ((alphaToCompact G).res_comp K L M h g) s

/-- Sections of a sheaf near a compact set are determined by their germs. -/
theorem alpha_eq_zero (hG : OpenSheafCondition G) (K : KSet X) (s : (alphaToCompact G).obj K)
    (h : ∀ (x : X) (hx : x ∈ K.1),
      (alphaToCompact G).res K (ptK x) (Set.singleton_subset_iff.2 hx) s = 0) : s = 0 := by
  obtain ⟨V, hV, t, rfl⟩ := Impl.AroundKernel.exists_rep G K.1 s
  have loc : ∀ x : K.1, ∃ (W : Opens X) (_ : x.1 ∈ W) (hW : W ≤ V), G.res V W hW t = 0 := by
    intro x
    have h0 := h x.1 x.2
    rw [alpha_res_ι] at h0
    obtain ⟨W, hW, hWV, hz⟩ := (Impl.AroundKernel.around_eq_zero_iff G _ V _ t).1 h0
    exact ⟨W, Set.singleton_subset_iff.1 hW, hWV, hz⟩
  choose W hxW hWV hz using loc
  have hsup : (⨆ x, W x) ≤ V := iSup_le hWV
  refine (Impl.AroundKernel.around_eq_zero_iff G K.1 V hV t).2
    ⟨⨆ x, W x, fun y hy => Opens.mem_iSup.2 ⟨⟨y, hy⟩, hxW _⟩, hsup, ?_⟩
  obtain ⟨z, -, hu⟩ := hG K.1 W (fun _ => 0) (fun a b => by rw [map_zero, map_zero])
  refine (hu _ fun a => ?_).trans (hu 0 fun a => map_zero _).symm
  rw [← hz a]
  exact ConcreteCategory.congr_hom (G.res_comp V (⨆ x, W x) (W a) hsup (le_iSup W a)) t

/-! ## The diagram at a point -/

variable (F : KDiagram R X (Finset ι)) (e : GluingIsos G U hU F)

/-- The comparison of a gluing piece with the degree zero homology of an interval. -/
def eK (a b : Finset ι) (h : a ≤ b) (K : KSet X) :
    (alphaToCompact (gluingPiece G U a b)).obj K →ₗ[R] ((F.obj a b h).obj K).homology 0 :=
  ((e.iso a b h).hom.app (op K)).hom

theorem eK_bijective (a b : Finset ι) (h : a ≤ b) (K : KSet X) :
    Function.Bijective (eK U hU G F e a b h K) :=
  (((e.iso a b h).app (op K)).toLinearEquiv).bijective

theorem eK_res (a b : Finset ι) (h : a ≤ b) (K L : KSet X) (g : L.1 ⊆ K.1)
    (s : (alphaToCompact (gluingPiece G U a b)).obj K) :
    resH (F.obj a b h) 0 K L g (eK U hU G F e a b h K s) =
      eK U hU G F e a b h L ((alphaToCompact (gluingPiece G U a b)).res K L g s) :=
  (congrArg (fun f => f s) ((e.iso a b h).hom.naturality
    (homOfLE (show L ≤ K from g)).op)).symm

theorem eK_compat {a b c d : Finset ι} (h : a ⊆ c) (h' : c ⊆ d) (h'' : d ⊆ b) (K : KSet X)
    (s : (alphaToCompact (gluingPiece G U a b)).obj K) :
    eK U hU G F e c d h' K (aroundStalkMap (gluingPieceMap G U hU h h' h'') K.1 s) =
      HomologicalComplex.homologyMap ((F.map (a := a) (b := b) (c := c) (d := d)
          (Finset.Subset.trans h (Finset.Subset.trans h' h'')) h' h h'').app K) 0
        (eK U hU G F e a b (Finset.Subset.trans h (Finset.Subset.trans h' h'')) K s) :=
  congrArg (fun f => f s) (NatTrans.congr_app (e.compat h h' h'') (op K))

include hU e in
theorem map_bijective_at {a b c d : Finset ι} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b)
    (x : X) (ha : x ∈ U a) (hb : x ∈ U b) (hc : x ∈ U c) (hd : x ∈ U d) :
    Function.Bijective (HomologicalComplex.homologyMap ((F.map h i l r).app (ptK x)) 0) := by
  have hab := pieceIncl_bijective U G a b (hU.isOpen a) (hU.isOpen b) {x}
    (Set.singleton_subset_iff.2 ⟨ha, hb⟩)
  have hcd := pieceIncl_bijective U G c d (hU.isOpen c) (hU.isOpen d) {x}
    (Set.singleton_subset_iff.2 ⟨hc, hd⟩)
  have hfac : aroundStalkMap (pieceIncl U G a b) {x} =
      aroundStalkMap (gluingPieceMap G U hU l i r) {x} ≫
        aroundStalkMap (pieceIncl U G c d) {x} := by
    rw [← aroundStalkMap_comp, pieceMap_incl U hU G l i r]
  rw [hfac] at hab
  have hm : Function.Bijective (aroundStalkMap (gluingPieceMap G U hU l i r) {x}) := by
    refine ⟨fun s t q => hab.1 ?_, fun t => ?_⟩
    · exact congrArg (aroundStalkMap (pieceIncl U G c d) {x}) q
    · obtain ⟨s, hs⟩ := hab.2 (aroundStalkMap (pieceIncl U G c d) {x} t)
      exact ⟨s, hcd.1 hs⟩
  have hcomp : Function.Bijective
      ((HomologicalComplex.homologyMap ((F.map h i l r).app (ptK x)) 0).hom ∘
        eK U hU G F e a b h (ptK x)) := by
    have q : (HomologicalComplex.homologyMap ((F.map h i l r).app (ptK x)) 0).hom ∘
          eK U hU G F e a b h (ptK x) =
        eK U hU G F e c d i (ptK x) ∘ aroundStalkMap (gluingPieceMap G U hU l i r) {x} :=
      funext fun s => (eK_compat U hU G F e l i r (ptK x) s).symm
    rw [q]
    exact (eK_bijective U hU G F e c d i (ptK x)).comp hm
  exact (Function.Bijective.of_comp_iff _ (eK_bijective U hU G F e a b h (ptK x))).1 hcomp

include hU e in
theorem local_at (x : X) :
    Local (diagramAt F (ptK x)) {I : Finset ι | x ∈ U I} where
  convex a b c hab hbc ha hc := hU.inter_subset hab hbc ⟨ha, hc⟩
  top := by
    rintro ⟨I, hI⟩
    set s := Finset.univ.filter fun J : Finset ι => x ∈ U J with hs
    have hne : s.Nonempty := ⟨I, by simpa [hs] using hI⟩
    refine ⟨s.sup' hne id, ?_, fun a ha => ?_⟩
    · show x ∈ U (s.sup' hne id)
      refine Finset.sup'_induction hne id (p := fun J => x ∈ U J)
        (fun a ha b hb => hU.inter_subset_union a b ⟨ha, hb⟩) fun J hJ => ?_
      simpa [hs] using hJ
    · exact Finset.le_sup' id (by simpa [hs] using ha)
  zero a b h hn z hz := by
    have hx : x ∉ U a ∩ U b := fun hx => hn hx
    have hsub : Subsingleton ↥(((F.obj a b h).obj (ptK x)).homology 0) := by
      refine ⟨fun p q => ?_⟩
      have zero : ∀ p : ((F.obj a b h).obj (ptK x)).homology 0, p = 0 := fun p => by
        obtain ⟨s, rfl⟩ := (eK_bijective U hU G F e a b h (ptK x)).2 p
        rw [stalk_piece_zero U G a b x hx s, map_zero]
      rw [zero p, zero q]
    exact ex_get (ex_of_subsingleton (h := hsub) 0) (-1) 1 (by norm_num) (by norm_num) z hz
  surj a b c d h i l r ha hb hc hd w hw := by
    refine surj_of_bijective ((F.map h i l r).app (ptK x)) 0 ?_ w hw
    exact map_bijective_at U hU G F e h i l r x ha hb hc hd
  inj a b c d h i l r ha hb hc hd u hu hv := by
    refine inj_of_bijective ((F.map h i l r).app (ptK x)) 0 ?_ u hu hv
    exact map_bijective_at U hU G F e h i l r x ha hb hc hd

/-! ## The vertex inclusion -/

/-- The degree zero homology of the vertex inclusion. -/
def vert (I : Finset ι) (K : KSet X) :
    ((F.obj I I le_rfl).obj K).homology 0 →ₗ[R] ((totalKDiagram F).obj K).homology 0 :=
  (HomologicalComplex.homologyMap ((vertexInclK F I).app K) 0).hom

theorem vert_res (I : Finset ι) (K L : KSet X) (g : L.1 ⊆ K.1)
    (c : ((F.obj I I le_rfl).obj K).homology 0) :
    resH (totalKDiagram F) 0 K L g (vert F I K c) =
      vert F I L (resH (F.obj I I le_rfl) 0 K L g c) :=
  (congrArg (fun f => f c) ((homologyModuleMap (vertexInclK F I) 0).naturality
    (homOfLE (show L ≤ K from g)).op)).symm

include hU e in
theorem total_pure [T2Space X] [LocallyCompactSpace X] (hhom : homKDiagram F)
    (hpure : pureKDiagram F) : pureK (totalKDiagram F) := by
  have htot : homK (totalKDiagram F) := by
    obtain ⟨n, P, hP⟩ :=
      ImplicitAtlas.Impl.Full.HA.HocolimSupport.bar_flag_filtration R X (Finset ι) F
    obtain ⟨_, _, hExt⟩ := ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)
    refine hExt P fun j => ?_
    obtain ⟨p, σ, hg⟩ := hP j
    rw [hg]
    exact ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R X _ (p : ℤ) (hhom _ _ _)
  refine ⟨htot, fun x i hi => ?_, fun x => ?_⟩
  · have h : Ex (totalDiagram (diagramAt F (ptK x))) i :=
      stalk_acyclic (diagramAt F (ptK x)) (local_at U hU G F e x)
        (fun a b h j hj => ex_of_subsingleton (h := (hpure a b h).2.1 x j hj) j) i hi
    exact subsingleton_of_ex i h
  · have hlow := fun p : {p : Finset ι × Finset ι // p.1 ≤ p.2} =>
      (hpure p.1.1 p.1.2 p.2).2.2 x
    choose V N hV hx hN using hlow
    have hne : (Finset.univ : Finset {p : Finset ι × Finset ι // p.1 ≤ p.2}).Nonempty :=
      ⟨⟨(∅, ∅), le_rfl⟩, Finset.mem_univ _⟩
    refine ⟨⋂ p, V p, Finset.univ.inf' hne N - Fintype.card (Finset ι),
      isOpen_iInter_of_finite hV, Set.mem_iInter.2 hx, fun K hK i hi => ?_⟩
    refine subsingleton_of_ex i (total_ex (diagramAt F K) i fun p hp σ => ?_)
    let P : {p : Finset ι × Finset ι // p.1 ≤ p.2} :=
      ⟨(σ 0, σ (Fin.last p)), σ.monotone (Fin.zero_le _)⟩
    have hP : Finset.univ.inf' hne N ≤ N P := Finset.inf'_le _ (Finset.mem_univ _)
    exact ex_of_subsingleton
      (h := hN P K (hK.trans (Set.iInter_subset _ _)) (i + (p : ℤ)) (by omega)) _

include hU e in
theorem vertex_bijective [T2Space X] [LocallyCompactSpace X] (hhom : homKDiagram F)
    (hpure : pureKDiagram F) (I : Finset ι) (K : KSet X) (hK : K.1 ⊆ U I) :
    Function.Bijective (HomologicalComplex.homologyMap ((vertexInclK F I).app K) 0) := by
  have hV : pureK (F.obj I I le_rfl) := hpure I I le_rfl
  have htot : pureK (totalKDiagram F) := total_pure U hU G F e hhom hpure
  set u := vertexInclK F I with hu
  have hloc := local_at U hU G F e
  have hne : ∀ (x : X) (a b : Finset ι) (h : a ≤ b) (i : ℤ), i ≠ 0 →
      Ex ((diagramAt F (ptK x)).obj a b h) i :=
    fun x a b h i hi => ex_of_subsingleton (h := (hpure a b h).2.1 x i hi) i
  have hinj : ∀ (x : X) (a : ((F.obj I I le_rfl).obj (ptK x)).X 0),
      ((F.obj I I le_rfl).obj (ptK x)).d 0 1 a = 0 →
      (∃ b : ((totalKDiagram F).obj (ptK x)).X (-1),
        ((totalKDiagram F).obj (ptK x)).d (-1) 0 b = (u.app (ptK x)).f 0 a) →
      ∃ a' : ((F.obj I I le_rfl).obj (ptK x)).X (-1),
        ((F.obj I I le_rfl).obj (ptK x)).d (-1) 0 a' = a := by
    intro x a ha ⟨b, hb⟩
    by_cases hx : x ∈ U I
    · refine stalk_inj (diagramAt F (ptK x)) (hloc x) (hne x) (vertexFlag I) hx a ha b ?_
      have hb' : flagD (diagramAt F (ptK x)) (-2 + 1) b = (u.app (ptK x)).f 0 a := by
        have e' := totalDiagram_d (diagramAt F (ptK x)) (-2 + 1)
        exact (congrArg (fun f => f b) e').symm.trans hb
      exact hb'
    · exact (hloc x).zero I I le_rfl (fun h => hx h.1) a ha
  have hsurj : ∀ x ∈ U I, ∀ z : ((totalKDiagram F).obj (ptK x)).X 0,
      ((totalKDiagram F).obj (ptK x)).d 0 1 z = 0 →
      ∃ w : ((F.obj I I le_rfl).obj (ptK x)).X 0,
        ((F.obj I I le_rfl).obj (ptK x)).d 0 1 w = 0 ∧
        ∃ y : ((totalKDiagram F).obj (ptK x)).X (-1),
          z = (u.app (ptK x)).f 0 w + ((totalKDiagram F).obj (ptK x)).d (-1) 0 y := by
    intro x hx z hz
    have hz' : flagD (diagramAt F (ptK x)) (-1 + 1) z = 0 := by
      have e' := totalDiagram_d (diagramAt F (ptK x)) (-1 + 1)
      exact (congrArg (fun f => f z) e').symm.trans hz
    obtain ⟨w, hw, s, hs⟩ :=
      stalk_surj (diagramAt F (ptK x)) (hloc x) (hne x) (vertexFlag I) hx z hz'
    refine ⟨w, hw, s, hs.trans ?_⟩
    have e' := totalDiagram_d (diagramAt F (ptK x)) (-1)
    exact congrArg _ (congrArg (fun f => f s) e').symm
  have hC : pureK (kCone u) := by
    refine ⟨(ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)).2.1 u hV.1 htot.1,
      fun x i hi => ?_, fun x => ?_⟩
    · have hex : Ex ((kCone u).obj (ptK x)) i := by
        obtain ⟨q, rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i - 1, by ring⟩
        refine cone_ex (u.app (ptK x)) q (fun a ha hb => ?_)
          (ex_of_subsingleton (h := htot.2.1 x _ hi) _)
        by_cases h : q + 1 + 1 = 0
        · obtain rfl : q = -2 := by omega
          obtain ⟨b, hb⟩ := hb
          refine hinj x a ha ⟨-b, ?_⟩
          rw [map_neg]
          exact (eq_neg_of_add_eq_zero_left hb).symm
        · exact ex_get (ex_of_subsingleton (h := hV.2.1 x _ h) _) _ _ rfl rfl a ha
      exact subsingleton_of_ex i hex
    · refine ⟨Set.univ, -2, isOpen_univ, trivial, fun L _ i hi => ?_⟩
      have hex : Ex ((kCone u).obj L) i := by
        obtain ⟨q, rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i - 1, by ring⟩
        refine cone_ex (u.app L) q (fun a ha _ => ?_) (ex_neg _ htot L _ (by omega))
        exact ex_get (ex_neg _ hV L _ (by omega)) _ _ rfl rfl a ha
      exact subsingleton_of_ex i hex
  obtain ⟨hlow, hsheaf⟩ :=
    (ImplicitAtlas.Full.XP.purity_proved (R := R) (X := X)).1 (kCone u) hC
  have hzeroH : Subsingleton ↥(((kCone u).obj K).homology 0) := by
    have zero : ∀ c : ((kCone u).obj K).homology 0, c = 0 := fun c =>
      eq_zero_of_germs (kCone u) 0 hsheaf K c fun x hx => by
        have hex : Ex ((kCone u).obj (ptK x)) 0 :=
          cone_ex_zero (u.app (ptK x)) (-1) 0 1 (by norm_num) (by norm_num)
            (ex_of_subsingleton (h := hV.2.1 x 1 one_ne_zero) 1) (hsurj x (hK hx))
        haveI := subsingleton_of_ex 0 hex
        exact Subsingleton.elim _ _
    exact ⟨fun a b => (zero a).trans (zero b).symm⟩
  refine bijective_homologyMap_of (u.app K) 0 (fun a ha hb => ?_) (fun z hz => ?_)
  · have : Subsingleton ↥(((kCone u).obj K).homology (-1)) := hlow K (-1) (by omega)
    exact cone_inj (u.app K) (-2) (-1) 0 1 (by norm_num) (by norm_num) (by norm_num)
      (ex_of_subsingleton (C := (kCone u).obj K) (-1)) a ha hb
  · exact cone_surj (u.app K) (-1) 0 1 (by norm_num) (by norm_num)
      (ex_of_subsingleton (h := hzeroH) 0) z hz

/-! ## The counit over compact subsets of a gluing set -/

theorem incl_res (I J : Finset ι) (K L : KSet X) (g : L.1 ⊆ K.1)
    (t : (alphaToCompact (gluingPiece G U I J)).obj K) :
    (alphaToCompact G).res K L g (aroundStalkMap (pieceIncl U G I J) K.1 t) =
      aroundStalkMap (pieceIncl U G I J) L.1
        ((alphaToCompact (gluingPiece G U I J)).res K L g t) :=
  (congrArg (fun f => f t) ((alphaToCompactMap (pieceIncl U G I J)).naturality
    (homOfLE (show L ≤ K from g)).op)).symm

/-- Over a compact subset of `U_I`, sections near it of the sheaf and of the gluing piece
agree. -/
def counitE (I : Finset ι) (K : KSet X) (hK : K.1 ⊆ U I) :
    (alphaToCompact (gluingPiece G U I I)).obj K ≃ₗ[R] (alphaToCompact G).obj K :=
  LinearEquiv.ofBijective (aroundStalkMap (pieceIncl U G I I) K.1).hom
    (pieceIncl_bijective U G I I (hU.isOpen I) (hU.isOpen I) K.1 (Set.subset_inter hK hK))

theorem counitE_apply (I : Finset ι) (K : KSet X) (hK : K.1 ⊆ U I)
    (t : (alphaToCompact (gluingPiece G U I I)).obj K) :
    counitE U hU G I K hK t = aroundStalkMap (pieceIncl U G I I) K.1 t := rfl

/-- The comparison map over a compact subset of `U_I`. -/
def psi (I : Finset ι) (K : KSet X) (hK : K.1 ⊆ U I) :
    (alphaToCompact G).obj K →ₗ[R] ((totalKDiagram F).obj K).homology 0 :=
  (vert F I K).comp ((eK U hU G F e I I le_rfl K).comp (counitE U hU G I K hK).symm.toLinearMap)

theorem psi_counit (I : Finset ι) (K : KSet X) (hK : K.1 ⊆ U I)
    (t : (alphaToCompact (gluingPiece G U I I)).obj K) :
    psi U hU G F e I K hK (aroundStalkMap (pieceIncl U G I I) K.1 t) =
      vert F I K (eK U hU G F e I I le_rfl K t) := by
  have q : (counitE U hU G I K hK).symm (aroundStalkMap (pieceIncl U G I I) K.1 t) = t :=
    (counitE U hU G I K hK).symm_apply_apply t
  show vert F I K (eK U hU G F e I I le_rfl K
    ((counitE U hU G I K hK).symm (aroundStalkMap (pieceIncl U G I I) K.1 t))) = _
  rw [q]

theorem psi_res (I : Finset ι) (K L : KSet X) (g : L.1 ⊆ K.1) (hK : K.1 ⊆ U I)
    (s : (alphaToCompact G).obj K) :
    resH (totalKDiagram F) 0 K L g (psi U hU G F e I K hK s) =
      psi U hU G F e I L (g.trans hK) ((alphaToCompact G).res K L g s) := by
  obtain ⟨t, rfl⟩ := (counitE U hU G I K hK).surjective s
  rw [counitE_apply, psi_counit, incl_res, psi_counit, vert_res, eK_res]

theorem psi_mono (I M : Finset ι) (hIM : I ≤ M) (x : X) (hI : ({x} : Set X) ⊆ U I)
    (hM : ({x} : Set X) ⊆ U M) (s : (alphaToCompact G).obj (ptK x)) :
    psi U hU G F e I (ptK x) hI s = psi U hU G F e M (ptK x) hM s := by
  rcases eq_or_lt_of_le hIM with rfl | hlt
  · rfl
  obtain ⟨w, hw⟩ := (pieceIncl_bijective U G I M (hU.isOpen I) (hU.isOpen M) {x}
    (Set.subset_inter hI hM)).2 s
  let tI := aroundStalkMap (gluingPieceMap G U hU (le_refl I) (le_refl I) hIM) {x} w
  let tM := aroundStalkMap (gluingPieceMap G U hU hIM (le_refl M) (le_refl M)) {x} w
  have hsI : aroundStalkMap (pieceIncl U G I I) {x} tI = s := by
    have q := aroundStalkMap_comp (gluingPieceMap G U hU (le_refl I) (le_refl I) hIM)
      (pieceIncl U G I I) {x}
    rw [pieceMap_incl U hU G (le_refl I) (le_refl I) hIM] at q
    exact (congrArg (fun f => f w) q).symm.trans hw
  have hsM : aroundStalkMap (pieceIncl U G M M) {x} tM = s := by
    have q := aroundStalkMap_comp (gluingPieceMap G U hU hIM (le_refl M) (le_refl M))
      (pieceIncl U G M M) {x}
    rw [pieceMap_incl U hU G hIM (le_refl M) (le_refl M)] at q
    exact (congrArg (fun f => f w) q).symm.trans hw
  have eI : psi U hU G F e I (ptK x) hI s =
      vert F I (ptK x) (eK U hU G F e I I le_rfl (ptK x) tI) := by
    rw [← hsI]
    exact psi_counit U hU G F e I (ptK x) hI tI
  have eM : psi U hU G F e M (ptK x) hM s =
      vert F M (ptK x) (eK U hU G F e M M le_rfl (ptK x) tM) := by
    rw [← hsM]
    exact psi_counit U hU G F e M (ptK x) hM tM
  rw [eI, eM]
  have cI := eK_compat U hU G F e (a := I) (b := M) (c := I) (d := I) (le_refl I) (le_refl I)
    hIM (ptK x) w
  have cM := eK_compat U hU G F e (a := I) (b := M) (c := M) (d := M) hIM (le_refl M)
    (le_refl M) (ptK x) w
  refine (congrArg (vert F I (ptK x)) cI).trans (Eq.trans ?_ (congrArg (vert F M (ptK x)) cM).symm)
  exact (vertex_edge (diagramAt F (ptK x)) I M hlt
    (eK U hU G F e I M hlt.le (ptK x) w)).symm

theorem psi_indep (I J : Finset ι) (x : X) (hI : ({x} : Set X) ⊆ U I)
    (hJ : ({x} : Set X) ⊆ U J) (s : (alphaToCompact G).obj (ptK x)) :
    psi U hU G F e I (ptK x) hI s = psi U hU G F e J (ptK x) hJ s := by
  have hu : ({x} : Set X) ⊆ U (I ∪ J) :=
    (Set.subset_inter hI hJ).trans (hU.inter_subset_union I J)
  exact (psi_mono U hU G F e I (I ∪ J) Finset.subset_union_left x hI hu s).trans
    (psi_mono U hU G F e J (I ∪ J) Finset.subset_union_right x hJ hu s).symm

/-! ## Germs -/

/-- `h` has the germs prescribed by the section `s`. -/
def Germ (K : KSet X) (s : (alphaToCompact G).obj K)
    (h : ((totalKDiagram F).obj K).homology 0) : Prop :=
  ∀ (x : X) (hx : x ∈ K.1) (I : Finset ι) (hI : x ∈ U I),
    resH (totalKDiagram F) 0 K (ptK x) (Set.singleton_subset_iff.2 hx) h =
      psi U hU G F e I (ptK x) (Set.singleton_subset_iff.2 hI)
        ((alphaToCompact G).res K (ptK x) (Set.singleton_subset_iff.2 hx) s)

theorem germ_res {K : KSet X} {s : (alphaToCompact G).obj K}
    {h : ((totalKDiagram F).obj K).homology 0} (H : Germ U hU G F e K s h) (L : KSet X)
    (g : L.1 ⊆ K.1) :
    Germ U hU G F e L ((alphaToCompact G).res K L g s)
      (resH (totalKDiagram F) 0 K L g h) := by
  intro x hx I hI
  rw [resH_resH, alpha_res_res]
  exact H x (g hx) I hI

theorem germ_add {K : KSet X} {s s' : (alphaToCompact G).obj K}
    {h h' : ((totalKDiagram F).obj K).homology 0} (H : Germ U hU G F e K s h)
    (H' : Germ U hU G F e K s' h') : Germ U hU G F e K (s + s') (h + h') := by
  intro x hx I hI
  rw [map_add, map_add, map_add, H x hx I hI, H' x hx I hI]

theorem germ_smul (r : R) {K : KSet X} {s : (alphaToCompact G).obj K}
    {h : ((totalKDiagram F).obj K).homology 0} (H : Germ U hU G F e K s h) :
    Germ U hU G F e K (r • s) (r • h) := by
  intro x hx I hI
  rw [map_smul, map_smul, map_smul, H x hx I hI]

theorem germ_psi (I : Finset ι) (K : KSet X) (hK : K.1 ⊆ U I) (s : (alphaToCompact G).obj K) :
    Germ U hU G F e K s (psi U hU G F e I K hK s) := by
  intro x hx J hJ
  rw [psi_res]
  exact psi_indep U hU G F e I J x _ _ _

theorem germ_counit (I : Finset ι) (K : KSet X)
    (t : (alphaToCompact (gluingPiece G U I I)).obj K) :
    Germ U hU G F e K (aroundStalkMap (pieceIncl U G I I) K.1 t)
      (vert F I K (eK U hU G F e I I le_rfl K t)) := by
  intro x hx J hJ
  rw [vert_res, eK_res, incl_res]
  by_cases hI : x ∈ U I
  · rw [psi_indep U hU G F e J I x _ (Set.singleton_subset_iff.2 hI)]
    exact (psi_counit U hU G F e I (ptK x) _ _).symm
  · have h0 : (alphaToCompact (gluingPiece G U I I)).res K (ptK x)
        (Set.singleton_subset_iff.2 hx) t = 0 :=
      stalk_piece_zero U G I I x (fun h => hI h.1) _
    rw [h0]
    simp only [map_zero]

/-! ## The global comparison -/

variable (hhom : homKDiagram F) (hpure : pureKDiagram F) [T2Space X] [LocallyCompactSpace X]

include hU e hhom hpure in
theorem total_sheaf : sheafH (totalKDiagram F) 0 :=
  ((ImplicitAtlas.Full.XP.purity_proved (R := R) (X := X)).1 _
    (total_pure U hU G F e hhom hpure)).2

include hhom hpure in
theorem germ_unique {K : KSet X} {s : (alphaToCompact G).obj K}
    {h h' : ((totalKDiagram F).obj K).homology 0} (H : Germ U hU G F e K s h)
    (H' : Germ U hU G F e K s h') : h = h' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_germs (totalKDiagram F) 0 (total_sheaf U hU G F e hhom hpure) K _
    fun x hx => ?_
  obtain ⟨I, hI⟩ := hU.cover x
  rw [map_sub, H x hx I hI, H' x hx I hI, sub_self]

include hU in
/-- A finite cover of a compact set by compact sets, each contained in a gluing set. -/
theorem compact_cover (K : KSet X) :
    ∃ (t : Finset K.1) (M : K.1 → KSet X), (∀ x, ∃ I, (M x).1 ⊆ U I) ∧
      K.1 ⊆ ⋃ x ∈ t, (M x).1 := by
  have key : ∀ x : K.1, ∃ (M : Set X), IsCompact M ∧ x.1 ∈ interior M ∧ ∃ I, M ⊆ U I := by
    intro x
    obtain ⟨I, hI⟩ := hU.cover x.1
    obtain ⟨M, hM, hx, hsub⟩ := exists_compact_subset (hU.isOpen I) hI
    exact ⟨M, hM, hx, I, hsub⟩
  choose M hM hx hsub using key
  obtain ⟨t, ht⟩ := K.2.elim_finite_subcover (fun x => interior (M x))
    (fun _ => isOpen_interior) (fun y hy => Set.mem_iUnion.2 ⟨⟨y, hy⟩, hx _⟩)
  refine ⟨t, fun x => ⟨M x, hM x⟩, hsub, fun y hy => ?_⟩
  have := ht hy
  simp only [Set.mem_iUnion] at this ⊢
  obtain ⟨x, hxt, hyx⟩ := this
  exact ⟨x, hxt, interior_subset hyx⟩

include hhom hpure in
theorem germ_exists (K : KSet X) (s : (alphaToCompact G).obj K) :
    ∃ h, Germ U hU G F e K s h := by
  obtain ⟨t, M, hM, hcov⟩ := compact_cover U hU K
  obtain ⟨-, hglue, -⟩ := total_sheaf U hU G F e hhom hpure
  have hclosed : ∀ s : Finset K.1, IsClosed (⋃ x ∈ s, (M x).1) := fun s =>
    s.finite_toSet.isClosed_biUnion fun x _ => (M x).2.isClosed
  let part : Finset K.1 → KSet X := fun s =>
    ⟨K.1 ∩ ⋃ x ∈ s, (M x).1, K.2.inter_right (hclosed s)⟩
  have partle : ∀ s, (part s).1 ⊆ K.1 := fun s => Set.inter_subset_left
  have step : ∀ s' : Finset K.1, ∃ h, Germ U hU G F e (part s')
      ((alphaToCompact G).res K (part s') (partle s') s) h := by
    intro s'
    induction s' using Finset.induction with
    | empty =>
      refine ⟨0, fun x hx => ?_⟩
      have : x ∈ (∅ : Set X) := by simpa [part] using hx
      exact this.elim
    | insert hx ih =>
      rename_i x s'
      obtain ⟨hA, HA⟩ := ih
      let B : KSet X := ⟨K.1 ∩ (M x).1, K.2.inter_right (M x).2.isClosed⟩
      let N : KSet X := ⟨(part s').1 ∩ B.1, (part s').2.inter_right B.2.isClosed⟩
      have hUn : (part (insert x s')).1 = (part s').1 ∪ B.1 := by
        show K.1 ∩ (⋃ y ∈ insert x s', (M y).1) =
          (K.1 ∩ ⋃ y ∈ s', (M y).1) ∪ (K.1 ∩ (M x).1)
        rw [Finset.set_biUnion_insert, Set.inter_union_distrib_left, Set.union_comm]
      have ha : (part s').1 ⊆ (part (insert x s')).1 := hUn ▸ Set.subset_union_left
      have hb : B.1 ⊆ (part (insert x s')).1 := hUn ▸ Set.subset_union_right
      have hBK : B.1 ⊆ K.1 := Set.inter_subset_left
      obtain ⟨I, hI⟩ := hM x
      have hBI : B.1 ⊆ U I := Set.inter_subset_right.trans hI
      let hB := psi U hU G F e I B hBI ((alphaToCompact G).res K B hBK s)
      have HB : Germ U hU G F e B ((alphaToCompact G).res K B hBK s) hB :=
        germ_psi U hU G F e I B hBI _
      have agree : resH (totalKDiagram F) 0 (part s') N Set.inter_subset_left hA =
          resH (totalKDiagram F) 0 B N Set.inter_subset_right hB := by
        have h1 := germ_res U hU G F e HA N Set.inter_subset_left
        have h2 := germ_res U hU G F e HB N Set.inter_subset_right
        rw [alpha_res_res] at h1 h2
        exact germ_unique U hU G F e hhom hpure h1 h2
      obtain ⟨z, ⟨za, zb⟩, -⟩ := hglue (part s') B (part (insert x s')) N hUn rfl ha hb
        Set.inter_subset_left Set.inter_subset_right hA hB agree
      refine ⟨z, fun y hy J hJ => ?_⟩
      have hy' : y ∈ (part s').1 ∪ B.1 := hUn ▸ hy
      rw [alpha_res_res]
      rcases hy' with hyA | hyB
      · have q := resH_resH (totalKDiagram F) 0 (part (insert x s')) (part s') (ptK y) ha
          (Set.singleton_subset_iff.2 hyA) z
        rw [za] at q
        have q2 := HA y hyA J hJ
        rw [alpha_res_res] at q2
        exact q.symm.trans q2
      · have q := resH_resH (totalKDiagram F) 0 (part (insert x s')) B (ptK y) hb
          (Set.singleton_subset_iff.2 hyB) z
        rw [zb] at q
        have q2 := HB y hyB J hJ
        rw [alpha_res_res] at q2
        exact q.symm.trans q2
  obtain ⟨h, H⟩ := step t
  have hK : K.1 ⊆ (part t).1 := fun y hy => ⟨hy, hcov hy⟩
  have H' := germ_res U hU G F e H K hK
  rw [alpha_res_res] at H'
  have q : (alphaToCompact G).res K K (hK.trans (partle t)) s = s :=
    ConcreteCategory.congr_hom ((alphaToCompact G).res_id K) s
  rw [q] at H'
  exact ⟨_, H'⟩

/-- The global comparison map. -/
def phi (K : KSet X) :
    (alphaToCompact G).obj K →ₗ[R] ((totalKDiagram F).obj K).homology 0 where
  toFun s := Classical.choose (germ_exists U hU G F e hhom hpure K s)
  map_add' s s' := germ_unique U hU G F e hhom hpure
    (Classical.choose_spec (germ_exists U hU G F e hhom hpure K (s + s')))
    (germ_add U hU G F e (Classical.choose_spec (germ_exists U hU G F e hhom hpure K s))
      (Classical.choose_spec (germ_exists U hU G F e hhom hpure K s')))
  map_smul' r s := germ_unique U hU G F e hhom hpure
    (Classical.choose_spec (germ_exists U hU G F e hhom hpure K (r • s)))
    (germ_smul U hU G F e r (Classical.choose_spec (germ_exists U hU G F e hhom hpure K s)))

theorem phi_germ (K : KSet X) (s : (alphaToCompact G).obj K) :
    Germ U hU G F e K s (phi U hU G F e hhom hpure K s) :=
  Classical.choose_spec (germ_exists U hU G F e hhom hpure K s)

theorem phi_eq {K : KSet X} {s : (alphaToCompact G).obj K}
    {h : ((totalKDiagram F).obj K).homology 0} (H : Germ U hU G F e K s h) :
    phi U hU G F e hhom hpure K s = h :=
  germ_unique U hU G F e hhom hpure (phi_germ U hU G F e hhom hpure K s) H

theorem phi_res (K L : KSet X) (g : L.1 ⊆ K.1) (s : (alphaToCompact G).obj K) :
    resH (totalKDiagram F) 0 K L g (phi U hU G F e hhom hpure K s) =
      phi U hU G F e hhom hpure L ((alphaToCompact G).res K L g s) :=
  (phi_eq U hU G F e hhom hpure
    (germ_res U hU G F e (phi_germ U hU G F e hhom hpure K s) L g)).symm

theorem phi_injective (hG : OpenSheafCondition G) (K : KSet X) :
    Function.Injective (phi U hU G F e hhom hpure K) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine alpha_eq_zero G hG K s fun x hx => ?_
  obtain ⟨I, hI⟩ := hU.cover x
  have q := phi_germ U hU G F e hhom hpure K s x hx I hI
  rw [hs, map_zero] at q
  have hxI : ({x} : Set X) ⊆ U I := Set.singleton_subset_iff.2 hI
  have bij : Function.Injective (psi U hU G F e I (ptK x) hxI) :=
    (vertex_bijective U hU G F e hhom hpure I (ptK x) hxI).1.comp
      ((eK_bijective U hU G F e I I le_rfl (ptK x)).1.comp
        (counitE U hU G I (ptK x) hxI).symm.injective)
  exact bij (q.symm.trans (map_zero _).symm)

theorem phi_surjective (hG : OpenSheafCondition G) (K : KSet X) :
    Function.Surjective (phi U hU G F e hhom hpure K) := by
  intro h
  obtain ⟨t, M, hM, hcov⟩ := compact_cover U hU K
  obtain ⟨hempty, hglue, -⟩ := total_sheaf U hU G F e hhom hpure
  have hclosed : ∀ s : Finset K.1, IsClosed (⋃ x ∈ s, (M x).1) := fun s =>
    s.finite_toSet.isClosed_biUnion fun x _ => (M x).2.isClosed
  let part : Finset K.1 → KSet X := fun s =>
    ⟨K.1 ∩ ⋃ x ∈ s, (M x).1, K.2.inter_right (hclosed s)⟩
  have partle : ∀ s, (part s).1 ⊆ K.1 := fun s => Set.inter_subset_left
  have step : ∀ s' : Finset K.1, ∃ s, phi U hU G F e hhom hpure (part s') s =
      resH (totalKDiagram F) 0 K (part s') (partle s') h := by
    intro s'
    induction s' using Finset.induction with
    | empty =>
      have q : part ∅ = ⟨∅, isCompact_empty⟩ := Subtype.ext (by simp [part])
      have : Subsingleton ↥(((totalKDiagram F).obj (part ∅)).homology 0) := by
        rw [q]
        exact hempty
      exact ⟨0, Subsingleton.elim _ _⟩
    | insert hx ih =>
      rename_i x s'
      obtain ⟨sA, hsA⟩ := ih
      let B : KSet X := ⟨K.1 ∩ (M x).1, K.2.inter_right (M x).2.isClosed⟩
      let N : KSet X := ⟨(part s').1 ∩ B.1, (part s').2.inter_right B.2.isClosed⟩
      have hUn : (part (insert x s')).1 = (part s').1 ∪ B.1 := by
        show K.1 ∩ (⋃ y ∈ insert x s', (M y).1) =
          (K.1 ∩ ⋃ y ∈ s', (M y).1) ∪ (K.1 ∩ (M x).1)
        rw [Finset.set_biUnion_insert, Set.inter_union_distrib_left, Set.union_comm]
      have ha : (part s').1 ⊆ (part (insert x s')).1 := hUn ▸ Set.subset_union_left
      have hb : B.1 ⊆ (part (insert x s')).1 := hUn ▸ Set.subset_union_right
      have hBK : B.1 ⊆ K.1 := Set.inter_subset_left
      obtain ⟨I, hI⟩ := hM x
      have hBI : B.1 ⊆ U I := Set.inter_subset_right.trans hI
      obtain ⟨c, hc⟩ := (vertex_bijective U hU G F e hhom hpure I B hBI).2
        (resH (totalKDiagram F) 0 K B hBK h)
      obtain ⟨u, hu⟩ := (eK_bijective U hU G F e I I le_rfl B).2 c
      let sB := aroundStalkMap (pieceIncl U G I I) B.1 u
      have hsB : phi U hU G F e hhom hpure B sB = resH (totalKDiagram F) 0 K B hBK h := by
        refine (phi_eq U hU G F e hhom hpure (germ_psi U hU G F e I B hBI sB)).trans ?_
        rw [psi_counit, hu]
        exact hc
      have agree : (alphaToCompact G).res (part s') N Set.inter_subset_left sA =
          (alphaToCompact G).res B N Set.inter_subset_right sB := by
        apply phi_injective U hU G F e hhom hpure hG N
        rw [← phi_res, ← phi_res, hsA, hsB, resH_resH, resH_resH]
      obtain ⟨z, ⟨za, zb⟩, -⟩ :=
        ImplicitAtlas.Full.XP.SheafImages.compact_shKTwo G hG (part s') B (part (insert x s')) N
          hUn rfl ha hb Set.inter_subset_left Set.inter_subset_right sA sB agree
      refine ⟨z, ?_⟩
      have q1 : resH (totalKDiagram F) 0 (part (insert x s')) (part s') ha
          (phi U hU G F e hhom hpure _ z) =
          resH (totalKDiagram F) 0 K (part s') (partle s') h := by
        rw [phi_res, za, hsA]
      have q2 : resH (totalKDiagram F) 0 (part (insert x s')) B hb
          (phi U hU G F e hhom hpure _ z) = resH (totalKDiagram F) 0 K B hBK h := by
        rw [phi_res, zb, hsB]
      have huniq := hglue (part s') B (part (insert x s')) N hUn rfl ha hb
        Set.inter_subset_left Set.inter_subset_right
        (resH (totalKDiagram F) 0 K (part s') (partle s') h)
        (resH (totalKDiagram F) 0 K B hBK h) (by rw [resH_resH, resH_resH])
      exact huniq.unique ⟨q1, q2⟩ ⟨resH_resH _ _ _ _ _ _ _ _, resH_resH _ _ _ _ _ _ _ _⟩
  obtain ⟨s, hs⟩ := step t
  have hK : K.1 ⊆ (part t).1 := fun y hy => ⟨hy, hcov hy⟩
  refine ⟨(alphaToCompact G).res (part t) K hK s, ?_⟩
  rw [← phi_res, hs, resH_resH, resH_self]

end ImplicitAtlas.Full.HA.PureGluingProof

namespace ImplicitAtlas.Full.HA.PureGluingProof

/-- Lemma A.8.2. -/
theorem pureGluing (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [T2Space X]
    (ι : Type) [DecidableEq ι] [Fintype ι] : PureGluingStatement R X ι := by
  intro U hU G hG F hhom hpure e
  haveI := locallyCompact_of_homK _ (hhom ∅ ∅ le_rfl)
  refine ⟨total_pure U hU G F e hhom hpure, ?_⟩
  let φ : (alphaToCompact G).diagram ⟶ (homologyModuleK (totalKDiagram F) 0).diagram :=
    { app := fun K => ModuleCat.ofHom (phi U hU G F e hhom hpure K.unop)
      naturality := fun K L f => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro s
        exact (phi_res U hU G F e hhom hpure K.unop L.unop (leOfHom f.unop) s).symm }
  have hiso : ∀ K, IsIso (φ.app K) := fun K =>
    (ConcreteCategory.isIso_iff_bijective _).2
      ⟨phi_injective U hU G F e hhom hpure hG K.unop,
        phi_surjective U hU G F e hhom hpure hG K.unop⟩
  refine ⟨φ, ⟨NatIso.isIso_of_isIso_app φ, fun I => ?_⟩, fun ψ hψ => ?_⟩
  · apply NatTrans.ext
    funext K
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro t
    exact phi_eq U hU G F e hhom hpure (germ_counit U hU G F e I K.unop t)
  · apply NatTrans.ext
    funext K
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro s
    refine (phi_eq U hU G F e hhom hpure (s := s) fun x hx J hJ => ?_).symm
    have hxJ : ({x} : Set X) ⊆ U J := Set.singleton_subset_iff.2 hJ
    have nat : resH (totalKDiagram F) 0 K.unop (ptK x) (Set.singleton_subset_iff.2 hx)
          (ψ.app K s) =
        ψ.app (op (ptK x))
          ((alphaToCompact G).res K.unop (ptK x) (Set.singleton_subset_iff.2 hx) s) :=
      (congrArg (fun f => f s) (ψ.naturality (homOfLE
        (show ptK x ≤ K.unop from Set.singleton_subset_iff.2 hx)).op)).symm
    obtain ⟨t, ht⟩ := (counitE U hU G J (ptK x) hxJ).surjective
      ((alphaToCompact G).res K.unop (ptK x) (Set.singleton_subset_iff.2 hx) s)
    rw [counitE_apply] at ht
    have compat : ψ.app (op (ptK x)) (aroundStalkMap (pieceIncl U G J J) {x} t) =
        vert F J (ptK x) (eK U hU G F e J J le_rfl (ptK x) t) :=
      congrArg (fun f => f t) (NatTrans.congr_app (hψ.2 J) (op (ptK x)))
    refine nat.trans ?_
    rw [← ht, psi_counit]
    exact compat

end ImplicitAtlas.Full.HA.PureGluingProof
end
