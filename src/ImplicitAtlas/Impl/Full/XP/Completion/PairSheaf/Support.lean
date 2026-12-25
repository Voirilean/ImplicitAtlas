import ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf.Transfer
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.ChainAxioms.Filtered.Proof
import ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.Basic
import ImplicitAtlas.Specs.RelativeChains
import ImplicitAtlas.Specs.ChainRegrading
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Model.Relative

/-!
# The sheaf of relative chains cut to a support

`K ↦ C(Y, B ∪ Sᶜ)` is a homotopy `K`-sheaf when `B` is open and, off `B`, membership in `S K`
is `φ y ∈ K` for a continuous footprint `φ : Bᶜ → X`: then `B ∪ (S K)ᶜ` is the complement of the
closed set `φ⁻¹ K` and Lemma A.6.3 applies.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.Full
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {Y : Type} [TopologicalSpace Y]

theorem mv_sets (F : HA.SetComplex ℚ Y) (hF : F.closedMayerVietoris)
    (A B U I : Set Y) (hA : IsClosed A) (hB : IsClosed B) (hU : U = A ∪ B) (hI : I = A ∩ B)
    (ha : A ⊆ U) (hb : B ⊆ U) (ia : I ⊆ A) (ib : I ⊆ B)
    (n : ℤ) (z : (F.obj U).X n) (a : (F.obj A).X (n-1))
    (b : (F.obj B).X (n-1)) (t : (F.obj I).X (n-2))
    (h1 : (F.obj U).d n (n+1) z = 0)
    (h2 : (F.res U A ha).f n z = (F.obj A).d (n-1) n a)
    (h3 : (F.res U B hb).f n z = (F.obj B).d (n-1) n b)
    (h4 : (F.res A I ia).f (n-1) a - (F.res B I ib).f (n-1) b +
      (F.obj I).d (n-2) (n-1) t = 0) :
    ∃ (y : (F.obj U).X (n-1)) (u : (F.obj A).X (n-2))
      (v : (F.obj B).X (n-2)) (w : (F.obj I).X (n-3)),
      (F.obj U).d (n-1) n y = z ∧
      (F.res U A ha).f (n-1) y - (F.obj A).d (n-2) (n-1) u = a ∧
      (F.res U B hb).f (n-1) y - (F.obj B).d (n-2) (n-1) v = b ∧
      (F.res A I ia).f (n-2) u - (F.res B I ib).f (n-2) v +
        (F.obj I).d (n-3) (n-2) w = t := by
  subst hU hI
  exact hF A B hA hB n z a b t h1 h2 h3 h4

theorem acy_of_eq {F : HA.SetComplex ℚ Y} {A B : Set Y} (h : A = B) {q : ℤ}
    (ha : HA.AcyclicAt (F.obj A) q) : HA.AcyclicAt (F.obj B) q := h ▸ ha

section Family

variable (M : ℤ) (Z : KSet X → Set Y) (hmono : ∀ K L : KSet X, L.1 ⊆ K.1 → Z L ⊆ Z K)

/-- The support system restricted to the family `Z`. -/
def suppK : KPresheaf X where
  obj K := (HA.supportSet ℚ M Y).obj (Z K)
  res K L h := (HA.supportSet ℚ M Y).res (Z K) (Z L) (hmono K L h)
  res_id K := (HA.supportSet ℚ M Y).res_id (Z K)
  res_comp K L N h g := (HA.supportSet ℚ M Y).res_comp (Z K) (Z L) (Z N) (hmono K L h) (hmono L N g)

theorem suppK_continuous (hclosed : ∀ K, IsClosed (Z K))
    (hinter : ∀ A B I : KSet X, I.1 = A.1 ∩ B.1 → Z I = Z A ∩ Z B)
    (hcont : ∀ K : KSet X, Z K = ⋂₀ (Z '' {L : KSet X | K.1 ⊆ interior L.1})) :
    (suppK M Z hmono).continuousOnCompacts := by
  intro K i
  let S : Set (Set Y) := Z '' {L : KSet X | K.1 ⊆ interior L.1}
  let U : KSet X := ⟨Set.univ, isCompact_univ⟩
  have hU : K.1 ⊆ interior U.1 := by simp [U]
  let meet : KSet X → KSet X → KSet X := fun A B =>
    ⟨A.1 ∩ B.1, A.2.inter_right B.2.isClosed⟩
  have hmeet : ∀ A B : KSet X, K.1 ⊆ interior A.1 → K.1 ⊆ interior B.1 →
      K.1 ⊆ interior (meet A B).1 := fun A B ha hb => by
    show K.1 ⊆ interior (A.1 ∩ B.1)
    rw [interior_inter]
    exact Set.subset_inter ha hb
  have hZmeet : ∀ A B : KSet X, Z (meet A B) = Z A ∩ Z B := fun A B => hinter A B _ rfl
  have hfam : HA.FilteredClosedFamily S := by
    refine ⟨⟨Z U, U, hU, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨L, _, rfl⟩
      exact hclosed L
    · rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩
      refine ⟨_, ⟨meet A B, hmeet A B hA hB, rfl⟩, ?_, ?_⟩
      · rw [hZmeet]
        exact Set.inter_subset_left
      · rw [hZmeet]
        exact Set.inter_subset_right
  have cc : ∀ n, (HA.supportSet ℚ M Y).chainComparison (Z K) S n := fun n =>
    HA.support_chainComparison ℚ Y M S (Z K) (hcont K) hfam n
  set F := suppK M Z hmono with hF
  have hd : ∀ (A B : KSet X) (h : B.1 ⊆ A.1) (p q : ℤ) (x : (F.obj A).X p),
      (F.res A B h).f q ((F.obj A).d p q x) = (F.obj B).d p q ((F.res A B h).f p x) :=
    fun A B h p q x => (ConcreteCategory.congr_hom ((F.res A B h).comm p q) x).symm
  have hc : ∀ (A B C : KSet X) (h : B.1 ⊆ A.1) (g : C.1 ⊆ B.1) (p : ℤ) (x : (F.obj A).X p),
      (F.res B C g).f p ((F.res A B h).f p x) = (F.res A C (g.trans h)).f p x :=
    fun A B C h g p x => congrArg (fun φ : F.obj A ⟶ F.obj C => φ.f p x) (F.res_comp A B C h g)
  have surj : ∀ (n : ℤ) (z : (F.obj K).X n), ∃ (L : KSet X) (_ : K.1 ⊆ interior L.1)
      (h : K.1 ⊆ L.1) (b : (F.obj L).X n), (F.res L K h).f n b = z := by
    intro n z
    obtain ⟨T, ⟨L, hL, rfl⟩, _, b, hb⟩ := (cc n).1 z
    exact ⟨L, hL, hL.trans interior_subset, b, hb⟩
  have inj : ∀ (n : ℤ) (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1)
      (b : (F.obj L).X n), (F.res L K h).f n b = 0 →
      ∃ (N : KSet X) (_ : K.1 ⊆ interior N.1) (g : N.1 ⊆ L.1), (F.res L N g).f n b = 0 := by
    intro n L hL h b hb
    obtain ⟨T, ⟨N, hN, rfl⟩, g, hg⟩ := (cc n).2 (Z L) ⟨L, hL, rfl⟩ (hmono L K h) b hb
    have h1 : (meet L N).1 ⊆ L.1 := Set.inter_subset_left
    have h2 : (meet L N).1 ⊆ N.1 := Set.inter_subset_right
    refine ⟨meet L N, hmeet L N hL hN, h1, ?_⟩
    have hsub : Z N ⊆ Z L := g
    have e : (F.res L (meet L N) h1).f n b =
        ((HA.supportSet ℚ M Y).res (Z N) (Z (meet L N)) (hmono N _ h2)).f n
          (((HA.supportSet ℚ M Y).res (Z L) (Z N) hsub).f n b) :=
      (congrArg (fun φ => φ.f n b) ((HA.supportSet ℚ M Y).res_comp (Z L) (Z N) (Z (meet L N))
        hsub (hmono N _ h2))).symm
    rw [e, hg, map_zero]
  constructor
  · intro z hz
    obtain ⟨L, hL, hKL, b, hb⟩ := surj i z
    have hdb : (F.res L K hKL).f (i+1) ((F.obj L).d i (i+1) b) = 0 := by
      rw [hd, hb, hz]
    obtain ⟨N, hN, g, hg⟩ := inj (i+1) L hL hKL _ hdb
    have hKN : K.1 ⊆ N.1 := hN.trans interior_subset
    refine ⟨N, hN, hKN, (F.res L N g).f i b, 0, ?_, ?_⟩
    · rw [← hd, hg]
    · rw [hc, map_zero]
      exact sub_eq_zero.mpr hb
  · intro L hL hKL a ha ⟨y, hy⟩
    obtain ⟨L1, hL1, hK1, b, hb⟩ := surj (i-1) y
    let L2 := meet L L1
    have h2 : L2.1 ⊆ L.1 := Set.inter_subset_left
    have h21 : L2.1 ⊆ L1.1 := Set.inter_subset_right
    have hL2 : K.1 ⊆ interior L2.1 := hmeet L L1 hL hL1
    have hK2 : K.1 ⊆ L2.1 := hL2.trans interior_subset
    let c := (F.res L L2 h2).f i a - (F.obj L2).d (i-1) i ((F.res L1 L2 h21).f (i-1) b)
    have hc0 : (F.res L2 K hK2).f i c = 0 := by
      show (F.res L2 K hK2).f i ((F.res L L2 h2).f i a -
        (F.obj L2).d (i-1) i ((F.res L1 L2 h21).f (i-1) b)) = 0
      rw [map_sub, hc, hd, hc, hb, hy, sub_self]
    obtain ⟨N, hN, g, hg⟩ := inj i L2 hL2 hK2 c hc0
    refine ⟨N, hN, g.trans h2, (F.res L2 N g).f (i-1) ((F.res L1 L2 h21).f (i-1) b), ?_⟩
    have hg' : (F.res L2 N g).f i ((F.res L L2 h2).f i a -
        (F.obj L2).d (i-1) i ((F.res L1 L2 h21).f (i-1) b)) = 0 := hg
    rw [map_sub, hc, hd, sub_eq_zero] at hg'
    exact hg'.symm

theorem suppK_ksheaf (hempty : Z ⟨∅, isCompact_empty⟩ = ∅) (hclosed : ∀ K, IsClosed (Z K))
    (hunion : ∀ A B U : KSet X, U.1 = A.1 ∪ B.1 → Z U = Z A ∪ Z B)
    (hinter : ∀ A B I : KSet X, I.1 = A.1 ∩ B.1 → Z I = Z A ∩ Z B)
    (hcont : ∀ K : KSet X, Z K = ⋂₀ (Z '' {L : KSet X | K.1 ⊆ interior L.1})) :
    (suppK M Z hmono).isHomotopyKSheaf := by
  have ax := ImplicitAtlas.Full.XP.chain_axioms_proved ℚ M Y
  refine ⟨fun i => ?_, ?_, suppK_continuous M Z hmono hclosed hinter hcont⟩
  · exact acy_of_eq hempty.symm (ax.1 i)
  · intro A B U I hU hI ha hb ia ib n z a b t h1 h2 h3 h4
    exact mv_sets (HA.supportSet ℚ M Y) ax.2.1 (Z A) (Z B) (Z U) (Z I) (hclosed A) (hclosed B)
      (hunion A B U hU) (hinter A B I hI) (hmono U A ha) (hmono U B hb) (hmono A I ia)
      (hmono B I ib) n z a b t h1 h2 h3 h4

end Family

/-! ## The cut relative chains -/

section Cut

variable (M : ℤ) (B : Set Y) (φ : C(↥Bᶜ, X)) (S : KSet X → Set Y)
  (hS : ∀ (K : KSet X) (y : ↥Bᶜ), y.1 ∈ S K ↔ φ y ∈ K.1)
  (hmono : ∀ K L : KSet X, L.1 ⊆ K.1 → B ∪ (S K)ᶜ ⊆ B ∪ (S L)ᶜ)

/-- The presheaf `K ↦ C(Y, B ∪ (S K)ᶜ)` in the cochain grading `M`. -/
def cutK : KPresheaf X where
  obj K := (chainRegrade M).obj (relativeChains (B ∪ (S K)ᶜ))
  res K L h := (chainRegrade M).map (relativeMap _ _ (ContinuousMap.id _)
    (fun _ hx => hmono K L h hx))
  res_id K := by
    change (chainRegrade M).map (relativeMap (B ∪ (S K)ᶜ) (B ∪ (S K)ᶜ) (ContinuousMap.id Y)
      (fun _ hx => hx)) = 𝟙 ((chainRegrade M).obj (relativeChains (B ∪ (S K)ᶜ)))
    rw [ImplicitAtlas.PhaseOne.PairModel.relativeMap_id, CategoryTheory.Functor.map_id]
  res_comp K L N h g := by
    rw [← CategoryTheory.Functor.map_comp]
    congr 1
    rw [← cancel_epi (relativeπ (B ∪ (S K)ᶜ)), ← Category.assoc,
      ImplicitAtlas.PhaseOne.PairModel.relativeπ_relativeMap_id,
      ImplicitAtlas.PhaseOne.PairModel.relativeπ_relativeMap_id,
      ImplicitAtlas.PhaseOne.PairModel.relativeπ_relativeMap_id]

/-- The closed set of points over `K`. -/
def zset (K : KSet X) : Set Y := Subtype.val '' (φ ⁻¹' K.1)

include hS in
theorem compl_zset (K : KSet X) : (zset B φ K)ᶜ = B ∪ (S K)ᶜ := by
  ext y
  by_cases hy : y ∈ B
  · refine iff_of_true ?_ (Or.inl hy)
    rintro ⟨z, _, rfl⟩
    exact z.2 hy
  · have e : y ∈ zset B φ K ↔ y ∈ S K := by
      rw [hS K ⟨y, hy⟩]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro h
        exact ⟨⟨y, hy⟩, h, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_union, hy, false_or, e]

include hS in
theorem cutK_ksheaf (hB : IsOpen B) : (cutK M B S hmono).isHomotopyKSheaf := by
  have zmono : ∀ K L : KSet X, L.1 ⊆ K.1 → zset B φ L ⊆ zset B φ K := fun K L h =>
    Set.image_subset _ (Set.preimage_mono h)
  have zclosed : ∀ K, IsClosed (zset B φ K) := fun K =>
    hB.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _
      (K.2.isClosed.preimage φ.continuous)
  have hz := suppK_ksheaf (X := X) M (zset B φ) zmono (by simp [zset]) zclosed
    (fun A C U h => by simp only [zset, h, Set.preimage_union, Set.image_union])
    (fun A C I h => by
      simp only [zset, h, Set.preimage_inter]
      exact Set.image_inter Subtype.val_injective)
    (fun K => by
      apply Set.Subset.antisymm
      · refine Set.subset_sInter ?_
        rintro _ ⟨L, hL, rfl⟩
        exact zmono L K (hL.trans interior_subset)
      · intro y hy
        have hy0 := hy (zset B φ ⟨Set.univ, isCompact_univ⟩) ⟨_, by simp, rfl⟩
        obtain ⟨z, _, rfl⟩ := hy0
        refine ⟨z, ?_, rfl⟩
        by_contra hne
        obtain ⟨U, hUo, hKU, hcl⟩ := normal_exists_closure_subset K.2.isClosed
          (isOpen_compl_singleton (x := φ z)) (fun x hx h => hne (by
            rw [Set.mem_preimage, ← h]
            exact hx))
        let L : KSet X := ⟨closure U, isClosed_closure.isCompact⟩
        have hL : K.1 ⊆ interior L.1 := hKU.trans (interior_maximal subset_closure hUo)
        obtain ⟨w, hw, e⟩ := hy (zset B φ L) ⟨L, hL, rfl⟩
        have : w = z := Subtype.val_injective e
        subst this
        exact hcl hw rfl)
  have hres : ∀ K, (zset B φ K)ᶜ = B ∪ (S K)ᶜ := compl_zset B φ S hS
  have h1 : ∀ K, Set.MapsTo (ContinuousMap.id Y) (zset B φ K)ᶜ (B ∪ (S K)ᶜ) := fun K x hx =>
    (hres K) ▸ hx
  have h2 : ∀ K, Set.MapsTo (ContinuousMap.id Y) (B ∪ (S K)ᶜ) (zset B φ K)ᶜ := fun K x hx =>
    (hres K).symm ▸ hx
  let e : ∀ K, HA.singularPair ℚ (zset B φ K)ᶜ ≅ HA.singularPair ℚ (B ∪ (S K)ᶜ) := fun K =>
    { hom := HA.pairMap ℚ _ _ (ContinuousMap.id Y) (h1 K)
      inv := HA.pairMap ℚ _ _ (ContinuousMap.id Y) (h2 K)
      hom_inv_id := by
        rw [HA.pairMap_comp]
        exact HA.pairMap_id ℚ _ _
      inv_hom_id := by
        rw [HA.pairMap_comp]
        exact HA.pairMap_id ℚ _ _ }
  refine ksheaf_of_iso _ _ (fun K => (chainRegrade M).mapIso (e K)) (fun K L h => ?_) hz
  change (chainRegrade M).map (HA.pairMap ℚ (zset B φ K)ᶜ (zset B φ L)ᶜ (ContinuousMap.id Y)
        (fun x hx hxL => hx (zmono K L h hxL))) ≫
      (chainRegrade M).map (HA.pairMap ℚ (zset B φ L)ᶜ (B ∪ (S L)ᶜ) (ContinuousMap.id Y) (h1 L)) =
    (chainRegrade M).map (HA.pairMap ℚ (zset B φ K)ᶜ (B ∪ (S K)ᶜ) (ContinuousMap.id Y) (h1 K)) ≫
      (chainRegrade M).map (HA.pairMap ℚ (B ∪ (S K)ᶜ) (B ∪ (S L)ᶜ) (ContinuousMap.id Y)
        (fun x hx => hmono K L h hx))
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, HA.pairMap_comp,
    HA.pairMap_comp]

end Cut

end ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf
end
