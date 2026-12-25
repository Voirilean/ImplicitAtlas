import ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PCGluing.Basic

/-!
# Comparing two supported chain K-presheaves

* A system of closed supports `K ↦ S K` in a space `Y` gives a homotopy K-sheaf of relative
  chains `K ↦ C_{m-•}(Y, Y ∖ S K)` (Pardon, Lemma A.6.3), and pulling the supports back along a
  continuous map gives a natural transformation.
* A map of homotopy K-sheaves which is a quasi-isomorphism on stalks, between complexes with a
  uniform cohomological lower bound, is a quasi-isomorphism on every compact set (Pardon,
  Proposition A.5.4, applied to the mapping cone).
-/

open CategoryTheory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.HA

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCCharts

open ImplicitAtlas.Impl.Full.XP.Completion.PCGluing
  (Ex Ex_of_succ toHA homK_of ex_of_subsingleton subsingleton_of_ex ex_get
    bijective_homologyMap_of cone_inj cone_surj cone_d_apply homologyπ_surjective
    homologyπ_eq_zero_iff exists_cycle map_homologyπ iCycles_map d_iCycles_apply)

/-! ## Exactness in one degree -/

section Exact

variable {C D : CochainComplex (ModuleCat.{0} ℚ) ℤ}

theorem d_target (i j j' : ℤ) (h : j = j') (x : C.X i) (hx : C.d i j x = 0) :
    C.d i j' x = 0 := by
  subst h
  exact hx

theorem ex_mk (a m : ℤ) (ha : a + 1 = m) (z : C.X m) (y : C.X a) (hy : C.d a m y = z) :
    ∃ y' : C.X (m - 1), C.d (m - 1) m y' = z := by
  obtain rfl : a = m - 1 := by omega
  exact ⟨y, hy⟩

theorem sign_ne (n : ℤ) : shiftSign ℚ n ≠ 0 := by
  unfold shiftSign
  split_ifs <;> norm_num

theorem sign_sq (n : ℤ) : shiftSign ℚ n * shiftSign ℚ n = 1 := by
  unfold shiftSign
  split_ifs <;> norm_num

theorem shift_d_apply (n k : ℤ) (x : C.X (k + n)) :
    (shiftComplex C n).d k (k + 1) x = shiftSign ℚ n • C.d (k + n) (k + 1 + n) x := by
  rw [shiftComplex_d]
  rfl

theorem ex_shift (n k : ℤ) (h : Ex C (k + 1 + n)) : Ex (shiftComplex C n) (k + 1) := by
  refine Ex_of_succ _ k fun z hz => ?_
  have hz1 := (shift_d_apply n (k + 1) z).symm.trans hz
  have hz' : C.d (k + 1 + n) (k + 1 + 1 + n) z = 0 :=
    (smul_eq_zero.1 hz1).resolve_left (sign_ne n)
  obtain ⟨y, hy⟩ := ex_get h (k + n) (k + 1 + 1 + n) (by ring) (by ring) z hz'
  refine ⟨(shiftSign ℚ n • y : C.X (k + n)), (shift_d_apply n k _).trans ?_⟩
  rw [map_smul, smul_smul, sign_sq, one_smul]
  exact hy

theorem ex_unshift (n k m : ℤ) (hm : k + 1 + n = m) (h : Ex (shiftComplex C n) (k + 1)) :
    Ex C m := by
  subst hm
  intro z hz
  have h1 : C.d (k + 1 + n) (k + 1 + 1 + n) z = 0 :=
    d_target _ _ _ (by ring) z hz
  have h2 : (shiftComplex C n).d (k + 1) (k + 1 + 1) z = 0 := by
    refine (shift_d_apply n (k + 1) z).trans ?_
    rw [h1, smul_zero]
  obtain ⟨y, hy⟩ := ex_get h k (k + 1 + 1) rfl rfl z h2
  have hy' := (shift_d_apply n k y).symm.trans hy
  refine ex_mk (k + n) _ (by ring) z (shiftSign ℚ n • (show C.X (k + n) from y)) ?_
  rw [map_smul]
  exact hy'

theorem π_zero_of (i a : ℤ) (h : a + 1 = i) (c : C.cycles i) (y : C.X a)
    (hy : C.d a i y = C.iCycles i c) : C.homologyπ i c = 0 := by
  obtain rfl : a = i - 1 := by omega
  exact (homologyπ_eq_zero_iff i c).2 ⟨y, hy⟩

theorem d_of_π_zero (i a : ℤ) (h : a + 1 = i) (c : C.cycles i) (h0 : C.homologyπ i c = 0) :
    ∃ y : C.X a, C.d a i y = C.iCycles i c := by
  obtain rfl : a = i - 1 := by omega
  exact (homologyπ_eq_zero_iff i c).1 h0

/-- Injectivity on cohomology, on cochain level. -/
theorem inj_of_bij (f : C ⟶ D) (i a : ℤ) (ha : a + 1 = i)
    (hf : Function.Injective (HomologicalComplex.homologyMap f i)) (z : C.X i)
    (hz : C.d i (i + 1) z = 0) (b : D.X a) (hb : D.d a i b = f.f i z) :
    ∃ z0 : C.X a, C.d a i z0 = z := by
  obtain ⟨c, hc⟩ := exists_cycle i z hz
  have h0 : HomologicalComplex.homologyMap f i (C.homologyπ i c) = 0 := by
    rw [map_homologyπ]
    refine π_zero_of i a ha _ b ?_
    rw [iCycles_map, hc]
    exact hb
  have h1 : C.homologyπ i c = 0 := hf (h0.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := d_of_π_zero i a ha c h1
  exact ⟨y, hy.trans hc⟩

/-- Surjectivity on cohomology, on cochain level. -/
theorem surj_of_bij (f : C ⟶ D) (i a : ℤ) (ha : a + 1 = i)
    (hf : Function.Surjective (HomologicalComplex.homologyMap f i)) (z : D.X i)
    (hz : D.d i (i + 1) z = 0) :
    ∃ w : C.X i, C.d i (i + 1) w = 0 ∧ ∃ t : D.X a, z = f.f i w + D.d a i t := by
  obtain ⟨c, hc⟩ := exists_cycle i z hz
  obtain ⟨v, hv⟩ := hf (D.homologyπ i c)
  obtain ⟨c', rfl⟩ := homologyπ_surjective i v
  rw [map_homologyπ] at hv
  have h0 : D.homologyπ i (c - HomologicalComplex.cyclesMap f i c') = 0 := by
    rw [map_sub, hv, sub_self]
  obtain ⟨t, ht⟩ := d_of_π_zero i a ha _ h0
  refine ⟨C.iCycles i c', d_iCycles_apply _ _ _, t, ?_⟩
  rw [map_sub, hc, iCycles_map] at ht
  rw [ht]
  abel

end Exact

/-! ## Mapping cones -/

section Cone

variable {V T : CochainComplex (ModuleCat.{0} ℚ) ℤ} (u : V ⟶ T)

theorem cone_ex_of (q : ℤ)
    (hinj : ∀ a : V.X (q + 1 + 1), V.d (q + 1 + 1) (q + 1 + 1 + 1) a = 0 →
      ∀ b : T.X (q + 1), u.f (q + 1 + 1) a + T.d (q + 1) (q + 1 + 1) b = 0 →
      ∃ a₀ : V.X (q + 1), V.d (q + 1) (q + 1 + 1) a₀ = a)
    (hsurj : ∀ z : T.X (q + 1), T.d (q + 1) (q + 1 + 1) z = 0 →
      ∃ w : V.X (q + 1), V.d (q + 1) (q + 1 + 1) w = 0 ∧
        ∃ t : T.X q, z = u.f (q + 1) w + T.d q (q + 1) t) : Ex (HA.cone u) (q + 1) := by
  refine Ex_of_succ _ q fun z hz => ?_
  obtain ⟨a, b⟩ := (z : V.X (q + 1 + 1) × T.X (q + 1))
  have hz' := (cone_d_apply u (q + 1) a b).symm.trans hz
  have h1 : -(V.d (q + 1 + 1) (q + 1 + 1 + 1) a) = 0 := congrArg Prod.fst hz'
  have h2 : u.f (q + 1 + 1) a + T.d (q + 1) (q + 1 + 1) b = 0 := congrArg Prod.snd hz'
  obtain ⟨a₀, ha₀⟩ := hinj a (neg_eq_zero.1 h1) b h2
  have hcomm : ∀ x : V.X (q + 1),
      T.d (q + 1) (q + 1 + 1) (u.f (q + 1) x) = u.f (q + 1 + 1) (V.d (q + 1) (q + 1 + 1) x) :=
    fun x => cochainHom_comm u _ _ x
  have hcyc : T.d (q + 1) (q + 1 + 1) (b + u.f (q + 1) a₀) = 0 := by
    rw [map_add, hcomm, ha₀]
    exact (add_comm _ _).trans h2
  obtain ⟨w, hw, t, ht⟩ := hsurj _ hcyc
  refine ⟨((-a₀ + w, t) : V.X (q + 1) × T.X q), (cone_d_apply u q (-a₀ + w) t).trans ?_⟩
  refine Prod.ext ?_ ?_
  · show -(V.d (q + 1) (q + 1 + 1) (-a₀ + w)) = a
    rw [map_add, map_neg, hw, add_zero, neg_neg, ha₀]
  · show u.f (q + 1) (-a₀ + w) + T.d q (q + 1) t = b
    rw [map_add, map_neg, add_assoc, ← ht]
    abel

/-- The cone of a quasi-isomorphism is acyclic. -/
theorem cone_ex_qis (h : ∀ i : ℤ, Function.Bijective (HomologicalComplex.homologyMap u i))
    (i : ℤ) : Ex (HA.cone u) i := by
  obtain ⟨q, rfl⟩ : ∃ q : ℤ, i = q + 1 := ⟨i - 1, by ring⟩
  refine cone_ex_of u q (fun a ha b hb => ?_) (fun z hz => ?_)
  · refine inj_of_bij u (q + 1 + 1) (q + 1) rfl (h _).1 a ha (-b) ?_
    rw [map_neg, neg_eq_iff_add_eq_zero]
    exact (add_comm _ _).trans hb
  · exact surj_of_bij u (q + 1) q rfl (h _).2 z hz

/-- The cone of a map between complexes vanishing in degrees `≤ N` vanishes below `N`. -/
theorem cone_ex_low (q : ℤ) (hV : Ex V (q + 1 + 1)) (hT : Ex T (q + 1)) :
    Ex (HA.cone u) (q + 1) := by
  refine cone_ex_of u q (fun a ha _ _ => ?_) (fun z hz => ?_)
  · exact ex_get hV (q + 1) _ rfl rfl a ha
  · obtain ⟨t, ht⟩ := ex_get hT q _ rfl rfl z hz
    exact ⟨0, map_zero _, t, by rw [map_zero, zero_add, ht]⟩

end Cone

/-! ## Supported chains -/

section Supports

variable (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]

/-- Closed supports depending on a compact set, with the properties needed for a sheaf. -/
structure Supports where
  S : KSet X → Set Y
  closed : ∀ K, IsClosed (S K)
  mono : ∀ K L : KSet X, L.1 ⊆ K.1 → S L ⊆ S K
  empty : S ⟨∅, isCompact_empty⟩ = ∅
  union : ∀ K L U : KSet X, U.1 = K.1 ∪ L.1 → S U = S K ∪ S L
  inter : ∀ K L N : KSet X, N.1 = K.1 ∩ L.1 → S N = S K ∩ S L
  nbhd : ∀ (K : KSet X) (p : Y), (∀ L : KSet X, K.1 ⊆ interior L.1 → p ∈ S L) → p ∈ S K

variable {X Y}

/-- The relative chains supported over a compact set. -/
def Supports.presheaf (Z : Supports X Y) (m : ℤ) : KPresheaf X where
  obj K := (supportSet ℚ m Y).obj (Z.S K)
  res K L h := (supportSet ℚ m Y).res (Z.S K) (Z.S L) (Z.mono K L h)
  res_id K := (supportSet ℚ m Y).res_id _
  res_comp K L M h g := (supportSet ℚ m Y).res_comp _ _ _ _ _

/-- Pull the supports back along a continuous map. -/
def Supports.comap (Z : Supports X Y) {Y' : Type} [TopologicalSpace Y'] (f : C(Y', Y)) :
    Supports X Y' where
  S K := f ⁻¹' Z.S K
  closed K := (Z.closed K).preimage f.continuous
  mono K L h := Set.preimage_mono (Z.mono K L h)
  empty := by
    show f ⁻¹' Z.S ⟨∅, isCompact_empty⟩ = ∅
    rw [Z.empty, Set.preimage_empty]
  union K L U h := by
    show f ⁻¹' Z.S U = f ⁻¹' Z.S K ∪ f ⁻¹' Z.S L
    rw [Z.union K L U h, Set.preimage_union]
  inter K L N h := by
    show f ⁻¹' Z.S N = f ⁻¹' Z.S K ∩ f ⁻¹' Z.S L
    rw [Z.inter K L N h, Set.preimage_inter]
  nbhd K p h := Z.nbhd K (f p) h

/-- The map of chain presheaves induced by `f`. -/
def Supports.arrow (Z : Supports X Y) (m : ℤ) {Y' : Type} [TopologicalSpace Y'] (f : C(Y', Y)) :
    KArrow (toHA ((Z.comap f).presheaf m)) (toHA (Z.presheaf m)) where
  app K := (regradeFunctor ℚ m).map
    (pairMap ℚ ((Z.comap f).S K)ᶜ (Z.S K)ᶜ f (fun _ h => h))
  naturality K L h := by
    show (regradeFunctor ℚ m).map _ ≫ (regradeFunctor ℚ m).map _ =
      (regradeFunctor ℚ m).map _ ≫ (regradeFunctor ℚ m).map _
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
      pairMap_comp, pairMap_comp]
    rfl

theorem Supports.sheaf [T2Space X] [LocallyCompactSpace X] (Z : Supports X Y) (m : ℤ) :
    (Z.presheaf m).isHomotopyKSheaf := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · intro z hz
    exact PCSheaf.empty_vanishes m _ Z.empty i z hz
  · intro KA KB KU KI hU hI ha hb ia ib n z a b t hz hza hzb ht
    exact PCSheaf.mv_of_sets m (Z.S KA) (Z.S KB) (Z.S KU) (Z.S KI)
      (Z.closed KA) (Z.closed KB) (Z.union KA KB KU hU) (Z.inter KA KB KI hI)
      (Z.mono KU KA ha) (Z.mono KU KB hb) (Z.mono KA KI ia) (Z.mono KB KI ib)
      n z a b t hz hza hzb ht
  · intro K i
    obtain ⟨F, hF⟩ : ∃ F : SetComplex ℚ Y, F = supportSet ℚ m Y := ⟨_, rfl⟩
    let nb : Set (Set Y) := {T | ∃ L : KSet X, K.1 ⊆ interior L.1 ∧ T = Z.S L}
    have hKsub : ∀ L : KSet X, K.1 ⊆ interior L.1 → K.1 ⊆ L.1 :=
      fun L h => h.trans interior_subset
    have hex : ∃ L : KSet X, K.1 ⊆ interior L.1 := by
      obtain ⟨L, hL, h⟩ := exists_compact_superset K.2
      exact ⟨⟨L, hL⟩, h⟩
    let interK : KSet X → KSet X → KSet X := fun L M =>
      ⟨L.1 ∩ M.1, L.2.inter_right M.2.isClosed⟩
    have hinterK : ∀ L M : KSet X, K.1 ⊆ interior L.1 → K.1 ⊆ interior M.1 →
        K.1 ⊆ interior (interK L M).1 := by
      intro L M hL hM
      show K.1 ⊆ interior (L.1 ∩ M.1)
      rw [interior_inter]
      exact Set.subset_inter hL hM
    have hSinter : ∀ L M : KSet X, Z.S (interK L M) = Z.S L ∩ Z.S M :=
      fun L M => Z.inter L M _ rfl
    have hfil : FilteredClosedFamily nb := by
      obtain ⟨L0, h0⟩ := hex
      refine ⟨⟨_, L0, h0, rfl⟩, ?_, ?_⟩
      · rintro T ⟨L, _, rfl⟩
        exact Z.closed L
      · rintro T ⟨L, hL, rfl⟩ T' ⟨M, hM, rfl⟩
        refine ⟨_, ⟨interK L M, hinterK L M hL hM, rfl⟩, ?_, ?_⟩
        · rw [hSinter]
          exact Set.inter_subset_left
        · rw [hSinter]
          exact Set.inter_subset_right
    have hInt : Z.S K = ⋂₀ nb := by
      apply Set.Subset.antisymm
      · refine Set.subset_sInter ?_
        rintro T ⟨L, hL, rfl⟩
        exact Z.mono L K (hKsub L hL)
      · intro p hp
        exact Z.nbhd K p fun L hL => Set.mem_sInter.1 hp _ ⟨L, hL, rfl⟩
    have hcomp : ∀ n, F.chainComparison (Z.S K) nb n := by
      intro n
      rw [hF]
      exact support_chainComparison ℚ _ _ _ _ hInt hfil n
    have hsub : ∀ (L M : KSet X), M.1 ⊆ L.1 → Z.S M ⊆ Z.S L := fun L M h => Z.mono L M h
    have ext1 : ∀ (n : ℤ) (z : (F.obj (Z.S K)).X n),
        ∃ (L : KSet X) (hL : K.1 ⊆ interior L.1) (b : (F.obj (Z.S L)).X n),
          (F.res _ _ (hsub L K (hKsub L hL))).f n b = z := by
      intro n z
      obtain ⟨T, ⟨L, hL, rfl⟩, _, b, hb⟩ := (hcomp n).1 z
      exact ⟨L, hL, b, hb⟩
    have ext2 : ∀ (n : ℤ) (L : KSet X) (hL : K.1 ⊆ interior L.1) (b : (F.obj (Z.S L)).X n),
        (F.res _ _ (hsub L K (hKsub L hL))).f n b = 0 →
        ∃ (M : KSet X) (_ : K.1 ⊆ interior M.1) (g : M.1 ⊆ L.1),
          (F.res _ _ (hsub L M g)).f n b = 0 := by
      intro n L hL b hb
      obtain ⟨T, ⟨M, hM, rfl⟩, g, hg⟩ := (hcomp n).2 _ ⟨L, hL, rfl⟩
        (hsub L K (hKsub L hL)) b hb
      refine ⟨interK M L, hinterK M L hM hL, Set.inter_subset_right, ?_⟩
      have h1 : Z.S (interK M L) ⊆ Z.S M := hsub M (interK M L) Set.inter_subset_left
      have h2 := PCSheaf.res_res F _ _ _ g h1 n b
      rw [hg, map_zero] at h2
      exact h2.symm
    have key1 : ∀ (z : (F.obj (Z.S K)).X i), (F.obj (Z.S K)).d i (i + 1) z = 0 →
        ∃ (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1) (a : (F.obj (Z.S L)).X i)
          (y : (F.obj (Z.S K)).X (i - 1)), (F.obj (Z.S L)).d i (i + 1) a = 0 ∧
          (F.res _ _ (hsub L K h)).f i a - z = (F.obj (Z.S K)).d (i - 1) i y := by
      intro z hz
      obtain ⟨L, hL, b, hb⟩ := ext1 i z
      have h0 : (F.res _ _ (hsub L K (hKsub L hL))).f (i + 1)
          ((F.obj (Z.S L)).d i (i + 1) b) = 0 := by
        rw [← cochainHom_comm, hb, hz]
      obtain ⟨M, hM, g, hg⟩ := ext2 (i + 1) L hL _ h0
      refine ⟨M, hM, hKsub M hM, (F.res _ _ (hsub L M g)).f i b, 0, ?_, ?_⟩
      · rw [cochainHom_comm, hg]
      · rw [PCSheaf.res_res, map_zero, sub_eq_zero]
        exact hb
    have key2 : ∀ (L : KSet X) (_ : K.1 ⊆ interior L.1) (h : K.1 ⊆ L.1)
        (a : (F.obj (Z.S L)).X i), (F.obj (Z.S L)).d i (i + 1) a = 0 →
        (∃ y : (F.obj (Z.S K)).X (i - 1),
          (F.obj (Z.S K)).d (i - 1) i y = (F.res _ _ (hsub L K h)).f i a) →
        ∃ (M : KSet X) (_ : K.1 ⊆ interior M.1) (g : M.1 ⊆ L.1)
          (b : (F.obj (Z.S M)).X (i - 1)),
          (F.obj (Z.S M)).d (i - 1) i b = (F.res _ _ (hsub L M g)).f i a := by
      rintro L hL h a _ ⟨y, hy⟩
      obtain ⟨L', hL', b, hb⟩ := ext1 (i - 1) y
      have hN := hinterK L L' hL hL'
      have gL : (interK L L').1 ⊆ L.1 := Set.inter_subset_left
      have gL' : (interK L L').1 ⊆ L'.1 := Set.inter_subset_right
      obtain ⟨c, hc⟩ : ∃ c : (F.obj (Z.S (interK L L'))).X i,
          c = (F.res _ _ (hsub L _ gL)).f i a -
            (F.obj (Z.S (interK L L'))).d (i - 1) i ((F.res _ _ (hsub L' _ gL')).f (i - 1) b) :=
        ⟨_, rfl⟩
      have hc0 : (F.res _ _ (hsub _ K (hKsub _ hN))).f i c = 0 := by
        rw [hc, map_sub, ← cochainHom_comm, PCSheaf.res_res, PCSheaf.res_res, hb, hy, sub_self]
      obtain ⟨M, hM, g, hg⟩ := ext2 i _ hN c hc0
      refine ⟨M, hM, g.trans gL, (F.res _ _ (hsub L' M (g.trans gL'))).f (i - 1) b, ?_⟩
      rw [hc, map_sub, ← cochainHom_comm, PCSheaf.res_res, PCSheaf.res_res, sub_eq_zero] at hg
      exact hg.symm
    subst hF
    exact ⟨key1, key2⟩

end Supports

/-! ## The comparison theorem -/

/-- A map of homotopy K-sheaves which is a quasi-isomorphism on stalks, between presheaves with a
uniform lower bound, is a quasi-isomorphism. -/
theorem quasiIso_of_stalks {X : Type} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    {F G : KPresheaf X} (u : KArrow (toHA F) (toHA G)) (hF : F.isHomotopyKSheaf)
    (hG : G.isHomotopyKSheaf)
    (hstalk : ∀ (x : X) (i : ℤ), Function.Bijective
      (HomologicalComplex.homologyMap (u.app ⟨{x}, isCompact_singleton⟩) i))
    (N : ℤ) (hlow : ∀ (K : KSet X) (i : ℤ), i ≤ N → Ex (F.obj K) i ∧ Ex (G.obj K) i)
    (K : KSet X) (i : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (u.app K) i) := by
  have hC : homK (kCone u) :=
    (ImplicitAtlas.Full.XP.mv_proved (R := ℚ) (X := X)).2.1 u (homK_of F hF) (homK_of G hG)
  have acyc : ∀ (j : ℤ) (L : KSet X), Ex ((kCone u).obj L) j := by
    intro j L
    have hC' : homK (objectwiseShift (kCone u) (j + 1)) :=
      ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general ℚ X _ (j + 1) hC
    have hpure : pureK (objectwiseShift (kCone u) (j + 1)) := by
      refine ⟨hC', fun x k _ => ?_, fun x => ?_⟩
      · obtain ⟨k', rfl⟩ : ∃ k' : ℤ, k = k' + 1 := ⟨k - 1, by ring⟩
        exact subsingleton_of_ex _ (ex_shift (j + 1) k' (cone_ex_qis _ (hstalk x) _))
      · refine ⟨Set.univ, N - (j + 1) - 1, isOpen_univ, Set.mem_univ _, fun L _ k hk => ?_⟩
        obtain ⟨k', rfl⟩ : ∃ k' : ℤ, k = k' + 1 := ⟨k - 1, by ring⟩
        obtain ⟨q, hq⟩ : ∃ q : ℤ, k' + 1 + (j + 1) = q + 1 := ⟨k' + (j + 1), by ring⟩
        have h1 : Ex (HA.cone (u.app L)) (q + 1) :=
          cone_ex_low _ q (hlow L _ (by omega)).1 (hlow L _ (by omega)).2
        rw [← hq] at h1
        exact subsingleton_of_ex _ (ex_shift (j + 1) k' h1)
    have := strongLower_of_pureK _ hpure L (-2 + 1) (by norm_num)
    exact ex_unshift (j + 1) (-2) j (by ring) (ex_of_subsingleton (h := this) _)
  refine bijective_homologyMap_of (u.app K) i (fun a ha hb => ?_) (fun z hz => ?_)
  · exact cone_inj (u.app K) (i - 2) (i - 1) i (i + 1) (by ring) (by ring) rfl
      (acyc _ K) a ha hb
  · exact cone_surj (u.app K) (i - 1) i (i + 1) (by ring) rfl (acyc _ K) z hz

end ImplicitAtlas.Impl.Full.XP.Completion.PCCharts

end
