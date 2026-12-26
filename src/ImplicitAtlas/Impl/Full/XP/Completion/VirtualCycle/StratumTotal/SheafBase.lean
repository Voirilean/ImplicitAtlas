import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Presheaf
import ImplicitAtlas.Impl.Full.XP.Completion.HomologicalAlgebraConvention.Homology
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.MVTotal.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.Descent.Purity.Proof
import ImplicitAtlas.Impl.Full.HA.HocolimSupport.Shift

/-! Generic exactness, filtration, pushforward and stalk criteria for `K`-presheaves. -/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal
  ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.PureGluingProof

/-! ## Exactness of shifts and mapping cones -/

section ConeHelpers
variable {R : Type} [CommRing R] {C V T : CochainComplex (ModuleCat.{0} R) ℤ}

theorem shiftSign_mul_self (n : ℤ) : shiftSign R n * shiftSign R n = 1 := by
  unfold shiftSign
  split_ifs <;> ring

theorem eq_zero_of_shiftSign_smul {M : Type} [AddCommGroup M] [Module R M] (n : ℤ) {x : M}
    (hx : shiftSign R n • x = 0) : x = 0 := by
  have := congrArg (shiftSign R n • ·) hx
  simpa only [smul_smul, shiftSign_mul_self, one_smul, smul_zero] using this

theorem exact_mk (a m : ℤ) (ha : a + 1 = m) (z : C.X m) (y : C.X a) (hy : C.d a m y = z) :
    ∃ y' : C.X (m - 1), C.d (m - 1) m y' = z := by
  obtain rfl : a = m - 1 := by omega
  exact ⟨y, hy⟩

theorem d_retarget (i j j' : ℤ) (h : j = j') (x : C.X i) (hx : C.d i j x = 0) :
    C.d i j' x = 0 := by
  subst h
  exact hx

theorem shift_d_apply' (n k : ℤ) (x : C.X (k + n)) :
    (shiftComplex C n).d k (k + 1) x = shiftSign R n • C.d (k + n) (k + 1 + n) x := by
  rw [shiftComplex_d]
  rfl

theorem ex_shift (n k : ℤ) (h : Ex C (k + 1 + n)) : Ex (shiftComplex C n) (k + 1) := by
  refine Ex_of_succ _ k fun z hz => ?_
  have hz1 := (shift_d_apply' n (k + 1) z).symm.trans hz
  have hz' : C.d (k + 1 + n) (k + 1 + 1 + n) z = 0 := eq_zero_of_shiftSign_smul n hz1
  obtain ⟨y, hy⟩ := ex_get h (k + n) (k + 1 + 1 + n) (by ring) (by ring) z hz'
  refine ⟨(shiftSign R n • y : C.X (k + n)), (shift_d_apply' n k _).trans ?_⟩
  rw [map_smul, smul_smul, shiftSign_mul_self, one_smul]
  exact hy

theorem ex_unshift (n k m : ℤ) (hm : k + 1 + n = m) (h : Ex (shiftComplex C n) (k + 1)) :
    Ex C m := by
  subst hm
  intro z hz
  have h1 : C.d (k + 1 + n) (k + 1 + 1 + n) z = 0 :=
    d_retarget _ _ _ (by ring) z hz
  have h2 : (shiftComplex C n).d (k + 1) (k + 1 + 1) z = 0 := by
    refine (shift_d_apply' n (k + 1) z).trans ?_
    rw [h1, smul_zero]
  obtain ⟨y, hy⟩ := ex_get h k (k + 1 + 1) rfl rfl z h2
  have hy' := (shift_d_apply' n k y).symm.trans hy
  refine exact_mk (k + n) _ (by ring) z (shiftSign R n • (show C.X (k + n) from y)) ?_
  rw [map_smul]
  exact hy'

theorem exact_of_injective_homology (f : V ⟶ T) (i a : ℤ) (ha : a + 1 = i)
    (hf : Function.Injective (HomologicalComplex.homologyMap f i)) (z : V.X i)
    (hz : V.d i (i + 1) z = 0) (b : T.X a) (hb : T.d a i b = f.f i z) :
    ∃ z0 : V.X a, V.d a i z0 = z := by
  obtain rfl : a = i - 1 := by omega
  obtain ⟨c, hc⟩ := exists_cycle i z hz
  have h0 : HomologicalComplex.homologyMap f i (V.homologyπ i c) = 0 := by
    rw [map_homologyπ]
    refine (homologyπ_eq_zero_iff i _).2 ⟨b, ?_⟩
    rw [iCycles_map, hc]
    exact hb
  have h1 : V.homologyπ i c = 0 := hf (h0.trans (map_zero _).symm)
  obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff i c).1 h1
  exact ⟨y, hy.trans hc⟩

theorem exact_of_surjective_homology (f : V ⟶ T) (i a : ℤ) (ha : a + 1 = i)
    (hf : Function.Surjective (HomologicalComplex.homologyMap f i)) (z : T.X i)
    (hz : T.d i (i + 1) z = 0) :
    ∃ w : V.X i, V.d i (i + 1) w = 0 ∧ ∃ t : T.X a, z = f.f i w + T.d a i t := by
  obtain rfl : a = i - 1 := by omega
  obtain ⟨c, hc⟩ := exists_cycle i z hz
  obtain ⟨v, hv⟩ := hf (T.homologyπ i c)
  obtain ⟨c', rfl⟩ := homologyπ_surjective i v
  rw [map_homologyπ] at hv
  have h0 : T.homologyπ i (c - HomologicalComplex.cyclesMap f i c') = 0 := by
    rw [map_sub, hv, sub_self]
  obtain ⟨t, ht⟩ := (homologyπ_eq_zero_iff i _).1 h0
  refine ⟨V.iCycles i c', d_iCycles_apply _ _ _, t, ?_⟩
  rw [map_sub, hc, iCycles_map] at ht
  rw [ht]
  abel

variable (u : V ⟶ T)

theorem cone_exact_of (q : ℤ)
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
    fun x => ConcreteCategory.congr_hom (u.comm (q + 1) (q + 1 + 1)) x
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
  refine cone_exact_of u q (fun a ha b hb => ?_) (fun z hz => ?_)
  · refine exact_of_injective_homology u (q + 1 + 1) (q + 1) rfl (h _).1 a ha (-b) ?_
    rw [map_neg, neg_eq_iff_add_eq_zero]
    exact (add_comm _ _).trans hb
  · exact exact_of_surjective_homology u (q + 1) q rfl (h _).2 z hz

theorem cone_ex_low (q : ℤ) (hV : Ex V (q + 1 + 1)) (hT : Ex T (q + 1)) :
    Ex (HA.cone u) (q + 1) := by
  refine cone_exact_of u q (fun a ha _ _ => ?_) (fun z hz => ?_)
  · exact ex_get hV (q + 1) _ rfl rfl a ha
  · obtain ⟨t, ht⟩ := ex_get hT q _ rfl rfl z hz
    exact ⟨0, map_zero _, t, by rw [map_zero, zero_add, ht]⟩

end ConeHelpers

/-! ## Short exact sequences and filtrations -/

theorem acyclicAt_of_ses {R : Type} [CommRing R] {A B C : ComplexOf R} (u : A ⟶ B) (v : B ⟶ C)
    (inj : ∀ i, Function.Injective (u.f i)) (ex : ∀ i, Function.Exact (u.f i) (v.f i))
    (surj : ∀ i, Function.Surjective (v.f i)) (q : ℤ) (hA : AcyclicAt A q)
    (hC : AcyclicAt C q) : AcyclicAt B q := by
  intro z hz
  have commu : ∀ (i j : ℤ) (a : A.X i), B.d i j (u.f i a) = u.f j (A.d i j a) := fun i j a =>
    ConcreteCategory.congr_hom (u.comm i j) a
  have commv : ∀ (i j : ℤ) (b : B.X i), C.d i j (v.f i b) = v.f j (B.d i j b) := fun i j b =>
    ConcreteCategory.congr_hom (v.comm i j) b
  have h1 : C.d q (q+1) (v.f q z) = 0 := by rw [commv, hz, map_zero]
  obtain ⟨c, hc⟩ := hC _ h1
  obtain ⟨b, hb⟩ := surj (q-1) c
  have h2 : v.f q (z - B.d (q-1) q b) = 0 := by rw [map_sub, ← commv, hb, hc, sub_self]
  obtain ⟨a, ha⟩ := (ex q _).1 h2
  have h3 : A.d q (q+1) a = 0 := by
    apply inj (q+1)
    have dd : B.d q (q+1) (B.d (q-1) q b) = 0 :=
      ConcreteCategory.congr_hom (B.d_comp_d (q-1) q (q+1)) b
    rw [← commu, ha, map_sub, hz, dd, sub_zero, map_zero]
  obtain ⟨a', ha'⟩ := hA a h3
  refine ⟨b + u.f (q-1) a', ?_⟩
  rw [map_add, commu, ha', ha]
  abel

theorem acyclicAt_filtration {R X : Type} [CommRing R] [TopologicalSpace X] {F : KComplex R X}
    {n : ℕ} (P : KFiltration F n) (K : KSet X) (q : ℤ)
    (h : ∀ j, AcyclicAt ((P.graded j).obj K) q) : AcyclicAt (F.obj K) q := by
  have key : ∀ j : Fin (n+1), AcyclicAt ((P.stage j).obj K) q := by
    intro j
    induction j using Fin.induction with
    | zero =>
      intro z _
      haveI := P.start K q
      exact ⟨0, Subsingleton.elim _ _⟩
    | succ j ih =>
      exact acyclicAt_of_ses ((P.inc j).app K) ((P.proj j).app K)
        (fun i => (P.exactStep j K i).1) (fun i => (P.exactStep j K i).2.1)
        (fun i => (P.exactStep j K i).2.2) q ih (h j)
  have e := key (Fin.last n)
  rwa [P.finish] at e

/-! ## Pushforward of a presheaf along a closed inclusion -/

section Push
variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {Z : Set X} (hZ : IsClosed Z)

/-- `K ∩ Z`. -/
def preK (K : KSet X) : KSet Z :=
  ⟨Subtype.val ⁻¹' K.1, Subtype.isCompact_iff.mpr (by
    rw [Subtype.image_preimage_coe]
    exact K.2.inter_left hZ)⟩

/-- The pushforward of a presheaf on the closed subset `Z`. -/
def pushK (F : KComplex R Z) : KComplex R X where
  obj K := F.obj (preK hZ K)
  res K L h := F.res (preK hZ K) (preK hZ L) (fun _ hx => h hx)
  res_id _ := F.res_id _
  res_comp _ _ _ h k := F.res_comp _ _ _ (fun _ hx => h hx) (fun _ hx => k hx)

theorem exists_nbhd_preK (K : KSet X) (W : Set X) (hW : IsOpen W) (hKW : K.1 ⊆ W) (L' : KSet Z)
    (h : (preK hZ K).1 ⊆ interior L'.1) :
    ∃ L : KSet X, K.1 ⊆ interior L.1 ∧ L.1 ⊆ W ∧ (preK hZ L).1 ⊆ interior L'.1 := by
  obtain ⟨V, hV, hVZ⟩ := isOpen_induced_iff.mp (isOpen_interior : IsOpen (interior L'.1))
  have hK : K.1 ⊆ W ∩ (V ∪ Zᶜ) := fun x hx => by
    refine ⟨hKW hx, ?_⟩
    by_cases hz : x ∈ Z
    · left
      have : (⟨x, hz⟩ : Z) ∈ interior L'.1 := h hx
      rw [← hVZ] at this
      exact this
    · exact Or.inr hz
  obtain ⟨L, hL, hKL, hLV⟩ := exists_compact_between K.2
    (hW.inter (hV.union hZ.isOpen_compl)) hK
  refine ⟨⟨L, hL⟩, hKL, hLV.trans Set.inter_subset_left, fun z hz => ?_⟩
  rw [← hVZ]
  rcases (hLV hz).2 with h' | h'
  · exact h'
  · exact absurd z.2 h'

theorem resH_resH {Y : Type} [TopologicalSpace Y] (F : KComplex R Y) (i : ℤ) (K L M : KSet Y)
    (h : L.1 ⊆ K.1) (k : M.1 ⊆ L.1) (x : (F.obj K).homology i) :
    resH F i L M k (resH F i K L h x) = resH F i K M (k.trans h) x := by
  have e := F.res_comp K L M h k
  have e' : HomologicalComplex.homologyMap (F.res K L h) i ≫
      HomologicalComplex.homologyMap (F.res L M k) i =
      HomologicalComplex.homologyMap (F.res K M (k.trans h)) i := by
    rw [← HomologicalComplex.homologyMap_comp, e]
  exact ConcreteCategory.congr_hom e' x

theorem homK_pushK (F : KComplex R Z) (hF : homK F) : homK (pushK hZ F) := by
  refine ⟨?_, ?_, ?_⟩
  · have e : preK hZ (⟨∅, isCompact_empty⟩ : KSet X) = ⟨∅, isCompact_empty⟩ :=
      Subtype.ext Set.preimage_empty
    show Acyclic (F.obj (preK hZ ⟨∅, isCompact_empty⟩))
    rw [e]
    exact hF.1
  · intro A B U I hU hI ha hb ia ib n z a b t h1 h2 h3 h4
    have hU' : (preK hZ U).1 = (preK hZ A).1 ∪ (preK hZ B).1 := by
      show Subtype.val ⁻¹' U.1 = Subtype.val ⁻¹' A.1 ∪ Subtype.val ⁻¹' B.1
      rw [hU, Set.preimage_union]
    have hI' : (preK hZ I).1 = (preK hZ A).1 ∩ (preK hZ B).1 := by
      show Subtype.val ⁻¹' I.1 = Subtype.val ⁻¹' A.1 ∩ Subtype.val ⁻¹' B.1
      rw [hI, Set.preimage_inter]
    exact hF.2.1 (preK hZ A) (preK hZ B) (preK hZ U) (preK hZ I) hU' hI'
      (Set.preimage_mono ha) (Set.preimage_mono hb) (Set.preimage_mono ia)
      (Set.preimage_mono ib) n z a b t h1 h2 h3 h4
  · intro K i
    obtain ⟨hs, hi⟩ := hF.2.2 (preK hZ K) i
    refine ⟨fun a => ?_, fun L hL h b hb => ?_⟩
    · obtain ⟨L', hL', h', b, hb⟩ := hs a
      obtain ⟨L, hKL, -, hLL'⟩ := exists_nbhd_preK hZ K Set.univ isOpen_univ
        (Set.subset_univ _) L' hL'
      have hsub : (preK hZ L).1 ⊆ L'.1 := hLL'.trans interior_subset
      have hK' : K.1 ⊆ L.1 := hKL.trans interior_subset
      refine ⟨L, hKL, hK', resH F i L' (preK hZ L) hsub b, ?_⟩
      show resH F i (preK hZ L) (preK hZ K) (Set.preimage_mono hK')
          (resH F i L' (preK hZ L) hsub b) = a
      rw [resH_resH]
      exact hb
    · have hL' : (preK hZ K).1 ⊆ interior (preK hZ L).1 :=
        (Set.preimage_mono hL).trans
          (preimage_interior_subset_interior_preimage continuous_subtype_val)
      obtain ⟨M', hM', g, hg⟩ := hi (preK hZ L) hL' (Set.preimage_mono h) b hb
      obtain ⟨M, hKM, hML, hMM'⟩ := exists_nbhd_preK hZ K (interior L.1) isOpen_interior hL M' hM'
      have hML' : M.1 ⊆ L.1 := hML.trans interior_subset
      have hsub : (preK hZ M).1 ⊆ M'.1 := hMM'.trans interior_subset
      refine ⟨M, hKM, hML', ?_⟩
      show resH F i (preK hZ L) (preK hZ M) (Set.preimage_mono hML') b = 0
      have e := congrArg (resH F i M' (preK hZ M) hsub) hg
      rw [resH_resH, map_zero] at e
      exact e

theorem acyclicAt_pushK_empty (F : KComplex R Z) (hF : homK F) (K : KSet X)
    (hK : ∀ z : Z, z.val ∉ K.1) (i : ℤ) : AcyclicAt ((pushK hZ F).obj K) i := by
  have e : preK hZ K = ⟨∅, isCompact_empty⟩ := Subtype.ext (Set.eq_empty_of_forall_not_mem hK)
  show AcyclicAt (F.obj (preK hZ K)) i
  rw [e]
  exact hF.1 i

theorem pureK_pushK (F : KComplex R Z) (hF : pureK F) : pureK (pushK hZ F) := by
  refine ⟨homK_pushK hZ F hF.1, fun x i hi => ?_, fun x => ?_⟩
  · by_cases hx : x ∈ Z
    · have e : preK hZ (⟨{x}, isCompact_singleton⟩ : KSet X) =
          ⟨{⟨x, hx⟩}, isCompact_singleton⟩ := by
        refine Subtype.ext (Set.ext fun z => ?_)
        show z.val ∈ ({x} : Set X) ↔ z ∈ ({⟨x, hx⟩} : Set Z)
        rw [Set.mem_singleton_iff, Set.mem_singleton_iff, Subtype.ext_iff]
      show Subsingleton ((F.obj (preK hZ ⟨{x}, isCompact_singleton⟩)).homology i)
      rw [e]
      exact hF.2.1 ⟨x, hx⟩ i hi
    · refine subsingleton_of_ex _ (acyclicAt_pushK_empty hZ F hF.1 _ (fun z hz => hx ?_) i)
      rw [← Set.mem_singleton_iff.1 hz]
      exact z.2
  · by_cases hx : x ∈ Z
    · obtain ⟨U, N, hU, hxU, h⟩ := hF.2.2 ⟨x, hx⟩
      obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.mp hU
      refine ⟨V ∪ Zᶜ, N, hV.union hZ.isOpen_compl, Or.inl ?_, fun K hK i hi => ?_⟩
      · rw [← hVU] at hxU
        exact hxU
      · refine h (preK hZ K) (fun z hz => ?_) i hi
        rw [← hVU]
        rcases hK hz with h' | h'
        · exact h'
        · exact absurd z.2 h'
    · refine ⟨Zᶜ, 0, hZ.isOpen_compl, hx, fun K hK i _ => ?_⟩
      exact subsingleton_of_ex _ (acyclicAt_pushK_empty hZ F hF.1 K (fun z hz => hK hz z.2) i)

end Push

/-! ## Quasi-isomorphisms of homotopy `K`-sheaves from stalks -/

/-- A map of pure homotopy `K`-sheaves which is bijective on the cohomology of all stalks is a
quasi-isomorphism on every compactum. -/
theorem bijective_of_pure_stalks {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {F G : KComplex R X} (u : KArrow F G) (hF : pureK F) (hG : pureK G)
    (hstalk : ∀ (x : X) (i : ℤ), Function.Bijective
      (HomologicalComplex.homologyMap (u.app ⟨{x}, isCompact_singleton⟩) i))
    (K : KSet X) (i : ℤ) :
    Function.Bijective (HomologicalComplex.homologyMap (u.app K) i) := by
  have hC : homK (kCone u) :=
    (ImplicitAtlas.Full.XP.mv_proved (R := R) (X := X)).2.1 u hF.1 hG.1
  have low : ∀ (H : KComplex R X), pureK H → ∀ (L : KSet X) (j : ℤ), j < 0 → Ex (H.obj L) j := by
    intro H hH L j hj
    haveI := ImplicitAtlas.Full.HA.strongLower_of_pureK H hH L j hj
    exact ex_of_subsingleton _
  have acyc : ∀ (j : ℤ) (L : KSet X), Ex ((kCone u).obj L) j := by
    intro j L
    have hC' : homK (objectwiseShift (kCone u) (j + 1)) :=
      ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R X _ (j + 1) hC
    have hpure : pureK (objectwiseShift (kCone u) (j + 1)) := by
      refine ⟨hC', fun x k _ => ?_, fun x => ?_⟩
      · obtain ⟨k', rfl⟩ : ∃ k' : ℤ, k = k' + 1 := ⟨k - 1, by ring⟩
        exact subsingleton_of_ex _ (ex_shift (j + 1) k' (cone_ex_qis _ (hstalk x) _))
      · refine ⟨Set.univ, -(j + 1) - 3, isOpen_univ, Set.mem_univ _, fun L _ k hk => ?_⟩
        obtain ⟨k', rfl⟩ : ∃ k' : ℤ, k = k' + 1 := ⟨k - 1, by ring⟩
        obtain ⟨q, hq⟩ : ∃ q : ℤ, k' + 1 + (j + 1) = q + 1 := ⟨k' + (j + 1), by ring⟩
        have h1 : Ex (HA.cone (u.app L)) (q + 1) :=
          cone_ex_low _ q (low F hF L _ (by omega)) (low G hG L _ (by omega))
        rw [← hq] at h1
        exact subsingleton_of_ex _ (ex_shift (j + 1) k' h1)
    have := ImplicitAtlas.Full.HA.strongLower_of_pureK _ hpure L (-2 + 1) (by norm_num)
    exact ex_unshift (j + 1) (-2) j (by ring) (ex_of_subsingleton (h := this) _)
  refine bijective_homologyMap_of (u.app K) i (fun a ha hb => ?_) (fun z hz => ?_)
  · exact cone_inj (u.app K) (i - 2) (i - 1) i (i + 1) (by ring) (by ring) rfl
      (acyc _ K) a ha hb
  · exact cone_surj (u.app K) (i - 1) i (i + 1) (by ring) rfl (acyc _ K) z hz

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
