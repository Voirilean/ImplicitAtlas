import ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf.Support
import ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf.Local
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Result

/-!
# The two-chart model is a homotopy `K`-sheaf with a lower cohomological bound

Pardon §2.3.5 and Appendix A: the compact-support model of the two-chart cone is the cone of an
arrow between direct sums of relative chains cut to supports; each summand is a homotopy
`K`-sheaf (Lemma A.6.3), cones and sums preserve this (Appendix A.2), and the local Euclidean
structure of the five spaces bounds the cohomology from below.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.PhaseOne ImplicitAtlas.Full
open ImplicitAtlas.PhaseOne.PairModel
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Cones -/

section Cone

variable {F G : CochainComplex (ModuleCat.{0} ℚ) ℤ} (u : F ⟶ G)

def coneComp (n : ℤ) : (HA.cone u).X n ≅ (CochainComplex.mappingCone u).X n where
  hom := ModuleCat.ofHom (LinearMap.coprod
    ((CochainComplex.mappingCone.inl u).v (n+1) n (by omega)).hom
    ((CochainComplex.mappingCone.inr u).f n).hom)
  inv := ModuleCat.ofHom (LinearMap.prod
    ((CochainComplex.mappingCone.fst u).1.v n (n+1) rfl).hom
    ((CochainComplex.mappingCone.snd u).v n n (add_zero n)).hom)
  hom_inv_id := by
    have h1 : ∀ a, (CochainComplex.mappingCone.fst u).1.v n (n+1) rfl
        ((CochainComplex.mappingCone.inl u).v (n+1) n (by omega) a) = a := fun a =>
      ConcreteCategory.congr_hom (CochainComplex.mappingCone.inl_v_fst_v u (n+1) n (by omega)) a
    have h2 : ∀ a, (CochainComplex.mappingCone.snd u).v n n (add_zero n)
        ((CochainComplex.mappingCone.inl u).v (n+1) n (by omega) a) = 0 := fun a =>
      ConcreteCategory.congr_hom (CochainComplex.mappingCone.inl_v_snd_v u (n+1) n (by omega)) a
    have h3 : ∀ b, (CochainComplex.mappingCone.fst u).1.v n (n+1) rfl
        ((CochainComplex.mappingCone.inr u).f n b) = 0 := fun b =>
      ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_fst_v u n (n+1) rfl) b
    have h4 : ∀ b, (CochainComplex.mappingCone.snd u).v n n (add_zero n)
        ((CochainComplex.mappingCone.inr u).f n b) = b := fun b =>
      ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_snd_v u n) b
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_
    · show (CochainComplex.mappingCone.fst u).1.v n (n+1) rfl
        ((CochainComplex.mappingCone.inl u).v (n+1) n (by omega) a +
          (CochainComplex.mappingCone.inr u).f n b) = a
      rw [map_add, h1, h3, add_zero]
    · show (CochainComplex.mappingCone.snd u).v n n (add_zero n)
        ((CochainComplex.mappingCone.inl u).v (n+1) n (by omega) a +
          (CochainComplex.mappingCone.inr u).f n b) = b
      rw [map_add, h2, h4, zero_add]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have ht := ConcreteCategory.congr_hom (CochainComplex.mappingCone.id_X u n (n+1) rfl) x
    exact ht

def coneIso : HA.cone u ≅ CochainComplex.mappingCone u :=
  HomologicalComplex.Hom.isoOfComponents (coneComp u) (fun i j (hij : i + 1 = j) => by
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    have hd : (HA.cone u).d i (i+1) = HA.coneD u i := CochainComplex.of_d _ _ _ i
    rw [hd]
    have h1 : (CochainComplex.mappingCone u).d i (i+1)
        ((CochainComplex.mappingCone.inl u).v (i+1) i (by omega) a) =
        (CochainComplex.mappingCone.inr u).f (i+1) (u.f (i+1) a) -
          (CochainComplex.mappingCone.inl u).v (i+1+1) (i+1) (by omega)
            (F.d (i+1) (i+1+1) a) :=
      ConcreteCategory.congr_hom
        (CochainComplex.mappingCone.inl_v_d u (i+1) i (i+1+1) (by omega) (by omega)) a
    have h2 : (CochainComplex.mappingCone u).d i (i+1)
        ((CochainComplex.mappingCone.inr u).f i b) =
        (CochainComplex.mappingCone.inr u).f (i+1) (G.d i (i+1) b) :=
      ConcreteCategory.congr_hom ((CochainComplex.mappingCone.inr u).comm i (i+1)) b
    show (CochainComplex.mappingCone u).d i (i+1)
        ((CochainComplex.mappingCone.inl u).v (i+1) i (by omega) a +
          (CochainComplex.mappingCone.inr u).f i b) =
      (CochainComplex.mappingCone.inl u).v (i+1+1) (i+1) (by omega)
          (HA.shiftSign ℚ 1 • F.d (i+1) (i+1+1) a) +
        (CochainComplex.mappingCone.inr u).f (i+1) (u.f (i+1) a + G.d i (i+1) b)
    rw [map_add, h1, h2, HA.shiftSign_one, neg_one_smul, map_neg, map_add]
    abel)

theorem acy_succ (C : CochainComplex (ModuleCat.{0} ℚ) ℤ) (m : ℤ)
    (h : ∀ z : C.X (m+1), C.d (m+1) (m+1+1) z = 0 → ∃ y : C.X m, C.d m (m+1) y = z) :
    HA.AcyclicAt C (m+1) := by
  intro z hz
  have key : ∀ k : ℤ, k = m → ∃ y : C.X k, C.d k (m+1) y = z := fun k hk => by
    subst hk
    exact h z hz
  exact key (m+1-1) (by omega)

theorem cone_acy (i : ℤ) (hF : HA.AcyclicAt F (i+1)) (hG : HA.AcyclicAt G i) :
    HA.AcyclicAt (HA.cone u) i := by
  obtain ⟨m, rfl⟩ : ∃ m : ℤ, i = m+1 := ⟨i-1, by omega⟩
  apply acy_succ
  rintro ⟨a, b⟩ hz
  have hd : ∀ j, (HA.cone u).d j (j+1) = HA.coneD u j := fun j => CochainComplex.of_d _ _ _ j
  have hz' : HA.coneD u (m+1) (a, b) = 0 := by
    rw [← hd]
    exact hz
  rw [HA.coneD_apply] at hz'
  have ha0 : F.d (m+1+1) (m+1+1+1) a = 0 := by
    have := congrArg Prod.fst hz'
    change HA.shiftSign ℚ 1 • F.d (m+1+1) (m+1+1+1) a = 0 at this
    rwa [HA.shiftSign_one, neg_one_smul, neg_eq_zero] at this
  have hb0 : u.f (m+1+1) a + G.d (m+1) (m+1+1) b = 0 := congrArg Prod.snd hz'
  obtain ⟨c, hc⟩ := PCGluing.ex_get hF (m+1) (m+1+1+1) rfl rfl a ha0
  have hbc : G.d (m+1) (m+1+1) (b + u.f (m+1) c) = 0 := by
    have e : G.d (m+1) (m+1+1) (u.f (m+1) c) = u.f (m+1+1) a := by
      rw [← hc]
      exact ConcreteCategory.congr_hom (u.comm (m+1) (m+1+1)) c
    rw [map_add, e, ← hb0]
    exact add_comm _ _
  obtain ⟨e, he⟩ := PCGluing.ex_get hG m (m+1+1) rfl rfl (b + u.f (m+1) c) hbc
  have key : HA.coneD u m (-c, e) = (a, b) := by
    rw [HA.coneD_apply]
    refine Prod.ext ?_ ?_
    · show HA.shiftSign ℚ 1 • F.d (m+1) (m+1+1) (-c) = a
      rw [HA.shiftSign_one, neg_one_smul, map_neg, neg_neg, hc]
    · show u.f (m+1) (-c) + G.d m (m+1) e = b
      rw [map_neg, he]
      abel
  refine ⟨(-c, e), ?_⟩
  rw [hd]
  exact key

end Cone

/-! ## Degrees -/

instance isRelIff_chainIndex (m : ℤ) : (chainIndex m).IsRelIff :=
  ⟨fun i j h => by
    have h' : m - (i : ℤ) + 1 = m - (j : ℤ) := h
    show j + 1 = i
    omega⟩

theorem cut_acy {Y : Type} [TopologicalSpace Y] (n : ℕ) (hY : Loc n Y) (Q : Set Y)
    (hQ : IsOpen Q) (M q : ℤ) (hq : q + (n+2 : ℕ) ≤ M) :
    HA.AcyclicAt ((chainRegrade M).obj (relativeChains Q)) q := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = M - q := ⟨(M - q).toNat, Int.toNat_of_nonneg (by omega)⟩
  have hk' : (chainIndex M).f k = q := by
    show M - (k : ℤ) = q
    omega
  have hs : Subsingleton ↥((relativeChains Q).homology k) :=
    PairVanish.proved.2 ℚ n Y hY Q hQ k (by omega)
  have e := HomologicalComplex.extendHomologyIso (relativeChains Q) (chainIndex M) hk'
  have : Subsingleton ↥(((chainRegrade M).obj (relativeChains Q)).homology q) :=
    ((forget (ModuleCat.{0} ℚ)).mapIso e).toEquiv.subsingleton
  exact PCGluing.ex_of_subsingleton q

/-! ## The five summands -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X Bool d)

/-- The point of `X` under a point of a chart whose obstruction coordinates vanish. -/
def foot (I : Finset Bool) : C(↥(extraZero A.charts ∅ I), X) :=
  ⟨fun y => A.base.symm (A.transitions.psi ∅ I (Finset.empty_subset I) y).val,
    A.base.symm.continuous.comp
      (continuous_subtype_val.comp (A.transitions.psi ∅ I (Finset.empty_subset I)).continuous)⟩

theorem over_iff (I : Finset Bool) (K : KSet X) (y : A.charts.space I)
    (hy : y ∈ extraZero A.charts ∅ I) : over A I K y ↔ foot A I ⟨y, hy⟩ ∈ K.1 := by
  constructor
  · rintro ⟨x, hx, _, z, e⟩
    have : foot A I ⟨y, hy⟩ = x := by
      show A.base.symm _ = x
      rw [e, A.base.symm_apply_apply]
    rwa [this]
  · intro h
    exact ⟨_, h, Finset.empty_subset I, hy, (A.base.apply_symm_apply _).symm⟩

theorem piece (M : ℤ) (I : Finset Bool) {Y : Type} [TopologicalSpace Y]
    (pt : C(Y, A.charts.space I)) (B : Set Y) (hB : IsOpen B)
    (hpt : ∀ y ∈ Bᶜ, pt y ∈ extraZero A.charts ∅ I) (S : KSet X → Set Y)
    (hS : ∀ K, S K = {y | over A I K (pt y)})
    (hmono : ∀ K L : KSet X, L.1 ⊆ K.1 → B ∪ (S K)ᶜ ⊆ B ∪ (S L)ᶜ) :
    (cutK M B S hmono).isHomotopyKSheaf ∧ ∀ K, IsOpen (B ∪ (S K)ᶜ) := by
  let φ : C(↥Bᶜ, X) := (foot A I).comp
    ⟨fun y => ⟨pt y.1, hpt y.1 y.2⟩, (pt.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hφ : ∀ (K : KSet X) (y : ↥Bᶜ), y.1 ∈ S K ↔ φ y ∈ K.1 := fun K y => by
    rw [hS]
    exact over_iff A I K (pt y.1) (hpt y.1 y.2)
  refine ⟨cutK_ksheaf M B φ S hφ hmono hB, fun K => ?_⟩
  rw [← compl_zset B φ S hφ K]
  exact (hB.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _
    (K.2.isClosed.preimage φ.continuous)).isOpen_compl

abbrev POne : KPresheaf X :=
  cutK (pairShift A) (baseOne A) (suppOne A) (fun _ _ h => setOne_mono A h)
abbrev PZero : KPresheaf X :=
  cutK (pairShift A) (baseZero A) (suppZero A) (fun _ _ h => setZero_mono A h)
abbrev PLeft : KPresheaf X :=
  cutK (pairShift A) (baseLeft A) (suppLeft A) (fun _ _ h => setLeft_mono A h)
abbrev PMid : KPresheaf X :=
  cutK (pairShift A) (baseMid A) (suppMid A) (fun _ _ h => setMid_mono A h)
abbrev PRight : KPresheaf X :=
  cutK (pairShift A) (baseRight A) (suppRight A) (fun _ _ h => setRight_mono A h)

omit [CompactSpace X] [T2Space X] in
theorem open_ne_zero {Z : Type} [TopologicalSpace Z] {a b : ℕ} (f : Z → VFC.Rn a × VFC.Rn b)
    (hf : Continuous f) : IsOpen {x | f x ≠ 0} := by
  have e : {x | f x ≠ 0} = {x | ‖(f x).1‖ ≠ 0} ∪ {x | ‖(f x).2‖ ≠ 0} := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, ne_eq, norm_eq_zero, Prod.ext_iff, Prod.fst_zero,
      Prod.snd_zero, not_and_or]
  rw [e]
  exact (isOpen_ne.preimage (continuous_norm.comp (continuous_fst.comp hf))).union
    (isOpen_ne.preimage (continuous_norm.comp (continuous_snd.comp hf)))

theorem open_baseOne : IsOpen (baseOne A) :=
  open_ne_zero _ ((obstruction (pairCoord A false) (pairCoord A true)).continuous.comp
    (atOne (pairCoord A false) (pairCoord A true)).continuous)
theorem open_baseZero : IsOpen (baseZero A) :=
  open_ne_zero _ ((obstruction (pairCoord A false) (pairCoord A true)).continuous.comp
    (atZero (pairCoord A false) (pairCoord A true)).continuous)
theorem open_baseLeft : IsOpen (baseLeft A) := open_ne_zero _ (pairP A).continuous
theorem open_baseMid : IsOpen (baseMid A) :=
  open_ne_zero _ (obstruction (pairCoord A false) (pairCoord A true)).continuous
theorem open_baseRight : IsOpen (baseRight A) := open_ne_zero _ (pairQ A).continuous

theorem piece_One : (POne A).isHomotopyKSheaf ∧ ∀ K, IsOpen (setOne A K) :=
  piece A (pairShift A) Finset.univ
    ⟨fun x => x.1.val, continuous_subtype_val.comp continuous_fst⟩ (baseOne A) (open_baseOne A)
    (fun x hx => by
      have h0 : obstruction (pairCoord A false) (pairCoord A true)
          (atOne (pairCoord A false) (pairCoord A true) x) = 0 := not_not.mp hx
      exact extraZero_univ A x.1.val (congrArg Prod.fst h0) x.1.property)
    (suppOne A) (fun _ => rfl) (fun _ _ h => setOne_mono A h)

theorem piece_Zero : (PZero A).isHomotopyKSheaf ∧ ∀ K, IsOpen (setZero A K) :=
  piece A (pairShift A) Finset.univ
    ⟨fun x => x.2.val, continuous_subtype_val.comp continuous_snd⟩ (baseZero A) (open_baseZero A)
    (fun x hx => by
      have h0 : obstruction (pairCoord A false) (pairCoord A true)
          (atZero (pairCoord A false) (pairCoord A true) x) = 0 := not_not.mp hx
      exact extraZero_univ A x.2.val x.2.property (congrArg Prod.snd h0))
    (suppZero A) (fun _ => rfl) (fun _ _ h => setZero_mono A h)

theorem piece_Left : (PLeft A).isHomotopyKSheaf ∧ ∀ K, IsOpen (setLeft A K) :=
  piece A (pairShift A) {false}
    ⟨fun x => x.1, continuous_fst⟩ (baseLeft A) (open_baseLeft A)
    (fun x hx => by
      have h0 : pairP A x = 0 := not_not.mp hx
      exact extraZero_single A false x.1 (congrArg Prod.fst h0))
    (suppLeft A) (fun _ => rfl) (fun _ _ h => setLeft_mono A h)

theorem piece_Right : (PRight A).isHomotopyKSheaf ∧ ∀ K, IsOpen (setRight A K) :=
  piece A (pairShift A) {true}
    ⟨fun x => x.2, continuous_snd⟩ (baseRight A) (open_baseRight A)
    (fun x hx => by
      have h0 : pairQ A x = 0 := not_not.mp hx
      exact extraZero_single A true x.2 (congrArg Prod.snd h0))
    (suppRight A) (fun _ => rfl) (fun _ _ h => setRight_mono A h)

theorem piece_Mid : (PMid A).isHomotopyKSheaf ∧ ∀ K, IsOpen (setMid A K) :=
  piece A (pairShift A) Finset.univ
    ⟨fun x => x.val.2.2, continuous_snd.comp (continuous_snd.comp continuous_subtype_val)⟩ (baseMid A) (open_baseMid A)
    (fun y hy => by
      have h0 : obstruction (pairCoord A false) (pairCoord A true) y = 0 := not_not.mp hy
      have hu : y.val.1.1 = 0 := congrArg Prod.fst h0
      have hv : y.val.1.2 = 0 := congrArg Prod.snd h0
      have h1 : pairCoord A false y.val.2.2 = 0 := by
        rw [y.property.1, hu, smul_zero]
      have h2 : pairCoord A true y.val.2.2 = 0 := by
        rw [y.property.2, hv, smul_zero]
      exact extraZero_univ A y.val.2.2 h1 h2)
    (suppMid A) (fun _ => rfl) (fun _ _ h => setMid_mono A h)

/-! ## Source, target and cone -/

def srcM : KPresheaf X where
  obj K := (chainRegrade (pairShift A)).obj (srcK A K)
  res _ _ h := aReg A h
  res_id K := aReg_refl A K
  res_comp _ _ _ h g := aReg_comp A h g

def tgtM : KPresheaf X where
  obj K := (chainRegrade (pairShift A)).obj (tgtK A K)
  res _ _ h := bReg A h
  res_id K := bReg_refl A K
  res_comp _ _ _ h g := bReg_comp A h g

instance additive_chainRegrade (m : ℤ) : (chainRegrade m).Additive := by
  unfold chainRegrade
  infer_instance

instance biprod_chainRegrade (m : ℤ) : PreservesBinaryBiproducts (chainRegrade m) :=
  preservesBinaryBiproducts_of_preservesBiproducts _

theorem mapBiprod_inv_natural {P Q R S : ChainComplex (ModuleCat.{0} ℚ) ℕ} (m : ℤ)
    (f : P ⟶ R) (g : Q ⟶ S) :
    biprod.map ((chainRegrade m).map f) ((chainRegrade m).map g) ≫
        ((chainRegrade m).mapBiprod R S).inv =
      ((chainRegrade m).mapBiprod P Q).inv ≫ (chainRegrade m).map (biprod.map f g) := by
  apply biprod.hom_ext' <;> simp [← CategoryTheory.Functor.map_comp]

def srcIso (K : KSet X) : (prodK (POne A) (PZero A)).obj K ≅ (srcM A).obj K :=
  ((chainRegrade (pairShift A)).mapBiprod (relativeChains (setOne A K))
    (relativeChains (setZero A K))).symm

def tgtIso (K : KSet X) : (prodK (PLeft A) (prodK (PMid A) (PRight A))).obj K ≅ (tgtM A).obj K :=
  biprod.mapIso (Iso.refl _) ((chainRegrade (pairShift A)).mapBiprod
    (relativeChains (setMid A K)) (relativeChains (setRight A K))).symm ≪≫
  ((chainRegrade (pairShift A)).mapBiprod (relativeChains (setLeft A K))
    (biprod (relativeChains (setMid A K)) (relativeChains (setRight A K)))).symm

theorem ksheaf_src : (srcM A).isHomotopyKSheaf := by
  refine ksheaf_of_iso _ _ (srcIso A) (fun K L h => ?_)
    (ksheaf_prod _ _ (piece_One A).1 (piece_Zero A).1)
  exact mapBiprod_inv_natural (pairShift A) _ _

theorem tgt_natural {P Q R P' Q' R' : ChainComplex (ModuleCat.{0} ℚ) ℕ} (m : ℤ)
    (f : P ⟶ P') (g : Q ⟶ Q') (k : R ⟶ R') :
    biprod.map ((chainRegrade m).map f)
        (biprod.map ((chainRegrade m).map g) ((chainRegrade m).map k)) ≫
      (biprod.map (𝟙 _) ((chainRegrade m).mapBiprod Q' R').inv ≫
        ((chainRegrade m).mapBiprod P' (biprod Q' R')).inv) =
    (biprod.map (𝟙 _) ((chainRegrade m).mapBiprod Q R).inv ≫
        ((chainRegrade m).mapBiprod P (biprod Q R)).inv) ≫
      (chainRegrade m).map (biprod.map f (biprod.map g k)) := by
  have h1 : biprod.map ((chainRegrade m).map f)
        (biprod.map ((chainRegrade m).map g) ((chainRegrade m).map k)) ≫
      biprod.map (𝟙 _) ((chainRegrade m).mapBiprod Q' R').inv =
      biprod.map (𝟙 _) ((chainRegrade m).mapBiprod Q R).inv ≫
        biprod.map ((chainRegrade m).map f) ((chainRegrade m).map (biprod.map g k)) := by
    apply biprod.hom_ext'
    · simp
    · rw [biprod.inr_map_assoc, biprod.inr_map, biprod.inr_map_assoc, biprod.inr_map,
        ← Category.assoc, mapBiprod_inv_natural, Category.assoc]
  rw [← Category.assoc, h1, Category.assoc, mapBiprod_inv_natural, Category.assoc]

theorem ksheaf_tgt : (tgtM A).isHomotopyKSheaf := by
  refine ksheaf_of_iso _ _ (tgtIso A) (fun K L h => ?_)
    (ksheaf_prod _ _ (piece_Left A).1 (ksheaf_prod _ _ (piece_Mid A).1 (piece_Right A).1))
  exact tgt_natural (pairShift A) _ _ _

def arrowM : HA.KArrow (PCGluing.toHA (srcM A)) (PCGluing.toHA (tgtM A)) :=
  ⟨fun K => arrowReg A K, fun _ _ h => (res_square A h).symm⟩

def coneP : KPresheaf X where
  obj := (HA.kCone (arrowM A)).obj
  res := (HA.kCone (arrowM A)).res
  res_id := (HA.kCone (arrowM A)).res_id
  res_comp := (HA.kCone (arrowM A)).res_comp

theorem ksheaf_cone : (coneP A).isHomotopyKSheaf := by
  apply PCGluing.isHomotopyKSheaf_of
  exact (ImplicitAtlas.Full.XP.descent_proved (R := ℚ) (X := X)).2.1 (arrowM A)
    (PCGluing.homK_of _ (ksheaf_src A)) (PCGluing.homK_of _ (ksheaf_tgt A))

theorem ksheaf_model (h : Proto A) : (pairModel A h).isHomotopyKSheaf := by
  refine ksheaf_of_iso (coneP A) (pairModel A h) (fun K => coneIso (arrowReg A K))
    (fun K L hKL => ?_) (ksheaf_cone A)
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b⟩
  show (CochainComplex.mappingCone.inl (arrowReg A L)).v (n+1) n (by omega)
        ((aReg A hKL).f (n+1) a) +
      (CochainComplex.mappingCone.inr (arrowReg A L)).f n ((bReg A hKL).f n b) =
    (resMap A hKL).f n
      ((CochainComplex.mappingCone.inl (arrowReg A K)).v (n+1) n (by omega) a +
        (CochainComplex.mappingCone.inr (arrowReg A K)).f n b)
  have h1 : (resMap A hKL).f n
      ((CochainComplex.mappingCone.inl (arrowReg A K)).v (n+1) n (by omega) a) =
      (CochainComplex.mappingCone.inl (arrowReg A L)).v (n+1) n (by omega)
        ((aReg A hKL).f (n+1) a) :=
    ConcreteCategory.congr_hom (inl_v_coneMap (arrowReg A K) (arrowReg A L) (aReg A hKL)
      (bReg A hKL) (res_square A hKL) (n+1) n (by omega)) a
  have h2 : (resMap A hKL).f n ((CochainComplex.mappingCone.inr (arrowReg A K)).f n b) =
      (CochainComplex.mappingCone.inr (arrowReg A L)).f n ((bReg A hKL).f n b) :=
    ConcreteCategory.congr_hom (inr_f_coneMap (arrowReg A K) (arrowReg A L) (aReg A hKL)
      (bReg A hKL) (res_square A hKL) n) b
  rw [map_add, h1, h2]

theorem lower (h : Proto A) (K : KSet X) (i : ℤ)
    (hi : i ≤ pairShift A - (nbound A : ℤ) - 3) : (pairModel A h).vanishes K i := by
  have hsrc : (i+1) + ((nbound A + 2 : ℕ) : ℤ) ≤ pairShift A := by
    push_cast
    omega
  have htgt : i + ((nbound A + 2 : ℕ) : ℤ) ≤ pairShift A := by
    push_cast
    omega
  refine acy_iso (coneIso (arrowReg A K)) i (cone_acy (arrowReg A K) i ?_ ?_)
  · exact acy_iso (srcIso A K) (i+1) (acy_biprod (i+1)
      (cut_acy _ (loc_One A h) _ ((piece_One A).2 K) _ _ hsrc)
      (cut_acy _ (loc_Zero A h) _ ((piece_Zero A).2 K) _ _ hsrc))
  · exact acy_iso (tgtIso A K) i (acy_biprod i
      (cut_acy _ (loc_Left A h) _ ((piece_Left A).2 K) _ _ htgt)
      (acy_biprod i (cut_acy _ (loc_Mid A h) _ ((piece_Mid A).2 K) _ _ htgt)
        (cut_acy _ (loc_Right A h) _ ((piece_Right A).2 K) _ _ htgt)))

theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
      (A : Atlas X Bool d) (h : Proto A),
      (pairModel A h).isHomotopyKSheaf ∧
      ∀ x : X, ∃ (U : Set X) (N : ℤ), IsOpen U ∧ x ∈ U ∧
        ∀ (K : KSet X), K.1 ⊆ U → ∀ i : ℤ, i ≤ N → (pairModel A h).vanishes K i := by
  intro X _ _ _ d A h
  exact ⟨ksheaf_model A h, fun x => ⟨Set.univ, pairShift A - (nbound A : ℤ) - 3, isOpen_univ,
    Set.mem_univ _, fun K _ i hi => lower A h K i hi⟩⟩

end ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf
end
