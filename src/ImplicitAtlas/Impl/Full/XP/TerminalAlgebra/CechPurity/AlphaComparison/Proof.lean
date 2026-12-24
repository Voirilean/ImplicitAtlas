import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.OpenBasics.Proof

/-!
# Open Čech cohomology and compact Čech cohomology of `α_* F` (Pardon, Lemma A.4.11)

The germ map sends an alternating open cocycle to a compact Čech cocycle.  Its inverse lifts a
compact cocycle to an open cocycle on neighbourhoods shrunk around the compact pieces.  Both
directions only use germs along compact sets, the shrinking lemma and refinements of open covers.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas.Full.HA
open scoped DirectSum Classical

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace ImplicitAtlas.Full.XP.CechAlpha

/-! ## Order embeddings of simplices and signs of sorting permutations -/

theorem sign_eq_signAux {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  have key : ∀ (s : Multiset (Fin m)) (hs : ∀ x, x ∈ s),
      Equiv.Perm.signAux3 σ hs = Equiv.Perm.signAux σ := by
    intro s
    induction s using Quotient.inductionOn with
    | _ l =>
      intro hs
      show Equiv.Perm.signAux2 l σ = Equiv.Perm.signAux σ
      have := Equiv.Perm.signAux_eq_signAux2 l σ (Equiv.refl _) fun x _ => hs x
      simpa using this.symm
  show Equiv.Perm.signAux3 σ (s := (Finset.univ : Finset (Fin m)).val) Finset.mem_univ = _
  exact key _ _

theorem sign_eq_pow {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) =
      (-1) ^ ((Equiv.Perm.finPairsLT m).filter fun x => σ x.1 ≤ σ x.2).card := by
  rw [sign_eq_signAux]
  unfold Equiv.Perm.signAux
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one]

abbrev Simp (n k : ℕ) := {S : Finset (Fin n) // S.card = k + 1}

variable {n m k : ℕ}

def emb (T : Simp n k) : Fin (k+1) → Fin n := T.val.orderEmbOfFin T.property

theorem emb_mem (T : Simp n k) (i : Fin (k+1)) : emb T i ∈ T.val :=
  Finset.orderEmbOfFin_mem _ _ _

theorem emb_strictMono (T : Simp n k) : StrictMono (emb T) :=
  (T.val.orderEmbOfFin T.property).strictMono

theorem image_emb (T : Simp n k) : Finset.univ.image (emb T) = T.val := by
  apply Finset.coe_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  exact Finset.range_orderEmbOfFin _ _

theorem exists_emb (T : Simp n k) {a : Fin n} (ha : a ∈ T.val) : ∃ i, emb T i = a := by
  rw [← image_emb T] at ha
  obtain ⟨i, _, e⟩ := Finset.mem_image.mp ha
  exact ⟨i, e⟩

def sortPerm (T : Simp n k) (t : Fin (k+1) → Fin n) (h : ∀ i, t i ∈ T.val)
    (ht : Function.Injective t) : Equiv.Perm (Fin (k+1)) :=
  Equiv.ofBijective (fun i => (exists_emb T (h i)).choose)
    (Finite.injective_iff_bijective.mp fun a b e => ht (by
      have e' : (exists_emb T (h a)).choose = (exists_emb T (h b)).choose := e
      rw [← (exists_emb T (h a)).choose_spec, ← (exists_emb T (h b)).choose_spec, e']))

theorem emb_sortPerm (T : Simp n k) (t : Fin (k+1) → Fin n) (h : ∀ i, t i ∈ T.val)
    (ht : Function.Injective t) (i : Fin (k+1)) : emb T (sortPerm T t h ht i) = t i :=
  (exists_emb T (h i)).choose_spec

theorem refineSign_perm (R : Type) [CommRing R] (f : Fin m → Fin n) (T : Simp m k) (U : Simp n k)
    (σ : Equiv.Perm (Fin (k+1))) (hσ : ∀ i, emb U (σ i) = f (emb T i)) :
    ((((Equiv.Perm.sign σ : ℤˣ) : ℤ)) : R) = CompactCech.refineSign R f T.val := by
  rw [sign_eq_pow]
  push_cast
  unfold CompactCech.refineSign
  congr 1
  refine Finset.card_bij (fun x _ => (emb T x.2, emb T x.1)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Equiv.Perm.mem_finPairsLT] at hx
    rw [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨emb_mem _ _, emb_mem _ _⟩, emb_strictMono T hx.1, ?_⟩
    show f (emb T x.1) < f (emb T x.2)
    rw [← hσ, ← hσ]
    exact emb_strictMono U (lt_of_le_of_ne hx.2 fun e => hx.1.ne (σ.injective e).symm)
  · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ e
    simp only [Prod.mk.injEq] at e
    have h1 : b = d := (emb_strictMono T).injective e.1
    have h2 : a = c := (emb_strictMono T).injective e.2
    subst h1 h2
    rfl
  · rintro ⟨u, v⟩ hab
    rw [Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨⟨hu, hv⟩, hlt, hf⟩ := hab
    obtain ⟨b, hb⟩ := exists_emb T hu
    obtain ⟨a, ha⟩ := exists_emb T hv
    refine ⟨⟨a, b⟩, ?_, ?_⟩
    · rw [Finset.mem_filter, Equiv.Perm.mem_finPairsLT]
      refine ⟨(emb_strictMono T).lt_iff_lt.mp (by rw [ha, hb]; exact hlt), le_of_lt ?_⟩
      apply (emb_strictMono U).lt_iff_lt.mp
      rw [hσ, hσ, ha, hb]
      exact hf
    · show (emb T b, emb T a) = (u, v)
      rw [ha, hb]

theorem card_lt_emb (T : Simp n k) (i : Fin (k+1)) :
    (T.val.filter (fun b => b < emb T i)).card = (i : ℕ) := by
  have : T.val.filter (fun b => b < emb T i) = (Finset.Iio i).image (emb T) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hb, hlt⟩
      obtain ⟨j, rfl⟩ := exists_emb T hb
      exact ⟨j, (emb_strictMono T).lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨emb_mem T j, emb_strictMono T hj⟩
  rw [this, Finset.card_image_of_injective _ (emb_strictMono T).injective, Fin.card_Iio]

def face (T : Simp n (k+1)) (a : ↥T.val) : Simp n k :=
  ⟨T.val.erase a.val, by rw [Finset.card_erase_of_mem a.2, T.2]; rfl⟩

theorem emb_face (T : Simp n (k+1)) (i : Fin (k+2)) (a : ↥T.val) (ha : a.val = emb T i) :
    emb (face T a) = emb T ∘ i.succAbove := by
  symm
  refine Finset.orderEmbOfFin_unique _ (fun j => ?_)
    ((emb_strictMono T).comp (Fin.strictMono_succAbove i))
  show emb T (i.succAbove j) ∈ T.val.erase a.val
  rw [ha]
  exact Finset.mem_erase.mpr
    ⟨fun e => Fin.succAbove_ne i j ((emb_strictMono T).injective e), emb_mem T _⟩

/-! ## Shrinking neighbourhoods -/

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem shrink_one (K : Fin n → Set X) (hK : ∀ i, IsCompact (K i)) (T : Finset (Fin n)) :
    ∀ U : Set X, IsOpen U → (∀ x, (∀ i ∈ T, x ∈ K i) → x ∈ U) →
      ∃ N : Fin n → Set X, (∀ i, IsOpen (N i)) ∧ (∀ i, K i ⊆ N i) ∧
        ∀ x, (∀ i ∈ T, x ∈ N i) → x ∈ U := by
  induction T using Finset.induction with
  | empty =>
    intro U _ h
    exact ⟨fun _ => Set.univ, fun _ => isOpen_univ, fun _ => Set.subset_univ _,
      fun x _ => h x (by simp)⟩
  | @insert a T ha ih =>
    intro U hU h
    have hc1 : IsCompact (K a \ U) := (hK a).diff hU
    have hc2 : IsCompact {x | ∀ i ∈ T, x ∈ K i} := by
      have e : {x | ∀ i ∈ T, x ∈ K i} = ⋂ i ∈ T, K i := by
        ext x
        simp only [Set.mem_setOf_eq, Set.mem_iInter]
      rw [e]
      exact (isClosed_biInter fun i _ => (hK i).isClosed).isCompact
    have hd : Disjoint (K a \ U) {x | ∀ i ∈ T, x ∈ K i} := by
      refine Set.disjoint_left.mpr fun x hx hxT => hx.2 (h x fun i hi => ?_)
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hx.1
      · exact hxT i hi
    obtain ⟨A, B, hA, hB, h1, h2, hAB⟩ := SeparatedNhds.of_isCompact_isCompact hc1 hc2 hd
    obtain ⟨N, hN, hKN, hsub⟩ := ih B hB (fun x hx => h2 hx)
    refine ⟨Function.update N a (U ∪ A), fun i => ?_, fun i => ?_, fun x hx => ?_⟩
    · by_cases e : i = a
      · subst e
        rw [Function.update_self]
        exact hU.union hA
      · rw [Function.update_of_ne e]
        exact hN i
    · by_cases e : i = a
      · subst e
        rw [Function.update_self]
        intro x hx
        by_cases hxU : x ∈ U
        · exact Or.inl hxU
        · exact Or.inr (h1 ⟨hx, hxU⟩)
      · rw [Function.update_of_ne e]
        exact hKN i
    · have hB' : x ∈ B := hsub x fun i hi => by
        have := hx i (Finset.mem_insert_of_mem hi)
        rwa [Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ hi))] at this
      have := hx a (Finset.mem_insert_self _ _)
      rw [Function.update_self] at this
      rcases this with h3 | h3
      · exact h3
      · exact absurd hB' (Set.disjoint_left.mp hAB h3)

theorem shrink (C : CompactCover X n) (U : Finset (Fin n) → Opens X)
    (hU : ∀ T, (C.overlap T).1 ⊆ (U T : Set X)) (W0 : Fin n → Opens X)
    (h0 : ∀ i, (C.piece i).1 ⊆ (W0 i : Set X)) :
    ∃ W : Fin n → Opens X, (∀ i, (C.piece i).1 ⊆ (W i : Set X)) ∧ (∀ i, W i ≤ W0 i) ∧
      ∀ (T : Finset (Fin n)) (x : X), (∀ i ∈ T, x ∈ W i) → x ∈ U T := by
  choose N hN hKN hsub using fun T => shrink_one (fun i => (C.piece i).1)
    (fun i => (C.piece i).2) T (U T) (U T).2 (fun x hx => hU T hx)
  refine ⟨fun i => W0 i ⊓ ⟨⋂ T, N T i, isOpen_iInter_of_finite fun T => hN T i⟩,
    fun i x hx => ⟨h0 i hx, Set.mem_iInter.mpr fun T => hKN T i hx⟩, fun i => inf_le_left,
    fun T x hx => hsub T x fun i hi => Set.mem_iInter.mp (hx i hi).2 T⟩

/-! ## Germs along compact sets -/

theorem happ {A B : ModuleCat.{0} R} {f g : A ⟶ B} (h : f = g) (a : A) : f.hom a = g.hom a :=
  h ▸ rfl

instance (S : Set X) : Nonempty (OpenAround S) := ⟨⟨⊤, fun _ _ => trivial⟩⟩

instance (S : Set X) : IsDirected (OpenAround S) (· ≥ ·) :=
  ⟨fun U V => ⟨⟨U.1 ⊓ V.1, Set.subset_inter U.2 V.2⟩, (inf_le_left : U.1 ⊓ V.1 ≤ U.1),
    (inf_le_right : U.1 ⊓ V.1 ≤ V.1)⟩⟩

variable (F : OpenModule R X)

theorem germ_rep (K : KSet X) (s : (alphaToCompact F).obj K) :
    ∃ (U : Opens X) (h : K.1 ⊆ U.1) (a : F.obj U), (aroundι F U K h).hom a = s := by
  obtain ⟨j, y, hy⟩ := Concrete.colimit_exists_rep (openAroundDiagram F K.1) s
  exact ⟨j.unop.1, j.unop.2, y, hy⟩

theorem germ_zero (U : Opens X) (K : KSet X) (h : K.1 ⊆ U.1) (a : F.obj U)
    (ha : (aroundι F U K h).hom a = 0) :
    ∃ (U' : Opens X) (_ : K.1 ⊆ U'.1) (i : U' ≤ U), (F.res U U' i).hom a = 0 := by
  let D := openAroundDiagram F K.1
  have e : colimit.ι D (op ⟨U, h⟩) (a : F.obj U) = colimit.ι D (op ⟨U, h⟩) (0 : F.obj U) :=
    ha.trans (map_zero (aroundι F U K h).hom).symm
  obtain ⟨j, f, g, e'⟩ := (Concrete.colimit_rep_eq_iff_exists D (i := op ⟨U, h⟩)
    (j := op ⟨U, h⟩) (a : F.obj U) (0 : F.obj U)).mp e
  refine ⟨j.unop.1, j.unop.2, leOfHom f.unop, ?_⟩
  exact e'.trans (map_zero (F.res U j.unop.1 (leOfHom g.unop)).hom)

/-! ## The germ of a cochain along a simplex -/

def germT (V : OpenCechCover X) (s : Fin (k+1) → V.ι) (K : KSet X)
    (h : K.1 ⊆ (cechPatch V s).1) (z : CechCochains F V k) : (alphaToCompact F).obj K :=
  (aroundι F (cechPatch V s) K h).hom (z s)

theorem germT_eq (V : OpenCechCover X) (s : Fin (k+1) → V.ι) (K : KSet X)
    (h : K.1 ⊆ (cechPatch V s).1) (z : CechCochains F V k) (U : Opens X)
    (i : U ≤ cechPatch V s) (hU : K.1 ⊆ U.1) :
    germT F V s K h z = (aroundι F U K hU).hom ((F.res (cechPatch V s) U i).hom (z s)) :=
  (happ (res_aroundι F (cechPatch V s) U i K hU) (z s)).symm

theorem germT_res (V : OpenCechCover X) (s : Fin (k+1) → V.ι) (K L : KSet X)
    (h : K.1 ⊆ (cechPatch V s).1) (i : L ≤ K) (z : CechCochains F V k) :
    ((alphaToCompact F).res K L i).hom (germT F V s K h z) =
      germT F V s L (Set.Subset.trans i h) z :=
  happ (aroundι_res F (cechPatch V s) K L h i) (z s)

theorem germT_congr (V : OpenCechCover X) (s s' : Fin (k+1) → V.ι) (e : s = s') (K : KSet X)
    (h : K.1 ⊆ (cechPatch V s).1) (z : CechCochains F V k) :
    germT F V s K h z = germT F V s' K (e ▸ h) z := by
  subst e
  rfl

theorem germT_perm (V : OpenCechCover X) (s : Fin (k+1) → V.ι) (K : KSet X)
    {z : CechCochains F V k} (hz : z ∈ cechAlt F V k) (σ : Equiv.Perm (Fin (k+1)))
    (h : K.1 ⊆ (cechPatch V (s ∘ σ)).1) (h' : K.1 ⊆ (cechPatch V s).1) :
    germT F V (s ∘ σ) K h z = ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • germT F V s K h' z := by
  rw [germT_eq F V (s ∘ σ) K h z (cechPatch V s) (cechPatch_le_comp V s σ) h', hz.2 σ s,
    map_zsmul]
  rfl

theorem germT_zero (V : OpenCechCover X) (s : Fin (k+1) → V.ι) (K : KSet X)
    (h : K.1 ⊆ (cechPatch V s).1) {z : CechCochains F V k} (hz : z ∈ cechAlt F V k)
    (hs : ¬ Function.Injective s) : germT F V s K h z = 0 := by
  unfold germT
  rw [hz.1 s hs, map_zero]

/-! ## Compact families, their differential and the germ map -/

abbrev Fam (C : CompactCover X n) (k : ℕ) : Type :=
  ∀ T : Simp n k, ↥((alphaToCompact F).obj (C.overlap T.val))

def delta (C : CompactCover X n) (k : ℕ) : Fam F C k →ₗ[R] Fam F C (k+1) where
  toFun x T := ∑ a : ↥T.val, ((-1 : R) ^ (T.val.filter (fun b => b < a.val)).card) •
    ((alphaToCompact F).res (C.overlap (face T a).val) (C.overlap T.val)
      (C.overlap_antitone (Finset.erase_subset _ _))).hom (x (face T a))
  map_add' x y := by
    funext T
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    funext T
    simp only [RingHom.id_apply, Pi.smul_apply, map_smul, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

theorem germ_sub (C : CompactCover X n) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (T : Simp n k) :
    (C.overlap T.val).1 ⊆ (cechPatch V (g ∘ emb T)).1 :=
  fun _ hx j => hg _ (hx _ (emb_mem T j))

def germL (C : CompactCover X n) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (k : ℕ) :
    CechCochains F V k →ₗ[R] Fam F C k where
  toFun z T := germT F V (g ∘ emb T) (C.overlap T.val) (germ_sub C V g hg T) z
  map_add' z z' := by
    funext T
    exact map_add (aroundι F (cechPatch V (g ∘ emb T)) (C.overlap T.val)
      (germ_sub C V g hg T)).hom _ _
  map_smul' c z := by
    funext T
    exact map_smul (aroundι F (cechPatch V (g ∘ emb T)) (C.overlap T.val)
      (germ_sub C V g hg T)).hom c _

theorem delta_germ (C : CompactCover X n) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (z : CechCochains F V k) :
    delta F C k (germL F C V g hg k z) = germL F C V g hg (k+1) (HA.cechD F V k z) := by
  funext T
  have hsub : ∀ i : Fin (k+2),
      (C.overlap T.val).1 ⊆ (cechPatch V ((g ∘ emb T) ∘ i.succAbove)).1 :=
    fun i => (germ_sub C V g hg T).trans (cechPatch_le_comp V (g ∘ emb T) i.succAbove)
  have hR : germL F C V g hg (k+1) (HA.cechD F V k z) T =
      ∑ i : Fin (k+2), ((-1 : ℤ) ^ (i : ℕ)) •
        germT F V ((g ∘ emb T) ∘ i.succAbove) (C.overlap T.val) (hsub i) z := by
    show (aroundι F (cechPatch V (g ∘ emb T)) (C.overlap T.val) (germ_sub C V g hg T)).hom
      (∑ i : Fin (k+2), ((-1 : ℤ) ^ (i : ℕ)) •
        (F.res (cechPatch V ((g ∘ emb T) ∘ i.succAbove)) (cechPatch V (g ∘ emb T))
          (cechPatch_le_comp V (g ∘ emb T) i.succAbove)).hom
          (z ((g ∘ emb T) ∘ i.succAbove))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul]
    congr 1
    exact (germT_eq F V ((g ∘ emb T) ∘ i.succAbove) (C.overlap T.val) (hsub i) z
      (cechPatch V (g ∘ emb T)) (cechPatch_le_comp V (g ∘ emb T) i.succAbove)
      (germ_sub C V g hg T)).symm
  rw [hR]
  show (∑ a : ↥T.val, _) = _
  rw [← (T.val.orderIsoOfFin T.property).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  set a : ↥T.val := (T.val.orderIsoOfFin T.property).toEquiv i with ha
  have hav : a.val = emb T i := Finset.coe_orderIsoOfFin_apply _ _ _
  have hfa : g ∘ emb (face T a) = (g ∘ emb T) ∘ i.succAbove := by
    rw [emb_face T i a hav]
    rfl
  have h1 : ((alphaToCompact F).res (C.overlap (face T a).val) (C.overlap T.val)
        (C.overlap_antitone (Finset.erase_subset _ _))).hom
        (germL F C V g hg k z (face T a)) =
      germT F V ((g ∘ emb T) ∘ i.succAbove) (C.overlap T.val) (hsub i) z := by
    refine (germT_res F V (g ∘ emb (face T a)) _ _ _ _ z).trans ?_
    exact germT_congr F V _ _ hfa _ _ z
  rw [h1, hav, card_lt_emb, ← Int.cast_smul_eq_zsmul R]
  push_cast
  rfl

def refL (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n) (h : C.Refines D f)
    (k : ℕ) : Fam F C k →ₗ[R] Fam F D k where
  toFun x T :=
    if e : (T.val.image f).card = k + 1 then
      CompactCech.refineSign R f T.val •
        ((alphaToCompact F).res (C.overlap (T.val.image f)) (D.overlap T.val)
          (C.refinement_subset D f h T.val)).hom (x ⟨T.val.image f, e⟩)
    else 0
  map_add' x y := by
    funext T
    by_cases e : (T.val.image f).card = k + 1
    · simp only [Pi.add_apply, dif_pos e, map_add, smul_add]
    · simp only [Pi.add_apply, dif_neg e, add_zero]
  map_smul' c x := by
    funext T
    by_cases e : (T.val.image f).card = k + 1
    · simp only [RingHom.id_apply, Pi.smul_apply, dif_pos e, map_smul]
      exact smul_comm _ _ _
    · simp only [RingHom.id_apply, Pi.smul_apply, dif_neg e, smul_zero]

theorem refine_sub (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (j : Fin m) :
    (D.piece j).1 ⊆ (V.set ((g ∘ f) j) : Set X) :=
  (h j).trans (hg (f j))

theorem refL_germ (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) {z : CechCochains F V k}
    (hz : z ∈ cechAlt F V k) :
    refL F C D f h k (germL F C V g hg k z) =
      germL F D V (g ∘ f) (refine_sub C D f h V g hg) k z := by
  funext T
  by_cases e : (T.val.image f).card = k + 1
  · have hinj : Set.InjOn f T.val := Finset.card_image_iff.mp (e.trans T.2.symm)
    let U : Simp n k := ⟨T.val.image f, e⟩
    have hmem : ∀ i, (f ∘ emb T) i ∈ U.val :=
      fun i => Finset.mem_image_of_mem f (emb_mem T i)
    have hfinj : Function.Injective (f ∘ emb T) := fun a b eq =>
      (emb_strictMono T).injective (hinj (emb_mem T a) (emb_mem T b) eq)
    let σ := sortPerm U (f ∘ emb T) hmem hfinj
    have hσ : ∀ i, emb U (σ i) = f (emb T i) := emb_sortPerm U _ hmem hfinj
    have hs : (g ∘ f) ∘ emb T = (g ∘ emb U) ∘ σ := by
      funext i
      simp only [Function.comp, hσ]
    have h' : (D.overlap T.val).1 ⊆ (cechPatch V (g ∘ emb U)).1 :=
      (C.refinement_subset D f h T.val).trans (germ_sub C V g hg U)
    show (if e : (T.val.image f).card = k + 1 then
      CompactCech.refineSign R f T.val •
        ((alphaToCompact F).res (C.overlap (T.val.image f)) (D.overlap T.val)
          (C.refinement_subset D f h T.val)).hom
          (germL F C V g hg k z ⟨T.val.image f, e⟩) else 0) =
      germT F V ((g ∘ f) ∘ emb T) (D.overlap T.val)
        (germ_sub D V (g ∘ f) (refine_sub C D f h V g hg) T) z
    rw [dif_pos e, germT_congr F V _ _ hs, germT_perm F V (g ∘ emb U) _ hz σ _ h',
      ← Int.cast_smul_eq_zsmul R, refineSign_perm R f T U σ hσ]
    congr 1
    exact germT_res F V (g ∘ emb U) _ _ (germ_sub C V g hg U)
      (C.refinement_subset D f h T.val) z
  · have hni : ¬ Function.Injective ((g ∘ f) ∘ emb T) := by
      intro hc
      apply e
      have hfi : Function.Injective (f ∘ emb T) := fun a b eq => hc (congrArg g eq)
      have : T.val.image f = Finset.univ.image (f ∘ emb T) := by
        rw [← Finset.image_image, image_emb]
      rw [this, Finset.card_image_of_injective _ hfi, Finset.card_univ, Fintype.card_fin]
    show (if e : (T.val.image f).card = k + 1 then _ else 0) =
      germT F V ((g ∘ f) ∘ emb T) (D.overlap T.val)
        (germ_sub D V (g ∘ f) (refine_sub C D f h V g hg) T) z
    rw [dif_neg e]
    exact (germT_zero F V _ _ _ hz hni).symm

/-! ## The compact Čech total complex of a module -/

abbrev H : KComplex R X := CompactCech.moduleKComplex (alphaToCompact F)

theorem hom_inv_apply {A B : ModuleCat.{0} R} (e : A ≅ B) (b : B) : e.hom.hom (e.inv.hom b) = b :=
  happ e.inv_hom_id b

theorem inv_hom_apply {A B : ModuleCat.{0} R} (e : A ≅ B) (a : A) : e.inv.hom (e.hom.hom a) = a :=
  happ e.hom_inv_id a

theorem single_map_inv {A B : ModuleCat.{0} R} (φ : A ⟶ B) (i : ℤ) (hi : i = 0) (a : A) :
    (((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map φ).f i).hom
      ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i hi).inv.hom a) =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B i hi).inv.hom (φ.hom a) := by
  subst hi
  have e : ((CochainComplex.singleFunctor (ModuleCat.{0} R) 0).map φ).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ φ ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv :=
    HomologicalComplex.single_map_f_self _ _ _
  rw [e]
  show (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv.hom
      (φ.hom ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom.hom
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv.hom a))) = _
  rw [hom_inv_apply]
  rfl

def embed (C : CompactCover X n) (k : ℕ) (i : ℤ) (hi : i = 0) (x : Fam F C k) :
    CompactCech.CechColumn C (H F) k i :=
  fun T => (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    ((alphaToCompact F).obj (C.overlap T.val)) i hi).inv.hom (x T)

theorem topChain_same (C : CompactCover X n) (k : ℕ) (x : Fam F C k) :
    CompactCech.topChain (alphaToCompact F) C k x k =
      embed F C k ((k : ℤ) - k) (sub_self _) x := by
  unfold CompactCech.topChain
  simp only [dif_pos]
  rfl

theorem topChain_ne (C : CompactCover X n) (k : ℕ) (x : Fam F C k) (p : ℕ) (hp : p ≠ k) :
    CompactCech.topChain (alphaToCompact F) C k x p = 0 :=
  dif_neg hp

theorem subsingleton_deg (C : CompactCover X n) (S : Finset (Fin n)) (i : ℤ) (hi : i ≠ 0) :
    Subsingleton (((H F).obj (C.overlap S)).X i) :=
 by
  have h := (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
    ((alphaToCompact F).obj (C.overlap S)) i hi).eq_of_src (𝟙 _) 0
  have key : ∀ a : ((H F).obj (C.overlap S)).X i, a = 0 := fun a => happ h a
  exact ⟨fun a b => (key a).trans (key b).symm⟩

def topL (C : CompactCover X n) (k : ℕ) :
    Fam F C k →ₗ[R] CompactCech.CechGraded C (H F) (k : ℤ) where
  toFun x := CompactCech.topChain (alphaToCompact F) C k x
  map_add' x y := by
    funext p
    show CompactCech.topChain (alphaToCompact F) C k (x + y) p =
      CompactCech.topChain (alphaToCompact F) C k x p +
        CompactCech.topChain (alphaToCompact F) C k y p
    by_cases hp : p = k
    · subst hp
      rw [topChain_same, topChain_same, topChain_same]
      funext T
      exact map_add (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        ((alphaToCompact F).obj (C.overlap T.val)) ((p : ℤ) - p) (sub_self _)).inv.hom _ _
    · rw [topChain_ne F C k _ p hp, topChain_ne F C k _ p hp,
        topChain_ne F C k _ p hp, add_zero]
  map_smul' c x := by
    funext p
    show CompactCech.topChain (alphaToCompact F) C k (c • x) p =
      c • CompactCech.topChain (alphaToCompact F) C k x p
    by_cases hp : p = k
    · subst hp
      rw [topChain_same, topChain_same]
      funext T
      exact map_smul (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        ((alphaToCompact F).obj (C.overlap T.val)) ((p : ℤ) - p) (sub_self _)).inv.hom c _
    · rw [topChain_ne F C k _ p hp, topChain_ne F C k _ p hp, smul_zero]

theorem top_surj (C : CompactCover X n) (k : ℕ) (c : CompactCech.CechGraded C (H F) (k : ℤ)) :
    ∃ x, topL F C k x = c := by
  refine ⟨fun T => (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    ((alphaToCompact F).obj (C.overlap T.val)) ((k : ℤ) - k) (sub_self _)).hom.hom (c k T), ?_⟩
  funext p
  show CompactCech.topChain (alphaToCompact F) C k _ p = c p
  by_cases hp : p = k
  · subst hp
    rw [topChain_same]
    funext T
    exact inv_hom_apply _ (c p T)
  · rw [topChain_ne F C k _ p hp]
    funext T
    have := subsingleton_deg F C T.val ((k : ℤ) - (p : ℤ)) (by omega)
    exact Subsingleton.elim _ _

theorem top_inj (C : CompactCover X n) (k : ℕ) : Function.Injective (topL F C k) := by
  intro x y h
  have h' := congrFun h k
  change CompactCech.topChain (alphaToCompact F) C k x k =
    CompactCech.topChain (alphaToCompact F) C k y k at h'
  rw [topChain_same, topChain_same] at h'
  funext T
  have e := congrArg (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    ((alphaToCompact F).obj (C.overlap T.val)) ((k : ℤ) - k) (sub_self _)).hom.hom (congrFun h' T)
  unfold embed at e
  rw [hom_inv_apply, hom_inv_apply] at e
  exact e

theorem horizontal_embed (C : CompactCover X n) (k : ℕ) (i : ℤ) (hi : i = 0) (x : Fam F C k) :
    CompactCech.cechHorizontal C (H F) k i (embed F C k i hi x) =
      embed F C (k+1) i hi (delta F C k x) := by
  funext T
  rw [CompactCech.cechHorizontal_apply']
  show _ = (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
    ((alphaToCompact F).obj (C.overlap T.val)) i hi).inv.hom (∑ a : ↥T.val, _)
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul]
  congr 1
  exact single_map_inv _ i hi _

theorem cast_embed (C : CompactCover X n) (k : ℕ) (i j : ℤ) (e : i = j) (hi : i = 0) (hj : j = 0)
    (x : Fam F C k) :
    cast (congrArg (CompactCech.CechColumn C (H F) k) e) (embed F C k i hi x) =
      embed F C k j hj x := by
  subst e
  rfl

theorem cast_zero_col (C : CompactCover X n) (k : ℕ) (i j : ℤ) (e : i = j) :
    cast (congrArg (CompactCech.CechColumn C (H F) k) e) 0 = 0 := by
  subst e
  rfl

theorem d_obj_zero (C : CompactCover X n) (S : Finset (Fin n)) (i j : ℤ)
    (z : ((H F).obj (C.overlap S)).X i) : (((H F).obj (C.overlap S)).d i j).hom z = 0 := by
  have h : ((H F).obj (C.overlap S)).d i j = 0 :=
    HomologicalComplex.single_obj_d (ComplexShape.up ℤ) 0
      ((alphaToCompact F).obj (C.overlap S)) i j
  rw [h]
  rfl

theorem d_top (C : CompactCover X n) (k : ℕ) (x : Fam F C k) :
    CompactCech.cechD C (H F) (k : ℤ) (topL F C k x) = topL F C (k+1) (delta F C k x) := by
  funext p
  change _ = CompactCech.topChain (alphaToCompact F) C (k+1) (delta F C k x) p
  cases p with
  | zero =>
    funext T
    rw [CompactCech.cechD_zero, d_obj_zero, topChain_ne F C (k+1) _ 0 (by omega)]
    rfl
  | succ p =>
    rw [CompactCech.cechD_succ]
    have hv : (fun T : Simp n (p+1) => ((-1 : R) ^ (p+1)) •
        (((H F).obj (C.overlap T.val)).d ((k : ℤ) - ((p+1 : ℕ) : ℤ))
          ((k : ℤ) + 1 - ((p+1 : ℕ) : ℤ))).hom (topL F C k x (p+1) T)) = 0 := by
      funext T
      rw [d_obj_zero, smul_zero]
      rfl
    rw [hv, add_zero]
    change cast _ (CompactCech.cechHorizontal C (H F) p ((k : ℤ) - (p : ℤ))
      (CompactCech.topChain (alphaToCompact F) C k x p)) = _
    by_cases hp : p = k
    · subst hp
      rw [topChain_same, topChain_same, horizontal_embed]
      exact cast_embed F C _ _ _ (by push_cast; ring) _ (by push_cast; ring) _
    · rw [topChain_ne F C k _ p hp, map_zero, topChain_ne F C (k+1) _ (p+1) (by omega)]
      exact cast_zero_col F C (p+1) _ _ (by push_cast; ring)

/-! ## Cohomology classes of cocycles -/

def liftSub (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    LinearMap.ker (K.d i (i+1)).hom →ₗ[R] K.cycles i :=
  (K.liftCycles (ModuleCat.ofHom (LinearMap.ker (K.d i (i+1)).hom).subtype) (i+1)
    (CochainComplex.next ℤ i) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact x.2)).hom

theorem iCycles_liftSub (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ)
    (c : LinearMap.ker (K.d i (i+1)).hom) : (K.iCycles i).hom (liftSub K i c) = c.1 := by
  have h := K.liftCycles_i (ModuleCat.ofHom (LinearMap.ker (K.d i (i+1)).hom).subtype) (i+1)
    (CochainComplex.next ℤ i) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact x.2)
  exact happ h c

theorem iCycles_inj (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    Function.Injective (K.iCycles i).hom :=
  (ModuleCat.mono_iff_injective (K.iCycles i)).mp inferInstance

def hcl (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) :
    LinearMap.ker (K.d i (i+1)).hom →ₗ[R] K.homology i :=
  (K.homologyπ i).hom ∘ₗ liftSub K i

theorem hcl_surj (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) (h : K.homology i) :
    ∃ c, hcl K i c = h := by
  obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ i)).mp inferInstance h
  refine ⟨⟨(K.iCycles i).hom y, happ (K.iCycles_d i (i+1)) y⟩, ?_⟩
  exact congrArg (K.homologyπ i).hom (iCycles_inj K i (iCycles_liftSub K i _))

theorem hcl_boundary (K : CochainComplex (ModuleCat.{0} R) ℤ) (i' i : ℤ)
    (c : LinearMap.ker (K.d i (i+1)).hom) (b : K.X i') (hb : (K.d i' i).hom b = c.1) :
    hcl K i c = 0 := by
  have e : liftSub K i c = (K.toCycles i' i).hom b := by
    apply iCycles_inj K i
    rw [iCycles_liftSub, ← hb]
    exact (happ (K.toCycles_i i' i) b).symm
  show (K.homologyπ i).hom (liftSub K i c) = 0
  rw [e]
  exact happ (K.toCycles_comp_homologyπ i' i) b

theorem boundary_of_hcl (K : CochainComplex (ModuleCat.{0} R) ℤ) (i' i : ℤ) (hi : i' + 1 = i)
    (c : LinearMap.ker (K.d i (i+1)).hom) (h : hcl K i c = 0) :
    ∃ b : K.X i', (K.d i' i).hom b = c.1 := by
  have hp : (ComplexShape.up ℤ).prev i = i' := by
    rw [CochainComplex.prev]
    omega
  have ex := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk (K.toCycles i' i) (K.homologyπ i) (K.toCycles_comp_homologyπ i' i))
    (K.homologyIsCokernel i' i hp)
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).mp ex (liftSub K i c) h
  refine ⟨b, ?_⟩
  rw [← iCycles_liftSub K i c, ← hb]
  exact (happ (K.toCycles_i i' i) b).symm

theorem homologyMap_hcl {K L : CochainComplex (ModuleCat.{0} R) ℤ} (φ : K ⟶ L) (i : ℤ)
    (c : LinearMap.ker (K.d i (i+1)).hom) (hc : (φ.f i).hom c.1 ∈ LinearMap.ker (L.d i (i+1)).hom) :
    (HomologicalComplex.homologyMap φ i).hom (hcl K i c) = hcl L i ⟨(φ.f i).hom c.1, hc⟩ := by
  have e1 := happ (HomologicalComplex.homologyπ_naturality φ i) (liftSub K i c)
  have e2 : (HomologicalComplex.cyclesMap φ i).hom (liftSub K i c) =
      liftSub L i ⟨(φ.f i).hom c.1, hc⟩ := by
    apply iCycles_inj L i
    rw [iCycles_liftSub]
    have := happ (HomologicalComplex.cyclesMap_i φ i) (liftSub K i c)
    refine this.trans ?_
    exact congrArg (φ.f i).hom (iCycles_liftSub K i c)
  exact e1.trans (congrArg (L.homologyπ i).hom e2)

theorem cocycleClass_eq (K : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ) (c : K.X i)
    (hc : (K.d i (i+1)).hom c = 0) :
    CompactCech.cocycleClass K i c hc = hcl K i ⟨c, hc⟩ := by
  unfold CompactCech.cocycleClass hcl
  refine congrArg (K.homologyπ i).hom ?_
  apply iCycles_inj K i
  rw [iCycles_liftSub]
  have := happ (K.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X i) c)) (i+1)
      (CochainComplex.next ℤ i) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro r
        simp [hc])) (1 : R)
  refine this.trans ?_
  exact one_smul R c

/-! ## Compact classes -/

abbrev total (C : CompactCover X n) := CompactCech.compactTotal C (H F)

abbrev cH (k : ℕ) := CompactCech.compactCechH (H F) (k : ℤ)

theorem d_top' (C : CompactCover X n) (k : ℕ) (x : Fam F C k) :
    ((total F C).d (k : ℤ) ((k : ℤ) + 1)).hom (topL F C k x) =
      topL F C (k+1) (delta F C k x) := by
  rw [show (total F C).d (k : ℤ) ((k : ℤ) + 1) =
    ModuleCat.ofHom (CompactCech.cechD C (H F) (k : ℤ)) from CompactCech.cechTotal_d _ _ _]
  exact d_top F C k x

def tz (C : CompactCover X n) (k : ℕ) : LinearMap.ker (delta F C k) →ₗ[R]
    LinearMap.ker ((total F C).d (k : ℤ) ((k : ℤ) + 1)).hom where
  toFun x := ⟨topL F C k x.1, by
    refine (d_top' F C k x.1).trans ?_
    rw [show delta F C k x.1 = 0 from x.2, map_zero]⟩
  map_add' x y := Subtype.ext (map_add (topL F C k) x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul (topL F C k) c x.1)

def cls (C : CompactCover X n) (k : ℕ) : LinearMap.ker (delta F C k) →ₗ[R] cH F k :=
  (CompactCech.refinementRelations (H F) (k : ℤ)).mkQ ∘ₗ
    CompactCech.coverIn (H F) (k : ℤ) C ∘ₗ hcl (total F C) (k : ℤ) ∘ₗ tz F C k

theorem ref_top (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (k : ℕ) (x : Fam F C k) :
    ((CompactCech.cechRefine C D f h (H F)).f (k : ℤ)).hom (topL F C k x) =
      topL F D k (refL F C D f h k x) := by
  funext p T
  change ((CompactCech.cechRefine C D f h (H F)).f (k : ℤ)).hom (topL F C k x) p T =
    CompactCech.topChain (alphaToCompact F) D k (refL F C D f h k x) p T
  refine (CompactCech.cechRefine_apply C D f h (H F) (k : ℤ) (topL F C k x) p T).trans ?_
  by_cases hp : p = k
  · subst hp
    rw [topChain_same]
    change (if e : (T.val.image f).card = p + 1 then
        CompactCech.refineSign R f T.val •
          (((H F).res _ _ (C.refinement_subset D f h T.val)).f ((p : ℤ) - p)).hom
            (CompactCech.topChain (alphaToCompact F) C p x p ⟨T.val.image f, e⟩)
        else 0) =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        ((alphaToCompact F).obj (D.overlap T.val)) ((p : ℤ) - p) (sub_self _)).inv.hom
        (refL F C D f h p x T)
    by_cases e : (T.val.image f).card = p + 1
    · have hr : refL F C D f h p x T = CompactCech.refineSign R f T.val •
          ((alphaToCompact F).res (C.overlap (T.val.image f)) (D.overlap T.val)
            (C.refinement_subset D f h T.val)).hom (x ⟨T.val.image f, e⟩) := dif_pos e
      rw [dif_pos e, hr, map_smul, topChain_same]
      congr 1
      exact single_map_inv _ _ _ _
    · have hr : refL F C D f h p x T = 0 := dif_neg e
      rw [dif_neg e, hr, map_zero]
  · rw [topChain_ne F D k _ p hp]
    change (if e : (T.val.image f).card = p + 1 then
        CompactCech.refineSign R f T.val •
          (((H F).res _ _ (C.refinement_subset D f h T.val)).f ((k : ℤ) - p)).hom
            (CompactCech.topChain (alphaToCompact F) C k x p ⟨T.val.image f, e⟩)
        else 0) = 0
    by_cases e : (T.val.image f).card = p + 1
    · rw [dif_pos e, topChain_ne F C k _ p hp, Pi.zero_apply, map_zero, smul_zero]
    · rw [dif_neg e]

theorem refL_cocycle (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (k : ℕ) (x : Fam F C k) (hx : delta F C k x = 0) :
    delta F D k (refL F C D f h k x) = 0 := by
  apply top_inj F D (k+1)
  rw [map_zero, ← d_top', ← ref_top]
  have hc := happ ((CompactCech.cechRefine C D f h (H F)).comm (k : ℤ) ((k : ℤ) + 1)) (topL F C k x)
  refine hc.trans ?_
  change ((CompactCech.cechRefine C D f h (H F)).f ((k : ℤ) + 1)).hom
    (((total F C).d (k : ℤ) ((k : ℤ) + 1)).hom (topL F C k x)) = 0
  rw [d_top', hx, map_zero]
  exact map_zero ((CompactCech.cechRefine C D f h (H F)).f ((k : ℤ) + 1)).hom

theorem cls_refine (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (k : ℕ) (x : LinearMap.ker (delta F C k)) :
    cls F C k x = cls F D k ⟨refL F C D f h k x.1, refL_cocycle F C D f h k x.1 x.2⟩ := by
  refine (CompactCech.coverIn_refine C D f h (H F) (k : ℤ) _).trans ?_
  refine congrArg (fun y => (CompactCech.refinementRelations (H F) (k : ℤ)).mkQ
    (CompactCech.coverIn (H F) (k : ℤ) D y)) ?_
  have hc : ((CompactCech.cechRefine C D f h (H F)).f (k : ℤ)).hom (tz F C k x).1 ∈
      LinearMap.ker ((total F D).d (k : ℤ) ((k : ℤ) + 1)).hom := by
    have e : ((CompactCech.cechRefine C D f h (H F)).f (k : ℤ)).hom (tz F C k x).1 =
        (tz F D k ⟨refL F C D f h k x.1, refL_cocycle F C D f h k x.1 x.2⟩).1 :=
      ref_top F C D f h k x.1
    rw [e]
    exact (tz F D k _).2
  refine (homologyMap_hcl _ _ _ hc).trans ?_
  exact congrArg (hcl (total F D) (k : ℤ)) (Subtype.ext (ref_top F C D f h k x.1))

theorem cls_boundary (C : CompactCover X n) (j : ℕ) (x : LinearMap.ker (delta F C (j+1)))
    (b : Fam F C j) (hb : delta F C j b = x.1) : cls F C (j+1) x = 0 := by
  have h0 : hcl (total F C) ((j+1 : ℕ) : ℤ) (tz F C (j+1) x) = 0 := by
    refine hcl_boundary (total F C) (j : ℤ) _ _ (topL F C j b) ?_
    refine (d_top' F C j b).trans ?_
    rw [hb]
    rfl
  show (CompactCech.refinementRelations (H F) ((j+1 : ℕ) : ℤ)).mkQ
    (CompactCech.coverIn (H F) ((j+1 : ℕ) : ℤ) C (hcl (total F C) _ (tz F C (j+1) x))) = 0
  rw [h0, map_zero, map_zero]

/-! ## The germ map on open cocycles -/

def theta (C : CompactCover X n) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (k : ℕ) :
    cechCocycles F V k →ₗ[R] cH F k :=
  cls F C k ∘ₗ (germL F C V g hg k ∘ₗ (cechCocycles F V k).subtype).codRestrict
    (LinearMap.ker (delta F C k)) (fun z => by
      rw [LinearMap.mem_ker]
      show delta F C k (germL F C V g hg k z.1) = 0
      rw [delta_germ, show HA.cechD F V k z.1 = 0 from z.2.2, map_zero])

theorem germ_cechMap (C : CompactCover X n) {V V' : OpenCechCover X} (r : CoverRefinement V V')
    (g' : Fin n → V'.ι) (hg' : ∀ i, (C.piece i).1 ⊆ (V'.set (g' i) : Set X))
    (z : CechCochains F V k) :
    germL F C V' g' hg' k (cechMap (𝟙 F.diagram) r k z) =
      germL F C V (r.toFun ∘ g') (fun i => (hg' i).trans (r.le _)) k z := by
  funext T
  exact (germT_eq F V (r.toFun ∘ (g' ∘ emb T)) (C.overlap T.val)
    (germ_sub C V (r.toFun ∘ g') (fun i => (hg' i).trans (r.le _)) T) z
    (cechPatch V' (g' ∘ emb T)) (cechPatch_refine r (g' ∘ emb T))
    (germ_sub C V' g' hg' T)).symm

theorem theta_cechMap (C : CompactCover X n) {V V' : OpenCechCover X} (r : CoverRefinement V V')
    (g' : Fin n → V'.ι) (hg' : ∀ i, (C.piece i).1 ⊆ (V'.set (g' i) : Set X))
    (z : cechCocycles F V k) :
    theta F C V' g' hg' k ⟨cechMap (𝟙 F.diagram) r k z.1,
        CechOpenBasics.map_cocycle _ r z.2⟩ =
      theta F C V (r.toFun ∘ g') (fun i => (hg' i).trans (r.le _)) k z :=
  congrArg (cls F C k) (Subtype.ext (germ_cechMap F C r g' hg' z.1))

theorem theta_refine (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (z : cechCocycles F V k) :
    theta F C V g hg k z = theta F D V (g ∘ f) (refine_sub C D f h V g hg) k z := by
  refine (cls_refine F C D f h k _).trans ?_
  exact congrArg (cls F D k) (Subtype.ext (refL_germ F C D f h V g hg z.2.1))

theorem theta_cob (C : CompactCover X n) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (z : cechCocycles F V k)
    (hz : z.1 ∈ cechCoboundaries F V k) : theta F C V g hg k z = 0 := by
  cases k with
  | zero =>
    have h0 : z = 0 := Subtype.ext ((Submodule.mem_bot R).mp hz)
    rw [h0, map_zero]
  | succ j =>
    obtain ⟨b, _, e⟩ := hz
    refine cls_boundary F C j _ (germL F C V g hg j b) ?_
    rw [delta_germ, e]
    rfl

abbrev cov (C : CompactCover X n) (W : Fin n → Opens X)
    (hW : ∀ i, (C.piece i).1 ⊆ (W i : Set X)) : OpenCechCover X :=
  ⟨Fin n, W, fun x => (C.cover x).imp fun i hi => hW i hi⟩

def prodC (C : CompactCover X n) (C' : CompactCover X m) : CompactCover X (n * m) where
  piece j := ⟨(C.piece (finProdFinEquiv.symm j).1).1 ∩ (C'.piece (finProdFinEquiv.symm j).2).1,
    (C.piece (finProdFinEquiv.symm j).1).2.inter_right
      (C'.piece (finProdFinEquiv.symm j).2).2.isClosed⟩
  cover x := by
    obtain ⟨a, ha⟩ := C.cover x
    obtain ⟨b, hb⟩ := C'.cover x
    refine ⟨finProdFinEquiv (a, b), ?_⟩
    show x ∈ (C.piece (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1).1 ∩
      (C'.piece (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2).1
    rw [Equiv.symm_apply_apply]
    exact ⟨ha, hb⟩

theorem theta_indep_g (C : CompactCover X n) (V : OpenCechCover X) (g1 g2 : Fin n → V.ι)
    (h1 : ∀ i, (C.piece i).1 ⊆ (V.set (g1 i) : Set X))
    (h2 : ∀ i, (C.piece i).1 ⊆ (V.set (g2 i) : Set X)) (z : cechCocycles F V k) :
    theta F C V g1 h1 k z = theta F C V g2 h2 k z := by
  let W : Fin n → Opens X := fun i => V.set (g1 i) ⊓ V.set (g2 i)
  have hW : ∀ i, (C.piece i).1 ⊆ (W i : Set X) := fun i x hx => ⟨h1 i hx, h2 i hx⟩
  let r1 : CoverRefinement V (cov C W hW) := ⟨g1, fun _ => inf_le_left⟩
  let r2 : CoverRefinement V (cov C W hW) := ⟨g2, fun _ => inf_le_right⟩
  have e1 := theta_cechMap F C r1 (fun i => i) hW z
  have e2 := theta_cechMap F C r2 (fun i => i) hW z
  have hd := SheafImages.finiteFiber_refinement_independence F V (cov C W hW) r1 r2 k z.1 z.2
  have h0 := theta_cob F C (cov C W hW) (fun i => i) hW
    (⟨cechMap (𝟙 F.diagram) r1 k z.1, CechOpenBasics.map_cocycle _ r1 z.2⟩ -
      ⟨cechMap (𝟙 F.diagram) r2 k z.1, CechOpenBasics.map_cocycle _ r2 z.2⟩) hd
  rw [map_sub, sub_eq_zero] at h0
  exact e1.symm.trans (h0.trans e2)

theorem theta_indep (C : CompactCover X n) (C' : CompactCover X m) (V : OpenCechCover X)
    (g : Fin n → V.ι) (g' : Fin m → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X))
    (hg' : ∀ i, (C'.piece i).1 ⊆ (V.set (g' i) : Set X)) (z : cechCocycles F V k) :
    theta F C V g hg k z = theta F C' V g' hg' k z := by
  have r1 : C.Refines (prodC C C') (fun j => (finProdFinEquiv.symm j).1) :=
    fun j => Set.inter_subset_left
  have r2 : C'.Refines (prodC C C') (fun j => (finProdFinEquiv.symm j).2) :=
    fun j => Set.inter_subset_right
  rw [theta_refine F C (prodC C C') _ r1 V g hg, theta_refine F C' (prodC C C') _ r2 V g' hg']
  exact theta_indep_g F _ V _ _ _ _ z

theorem exists_data (V : OpenCechCover X) :
    ∃ (n : ℕ) (C : CompactCover X n) (g : Fin n → V.ι),
      ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X) := by
  obtain ⟨n, K, hK, g, hg⟩ := CechOpenBasics.compactRefinement (X := X) V
  refine ⟨n, ⟨K, fun x => ?_⟩, g, hg⟩
  have : x ∈ ⋃ i, (K i).1 := hK ▸ Set.mem_univ x
  exact Set.mem_iUnion.mp this

def theta0 (V : OpenCechCover X) (k : ℕ) : cechCocycles F V k →ₗ[R] cH F k :=
  theta F (exists_data V).choose_spec.choose V (exists_data V).choose_spec.choose_spec.choose
    (exists_data V).choose_spec.choose_spec.choose_spec k

theorem theta0_eq (C : CompactCover X n) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (z : cechCocycles F V k) :
    theta0 F V k z = theta F C V g hg k z :=
  theta_indep F _ _ _ _ _ _ _ z

/-! ## The direct limit on the open side -/

def kmap (k : ℕ) : (⨁ V : OpenCechCover X, cechCocycles F V k) →ₗ[R] CechAmbient F k :=
  DirectSum.toModule R (OpenCechCover X) (CechAmbient F k) fun V =>
    CechOpenBasics.incl F k V ∘ₗ (cechCocycles F V k).subtype

theorem kmap_of (k : ℕ) (V : OpenCechCover X) (z : cechCocycles F V k) :
    kmap F k (DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) V z) =
      CechOpenBasics.incl F k V z.1 :=
  DirectSum.toModule_lof (R := R) (M := fun V => cechCocycles F V k)
    (N := CechAmbient F k) V z

theorem kmap_inj (k : ℕ) : Function.Injective (kmap F k) := by
  intro a b hab
  have key : ∀ V : OpenCechCover X, (DirectSum.component R (OpenCechCover X) (fun V => CechCochains F V k) V ∘ₗ
      (kmap F k : _ →ₗ[R] ⨁ V : OpenCechCover X, CechCochains F V k)) =
      (cechCocycles F V k).subtype ∘ₗ
        DirectSum.component R (OpenCechCover X) (fun V => cechCocycles F V k) V := by
    intro V
    refine DirectSum.linearMap_ext R fun W => LinearMap.ext fun x => ?_
    show DirectSum.component R (OpenCechCover X) (fun V => CechCochains F V k) V
      (kmap F k (DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) W x)) =
      (DirectSum.component R (OpenCechCover X) (fun V => cechCocycles F V k) V
        (DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) W x)).1
    rw [kmap_of]
    change DirectSum.component R (OpenCechCover X) (fun V => CechCochains F V k) V
      (DirectSum.lof R (OpenCechCover X) (fun V => CechCochains F V k) W x.1) = _
    by_cases h : W = V
    · subst h
      rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
    · rw [DirectSum.component.of, DirectSum.component.of, dif_neg h, dif_neg h]
      rfl
  refine DirectSum.ext_component R fun V => Subtype.ext ?_
  have ea := LinearMap.congr_fun (key V) a
  have eb := LinearMap.congr_fun (key V) b
  exact ea.symm.trans ((congrArg (fun y : ⨁ V : OpenCechCover X, CechCochains F V k =>
    DirectSum.component R (OpenCechCover X) (fun V => CechCochains F V k) V y) hab).trans eb)

theorem kmap_range (k : ℕ) : LinearMap.range (kmap F k) = cechZ Set.univ F k := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    induction v using DirectSum.induction_on with
    | H_zero => rw [map_zero]; exact zero_mem _
    | H_basic V z =>
      rw [← DirectSum.lof_eq_of R, kmap_of]
      exact CechOpenBasics.mem_Z F k (Set.mem_univ V) z.2
    | H_plus a b ha hb => rw [map_add]; exact add_mem ha hb
  · exact CechOpenBasics.cechZ_le F k _ fun V _ z hz =>
      ⟨DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) V ⟨z, hz⟩,
        kmap_of F k V ⟨z, hz⟩⟩

def eZ (k : ℕ) : (⨁ V : OpenCechCover X, cechCocycles F V k) ≃ₗ[R] cechZ Set.univ F k :=
  (LinearEquiv.ofInjective (kmap F k) (kmap_inj F k)).trans
    (LinearEquiv.ofEq _ _ (kmap_range F k))

theorem eZ_lof (k : ℕ) (V : OpenCechCover X) (z : cechCocycles F V k) :
    eZ F k (DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) V z) =
      ⟨CechOpenBasics.incl F k V z.1, CechOpenBasics.mem_Z F k (Set.mem_univ V) z.2⟩ :=
  Subtype.ext (kmap_of F k V z)

def clL (V : OpenCechCover X) (k : ℕ) : cechCocycles F V k →ₗ[R] openCechH F k :=
  Submodule.mkQ _ ∘ₗ (eZ F k).toLinearMap ∘ₗ
    DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) V

theorem clL_eq (V : OpenCechCover X) (k : ℕ) (z : cechCocycles F V k) :
    clL F V k z = CompactCech.openClass F V k z.1 z.2 :=
  congrArg Submodule.Quotient.mk (eZ_lof F k V z)

theorem clL_cechMap {V V' : OpenCechCover X} (r : CoverRefinement V V') (k : ℕ)
    (z : cechCocycles F V k) :
    clL F V' k ⟨cechMap (𝟙 F.diagram) r k z.1, CechOpenBasics.map_cocycle _ r z.2⟩ =
      clL F V k z := by
  rw [clL_eq, clL_eq]
  refine (Submodule.Quotient.eq _).mpr ?_
  exact CechOpenBasics.mem_rel_refine F k (Set.mem_univ _) (Set.mem_univ _) r z.2

theorem clL_cob (V : OpenCechCover X) (k : ℕ) (z : cechCocycles F V k)
    (hz : z.1 ∈ cechCoboundaries F V k) : clL F V k z = 0 := by
  rw [clL_eq]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (CechOpenBasics.mem_rel_bd F k (Set.mem_univ V) hz)

theorem openH_ext {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ)
    (P Q : openCechH F k →ₗ[R] M)
    (h : ∀ (V : OpenCechCover X) (z : cechCocycles F V k), P (clL F V k z) = Q (clL F V k z)) :
    P = Q := by
  have key : P ∘ₗ Submodule.mkQ _ ∘ₗ (eZ F k).toLinearMap =
      Q ∘ₗ Submodule.mkQ _ ∘ₗ (eZ F k).toLinearMap :=
    DirectSum.linearMap_ext R fun V => LinearMap.ext fun z => h V z
  refine LinearMap.ext fun a => ?_
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have e := LinearMap.congr_fun key ((eZ F k).symm y)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at e
  exact e

def thetaSum (k : ℕ) : (⨁ V : OpenCechCover X, cechCocycles F V k) →ₗ[R] cH F k :=
  DirectSum.toModule R (OpenCechCover X) (cH F k) fun V => theta0 F V k

theorem thetaSum_lof (k : ℕ) (V : OpenCechCover X) (z : cechCocycles F V k) :
    thetaSum F k (DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) V z) =
      theta0 F V k z :=
  DirectSum.toModule_lof (R := R) (M := fun V => cechCocycles F V k) (N := cH F k) V z

theorem rel_le (k : ℕ) :
    cechRel Set.univ F k ≤ Submodule.map (kmap F k) (LinearMap.ker (thetaSum F k)) := by
  refine CechOpenBasics.cechRel_le F k _ (fun V _ b hb => ?_) (fun V _ W _ f z hz => ?_)
  · have hc : b ∈ cechCocycles F V k := by
      cases k with
      | zero =>
        have h0 : b = 0 := (Submodule.mem_bot R).mp hb
        rw [h0]
        exact zero_mem _
      | succ j =>
        obtain ⟨a, ha, rfl⟩ := hb
        exact ⟨CechOpenBasics.cechD_alt F V ha, CechOpenBasics.cechD_cechD F V _ a⟩
    refine ⟨DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) V ⟨b, hc⟩, ?_,
      kmap_of F k V ⟨b, hc⟩⟩
    show thetaSum F k _ = 0
    rw [thetaSum_lof]
    exact theta_cob F _ V _ _ _ hb
  · refine ⟨DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) W
        ⟨cechMap (𝟙 F.diagram) f k z, CechOpenBasics.map_cocycle _ f hz⟩ -
      DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) V ⟨z, hz⟩, ?_, ?_⟩
    · show thetaSum F k (_ - _) = 0
      rw [map_sub, thetaSum_lof, thetaSum_lof, sub_eq_zero]
      obtain ⟨n, C, g, hg⟩ := exists_data W
      rw [theta0_eq F C W g hg,
        theta0_eq F C V (f.toFun ∘ g) (fun i => (hg i).trans (f.le _))]
      exact theta_cechMap F C f g hg ⟨z, hz⟩
    · rw [map_sub, kmap_of, kmap_of]

def Phi (k : ℕ) : openCechH F k →ₗ[R] cH F k :=
  Submodule.liftQ _ (thetaSum F k ∘ₗ (eZ F k).symm.toLinearMap) (by
    intro x hx
    obtain ⟨v, hv, e⟩ := rel_le F k hx
    have h : (eZ F k).symm x = v :=
      (LinearEquiv.symm_apply_eq _).mpr (Subtype.ext e.symm)
    show thetaSum F k ((eZ F k).symm x) = 0
    rw [h]
    exact hv)

theorem Phi_clL (k : ℕ) (V : OpenCechCover X) (z : cechCocycles F V k) :
    Phi F k (clL F V k z) = theta0 F V k z := by
  show thetaSum F k ((eZ F k).symm ((eZ F k)
    (DirectSum.lof R (OpenCechCover X) (fun V => cechCocycles F V k) V z))) = _
  rw [LinearEquiv.symm_apply_apply, thetaSum_lof]

/-! ## Lifting compact cocycles -/

theorem cob_cocycle (V : OpenCechCover X) (k : ℕ) (b : CechCochains F V k)
    (hb : b ∈ cechCoboundaries F V k) : b ∈ cechCocycles F V k := by
  cases k with
  | zero =>
    have h0 : b = 0 := (Submodule.mem_bot R).mp hb
    rw [h0]
    exact zero_mem _
  | succ j =>
    obtain ⟨a, ha, rfl⟩ := hb
    exact ⟨CechOpenBasics.cechD_alt F V ha, CechOpenBasics.cechD_cechD F V _ a⟩

theorem vanish (C : CompactCover X n) (W : Fin n → Opens X)
    (hW : ∀ i, (C.piece i).1 ⊆ (W i : Set X)) (w : CechCochains F (cov C W hW) k)
    (hw : w ∈ cechAlt F (cov C W hW) k)
    (h0 : germL F C (cov C W hW) (fun i => i) hW k w = 0) :
    ∃ (W' : Fin n → Opens X) (hW' : ∀ i, (C.piece i).1 ⊆ (W' i : Set X))
      (hle : ∀ i, W' i ≤ W i),
      cechMap (𝟙 F.diagram) (⟨fun i => i, hle⟩ :
        CoverRefinement (cov C W hW) (cov C W' hW')) k w = 0 := by
  have : ∀ T : Simp n k, ∃ U : Opens X, (C.overlap T.val).1 ⊆ (U : Set X) ∧
      ∃ i : U ≤ cechPatch (cov C W hW) (emb T),
        (F.res (cechPatch (cov C W hW) (emb T)) U i).hom (w (emb T)) = 0 := by
    intro T
    obtain ⟨U, hU, i, e⟩ := germ_zero F _ _ _ _ (congrFun h0 T)
    exact ⟨U, hU, i, e⟩
  choose U hU i e using this
  obtain ⟨W', hW', hle, hsub⟩ := shrink C
    (fun S => if h : S.card = k + 1 then U ⟨S, h⟩ else ⊤)
    (fun S => by
      by_cases h : S.card = k + 1
      · simp only [dif_pos h]; exact hU ⟨S, h⟩
      · simp only [dif_neg h]; exact Set.subset_univ _) W hW
  refine ⟨W', hW', hle, ?_⟩
  funext t
  by_cases ht : Function.Injective t
  · have hc : (Finset.univ.image t).card = k + 1 := by
      rw [Finset.card_image_of_injective _ ht, Finset.card_univ, Fintype.card_fin]
    let T : Simp n k := ⟨Finset.univ.image t, hc⟩
    have hmem : ∀ j, t j ∈ T.val := fun j => Finset.mem_image_of_mem _ (Finset.mem_univ _)
    let σ := sortPerm T t hmem ht
    have hs : t = emb T ∘ σ := funext fun j => (emb_sortPerm T t hmem ht j).symm
    have hpatch : cechPatch (cov C W' hW') t ≤ U T := by
      intro x hx
      have := hsub T.val x (fun a ha => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
        exact hx j)
      simp only [dif_pos T.2] at this
      exact this
    have key : ∀ s : Fin (k+1) → Fin n, s = emb T ∘ σ →
        ∀ i' : cechPatch (cov C W' hW') t ≤ cechPatch (cov C W hW) s,
          (F.res (cechPatch (cov C W hW) s) (cechPatch (cov C W' hW') t) i').hom (w s) = 0 := by
      intro s hs' i'
      subst hs'
      have h1 : cechPatch (cov C W hW) (emb T) ≤ cechPatch (cov C W hW) (emb T ∘ σ) :=
        cechPatch_le_comp (cov C W hW) (emb T) σ
      have h2 : cechPatch (cov C W' hW') t ≤ cechPatch (cov C W hW) (emb T) :=
        hpatch.trans (i T)
      rw [← F.res_res_apply h1 h2, hw.2 σ (emb T), map_zsmul,
        ← F.res_res_apply (i T) hpatch, e T, map_zero, smul_zero]
    exact key t hs _
  · show (F.res _ _ _).hom (w t) = 0
    rw [hw.1 t ht, map_zero]

theorem lift (C : CompactCover X n) (x : Fam F C k) (W0 : Fin n → Opens X)
    (h0 : ∀ i, (C.piece i).1 ⊆ (W0 i : Set X)) :
    ∃ (W : Fin n → Opens X) (hW : ∀ i, (C.piece i).1 ⊆ (W i : Set X)),
      (∀ i, W i ≤ W0 i) ∧ ∃ y : CechCochains F (cov C W hW) k,
        y ∈ cechAlt F (cov C W hW) k ∧ germL F C (cov C W hW) (fun i => i) hW k y = x := by
  choose U hU s hs using fun T : Simp n k => germ_rep F (C.overlap T.val) (x T)
  obtain ⟨W, hW, hle, hsub⟩ := shrink C
    (fun S => if h : S.card = k + 1 then U ⟨S, h⟩ else ⊤)
    (fun S => by
      by_cases h : S.card = k + 1
      · simp only [dif_pos h]; exact hU ⟨S, h⟩
      · simp only [dif_neg h]; exact Set.subset_univ _) W0 h0
  have hpatch : ∀ (t : Fin (k+1) → Fin n) (T : Simp n k), Finset.univ.image t = T.val →
      cechPatch (cov C W hW) t ≤ U T := by
    intro t T ht x' hx
    have := hsub T.val x' (fun a ha => by
      rw [← ht] at ha
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
      exact hx j)
    simp only [dif_pos T.2] at this
    exact this
  have hmem : ∀ (t : Fin (k+1) → Fin n) (T : Simp n k), Finset.univ.image t = T.val →
      ∀ j, t j ∈ T.val := fun t T ht j => ht ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  let part : ∀ (T : Simp n k) (t : Fin (k+1) → Fin n),
      F.obj (cechPatch (cov C W hW) t) := fun T t =>
    if h : Function.Injective t ∧ Finset.univ.image t = T.val then
      ((Equiv.Perm.sign (sortPerm T t (hmem t T h.2) h.1) : ℤˣ) : ℤ) •
        (F.res (U T) (cechPatch (cov C W hW) t) (hpatch t T h.2)).hom (s T)
    else 0
  let y : CechCochains F (cov C W hW) k := fun t => ∑ T : Simp n k, part T t
  refine ⟨W, hW, hle, y, ⟨fun t ht => ?_, fun τ t => ?_⟩, ?_⟩
  · exact Finset.sum_eq_zero fun T _ => dif_neg fun h => ht h.1
  · show (F.res _ _ _).hom (∑ T : Simp n k, part T (t ∘ τ)) =
      ((Equiv.Perm.sign τ : ℤˣ) : ℤ) • ∑ T : Simp n k, part T t
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun T _ => ?_
    have himg : Finset.univ.image (t ∘ τ) = Finset.univ.image t := by
      rw [← Finset.image_image, Finset.image_univ_equiv]
    have hinj : Function.Injective (t ∘ τ) ↔ Function.Injective t := τ.injective_comp t
    by_cases h : Function.Injective t ∧ Finset.univ.image t = T.val
    · have h' : Function.Injective (t ∘ τ) ∧ Finset.univ.image (t ∘ τ) = T.val :=
        ⟨hinj.mpr h.1, himg.trans h.2⟩
      have hp : sortPerm T (t ∘ τ) (hmem _ T h'.2) h'.1 =
          sortPerm T t (hmem t T h.2) h.1 * τ := by
        refine Equiv.ext fun j => (emb_strictMono T).injective ?_
        rw [emb_sortPerm, Equiv.Perm.mul_apply, emb_sortPerm]
        rfl
      have e1 : part T (t ∘ τ) =
          ((Equiv.Perm.sign (sortPerm T (t ∘ τ) (hmem _ T h'.2) h'.1) : ℤˣ) : ℤ) •
            (F.res (U T) (cechPatch (cov C W hW) (t ∘ τ)) (hpatch _ T h'.2)).hom (s T) :=
        dif_pos h'
      have e2 : part T t =
          ((Equiv.Perm.sign (sortPerm T t (hmem t T h.2) h.1) : ℤˣ) : ℤ) •
            (F.res (U T) (cechPatch (cov C W hW) t) (hpatch t T h.2)).hom (s T) := dif_pos h
      rw [e1, e2, hp, map_zsmul, F.res_res_apply, smul_smul, Equiv.Perm.sign_mul,
        Units.val_mul, mul_comm]
    · have h' : ¬ (Function.Injective (t ∘ τ) ∧ Finset.univ.image (t ∘ τ) = T.val) :=
        fun c => h ⟨hinj.mp c.1, himg.symm.trans c.2⟩
      have e1 : part T (t ∘ τ) = 0 := dif_neg h'
      have e2 : part T t = 0 := dif_neg h
      rw [e1, e2, map_zero, smul_zero]
  · funext T'
    have hi : Function.Injective (emb T') := (emb_strictMono T').injective
    have himg : Finset.univ.image (emb T') = T'.val := image_emb T'
    have hy : y (emb T') = (F.res (U T') (cechPatch (cov C W hW) (emb T'))
        (hpatch _ T' himg)).hom (s T') := by
      show ∑ T : Simp n k, part T (emb T') = _
      rw [Finset.sum_eq_single T']
      · have h : Function.Injective (emb T') ∧ Finset.univ.image (emb T') = T'.val := ⟨hi, himg⟩
        have e1 : part T' (emb T') =
            ((Equiv.Perm.sign (sortPerm T' (emb T') (hmem _ T' h.2) h.1) : ℤˣ) : ℤ) •
              (F.res (U T') (cechPatch (cov C W hW) (emb T')) (hpatch _ T' h.2)).hom (s T') :=
          dif_pos h
        have hp : sortPerm T' (emb T') (hmem _ T' h.2) h.1 = 1 :=
          Equiv.ext fun j => hi (emb_sortPerm _ _ _ _ _)
        rw [e1, hp, Equiv.Perm.sign_one, Units.val_one, one_smul]
      · intro T _ hne
        exact dif_neg fun h => hne (Subtype.ext (h.2.symm.trans himg))
      · exact fun h => absurd (Finset.mem_univ _) h
    show (aroundι F (cechPatch (cov C W hW) (emb T')) (C.overlap T'.val)
      (germ_sub C (cov C W hW) (fun i => i) hW T')).hom (y (emb T')) = x T'
    rw [hy, ← hs T']
    exact happ (res_aroundι F (U T') (cechPatch (cov C W hW) (emb T')) (hpatch _ T' himg)
        (C.overlap T'.val) (germ_sub C (cov C W hW) (fun i => i) hW T')) (s T')

/-! ## Witnesses: open lifts of compact cocycles -/

def Wit (C : CompactCover X n) (k : ℕ) (x : Fam F C k) (a : openCechH F k) : Prop :=
  ∃ (W : Fin n → Opens X) (hW : ∀ i, (C.piece i).1 ⊆ (W i : Set X))
    (w : cechCocycles F (cov C W hW) k),
    germL F C (cov C W hW) (fun i => i) hW k w.1 = x ∧ a = clL F (cov C W hW) k w

theorem wit_exists (C : CompactCover X n) (x : Fam F C k) (hx : delta F C k x = 0) :
    ∃ a, Wit F C k x a := by
  obtain ⟨W, hW, _, y, hy, he⟩ := lift F C x (fun _ => ⊤) (fun _ => Set.subset_univ _)
  have hd : germL F C (cov C W hW) (fun i => i) hW (k+1)
      (HA.cechD F (cov C W hW) k y) = 0 := by
    rw [← delta_germ, he, hx]
  obtain ⟨W', hW', hle, h0⟩ := vanish F C W hW _ (CechOpenBasics.cechD_alt F _ hy) hd
  let r : CoverRefinement (cov C W hW) (cov C W' hW') := ⟨fun i => i, hle⟩
  have hm := SheafImages.finiteFiber_cechMap (𝟙 F.diagram) r k
  have hc : cechMap (𝟙 F.diagram) r k y ∈ cechCocycles F (cov C W' hW') k := by
    refine ⟨hm.1 y hy, ?_⟩
    show HA.cechD F (cov C W' hW') k (cechMap (𝟙 F.diagram) r k y) = 0
    rw [hm.2 y]
    exact h0
  refine ⟨_, W', hW', ⟨_, hc⟩, ?_, rfl⟩
  exact (germ_cechMap F C r (fun i => i) hW' y).trans he

theorem wit_core (C : CompactCover X n) {x x' : Fam F C k} (W W' W2 : Fin n → Opens X)
    (hW : ∀ i, (C.piece i).1 ⊆ (W i : Set X)) (hW' : ∀ i, (C.piece i).1 ⊆ (W' i : Set X))
    (hW2 : ∀ i, (C.piece i).1 ⊆ (W2 i : Set X)) (le1 : ∀ i, W2 i ≤ W i)
    (le2 : ∀ i, W2 i ≤ W' i) (w : cechCocycles F (cov C W hW) k)
    (w' : cechCocycles F (cov C W' hW') k)
    (ew : germL F C (cov C W hW) (fun i => i) hW k w.1 = x)
    (ew' : germL F C (cov C W' hW') (fun i => i) hW' k w'.1 = x')
    (β : CechCochains F (cov C W2 hW2) k) (hβ : β ∈ cechCoboundaries F (cov C W2 hW2) k)
    (hg : germL F C (cov C W2 hW2) (fun i => i) hW2 k β = x - x') :
    clL F (cov C W hW) k w = clL F (cov C W' hW') k w' := by
  let r1 : CoverRefinement (cov C W hW) (cov C W2 hW2) := ⟨fun i => i, le1⟩
  let r2 : CoverRefinement (cov C W' hW') (cov C W2 hW2) := ⟨fun i => i, le2⟩
  let c1 : cechCocycles F (cov C W2 hW2) k :=
    ⟨cechMap (𝟙 F.diagram) r1 k w.1, CechOpenBasics.map_cocycle _ r1 w.2⟩
  let c2 : cechCocycles F (cov C W2 hW2) k :=
    ⟨cechMap (𝟙 F.diagram) r2 k w'.1, CechOpenBasics.map_cocycle _ r2 w'.2⟩
  let cb : cechCocycles F (cov C W2 hW2) k := ⟨β, cob_cocycle F _ k β hβ⟩
  let u := c1 - c2 - cb
  have hu : germL F C (cov C W2 hW2) (fun i => i) hW2 k u.1 = 0 := by
    show germL F C (cov C W2 hW2) (fun i => i) hW2 k (c1.1 - c2.1 - β) = 0
    have e1 : germL F C (cov C W2 hW2) (fun i => i) hW2 k c1.1 = x :=
      (germ_cechMap F C r1 (fun i => i) hW2 w.1).trans ew
    have e2 : germL F C (cov C W2 hW2) (fun i => i) hW2 k c2.1 = x' :=
      (germ_cechMap F C r2 (fun i => i) hW2 w'.1).trans ew'
    rw [map_sub, map_sub, e1, e2, hg, sub_self]
  obtain ⟨W3, hW3, le3, h0⟩ := vanish F C W2 hW2 u.1 u.2.1 hu
  let r3 : CoverRefinement (cov C W2 hW2) (cov C W3 hW3) := ⟨fun i => i, le3⟩
  have h1 := clL_cechMap F r3 k u
  have h2 : (⟨cechMap (𝟙 F.diagram) r3 k u.1, CechOpenBasics.map_cocycle _ r3 u.2⟩ :
      cechCocycles F (cov C W3 hW3) k) = 0 := Subtype.ext h0
  rw [h2, map_zero] at h1
  have h3 : clL F (cov C W2 hW2) k u = clL F (cov C W hW) k w - clL F (cov C W' hW') k w' := by
    show clL F (cov C W2 hW2) k (c1 - c2 - cb) = _
    rw [map_sub, map_sub, clL_cob F _ k cb hβ, sub_zero]
    exact congrArg₂ (· - ·) (clL_cechMap F r1 k w) (clL_cechMap F r2 k w')
  exact sub_eq_zero.mp (h3.symm.trans h1.symm)

theorem wit_unique_eq (C : CompactCover X n) {x : Fam F C k} {a a' : openCechH F k}
    (h : Wit F C k x a) (h' : Wit F C k x a') : a = a' := by
  obtain ⟨W, hW, w, ew, rfl⟩ := h
  obtain ⟨W', hW', w', ew', rfl⟩ := h'
  refine wit_core F C W W' (fun i => W i ⊓ W' i) hW hW' (fun i x hx => ⟨hW i hx, hW' i hx⟩)
    (fun _ => inf_le_left) (fun _ => inf_le_right) w w' ew ew' 0 (zero_mem _) ?_
  rw [map_zero, sub_self]

theorem wit_unique_succ (C : CompactCover X n) {j : ℕ} {x x' : Fam F C (j+1)}
    {a a' : openCechH F (j+1)} (xb : Fam F C j) (hx : x - x' = delta F C j xb)
    (h : Wit F C (j+1) x a) (h' : Wit F C (j+1) x' a') : a = a' := by
  obtain ⟨W, hW, w, ew, rfl⟩ := h
  obtain ⟨W', hW', w', ew', rfl⟩ := h'
  obtain ⟨W3, hW3, le3, b, hb, eb⟩ := lift F C xb (fun i => W i ⊓ W' i)
    (fun i x hx => ⟨hW i hx, hW' i hx⟩)
  refine wit_core F C W W' W3 hW hW' hW3 (fun i => (le3 i).trans inf_le_left)
    (fun i => (le3 i).trans inf_le_right) w w' ew ew' (HA.cechD F (cov C W3 hW3) j b)
    ⟨b, hb, rfl⟩ ?_
  rw [← delta_germ, eb, hx]

theorem wit_add (C : CompactCover X n) {x x' : Fam F C k} {a a' : openCechH F k}
    (h : Wit F C k x a) (h' : Wit F C k x' a') : Wit F C k (x + x') (a + a') := by
  obtain ⟨W, hW, w, ew, rfl⟩ := h
  obtain ⟨W', hW', w', ew', rfl⟩ := h'
  have hW2 : ∀ i, (C.piece i).1 ⊆ ((W i ⊓ W' i : Opens X) : Set X) :=
    fun i x hx => ⟨hW i hx, hW' i hx⟩
  let r1 : CoverRefinement (cov C W hW) (cov C (fun i => W i ⊓ W' i) hW2) :=
    ⟨fun i => i, fun _ => inf_le_left⟩
  let r2 : CoverRefinement (cov C W' hW') (cov C (fun i => W i ⊓ W' i) hW2) :=
    ⟨fun i => i, fun _ => inf_le_right⟩
  refine ⟨_, hW2, ⟨cechMap (𝟙 F.diagram) r1 k w.1, CechOpenBasics.map_cocycle _ r1 w.2⟩ +
    ⟨cechMap (𝟙 F.diagram) r2 k w'.1, CechOpenBasics.map_cocycle _ r2 w'.2⟩, ?_, ?_⟩
  · show germL F C _ (fun i => i) hW2 k
      (cechMap (𝟙 F.diagram) r1 k w.1 + cechMap (𝟙 F.diagram) r2 k w'.1) = x + x'
    rw [map_add]
    exact congrArg₂ (· + ·) ((germ_cechMap F C r1 (fun i => i) hW2 w.1).trans ew)
      ((germ_cechMap F C r2 (fun i => i) hW2 w'.1).trans ew')
  · rw [map_add]
    exact (congrArg₂ (· + ·) (clL_cechMap F r1 k w) (clL_cechMap F r2 k w')).symm

theorem wit_smul (C : CompactCover X n) {x : Fam F C k} {a : openCechH F k} (c : R)
    (h : Wit F C k x a) : Wit F C k (c • x) (c • a) := by
  obtain ⟨W, hW, w, ew, rfl⟩ := h
  refine ⟨W, hW, c • w, ?_, (map_smul _ c w).symm⟩
  show germL F C _ (fun i => i) hW k (c • w.1) = c • x
  rw [map_smul, ew]

/-! ## The inverse map -/

def P (C : CompactCover X n) (k : ℕ) (h : (total F C).homology (k : ℤ)) (a : openCechH F k) :
    Prop :=
  ∃ x : LinearMap.ker (delta F C k), hcl (total F C) (k : ℤ) (tz F C k x) = h ∧ Wit F C k x.1 a

theorem P_exists (C : CompactCover X n) (h : (total F C).homology (k : ℤ)) :
    ∃ a, P F C k h a := by
  obtain ⟨c, rfl⟩ := hcl_surj (total F C) (k : ℤ) h
  obtain ⟨x, hx⟩ := top_surj F C k c.1
  have hx0 : delta F C k x = 0 := by
    apply top_inj F C (k+1)
    rw [map_zero, ← d_top', hx]
    exact c.2
  obtain ⟨a, ha⟩ := wit_exists F C x hx0
  exact ⟨a, ⟨x, hx0⟩, congrArg (hcl (total F C) (k : ℤ)) (Subtype.ext hx), ha⟩

theorem P_unique (C : CompactCover X n) (h : (total F C).homology (k : ℤ))
    {a a' : openCechH F k} (ha : P F C k h a) (ha' : P F C k h a') : a = a' := by
  obtain ⟨x, hx, hw⟩ := ha
  obtain ⟨x', hx', hw'⟩ := ha'
  have h0 : hcl (total F C) (k : ℤ) (tz F C k (x - x')) = 0 := by
    rw [map_sub, map_sub, hx, hx', sub_self]
  cases k with
  | zero =>
    obtain ⟨b, hb⟩ := boundary_of_hcl (total F C) (-1) ((0 : ℕ) : ℤ) (by simp) _ h0
    have hb0 : b = 0 := by
      change CompactCech.CechGraded C (H F) (-1) at b
      change (b : CompactCech.CechGraded C (H F) (-1)) = 0
      funext p T
      have := subsingleton_deg F C T.val (-1 - (p : ℤ)) (by omega)
      exact Subsingleton.elim _ _
    have e : x.1 = x'.1 := by
      rw [← sub_eq_zero]
      apply top_inj F C 0
      rw [map_zero]
      refine (show topL F C 0 (x.1 - x'.1) = (tz F C 0 (x - x')).1 from rfl).trans ?_
      rw [← hb, hb0]
      exact map_zero ((total F C).d (-1) ((0 : ℕ) : ℤ)).hom
    rw [e] at hw
    exact wit_unique_eq F C hw hw'
  | succ j =>
    obtain ⟨b, hb⟩ := boundary_of_hcl (total F C) (j : ℤ) ((j+1 : ℕ) : ℤ) (by push_cast; ring)
      _ h0
    obtain ⟨xb, hxb⟩ := top_surj F C j b
    refine wit_unique_succ F C xb ?_ hw hw'
    apply top_inj F C (j+1)
    refine (show topL F C (j+1) (x.1 - x'.1) = (tz F C (j+1) (x - x')).1 from rfl).trans ?_
    rw [← hb, ← hxb]
    exact d_top' F C j xb

def psiC (C : CompactCover X n) (k : ℕ) : (total F C).homology (k : ℤ) →ₗ[R] openCechH F k where
  toFun h := (P_exists F C h).choose
  map_add' h h' := by
    refine P_unique F C (h + h') (P_exists F C (h + h')).choose_spec ?_
    obtain ⟨x, hx, hw⟩ := (P_exists F C h).choose_spec
    obtain ⟨x', hx', hw'⟩ := (P_exists F C h').choose_spec
    refine ⟨x + x', ?_, wit_add F C hw hw'⟩
    rw [map_add, map_add, hx, hx']
  map_smul' c h := by
    refine P_unique F C (c • h) (P_exists F C (c • h)).choose_spec ?_
    obtain ⟨x, hx, hw⟩ := (P_exists F C h).choose_spec
    refine ⟨c • x, ?_, wit_smul F C c hw⟩
    rw [map_smul, map_smul, hx]

theorem psiC_spec (C : CompactCover X n) (h : (total F C).homology (k : ℤ)) :
    P F C k h (psiC F C k h) :=
  (P_exists F C h).choose_spec

theorem psiC_refine (C : CompactCover X n) (D : CompactCover X m) (f : Fin m → Fin n)
    (h : C.Refines D f) (y : (total F C).homology (k : ℤ)) :
    psiC F D k ((HomologicalComplex.homologyMap (CompactCech.cechRefine C D f h (H F))
      (k : ℤ)).hom y) = psiC F C k y := by
  refine P_unique F D _ (psiC_spec F D _) ?_
  obtain ⟨x, hx, W, hW, w, ew, ea⟩ := psiC_spec F C y
  have hW' : ∀ j, (D.piece j).1 ⊆ (W (f j) : Set X) := fun j => (h j).trans (hW (f j))
  let r : CoverRefinement (cov C W hW) (cov D (fun j => W (f j)) hW') := ⟨f, fun _ => le_rfl⟩
  refine ⟨⟨refL F C D f h k x.1, refL_cocycle F C D f h k x.1 x.2⟩, ?_, _, hW',
    ⟨cechMap (𝟙 F.diagram) r k w.1, CechOpenBasics.map_cocycle _ r w.2⟩, ?_, ?_⟩
  · rw [← hx]
    have hc : ((CompactCech.cechRefine C D f h (H F)).f (k : ℤ)).hom (tz F C k x).1 ∈
        LinearMap.ker ((total F D).d (k : ℤ) ((k : ℤ) + 1)).hom := by
      have e : ((CompactCech.cechRefine C D f h (H F)).f (k : ℤ)).hom (tz F C k x).1 =
          (tz F D k ⟨refL F C D f h k x.1, refL_cocycle F C D f h k x.1 x.2⟩).1 :=
        ref_top F C D f h k x.1
      rw [e]
      exact (tz F D k _).2
    refine Eq.symm ((homologyMap_hcl _ _ _ hc).trans ?_)
    exact congrArg (hcl (total F D) (k : ℤ)) (Subtype.ext (ref_top F C D f h k x.1))
  · refine (germ_cechMap F D r (fun j => j) hW' w.1).trans ?_
    refine (refL_germ F C D f h (cov C W hW) (fun i => i) hW w.2.1).symm.trans ?_
    rw [ew]
  · rw [ea]
    exact (clL_cechMap F r k w).symm

def psi (k : ℕ) : cH F k →ₗ[R] openCechH F k :=
  Submodule.liftQ (CompactCech.refinementRelations (H F) (k : ℤ))
    (DirectSum.toModule R (CoverIndex X) (openCechH F k) fun U => psiC F U.2 k) (by
      refine Submodule.span_le.mpr ?_
      rintro v ⟨n, m, C, D, f, h, x, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
      unfold CompactCech.coverIn
      rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
      exact (psiC_refine F C D f h x).symm)

theorem psi_cover (k : ℕ) (C : CompactCover X n) (y : (total F C).homology (k : ℤ)) :
    psi F k ((CompactCech.refinementRelations (H F) (k : ℤ)).mkQ
      (CompactCech.coverIn (H F) (k : ℤ) C y)) = psiC F C k y := by
  show DirectSum.toModule R (CoverIndex X) (openCechH F k) (fun U => psiC F U.2 k)
    (CompactCech.coverIn (H F) (k : ℤ) C y) = _
  unfold CompactCech.coverIn
  rw [DirectSum.toModule_lof]

theorem psi_theta (C : CompactCover X n) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (z : cechCocycles F V k) :
    psi F k (theta F C V g hg k z) = clL F V k z := by
  have hx : delta F C k (germL F C V g hg k z.1) = 0 := by
    rw [delta_germ, show HA.cechD F V k z.1 = 0 from z.2.2, map_zero]
  show psi F k ((CompactCech.refinementRelations (H F) (k : ℤ)).mkQ
    (CompactCech.coverIn (H F) (k : ℤ) C
      (hcl (total F C) (k : ℤ) (tz F C k ⟨germL F C V g hg k z.1, hx⟩)))) = _
  rw [psi_cover]
  refine P_unique F C _ (psiC_spec F C _) ⟨⟨germL F C V g hg k z.1, hx⟩, rfl, ?_⟩
  let r : CoverRefinement V (cov C (fun i => V.set (g i)) hg) := ⟨g, fun _ => le_rfl⟩
  exact ⟨_, hg, ⟨cechMap (𝟙 F.diagram) r k z.1, CechOpenBasics.map_cocycle _ r z.2⟩,
    germ_cechMap F C r (fun i => i) hg z.1, (clL_cechMap F r k z).symm⟩

theorem psi_Phi (k : ℕ) (a : openCechH F k) : psi F k (Phi F k a) = a := by
  have h : psi F k ∘ₗ Phi F k = LinearMap.id := by
    refine openH_ext F k _ _ fun V z => ?_
    obtain ⟨n, C, g, hg⟩ := exists_data V
    show psi F k (Phi F k (clL F V k z)) = clL F V k z
    rw [Phi_clL, theta0_eq F C V g hg, psi_theta]
  exact LinearMap.congr_fun h a

theorem Phi_psi (k : ℕ) (y : cH F k) : Phi F k (psi F k y) = y := by
  have h : (Phi F k ∘ₗ psi F k) ∘ₗ (CompactCech.refinementRelations (H F) (k : ℤ)).mkQ =
      (CompactCech.refinementRelations (H F) (k : ℤ)).mkQ := by
    refine DirectSum.linearMap_ext R fun U => LinearMap.ext fun h => ?_
    show Phi F k (psi F k ((CompactCech.refinementRelations (H F) (k : ℤ)).mkQ
        (CompactCech.coverIn (H F) (k : ℤ) U.2 h))) =
      (CompactCech.refinementRelations (H F) (k : ℤ)).mkQ
        (CompactCech.coverIn (H F) (k : ℤ) U.2 h)
    rw [psi_cover]
    obtain ⟨x, hx, W, hW, w, ew, ea⟩ := psiC_spec F U.2 h
    rw [ea, Phi_clL, theta0_eq F U.2 (cov U.2 W hW) (fun i => i) hW, ← hx]
    refine congrArg (cls F U.2 k) (Subtype.ext ?_)
    exact ew
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact LinearMap.congr_fun h v

theorem germCocycle : CompactCech.GermCocycleStatement R X := by
  intro F V p z hz n C g hg
  show ((total F C).d (p : ℤ) ((p : ℤ) + 1)).hom (topL F C p (germL F C V g hg p z)) = 0
  rw [d_top', delta_germ, show HA.cechD F V p z = 0 from hz.2, map_zero, map_zero]

theorem theta_formula (C : CompactCover X n) (V : OpenCechCover X) (g : Fin n → V.ι)
    (hg : ∀ i, (C.piece i).1 ⊆ (V.set (g i) : Set X)) (z : cechCocycles F V k)
    (hc : (CompactCech.compactTotal C (CompactCech.moduleKComplex (alphaToCompact F))).d (k : ℤ)
      ((k : ℤ) + 1) (CompactCech.topChain (alphaToCompact F) C k
        (CompactCech.germFamily F V C g hg k z.1)) = 0) :
    theta F C V g hg k z =
      (CompactCech.refinementRelations (H F) (k : ℤ)).mkQ
        (CompactCech.coverIn (H F) (k : ℤ) C
          (CompactCech.cocycleClass (total F C) (k : ℤ)
            (CompactCech.topChain (alphaToCompact F) C k
              (CompactCech.germFamily F V C g hg k z.1)) hc)) := by
  rw [cocycleClass_eq]
  rfl

theorem comparison : CompactCech.OpenCompactComparisonStatement R X := by
  intro F _ p
  have hΦ : CompactCech.IsOpenCompactComparison F p (Phi F p) := by
    intro V z hz n C g hg hc
    rw [← clL_eq F V p ⟨z, hz⟩, Phi_clL, theta0_eq F C V g hg]
    exact theta_formula F C V g hg ⟨z, hz⟩ hc
  refine ⟨Phi F p, ⟨hΦ, Function.bijective_iff_has_inverse.mpr
    ⟨psi F p, psi_Phi F p, Phi_psi F p⟩⟩, ?_⟩
  rintro Φ' ⟨h', _⟩
  refine openH_ext F p _ _ fun V z => ?_
  obtain ⟨n, C, g, hg⟩ := exists_data V
  have hc := germCocycle (R := R) (X := X) F V p z.1 z.2 C g hg
  rw [clL_eq, h' V z.1 z.2 C g hg hc, hΦ V z.1 z.2 C g hg hc]

end ImplicitAtlas.Full.XP.CechAlpha

namespace ImplicitAtlas.Full.XP

theorem cech_alpha_comparison :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.GermCocycleStatement R X ∧ CompactCech.OpenCompactComparisonStatement R X :=
  fun _ _ _ _ _ _ => ⟨CechAlpha.germCocycle, CechAlpha.comparison⟩

end ImplicitAtlas.Full.XP

end
