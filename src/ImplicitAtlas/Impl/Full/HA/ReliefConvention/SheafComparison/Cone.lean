import ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheaf
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior

/-!
# The complex `F•` of Pardon (A.6.7) on an arbitrary support, in chain terms

For `S ⊆ M` and `N ⊆ M`, `D R p N S` is the complex
`[C_{n-1-•}(N, N ∖ S) → C_{n-•}(M, M ∖ S)]` with `n = p + 1`.  A class of its `H⁰` is
represented by a pair of chains `(a, b)` with `a` an `(n-1)`-chain of `N` and `b` an
`n`-chain of `M`.
-/

noncomputable section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.ReliefConvention

namespace ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

local notation "PRel" => ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
local notation "z0" => ((-1 : ℤ) + 1)

variable (R : Type) [CommRing R]

/-! ## Elements of regraded complexes -/

section Regrade

variable (m : ℤ)

/-- The element of the regraded complex sitting in chain degree `k`. -/
def ex (K : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (q : ℤ) (h : m - (k:ℤ) = q) :
    K.X k →ₗ[R] ((regradeFunctor R m).obj K).X q :=
  (HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h).inv.hom

theorem ex_inj (K : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (q : ℤ) (h : m - (k:ℤ) = q) :
    Function.Injective (ex R m K k q h) :=
  (ModuleCat.mono_iff_injective
    (HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h).inv).mp
    inferInstance

theorem ex_surj (K : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (q : ℤ) (h : m - (k:ℤ) = q) :
    Function.Surjective (ex R m K k q h) :=
  (ModuleCat.epi_iff_surjective
    (HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h).inv).mp
    inferInstance

theorem ex_d (K : ChainComplex (ModuleCat.{0} R) ℕ) (k : ℕ) (q q' : ℤ)
    (h : m - ((k+1 : ℕ):ℤ) = q) (h' : m - (k:ℤ) = q') (x : K.X (k+1)) :
    (((regradeFunctor R m).obj K).d q q') (ex R m K (k+1) q h x) =
      ex R m K k q' h' (K.d (k+1) k x) := by
  have e := HomologicalComplex.extend_d_eq K (ImplicitAtlas.chainIndex m) (i' := q) (j' := q')
    (i := k+1) (j := k) h h'
  refine (ConcreteCategory.congr_hom e (ex R m K (k+1) q h x)).trans ?_
  have e2 : (HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m) (i := k+1) (i' := q)
      h).hom (ex R m K (k+1) q h x) = x :=
    Iso.inv_hom_id_apply (HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m)
      (i := k+1) (i' := q) h) x
  show (HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m) (i := k) (i' := q') h').inv
      (K.d (k+1) k ((HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m)
        (i := k+1) (i' := q) h).hom (ex R m K (k+1) q h x))) = _
  rw [e2]
  rfl

theorem ex_map {K L : ChainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) (k : ℕ) (q : ℤ)
    (h : m - (k:ℤ) = q) (x : K.X k) :
    (((regradeFunctor R m).map φ).f q) (ex R m K k q h x) = ex R m L k q h (φ.f k x) := by
  have e := HomologicalComplex.extendMap_f φ (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h
  refine (ConcreteCategory.congr_hom e (ex R m K k q h x)).trans ?_
  have e2 : (HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m) (i := k) (i' := q)
      h).hom (ex R m K k q h x) = x :=
    Iso.inv_hom_id_apply (HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m)
      (i := k) (i' := q) h) x
  show (HomologicalComplex.extendXIso L (ImplicitAtlas.chainIndex m) (i := k) (i' := q) h).inv
      (φ.f k ((HomologicalComplex.extendXIso K (ImplicitAtlas.chainIndex m)
        (i := k) (i' := q) h).hom (ex R m K k q h x))) = _
  rw [e2]
  rfl

end Regrade

/-! ## Chains -/

theorem mem_supp_univ {X : Type} [TopologicalSpace X] (k : ℕ) (c : singularChain R X k) :
    c ∈ supp R (Set.univ : Set X) k := by
  unfold supp
  have e : {σ : C(Pt k, X) | range σ ⊆ (Set.univ : Set X)} = Set.univ :=
    eq_univ_of_forall fun _ => subset_univ _
  rw [e, Finsupp.supported_univ]
  trivial

theorem pairMap_pr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X)
    (B : Set Y) (f : C(X,Y)) (hf : MapsTo f A B) (k : ℕ) (c : singularChain R X k) :
    (pairMap R A B f hf).f k (pr R A k c) = pr R B k (push R k f c) :=
  congrArg (fun g : (singularFunctor R).obj (TopCat.of X) ⟶ singularPair R B => g.f k c)
    (pairMap_proj R A B f hf)

/-! ## The cone complex -/

variable (p : ℕ) {M : Type} [TopologicalSpace M] (N : Set M)

/-- The regrading shift `n - 1` for `n = p + 1`. -/
abbrev mm (p : ℕ) : ℤ := ((p+1 : ℕ) : ℤ) - 1

/-- The inclusion `N → M`. -/
def valN : C(↥N, M) := ⟨Subtype.val, continuous_subtype_val⟩

def incMap (S : Set M) :
    singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ ⟶ singularPair R Sᶜ :=
  pairMap R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ Sᶜ (valN N) (fun _ h => h)

def uS (S : Set M) : (regradeFunctor R (mm p)).obj
      (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ) ⟶
    (regradeFunctor R (mm p)).obj (singularPair R Sᶜ) :=
  (regradeFunctor R (mm p)).map (incMap R N S)

def D (S : Set M) : ComplexOf R := shiftComplex (cone (uS R p N S)) (-1)

theorem hA : mm p - (p:ℤ) = z0 + -1 + 1 := by
  unfold mm
  push_cast
  ring

theorem hB : mm p - ((p+1 : ℕ):ℤ) = z0 + -1 := by
  unfold mm
  push_cast
  ring

def cel (S : Set M) (a : singularChain R ↥N p) (b : singularChain R M (p+1)) :
    (D R p N S).X z0 :=
  ((ex R (mm p) _ p (z0 + -1 + 1) (hA p) (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p a),
    ex R (mm p) _ (p+1) (z0 + -1) (hB p) (pr R Sᶜ (p+1) b)) : coneObj (uS R p N S) (z0 + -1))

/-- `(a, b)` is a cocycle. -/
def Cond (S : Set M) (a : singularChain R ↥N p) (b : singularChain R M (p+1)) : Prop :=
  PRel R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p a ∧ push R p (valN N) a + bd R p b ∈ supp R Sᶜ p

theorem sign_neg_one : shiftSign R (-1) = (-1 : R) := by
  simp only [shiftSign, parityOf]
  rw [if_neg (by decide : ¬ ((-1 : ℤ) : ZMod 2) = 0)]

theorem D_d (S : Set M) (x : (D R p N S).X z0) :
    (D R p N S).d z0 (z0 + 1) x =
      (shiftSign R (-1) • coneD (uS R p N S) (z0 + -1) x : coneObj (uS R p N S) (z0 + -1 + 1)) := by
  have h := shiftComplex_d (cone (uS R p N S)) (-1) z0
  have h2 := cone_d (uS R p N S) (z0 + -1)
  rw [show (D R p N S).d z0 (z0 + 1) = (shiftComplex (cone (uS R p N S)) (-1)).d z0 (z0 + 1)
    from rfl, h]
  show shiftSign R (-1) • (cone (uS R p N S)).d (z0 + -1) (z0 + -1 + 1) x = _
  rw [h2]
  rfl

theorem D_d' (S : Set M) (x : (D R p N S).X (-1)) :
    (D R p N S).d (-1) (-1 + 1) x =
      (shiftSign R (-1) • coneD (uS R p N S) (-1 + -1) x : coneObj (uS R p N S) (-1 + -1 + 1)) := by
  have h := shiftComplex_d (cone (uS R p N S)) (-1) (-1)
  have h2 := cone_d (uS R p N S) (-1 + -1)
  rw [show (D R p N S).d (-1) (-1 + 1) = (shiftComplex (cone (uS R p N S)) (-1)).d (-1) (-1 + 1)
    from rfl, h]
  show shiftSign R (-1) • (cone (uS R p N S)).d (-1 + -1) (-1 + -1 + 1) x = _
  rw [h2]
  rfl

theorem cond_first (S : Set M) (a : singularChain R ↥N p) :
    ((regradeFunctor R (mm p)).obj (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ)).d
        (z0 + -1 + 1) (z0 + -1 + 1 + 1)
        (ex R (mm p) _ p (z0 + -1 + 1) (hA p) (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p a)) = 0 ↔
      PRel R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p a := by
  cases p with
  | zero =>
    refine iff_of_true ?_ (rel_zero _ _)
    have hz := regrade_isZero_of_lt R (mm 0) (z0 + -1 + 1 + 1)
      (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ) (by decide)
    have e := hz.eq_of_tgt (((regradeFunctor R (mm 0)).obj
      (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ)).d (z0 + -1 + 1) (z0 + -1 + 1 + 1)) 0
    rw [e]
    rfl
  | succ k =>
    have h' : mm (k+1) - (k:ℤ) = z0 + -1 + 1 + 1 := by
      unfold mm
      push_cast
      ring
    rw [ex_d R (mm (k+1)) _ k (z0 + -1 + 1) (z0 + -1 + 1 + 1) (hA (k+1)) h']
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [ChainComplex.next_nat_succ]
    exact ⟨fun h => ex_inj R _ _ _ _ h' (h.trans (map_zero _).symm), fun h => by rw [h, map_zero]⟩

theorem cond_second (S : Set M) (a : singularChain R ↥N p) (b : singularChain R M (p+1))
    (hq : mm p - (p:ℤ) = z0 + -1 + 1) :
    (uS R p N S).f (z0 + -1 + 1)
        (ex R (mm p) _ p (z0 + -1 + 1) (hA p) (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p a)) +
      ((regradeFunctor R (mm p)).obj (singularPair R Sᶜ)).d (z0 + -1) (z0 + -1 + 1)
        (ex R (mm p) _ (p+1) (z0 + -1) (hB p) (pr R Sᶜ (p+1) b)) =
      ex R (mm p) (singularPair R Sᶜ) p (z0 + -1 + 1) hq
        (pr R Sᶜ p (push R p (valN N) a + bd R p b)) := by
  have e1 : (uS R p N S).f (z0 + -1 + 1)
      (ex R (mm p) _ p (z0 + -1 + 1) (hA p) (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p a)) =
      ex R (mm p) (singularPair R Sᶜ) p (z0 + -1 + 1) hq (pr R Sᶜ p (push R p (valN N) a)) := by
    refine (ex_map R (mm p) (incMap R N S) p _ (hA p) _).trans ?_
    exact congrArg _ (pairMap_pr R _ _ (valN N) _ p a)
  have e2 : ((regradeFunctor R (mm p)).obj (singularPair R Sᶜ)).d (z0 + -1) (z0 + -1 + 1)
      (ex R (mm p) _ (p+1) (z0 + -1) (hB p) (pr R Sᶜ (p+1) b)) =
      ex R (mm p) (singularPair R Sᶜ) p (z0 + -1 + 1) hq (pr R Sᶜ p (bd R p b)) := by
    refine (ex_d R (mm p) _ p (z0 + -1) (z0 + -1 + 1) (hB p) hq _).trans ?_
    exact congrArg _ (proj_d R Sᶜ p b)
  rw [e1, e2]
  exact ((map_add _ _ _).trans (congrArg₂ (· + ·) rfl rfl)).symm.trans
    (by rw [← map_add])

theorem d_cel_iff (S : Set M) (a : singularChain R ↥N p) (b : singularChain R M (p+1)) :
    (D R p N S).d z0 (z0 + 1) (cel R p N S a b) = 0 ↔ Cond R p N S a b := by
  rw [D_d, sign_neg_one, neg_one_smul]
  refine Iff.trans neg_eq_zero ?_
  unfold cel
  rw [coneD_apply]
  refine Prod.mk_eq_zero.trans (and_congr ?_ ?_)
  · rw [shiftSign_one, neg_one_smul, neg_eq_zero]
    exact cond_first R p N S a
  · rw [cond_second R p N S a b (hA p), ← pr_eq_zero]
    exact ⟨fun h => ex_inj R _ _ _ _ (hA p) (h.trans (map_zero _).symm),
      fun h => by rw [h, map_zero]⟩

/-! ## Classes -/

abbrev H0 (S : Set M) : ModuleCat.{0} R := (D R p N S).homology z0

theorem iC_inj (S : Set M) : Function.Injective ((D R p N S).iCycles z0) :=
  (ModuleCat.mono_iff_injective ((D R p N S).iCycles z0)).mp inferInstance

open Classical in
def kl (S : Set M) (a : singularChain R ↥N p) (b : singularChain R M (p+1)) : H0 R p N S :=
  if h : Cond R p N S a b then
    (D R p N S).homologyπ z0 (Classical.choose (DR.HomProduct.lift_exists (D R p N S) z0
      (cel R p N S a b) ((d_cel_iff R p N S a b).mpr h)))
  else 0

theorem kl_of (S : Set M) (a : singularChain R ↥N p) (b : singularChain R M (p+1))
    (h : Cond R p N S a b) (c : (D R p N S).cycles z0)
    (hc : (D R p N S).iCycles z0 c = cel R p N S a b) :
    kl R p N S a b = (D R p N S).homologyπ z0 c := by
  unfold kl
  rw [dif_pos h]
  congr 1
  apply iC_inj R p N S
  rw [hc]
  exact Classical.choose_spec (DR.HomProduct.lift_exists (D R p N S) z0
    (cel R p N S a b) ((d_cel_iff R p N S a b).mpr h))

theorem lift_cel (S : Set M) (a : singularChain R ↥N p) (b : singularChain R M (p+1))
    (h : Cond R p N S a b) : ∃ c : (D R p N S).cycles z0,
    (D R p N S).iCycles z0 c = cel R p N S a b :=
  DR.HomProduct.lift_exists (D R p N S) z0 (cel R p N S a b) ((d_cel_iff R p N S a b).mpr h)

theorem cel_add (S : Set M) (a a' : singularChain R ↥N p) (b b' : singularChain R M (p+1)) :
    cel R p N S (a + a') (b + b') = cel R p N S a b + cel R p N S a' b' := by
  unfold cel
  simp only [map_add]
  rfl

theorem cel_smul (S : Set M) (r : R) (a : singularChain R ↥N p) (b : singularChain R M (p+1)) :
    cel R p N S (r • a) (r • b) = r • cel R p N S a b := by
  unfold cel
  simp only [map_smul]
  rfl

theorem cond_add (S : Set M) {a a' : singularChain R ↥N p} {b b' : singularChain R M (p+1)}
    (h : Cond R p N S a b) (h' : Cond R p N S a' b') : Cond R p N S (a + a') (b + b') := by
  refine ⟨rel_add h.1 h'.1, ?_⟩
  have := add_mem h.2 h'.2
  rw [map_add, map_add]
  convert this using 1
  abel

theorem cond_smul (S : Set M) (r : R) {a : singularChain R ↥N p} {b : singularChain R M (p+1)}
    (h : Cond R p N S a b) : Cond R p N S (r • a) (r • b) := by
  refine ⟨rel_smul r h.1, ?_⟩
  rw [map_smul, map_smul, ← smul_add]
  exact Submodule.smul_mem _ r h.2

theorem kl_add (S : Set M) {a a' : singularChain R ↥N p} {b b' : singularChain R M (p+1)}
    (h : Cond R p N S a b) (h' : Cond R p N S a' b') :
    kl R p N S (a + a') (b + b') = kl R p N S a b + kl R p N S a' b' := by
  obtain ⟨c, hc⟩ := lift_cel R p N S a b h
  obtain ⟨c', hc'⟩ := lift_cel R p N S a' b' h'
  rw [kl_of R p N S a b h c hc, kl_of R p N S a' b' h' c' hc',
    kl_of R p N S _ _ (cond_add R p N S h h') (c + c') (by rw [map_add, hc, hc', cel_add]),
    map_add]

theorem kl_smul (S : Set M) (r : R) {a : singularChain R ↥N p} {b : singularChain R M (p+1)}
    (h : Cond R p N S a b) : kl R p N S (r • a) (r • b) = r • kl R p N S a b := by
  obtain ⟨c, hc⟩ := lift_cel R p N S a b h
  rw [kl_of R p N S a b h c hc,
    kl_of R p N S _ _ (cond_smul R p N S r h) (r • c) (by rw [map_smul, hc, cel_smul]),
    map_smul]

theorem kl_surj (S : Set M) (x : H0 R p N S) :
    ∃ a b, Cond R p N S a b ∧ kl R p N S a b = x := by
  obtain ⟨c, hc⟩ := class_surj_int (D R p N S) z0 x
  have hz : (D R p N S).d z0 (z0 + 1) ((D R p N S).iCycles z0 c) = 0 := cycle_closed_int _ _ c
  have key : ∀ z : coneObj (uS R p N S) (z0 + -1), ∃ a b, cel R p N S a b = z := by
    rintro ⟨z1, z2⟩
    obtain ⟨x1, hx1⟩ := ex_surj R (mm p) (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ) p
      (z0 + -1 + 1) (hA p) z1
    obtain ⟨a, ha⟩ := pr_surj (R := R) ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p x1
    obtain ⟨x2, hx2⟩ := ex_surj R (mm p) (singularPair R Sᶜ) (p+1) (z0 + -1) (hB p) z2
    obtain ⟨b, hb⟩ := pr_surj (R := R) Sᶜ (p+1) x2
    refine ⟨a, b, ?_⟩
    unfold cel
    rw [ha, hb, hx1, hx2]
  obtain ⟨a, b, hab⟩ := key ((D R p N S).iCycles z0 c)
  have hcond : Cond R p N S a b := by
    refine (d_cel_iff R p N S a b).mp ?_
    exact (congrArg ((D R p N S).d z0 (z0 + 1)) hab).trans hz
  refine ⟨a, b, hcond, ?_⟩
  rw [kl_of R p N S a b hcond c hab.symm, hc]

theorem kl_eq_zero_iff (S : Set M) {a : singularChain R ↥N p} {b : singularChain R M (p+1)}
    (h : Cond R p N S a b) :
    kl R p N S a b = 0 ↔ ∃ (a' : singularChain R ↥N (p+1)) (b' : singularChain R M (p+2)),
      a - bd R p a' ∈ supp R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p ∧
      b + push R (p+1) (valN N) a' + bd R (p+1) b' ∈ supp R Sᶜ (p+1) := by
  obtain ⟨c, hc⟩ := lift_cel R p N S a b h
  rw [kl_of R p N S a b h c hc]
  have h0 : (D R p N S).homologyπ z0 c = 0 ↔
      ∃ x : (D R p N S).X (-1), (D R p N S).d (-1) (-1 + 1) x = (D R p N S).iCycles z0 c :=
    class_zero_succ (D R p N S) (-1) c
  rw [h0, hc]
  have h1 : mm p - ((p+1 : ℕ):ℤ) = -1 + -1 + 1 := by
    unfold mm
    ring
  have h2 : mm p - ((p+1+1 : ℕ):ℤ) = -1 + -1 := by
    unfold mm
    push_cast
    ring
  have h3 : mm p - (p:ℤ) = -1 + -1 + 1 + 1 := by
    unfold mm
    push_cast
    ring
  have h4 : mm p - ((p+1 : ℕ):ℤ) = -1 + -1 + 1 := h1
  have key : ∀ (a' : singularChain R ↥N (p+1)) (b' : singularChain R M (p+2)),
      (D R p N S).d (-1) (-1 + 1)
        ((ex R (mm p) (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ) (p+1) (-1 + -1 + 1) h1
            (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ (p+1) a'),
          ex R (mm p) (singularPair R Sᶜ) (p+1+1) (-1 + -1) h2 (pr R Sᶜ (p+2) b')) :
          coneObj (uS R p N S) (-1 + -1)) = cel R p N S a b ↔
      (a - bd R p a' ∈ supp R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p ∧
        b + push R (p+1) (valN N) a' + bd R (p+1) b' ∈ supp R Sᶜ (p+1)) := by
    intro a' b'
    have f1 : ((regradeFunctor R (mm p)).obj
          (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ)).d (-1 + -1 + 1) (-1 + -1 + 1 + 1)
          (ex R (mm p) _ (p+1) (-1 + -1 + 1) h1 (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ (p+1) a')) =
        ex R (mm p) _ p (-1 + -1 + 1 + 1) h3
          (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p (bd R p a')) := by
      refine (ex_d R (mm p) _ p (-1 + -1 + 1) (-1 + -1 + 1 + 1) h1 h3 _).trans ?_
      exact congrArg _ (proj_d R _ p a')
    have f2 : (uS R p N S).f (-1 + -1 + 1)
          (ex R (mm p) _ (p+1) (-1 + -1 + 1) h1 (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ (p+1) a')) =
        ex R (mm p) (singularPair R Sᶜ) (p+1) (-1 + -1 + 1) h4
          (pr R Sᶜ (p+1) (push R (p+1) (valN N) a')) := by
      refine (ex_map R (mm p) (incMap R N S) (p+1) _ h1 _).trans ?_
      exact congrArg _ (pairMap_pr R _ _ (valN N) _ (p+1) a')
    have f3 : ((regradeFunctor R (mm p)).obj (singularPair R Sᶜ)).d (-1 + -1) (-1 + -1 + 1)
          (ex R (mm p) _ (p+1+1) (-1 + -1) h2 (pr R Sᶜ (p+2) b')) =
        ex R (mm p) (singularPair R Sᶜ) (p+1) (-1 + -1 + 1) h4
          (pr R Sᶜ (p+1) (bd R (p+1) b')) := by
      refine (ex_d R (mm p) _ (p+1) (-1 + -1) (-1 + -1 + 1) h2 h4 _).trans ?_
      exact congrArg _ (proj_d R Sᶜ (p+1) b')
    rw [D_d', sign_neg_one, neg_one_smul, coneD_apply, shiftSign_one]
    unfold cel
    rw [f1, f2, f3]
    have g : ∀ (x : ((regradeFunctor R (mm p)).obj
          (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ)).X (z0 + -1 + 1))
        (y : ((regradeFunctor R (mm p)).obj (singularPair R Sᶜ)).X (z0 + -1))
        (x' : ((regradeFunctor R (mm p)).obj
          (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ)).X (z0 + -1 + 1))
        (y' : ((regradeFunctor R (mm p)).obj (singularPair R Sᶜ)).X (z0 + -1)),
        (-((-1 : R) • x, y) : _ × _) = (x', y') ↔ x = x' ∧ -y = y' := by
      intro x y x' y'
      rw [Prod.neg_mk, Prod.mk.injEq, neg_one_smul, neg_neg]
    refine (g _ _ _ _).trans (and_congr ?_ ?_)
    · rw [← pr_eq_zero, map_sub, sub_eq_zero]
      exact ⟨fun h => (ex_inj R _ _ _ _ h3 h).symm, fun h => by rw [h]; rfl⟩
    · rw [← pr_eq_zero, ← map_add]
      have e : pr R Sᶜ (p+1) (b + push R (p+1) (valN N) a' + bd R (p+1) b') =
          pr R Sᶜ (p+1) b +
            (pr R Sᶜ (p+1) (push R (p+1) (valN N) a') + pr R Sᶜ (p+1) (bd R (p+1) b')) := by
        rw [add_assoc, map_add, map_add]
      rw [e, add_eq_zero_iff_neg_eq]
      constructor
      · intro h
        have h'' : -(ex R (mm p) (singularPair R Sᶜ) (p+1) (-1 + -1 + 1) h4
              (pr R Sᶜ (p+1) (push R (p+1) (valN N) a') + pr R Sᶜ (p+1) (bd R (p+1) b'))) =
            ex R (mm p) (singularPair R Sᶜ) (p+1) (-1 + -1 + 1) h4 (pr R Sᶜ (p+1) b) := h
        have h' := ex_inj R (mm p) (singularPair R Sᶜ) (p+1) (-1 + -1 + 1) h4
          (a₁ := -(pr R Sᶜ (p+1) (push R (p+1) (valN N) a') + pr R Sᶜ (p+1) (bd R (p+1) b')))
          (a₂ := pr R Sᶜ (p+1) b) (by rw [map_neg]; exact h'')
        rw [← h', neg_neg]
      · intro h
        show -(ex R (mm p) (singularPair R Sᶜ) (p+1) (-1 + -1 + 1) h4
              (pr R Sᶜ (p+1) (push R (p+1) (valN N) a') + pr R Sᶜ (p+1) (bd R (p+1) b'))) =
            ex R (mm p) (singularPair R Sᶜ) (p+1) (-1 + -1 + 1) h4 (pr R Sᶜ (p+1) b)
        rw [← h, map_neg, neg_neg]
  constructor
  · rintro ⟨x, hx⟩
    have rep : ∀ z : coneObj (uS R p N S) (-1 + -1),
        ∃ a' b', ((ex R (mm p) (singularPair R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ) (p+1)
            (-1 + -1 + 1) h1 (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ (p+1) a'),
          ex R (mm p) (singularPair R Sᶜ) (p+1+1) (-1 + -1) h2 (pr R Sᶜ (p+2) b')) :
          coneObj (uS R p N S) (-1 + -1)) = z := by
      rintro ⟨z1, z2⟩
      obtain ⟨x1, hx1⟩ := ex_surj R (mm p) _ (p+1) _ h1 z1
      obtain ⟨a', ha⟩ := pr_surj (R := R) ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ (p+1) x1
      obtain ⟨x2, hx2⟩ := ex_surj R (mm p) _ (p+1+1) _ h2 z2
      obtain ⟨b', hb⟩ := pr_surj (R := R) Sᶜ (p+2) x2
      refine ⟨a', b', ?_⟩
      rw [ha, hb, hx1, hx2]
    obtain ⟨a', b', hz⟩ := rep x
    exact ⟨a', b', (key a' b').mp ((congrArg _ hz).trans hx)⟩
  · rintro ⟨a', b', h⟩
    exact ⟨_, (key a' b').mpr h⟩

/-! ## Restriction -/

theorem res_comm (S T : Set M) (h : T ⊆ S) :
    pairMap R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ ((Subtype.val : ↥N → M) ⁻¹' T)ᶜ
        (ContinuousMap.id ↥N) (fun x hx hxT => hx (h hxT)) ≫ incMap R N T =
      incMap R N S ≫ pairMap R Sᶜ Tᶜ (ContinuousMap.id M) (fun x hx hxT => hx (h hxT)) := by
  unfold incMap
  rw [pairMap_comp, pairMap_comp]
  rfl

def resD (S T : Set M) (h : T ⊆ S) : D R p N S ⟶ D R p N T :=
  shiftMap (coneMapC (uS R p N S) (uS R p N T)
    ((regradeFunctor R (mm p)).map (pairMap R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ
      ((Subtype.val : ↥N → M) ⁻¹' T)ᶜ (ContinuousMap.id ↥N) (fun x hx hxT => hx (h hxT))))
    ((regradeFunctor R (mm p)).map
      (pairMap R Sᶜ Tᶜ (ContinuousMap.id M) (fun x hx hxT => hx (h hxT))))
    (fun n x => by
      have e := congrArg (fun g => ((regradeFunctor R (mm p)).map g).f n)
        (res_comm R N S T h)
      simp only [Functor.map_comp, HomologicalComplex.comp_f] at e
      exact ConcreteCategory.congr_hom e x)) (-1)

def resS (S T : Set M) (h : T ⊆ S) : H0 R p N S →ₗ[R] H0 R p N T :=
  (HomologicalComplex.homologyMap (resD R p N S T h) z0).hom

theorem resD_cel (S T : Set M) (h : T ⊆ S) (a : singularChain R ↥N p)
    (b : singularChain R M (p+1)) :
    (resD R p N S T h).f z0 (cel R p N S a b) = cel R p N T a b := by
  have f1 : ((regradeFunctor R (mm p)).map (pairMap R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ
        ((Subtype.val : ↥N → M) ⁻¹' T)ᶜ (ContinuousMap.id ↥N)
        (fun x hx hxT => hx (h hxT)))).f (z0 + -1 + 1)
        (ex R (mm p) _ p (z0 + -1 + 1) (hA p) (pr R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ p a)) =
      ex R (mm p) _ p (z0 + -1 + 1) (hA p) (pr R ((Subtype.val : ↥N → M) ⁻¹' T)ᶜ p a) := by
    refine (ex_map R (mm p) _ p _ (hA p) _).trans ?_
    refine congrArg _ ((pairMap_pr R _ _ (ContinuousMap.id ↥N) _ p a).trans ?_)
    rw [push_id]
  have f2 : ((regradeFunctor R (mm p)).map
        (pairMap R Sᶜ Tᶜ (ContinuousMap.id M) (fun x hx hxT => hx (h hxT)))).f (z0 + -1)
        (ex R (mm p) _ (p+1) (z0 + -1) (hB p) (pr R Sᶜ (p+1) b)) =
      ex R (mm p) _ (p+1) (z0 + -1) (hB p) (pr R Tᶜ (p+1) b) := by
    refine (ex_map R (mm p) _ (p+1) _ (hB p) _).trans ?_
    refine congrArg _ ((pairMap_pr R _ _ (ContinuousMap.id M) _ (p+1) b).trans ?_)
    rw [push_id]
  exact Prod.ext f1 f2

theorem cond_mono (S T : Set M) (h : T ⊆ S) {a : singularChain R ↥N p}
    {b : singularChain R M (p+1)} (hc : Cond R p N S a b) : Cond R p N T a b :=
  ⟨rel_mono (compl_subset_compl.mpr (preimage_mono h)) hc.1,
    supp_mono (compl_subset_compl.mpr h) _ hc.2⟩

theorem resS_kl (S T : Set M) (h : T ⊆ S) {a : singularChain R ↥N p}
    {b : singularChain R M (p+1)} (hc : Cond R p N S a b) :
    resS R p N S T h (kl R p N S a b) = kl R p N T a b := by
  obtain ⟨c, hcc⟩ := lift_cel R p N S a b hc
  rw [kl_of R p N S a b hc c hcc]
  have e1 : resS R p N S T h ((D R p N S).homologyπ z0 c) =
      (D R p N T).homologyπ z0 (HomologicalComplex.cyclesMap (resD R p N S T h) z0 c) :=
    map_class_int (resD R p N S T h) z0 c
  rw [e1]
  symm
  refine kl_of R p N T a b (cond_mono R p N S T h hc) _ ?_
  have e2 := map_cycle_int (resD R p N S T h) z0 c
  rw [e2, hcc, resD_cel]

theorem resS_resS (S T U : Set M) (h : T ⊆ S) (g : U ⊆ T) (x : H0 R p N S) :
    resS R p N T U g (resS R p N S T h x) = resS R p N S U (g.trans h) x := by
  obtain ⟨a, b, hc, rfl⟩ := kl_surj R p N S x
  rw [resS_kl R p N S T h hc, resS_kl R p N T U g (cond_mono R p N S T h hc),
    resS_kl R p N S U (g.trans h) hc]

theorem resS_self (S : Set M) (h : S ⊆ S) (x : H0 R p N S) : resS R p N S S h x = x := by
  obtain ⟨a, b, hc, rfl⟩ := kl_surj R p N S x
  rw [resS_kl R p N S S h hc]

theorem resS_bij (S T : Set M) (h : T ⊆ S) (h' : S ⊆ T) :
    Function.Bijective (resS R p N S T h) := by
  refine ⟨Function.LeftInverse.injective (g := resS R p N T S h') (fun x => ?_),
    Function.RightInverse.surjective (g := resS R p N T S h') (fun x => ?_)⟩
  · rw [resS_resS, resS_self]
  · rw [resS_resS, resS_self]

/-! ## Supports missing `N`: relative homology of `M` -/

theorem cond_zero_iff (S : Set M) (b : singularChain R M (p+1)) :
    Cond R p N S 0 b ↔ PRel R Sᶜ (p+1) b := by
  unfold Cond
  rw [rel_succ, map_zero, zero_add]
  exact and_iff_right (rel_of_supp (zero_mem _))

theorem kl_wd (S : Set M) {b b' : singularChain R M (p+1)} (h : PRel R Sᶜ (p+1) b)
    (h' : PRel R Sᶜ (p+1) b') (e : cl R Sᶜ (p+1) b = cl R Sᶜ (p+1) b') :
    kl R p N S 0 b = kl R p N S 0 b' := by
  have hs : PRel R Sᶜ (p+1) (b - b') := by
    have := rel_add h (rel_smul (-1 : R) h')
    rwa [neg_one_smul, ← sub_eq_add_neg] at this
  have h0 : cl R Sᶜ (p+1) (b - b') = 0 := by
    have e' := cl_add hs h'
    rw [sub_add_cancel, e] at e'
    exact add_left_eq_self.mp e'.symm
  obtain ⟨q, hq⟩ := (cl_eq_zero_iff hs).mp h0
  have hk : kl R p N S 0 (b - b') = 0 := by
    refine (kl_eq_zero_iff R p N S ((cond_zero_iff R p N S _).mpr hs)).mpr ⟨0, -q, ?_, ?_⟩
    · rw [map_zero, sub_zero]
      exact zero_mem _
    · rw [map_zero, add_zero, map_neg, ← sub_eq_add_neg]
      exact hq
  have := kl_add R p N S ((cond_zero_iff R p N S _).mpr h')
    ((cond_zero_iff R p N S _).mpr hs)
  rw [add_zero, add_sub_cancel, hk, add_zero] at this
  exact this

def rep (S : Set M) (x : (singularPair R Sᶜ).homology (p+1)) : singularChain R M (p+1) :=
  Classical.choose (cl_surj Sᶜ (p+1) x)

theorem rep_spec (S : Set M) (x : (singularPair R Sᶜ).homology (p+1)) :
    PRel R Sᶜ (p+1) (rep R p S x) ∧ cl R Sᶜ (p+1) (rep R p S x) = x :=
  Classical.choose_spec (cl_surj Sᶜ (p+1) x)

/-- The map `H_n(M, M ∖ S) → H⁰F•(S)`, `b ↦ (0, b)`. -/
def io (S : Set M) : (singularPair R Sᶜ).homology (p+1) →ₗ[R] H0 R p N S where
  toFun x := kl R p N S 0 (rep R p S x)
  map_add' x y := by
    have hx := rep_spec R p S x
    have hy := rep_spec R p S y
    have hxy := rep_spec R p S (x+y)
    have s := kl_add R p N S ((cond_zero_iff R p N S _).mpr hx.1)
      ((cond_zero_iff R p N S _).mpr hy.1)
    rw [add_zero] at s
    rw [← s]
    exact kl_wd R p N S hxy.1 (rel_add hx.1 hy.1)
      (by rw [cl_add hx.1 hy.1, hx.2, hy.2, hxy.2])
  map_smul' r x := by
    have hx := rep_spec R p S x
    have hrx := rep_spec R p S (r • x)
    have s := kl_smul R p N S r ((cond_zero_iff R p N S _).mpr hx.1)
    rw [smul_zero] at s
    rw [RingHom.id_apply, ← s]
    exact kl_wd R p N S hrx.1 (rel_smul r hx.1) (by rw [cl_smul r hx.1, hx.2, hrx.2])

theorem io_cl (S : Set M) {b : singularChain R M (p+1)} (h : PRel R Sᶜ (p+1) b) :
    io R p N S (cl R Sᶜ (p+1) b) = kl R p N S 0 b :=
  kl_wd R p N S (rep_spec R p S _).1 h (rep_spec R p S _).2

theorem resS_io (S T : Set M) (h : T ⊆ S) (x : (singularPair R Sᶜ).homology (p+1)) :
    resS R p N S T h (io R p N S x) =
      io R p N T (rs Sᶜ Tᶜ (compl_subset_compl.mpr h) (p+1) x) := by
  obtain ⟨b, hb, rfl⟩ := cl_surj Sᶜ (p+1) x
  rw [io_cl R p N S hb, resS_kl R p N S T h ((cond_zero_iff R p N S _).mpr hb),
    rs_cl (compl_subset_compl.mpr h) hb,
    io_cl R p N T (rel_mono (compl_subset_compl.mpr h) hb)]

theorem io_bij (S : Set M) (hS : (Subtype.val : ↥N → M) ⁻¹' S = ∅) :
    Function.Bijective (io R p N S) := by
  have hmaps : MapsTo (valN N) (Set.univ : Set ↥N) Sᶜ := fun x _ hx => by
    have : x ∈ (Subtype.val : ↥N → M) ⁻¹' S := hx
    rw [hS] at this
    exact this
  have hpush : ∀ (k : ℕ) (a : singularChain R ↥N k), push R k (valN N) a ∈ supp R Sᶜ k :=
    fun k a => push_supp (valN N) hmaps (mem_supp_univ R k a)
  have huniv : ∀ (k : ℕ) (a : singularChain R ↥N k),
      a ∈ supp R ((Subtype.val : ↥N → M) ⁻¹' S)ᶜ k := by
    intro k a
    rw [hS, compl_empty]
    exact mem_supp_univ R k a
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := cl_surj Sᶜ (p+1) x
    rw [io_cl R p N S hb] at hx
    obtain ⟨a', b', _, h2⟩ := (kl_eq_zero_iff R p N S ((cond_zero_iff R p N S _).mpr hb)).mp hx
    refine (cl_eq_zero_iff hb).mpr ⟨-b', ?_⟩
    rw [map_neg, sub_neg_eq_add]
    have := sub_mem h2 (hpush (p+1) a')
    convert this using 1
    abel
  · intro x
    obtain ⟨a, b, hc, rfl⟩ := kl_surj R p N S x
    have hbd : bd R p b ∈ supp R Sᶜ p := by
      have := sub_mem hc.2 (hpush p a)
      rwa [add_sub_cancel_left] at this
    have hb : PRel R Sᶜ (p+1) b := (rel_succ _ _ _).mpr hbd
    have hca : Cond R p N S a 0 := by
      refine ⟨hc.1, ?_⟩
      rw [map_zero, add_zero]
      exact hpush p a
    have s := kl_add R p N S hca ((cond_zero_iff R p N S _).mpr hb)
    rw [add_zero, zero_add] at s
    have hz : kl R p N S a 0 = 0 := by
      refine (kl_eq_zero_iff R p N S hca).mpr ⟨0, 0, ?_, ?_⟩
      · rw [map_zero, sub_zero]
        exact huniv p a
      · rw [map_zero, map_zero, add_zero, add_zero]
        exact zero_mem _
    refine ⟨cl R Sᶜ (p+1) b, ?_⟩
    rw [io_cl R p N S hb, s, hz, zero_add]

/-! ## Compact continuity on `M` -/

/-- The K-complex `F•` on compacta of `M` (the case `X = M` without compactification). -/
def BK : KComplex R M :=
  objectwiseShift (kCone (subspacePairArrow R (p+1) N)) (-1)

theorem BK_obj (K : KSet M) : (BK R p N).obj K = D R p N K.1 := rfl

theorem resH_BK (K L : KSet M) (h : L.1 ⊆ K.1) (x : H0 R p N K.1) :
    resH (BK R p N) z0 K L h x = resS R p N K.1 L.1 h x := rfl

variable [T2Space M] [LocallyCompactSpace M]

theorem homK_BK (hNc : IsClosed N) : homK (BK R p N) := by
  haveI : LocallyCompactSpace ↥N := hNc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have hcont : ∀ K : KSet M, K.1 = ⋂₀ ((fun L : KSet M => L.1) '' {L : KSet M | K.1 ⊆ interior L.1}) := by
    intro K
    apply Subset.antisymm
    · rintro z hz _ ⟨L, hL, rfl⟩
      exact interior_subset (hL hz)
    · intro z hz
      by_contra hzK
      obtain ⟨L, hL, hKL, hLz⟩ := exists_compact_between K.2
        (isOpen_compl_singleton (x := z)) (fun y hy h => hzK (h ▸ hy))
      exact hLz (hz _ ⟨⟨L, hL⟩, hKL, rfl⟩) rfl
  have htgt : homK (supportPairK R (((p+1 : ℕ):ℤ) - 1) (ambientFamily M)) :=
    ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux.supportPair_homK R _ (ambientFamily M)
      rfl (fun K => K.2.isClosed) (fun _ _ _ h => h) (fun _ _ _ h => h) (fun K => hcont K)
  have hsrc : homK (supportPairK R (((p+1 : ℕ):ℤ) - 1) (subspaceFamily N)) := by
    refine ImplicitAtlas.Impl.Full.HA.ReliefConvention.KSheafAux.supportPair_homK R _
      (subspaceFamily N) rfl (fun K => K.2.isClosed.preimage continuous_subtype_val) ?_ ?_ ?_
    · intro A B U h
      show (Subtype.val : ↥N → M) ⁻¹' U.1 = _
      rw [h, preimage_union]
      rfl
    · intro A B I h
      show (Subtype.val : ↥N → M) ⁻¹' I.1 = _
      rw [h, preimage_inter]
      rfl
    · intro K
      show (Subtype.val : ↥N → M) ⁻¹' K.1 = _
      ext y
      constructor
      · rintro h _ ⟨L, hL, rfl⟩
        exact show y.1 ∈ L.1 from interior_subset (hL h)
      · intro h
        show y.1 ∈ K.1
        rw [hcont K]
        rintro _ ⟨L, hL, rfl⟩
        exact h _ ⟨L, hL, rfl⟩
  have hcone : homK (kCone (subspacePairArrow R (p+1) N)) :=
    (ImplicitAtlas.Full.XP.descent_proved (R := R) (X := M)).2.1
      (subspacePairArrow R (p+1) N) hsrc htgt
  exact ImplicitAtlas.Impl.Full.HA.HocolimSupport.homK_shift_general R M
    (kCone (subspacePairArrow R (p+1) N)) (-1) hcone

theorem cont_surj (hNc : IsClosed N) (K : KSet M) (a : H0 R p N K.1) :
    ∃ L : KSet M, K.1 ⊆ interior L.1 ∧ ∃ h : K.1 ⊆ L.1, ∃ b : H0 R p N L.1,
      resS R p N L.1 K.1 h b = a := by
  obtain ⟨L, hL, h, b, hb⟩ := ((homK_BK R p N hNc).2.2 K z0).1 a
  exact ⟨L, hL, h, b, hb⟩

theorem cont_zero (hNc : IsClosed N) (K L : KSet M) (hKL : K.1 ⊆ interior L.1)
    (b : H0 R p N L.1) (hb : resS R p N L.1 K.1 (hKL.trans interior_subset) b = 0) :
    ∃ L' : KSet M, K.1 ⊆ interior L'.1 ∧ ∃ g : L'.1 ⊆ L.1, resS R p N L.1 L'.1 g b = 0 := by
  obtain ⟨L', hL', g, h⟩ := ((homK_BK R p N hNc).2.2 K z0).2 L hKL
    (hKL.trans interior_subset) b hb
  exact ⟨L', hL', g, h⟩

end ImplicitAtlas.Impl.Full.HA.ReliefConvention.SheafComp

end
