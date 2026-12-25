import ImplicitAtlas.Specs.Full.HA.CompactCechComparison
import ImplicitAtlas.Specs.Full.HA.HomotopyDescent
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic

/-!
# Pardon Lemma A.4.17

A K-presheaf of complexes which vanishes on the empty set, is compact-continuous, has cohomology
bounded below uniformly and has acyclic stalks has vanishing compact Čech cohomology.

The proof works directly on the Čech total complex of a finite cover.  A total cocycle is
made to vanish column by column: in column `k` its component is a cocycle of the internal
differential, which has primitives after a refinement of the cover (acyclic stalks and compact
continuity).  From the column where the internal degree drops below the uniform bound on,
primitives exist without refining, and a cover has only finitely many columns.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech ImplicitAtlas.Full.DR

namespace ImplicitAtlas.Full.HA.CompactCech.NormAcyclic

variable {R : Type} [CommRing R]

/-! ### Cycles and boundaries of complexes of modules -/

theorem exists_cycle (A : CochainComplex (ModuleCat.{0} R) ℤ) (j : ℤ) (z : A.X j)
    (hz : A.d j (j + 1) z = 0) : ∃ c : A.cycles j, A.iCycles j c = z := by
  let k : ModuleCat.of R R ⟶ A.X j := ModuleCat.ofHom (LinearMap.toSpanSingleton R (A.X j) z)
  have hk : k ≫ A.d j (j + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    show A.d j (j + 1) ((1 : R) • z) = 0
    rw [one_smul]
    exact hz
  refine ⟨A.liftCycles k (j + 1) (by simp) hk (1 : R), ?_⟩
  rw [← ModuleCat.comp_apply, HomologicalComplex.liftCycles_i]
  exact one_smul R z

theorem iCycles_toCycles_apply (A : CochainComplex (ModuleCat.{0} R) ℤ) (i j : ℤ) (y : A.X i) :
    A.iCycles j (A.toCycles i j y) = A.d i j y := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]

theorem homologyπ_toCycles_apply (A : CochainComplex (ModuleCat.{0} R) ℤ) (i j : ℤ) (y : A.X i) :
    A.homologyπ j (A.toCycles i j y) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
  rfl

theorem exists_primitive_of_homologyπ (A : CochainComplex (ModuleCat.{0} R) ℤ) (i j : ℤ)
    (hij : (ComplexShape.up ℤ).prev j = i) (c : A.cycles j) (hc : A.homologyπ j c = 0) :
    ∃ y : A.X i, A.d i j y = A.iCycles j c := by
  let S : ShortComplex (ModuleCat.{0} R) :=
    ShortComplex.mk (A.toCycles i j) (A.homologyπ j) (A.toCycles_comp_homologyπ i j)
  have hex : S.Exact := ShortComplex.exact_of_g_is_cokernel S (A.homologyIsCokernel i j hij)
  rw [ShortComplex.moduleCat_exact_iff] at hex
  obtain ⟨y, hy⟩ := hex c hc
  refine ⟨y, ?_⟩
  rw [← iCycles_toCycles_apply]
  exact congrArg (A.iCycles j) hy

theorem d_eq_zero_of_eq {A : CochainComplex (ModuleCat.{0} R) ℤ} {j k k' : ℤ} (e : k = k')
    {z : A.X j} (h : A.d j k z = 0) : A.d j k' z = 0 := by
  subst e
  exact h

theorem exists_prim_of_acyclicAt (A : CochainComplex (ModuleCat.{0} R) ℤ) (i j jn : ℤ)
    (hij : i + 1 = j) (hjn : j + 1 = jn) (h : AcyclicAt A j) (z : A.X j)
    (hz : A.d j jn z = 0) : ∃ y : A.X i, A.d i j y = z := by
  obtain rfl : i = j - 1 := by omega
  exact h z (d_eq_zero_of_eq hjn.symm hz)

theorem acyclicAt_of_subsingleton_homology (A : CochainComplex (ModuleCat.{0} R) ℤ) (j : ℤ)
    (h : Subsingleton ↥(A.homology j)) : AcyclicAt A j := by
  refine (acyclicAt_iff_zero A j).2 ((IsZero.iff_id_eq_zero _).2 ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact Subsingleton.elim _ _

/-! ### Local primitives -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem res_res_homology (F : KComplex R X) (j : ℤ) (K L M : KSet X) (h : L.1 ⊆ K.1)
    (g : M.1 ⊆ L.1) (a : (F.obj K).homology j) :
    resH F j L M g (resH F j K L h a) = resH F j K M (g.trans h) a := by
  unfold resH
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, F.res_comp]

/-- A cocycle over a compact set has primitives near every point. -/
theorem local_primitive (F : KComplex R X) (h0 : emptyDescent F) (hc : compactContinuity F)
    (ha : acyclicStalks F) (K : KSet X) (i j jn : ℤ) (hij : i + 1 = j) (hjn : j + 1 = jn)
    (z : (F.obj K).X j) (hz : (F.obj K).d j jn z = 0) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ (L : KSet X) (h : L.1 ⊆ K.1), L.1 ⊆ V →
      ∃ y : (F.obj L).X i, (F.obj L).d i j y = (F.res K L h).f j z := by
  have hres : ∀ (L : KSet X) (h : L.1 ⊆ K.1),
      (F.obj L).d j jn ((F.res K L h).f j z) = 0 := by
    intro L h
    rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply, hz, map_zero]
  by_cases hx : x ∈ K.1
  swap
  · refine ⟨K.1ᶜ, K.2.isClosed.isOpen_compl, hx, fun L h hL => ?_⟩
    have hLe : L = ⟨∅, isCompact_empty⟩ := by
      apply Subtype.ext
      exact Set.eq_empty_iff_forall_not_mem.mpr fun y hy => hL hy (h hy)
    have h0L : AcyclicAt (F.obj L) j := by
      rw [hLe]
      exact h0 j
    exact exists_prim_of_acyclicAt _ i j jn hij hjn h0L _ (hres L h)
  · have hz' : (F.obj K).d j (j + 1) z = 0 := d_eq_zero_of_eq hjn.symm hz
    obtain ⟨c, hcz⟩ := exists_cycle (F.obj K) j z hz'
    set a : (F.obj K).homology j := (F.obj K).homologyπ j c with haK
    obtain ⟨M, hM, hKM, b, hb⟩ := (hc K j).1 a
    have hxM : x ∈ interior M.1 := hM hx
    let P : KSet X := ⟨{x}, isCompact_singleton⟩
    have hPM : P.1 ⊆ M.1 := Set.singleton_subset_iff.mpr (interior_subset hxM)
    have hPsub : Subsingleton ↥((F.obj P).homology j) := ha x j
    have hPint : M ∈ {L : KSet X | P.1 ⊆ interior L.1} := Set.singleton_subset_iff.mpr hxM
    obtain ⟨M', hM', g, hb'⟩ := (hc P j).2 M hPint hPM b (Subsingleton.elim _ _)
    have hxM' : x ∈ interior M'.1 := hM' (Set.mem_singleton x)
    refine ⟨interior M'.1, isOpen_interior, hxM', fun L h hL => ?_⟩
    have hLM' : L.1 ⊆ M'.1 := hL.trans interior_subset
    have ha0 : resH F j K L h a = 0 := by
      rw [← hb, res_res_homology,
        ← res_res_homology F j M M' L g hLM' b, hb', map_zero]
    have hπ : (F.obj L).homologyπ j (HomologicalComplex.cyclesMap (F.res K L h) j c) = 0 := by
      rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyπ_naturality, ModuleCat.comp_apply]
      exact ha0
    obtain ⟨y, hy⟩ := exists_primitive_of_homologyπ (F.obj L) i j
      (by rw [CochainComplex.prev]; omega) _ hπ
    refine ⟨y, hy.trans ?_⟩
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply, hcz]

/-! ### Columns of the total complex -/

variable (F : KComplex R X)

theorem cast_column_zero {n : ℕ} (C : CompactCover X n) (p : ℕ) {i j : ℤ} (e : i = j) :
    cast (congrArg (CechColumn C F p) e) 0 = 0 := by
  subst e
  rfl

/-- A cochain concentrated in one column. -/
def single {n : ℕ} (C : CompactCover X n) (q : ℤ) (k : ℕ)
    (y : CechColumn C F k (q - (k : ℤ))) : CechGraded C F q :=
  fun p => if h : k = p then
    cast (by subst h; rfl : CechColumn C F k (q - (k : ℤ)) = CechColumn C F p (q - (p : ℤ))) y
  else 0

theorem single_self {n : ℕ} (C : CompactCover X n) (q : ℤ) (k : ℕ)
    (y : CechColumn C F k (q - (k : ℤ))) : single F C q k y k = y := by
  simp [single]

theorem single_ne {n : ℕ} (C : CompactCover X n) (q : ℤ) (k p : ℕ)
    (y : CechColumn C F k (q - (k : ℤ))) (h : k ≠ p) : single F C q k y p = 0 := by
  unfold single
  rw [dif_neg h]

theorem cechD_single_lt {n : ℕ} (C : CompactCover X n) (q : ℤ) (k p : ℕ)
    (y : CechColumn C F k (q - (k : ℤ))) (h : p < k) :
    cechD C F q (single F C q k y) p = 0 := by
  cases p with
  | zero =>
    funext T
    rw [cechD_zero, single_ne F C q k 0 y (by omega), Pi.zero_apply, map_zero]
    rfl
  | succ p =>
    rw [cechD_succ, single_ne F C q k p y (by omega), map_zero,
      cast_column_zero F C (p + 1) (by omega), zero_add]
    funext T
    rw [single_ne F C q k (p + 1) y (by omega), Pi.zero_apply, map_zero, smul_zero]
    rfl

theorem cechD_single_self {n : ℕ} (C : CompactCover X n) (q : ℤ) (k : ℕ)
    (y : CechColumn C F k (q - (k : ℤ))) (T : {T : Finset (Fin n) // T.card = k + 1}) :
    cechD C F q (single F C q k y) k T =
      ((-1 : R) ^ k) •
        (F.obj (C.overlap T.val)).d (q - (k : ℤ)) (q + 1 - (k : ℤ)) (y T) := by
  cases k with
  | zero =>
    rw [cechD_zero, single_self, pow_zero, one_smul]
  | succ k =>
    rw [cechD_succ, single_ne F C q (k + 1) k y (by omega), map_zero,
      cast_column_zero F C (k + 1) (by omega), zero_add, single_self]

/-- The internal component in the first non-vanishing column of a total cocycle is a cocycle. -/
theorem column_cocycle {n : ℕ} (C : CompactCover X n) (q : ℤ) (u : CechGraded C F q)
    (hu : cechD C F q u = 0) (k : ℕ) (hk : ∀ p < k, u p = 0)
    (T : {T : Finset (Fin n) // T.card = k + 1}) :
    (F.obj (C.overlap T.val)).d (q - (k : ℤ)) (q + 1 - (k : ℤ)) (u k T) = 0 := by
  have h := congrFun (congrFun hu k)
  cases k with
  | zero =>
    have h' := h T
    rw [cechD_zero] at h'
    exact h'
  | succ k =>
    have h' := h T
    rw [cechD_succ, hk k (by omega), map_zero, cast_column_zero F C (k + 1) (by omega),
      zero_add] at h'
    have h'' : ((-1 : R) ^ (k + 1)) •
        (F.obj (C.overlap T.val)).d (q - ((k + 1 : ℕ) : ℤ)) (q + 1 - ((k + 1 : ℕ) : ℤ))
          (u (k + 1) T) = 0 := h'
    rcases neg_one_pow_eq_or R (k + 1) with hs | hs
    · rwa [hs, one_smul] at h''
    · rwa [hs, neg_one_smul, neg_eq_zero] at h''

/-! ### Classes -/

/-- The cocycle `c` on the cover `C` represents the Čech class `a` and vanishes in all columns
below `k`. -/
def Rep (q0 : ℤ) (a : compactCechH F (q0 + 1)) (k : ℕ) : Prop :=
  ∃ (n : ℕ) (C : CompactCover X n) (c : (compactTotal C F).cycles (q0 + 1)),
    (refinementRelations F (q0 + 1)).mkQ
        (coverIn F (q0 + 1) C ((compactTotal C F).homologyπ (q0 + 1) c)) = a ∧
      ∀ p < k, ((compactTotal C F).iCycles (q0 + 1) c : CechGraded C F (q0 + 1)) p = 0

theorem cocycle_of_cycle {n : ℕ} (C : CompactCover X n) (q : ℤ)
    (c : (compactTotal C F).cycles q) :
    cechD C F q ((compactTotal C F).iCycles q c : CechGraded C F q) = 0 := by
  have h : (compactTotal C F).d q (q + 1) ((compactTotal C F).iCycles q c) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
    rfl
  rw [cechTotal_d] at h
  exact h

/-- Removing the column `k` of a cocycle by primitives of its components. -/
theorem reduce_column {n : ℕ} (C : CompactCover X n) (q0 : ℤ)
    (c : (compactTotal C F).cycles (q0 + 1)) (k : ℕ)
    (hk : ∀ p < k, ((compactTotal C F).iCycles (q0 + 1) c : CechGraded C F (q0 + 1)) p = 0)
    (hy : ∀ T : {T : Finset (Fin n) // T.card = k + 1},
      ∃ y : (F.obj (C.overlap T.val)).X (q0 - (k : ℤ)),
        (F.obj (C.overlap T.val)).d (q0 - (k : ℤ)) (q0 + 1 - (k : ℤ)) y =
          ((compactTotal C F).iCycles (q0 + 1) c : CechGraded C F (q0 + 1)) k T) :
    ∃ c' : (compactTotal C F).cycles (q0 + 1),
      (compactTotal C F).homologyπ (q0 + 1) c' = (compactTotal C F).homologyπ (q0 + 1) c ∧
      ∀ p < k + 1,
        ((compactTotal C F).iCycles (q0 + 1) c' : CechGraded C F (q0 + 1)) p = 0 := by
  choose y hy using hy
  let s : CechColumn C F k (q0 - (k : ℤ)) := fun T => ((-1 : R) ^ k) • y T
  let w : CechGraded C F q0 := single F C q0 k s
  refine ⟨c - (compactTotal C F).toCycles q0 (q0 + 1) w, ?_, fun p hp => ?_⟩
  · rw [map_sub, homologyπ_toCycles_apply, sub_zero]
  have hi : (show CechGraded C F (q0 + 1) from (compactTotal C F).iCycles (q0 + 1)
        (c - (compactTotal C F).toCycles q0 (q0 + 1) w)) =
      (show CechGraded C F (q0 + 1) from (compactTotal C F).iCycles (q0 + 1) c) -
        cechD C F q0 w := by
    have h1 : (compactTotal C F).iCycles (q0 + 1)
        (c - (compactTotal C F).toCycles q0 (q0 + 1) w) =
        (compactTotal C F).iCycles (q0 + 1) c - (compactTotal C F).d q0 (q0 + 1) w := by
      rw [map_sub, iCycles_toCycles_apply]
    rw [cechTotal_d] at h1
    exact h1
  change (show CechGraded C F (q0 + 1) from (compactTotal C F).iCycles (q0 + 1)
        (c - (compactTotal C F).toCycles q0 (q0 + 1) w)) p = 0
  rw [hi]
  change ((compactTotal C F).iCycles (q0 + 1) c : CechGraded C F (q0 + 1)) p -
    cechD C F q0 w p = 0
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with h | rfl
  · rw [hk p h, cechD_single_lt F C q0 k p s h, sub_zero]
  · rw [sub_eq_zero]
    funext T
    rw [cechD_single_self]
    change _ = ((-1 : R) ^ p) •
      (F.obj (C.overlap T.val)).d (q0 - (p : ℤ)) (q0 + 1 - (p : ℤ)) (((-1 : R) ^ p) • y T)
    rw [map_smul, smul_smul, ← pow_add, Even.neg_one_pow ⟨p, rfl⟩, one_smul]
    exact (hy T).symm

/-- The refining step: after a refinement the next column can be removed. -/
theorem rep_succ (h0 : emptyDescent F) (hc : compactContinuity F) (ha : acyclicStalks F)
    (q0 : ℤ) (a : compactCechH F (q0 + 1)) (k : ℕ) (h : Rep F q0 a k) : Rep F q0 a (k + 1) := by
  classical
  obtain ⟨n, C, c, hca, hk⟩ := h
  let u : CechGraded C F (q0 + 1) := (compactTotal C F).iCycles (q0 + 1) c
  have hu : cechD C F (q0 + 1) u = 0 := cocycle_of_cycle F C (q0 + 1) c
  have hloc : ∀ (x : X) (T : {T : Finset (Fin n) // T.card = k + 1}),
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ (L : KSet X) (h : L.1 ⊆ (C.overlap T.val).1),
        L.1 ⊆ V → ∃ y : (F.obj L).X (q0 - (k : ℤ)),
          (F.obj L).d (q0 - (k : ℤ)) (q0 + 1 - (k : ℤ)) y =
            (F.res (C.overlap T.val) L h).f (q0 + 1 - (k : ℤ)) (u k T) :=
    fun x T => local_primitive F h0 hc ha (C.overlap T.val) (q0 - (k : ℤ))
      (q0 + 1 - (k : ℤ)) (q0 + 1 + 1 - (k : ℤ)) (by omega) (by omega) (u k T)
      (column_cocycle F C (q0 + 1) u hu k hk T) x
  choose V hVo hxV hV using hloc
  let W : X → Set X := fun x => ⋂ T : {T : Finset (Fin n) // T.card = k + 1}, V x T
  have hWo : ∀ x, IsOpen (W x) := fun x => isOpen_iInter_of_finite fun T => hVo x T
  have hxW : ∀ x, x ∈ W x := fun x => Set.mem_iInter.mpr fun T => hxV x T
  have hN : ∀ x : X, ∃ N : Set X, IsCompact N ∧ x ∈ interior N ∧ N ⊆ W x :=
    fun x => exists_compact_subset (hWo x) (hxW x)
  choose N hNc hxN hNW using hN
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => interior (N x))
    (fun x => isOpen_interior.mem_nhds (hxN x))
  let e : Fin (Fintype.card (t × Fin n)) ≃ t × Fin n := (Fintype.equivFin (t × Fin n)).symm
  let D : CompactCover X (Fintype.card (t × Fin n)) :=
    { piece := fun j => ⟨N (e j).1.1 ∩ (C.piece (e j).2).1,
        (hNc _).inter_right (C.piece (e j).2).2.isClosed⟩
      cover := fun y => by
        have hy : y ∈ ⋃ x ∈ t, interior (N x) := by
          rw [ht]
          trivial
        obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp hy
        obtain ⟨i, hi⟩ := C.cover y
        refine ⟨e.symm (⟨x, hxt⟩, i), ?_⟩
        show y ∈ N (e (e.symm (⟨x, hxt⟩, i))).1.1 ∩ (C.piece (e (e.symm (⟨x, hxt⟩, i))).2).1
        rw [e.apply_symm_apply]
        exact ⟨interior_subset hyx, hi⟩ }
  have hR : C.Refines D (fun j => (e j).2) := fun j => Set.inter_subset_right
  let r := cechRefine C D (fun j => (e j).2) hR F
  let c1 : (compactTotal D F).cycles (q0 + 1) := HomologicalComplex.cyclesMap r (q0 + 1) c
  have hc1 : (compactTotal D F).iCycles (q0 + 1) c1 = r.f (q0 + 1) u := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i, ModuleCat.comp_apply]
  let u1 : CechGraded D F (q0 + 1) := (compactTotal D F).iCycles (q0 + 1) c1
  have hu1 : ∀ (p : ℕ) (T : {T : Finset (Fin (Fintype.card (t × Fin n))) // T.card = p + 1}),
      u1 p T = if hc : (T.val.image fun j => (e j).2).card = p + 1 then
        refineSign R (fun j => (e j).2) T.val •
          (F.res _ _ (C.refinement_subset D _ hR T.val)).f (q0 + 1 - (p : ℤ))
            (u p ⟨T.val.image fun j => (e j).2, hc⟩)
      else 0 := by
    intro p T
    have h1 : u1 = r.f (q0 + 1) u := hc1
    rw [h1]
    exact cechRefine_apply C D _ hR F (q0 + 1) u p T
  have hk1 : ∀ p < k, u1 p = 0 := by
    intro p hp
    funext T
    rw [hu1]
    split
    · have h0p : u p = 0 := hk p hp
      rw [h0p]
      change refineSign R _ T.val • (F.res _ _ _).f (q0 + 1 - (p : ℤ)) 0 = 0
      rw [map_zero, smul_zero]
    · rfl
  have hy : ∀ T : {T : Finset (Fin (Fintype.card (t × Fin n))) // T.card = k + 1},
      ∃ y : (F.obj (D.overlap T.val)).X (q0 - (k : ℤ)),
        (F.obj (D.overlap T.val)).d (q0 - (k : ℤ)) (q0 + 1 - (k : ℤ)) y = u1 k T := by
    intro T
    by_cases hcard : (T.val.image fun j => (e j).2).card = k + 1
    swap
    · refine ⟨0, ?_⟩
      rw [hu1, dif_neg hcard, map_zero]
    obtain ⟨j, hj⟩ : T.val.Nonempty := Finset.card_pos.mp (by rw [T.property]; omega)
    have hsub : (D.overlap T.val).1 ⊆ V (e j).1.1 ⟨_, hcard⟩ := fun z hz => by
      have hzW : z ∈ W (e j).1.1 := hNW _ (hz j hj).1
      exact Set.mem_iInter.mp hzW ⟨_, hcard⟩
    obtain ⟨y, hy⟩ := hV (e j).1.1 ⟨_, hcard⟩ (D.overlap T.val)
      (C.refinement_subset D _ hR T.val) hsub
    refine ⟨refineSign R (fun j => (e j).2) T.val • y, ?_⟩
    rw [hu1, dif_pos hcard, map_smul, hy]
  obtain ⟨c2, hπ, hk2⟩ := reduce_column F D q0 c1 k hk1 hy
  refine ⟨_, D, c2, ?_, hk2⟩
  rw [hπ, ← hca, coverIn_refine C D (fun j => (e j).2) hR F (q0 + 1)]
  refine congrArg (fun z => (refinementRelations F (q0 + 1)).mkQ (coverIn F (q0 + 1) D z)) ?_
  exact (congrArg (fun φ => φ c) (HomologicalComplex.homologyπ_naturality r (q0 + 1))).symm

/-- Below the uniform bound no refinement is needed, and all columns can be removed. -/
theorem class_eq_zero (N : ℤ)
    (hN : ∀ (K : KSet X) (i : ℤ), i < N → Subsingleton ↥((F.obj K).homology i))
    (q0 : ℤ) (a : compactCechH F (q0 + 1)) (k : ℕ) (hkN : q0 + 1 - (k : ℤ) < N)
    (h : Rep F q0 a k) : a = 0 := by
  obtain ⟨n, C, c, hca, hk⟩ := h
  have step : ∀ j : ℕ, ∃ c' : (compactTotal C F).cycles (q0 + 1),
      (compactTotal C F).homologyπ (q0 + 1) c' = (compactTotal C F).homologyπ (q0 + 1) c ∧
      ∀ p < k + j,
        ((compactTotal C F).iCycles (q0 + 1) c' : CechGraded C F (q0 + 1)) p = 0 := by
    intro j
    induction j with
    | zero => exact ⟨c, rfl, hk⟩
    | succ j ih =>
      obtain ⟨c', hπ, hk'⟩ := ih
      have hy : ∀ T : {T : Finset (Fin n) // T.card = (k + j) + 1},
          ∃ y : (F.obj (C.overlap T.val)).X (q0 - ((k + j : ℕ) : ℤ)),
            (F.obj (C.overlap T.val)).d (q0 - ((k + j : ℕ) : ℤ))
              (q0 + 1 - ((k + j : ℕ) : ℤ)) y =
              ((compactTotal C F).iCycles (q0 + 1) c' : CechGraded C F (q0 + 1)) (k + j) T := by
        intro T
        exact exists_prim_of_acyclicAt _ _ _ (q0 + 1 + 1 - ((k + j : ℕ) : ℤ)) (by omega)
          (by omega)
          (acyclicAt_of_subsingleton_homology _ _ (hN _ _ (by omega))) _
          (column_cocycle F C (q0 + 1) _ (cocycle_of_cycle F C (q0 + 1) c') (k + j) hk' T)
      obtain ⟨c'', hπ', hk''⟩ := reduce_column F C q0 c' (k + j) hk' hy
      exact ⟨c'', hπ'.trans hπ, hk''⟩
  obtain ⟨c', hπ, hk'⟩ := step n
  have hzero : (compactTotal C F).iCycles (q0 + 1) c' = 0 := by
    have h1 : ((compactTotal C F).iCycles (q0 + 1) c' : CechGraded C F (q0 + 1)) = 0 := by
      funext p
      by_cases hp : p < k + n
      · exact hk' p hp
      · exact cechColumn_high C F p _ (by omega) _
    exact h1
  have hc' : c' = 0 := by
    apply (ModuleCat.mono_iff_injective ((compactTotal C F).iCycles (q0 + 1))).mp inferInstance
    rw [map_zero]
    exact hzero
  rw [← hca, ← hπ, hc', map_zero, map_zero, map_zero]

end ImplicitAtlas.Full.HA.CompactCech.NormAcyclic

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.HA.CompactCech ImplicitAtlas.Full.HA.CompactCech.NormAcyclic

set_option maxHeartbeats 1600000 in
/-- Pardon Lemma A.4.17. -/
theorem cech_norm_acyclic :
    ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X],
      CompactCech.AcyclicStalksStatement R X := by
  classical
  intro R _ X _ _ _ F h0 hc hl ha q
  obtain ⟨q0, rfl⟩ : ∃ q0 : ℤ, q = q0 + 1 := ⟨q - 1, by omega⟩
  obtain ⟨N, hN⟩ := hl
  have key : ∀ v : HA.CompactCech.sumCovers F (q0 + 1),
      (HA.CompactCech.refinementRelations F (q0 + 1)).mkQ v = 0 := by
    intro v
    induction v using DirectSum.induction_on with
    | H_zero => exact map_zero _
    | H_plus a b iha ihb => rw [map_add, iha, ihb, add_zero]
    | H_basic U y =>
      obtain ⟨n, C⟩ := U
      change (HA.CompactCech.refinementRelations F (q0 + 1)).mkQ (HA.CompactCech.coverIn F (q0 + 1) C y) = 0
      obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
        ((HA.CompactCech.compactTotal C F).homologyπ (q0 + 1))).mp inferInstance y
      have hrep : ∀ k, Rep F q0 ((HA.CompactCech.refinementRelations F (q0 + 1)).mkQ
          (HA.CompactCech.coverIn F (q0 + 1) C ((HA.CompactCech.compactTotal C F).homologyπ (q0 + 1) c))) k := by
        intro k
        induction k with
        | zero => exact ⟨n, C, c, rfl, fun p hp => absurd hp (Nat.not_lt_zero p)⟩
        | succ k ih => exact rep_succ F h0 hc ha q0 _ k ih
      exact class_eq_zero F N hN q0 _ (q0 + 2 - N).toNat
        (by have := Int.self_le_toNat (q0 + 2 - N); omega) (hrep _)
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
  rw [key a, key b]

end ImplicitAtlas.Full.XP

end
