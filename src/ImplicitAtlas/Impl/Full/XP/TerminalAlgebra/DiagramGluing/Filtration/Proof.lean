import Mathlib
import ImplicitAtlas.Specs.Full.HA.HomotopyTensor
import ImplicitAtlas.Impl.Full.HA.HomotopyTensor.Basic

/-!
# The terminal object lemma and quasi-isomorphism invariance of the homotopy colimit

Pardon, arXiv:1309.2370v6, Appendix A.7.3 and A.7.4.  Both statements are proved by finite
filtrations of the total complex, written at the level of elements.

A chain map is a quasi-isomorphism exactly when its mapping cone is exact (`ConeExact`).

* A.7.4: filter the total complex by the length of the chains; the top column of a cone cocycle is
  a cone cocycle of the direct sum of the maps `u_σ`.
* A.7.3: filter by the number of elements of a chain different from the top element; the top layer
  is the sum of the mapping cones of the right shrinking maps `A_{σ₀,top} → A_{σ₀,σₚ}`.
-/

open CategoryTheory

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.HocolimFiltration

open ImplicitAtlas.Full.HA
open scoped Classical DirectSum

variable {R : Type} [CommRing R]

/-! ## The cone criterion -/

section Cone

variable {C D : ComplexOf R}

/-- A cocycle as an element of the module of cycles. -/
def cyc (q r : ℤ) (h : q + 1 = r) (z : C.X q) (hz : C.d q r z = 0) : C.cycles q :=
  C.liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X q) z)) r
    (by simp [← h]) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change C.d q r ((1 : R) • z) = 0
      rw [one_smul]
      exact hz) (1 : R)

theorem iCycles_cyc (q r : ℤ) (h : q + 1 = r) (z : C.X q) (hz : C.d q r z = 0) :
    C.iCycles q (cyc q r h z hz) = z := by
  have e := congrArg (fun g : ModuleCat.of R R ⟶ C.X q => g.hom (1 : R))
    (C.liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X q) z)) r
      (by simp [← h]) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        change C.d q r ((1 : R) • z) = 0
        rw [one_smul]
        exact hz))
  exact e.trans (one_smul R z)

theorem iCycles_inj (q : ℤ) : Function.Injective (C.iCycles q) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The class of a cocycle. -/
def cls (q r : ℤ) (h : q + 1 = r) (z : C.X q) (hz : C.d q r z = 0) : C.homology q :=
  C.homologyπ q (cyc q r h z hz)

theorem cls_surj (q r : ℤ) (h : q + 1 = r) (x : C.homology q) :
    ∃ (z : C.X q) (hz : C.d q r z = 0), x = cls q r h z hz := by
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective (C.homologyπ q)).1 inferInstance x
  have hz : C.d q r (C.iCycles q b) = 0 :=
    congrArg (fun g : C.cycles q ⟶ C.X r => g.hom b) (C.iCycles_d q r)
  refine ⟨_, hz, ?_⟩
  have e : cyc q r h _ hz = b := iCycles_inj q (iCycles_cyc _ _ _ _ _)
  unfold cls
  rw [e]
  exact hb.symm

theorem cls_eq_zero_iff (p q r : ℤ) (hp : p + 1 = q) (h : q + 1 = r) (z : C.X q)
    (hz : C.d q r z = 0) : cls q r h z hz = 0 ↔ ∃ y : C.X p, C.d p q y = z := by
  have hprev : (ComplexShape.up ℤ).prev q = p := by simp [← hp]
  have hS : (ShortComplex.mk (C.toCycles p q) (C.homologyπ q)
      (C.toCycles_comp_homologyπ p q)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel p q hprev)
  have hto : ∀ y : C.X p, C.iCycles q (C.toCycles p q y) = C.d p q y := fun y =>
    congrArg (fun g : C.X p ⟶ C.X q => g.hom y) (C.toCycles_i p q)
  constructor
  · intro h0
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS (cyc q r h z hz) h0
    refine ⟨y, ?_⟩
    have e := congrArg (C.iCycles q) hy
    exact (hto y).symm.trans (e.trans (iCycles_cyc q r h z hz))
  · rintro ⟨y, hy⟩
    have e : C.toCycles p q y = cyc q r h z hz :=
      iCycles_inj q ((hto y).trans (hy.trans (iCycles_cyc q r h z hz).symm))
    unfold cls
    rw [← e]
    exact congrArg (fun g : C.X p ⟶ C.homology q => g.hom y) (C.toCycles_comp_homologyπ p q)

theorem cls_sub (q r : ℤ) (h : q + 1 = r) (z w : C.X q) (hz : C.d q r z = 0) (hw : C.d q r w = 0)
    (hzw : C.d q r (z - w) = 0) :
    cls q r h (z - w) hzw = cls q r h z hz - cls q r h w hw := by
  have e : cyc q r h (z - w) hzw = cyc q r h z hz - cyc q r h w hw := by
    apply iCycles_inj q
    rw [map_sub, iCycles_cyc, iCycles_cyc, iCycles_cyc]
  unfold cls
  rw [e]
  exact map_sub (C.homologyπ q).hom _ _

theorem map_cocycle (f : C ⟶ D) (q r : ℤ) (z : C.X q) (hz : C.d q r z = 0) :
    D.d q r (f.f q z) = 0 := by
  have e := congrArg (fun g : C.X q ⟶ D.X r => g.hom z) (f.comm q r)
  change D.d q r (f.f q z) = f.f r (C.d q r z) at e
  rw [e, hz, map_zero]

theorem homologyMap_cls (f : C ⟶ D) (q r : ℤ) (h : q + 1 = r) (z : C.X q) (hz : C.d q r z = 0) :
    HomologicalComplex.homologyMap f q (cls q r h z hz) =
      cls q r h (f.f q z) (map_cocycle f q r z hz) := by
  have h1 := congrArg (fun g : C.cycles q ⟶ D.homology q => g.hom (cyc q r h z hz))
    (HomologicalComplex.homologyπ_naturality f q)
  have h2 : HomologicalComplex.cyclesMap f q (cyc q r h z hz) =
      cyc q r h (f.f q z) (map_cocycle f q r z hz) := by
    apply iCycles_inj q
    have h3 := congrArg (fun g : C.cycles q ⟶ D.X q => g.hom (cyc q r h z hz))
      (HomologicalComplex.cyclesMap_i f q)
    refine h3.trans ?_
    rw [iCycles_cyc]
    change (f.f q) (C.iCycles q (cyc q r h z hz)) = _
    rw [iCycles_cyc]
  refine h1.trans ?_
  change D.homologyπ q (HomologicalComplex.cyclesMap f q (cyc q r h z hz)) = _
  rw [h2]
  rfl

/-- Exactness of the mapping cone, degree by degree. -/
def ConeExact (f : C ⟶ D) : Prop :=
  ∀ p q r s : ℤ, p + 1 = q → q + 1 = r → r + 1 = s → ∀ (a : C.X r) (b : D.X q),
    C.d r s a = 0 → f.f r a = D.d q r b →
      ∃ (a' : C.X q) (b' : D.X p), C.d q r a' = a ∧ b = f.f q a' + D.d p q b'

theorem coneExact_of_quasiIso (f : C ⟶ D) (hf : isQuasiIso f) : ConeExact f := by
  intro p q r s hp hq hr a b ha hab
  have hfa : cls r s hr (f.f r a) (map_cocycle f r s a ha) = 0 :=
    (cls_eq_zero_iff q r s hq hr _ _).2 ⟨b, hab.symm⟩
  have ha0 : cls r s hr a ha = 0 := by
    apply (hf r).1
    rw [homologyMap_cls, map_zero]
    exact hfa
  obtain ⟨a₀, ha₀⟩ := (cls_eq_zero_iff q r s hq hr a ha).1 ha0
  have hz : D.d q r (f.f q a₀ - b) = 0 := by
    have e := congrArg (fun g : C.X q ⟶ D.X r => g.hom a₀) (f.comm q r)
    change D.d q r (f.f q a₀) = f.f r (C.d q r a₀) at e
    rw [map_sub, e, ha₀, hab, sub_self]
  obtain ⟨x, hx⟩ := (hf q).2 (cls q r hq (f.f q a₀ - b) hz)
  obtain ⟨c, hc, rfl⟩ := cls_surj q r hq x
  rw [homologyMap_cls] at hx
  have hzc : D.d q r (f.f q a₀ - b - f.f q c) = 0 := by
    rw [map_sub, hz, map_cocycle f q r c hc, sub_self]
  have h0 : cls q r hq (f.f q a₀ - b - f.f q c) hzc = 0 := by
    rw [cls_sub q r hq _ _ hz (map_cocycle f q r c hc), ← hx, sub_self]
  obtain ⟨b', hb'⟩ := (cls_eq_zero_iff p q r hp hq _ _).1 h0
  refine ⟨a₀ - c, -b', ?_, ?_⟩
  · rw [map_sub, ha₀, hc, sub_zero]
  · rw [map_sub, map_neg, hb']
    abel

theorem quasiIso_of_coneExact (f : C ⟶ D) (hf : ConeExact f) : isQuasiIso f := by
  intro q
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, ha, rfl⟩ := cls_surj q (q + 1) rfl x
    rw [homologyMap_cls] at hx
    obtain ⟨b, hb⟩ := (cls_eq_zero_iff (q - 1) q (q + 1) (by omega) rfl _ _).1 hx
    obtain ⟨a', -, ha', -⟩ := hf (q - 1 - 1) (q - 1) q (q + 1) (by omega) (by omega) rfl a b ha
      hb.symm
    exact (cls_eq_zero_iff (q - 1) q (q + 1) (by omega) rfl a ha).2 ⟨a', ha'⟩
  · intro x
    obtain ⟨z, hz, rfl⟩ := cls_surj q (q + 1) rfl x
    have h0 : C.d (q + 1) (q + 1 + 1) 0 = 0 := map_zero _
    obtain ⟨a', b', ha', hb'⟩ := hf (q - 1) q (q + 1) (q + 1 + 1) (by omega) rfl rfl 0 (-z) h0
      (by rw [map_zero, map_neg, hz, neg_zero])
    have hc : C.d q (q + 1) (-a') = 0 := by rw [map_neg, ha', neg_zero]
    refine ⟨cls q (q + 1) rfl (-a') hc, ?_⟩
    rw [homologyMap_cls]
    have hd : D.d q (q + 1) (z - f.f q (-a')) = 0 := by
      rw [map_sub, hz, map_cocycle f q (q + 1) _ hc, sub_self]
    have h1 : cls q (q + 1) rfl (z - f.f q (-a')) hd = 0 := by
      refine (cls_eq_zero_iff (q - 1) q (q + 1) (by omega) rfl _ _).2 ⟨-b', ?_⟩
      have e : z = -(f.f q a' + D.d (q - 1) q b') := by rw [← hb', neg_neg]
      rw [map_neg, map_neg, e]
      abel
    rw [cls_sub q (q + 1) rfl _ _ hz (map_cocycle f q (q + 1) _ hc), sub_eq_zero] at h1
    exact h1.symm

end Cone

/-! ## Components of the total complex -/

section Components

variable {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S)

theorem ds_sum_apply {ι κ : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] (s : Finset κ)
    (f : κ → ⨁ i, M i) (i : ι) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i :=
  DFinsupp.finset_sum_apply s f i

instance barFlag_finite (p : ℕ) : Finite (BarFlag S p) :=
  Finite.of_injective (fun f => (f : Fin (p + 1) → S)) DFunLike.coe_injective

instance barFlag_fintype (p : ℕ) : Fintype (BarFlag S p) := Fintype.ofFinite _

theorem barFlag_isEmpty (p : ℕ) (h : Fintype.card S ≤ p) : IsEmpty (BarFlag S p) := by
  refine ⟨fun σ => ?_⟩
  have := Fintype.card_le_of_injective σ σ.injective
  rw [Fintype.card_fin] at this
  omega

theorem flagIn_self (p : ℕ) (a : ℤ) (σ : BarFlag S p) (v : (flagValue F σ).X a) :
    flagIn F p a σ v σ = v := by
  unfold flagIn
  exact DFinsupp.single_eq_same

theorem flagIn_ne (p : ℕ) (a : ℤ) (σ π : BarFlag S p) (h : σ ≠ π) (v : (flagValue F σ).X a) :
    flagIn F p a σ v π = 0 := by
  unfold flagIn
  rw [DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ h

/-- A column element is the sum of its components. -/
theorem column_sum (p : ℕ) (a : ℤ) (x : flagColumn F p a) :
    ∑ σ : BarFlag S p, flagIn F p a σ (x σ) = x := by
  refine Eq.trans ?_ (DirectSum.sum_univ_of x)
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold flagIn
  rw [DirectSum.lof_eq_of]

theorem column_ext (p : ℕ) (a : ℤ) {x y : flagColumn F p a} (h : ∀ σ : BarFlag S p, x σ = y σ) :
    x = y := by
  rw [← column_sum F p a x, ← column_sum F p a y]
  exact Finset.sum_congr rfl fun σ _ => by rw [h σ]

theorem flagInternal_apply (p : ℕ) (a b : ℤ) (x : flagColumn F p a) (σ : BarFlag S p) :
    flagInternal F p a b x σ = (flagValue F σ).d a b (x σ) := by
  conv_lhs => rw [← column_sum F p a x]
  rw [map_sum]
  simp only [flagInternal_in]
  rw [ds_sum_apply]
  rw [Finset.sum_eq_single σ]
  · rw [flagIn_self]
  · intro τ _ h
    exact flagIn_ne F p b τ σ h _
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem flagHorizontal_apply (p : ℕ) (a : ℤ) (x : flagColumn F (p + 1) a) (π : BarFlag S p) :
    flagHorizontal F p a x π = ∑ ρ : BarFlag S (p + 1), ∑ i : Fin (p + 2),
      ((-1 : R) ^ i.val) • flagIn F p a (flagFace ρ i) ((flagFaceMap F ρ i).f a (x ρ)) π := by
  conv_lhs => rw [← column_sum F (p + 1) a x]
  rw [map_sum, ds_sum_apply]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [flagHorizontal_in, ds_sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rfl

/-- Transport of a term along an equality of degrees, in a single summand. -/
theorem flagHStep_component (p : ℕ) {a b : ℤ} (e : a = b) (x : flagColumn F (p + 1) a)
    (π : BarFlag S p) :
    flagHStep F p e x π = castX (flagValue F π) e (flagHorizontal F p a x π) := by
  subst e
  simp [flagHStep, castX]

theorem castX_zero (C : ComplexOf R) {a b : ℤ} (h : a = b) : castX C h 0 = 0 := map_zero _

theorem castX_rfl (C : ComplexOf R) {a : ℤ} (h : a = a) (x : C.X a) : castX C h x = x := by
  simp [castX]

theorem castX_castX (C : ComplexOf R) {a b c : ℤ} (h : a = b) (h' : b = c) (h'' : a = c)
    (x : C.X a) : castX C h' (castX C h x) = castX C h'' x := by
  subst h
  subst h'
  simp [castX]

theorem castX_injective (C : ComplexOf R) {a b : ℤ} (h : a = b) :
    Function.Injective (castX C h) := by
  subst h
  intro x y hxy
  simpa [castX] using hxy

theorem total_component (q : ℤ) (n : ℕ) (y : flagColumn F n (q + (n : ℤ))) :
    (flagSumIn F n q y) n = y := by
  unfold flagSumIn
  exact DFinsupp.single_eq_same

theorem total_component_ne (q : ℤ) (n m : ℕ) (h : n ≠ m) (y : flagColumn F n (q + (n : ℤ))) :
    (flagSumIn F n q y) m = 0 := by
  unfold flagSumIn
  rw [DirectSum.lof_eq_of]
  exact DirectSum.of_eq_of_ne _ _ _ h

/-- The components of the total differential. -/
theorem flagD_component (q : ℤ) (x : flagSum F q) (m : ℕ) :
    flagD F q x m = flagHStep F m (flag_succ_eq q m) (x (m + 1)) +
      ((-1 : R) ^ m) • flagInternal F m (q + (m : ℤ)) (q + 1 + (m : ℤ)) (x m) := by
  let L : flagSum F q →ₗ[R] flagColumn F m (q + 1 + (m : ℤ)) :=
    (DirectSum.component R ℕ (fun r => flagColumn F r (q + 1 + (r : ℤ))) m).comp (flagD F q)
  let G : flagSum F q →ₗ[R] flagColumn F m (q + 1 + (m : ℤ)) :=
    (flagHStep F m (flag_succ_eq q m)).comp
        (DirectSum.component R ℕ (fun r => flagColumn F r (q + (r : ℤ))) (m + 1)) +
      (((-1 : R) ^ m) • flagInternal F m (q + (m : ℤ)) (q + 1 + (m : ℤ))).comp
        (DirectSum.component R ℕ (fun r => flagColumn F r (q + (r : ℤ))) m)
  have key : L = G := by
    refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => ?_
    change flagD F q (flagSumIn F n q y) m =
      flagHStep F m (flag_succ_eq q m) ((flagSumIn F n q y) (m + 1)) +
        ((-1 : R) ^ m) • flagInternal F m (q + (m : ℤ)) (q + 1 + (m : ℤ))
          ((flagSumIn F n q y) m)
    cases n with
    | zero =>
      rw [flagD_zero_in, total_component_ne F q 0 (m + 1) (Nat.succ_ne_zero m).symm, map_zero,
        zero_add]
      by_cases hm : m = 0
      · subst hm
        rw [total_component, total_component, pow_zero, one_smul]
      · rw [total_component_ne F (q + 1) 0 m (Ne.symm hm),
          total_component_ne F q 0 m (Ne.symm hm), map_zero, smul_zero]
    | succ n =>
      rw [flagD_succ_in, DirectSum.add_apply, DirectSum.smul_apply]
      by_cases h1 : m = n
      · subst h1
        rw [total_component, total_component, total_component_ne F (q + 1) (m + 1) m
          (Nat.succ_ne_self m), total_component_ne F q (m + 1) m (Nat.succ_ne_self m), map_zero,
          smul_zero, smul_zero]
      · rw [total_component_ne F (q + 1) n m (Ne.symm h1), zero_add,
          total_component_ne F q (n + 1) (m + 1) (fun h => h1 (by omega)), map_zero, zero_add]
        by_cases h2 : m = n + 1
        · subst h2
          rw [total_component, total_component]
        · rw [total_component_ne F (q + 1) (n + 1) m (Ne.symm h2),
            total_component_ne F q (n + 1) m (Ne.symm h2), map_zero, smul_zero, smul_zero]
  have e := LinearMap.congr_fun key x
  exact e

theorem total_ext (q : ℤ) {x y : flagSum F q} (h : ∀ m, x m = y m) : x = y :=
  DFinsupp.ext h

theorem total_high (q : ℤ) (x : flagSum F q) (m : ℕ) (h : Fintype.card S ≤ m) : x m = 0 := by
  have := barFlag_isEmpty (S := S) m h
  exact column_ext F m _ fun σ => (IsEmpty.false σ).elim

end Components

/-! ## A.7.4 -/

section Invariance

variable {S : Type} [PartialOrder S] [Fintype S] {F G : Diagram R S} (u : DiagramHom F G)

/-- The component of `u` on the summand of a chain. -/
def uAt {p : ℕ} (σ : BarFlag S p) : flagValue F σ ⟶ flagValue G σ :=
  u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))

theorem flagColumnMap_apply (p : ℕ) (a : ℤ) (x : flagColumn F p a) (σ : BarFlag S p) :
    flagColumnMap u p a x σ = (uAt u σ).f a (x σ) := by
  conv_lhs => rw [← column_sum F p a x]
  rw [map_sum]
  simp only [flagColumnMap_in]
  rw [ds_sum_apply, Finset.sum_eq_single σ]
  · exact flagIn_self G p a σ _
  · intro τ _ h
    exact flagIn_ne G p a τ σ h _
  · intro h
    exact absurd (Finset.mem_univ σ) h

theorem flagSumMap_component (q : ℤ) (x : flagSum F q) (m : ℕ) :
    flagSumMap u q x m = flagColumnMap u m (q + (m : ℤ)) (x m) := by
  let L : flagSum F q →ₗ[R] flagColumn G m (q + (m : ℤ)) :=
    (DirectSum.component R ℕ (fun r => flagColumn G r (q + (r : ℤ))) m).comp (flagSumMap u q)
  let K : flagSum F q →ₗ[R] flagColumn G m (q + (m : ℤ)) :=
    (flagColumnMap u m (q + (m : ℤ))).comp
      (DirectSum.component R ℕ (fun r => flagColumn F r (q + (r : ℤ))) m)
  have key : L = K := by
    refine DirectSum.linearMap_ext R fun n => LinearMap.ext fun y => ?_
    change flagSumMap u q (flagSumIn F n q y) m =
      flagColumnMap u m (q + (m : ℤ)) ((flagSumIn F n q y) m)
    rw [flagSumMap_in]
    by_cases h : n = m
    · subst h
      rw [total_component, total_component]
    · rw [total_component_ne G q n m h, total_component_ne F q n m h, map_zero]
  exact LinearMap.congr_fun key x

/-- The cone of the column map is exact when every `u_σ` is a quasi-isomorphism. -/
theorem column_coneExact (hu : ∀ (a b : S) (h : a ≤ b), isQuasiIso (u.app a b h)) (n : ℕ)
    (p q r s : ℤ) (hp : p + 1 = q) (hq : q + 1 = r) (hr : r + 1 = s) (a : flagColumn F n r)
    (b : flagColumn G n q) (ha : flagInternal F n r s a = 0)
    (hab : flagColumnMap u n r a = flagInternal G n q r b) :
    ∃ (a' : flagColumn F n q) (b' : flagColumn G n p), flagInternal F n q r a' = a ∧
      b = flagColumnMap u n q a' + flagInternal G n p q b' := by
  have h : ∀ σ : BarFlag S n, ∃ (α : (flagValue F σ).X q) (β : (flagValue G σ).X p),
      (flagValue F σ).d q r α = a σ ∧
      b σ = (uAt u σ).f q α + (flagValue G σ).d p q β := by
    intro σ
    refine coneExact_of_quasiIso (uAt u σ) (hu _ _ _) p q r s hp hq hr (a σ) (b σ) ?_ ?_
    · have e := congrArg (fun z : flagColumn F n s => z σ) ha
      simp only [flagInternal_apply] at e
      exact e
    · have e := congrArg (fun z : flagColumn G n r => z σ) hab
      simp only [flagInternal_apply, flagColumnMap_apply] at e
      exact e
  choose α β h1 h2 using h
  let a' : flagColumn F n q := ∑ σ, flagIn F n q σ (α σ)
  let b' : flagColumn G n p := ∑ σ, flagIn G n p σ (β σ)
  have ha' : ∀ σ, a' σ = α σ := by
    intro σ
    change (∑ τ, flagIn F n q τ (α τ)) σ = α σ
    rw [ds_sum_apply, Finset.sum_eq_single σ]
    · rw [flagIn_self]
    · intro τ _ hne
      exact flagIn_ne F n q τ σ hne _
    · intro hc
      exact absurd (Finset.mem_univ σ) hc
  have hb' : ∀ σ, b' σ = β σ := by
    intro σ
    change (∑ τ, flagIn G n p τ (β τ)) σ = β σ
    rw [ds_sum_apply, Finset.sum_eq_single σ]
    · rw [flagIn_self]
    · intro τ _ hne
      exact flagIn_ne G n p τ σ hne _
    · intro hc
      exact absurd (Finset.mem_univ σ) hc
  refine ⟨a', b', column_ext F n r fun σ => ?_, column_ext G n q fun σ => ?_⟩
  · rw [flagInternal_apply, ha', h1]
  · rw [DirectSum.add_apply, flagColumnMap_apply, flagInternal_apply, ha', hb']
    exact h2 σ

theorem negOne_smul_smul {M : Type} [AddCommGroup M] [Module R M] (n : ℕ) (x : M) :
    ((-1 : R) ^ n) • ((-1 : R) ^ n) • x = x := by
  rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Induction on the number of columns. -/
theorem total_induction_columns (hu : ∀ (a b : S) (h : a ≤ b), isQuasiIso (u.app a b h))
    (p : ℤ) : ∀ (n : ℕ) (a : flagSum F (p + 1 + 1)) (b : flagSum G (p + 1)),
      (∀ i, n ≤ i → a i = 0) → (∀ i, n ≤ i → b i = 0) → flagD F (p + 1 + 1) a = 0 →
      flagSumMap u (p + 1 + 1) a = flagD G (p + 1) b →
      ∃ (a' : flagSum F (p + 1)) (b' : flagSum G p), flagD F (p + 1) a' = a ∧
        b = flagSumMap u (p + 1) a' + flagD G p b' := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb _ _
    refine ⟨0, 0, ?_, ?_⟩
    · rw [map_zero]
      exact total_ext F _ fun m => (ha m (Nat.zero_le m)).symm
    · rw [map_zero, map_zero, add_zero]
      exact total_ext G _ fun m => hb m (Nat.zero_le m)
  | succ n ih =>
    intro a b ha hb hda hab
    have htop : flagInternal F n (p + 1 + 1 + (n : ℤ)) (p + 1 + 1 + 1 + (n : ℤ)) (a n) = 0 := by
      have e := congrArg (fun z : flagSum F (p + 1 + 1 + 1) => z n) hda
      simp only at e
      rw [flagD_component, ha (n + 1) le_rfl, map_zero, zero_add] at e
      have e2 := congrArg (fun z => ((-1 : R) ^ n) • z) e
      simp only [negOne_smul_smul] at e2
      exact e2.trans (smul_zero _)
    have htop2 : flagColumnMap u n (p + 1 + 1 + (n : ℤ)) (a n) =
        flagInternal G n (p + 1 + (n : ℤ)) (p + 1 + 1 + (n : ℤ)) (((-1 : R) ^ n) • b n) := by
      have e := congrArg (fun z : flagSum G (p + 1 + 1) => z n) hab
      simp only at e
      rw [flagSumMap_component, flagD_component, hb (n + 1) le_rfl, map_zero, zero_add] at e
      rw [e, map_smul]
    obtain ⟨α, β, hα, hβ⟩ := column_coneExact u hu n (p + (n : ℤ)) (p + 1 + (n : ℤ))
      (p + 1 + 1 + (n : ℤ)) (p + 1 + 1 + 1 + (n : ℤ)) (by omega) (by omega) (by omega)
      (a n) (((-1 : R) ^ n) • b n) htop htop2
    set A : flagSum F (p + 1) := flagSumIn F n (p + 1) (((-1 : R) ^ n) • α) with hA
    set B : flagSum G p := flagSumIn G n p β with hB
    have hAn : ∀ i, i ≠ n → A i = 0 := fun i hi => total_component_ne F (p + 1) n i hi.symm _
    have hBn : ∀ i, i ≠ n → B i = 0 := fun i hi => total_component_ne G p n i hi.symm _
    have hAA : A n = ((-1 : R) ^ n) • α := total_component F (p + 1) n _
    have hBB : B n = β := total_component G p n _
    have hDA : flagD F (p + 1) A n = a n := by
      rw [flagD_component, hAn (n + 1) (Nat.succ_ne_self n), map_zero, zero_add, hAA, map_smul,
        negOne_smul_smul]
      exact hα
    have hrest : b n = flagSumMap u (p + 1) A n + flagD G p B n := by
      rw [flagSumMap_component, flagD_component, hBn (n + 1) (Nat.succ_ne_self n), map_zero,
        zero_add, hAA, hBB, map_smul, ← smul_add, ← hβ, negOne_smul_smul]
    have hDAhigh : ∀ i, n < i → flagD F (p + 1) A i = 0 := by
      intro i hi
      rw [flagD_component, hAn (i + 1) (by omega), hAn i (by omega), map_zero, map_zero,
        smul_zero, add_zero]
    have hDBhigh : ∀ i, n < i → flagD G p B i = 0 := by
      intro i hi
      rw [flagD_component, hBn (i + 1) (by omega), hBn i (by omega), map_zero, map_zero,
        smul_zero, add_zero]
    set a₂ : flagSum F (p + 1 + 1) := a - flagD F (p + 1) A with ha₂
    set b₂ : flagSum G (p + 1) := b - flagSumMap u (p + 1) A - flagD G p B with hb₂
    have ha2v : ∀ i, n ≤ i → a₂ i = 0 := by
      intro i hi
      change a i - flagD F (p + 1) A i = 0
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [hDA, sub_self]
      · rw [ha i hlt, hDAhigh i hlt, sub_zero]
    have hb2v : ∀ i, n ≤ i → b₂ i = 0 := by
      intro i hi
      change b i - flagSumMap u (p + 1) A i - flagD G p B i = 0
      rcases eq_or_lt_of_le hi with rfl | hlt
      · rw [hrest]
        abel
      · rw [hb i hlt, flagSumMap_component, hAn i (by omega), map_zero, hDBhigh i hlt]
        abel
    have hda2 : flagD F (p + 1 + 1) a₂ = 0 := by
      rw [ha₂, map_sub, hda, flagD_sq, sub_zero]
    have hab2 : flagSumMap u (p + 1 + 1) a₂ = flagD G (p + 1) b₂ := by
      rw [ha₂, hb₂, map_sub, map_sub, map_sub, hab, flagD_sq, sub_zero, flagSumMap_comm]
    obtain ⟨a', b', h1, h2⟩ := ih a₂ b₂ ha2v hb2v hda2 hab2
    refine ⟨a' + A, b' + B, ?_, ?_⟩
    · rw [map_add, h1, ha₂, sub_add_cancel]
    · have e : b = b₂ + flagSumMap u (p + 1) A + flagD G p B := by
        rw [hb₂]
        abel
      rw [e, h2, map_add, map_add]
      abel

theorem totalMap_quasiIso (hu : ∀ (a b : S) (h : a ≤ b), isQuasiIso (u.app a b h)) :
    isQuasiIso (totalMap u) := by
  apply quasiIso_of_coneExact
  intro p q r s hp hq hr a b ha hab
  subst hp hq hr
  rw [totalDiagram_d] at ha
  rw [totalDiagram_d] at hab
  obtain ⟨a', b', h1, h2⟩ := total_induction_columns u hu p (Fintype.card S) a b
    (fun i hi => total_high F _ a i hi) (fun i hi => total_high G _ b i hi) ha hab
  refine ⟨a', b', ?_, ?_⟩
  · rw [totalDiagram_d]
    exact h1
  · rw [totalDiagram_d]
    exact h2

end Invariance

/-! ## A.7.3 -/

section Terminal

variable {S : Type} [PartialOrder S] [Fintype S] (F : Diagram R S) (top : S)

/-- The number of elements of a chain different from the top element. -/
def weight (m : ℕ) (π : BarFlag S m) : ℕ := if π (Fin.last m) = top then m else m + 1

/-- A total element supported on chains of weight at most `n`. -/
def Below (n : ℕ) (q : ℤ) (x : flagSum F q) : Prop :=
  ∀ m (π : BarFlag S m), n < weight top m π → x m π = 0

variable (htop : IsTop top)

include htop

theorem face_last_ne (m : ℕ) (ρ : BarFlag S (m + 1)) :
    flagFace ρ (Fin.last (m + 1)) (Fin.last m) ≠ top := by
  intro h
  have e : flagFace ρ (Fin.last (m + 1)) (Fin.last m) = ρ (Fin.last m).castSucc := by
    change ρ ((Fin.last (m + 1)).succAbove (Fin.last m)) = _
    rw [Fin.succAbove_last]
  have lt : ρ (Fin.last m).castSucc < ρ (Fin.last (m + 1)) :=
    ρ.strictMono (Fin.castSucc_lt_last _)
  rw [← e, h] at lt
  exact absurd (lt_of_lt_of_le lt (htop _)) (lt_irrefl _)

omit htop in
theorem face_other (m : ℕ) (ρ : BarFlag S (m + 1)) (i : Fin (m + 2)) (hi : i ≠ Fin.last (m + 1)) :
    flagFace ρ i (Fin.last m) = ρ (Fin.last (m + 1)) := by
  change ρ (i.succAbove (Fin.last m)) = _
  have hlt : i < Fin.last (m + 1) := lt_of_le_of_ne (Fin.le_last i) hi
  have : i.succAbove (Fin.last m) = Fin.last (m + 1) := by
    rw [Fin.succAbove_of_le_castSucc i (Fin.last m) (by
      rw [Fin.le_iff_val_le_val]
      have := Fin.lt_iff_val_lt_val.1 hlt
      simp only [Fin.val_last, Fin.coe_castSucc] at this ⊢
      omega)]
    exact Fin.succ_last m
  rw [this]

theorem weight_face_le (m : ℕ) (ρ : BarFlag S (m + 1)) (i : Fin (m + 2)) :
    weight top m (flagFace ρ i) ≤ weight top (m + 1) ρ := by
  unfold weight
  by_cases hi : i = Fin.last (m + 1)
  · subst hi
    rw [if_neg (face_last_ne top htop m ρ)]
    split_ifs <;> omega
  · rw [face_other m ρ i hi]
    split_ifs <;> omega

/-- The total differential does not raise the weight. -/
theorem below_flagD (n : ℕ) (q : ℤ) (x : flagSum F q) (hx : Below F top n q x) :
    Below F top n (q + 1) (flagD F q x) := by
  intro m π hπ
  rw [flagD_component, DirectSum.add_apply, DirectSum.smul_apply, flagInternal_apply,
    hx m π hπ, map_zero, smul_zero, add_zero, flagHStep_component, flagHorizontal_apply]
  have h : ∀ ρ : BarFlag S (m + 1), ∀ i : Fin (m + 2),
      ((-1 : R) ^ i.val) • flagIn F m (q + ((m + 1 : ℕ) : ℤ)) (flagFace ρ i)
        ((flagFaceMap F ρ i).f _ (x (m + 1) ρ)) π = 0 := by
    intro ρ i
    by_cases h : flagFace ρ i = π
    · have hw : n < weight top (m + 1) ρ :=
        lt_of_lt_of_le (h ▸ hπ) (weight_face_le top htop m ρ i)
      rw [hx (m + 1) ρ hw, map_zero, map_zero, DirectSum.zero_apply, smul_zero]
    · rw [flagIn_ne F m _ _ _ h, smul_zero]
  rw [Finset.sum_eq_zero fun ρ _ => Finset.sum_eq_zero fun i _ => h ρ i, castX_zero]

/-- Component of `D x` at a chain of top weight which contains `top`. -/
theorem flagD_top_with (k : ℕ) (q : ℤ) (x : flagSum F q) (hx : Below F top (k + 1) q x)
    (τ : BarFlag S (k + 1)) (hτ : τ (Fin.last (k + 1)) = top) :
    flagD F q x (k + 1) τ = ((-1 : R) ^ (k + 1)) •
      (flagValue F τ).d (q + ((k + 1 : ℕ) : ℤ)) (q + 1 + ((k + 1 : ℕ) : ℤ)) (x (k + 1) τ) := by
  have hz : x (k + 1 + 1) = 0 := by
    refine column_ext F (k + 1 + 1) _ fun ρ => ?_
    rw [DirectSum.zero_apply]
    refine hx (k + 1 + 1) ρ ?_
    unfold weight
    split_ifs <;> omega
  rw [flagD_component, DirectSum.add_apply, DirectSum.smul_apply, flagInternal_apply, hz,
    map_zero, DirectSum.zero_apply, zero_add]

/-- Component of `D x` at a chain of top weight which does not contain `top`: it is the face of a
unique chain containing `top`. -/
theorem flagD_top_without (k : ℕ) (q : ℤ) (x : flagSum F q) (hx : Below F top (k + 1) q x)
    (τ : BarFlag S (k + 1)) (hτ : τ (Fin.last (k + 1)) = top) :
    flagD F q x k (flagFace τ (Fin.last (k + 1))) =
      ((-1 : R) ^ (k + 1)) • castX (flagValue F (flagFace τ (Fin.last (k + 1))))
          (flag_succ_eq q k)
          ((flagFaceMap F τ (Fin.last (k + 1))).f _ (x (k + 1) τ)) +
      ((-1 : R) ^ k) • (flagValue F (flagFace τ (Fin.last (k + 1)))).d (q + (k : ℤ))
          (q + 1 + (k : ℤ)) (x k (flagFace τ (Fin.last (k + 1)))) := by
  rw [flagD_component, DirectSum.add_apply, DirectSum.smul_apply, flagInternal_apply,
    flagHStep_component, flagHorizontal_apply]
  congr 1
  have hinj : ∀ ρ : BarFlag S (k + 1), ρ (Fin.last (k + 1)) = top →
      flagFace ρ (Fin.last (k + 1)) = flagFace τ (Fin.last (k + 1)) → ρ = τ := by
    intro ρ hρ h
    refine DFunLike.ext _ _ fun j => ?_
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [hρ, hτ]
    · have e := congrArg (fun f : BarFlag S k => f j) h
      change ρ ((Fin.last (k + 1)).succAbove j) = τ ((Fin.last (k + 1)).succAbove j) at e
      rwa [Fin.succAbove_last] at e
  have hsupp : ∀ ρ : BarFlag S (k + 1), x (k + 1) ρ ≠ 0 → ρ (Fin.last (k + 1)) = top := by
    intro ρ hρ
    by_contra h
    refine hρ (hx (k + 1) ρ ?_)
    unfold weight
    rw [if_neg h]
    omega
  have hterm : ∀ ρ : BarFlag S (k + 1), ∀ i : Fin (k + 2), ¬ (ρ = τ ∧ i = Fin.last (k + 1)) →
      ((-1 : R) ^ i.val) • flagIn F k (q + ((k + 1 : ℕ) : ℤ)) (flagFace ρ i)
        ((flagFaceMap F ρ i).f _ (x (k + 1) ρ)) (flagFace τ (Fin.last (k + 1))) = 0 := by
    intro ρ i h
    by_cases h0 : x (k + 1) ρ = 0
    · rw [h0, map_zero, map_zero, DirectSum.zero_apply, smul_zero]
    have hρ := hsupp ρ h0
    by_cases hi : i = Fin.last (k + 1)
    · subst hi
      have hne : flagFace ρ (Fin.last (k + 1)) ≠ flagFace τ (Fin.last (k + 1)) :=
        fun e => h ⟨hinj ρ hρ e, rfl⟩
      rw [flagIn_ne F k _ _ _ hne, smul_zero]
    · have hne : flagFace ρ i ≠ flagFace τ (Fin.last (k + 1)) := by
        intro e
        have e2 := congrArg (fun f : BarFlag S k => f (Fin.last k)) e
        simp only at e2
        rw [face_other k ρ i hi, hρ] at e2
        exact face_last_ne top htop k τ e2.symm
      rw [flagIn_ne F k _ _ _ hne, smul_zero]
  rw [Finset.sum_eq_single τ, Finset.sum_eq_single (Fin.last (k + 1)), flagIn_self]
  · exact map_smul (castX _ _) _ _
  · intro i _ hi
    exact hterm τ i fun h => hi h.2
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro ρ _ hρ
    exact Finset.sum_eq_zero fun i _ => hterm ρ i fun h => hρ h.1
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The chain obtained by adding `top` to a chain not containing it. -/
def addTop (k : ℕ) (σ : BarFlag S k) (hσ : σ (Fin.last k) ≠ top) : BarFlag S (k + 1) :=
  OrderEmbedding.ofStrictMono (Fin.snoc (α := fun _ => S) σ top) (by
    intro a b hab
    induction b using Fin.lastCases with
    | last =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (lt_irrefl _)
      | cast a =>
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (σ.monotone (Fin.le_last a)) (lt_of_le_of_ne (htop _) hσ)
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_lt.2 (Fin.le_last _))
      | cast a =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact σ.strictMono (by simpa using hab))

theorem addTop_last (k : ℕ) (σ : BarFlag S k) (hσ : σ (Fin.last k) ≠ top) :
    addTop top htop k σ hσ (Fin.last (k + 1)) = top := by
  change Fin.snoc (α := fun _ => S) σ top (Fin.last (k + 1)) = top
  rw [Fin.snoc_last]

theorem addTop_face (k : ℕ) (σ : BarFlag S k) (hσ : σ (Fin.last k) ≠ top) :
    flagFace (addTop top htop k σ hσ) (Fin.last (k + 1)) = σ := by
  refine DFunLike.ext _ _ fun j => ?_
  change Fin.snoc (α := fun _ => S) σ top ((Fin.last (k + 1)).succAbove j) = σ j
  rw [Fin.succAbove_last, Fin.snoc_castSucc]

omit htop in
/-- Every face map deleting the last element of a chain is a right shrinking. -/
theorem face_quasiIso (hF : RightShrinkQuasiIso F) {a b c d : S} (h : a ≤ b) (i : c ≤ d)
    (l : a ≤ c) (r : d ≤ b) (hca : c = a) : isQuasiIso (F.map h i l r) := by
  subst hca
  exact hF h i r

/-- One step of the filtration: the chains of top weight can be removed up to a boundary. -/
theorem remove_top (hF : RightShrinkQuasiIso F) (k : ℕ) (q : ℤ) (x : flagSum F (q + 1))
    (hx : Below F top (k + 1) (q + 1) x)
    (hdx : Below F top 0 (q + 1 + 1) (flagD F (q + 1) x)) :
    ∃ y : flagSum F q, Below F top k (q + 1) (x - flagD F q y) := by
  set T : Finset (BarFlag S (k + 1)) :=
    Finset.univ.filter fun τ => τ (Fin.last (k + 1)) = top with hT
  have hmem : ∀ τ, τ ∈ T ↔ τ (Fin.last (k + 1)) = top := fun τ => by
    rw [hT, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
  have hex : ∀ τ : BarFlag S (k + 1), τ ∈ T →
      ∃ (α : (flagValue F τ).X (q + ((k + 1 : ℕ) : ℤ)))
        (β : (flagValue F (flagFace τ (Fin.last (k + 1)))).X (q + (k : ℤ))),
        (flagValue F τ).d (q + ((k + 1 : ℕ) : ℤ)) (q + 1 + ((k + 1 : ℕ) : ℤ)) α = x (k + 1) τ ∧
        castX (flagValue F (flagFace τ (Fin.last (k + 1))))
            (show q + 1 + (k : ℤ) = q + ((k + 1 : ℕ) : ℤ) by omega)
            (x k (flagFace τ (Fin.last (k + 1)))) =
          (flagFaceMap F τ (Fin.last (k + 1))).f (q + ((k + 1 : ℕ) : ℤ)) α +
            (flagValue F (flagFace τ (Fin.last (k + 1)))).d (q + (k : ℤ))
              (q + ((k + 1 : ℕ) : ℤ)) β := by
    intro τ hτ
    rw [hmem] at hτ
    have hqi : isQuasiIso (flagFaceMap F τ (Fin.last (k + 1))) := by
      refine face_quasiIso F hF _ _ _ _ ?_
      change τ ((Fin.last (k + 1)).succAbove 0) = τ 0
      rw [Fin.succAbove_last, Fin.castSucc_zero]
    have hw : ∀ m (π : BarFlag S m), 0 < weight top m π → flagD F (q + 1) x m π = 0 := hdx
    have h1 : (flagValue F τ).d (q + 1 + ((k + 1 : ℕ) : ℤ)) (q + 1 + 1 + ((k + 1 : ℕ) : ℤ))
        (x (k + 1) τ) = 0 := by
      have e := hw (k + 1) τ (by unfold weight; rw [if_pos hτ]; omega)
      rw [flagD_top_with F top htop k (q + 1) x hx τ hτ] at e
      have e2 := congrArg (fun z => ((-1 : R) ^ (k + 1)) • z) e
      simp only [negOne_smul_smul] at e2
      exact e2.trans (smul_zero _)
    have h2 : (flagFaceMap F τ (Fin.last (k + 1))).f (q + 1 + ((k + 1 : ℕ) : ℤ)) (x (k + 1) τ) =
        (flagValue F (flagFace τ (Fin.last (k + 1)))).d (q + 1 + (k : ℤ))
          (q + 1 + ((k + 1 : ℕ) : ℤ)) (x k (flagFace τ (Fin.last (k + 1)))) := by
      have e := hw k (flagFace τ (Fin.last (k + 1)))
        (by unfold weight; rw [if_neg (face_last_ne top htop k τ)]; omega)
      rw [flagD_top_without F top htop k (q + 1) x hx τ hτ] at e
      have hsign : ((-1 : R) ^ (k + 1)) = -((-1 : R) ^ k) := by
        rw [pow_succ, mul_neg_one]
      rw [hsign, neg_smul, neg_add_eq_zero] at e
      have e2 := congrArg (fun z => ((-1 : R) ^ k) • z) e
      simp only [negOne_smul_smul] at e2
      apply castX_injective (flagValue F (flagFace τ (Fin.last (k + 1))))
        (show q + 1 + ((k + 1 : ℕ) : ℤ) = q + 1 + 1 + (k : ℤ) by omega)
      refine e2.trans ?_
      exact castX_d (flagValue F (flagFace τ (Fin.last (k + 1)))) rfl
        (show q + 1 + ((k + 1 : ℕ) : ℤ) = q + 1 + 1 + (k : ℤ) by omega)
        (x k (flagFace τ (Fin.last (k + 1))))
    refine coneExact_of_quasiIso _ hqi (q + (k : ℤ)) (q + ((k + 1 : ℕ) : ℤ))
      (q + 1 + ((k + 1 : ℕ) : ℤ)) (q + 1 + 1 + ((k + 1 : ℕ) : ℤ)) (by omega) (by omega)
      (by omega) (x (k + 1) τ) _ h1 ?_
    refine h2.trans ?_
    rw [castX_d _ _ (rfl : q + 1 + ((k + 1 : ℕ) : ℤ) = q + 1 + ((k + 1 : ℕ) : ℤ)), castX_rfl]
  choose! α β hα hβ using hex
  set y : flagSum F q := ∑ τ ∈ T,
    (flagSumIn F (k + 1) q (flagIn F (k + 1) (q + ((k + 1 : ℕ) : ℤ)) τ
        (((-1 : R) ^ (k + 1)) • α τ)) +
      flagSumIn F k q (flagIn F k (q + (k : ℤ)) (flagFace τ (Fin.last (k + 1)))
        (((-1 : R) ^ k) • β τ))) with hy
  have hycomp : ∀ m, y m = ∑ τ ∈ T,
      ((flagSumIn F (k + 1) q (flagIn F (k + 1) (q + ((k + 1 : ℕ) : ℤ)) τ
          (((-1 : R) ^ (k + 1)) • α τ))) m +
        (flagSumIn F k q (flagIn F k (q + (k : ℤ)) (flagFace τ (Fin.last (k + 1)))
          (((-1 : R) ^ k) • β τ))) m) := by
    intro m
    rw [hy, DFinsupp.finset_sum_apply]
    exact Finset.sum_congr rfl fun τ _ => DirectSum.add_apply _ _ _
  have hytop : ∀ τ ∈ T, y (k + 1) τ = ((-1 : R) ^ (k + 1)) • α τ := by
    intro τ hτ
    rw [hycomp, ds_sum_apply, Finset.sum_eq_single τ]
    · rw [total_component, total_component_ne F q k (k + 1) (Nat.succ_ne_self k).symm, add_zero,
        flagIn_self]
    · intro ρ _ hρ
      rw [total_component, total_component_ne F q k (k + 1) (Nat.succ_ne_self k).symm, add_zero,
        flagIn_ne F _ _ _ _ hρ]
    · intro h
      exact absurd hτ h
  have hylow : ∀ τ ∈ T, y k (flagFace τ (Fin.last (k + 1))) = ((-1 : R) ^ k) • β τ := by
    intro τ hτ
    rw [hycomp, ds_sum_apply, Finset.sum_eq_single τ]
    · rw [total_component, total_component_ne F q (k + 1) k (Nat.succ_ne_self k), zero_add,
        flagIn_self]
    · intro ρ hρT hρ
      have hne : flagFace ρ (Fin.last (k + 1)) ≠ flagFace τ (Fin.last (k + 1)) := by
        intro e
        refine hρ (DFunLike.ext _ _ fun j => ?_)
        refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [(hmem ρ).1 hρT, (hmem τ).1 hτ]
        · have e2 := congrArg (fun f : BarFlag S k => f j) e
          change ρ ((Fin.last (k + 1)).succAbove j) = τ ((Fin.last (k + 1)).succAbove j) at e2
          rwa [Fin.succAbove_last] at e2
      rw [total_component, total_component_ne F q (k + 1) k (Nat.succ_ne_self k), zero_add,
        flagIn_ne F _ _ _ _ hne]
    · intro h
      exact absurd hτ h
  have hybelow : Below F top (k + 1) q y := by
    intro m π hπ
    rw [hycomp, ds_sum_apply]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have hτtop := (hmem τ).1 hτ
    rw [DirectSum.add_apply]
    have e1 : (flagSumIn F (k + 1) q (flagIn F (k + 1) (q + ((k + 1 : ℕ) : ℤ)) τ
        (((-1 : R) ^ (k + 1)) • α τ))) m π = 0 := by
      by_cases hm : k + 1 = m
      · subst hm
        have hne : τ ≠ π := by
          rintro rfl
          unfold weight at hπ
          rw [if_pos hτtop] at hπ
          omega
        rw [total_component, flagIn_ne F _ _ _ _ hne]
      · rw [total_component_ne F q (k + 1) m hm, DirectSum.zero_apply]
    have e2 : (flagSumIn F k q (flagIn F k (q + (k : ℤ)) (flagFace τ (Fin.last (k + 1)))
        (((-1 : R) ^ k) • β τ))) m π = 0 := by
      by_cases hm : k = m
      · subst hm
        have hne : flagFace τ (Fin.last (k + 1)) ≠ π := by
          rintro rfl
          unfold weight at hπ
          rw [if_neg (face_last_ne top htop k τ)] at hπ
          omega
        rw [total_component, flagIn_ne F _ _ _ _ hne]
      · rw [total_component_ne F q k m hm, DirectSum.zero_apply]
    rw [e1, e2, add_zero]
  refine ⟨y, fun m π hπ => ?_⟩
  change x m π - flagD F q y m π = 0
  rcases (Nat.succ_le_of_lt hπ).lt_or_eq with hgt | heq
  · rw [hx m π (by omega), below_flagD F top htop (k + 1) q y hybelow m π (by omega), sub_self]
  · -- chains of weight exactly `k + 1`
    have hcase : (π (Fin.last m) = top ∧ m = k + 1) ∨ (π (Fin.last m) ≠ top ∧ m = k) := by
      unfold weight at heq
      split_ifs at heq with h
      · exact Or.inl ⟨h, by omega⟩
      · exact Or.inr ⟨h, by omega⟩
    rcases hcase with ⟨hπt, rfl⟩ | ⟨hπt, hmk⟩
    · have hπT : π ∈ T := (hmem π).2 hπt
      rw [flagD_top_with F top htop k q y hybelow π hπt, hytop π hπT, map_smul,
        negOne_smul_smul, hα π hπT, sub_self]
    · subst hmk
      set τ := addTop top htop m π hπt with hτdef
      have hτt : τ (Fin.last (m + 1)) = top := addTop_last top htop m π hπt
      have hτT : τ ∈ T := (hmem τ).2 hτt
      have hface : flagFace τ (Fin.last (m + 1)) = π := addTop_face top htop m π hπt
      have key : x m (flagFace τ (Fin.last (m + 1))) =
          flagD F q y m (flagFace τ (Fin.last (m + 1))) := by
        rw [flagD_top_without F top htop m q y hybelow τ hτt, hytop τ hτT, hylow τ hτT,
          map_smul, map_smul, map_smul, negOne_smul_smul, negOne_smul_smul]
        have h1 : q + 1 + (m : ℤ) = q + ((m + 1 : ℕ) : ℤ) := by omega
        apply castX_injective (flagValue F (flagFace τ (Fin.last (m + 1)))) h1
        rw [map_add, castX_castX _ _ _ (rfl : q + ((m + 1 : ℕ) : ℤ) = q + ((m + 1 : ℕ) : ℤ)),
          ← castX_d (flagValue F (flagFace τ (Fin.last (m + 1))))
            (rfl : q + (m : ℤ) = q + (m : ℤ)) h1 (β τ), castX_rfl, castX_rfl]
        exact hβ τ hτT
      rw [← hface, key, sub_self]

omit htop in
theorem weight_vertex : weight top 0 (vertexFlag top) = 0 := by
  unfold weight
  rw [if_pos]
  rfl

omit htop in
theorem eq_vertex_of_weight (m : ℕ) (π : BarFlag S m) (h : weight top m π = 0) :
    ∃ hm : m = 0, hm ▸ π = vertexFlag top := by
  unfold weight at h
  split_ifs at h with h0
  subst h
  refine ⟨rfl, DFunLike.ext _ _ fun j => ?_⟩
  have : j = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
  rw [this]
  exact h0

omit htop in
theorem vertexIncl_component (q : ℤ) (a : (F.obj top top le_rfl).X q) :
    vertexInclAux F top q a = flagSumIn F 0 q (flagIn F 0 (q + ((0 : ℕ) : ℤ)) (vertexFlag top)
      (castX (flagValue F (vertexFlag top)) (by simp : q = q + ((0 : ℕ) : ℤ)) a)) := rfl

omit htop in
theorem vertexIncl_below (q : ℤ) (a : (F.obj top top le_rfl).X q) :
    Below F top 0 q (vertexInclAux F top q a) := by
  intro m π hπ
  rw [vertexIncl_component]
  by_cases hm : 0 = m
  · subst hm
    have hne : vertexFlag top ≠ π := by
      rintro rfl
      rw [weight_vertex] at hπ
      exact lt_irrefl _ hπ
    rw [total_component, flagIn_ne F _ _ _ _ hne]
  · rw [total_component_ne F q 0 m hm, DirectSum.zero_apply]

omit htop in
theorem vertexIncl_injective (q : ℤ) : Function.Injective (vertexInclAux F top q) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  rw [vertexIncl_component] at ha
  have e := congrArg (fun z : flagSum F q => z 0 (vertexFlag top)) ha
  simp only at e
  rw [total_component, flagIn_self] at e
  exact (castX_injective (flagValue F (vertexFlag top)) _) (e.trans (castX_zero _ _).symm)

theorem vertexIncl_quasiIso (hF : RightShrinkQuasiIso F) :
    isQuasiIso (vertexIncl F top) := by
  apply quasiIso_of_coneExact
  intro p q r s hp hq hr a b ha hab
  subst hp hq hr
  change flagSum F (p + 1) at b
  rw [totalDiagram_d] at hab
  have hab' : vertexInclAux F top (p + 1 + 1) a = flagD F (p + 1) b := hab
  -- remove all chains of positive weight from `b`
  have hdb : Below F top 0 (p + 1 + 1) (flagD F (p + 1) b) := by
    rw [← hab']
    exact vertexIncl_below F top _ a
  have step : ∀ (n : ℕ) (x : flagSum F (p + 1)), Below F top n (p + 1) x →
      Below F top 0 (p + 1 + 1) (flagD F (p + 1) x) →
      ∃ y : flagSum F p, Below F top 0 (p + 1) (x - flagD F p y) := by
    intro n
    induction n with
    | zero =>
      intro x hx _
      refine ⟨0, ?_⟩
      rw [map_zero, sub_zero]
      exact hx
    | succ n ih =>
      intro x hx hdx
      obtain ⟨y, hy⟩ := remove_top F top htop hF n p x hx hdx
      obtain ⟨z, hz⟩ := ih (x - flagD F p y) hy (by
        rw [map_sub, flagD_sq, sub_zero]
        exact hdx)
      refine ⟨y + z, ?_⟩
      rw [map_add, ← sub_sub]
      exact hz
  have hbig : Below F top (Fintype.card S) (p + 1) b := by
    intro m π hπ
    have : Fintype.card S ≤ m := by
      unfold weight at hπ
      split_ifs at hπ <;> omega
    rw [total_high F _ b m this, DirectSum.zero_apply]
  obtain ⟨y, hy⟩ := step _ b hbig hdb
  set z : flagSum F (p + 1) := b - flagD F p y with hz
  set c : (F.obj top top le_rfl).X (p + 1) :=
    castX (flagValue F (vertexFlag top)) (by simp : p + 1 + ((0 : ℕ) : ℤ) = p + 1)
      (z 0 (vertexFlag top)) with hc
  have hzc : vertexInclAux F top (p + 1) c = z := by
    rw [vertexIncl_component]
    refine total_ext F _ fun m => ?_
    by_cases hm : 0 = m
    · subst hm
      rw [total_component]
      refine column_ext F 0 _ fun π => ?_
      by_cases hπ : vertexFlag top = π
      · subst hπ
        rw [flagIn_self, hc, castX_castX _ _ _ (rfl : p + 1 + ((0 : ℕ) : ℤ) = p + 1 + ((0 : ℕ) : ℤ)),
          castX_rfl]
      · rw [flagIn_ne F _ _ _ _ hπ]
        refine (hy 0 π (Nat.pos_of_ne_zero fun h => ?_)).symm
        obtain ⟨h0, e⟩ := eq_vertex_of_weight top 0 π h
        exact hπ e.symm
    · rw [total_component_ne F (p + 1) 0 m hm]
      refine (column_ext F m _ fun π => ?_).symm
      rw [DirectSum.zero_apply]
      refine hy m π (Nat.pos_of_ne_zero fun h => ?_)
      obtain ⟨h0, -⟩ := eq_vertex_of_weight top m π h
      exact hm h0.symm
  have hbz : b = z + flagD F p y := by
    rw [hz, sub_add_cancel]
  refine ⟨c, y, ?_, ?_⟩
  · apply vertexIncl_injective F top (p + 1 + 1)
    have e := congrArg (fun g : (F.obj top top le_rfl).X (p + 1) ⟶
        (totalDiagram F).X (p + 1 + 1) => g.hom c) ((vertexIncl F top).comm (p + 1) (p + 1 + 1))
    change (totalDiagram F).d (p + 1) (p + 1 + 1) (vertexInclAux F top (p + 1) c) =
      vertexInclAux F top (p + 1 + 1) ((F.obj top top le_rfl).d (p + 1) (p + 1 + 1) c) at e
    rw [← e, totalDiagram_d, hzc, hab', hbz, map_add, flagD_sq, add_zero]
    rfl
  · rw [totalDiagram_d]
    change b = vertexInclAux F top (p + 1) c + flagD F p y
    rw [hzc]
    exact hbz

end Terminal

end ImplicitAtlas.Impl.Full.XP.HocolimFiltration

namespace ImplicitAtlas.Full.XP

open ImplicitAtlas.Full.HA ImplicitAtlas.Impl.Full.XP.HocolimFiltration

/-- Lemmas A.7.3 and A.7.4 of Pardon for finite posets and arbitrary commutative coefficients. -/
theorem diagram_filtration_proved :
    ∀ (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S],
      HocolimTerminalStatement R S ∧ HocolimQuasiIsoStatement R S := by
  intro R _ S _ _
  constructor
  · intro F top hmax huniq hF
    exact vertexIncl_quasiIso F top (isTop_of_unique_isMax huniq) hF
  · intro F G u hu
    exact totalMap_quasiIso u hu

end ImplicitAtlas.Full.XP
