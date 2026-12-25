import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import VirtualFundamentalClass.Impl.Homology.TwoOpenSmallChains
import VirtualFundamentalClass.Impl.Homology.InjectiveChainMap
import VirtualFundamentalClass.Impl.Homology.PunctureCongruence

/-!
# Mayer–Vietoris for rational singular homology

The long exact sequence of an open cover by two sets (Hatcher §2.2, pp. 149–150), the direct sum
decomposition for a finite disjoint open cover (Proposition 2.6) and `H₀` of a path connected
space (Proposition 2.7), all at the level of singular chains.
-/

open CategoryTheory TopCat AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace ImplicitAtlas.Impl.Homology.MayerVietoris

open VFC

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-! ### Chains -/

theorem onChains_eq (k : ℕ) (f : C(X,Y)) (z : C(DeltaQ k, X) →₀ ℚ) :
    onChains k f z = (Finsupp.mapDomain (fun σ : C(DeltaQ k, X) => f.comp σ) z :
      C(DeltaQ k, Y) →₀ ℚ) := by
  induction z using Finsupp.induction with
  | h0 =>
    rw [Finsupp.mapDomain_zero]
    exact onChains_zero k f
  | ha a b g _ _ ih =>
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    refine (onChains_add k f _ _).trans ?_
    exact congrArg₂ (fun x y : C(DeltaQ k, Y) →₀ ℚ => x + y) (onChains_single k f a b) ih

theorem onChains_comp (k : ℕ) (f : C(X,Y)) (g : C(Y,Z)) (z : (CQ X).X k) :
    onChains k (g.comp f) z = onChains k g (onChains k f z) := by
  have h : chainsQ.map (X := TopCat.of X) (Y := TopCat.of Z) (g.comp f) =
      chainsQ.map (X := TopCat.of X) (Y := TopCat.of Y) f ≫
        chainsQ.map (X := TopCat.of Y) (Y := TopCat.of Z) g :=
    chainsQ.map_comp (X := TopCat.of X) (Y := TopCat.of Y) (Z := TopCat.of Z) f g
  unfold onChains
  rw [h]
  rfl

theorem onChains_id (k : ℕ) (z : (CQ X).X k) : onChains k (ContinuousMap.id X) z = z := by
  have h : chainsQ.map (X := TopCat.of X) (Y := TopCat.of X) (ContinuousMap.id X) =
      𝟙 (chainsQ.obj (TopCat.of X)) := chainsQ.map_id (TopCat.of X)
  unfold onChains
  rw [h]
  rfl

theorem onChains_smul (k : ℕ) (f : C(X,Y)) (t : ℚ) (z : (CQ X).X k) :
    onChains k f (t • z) = t • onChains k f z := by
  unfold onChains
  exact map_smul _ _ _

theorem onChains_sub (k : ℕ) (f : C(X,Y)) (a b : (CQ X).X k) :
    onChains k f (a - b) = onChains k f a - onChains k f b := by
  unfold onChains
  exact map_sub _ _ _

theorem onChains_sum {ι : Type} (s : Finset ι) (k : ℕ) (f : C(X,Y)) (a : ι → (CQ X).X k) :
    onChains k f (∑ i ∈ s, a i) = ∑ i ∈ s, onChains k f (a i) := by
  unfold onChains
  exact map_sum _ _ _

theorem d_onChains (f : C(X,Y)) (i j : ℕ) (z : (CQ X).X i) :
    (CQ Y).d i j (onChains i f z) = onChains j f ((CQ X).d i j z) := by
  have h := (chainsQ.map (X := TopCat.of X) (Y := TopCat.of Y) f).comm i j
  exact congrArg (fun g : (CQ X).X i ⟶ (CQ Y).X j => g.hom z) h

theorem d_d (i j k : ℕ) (z : (CQ X).X i) : (CQ X).d j k ((CQ X).d i j z) = 0 :=
  congrArg (fun g : (CQ X).X i ⟶ (CQ X).X k => g.hom z) ((CQ X).d_comp_d i j k)

/-! ### Homology classes of cycles -/

/-- A chain is a cycle. -/
def IsCyc (n : ℕ) (z : (CQ X).X n) : Prop := (CQ X).d n (n - 1) z = 0

theorem next_eq (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n <;> simp

theorem isCyc_zero_degree (z : (CQ X).X 0) : IsCyc 0 z := by
  have h : (CQ X).d 0 (0 - 1) = 0 := (CQ X).shape _ _ (by simp)
  exact congrArg (fun g : (CQ X).X 0 ⟶ (CQ X).X (0 - 1) => g.hom z) h

/-- The element of the module of cycles given by a cycle. -/
def cyc {n : ℕ} (z : (CQ X).X n) (hz : IsCyc n z) : (CQ X).cycles n :=
  (CQ X).liftCycles (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((CQ X).X n) z)) (n - 1)
    (next_eq n) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext_ring
      change (CQ X).d n (n - 1) ((1 : ℚ) • z) = 0
      rw [one_smul]
      exact hz) (1 : ℚ)

theorem iCycles_cyc {n : ℕ} (z : (CQ X).X n) (hz : IsCyc n z) :
    (CQ X).iCycles n (cyc z hz) = z := by
  have h := congrArg (fun g : ModuleCat.of ℚ ℚ ⟶ (CQ X).X n => g.hom (1 : ℚ))
    ((CQ X).liftCycles_i (ModuleCat.ofHom (LinearMap.toSpanSingleton ℚ ((CQ X).X n) z)) (n - 1)
      (next_eq n) (by
        apply ModuleCat.hom_ext
        apply LinearMap.ext_ring
        change (CQ X).d n (n - 1) ((1 : ℚ) • z) = 0
        rw [one_smul]
        exact hz))
  exact h.trans (one_smul ℚ z)

theorem iCycles_injective (n : ℕ) : Function.Injective ((CQ X).iCycles n) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

/-- The homology class of a cycle. -/
def cls {n : ℕ} (z : (CQ X).X n) (hz : IsCyc n z) : HQ n X :=
  (CQ X).homologyπ n (cyc z hz)

theorem cls_congr {n : ℕ} {z w : (CQ X).X n} (h : z = w) (hz : IsCyc n z) (hw : IsCyc n w) :
    cls z hz = cls w hw := by
  subst h
  rfl

theorem cls_surj {n : ℕ} (a : HQ n X) : ∃ (z : (CQ X).X n) (hz : IsCyc n z), a = cls z hz := by
  obtain ⟨b, hb⟩ := (ModuleCat.epi_iff_surjective ((CQ X).homologyπ n)).1 inferInstance a
  have hz : IsCyc n ((CQ X).iCycles n b) :=
    congrArg (fun g : (CQ X).cycles n ⟶ (CQ X).X (n - 1) => g.hom b)
      ((CQ X).iCycles_d n (n - 1))
  refine ⟨_, hz, ?_⟩
  have e : cyc _ hz = b := iCycles_injective n (iCycles_cyc _ _)
  unfold cls
  rw [e]
  exact hb.symm

theorem cls_eq_zero_iff {n : ℕ} (z : (CQ X).X n) (hz : IsCyc n z) :
    cls z hz = 0 ↔ ∃ b : (CQ X).X (n+1), (CQ X).d (n+1) n b = z := by
  have hprev : (ComplexShape.down ℕ).prev n = n + 1 := by simp
  have hS : (ShortComplex.mk ((CQ X).toCycles (n+1) n) ((CQ X).homologyπ n)
      ((CQ X).toCycles_comp_homologyπ (n+1) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ ((CQ X).homologyIsCokernel (n+1) n hprev)
  have hto : ∀ b : (CQ X).X (n+1),
      (CQ X).iCycles n ((CQ X).toCycles (n+1) n b) = (CQ X).d (n+1) n b := fun b =>
    congrArg (fun g : (CQ X).X (n+1) ⟶ (CQ X).X n => g.hom b) ((CQ X).toCycles_i (n+1) n)
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff _).1 hS (cyc z hz) h
    refine ⟨b, ?_⟩
    have e := congrArg ((CQ X).iCycles n) hb
    exact (hto b).symm.trans (e.trans (iCycles_cyc z hz))
  · rintro ⟨b, hb⟩
    have e : (CQ X).toCycles (n+1) n b = cyc z hz :=
      iCycles_injective n ((hto b).trans (hb.trans (iCycles_cyc z hz).symm))
    unfold cls
    rw [← e]
    exact congrArg (fun g : (CQ X).X (n+1) ⟶ (CQ X).homology n => g.hom b)
      ((CQ X).toCycles_comp_homologyπ (n+1) n)

theorem isCyc_add {n : ℕ} {z w : (CQ X).X n} (hz : IsCyc n z) (hw : IsCyc n w) :
    IsCyc n (z + w) := by
  unfold IsCyc at *
  rw [map_add, hz, hw, add_zero]

theorem isCyc_smul {n : ℕ} (t : ℚ) {z : (CQ X).X n} (hz : IsCyc n z) : IsCyc n (t • z) := by
  unfold IsCyc at *
  rw [map_smul, hz, smul_zero]

theorem isCyc_neg {n : ℕ} {z : (CQ X).X n} (hz : IsCyc n z) : IsCyc n (-z) := by
  unfold IsCyc at *
  rw [map_neg, hz, neg_zero]

theorem isCyc_sub {n : ℕ} {z w : (CQ X).X n} (hz : IsCyc n z) (hw : IsCyc n w) :
    IsCyc n (z - w) := by
  unfold IsCyc at *
  rw [map_sub, hz, hw, sub_zero]

theorem isCyc_zero (n : ℕ) : IsCyc n (0 : (CQ X).X n) := by
  unfold IsCyc
  rw [map_zero]

theorem isCyc_boundary {n : ℕ} (b : (CQ X).X (n+1)) : IsCyc n ((CQ X).d (n+1) n b) :=
  d_d _ _ _ b

theorem cls_add {n : ℕ} (z w : (CQ X).X n) (hz : IsCyc n z) (hw : IsCyc n w)
    (h : IsCyc n (z + w)) : cls (z + w) h = cls z hz + cls w hw := by
  have e : cyc (z + w) h = cyc z hz + cyc w hw := by
    apply iCycles_injective n
    rw [map_add, iCycles_cyc, iCycles_cyc, iCycles_cyc]
  unfold cls
  rw [e]
  exact map_add ((CQ X).homologyπ n).hom _ _

theorem cls_smul {n : ℕ} (t : ℚ) (z : (CQ X).X n) (hz : IsCyc n z) (h : IsCyc n (t • z)) :
    cls (t • z) h = t • cls z hz := by
  have e : cyc (t • z) h = t • cyc z hz := by
    apply iCycles_injective n
    rw [map_smul, iCycles_cyc, iCycles_cyc]
  unfold cls
  rw [e]
  exact map_smul ((CQ X).homologyπ n).hom _ _

theorem cls_zero (n : ℕ) (h : IsCyc n (0 : (CQ X).X n)) : cls (0 : (CQ X).X n) h = 0 :=
  (cls_eq_zero_iff _ _).2 ⟨0, map_zero _⟩

theorem cls_sub {n : ℕ} (z w : (CQ X).X n) (hz : IsCyc n z) (hw : IsCyc n w)
    (h : IsCyc n (z - w)) : cls (z - w) h = cls z hz - cls w hw := by
  have e := cls_add (z - w) w h hw (isCyc_add h hw)
  rw [cls_congr (sub_add_cancel z w) (isCyc_add h hw) hz] at e
  rw [e, add_sub_cancel_right]

theorem cls_boundary {n : ℕ} (b : (CQ X).X (n+1)) (h : IsCyc n ((CQ X).d (n+1) n b)) :
    cls _ h = 0 :=
  (cls_eq_zero_iff _ _).2 ⟨b, rfl⟩

theorem isCyc_map {n : ℕ} (f : C(X,Y)) {z : (CQ X).X n} (hz : IsCyc n z) :
    IsCyc n (onChains n f z) := by
  unfold IsCyc at *
  rw [d_onChains, hz, onChains_zero]

theorem push_cls {n : ℕ} (f : C(X,Y)) (z : (CQ X).X n) (hz : IsCyc n z) :
    push n f (cls z hz) = cls (onChains n f z) (isCyc_map f hz) := by
  let φ := chainsQ.map (X := TopCat.of X) (Y := TopCat.of Y) f
  have h1 := congrArg (fun g : (CQ X).cycles n ⟶ (CQ Y).homology n => g.hom (cyc z hz))
    (HomologicalComplex.homologyπ_naturality φ n)
  have h2 : HomologicalComplex.cyclesMap φ n (cyc z hz) =
      cyc (onChains n f z) (isCyc_map f hz) := by
    apply iCycles_injective n
    have h3 := congrArg (fun g : (CQ X).cycles n ⟶ (CQ Y).X n => g.hom (cyc z hz))
      (HomologicalComplex.cyclesMap_i φ n)
    refine h3.trans ?_
    rw [iCycles_cyc]
    change (φ.f n) ((CQ X).iCycles n (cyc z hz)) = _
    rw [iCycles_cyc]
    rfl
  refine h1.trans ?_
  unfold cls
  rw [← h2]
  rfl

/-! ### Subspaces -/

/-- The inclusion of a subspace. -/
abbrev incl (S : Set X) : C(S, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem chainIn_all (S : Set X) (hS : ∀ x, x ∈ S) {q : ℕ} (z : (CQ X).X q) : chainIn S z := by
  let e : C(X, S) := ⟨fun x => ⟨x, hS x⟩, continuous_id.subtype_mk _⟩
  refine ⟨onChains q e z, ?_⟩
  change z = onChains q (incl S) (onChains q e z)
  rw [← onChains_comp]
  have h : (incl S).comp e = ContinuousMap.id X := by
    ext x
    rfl
  rw [h, onChains_id]

section TwoSets

variable (U V : Set X)

/-- The inclusion of the intersection into the first set. -/
abbrev jl : C(↥(U ∩ V), U) :=
  ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩

/-- The inclusion of the intersection into the second set. -/
abbrev jr : C(↥(U ∩ V), V) :=
  ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩

theorem incl_comp_jl : (incl U).comp (jl U V) = (incl V).comp (jr U V) := by
  ext x
  rfl

theorem onChains_jl_jr (q : ℕ) (r : (CQ ↥(U ∩ V)).X q) :
    onChains q (incl U) (onChains q (jl U V) r) =
      onChains q (incl V) (onChains q (jr U V) r) := by
  rw [← onChains_comp, ← onChains_comp, incl_comp_jl]

theorem jl_injective (q : ℕ) : Function.Injective (onChains q (jl U V)) :=
  onChains_injective_of_injective _ (Set.inclusion_injective Set.inter_subset_left) q

theorem jr_injective (q : ℕ) : Function.Injective (onChains q (jr U V)) :=
  onChains_injective_of_injective _ (Set.inclusion_injective Set.inter_subset_right) q

theorem exists_inter_chain (q : ℕ) (u : (CQ U).X q) (v : (CQ V).X q)
    (h : onChains q (incl U) u = onChains q (incl V) v) :
    ∃ r : (CQ ↥(U ∩ V)).X q, onChains q (jl U V) r = u ∧ onChains q (jr U V) r = v := by
  let u' : C(DeltaQ q, U) →₀ ℚ := u
  let v' : C(DeltaQ q, V) →₀ ℚ := v
  let F : C(DeltaQ q, ↥(U ∩ V)) → C(DeltaQ q, U) := fun τ => (jl U V).comp τ
  have hF : Function.Injective F := by
    intro a b hab
    ext t
    have := congrArg (fun g : C(DeltaQ q, U) => (g t : X)) hab
    exact this
  have hiU : Function.Injective (fun σ : C(DeltaQ q, U) => (incl U).comp σ) := by
    intro a b hab
    ext t
    have := congrArg (fun g : C(DeltaQ q, X) => g t) hab
    exact this
  have h' : (Finsupp.mapDomain (fun σ : C(DeltaQ q, U) => (incl U).comp σ) u' :
        C(DeltaQ q, X) →₀ ℚ) =
      Finsupp.mapDomain (fun σ : C(DeltaQ q, V) => (incl V).comp σ) v' := by
    rw [onChains_eq, onChains_eq] at h
    exact h
  have hsupp : (u'.support : Set C(DeltaQ q, U)) ⊆ Set.range F := by
    intro σ hσ
    have h1 : (Finsupp.mapDomain (fun σ : C(DeltaQ q, V) => (incl V).comp σ) v')
        ((incl U).comp σ) ≠ 0 := by
      rw [← h', Finsupp.mapDomain_apply hiU]
      exact Finsupp.mem_support_iff.1 hσ
    classical
    have h2 := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h1)
    obtain ⟨τ, -, hτ⟩ := Finset.mem_image.1 h2
    have hmem : ∀ t, (σ t : X) ∈ V := by
      intro t
      have := congrArg (fun g : C(DeltaQ q, X) => g t) hτ
      change (τ t : X) = (σ t : X) at this
      rw [← this]
      exact (τ t).2
    refine ⟨⟨fun t => ⟨(σ t : X), (σ t).2, hmem t⟩,
      (continuous_subtype_val.comp σ.continuous).subtype_mk _⟩, ?_⟩
    ext t
    rfl
  let r : C(DeltaQ q, ↥(U ∩ V)) →₀ ℚ := Finsupp.comapDomain F u' hF.injOn
  have hr : onChains q (jl U V) r = u := by
    rw [onChains_eq]
    exact Finsupp.mapDomain_comapDomain F hF u' hsupp
  refine ⟨r, hr, ?_⟩
  apply onChains_injective_of_injective (incl V) Subtype.val_injective q
  rw [← onChains_jl_jr, hr, h]

variable {U V} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ)
include hU hV hUV

theorem small_decomp {q : ℕ} (z : (CQ X).X q)
    (hz : ∀ k : ℕ, q = k + 1 → smallForPair U V ((CQ X).d q k z)) :
    ∃ (b : (CQ X).X (q+1)) (u : (CQ U).X q) (v : (CQ V).X q),
      z - (CQ X).d (q+1) q b = onChains q (incl U) u + onChains q (incl V) v := by
  obtain ⟨b, -, u', v', ⟨u, hu⟩, ⟨v, hv⟩, h⟩ := smallForPair_mod_boundary U V hU hV z
    (chainIn_all (U ∪ V) (fun x => by rw [hUV]; trivial) z) hz
  refine ⟨b, u, v, ?_⟩
  rw [h, hu, hv]

/-- The relation defining the connecting homomorphism. -/
def Rel (U V : Set X) (n : ℕ) (a : HQ (n+1) X) (c : HQ n ↥(U ∩ V)) : Prop :=
  ∃ (z : (CQ X).X (n+1)) (hz : IsCyc (n+1) z) (b : (CQ X).X (n+2)) (u : (CQ U).X (n+1))
    (v : (CQ V).X (n+1)) (w : (CQ ↥(U ∩ V)).X n) (hw : IsCyc n w),
    a = cls z hz ∧
    z - (CQ X).d (n+2) (n+1) b = onChains (n+1) (incl U) u + onChains (n+1) (incl V) v ∧
    onChains n (jl U V) w = (CQ U).d (n+1) n u ∧
    onChains n (jr U V) w = -(CQ V).d (n+1) n v ∧
    c = cls w hw

theorem rel_total (n : ℕ) (a : HQ (n+1) X) : ∃ c, Rel U V n a c := by
  obtain ⟨z, hz, rfl⟩ := cls_surj a
  obtain ⟨b, u, v, h⟩ := small_decomp hU hV hUV z (fun k hk => by
    obtain rfl : k = n := by omega
    have e : (CQ X).d (k+1) k z = 0 := hz
    refine ⟨0, 0, ⟨0, (onChains_zero _ _).symm⟩, ⟨0, (onChains_zero _ _).symm⟩, ?_⟩
    rw [e, add_zero])
  have hd := congrArg ((CQ X).d (n+1) n) h
  have e : (CQ X).d (n+1) n z = 0 := hz
  rw [map_sub, map_add, d_d, e, sub_zero, d_onChains, d_onChains] at hd
  have h2 : onChains n (incl U) ((CQ U).d (n+1) n u) =
      onChains n (incl V) (-(CQ V).d (n+1) n v) := by
    rw [onChains_neg]
    exact eq_neg_of_add_eq_zero_left hd.symm
  obtain ⟨w, hw1, hw2⟩ := exists_inter_chain U V n _ _ h2
  have hw : IsCyc n w := by
    apply jl_injective U V (n - 1)
    rw [← d_onChains, hw1, d_d, onChains_zero]
  exact ⟨_, z, hz, b, u, v, w, hw, rfl, h, hw1, hw2, rfl⟩

theorem rel_unique (n : ℕ) (a : HQ (n+1) X) (c c' : HQ n ↥(U ∩ V))
    (h : Rel U V n a c) (h' : Rel U V n a c') : c = c' := by
  obtain ⟨z, hz, b, u, v, w, hw, ha, hdec, hl, hr, rfl⟩ := h
  obtain ⟨z', hz', b', u', v', w', hw', ha', hdec', hl', hr', rfl⟩ := h'
  have h0 : cls (z - z') (isCyc_sub hz hz') = 0 := by
    rw [cls_sub z z' hz hz', ← ha, ← ha', sub_self]
  obtain ⟨e0, he0⟩ := (cls_eq_zero_iff _ _).1 h0
  let e := e0 - b + b'
  have hde : (CQ X).d (n+2) (n+1) e =
      onChains (n+1) (incl U) (u - u') + onChains (n+1) (incl V) (v - v') := by
    simp only [e, map_add, map_sub, he0, onChains_sub]
    rw [sub_eq_iff_eq_add] at hdec hdec'
    rw [hdec, hdec']
    abel
  clear_value e
  obtain ⟨f, s, t, hst⟩ := small_decomp hU hV hUV e (fun k hk => by
    obtain rfl : k = n+1 := by omega
    refine ⟨_, _, ⟨u - u', rfl⟩, ⟨v - v', rfl⟩, hde⟩)
  have hd := congrArg ((CQ X).d (n+2) (n+1)) hst
  rw [map_sub, d_d, sub_zero, hde, map_add ((CQ X).d (n+2) (n+1)).hom (onChains (n+2) (incl U) s)
    (onChains (n+2) (incl V) t)] at hd
  change _ = (CQ X).d (n+2) (n+1) (onChains (n+2) (incl U) s) +
    (CQ X).d (n+2) (n+1) (onChains (n+2) (incl V) t) at hd
  rw [d_onChains, d_onChains] at hd
  have h2 : onChains (n+1) (incl U) (u - u' - (CQ U).d (n+2) (n+1) s) =
      onChains (n+1) (incl V) (-(v - v' - (CQ V).d (n+2) (n+1) t)) := by
    rw [onChains_neg, onChains_sub _ (incl U), onChains_sub _ (incl V) (v - v')]
    have key : onChains (n+1) (incl U) (u - u') = onChains (n+1) (incl U) ((CQ U).d (n+2) (n+1) s) +
        onChains (n+1) (incl V) ((CQ V).d (n+2) (n+1) t) -
        onChains (n+1) (incl V) (v - v') := eq_sub_of_add_eq hd
    rw [key]
    abel
  obtain ⟨r, hr1, hr2⟩ := exists_inter_chain U V (n+1) _ _ h2
  have hb : (CQ ↥(U ∩ V)).d (n+1) n r = w - w' := by
    apply jl_injective U V n
    rw [← d_onChains, hr1, map_sub, map_sub, d_d, sub_zero, onChains_sub, hl, hl']
  have h3 : cls (w - w') (isCyc_sub hw hw') = 0 := (cls_eq_zero_iff _ _).2 ⟨r, hb⟩
  rw [cls_sub w w' hw hw'] at h3
  exact sub_eq_zero.1 h3

theorem rel_add (n : ℕ) (a a' : HQ (n+1) X) (c c' : HQ n ↥(U ∩ V))
    (h : Rel U V n a c) (h' : Rel U V n a' c') :
    Rel U V n (a + a') (c + c') := by
  obtain ⟨z, hz, b, u, v, w, hw, ha, hdec, hl, hr, hc⟩ := h
  obtain ⟨z', hz', b', u', v', w', hw', ha', hdec', hl', hr', hc'⟩ := h'
  refine ⟨z + z', isCyc_add hz hz', b + b', u + u', v + v', w + w', isCyc_add hw hw', ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [ha, ha', cls_add z z' hz hz']
  · rw [sub_eq_iff_eq_add] at hdec hdec'
    rw [map_add, hdec, hdec', onChains_add, onChains_add]
    abel
  · rw [onChains_add, hl, hl', map_add]
  · rw [onChains_add, hr, hr', map_add, neg_add]
  · rw [hc, hc', cls_add w w' hw hw']

theorem rel_smul (n : ℕ) (t : ℚ) (a : HQ (n+1) X) (c : HQ n ↥(U ∩ V))
    (h : Rel U V n a c) : Rel U V n (t • a) (t • c) := by
  obtain ⟨z, hz, b, u, v, w, hw, ha, hdec, hl, hr, hc⟩ := h
  refine ⟨t • z, isCyc_smul t hz, t • b, t • u, t • v, t • w, isCyc_smul t hw, ?_, ?_,
    ?_, ?_, ?_⟩
  · rw [ha, cls_smul t z hz]
  · rw [map_smul, ← smul_sub, hdec, smul_add, onChains_smul, onChains_smul]
  · rw [onChains_smul, hl, map_smul]
  · rw [onChains_smul, hr, map_smul, smul_neg]
  · rw [hc, cls_smul t w hw]

omit hU hV hUV in
/-- The connecting homomorphism. -/
def δ (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = Set.univ) (n : ℕ) : HQ (n+1) X →ₗ[ℚ] HQ n ↥(U ∩ V) where
  toFun a := Classical.choose (rel_total hU hV hUV n a)
  map_add' a a' := rel_unique hU hV hUV n _ _ _
    (Classical.choose_spec (rel_total hU hV hUV n (a + a')))
    (rel_add hU hV hUV n _ _ _ _ (Classical.choose_spec (rel_total hU hV hUV n a))
      (Classical.choose_spec (rel_total hU hV hUV n a')))
  map_smul' t a := rel_unique hU hV hUV n _ _ _
    (Classical.choose_spec (rel_total hU hV hUV n (t • a)))
    (rel_smul hU hV hUV n t _ _ (Classical.choose_spec (rel_total hU hV hUV n a)))

theorem δ_rel (n : ℕ) (a : HQ (n+1) X) : Rel U V n a (δ hU hV hUV n a) :=
  Classical.choose_spec (rel_total hU hV hUV n a)

theorem δ_eq (n : ℕ) (a : HQ (n+1) X) (c : HQ n ↥(U ∩ V)) (h : Rel U V n a c) :
    δ hU hV hUV n a = c :=
  rel_unique hU hV hUV n _ _ _ (δ_rel hU hV hUV n a) h

theorem exact_alpha_beta (n : ℕ) : Function.Exact
    (fun a : HQ n ↥(U ∩ V) => (push n (jl U V) a, push n (jr U V) a))
    (fun p : HQ n U × HQ n V => push n (incl U) p.1 - push n (incl V) p.2) := by
  rintro ⟨p, q⟩
  dsimp only
  constructor
  · intro h
    obtain ⟨u, hu, rfl⟩ := cls_surj p
    obtain ⟨v, hv, rfl⟩ := cls_surj q
    rw [push_cls, push_cls, ← cls_sub _ _ _ _ (isCyc_sub (isCyc_map _ hu) (isCyc_map _ hv))] at h
    obtain ⟨c, hc⟩ := (cls_eq_zero_iff _ _).1 h
    obtain ⟨f, s, t, hst⟩ := small_decomp hU hV hUV c (fun k hk => by
      obtain rfl : k = n := by omega
      refine ⟨_, _, ⟨u, rfl⟩, ⟨-v, rfl⟩, ?_⟩
      rw [hc, onChains_neg, sub_eq_add_neg])
    have hd := congrArg ((CQ X).d (n+1) n) hst
    rw [map_sub, map_add, d_d, sub_zero, d_onChains, d_onChains, hc] at hd
    have h2 : onChains n (incl U) (u - (CQ U).d (n+1) n s) =
        onChains n (incl V) (v + (CQ V).d (n+1) n t) := by
      rw [onChains_sub, onChains_add]
      rw [sub_eq_iff_eq_add] at hd ⊢
      rw [hd]
      abel
    obtain ⟨r, hr1, hr2⟩ := exists_inter_chain U V n _ _ h2
    have hr : IsCyc n r := by
      apply jl_injective U V (n - 1)
      have eu : (CQ U).d n (n - 1) u = 0 := hu
      rw [← d_onChains, hr1, map_sub, eu, d_d, sub_zero, onChains_zero]
    refine ⟨cls r hr, ?_⟩
    refine Prod.ext ?_ ?_
    · change push n (jl U V) (cls r hr) = cls u hu
      rw [push_cls, cls_congr hr1 _ (isCyc_sub hu (isCyc_boundary s)),
        cls_sub u _ hu (isCyc_boundary s), cls_boundary, sub_zero]
    · change push n (jr U V) (cls r hr) = cls v hv
      rw [push_cls, cls_congr hr2 _ (isCyc_add hv (isCyc_boundary t)),
        cls_add v _ hv (isCyc_boundary t), cls_boundary, add_zero]
  · rintro ⟨a, ha⟩
    obtain ⟨r, hr, rfl⟩ := cls_surj a
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ha
    dsimp only
    rw [push_cls (jl U V), push_cls (jr U V), push_cls, push_cls, sub_eq_zero]
    exact cls_congr (onChains_jl_jr U V n r) _ _

theorem exact_beta_δ (n : ℕ) : Function.Exact
    (fun p : HQ (n+1) U × HQ (n+1) V =>
      push (n+1) (incl U) p.1 - push (n+1) (incl V) p.2)
    (δ hU hV hUV n) := by
  intro a
  constructor
  · intro h
    obtain ⟨z, hz, b, u, v, w, hw, ha, hdec, hl, hr, hc⟩ := δ_rel hU hV hUV n a
    rw [h] at hc
    obtain ⟨r, hrw⟩ := (cls_eq_zero_iff _ _).1 hc.symm
    have hp : IsCyc (n+1) (u - onChains (n+1) (jl U V) r) := by
      change (CQ U).d (n+1) n (u - onChains (n+1) (jl U V) r) = 0
      rw [map_sub, d_onChains, hrw, hl, sub_self]
    have hq : IsCyc (n+1) (v + onChains (n+1) (jr U V) r) := by
      change (CQ V).d (n+1) n (v + onChains (n+1) (jr U V) r) = 0
      rw [map_add, d_onChains, hrw, hr, add_neg_cancel]
    refine ⟨(cls _ hp, cls _ (isCyc_neg hq)), ?_⟩
    dsimp only
    rw [push_cls, push_cls, ← cls_sub _ _ _ _
      (isCyc_sub (isCyc_map _ hp) (isCyc_map _ (isCyc_neg hq))), ha]
    have hrs : onChains (n+1) (incl U) (u - onChains (n+1) (jl U V) r) -
          onChains (n+1) (incl V) (-(v + onChains (n+1) (jr U V) r)) =
        z - (CQ X).d (n+2) (n+1) b := by
      rw [onChains_neg, onChains_sub, onChains_add, onChains_jl_jr, hdec]
      abel
    rw [cls_congr hrs _ (isCyc_sub hz (isCyc_boundary b)), cls_sub z _ hz (isCyc_boundary b),
      cls_boundary, sub_zero]
  · rintro ⟨⟨p, q⟩, rfl⟩
    obtain ⟨u, hu, rfl⟩ := cls_surj p
    obtain ⟨v, hv, rfl⟩ := cls_surj q
    refine δ_eq hU hV hUV n _ 0 ?_
    have hz : IsCyc (n+1) (onChains (n+1) (incl U) u - onChains (n+1) (incl V) v) :=
      isCyc_sub (isCyc_map _ hu) (isCyc_map _ hv)
    have eu : (CQ U).d (n+1) n u = 0 := hu
    have ev : (CQ V).d (n+1) n v = 0 := hv
    refine ⟨_, hz, 0, u, -v, 0, isCyc_zero n, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only
      rw [push_cls, push_cls, cls_sub _ _ (isCyc_map _ hu) (isCyc_map _ hv)]
    · rw [map_zero, sub_zero, onChains_neg, sub_eq_add_neg]
    · rw [onChains_zero, eu]
    · rw [onChains_zero, map_neg, ev, neg_zero, neg_zero]
    · rw [cls_zero]

theorem exact_δ_alpha (n : ℕ) : Function.Exact (δ hU hV hUV n)
    (fun a : HQ n ↥(U ∩ V) => (push n (jl U V) a, push n (jr U V) a)) := by
  intro a
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := cls_surj a
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    change push n (jl U V) (cls r hr) = 0 at h1
    change push n (jr U V) (cls r hr) = 0 at h2
    rw [push_cls] at h1 h2
    obtain ⟨u, hu⟩ := (cls_eq_zero_iff _ _).1 h1
    obtain ⟨v, hv⟩ := (cls_eq_zero_iff _ _).1 h2
    have hz : IsCyc (n+1) (onChains (n+1) (incl U) u - onChains (n+1) (incl V) v) := by
      change (CQ X).d (n+1) n _ = 0
      rw [map_sub, d_onChains, d_onChains, hu, hv, onChains_jl_jr, sub_self]
    refine ⟨cls _ hz, δ_eq hU hV hUV n _ _ ?_⟩
    refine ⟨_, hz, 0, u, -v, r, hr, rfl, ?_, hu.symm, ?_, rfl⟩
    · rw [map_zero, sub_zero, onChains_neg, sub_eq_add_neg]
    · rw [map_neg, neg_neg, hv]
  · rintro ⟨a', rfl⟩
    obtain ⟨z, hz, b, u, v, w, hw, ha, hdec, hl, hr, hc⟩ := δ_rel hU hV hUV n a'
    rw [hc]
    refine Prod.ext ?_ ?_
    · change push n (jl U V) (cls w hw) = 0
      rw [push_cls]
      exact (cls_eq_zero_iff _ _).2 ⟨u, hl.symm⟩
    · change push n (jr U V) (cls w hw) = 0
      rw [push_cls]
      exact (cls_eq_zero_iff _ _).2 ⟨-v, by rw [map_neg, hr]⟩

theorem surj_zero : Function.Surjective (fun p : HQ 0 U × HQ 0 V =>
    push 0 (incl U) p.1 - push 0 (incl V) p.2) := by
  intro a
  obtain ⟨z, hz, rfl⟩ := cls_surj a
  obtain ⟨b, u, v, h⟩ := small_decomp hU hV hUV z (fun k hk => by omega)
  refine ⟨(cls u (isCyc_zero_degree u), cls (-v) (isCyc_zero_degree _)), ?_⟩
  dsimp only
  rw [push_cls, push_cls, ← cls_sub _ _ _ _ (isCyc_zero_degree _)]
  have hrs : onChains 0 (incl U) u - onChains 0 (incl V) (-v) = z - (CQ X).d 1 0 b := by
    rw [onChains_neg, sub_neg_eq_add, h]
  rw [cls_congr hrs _ (isCyc_sub hz (isCyc_boundary b)), cls_sub z _ hz (isCyc_boundary b),
    cls_boundary, sub_zero]

end TwoSets

/-! ### Simplices are connected -/

theorem exists_delta_surj (n : ℕ) :
    ∃ g : stdSimplex ℝ (Fin (n+1)) → DeltaQ n, Continuous g ∧ Function.Surjective g := by
  have hmem : ∀ x : stdSimplex ℝ (Fin (n+1)), ∑ i, Real.toNNReal (x.1 i) = 1 := by
    intro x
    apply NNReal.eq
    rw [NNReal.coe_sum, NNReal.coe_one]
    calc ∑ i, ((Real.toNNReal (x.1 i) : NNReal) : ℝ) = ∑ i, x.1 i :=
          Finset.sum_congr rfl fun i _ => Real.coe_toNNReal _ (x.2.1 i)
      _ = 1 := x.2.2
  refine ⟨fun x => ⟨fun i => Real.toNNReal (x.1 i), hmem x⟩, ?_, ?_⟩
  · apply Continuous.subtype_mk
    exact continuous_pi fun i =>
      continuous_real_toNNReal.comp ((continuous_apply i).comp continuous_subtype_val)
  · intro p
    have hp : (∑ i : Fin (n+1), ((p.1 i : NNReal) : ℝ)) = 1 := by
      rw [← NNReal.coe_sum]
      exact_mod_cast p.2
    refine ⟨⟨fun i => ((p.1 i : NNReal) : ℝ), fun i => NNReal.coe_nonneg _, hp⟩, ?_⟩
    apply Subtype.ext
    funext i
    exact Real.toNNReal_coe

instance (n : ℕ) : PreconnectedSpace (DeltaQ n) := by
  obtain ⟨g, hg, hs⟩ := exists_delta_surj n
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n+1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n+1))).isPreconnected
  refine ⟨?_⟩
  rw [← hs.range_eq]
  exact isPreconnected_range hg

instance (n : ℕ) : Nonempty (DeltaQ n) := by
  obtain ⟨g, -, -⟩ := exists_delta_surj n
  exact ⟨g ⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩

/-! ### Finite disjoint open covers -/

section Disjoint

variable {ι : Type} [Fintype ι] (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
  (hd : Pairwise (fun i j => Disjoint (V i) (V j))) (hc : (⋃ i, V i) = Set.univ)

include hd in
theorem not_mem_range_of_ne (q : ℕ) {i j : ι} (h : j ≠ i) (τ : C(DeltaQ q, V i)) :
    (incl (V i)).comp τ ∉ Set.range (fun σ : C(DeltaQ q, V j) => (incl (V j)).comp σ) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨t⟩ := (inferInstance : Nonempty (DeltaQ q))
  have e := congrArg (fun g : C(DeltaQ q, X) => g t) hσ
  change (σ t : X) = (τ t : X) at e
  exact Set.disjoint_left.1 (hd h) (σ t).2 (e ▸ (τ t).2)

theorem comp_incl_injective (S : Set X) (q : ℕ) :
    Function.Injective (fun σ : C(DeltaQ q, S) => (incl S).comp σ) := by
  intro a b hab
  ext t
  exact congrArg (fun g : C(DeltaQ q, X) => g t) hab

include hd in
theorem eq_zero_of_sum_incl (q : ℕ) (y : ∀ i, (CQ (V i)).X q)
    (h : ∑ i, onChains q (incl (V i)) (y i) = 0) (i : ι) : y i = 0 := by
  classical
  let y' : ∀ i, C(DeltaQ q, V i) →₀ ℚ := fun i => y i
  have h' : ∑ i, (Finsupp.mapDomain (fun σ : C(DeltaQ q, V i) => (incl (V i)).comp σ) (y' i) :
      C(DeltaQ q, X) →₀ ℚ) = 0 := by
    have e : ∀ i, onChains q (incl (V i)) (y i) =
        (Finsupp.mapDomain (fun σ : C(DeltaQ q, V i) => (incl (V i)).comp σ) (y' i) :
          C(DeltaQ q, X) →₀ ℚ) := fun i => onChains_eq q _ _
    rw [Finset.sum_congr rfl (fun i _ => e i)] at h
    exact h
  change y' i = 0
  ext τ
  have e := DFunLike.congr_fun h' ((incl (V i)).comp τ)
  rw [Finsupp.finset_sum_apply, Finsupp.zero_apply, Finset.sum_eq_single i] at e
  · rw [Finsupp.mapDomain_apply (comp_incl_injective (V i) q)] at e
    rw [Finsupp.zero_apply]
    exact e
  · intro j _ hj
    exact Finsupp.mapDomain_notin_range _ _ (not_mem_range_of_ne V hd q hj τ)
  · intro hi
    exact absurd (Finset.mem_univ i) hi

include hV hd hc in
theorem exists_sum_incl (q : ℕ) (z : (CQ X).X q) :
    ∃ y : ∀ i, (CQ (V i)).X q, z = ∑ i, onChains q (incl (V i)) (y i) := by
  classical
  let z' : C(DeltaQ q, X) →₀ ℚ := z
  let y : ∀ i, C(DeltaQ q, V i) →₀ ℚ := fun i =>
    Finsupp.comapDomain (fun σ : C(DeltaQ q, V i) => (incl (V i)).comp σ) z'
      (comp_incl_injective (V i) q).injOn
  refine ⟨y, ?_⟩
  have e : ∀ i, onChains q (incl (V i)) (y i) =
      (Finsupp.mapDomain (fun σ : C(DeltaQ q, V i) => (incl (V i)).comp σ) (y i) :
        C(DeltaQ q, X) →₀ ℚ) := fun i => onChains_eq q _ _
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  change z' = ∑ i, (Finsupp.mapDomain (fun σ : C(DeltaQ q, V i) => (incl (V i)).comp σ) (y i) :
    C(DeltaQ q, X) →₀ ℚ)
  ext σ
  rw [Finsupp.finset_sum_apply]
  obtain ⟨t⟩ := (inferInstance : Nonempty (DeltaQ q))
  have ht : σ t ∈ ⋃ i, V i := by rw [hc]; trivial
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
  have hcl : IsClosed (V i) := by
    have e2 : (V i)ᶜ = ⋃ j ∈ ({i}ᶜ : Set ι), V j := by
      ext x
      constructor
      · intro hx
        have : x ∈ ⋃ i, V i := by rw [hc]; trivial
        obtain ⟨j, hj⟩ := Set.mem_iUnion.1 this
        exact Set.mem_iUnion₂.2 ⟨j, fun h => hx (h ▸ hj), hj⟩
      · intro hx hxi
        obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
        exact Set.disjoint_left.1 (hd (i := j) (j := i) hj) hxj hxi
    rw [← isOpen_compl_iff, e2]
    exact isOpen_biUnion fun j _ => hV j
  have huniv : σ ⁻¹' V i = Set.univ :=
    IsClopen.eq_univ ⟨hcl.preimage σ.continuous, (hV i).preimage σ.continuous⟩ ⟨t, hi⟩
  have hmem : ∀ u, σ u ∈ V i := fun u => by
    have : u ∈ σ ⁻¹' V i := by rw [huniv]; trivial
    exact this
  let τ : C(DeltaQ q, V i) := ⟨fun u => ⟨σ u, hmem u⟩, σ.continuous.subtype_mk _⟩
  have hτ : σ = (incl (V i)).comp τ := by
    ext u
    rfl
  rw [Finset.sum_eq_single i]
  · conv_rhs => rw [hτ]
    rw [Finsupp.mapDomain_apply (comp_incl_injective (V i) q)]
    change z' σ = z' ((incl (V i)).comp τ)
    rw [← hτ]
  · intro j _ hj
    rw [hτ]
    exact Finsupp.mapDomain_notin_range _ _ (not_mem_range_of_ne V hd q hj τ)
  · intro h
    exact absurd (Finset.mem_univ i) h

end Disjoint

theorem cls_sum {ι : Type} (s : Finset ι) {n : ℕ} (z : ι → (CQ X).X n) (hz : ∀ i, IsCyc n (z i))
    (h : IsCyc n (∑ i ∈ s, z i)) : cls (∑ i ∈ s, z i) h = ∑ i ∈ s, cls (z i) (hz i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine (cls_congr Finset.sum_empty h (isCyc_zero n)).trans ?_
    rw [cls_zero, Finset.sum_empty]
  | insert ha ih =>
    rename_i a s
    have hs : IsCyc n (∑ i ∈ s, z i) := by
      unfold IsCyc
      rw [map_sum]
      exact Finset.sum_eq_zero fun i _ => hz i
    refine (cls_congr (Finset.sum_insert ha) h (isCyc_add (hz a) hs)).trans ?_
    rw [cls_add _ _ (hz a) hs, ih hs, Finset.sum_insert ha]

theorem disjoint_bijective {ι : Type} [Fintype ι] (V : ι → Set X) (hV : ∀ i, IsOpen (V i))
    (hd : Pairwise (fun i j => Disjoint (V i) (V j))) (hc : (⋃ i, V i) = Set.univ) (n : ℕ) :
    Function.Bijective (fun a : ∀ i, HQ n (V i) => ∑ i, push n (incl (V i)) (a i)) := by
  constructor
  · intro a a' h
    have key : ∀ a : ∀ i, HQ n (V i), ∑ i, push n (incl (V i)) (a i) = 0 → a = 0 := by
      intro a ha
      choose z hz hza using fun i => cls_surj (a i)
      have hcyc : ∀ i, IsCyc n (onChains n (incl (V i)) (z i)) := fun i => isCyc_map _ (hz i)
      have hs : IsCyc n (∑ i, onChains n (incl (V i)) (z i)) := by
        unfold IsCyc
        rw [map_sum]
        exact Finset.sum_eq_zero fun i _ => hcyc i
      have h0 : cls _ hs = 0 := by
        rw [cls_sum _ _ hcyc, ← ha]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hza, push_cls]
      obtain ⟨c, hc'⟩ := (cls_eq_zero_iff _ _).1 h0
      obtain ⟨y, hy⟩ := exists_sum_incl V hV hd hc (n+1) c
      have h1 : ∑ i, onChains n (incl (V i)) (z i - (CQ (V i)).d (n+1) n (y i)) = 0 := by
        have e : (CQ X).d (n+1) n c =
            ∑ i, onChains n (incl (V i)) ((CQ (V i)).d (n+1) n (y i)) := by
          rw [hy, map_sum]
          exact Finset.sum_congr rfl fun i _ => d_onChains _ _ _ _
        rw [Finset.sum_congr rfl (fun i _ => onChains_sub n (incl (V i)) (z i) _),
          Finset.sum_sub_distrib, ← e, hc', sub_self]
      funext i
      have h2 := sub_eq_zero.1 (eq_zero_of_sum_incl V hd n _ h1 i)
      rw [hza, Pi.zero_apply]
      exact (cls_eq_zero_iff _ _).2 ⟨y i, h2.symm⟩
    have hsub : ∑ i, push n (incl (V i)) ((a - a') i) = 0 := by
      have e : ∀ i, push n (incl (V i)) ((a - a') i) =
          push n (incl (V i)) (a i) - push n (incl (V i)) (a' i) := fun i =>
        map_sub ((rationalH n).map (X := TopCat.of (V i)) (Y := TopCat.of X) (incl (V i))).hom _ _
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib]
      exact sub_eq_zero.2 h
    exact sub_eq_zero.1 (key _ hsub)
  · intro a
    obtain ⟨z, hz, rfl⟩ := cls_surj a
    obtain ⟨y, hy⟩ := exists_sum_incl V hV hd hc n z
    have hyc : ∀ i, IsCyc n (y i) := by
      intro i
      refine eq_zero_of_sum_incl V hd (n - 1) (fun i => (CQ (V i)).d n (n - 1) (y i)) ?_ i
      have e : (CQ X).d n (n - 1) z = 0 := hz
      rw [hy, map_sum] at e
      rw [← e]
      exact Finset.sum_congr rfl fun i _ => (d_onChains _ _ _ _).symm
    have hcyc : ∀ i, IsCyc n (onChains n (incl (V i)) (y i)) := fun i => isCyc_map _ (hyc i)
    have hs : IsCyc n (∑ i, onChains n (incl (V i)) (y i)) := hy ▸ hz
    refine ⟨fun i => cls (y i) (hyc i), ?_⟩
    dsimp only
    rw [cls_congr hy hz hs, cls_sum _ _ hcyc]
    exact Finset.sum_congr rfl fun i _ => push_cls _ _ _

/-! ### `H₀` of a path connected space -/

theorem coord_faceMap (j : Fin 2) (u : DeltaQ 0) :
    ((faceMap 0 j u).1 (1 : Fin 2) : NNReal) = if j = 0 then 1 else 0 := by
  have hu : (∑ i : Fin 1, (u.1 i : NNReal)) = 1 := u.2
  have h1 : ((faceMap 0 j u).1 (1 : Fin 2) : NNReal) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 1 => Fin.succAbove j k = 1), (u.1 k : NNReal) := by
    change (SimplexCategory.toTopMap (SimplexCategory.δ j) u).1 (1 : Fin 2) = _
    unfold SimplexCategory.toTopMap
    dsimp only
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [h1]
  rw [Fin.sum_univ_one] at hu
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · have h2 : Finset.univ.filter (fun k : Fin 1 => Fin.succAbove (0 : Fin 2) k = 1) = {0} := by
      decide
    rw [h2, Finset.sum_singleton, if_pos rfl]
    exact hu
  · have h2 : Finset.univ.filter (fun k : Fin 1 => Fin.succAbove (1 : Fin 2) k = 1) = ∅ := by
      decide
    rw [h2, Finset.sum_empty, if_neg (by decide)]

theorem pathConnected_H0 [PathConnectedSpace X] :
    FiniteDimensional ℚ (HQ 0 X) ∧ Module.finrank ℚ (HQ 0 X) = 1 := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  let c₀ : C(DeltaQ 0, X) := ContinuousMap.const _ x₀
  let s₀ : (CQ X).X 0 := Finsupp.single c₀ (1 : ℚ)
  have hs₀ : IsCyc 0 s₀ := isCyc_zero_degree _
  let e : ℚ →ₗ[ℚ] HQ 0 X := LinearMap.toSpanSingleton ℚ (HQ 0 X) (cls s₀ hs₀)
  let ε : (C(DeltaQ 0, X) →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ (fun _ => (1 : ℚ))
  have hεs : ∀ (σ : C(DeltaQ 0, X)) (a : ℚ), ε (Finsupp.single σ a) = a := by
    intro σ a
    simp [ε, Finsupp.linearCombination_single]
  have hd1 : ∀ (τ : C(DeltaQ 1, X)) (a : ℚ), (CQ X).d 1 0 (Finsupp.single τ a) =
      (Finsupp.single (τ.comp (faceMap 0 0)) a - Finsupp.single (τ.comp (faceMap 0 1)) a :
        C(DeltaQ 0, X) →₀ ℚ) := by
    intro τ a
    rw [VFC.d_single, Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      sub_eq_add_neg]
  have hεd : ∀ b : (CQ X).X 1, ε ((CQ X).d 1 0 b) = 0 := by
    change ∀ b : C(DeltaQ 1, X) →₀ ℚ, ε ((CQ X).d 1 0 b) = 0
    intro b
    induction b using Finsupp.induction with
    | h0 =>
      have h : (CQ X).d 1 0 (0 : C(DeltaQ 1, X) →₀ ℚ) = 0 := map_zero ((CQ X).d 1 0).hom
      rw [h]
      exact map_zero ε
    | ha τ a g _ _ ih =>
      have h : (CQ X).d 1 0 (Finsupp.single τ a + g) =
          ((CQ X).d 1 0 (Finsupp.single τ a) : C(DeltaQ 0, X) →₀ ℚ) +
            ((CQ X).d 1 0 g : C(DeltaQ 0, X) →₀ ℚ) := map_add ((CQ X).d 1 0).hom _ _
      rw [h, map_add, ih, hd1, map_sub, hεs, hεs, sub_self, add_zero]
  have hbdry : ∀ z : (CQ X).X 0, ∃ b : (CQ X).X 1,
      (CQ X).d 1 0 b = z - (ε z) • s₀ := by
    change ∀ z : C(DeltaQ 0, X) →₀ ℚ, ∃ b : (CQ X).X 1,
      (CQ X).d 1 0 b = (z - (ε z) • (Finsupp.single c₀ (1 : ℚ)) : C(DeltaQ 0, X) →₀ ℚ)
    intro z
    induction z using Finsupp.induction with
    | h0 =>
      refine ⟨0, ?_⟩
      rw [map_zero]
      simp
    | ha σ a g _ _ ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨t₀⟩ := (inferInstance : Nonempty (DeltaQ 0))
      have hσ : ∀ t : DeltaQ 0, σ t = σ t₀ := by
        intro t
        have : Subsingleton (DeltaQ 0) := by
          refine ⟨fun a b => Subtype.ext ?_⟩
          have ha : ∑ i : Fin 1, (a.1 i : NNReal) = 1 := a.2
          have hb : ∑ i : Fin 1, (b.1 i : NNReal) = 1 := b.2
          rw [Fin.sum_univ_one] at ha hb
          have key : ∀ i : Fin 1, (a.1 : Fin 1 → NNReal) i = (b.1 : Fin 1 → NNReal) i := by
            intro i
            rw [Subsingleton.elim i 0, ha, hb]
          exact funext key
        rw [Subsingleton.elim t t₀]
      let γ := PathConnectedSpace.somePath x₀ (σ t₀)
      have hIcc : ∀ u : DeltaQ 1, ((u.1 (1 : Fin 2) : NNReal) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
        intro u
        refine ⟨NNReal.coe_nonneg _, ?_⟩
        have hsum : ∑ i : Fin 2, (u.1 i : NNReal) = 1 := u.2
        have hle : (u.1 (1 : Fin 2) : NNReal) ≤ 1 := by
          rw [← hsum]
          exact Finset.single_le_sum (f := fun i : Fin 2 => (u.1 i : NNReal))
            (fun _ _ => zero_le _) (Finset.mem_univ _)
        exact_mod_cast hle
      let τ : C(DeltaQ 1, X) :=
        ⟨fun u => γ ⟨((u.1 (1 : Fin 2) : NNReal) : ℝ), hIcc u⟩,
          γ.continuous.comp (Continuous.subtype_mk
            (NNReal.continuous_coe.comp
              ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)) _)⟩
      have h0 : τ.comp (faceMap 0 0) = σ := by
        ext u
        rw [hσ u]
        change γ ⟨(((faceMap 0 0 u).1 (1 : Fin 2) : NNReal) : ℝ), _⟩ = _
        have hc : (⟨(((faceMap 0 0 u).1 (1 : Fin 2) : NNReal) : ℝ), hIcc _⟩ : unitInterval) = 1 := by
          apply Subtype.ext
          change (((faceMap 0 0 u).1 (1 : Fin 2) : NNReal) : ℝ) = 1
          rw [coord_faceMap, if_pos rfl, NNReal.coe_one]
        rw [hc]
        exact γ.target
      have h1 : τ.comp (faceMap 0 1) = c₀ := by
        ext u
        change γ ⟨(((faceMap 0 1 u).1 (1 : Fin 2) : NNReal) : ℝ), _⟩ = x₀
        have hc : (⟨(((faceMap 0 1 u).1 (1 : Fin 2) : NNReal) : ℝ), hIcc _⟩ : unitInterval) = 0 := by
          apply Subtype.ext
          change (((faceMap 0 1 u).1 (1 : Fin 2) : NNReal) : ℝ) = 0
          rw [coord_faceMap, if_neg (by decide), NNReal.coe_zero]
        rw [hc]
        exact γ.source
      refine ⟨(Finsupp.single τ a : C(DeltaQ 1, X) →₀ ℚ) + (show C(DeltaQ 1, X) →₀ ℚ from b), ?_⟩
      have h : (CQ X).d 1 0 ((Finsupp.single τ a : C(DeltaQ 1, X) →₀ ℚ) +
            (show C(DeltaQ 1, X) →₀ ℚ from b)) =
          ((CQ X).d 1 0 (Finsupp.single τ a) : C(DeltaQ 0, X) →₀ ℚ) +
            ((CQ X).d 1 0 b : C(DeltaQ 0, X) →₀ ℚ) := map_add ((CQ X).d 1 0).hom _ _
      rw [h, hb, hd1, h0, h1, map_add, hεs]
      have hsm : (Finsupp.single c₀ a : C(DeltaQ 0, X) →₀ ℚ) = a • Finsupp.single c₀ (1 : ℚ) := by
        rw [Finsupp.smul_single_one]
      rw [hsm, add_smul]
      abel
  have hsurj : Function.Surjective e := by
    intro h
    obtain ⟨z, hz, rfl⟩ := cls_surj h
    refine ⟨ε z, ?_⟩
    obtain ⟨b, hb⟩ := hbdry z
    have h0 : cls (z - (ε z) • s₀) (isCyc_zero_degree _) = 0 :=
      (cls_eq_zero_iff _ _).2 ⟨b, hb⟩
    rw [cls_sub z _ hz (isCyc_smul _ hs₀), cls_smul _ _ hs₀, sub_eq_zero] at h0
    exact h0.symm
  have hinj : Function.Injective e := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    have h0 : cls (t • s₀) (isCyc_smul t hs₀) = 0 := by
      rw [cls_smul t s₀ hs₀]
      exact ht
    obtain ⟨b, hb⟩ := (cls_eq_zero_iff _ _).1 h0
    have h1 := hεd b
    rw [hb] at h1
    have h2 : ε (t • (Finsupp.single c₀ (1 : ℚ))) = t := by
      rw [map_smul, hεs, smul_eq_mul, mul_one]
    exact h2.symm.trans h1
  let E : ℚ ≃ₗ[ℚ] HQ 0 X := LinearEquiv.ofBijective e ⟨hinj, hsurj⟩
  exact ⟨LinearEquiv.finiteDimensional E, by rw [← E.finrank_eq, Module.finrank_self]⟩

/-! ### The assembled statement -/

theorem mayerVietoris :
  (∀ (X : Type) [TopologicalSpace X] (U V : Set X), IsOpen U → IsOpen V → U ∪ V = Set.univ →
    ∃ δ : ∀ n : ℕ, VFC.HQ (n+1) X →ₗ[ℚ] VFC.HQ n ↥(U ∩ V),
      (∀ n : ℕ, Function.Exact
        (fun a : VFC.HQ n ↥(U ∩ V) =>
          (VFC.push n (⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ : C(↥(U ∩ V), U)) a,
           VFC.push n (⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ : C(↥(U ∩ V), V)) a))
        (fun p : VFC.HQ n U × VFC.HQ n V =>
          VFC.push n (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) p.1 - VFC.push n (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) p.2)) ∧
      (∀ n : ℕ, Function.Exact
        (fun p : VFC.HQ (n+1) U × VFC.HQ (n+1) V =>
          VFC.push (n+1) (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) p.1 - VFC.push (n+1) (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) p.2)
        (δ n)) ∧
      (∀ n : ℕ, Function.Exact (δ n)
        (fun a : VFC.HQ n ↥(U ∩ V) =>
          (VFC.push n (⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ : C(↥(U ∩ V), U)) a,
           VFC.push n (⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ : C(↥(U ∩ V), V)) a))) ∧
      Function.Surjective (fun p : VFC.HQ 0 U × VFC.HQ 0 V =>
        VFC.push 0 (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) p.1 - VFC.push 0 (⟨Subtype.val, continuous_subtype_val⟩ : C(V, X)) p.2)) ∧
  (∀ (X : Type) [TopologicalSpace X] (ι : Type) [Fintype ι] (V : ι → Set X),
    (∀ i, IsOpen (V i)) → Pairwise (fun i j => Disjoint (V i) (V j)) → (⋃ i, V i) = Set.univ →
    ∀ n : ℕ, Function.Bijective (fun a : ∀ i, VFC.HQ n (V i) =>
      ∑ i, VFC.push n (⟨Subtype.val, continuous_subtype_val⟩ : C(V i, X)) (a i))) ∧
  (∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X],
    FiniteDimensional ℚ (VFC.HQ 0 X) ∧ Module.finrank ℚ (VFC.HQ 0 X) = 1) := by
  refine ⟨fun X _ U V hU hV hUV => ?_, fun X _ ι _ V hV hd hc n => ?_, fun X _ _ => ?_⟩
  · exact ⟨fun n => δ hU hV hUV n, fun n => exact_alpha_beta hU hV hUV n,
      fun n => exact_beta_δ hU hV hUV n, fun n => exact_δ_alpha hU hV hUV n,
      surj_zero hU hV hUV⟩
  · exact disjoint_bijective V hV hd hc n
  · exact pathConnected_H0

end ImplicitAtlas.Impl.Homology.MayerVietoris

end
