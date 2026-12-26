import Mathlib
import ImplicitAtlas.Specs.Full.VA.OrientedComparison
import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic

/-!
# The degree zero stalk at an interior point of the diagonal chart

Pardon, Lemma 4.3.2 with `I = J`, at a point `x ∈ V_I` off the boundary.  The diagonal slice
`X_I^reg × E_{A∖I}` meets the support over `x` in a single finite `Γ_I`-orbit of points `(y, 0)`.
The local homology at a finite set is the product of the local homologies at its points; the
invariant twisted classes are therefore determined by their value at one point of the orbit, and
the equivariance of the orientation identification `e` glues these values to the fibre of `o_X`.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint

open ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.PartialPurity
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision (lift_cycle homologyπ_eq_zero supp_le_of_single
  single_mem_supp push_mem_supp supp_le_range supp_reflect proj_surjective proj_eq_zero proj_d
  incl pointExcision point_zero)

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Homology classes through cycles -/

section Classes

variable {R : Type} [CommRing R] (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ)

/-- The class of a cycle given by its underlying chain. -/
def cls (c : K.X n) (hc : K.d n ((ComplexShape.down ℕ).next n) c = 0) : K.homology n :=
  K.homologyπ n (lift_cycle K n c hc).choose

theorem iCycles_lift (c : K.X n) (hc : K.d n ((ComplexShape.down ℕ).next n) c = 0) :
    K.iCycles n (lift_cycle K n c hc).choose = c := (lift_cycle K n c hc).choose_spec

theorem iCycles_inj : Function.Injective (K.iCycles n) :=
  (ModuleCat.mono_iff_injective _).mp inferInstance

theorem cls_congr {c c' : K.X n} (hc : K.d n ((ComplexShape.down ℕ).next n) c = 0)
    (hc' : K.d n ((ComplexShape.down ℕ).next n) c' = 0) (e : c = c') :
    cls K n c hc = cls K n c' hc' := by
  subst e; rfl

theorem cls_surj (h : K.homology n) : ∃ c hc, h = cls K n c hc := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (K.homologyπ n)) h
  have dz : K.d n ((ComplexShape.down ℕ).next n) (K.iCycles n z) = 0 :=
    congrArg (fun g : K.cycles n ⟶ K.X _ => g z) (K.iCycles_d n _)
  refine ⟨K.iCycles n z, dz, ?_⟩
  unfold cls
  exact congrArg _ (iCycles_inj K n (iCycles_lift K n _ dz).symm)

theorem cls_eq_zero (c : K.X n) (hc : K.d n ((ComplexShape.down ℕ).next n) c = 0) :
    cls K n c hc = 0 ↔ ∃ b : K.X (n+1), K.d (n+1) n b = c := by
  unfold cls
  rw [homologyπ_eq_zero, iCycles_lift K n c hc]

variable {L : ChainComplex (ModuleCat.{0} R) ℕ}

theorem map_cycle (f : K ⟶ L) (c : K.X n) (hc : K.d n ((ComplexShape.down ℕ).next n) c = 0) :
    L.d n ((ComplexShape.down ℕ).next n) (f.f n c) = 0 := by
  have := congrArg (fun g : K.X n ⟶ L.X _ => g c) (f.comm n ((ComplexShape.down ℕ).next n))
  change L.d n _ (f.f n c) = f.f _ (K.d n _ c) at this
  rw [this, hc, map_zero]

theorem map_cls (f : K ⟶ L) (c : K.X n) (hc : K.d n ((ComplexShape.down ℕ).next n) c = 0)
    (hc' : L.d n ((ComplexShape.down ℕ).next n) (f.f n c) = 0) :
    HomologicalComplex.homologyMap f n (cls K n c hc) = cls L n (f.f n c) hc' := by
  unfold cls
  have nat (z : K.cycles n) : HomologicalComplex.homologyMap f n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap f n z) :=
    congrArg (fun g : K.cycles n ⟶ L.homology n => g z)
      (HomologicalComplex.homologyπ_naturality f n)
  have iN (z : K.cycles n) : L.iCycles n (HomologicalComplex.cyclesMap f n z) =
      f.f n (K.iCycles n z) :=
    congrArg (fun g : K.cycles n ⟶ L.X n => g z) (HomologicalComplex.cyclesMap_i f n)
  rw [nat]
  refine congrArg _ (iCycles_inj L n ?_)
  rw [iN, iCycles_lift K n c hc, iCycles_lift L n (f.f n c) hc']

/-- A linear combination of chain maps acts on homology by the same combination. -/
theorem hmap_comb {α : Type} (s : Finset α) (a : α → R) (f : α → (K ⟶ L)) (F : K ⟶ L)
    (hF : ∀ z : K.X n, F.f n z = ∑ i ∈ s, a i • (f i).f n z) (h : K.homology n) :
    HomologicalComplex.homologyMap F n h =
      ∑ i ∈ s, a i • HomologicalComplex.homologyMap (f i) n h := by
  obtain ⟨c, hc, rfl⟩ := cls_surj K n h
  rw [map_cls K n F c hc (map_cycle K n F c hc)]
  rw [Finset.sum_congr rfl fun i _ => by
    rw [map_cls K n (f i) c hc (map_cycle K n (f i) c hc)]]
  unfold cls
  have e : (lift_cycle L n (F.f n c) (map_cycle K n F c hc)).choose =
      ∑ i ∈ s, a i • (lift_cycle L n ((f i).f n c) (map_cycle K n (f i) c hc)).choose := by
    apply iCycles_inj L n
    rw [iCycles_lift L n (F.f n c) (map_cycle K n F c hc), map_sum, hF]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, iCycles_lift L n ((f i).f n c) (map_cycle K n (f i) c hc)]
  rw [e, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]

end Classes

/-! ## Local homology at a finite set -/

section Decomp

variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M]

abbrev csupp (A : Set M) (n : ℕ) : Submodule R (singularChain R M n) :=
  ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R A n

theorem csupp_mono {A B : Set M} (h : A ⊆ B) (n : ℕ) : csupp R A n ≤ csupp R B n :=
  Finsupp.supported_mono fun _ hσ => Set.Subset.trans hσ h

theorem push_csupp {U : Set M} (B : Set ↥U) (T : Set M) (h : ∀ y ∈ B, (y : M) ∈ T) (m : ℕ)
    (a : singularChain R ↥U m) (ha : a ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R B m) :
    push R m (incl U) a ∈ csupp R T m := by
  have key : ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R B m ≤
      (csupp R T m).comap (push R m (incl U)) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    show push R m (incl U) (single R σ 1) ∈ csupp R T m
    rw [push_single]
    refine single_mem_supp R ?_ 1
    rintro y ⟨t, rfl⟩
    exact h _ (hσ ⟨t, rfl⟩)
  exact key ha

/-- Chains with disjoint supports cannot cancel. -/
theorem csupp_split (T : Set M) {κ : Type} [Fintype κ] (V : κ → Set M)
    (hV : ∀ j k, j ≠ k → Disjoint (V j) (V k)) (n : ℕ) (a : κ → singularChain R M n)
    (ha : ∀ k, a k ∈ csupp R (V k) n) (hT : ∑ k, a k ∈ csupp R T n) (k : κ) :
    a k ∈ csupp R T n := by
  classical
  let b : κ → (C(Pt n, M) →₀ R) := fun j => a j
  have hr : ∀ j, ∀ σ ∈ (b j).support, Set.range σ ⊆ V j := fun j σ hσ =>
    (Finsupp.mem_supported R _).1 (ha j) (Finset.mem_coe.2 hσ)
  have hT' : (∑ j, b j) ∈ Finsupp.supported R R {σ : C(Pt n, M) | Set.range σ ⊆ T} := hT
  show b k ∈ Finsupp.supported R R {σ : C(Pt n, M) | Set.range σ ⊆ T}
  refine (Finsupp.mem_supported R _).2 fun σ hσ => ?_
  have hσ' := Finset.mem_coe.1 hσ
  have key : (∑ j, b j) σ = b k σ := by
    rw [Finsupp.finset_sum_apply]
    refine Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ k)).elim)
    refine Finsupp.not_mem_support_iff.1 fun h => ?_
    obtain ⟨t⟩ := ptNonempty n
    exact Set.disjoint_left.1 (hV j k hj) (hr j σ h ⟨t, rfl⟩) (hr k σ hσ' ⟨t, rfl⟩)
  refine (Finsupp.mem_supported R _).1 hT' (Finset.mem_coe.2 (Finsupp.mem_support_iff.2 ?_))
  rw [key]
  exact Finsupp.mem_support_iff.1 hσ'

theorem toPoint_proj (S : Set M) (p : M) (hp : p ∈ S) (m : ℕ) (c : singularChain R M m) :
    (VA.toPoint (R := R) S p hp).f m ((singularPairProj R Sᶜ).f m c) =
      (singularPairProj R ({p}ᶜ : Set M)).f m c := by
  unfold VA.toPoint
  rw [pairMap_proj_apply, ImplicitAtlas.Full.VA.PartialPurity.push_id]

/-- The local homology at a finite set of points is the product of the local homologies. -/
theorem finite_decomp [T2Space M] {κ : Type} [Finite κ] (pt : κ → M) (hpt : Function.Injective pt)
    (S : Set M) (hS : S = Set.range pt) (hm : ∀ k, pt k ∈ S) (n : ℕ) :
    Function.Bijective (fun (h : (singularPair R Sᶜ).homology n) (k : κ) =>
      HomologicalComplex.homologyMap (VA.toPoint (R := R) S (pt k) (hm k)) n h) := by
  classical
  have := Fintype.ofFinite κ
  have hfin : (Set.range pt).Finite := Set.finite_range pt
  have hSfin : S.Finite := hS ▸ hfin
  obtain ⟨U, hU, hd⟩ := hfin.t2_separation
  let V : κ → Set M := fun k => U (pt k)
  have hVo : ∀ k, IsOpen (V k) := fun k => (hU _).2
  have hVm : ∀ k, pt k ∈ V k := fun k => (hU _).1
  have hVd : ∀ j k, j ≠ k → Disjoint (V j) (V k) := fun j k hjk =>
    hd (Set.mem_range_self j) (Set.mem_range_self k) (fun h => hjk (hpt h))
  have hVS : ∀ k, ∀ y ∈ V k, y ≠ pt k → y ∈ Sᶜ := by
    intro k y hy hne hyS
    rw [hS] at hyS
    obtain ⟨j, rfl⟩ := hyS
    by_cases hjk : j = k
    · exact hne (by rw [hjk])
    · exact Set.disjoint_left.1 (hVd j k hjk) (hVm j) hy
  have hVother : ∀ j k, j ≠ k → ∀ (m : ℕ) (a : singularChain R ↥(V j) m),
      push R m (incl (V j)) a ∈ csupp R ({pt k}ᶜ : Set M) m := by
    intro j k hjk m a
    refine csupp_mono R (A := V j) ?_ m (push_mem_supp R (V j) m a)
    intro y hy h
    have e : y = pt k := h
    exact Set.disjoint_left.1 (hVd j k hjk) hy (e ▸ hVm k)
  let z : ∀ k, ↥(V k) := fun k => ⟨pt k, hVm k⟩
  have hz : ∀ k, (Subtype.val ⁻¹' Sᶜ : Set (V k)) ⊆ ({z k}ᶜ : Set (V k)) := by
    intro k y hy h
    have e : y = z k := h
    exact hy (by rw [e]; exact hm k)
  have hz' : ∀ k, ∀ y ∈ ({z k}ᶜ : Set (V k)), (y : M) ∈ Sᶜ := fun k y hy =>
    hVS k y y.2 (fun h => hy (Subtype.ext h))
  have hexc : ∀ k, Function.Bijective (pointInclusion R (V k) (pt k) (hVm k) n) :=
    fun k => pointExcision R M (V k) (hVo k) (pt k) (hVm k) n
  have incl_cls : ∀ (k : κ) (e : singularChain R ↥(V k) n)
      (hc : (singularPair R ({z k}ᶜ : Set (V k))).d n ((ComplexShape.down ℕ).next n)
        ((singularPairProj R _).f n e) = 0)
      (hc' : (singularPair R ({pt k}ᶜ : Set M)).d n ((ComplexShape.down ℕ).next n)
        ((singularPairProj R _).f n (push R n (incl (V k)) e)) = 0),
      pointInclusion R (V k) (pt k) (hVm k) n (cls _ n _ hc) = cls _ n _ hc' := by
    intro k e hc hc'
    have hf : Set.MapsTo (incl (V k)) ({z k}ᶜ : Set (V k)) ({pt k}ᶜ : Set M) :=
      fun _ h he => h (Subtype.ext he)
    have e1 : (pairMap R ({z k}ᶜ : Set (V k)) ({pt k}ᶜ : Set M) (incl (V k)) hf).f n
        ((singularPairProj R _).f n e) =
        (singularPairProj R _).f n (push R n (incl (V k)) e) :=
      pairMap_proj_apply R _ _ (incl (V k)) hf n e
    show HomologicalComplex.homologyMap
      (pairMap R ({z k}ᶜ : Set (V k)) ({pt k}ᶜ : Set M) (incl (V k)) hf) n (cls _ n _ hc) = _
    rw [map_cls _ n _ _ hc (map_cycle _ n _ _ hc)]
    exact cls_congr _ n _ _ e1
  constructor
  · intro h h' hh
    rw [← sub_eq_zero]
    have h0 : ∀ k, HomologicalComplex.homologyMap (VA.toPoint (R := R) S (pt k) (hm k)) n
        (h - h') = 0 := fun k => by
      rw [map_sub, sub_eq_zero]; exact congrFun hh k
    generalize h - h' = g at h0 ⊢
    obtain ⟨c', hc', rfl⟩ := cls_surj _ n g
    obtain ⟨c, rfl⟩ := proj_surjective R _ n c'
    let W : Option κ → Set M := fun o => o.elim Sᶜ V
    have hWo : ∀ o, IsOpen (W o) := by
      rintro (_|k)
      · exact hSfin.isClosed.isOpen_compl
      · exact hVo k
    have hWc : ∀ y : M, ∃ o, y ∈ W o := by
      intro y
      by_cases hy : y ∈ S
      · rw [hS] at hy
        obtain ⟨k, rfl⟩ := hy
        exact ⟨some k, hVm k⟩
      · exact ⟨none, hy⟩
    have hbdS : ∀ (m : ℕ) (c : singularChain R M (m+1)),
        (singularPair R Sᶜ).d (m+1) ((ComplexShape.down ℕ).next (m+1))
          ((singularPairProj R Sᶜ).f (m+1) c) = 0 → bd R m c ∈ csupp R Sᶜ m := by
      intro m c hc
      rw [ChainComplex.next_nat_succ, proj_d, proj_eq_zero] at hc
      exact hc
    have hsm : ∃ s ∈ Sm R W n, ∃ b : singularChain R M (n+1), c = s + bd R n b := by
      cases n with
      | zero =>
        refine ⟨c, ?_, 0, by rw [map_zero, add_zero]⟩
        refine chain_induction R 0 (P := fun c => c ∈ Sm R W 0) (zero_mem _)
          (fun _ _ hx hy => add_mem hx hy) (fun σ a => ?_) c
        rw [single_eq_smul]
        unfold Sm
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        obtain ⟨t0⟩ := ptNonempty 0
        obtain ⟨o, ho⟩ := hWc (σ t0)
        refine ⟨σ, ⟨o, ?_⟩, rfl⟩
        rintro x ⟨t, rfl⟩
        rw [point_zero t t0]
        exact ho
      | succ m =>
        have h1 : bd R m c ∈ Sm R W m :=
          supp_le_of_single R _ (fun σ hσ => by
            unfold Sm
            exact Submodule.subset_span ⟨σ, ⟨none, hσ⟩, rfl⟩) (hbdS m c hc')
        obtain ⟨s, hs, b, hb⟩ := smallSimplices_boundary R M (Option κ) W hWo hWc m c h1
        exact ⟨s, hs, b, hb⟩
    obtain ⟨s, hs, b, hsb⟩ := hsm
    have hle : Sm R W n ≤ (⨆ k, csupp R (V k) n) ⊔ csupp R Sᶜ n := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨σ, ⟨o, ho⟩, rfl⟩
      cases o with
      | none => exact Submodule.mem_sup_right (single_mem_supp R ho 1)
      | some k =>
        exact Submodule.mem_sup_left (Submodule.mem_iSup_of_mem k (single_mem_supp R ho 1))
    obtain ⟨s', hs', t, ht, hst⟩ := Submodule.mem_sup.mp (hle hs)
    obtain ⟨f, hf, hfs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hs'
    have hsum : ∑ k, f k = s' := by
      rw [← hfs, Finsupp.sum_fintype]
      intro; rfl
    have he : ∀ k, ∃ e : singularChain R (V k) n, push R n (incl (V k)) e = f k :=
      fun k => supp_le_range R (V k) n (hf k)
    choose e he using he
    have hc_eq : c = (∑ k, push R n (incl (V k)) (e k)) + t + bd R n b := by
      rw [Finset.sum_congr rfl fun k _ => he k, hsum, hst]
      exact hsb
    have hcyc : ∀ k, (singularPair R ({z k}ᶜ : Set (V k))).d n ((ComplexShape.down ℕ).next n)
        ((singularPairProj R _).f n (e k)) = 0 := by
      intro k
      cases n with
      | zero =>
        rw [(singularPair R ({z k}ᶜ : Set (V k))).shape 0 ((ComplexShape.down ℕ).next 0)
          (by simp)]
        rfl
      | succ m =>
        rw [ChainComplex.next_nat_succ, proj_d, proj_eq_zero]
        have hsumT : ∑ j, bd R m (push R (m+1) (incl (V j)) (e j)) ∈ csupp R Sᶜ m := by
          have e2 : ∑ j, bd R m (push R (m+1) (incl (V j)) (e j)) = bd R m c - bd R m t := by
            rw [← map_sum, hc_eq, map_add, map_add, bd_bd, add_zero, add_sub_cancel_right]
          rw [e2]
          exact sub_mem (hbdS m c hc')
            (ImplicitAtlas.Full.HA.Impl.LocalExcision.bd_mem_supp R ht)
        have h1 : bd R m (push R (m+1) (incl (V k)) (e k)) ∈ csupp R Sᶜ m :=
          csupp_split R Sᶜ V hVd m (fun j => bd R m (push R (m+1) (incl (V j)) (e j)))
            (fun j => by
              show bd R m (push R (m+1) (incl (V j)) (e j)) ∈ csupp R (V j) m
              exact ImplicitAtlas.Full.HA.Impl.LocalExcision.bd_mem_supp R
                (push_mem_supp R (V j) (m+1) (e j))) hsumT k
        rw [push_bd] at h1
        exact csupp_mono R (hz k) m (supp_reflect R (V k) Sᶜ m _ h1)
    have hzero : ∀ k, cls _ n ((singularPairProj R ({z k}ᶜ : Set (V k))).f n (e k))
        (hcyc k) = 0 := by
      intro k
      apply (hexc k).1
      rw [map_zero]
      have htk : t ∈ csupp R ({pt k}ᶜ : Set M) n :=
        csupp_mono R (Set.compl_subset_compl.2 (Set.singleton_subset_iff.2 (hm k))) n ht
      have hk := h0 k
      rw [map_cls _ n _ _ hc' (map_cycle _ n _ _ hc'), cls_eq_zero] at hk
      obtain ⟨w, hw⟩ := hk
      rw [toPoint_proj] at hw
      have e3 : (singularPairProj R ({pt k}ᶜ : Set M)).f n c =
          (singularPairProj R ({pt k}ᶜ : Set M)).f n (push R n (incl (V k)) (e k)) +
          (singularPairProj R ({pt k}ᶜ : Set M)).f n (bd R n b) := by
        rw [← map_add, ← sub_eq_zero, ← map_sub, proj_eq_zero]
        have e4 : c - (push R n (incl (V k)) (e k) + bd R n b) =
            (∑ j ∈ Finset.univ.erase k, push R n (incl (V j)) (e j)) + t := by
          rw [hc_eq, ← Finset.add_sum_erase _ (fun j => push R n (incl (V j)) (e j))
            (Finset.mem_univ k)]
          abel
        rw [e4]
        exact add_mem (Submodule.sum_mem _ fun j hj =>
          hVother j k (Finset.ne_of_mem_erase hj) n (e j)) htk
      have d0 : (singularPair R ({pt k}ᶜ : Set M)).d n ((ComplexShape.down ℕ).next n)
          ((singularPairProj R _).f n (push R n (incl (V k)) (e k))) = 0 := by
        have := map_cycle _ n (pairMap R ({z k}ᶜ : Set (V k)) ({pt k}ᶜ : Set M) (incl (V k))
          (fun _ h he => h (Subtype.ext he))) _ (hcyc k)
        rwa [pairMap_proj_apply] at this
      rw [incl_cls k (e k) (hcyc k) d0, cls_eq_zero]
      refine ⟨w - (singularPairProj R ({pt k}ᶜ : Set M)).f (n+1) b, ?_⟩
      rw [map_sub, hw, proj_d, e3, add_sub_cancel_right]
    have hw : ∀ k, ∃ wt : singularChain R (V k) (n+1),
        e k - bd R n wt ∈ ImplicitAtlas.Full.HA.Impl.LocalExcision.supp R
          ({z k}ᶜ : Set (V k)) n := by
      intro k
      obtain ⟨w, hw⟩ := (cls_eq_zero _ n _ (hcyc k)).1 (hzero k)
      obtain ⟨wt, rfl⟩ := proj_surjective R _ (n+1) w
      refine ⟨wt, ?_⟩
      rw [← proj_eq_zero, map_sub, ← hw, proj_d, sub_self]
    choose wt hwt using hw
    rw [cls_eq_zero]
    refine ⟨(singularPairProj R Sᶜ).f (n+1) (b + ∑ k, push R (n+1) (incl (V k)) (wt k)), ?_⟩
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero]
    have e5 : bd R n (b + ∑ k, push R (n+1) (incl (V k)) (wt k)) - c =
        -(t + ∑ k, push R n (incl (V k)) (e k - bd R n (wt k))) := by
      rw [map_add, map_sum]
      simp only [push_bd, map_sub, Finset.sum_sub_distrib]
      rw [hc_eq]
      abel
    rw [e5]
    exact neg_mem (add_mem ht (Submodule.sum_mem _ fun k _ =>
      push_csupp R _ _ (hz' k) n _ (hwt k)))
  · intro α
    have H : ∀ k, ∃ e : singularChain R (V k) n,
        ∃ hc : (singularPair R ({z k}ᶜ : Set (V k))).d n ((ComplexShape.down ℕ).next n)
          ((singularPairProj R _).f n e) = 0,
          pointInclusion R (V k) (pt k) (hVm k) n (cls _ n _ hc) = α k := by
      intro k
      obtain ⟨β, hβ⟩ := (hexc k).2 (α k)
      obtain ⟨c, hc, rfl⟩ := cls_surj _ n β
      obtain ⟨e, rfl⟩ := proj_surjective R _ n c
      exact ⟨e, hc, hβ⟩
    choose e hc he using H
    let c : singularChain R M n := ∑ k, push R n (incl (V k)) (e k)
    have hcc : (singularPair R Sᶜ).d n ((ComplexShape.down ℕ).next n)
        ((singularPairProj R Sᶜ).f n c) = 0 := by
      cases n with
      | zero =>
        rw [(singularPair R Sᶜ).shape 0 ((ComplexShape.down ℕ).next 0) (by simp)]
        rfl
      | succ m =>
        rw [ChainComplex.next_nat_succ, proj_d, proj_eq_zero]
        show bd R m (∑ k, push R (m+1) (incl (V k)) (e k)) ∈ csupp R Sᶜ m
        rw [map_sum]
        refine Submodule.sum_mem _ fun k _ => ?_
        rw [push_bd]
        refine push_csupp R ({z k}ᶜ : Set (V k)) Sᶜ (hz' k) m _ ?_
        have := hc k
        rw [ChainComplex.next_nat_succ, proj_d, proj_eq_zero] at this
        exact this
    refine ⟨cls _ n _ hcc, funext fun k => ?_⟩
    have e1 : (singularPairProj R ({pt k}ᶜ : Set M)).f n c =
        (singularPairProj R ({pt k}ᶜ : Set M)).f n (push R n (incl (V k)) (e k)) := by
      show (singularPairProj R ({pt k}ᶜ : Set M)).f n (∑ j, push R n (incl (V j)) (e j)) = _
      rw [map_sum]
      refine Finset.sum_eq_single k (fun j _ hj => ?_) (fun h => (h (Finset.mem_univ k)).elim)
      rw [proj_eq_zero]
      exact hVother j k hj n (e j)
    have d0 : (singularPair R ({pt k}ᶜ : Set M)).d n ((ComplexShape.down ℕ).next n)
        ((singularPairProj R _).f n (push R n (incl (V k)) (e k))) = 0 := by
      have := map_cycle _ n (pairMap R ({z k}ᶜ : Set (V k)) ({pt k}ᶜ : Set M) (incl (V k))
        (fun _ h he => h (Subtype.ext he))) _ (hc k)
      rwa [pairMap_proj_apply] at this
    show HomologicalComplex.homologyMap (VA.toPoint (R := R) S (pt k) (hm k)) n
      (cls _ n _ hcc) = α k
    rw [map_cls _ n _ _ hcc (map_cycle _ n _ _ hcc), ← he k, incl_cls k (e k) (hc k) d0]
    exact cls_congr _ n _ _ ((toPoint_proj R S (pt k) (hm k) n c).trans e1)

end Decomp

/-! ## Point classes and the point cross product -/

section Points

variable (R : Type) [CommRing R]

theorem pointMap_square {X Y Y' Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Y'] [TopologicalSpace Z] (x : X) (y : Y) (y' : Y') (z : Z) (n : ℕ)
    (f : C(X,Y)) (g : C(Y,Z)) (f' : C(X,Y')) (g' : C(Y',Z)) (h : g.comp f = g'.comp f')
    (hf : Set.MapsTo f {x}ᶜ {y}ᶜ) (hg : Set.MapsTo g {y}ᶜ {z}ᶜ)
    (hf' : Set.MapsTo f' {x}ᶜ {y'}ᶜ) (hg' : Set.MapsTo g' {y'}ᶜ {z}ᶜ) (a : pointH R x n) :
    pointMap R y z n g hg (pointMap R x y n f hf a) =
      pointMap R y' z n g' hg' (pointMap R x y' n f' hf' a) := by
  have e : pairMap R {x}ᶜ {y}ᶜ f hf ≫ pairMap R {y}ᶜ {z}ᶜ g hg =
      pairMap R {x}ᶜ {y'}ᶜ f' hf' ≫ pairMap R {y'}ᶜ {z}ᶜ g' hg' := by
    rw [pairMap_comp, pairMap_comp]
    exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun p => DFunLike.congr_fun h p
  have e2 := ConcreteCategory.congr_hom
    (congrArg (fun m => HomologicalComplex.homologyMap m n) e) a
  dsimp only at e2
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at e2
  exact e2

theorem inverseCross_symm_natural (l : HA.RelativeShuffleLeibniz R) {U V : Type}
    [TopologicalSpace U] [TopologicalSpace V] (w : U × V) (x : U) (v : V) (hw : w = (x, v))
    (r m n : ℕ) (hr : r = m + n) (hb : Function.Bijective (HA.pointCross R l x v m n))
    (f : C(U,U)) (g : C(V,V)) (hf : Set.MapsTo f {x}ᶜ {x}ᶜ) (hg : Set.MapsTo g {v}ᶜ {v}ᶜ)
    (hfg : Set.MapsTo (ContinuousMap.prodMap f g) {w}ᶜ {w}ᶜ)
    (a : HA.pointH R x m) (b : HA.pointH R v n) :
    HA.pointMap R w w r (ContinuousMap.prodMap f g) hfg
        ((GA.NormalProduct.inverseCross R l w x v hw r m n hr hb).symm (a ⊗ₜ[R] b)) =
      (GA.NormalProduct.inverseCross R l w x v hw r m n hr hb).symm
        (HA.pointMap R x x m f hf a ⊗ₜ[R] HA.pointMap R v v n g hg b) := by
  subst hw
  subst hr
  exact ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R l x v x v f g hf hg hfg m n a b

/-- The vanishing subsheaf has the full stalk away from a closed set. -/
theorem vanishing_stalk_bijective {X : Type} [TopologicalSpace X]
    (O : GA.OrientationSystem X R) (B : Set X) (hB : IsClosed B) (x : X) (hx : x ∉ B) :
    Function.Bijective (HA.aroundStalkMap (VA.vanishingIncl O B) {x}).hom := by
  have nat (U : Opens X) (hxU : x ∈ U) (b : (VA.vanishingOpen O B).obj U) :
      HA.aroundStalkMap (VA.vanishingIncl O B) {x}
          (HA.openGerm (VA.vanishingOpen O B) U x hxU b) =
        HA.openGerm O.openModule U x hxU ((VA.vanishingIncl O B).app (op U) b) :=
    ConcreteCategory.congr_hom (HA.aroundStalkMap_ι (VA.vanishingIncl O B) {x}
      (op ⟨U, Set.singleton_subset_iff.mpr hxU⟩)) b
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨U, hu, b, rfl⟩ :=
      HA.Impl.AroundKernel.exists_rep (F := VA.vanishingOpen O B) (S := {x}) a
    have hxU : x ∈ U := Set.singleton_subset_iff.mp hu
    change HA.aroundStalkMap (VA.vanishingIncl O B) {x}
      (HA.openGerm (VA.vanishingOpen O B) U x hxU b) = 0 at ha
    rw [nat U hxU b] at ha
    obtain ⟨V, hxV, hVU, h0⟩ := (HA.Impl.StalkKernel.openGerm_eq_zero_iff O.openModule U x hxU
      _).mp ha
    show HA.openGerm (VA.vanishingOpen O B) U x hxU b = 0
    have h1 : (VA.vanishingOpen O B).res U V hVU b = 0 := Subtype.ext h0
    rw [← HA.openGerm_res (VA.vanishingOpen O B) hVU x hxV b, h1, map_zero]
  · intro a
    obtain ⟨U, hu, b, rfl⟩ :=
      HA.Impl.AroundKernel.exists_rep (F := O.openModule) (S := {x}) a
    have hxU : x ∈ U := Set.singleton_subset_iff.mp hu
    let W : Opens X := U ⊓ ⟨Bᶜ, hB.isOpen_compl⟩
    have hWU : W ≤ U := inf_le_left
    have hxW : x ∈ W := ⟨hxU, hx⟩
    let c : (VA.vanishingOpen O B).obj W :=
      ⟨O.openModule.res U W hWU b, fun y hy hyB => absurd hyB hy.2⟩
    refine ⟨HA.openGerm (VA.vanishingOpen O B) W x hxW c, ?_⟩
    show HA.aroundStalkMap (VA.vanishingIncl O B) {x}
      (HA.openGerm (VA.vanishingOpen O B) W x hxW c) = HA.openGerm O.openModule U x hxU b
    rw [nat W hxW c]
    exact HA.openGerm_res O.openModule hWU x hxW b

end Points

/-! ## The slice over an interior point -/

section Slice

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (I : Finset ι) (x : X)

/-- The points of the regular locus of the chart `X_I` over `x`. -/
abbrev Fib := {y : A.Regular I // GA.Foot A.transitions ∅ I y.val (A.base x)}

/-- The point `(y, 0)` of the slice. -/
def fibPt (y : Fib A I x) : SliceSpace A I := (y.val, 0)

theorem fib_act (g : GA.Gamma A.lab I) (y : Fib A I x) :
    GA.Foot A.transitions ∅ I (A.regularAct I g y.val).val (A.base x) := by
  have h := GA.Foot.act A.transitions (Finset.empty_subset I) y.property g
  unfold GA.Charts.resAct at h
  rw [GA.Charts.act_empty] at h
  exact h

def fibAct (g : GA.Gamma A.lab I) (y : Fib A I x) : Fib A I x :=
  ⟨A.regularAct I g y.val, fib_act A I x g y⟩

theorem fibAct_inv (g : GA.Gamma A.lab I) (y : Fib A I x) :
    fibAct A I x g (fibAct A I x g⁻¹ y) = y := by
  refine Subtype.ext (Subtype.ext ?_)
  show A.charts.act I g (A.charts.act I g⁻¹ y.val.val) = y.val.val
  rw [← A.charts.act_mul, mul_inv_cancel, A.charts.act_one]

theorem fib_trans (y y' : Fib A I x) : ∃ g : GA.Gamma A.lab I, fibAct A I x g y = y' := by
  obtain ⟨h1, z1, e1⟩ := y.property
  obtain ⟨_, z2, e2⟩ := y'.property
  obtain ⟨g, _, hg⟩ := (A.transitions.orbit ∅ I h1 ⟨y.val.val, z1⟩ ⟨y'.val.val, z2⟩).1
    (Subtype.ext (e1.trans e2.symm))
  exact ⟨g, Subtype.ext (Subtype.ext hg)⟩

theorem finite_fib : Finite (Fib A I x) := by
  classical
  rcases isEmpty_or_nonempty (Fib A I x) with h | ⟨⟨y0⟩⟩
  · infer_instance
  · exact Finite.of_surjective (fun g : GA.Gamma A.lab I => fibAct A I x g y0)
      (fib_trans A I x y0)

theorem fib_not_bd (hx : x ∉ A.boundary) (y : Fib A I x) : y.val.val ∉ A.charts.bd I := fun h =>
  hx ((A.compatible.2.2.2.2.2.2 ∅ I y.val.val (A.base x) y.property).1 h)

theorem supp_eq_range :
    sliceSupport A I ⟨{x}, isCompact_singleton⟩ = Set.range (fibPt A I x) := by
  ext m
  constructor
  · rintro ⟨h0, x', hx', hf⟩
    have ex : x' = x := hx'
    rw [ex] at hf
    have hv : m.2 = 0 := by
      funext a
      have h1 : ImplicitAtlas.Full.VA.sliceVec A I m.1 m.2 = 0 := h0
      have h2 := congrFun h1 ⟨a.val, Finset.mem_univ _⟩
      have ha : a.val ∉ I := (Finset.mem_sdiff.1 a.property).2
      unfold ImplicitAtlas.Full.VA.sliceVec at h2
      rw [dif_neg ha] at h2
      exact h2
    exact ⟨⟨m.1, hf⟩, Prod.ext rfl hv.symm⟩
  · rintro ⟨y, rfl⟩
    exact slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y.val y.property

theorem sliceAct_fibPt (g : GA.Gamma A.lab Finset.univ) (y : Fib A I x) :
    sliceAct A I g (fibPt A I x y) =
      fibPt A I x (fibAct A I x (GA.gammaRes A.lab (Finset.subset_univ I) g) y) :=
  Prod.ext rfl (map_zero (GA.rhoI A.lab (Finset.univ \ I)
    (GA.gammaRes A.lab Finset.sdiff_subset g)))

theorem sliceAct_injective (g : GA.Gamma A.lab Finset.univ) :
    Function.Injective (sliceAct A I g) := by
  have one : ∀ m, sliceAct A I 1 m = m := by
    intro m
    refine Prod.ext (Subtype.ext ?_) ?_
    · show A.charts.act I (GA.gammaRes A.lab (Finset.subset_univ I) 1) m.1.val = m.1.val
      rw [map_one, A.charts.act_one]
    · show GA.rhoI A.lab (Finset.univ \ I) (GA.gammaRes A.lab Finset.sdiff_subset 1) m.2 = m.2
      rw [map_one, map_one]
      rfl
  have left : Function.LeftInverse (sliceAct A I g⁻¹) (sliceAct A I g) := fun m => by
    rw [← ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceAct_mul, inv_mul_cancel,
      one]
  exact left.injective

/-- The local top homology of `X_I^reg × E_{A∖I}` at an interior point is the product. -/
theorem cross_bij (u : GA.NormalProductLaws A R) (y : A.Regular I)
    (hy : y.val ∉ A.charts.bd I) :
    Function.Bijective (HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
      (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))) := by
  have p := (A.compatible.1 I y.val y.val).2 rfl
  rcases (A.lifts I I (Finset.Subset.refl I) y.val y.val p y.property).2.1 with
    ⟨m, hm, e, he, _⟩ | ⟨m, _, e, _, hbd, _⟩
  swap
  · exact absurd hbd hy
  have em : m = GA.regDim A I := by unfold GA.regDim; omega
  subst em
  have : IsEmpty ↥(I \ I) := ⟨fun a => by
    have := Finset.mem_sdiff.1 a.property
    exact this.2 this.1⟩
  let k : VFC.Rn (GA.regDim A I) × GA.E A.lab (I \ I) ≃ₜ
      EuclideanSpace ℝ (Fin (GA.regDim A I)) :=
    { toFun := Prod.fst
      invFun := fun a => (a, 0)
      left_inv := fun a => Prod.ext rfl (funext fun b => (this.false b).elim)
      right_inv := fun _ => rfl
      continuous_toFun := continuous_fst
      continuous_invFun := continuous_id.prod_mk continuous_const }
  let V : Opens (A.charts.space I) := ⟨A.charts.reg I, A.reg_open I⟩
  have hV : Nonempty V := ⟨⟨y.val, y.property⟩⟩
  let f : PartialHomeomorph (A.Regular I) (EuclideanSpace ℝ (Fin (GA.regDim A I))) :=
    (e.subtypeRestr hV).transHomeomorph k
  have hyf : y ∈ f.source := by
    show y ∈ (e.subtypeRestr hV).source
    rw [PartialHomeomorph.subtypeRestr_source]
    exact he
  have hfin : Module.finrank ℝ (GA.E A.lab (Finset.univ \ I)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (GA.dimE A.lab (Finset.univ \ I)))) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi_fintype ℝ]
    exact Finset.sum_coe_sort (Finset.univ \ I) (fun a => A.lab.dim a)
  let g : PartialHomeomorph (GA.E A.lab (Finset.univ \ I))
      (EuclideanSpace ℝ (Fin (GA.dimE A.lab (Finset.univ \ I)))) :=
    (ContinuousLinearEquiv.ofFinrankEq hfin).toHomeomorph.toPartialHomeomorph
  exact ImplicitAtlas.Full.HA.Impl.LocalCross.pointCrossLocalIso R u.leibniz y
    (0 : GA.E A.lab (Finset.univ \ I)) _ _ f g hyf trivial

/-! ## The action on the obstruction line -/

theorem obsCross_equivariant (u : GA.NormalProductLaws A R) (g : GA.Gamma A.lab Finset.univ)
    (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R) :
    (GA.obsLineAction (R := R) A.lab Finset.univ g).hom (obsCross A R u I w v) =
      obsCross A R u I
        ((GA.obsLineAction (R := R) A.lab I (GA.gammaRes A.lab (Finset.subset_univ I) g)).hom w)
        ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I)
          (GA.gammaRes A.lab Finset.sdiff_subset g)).hom v) := by
  have hsub := Finset.subset_univ I
  let c : C(GA.E A.lab Finset.univ, GA.E A.lab I × GA.E A.lab (Finset.univ \ I)) :=
    ⟨GA.NormalProduct.coordinates A.lab hsub, (GA.NormalProduct.coordinates A.lab hsub).continuous⟩
  let gI := GA.gammaRes A.lab (Finset.subset_univ I) g
  let gJ := GA.gammaRes A.lab (Finset.sdiff_subset : Finset.univ \ I ⊆ Finset.univ) g
  let ρ := GA.rhoMap A.lab Finset.univ g
  let τ := ContinuousMap.prodMap (GA.rhoMap A.lab I gI) (GA.rhoMap A.lab (Finset.univ \ I) gJ)
  have sq : c.comp ρ = τ.comp c := ContinuousMap.ext fun _ => rfl
  have hfix : τ (c 0) = c 0 := by
    have h1 : c (ρ 0) = τ (c 0) := DFunLike.congr_fun sq 0
    have h2 : ρ 0 = 0 := map_zero (GA.rhoI A.lab Finset.univ g)
    rw [← h1, h2]
  have τinj : Function.Injective τ := fun a b hab => by
    have h1 : GA.rhoMap A.lab I gI a.1 = GA.rhoMap A.lab I gI b.1 := congrArg Prod.fst hab
    have h2 : GA.rhoMap A.lab (Finset.univ \ I) gJ a.2 =
        GA.rhoMap A.lab (Finset.univ \ I) gJ b.2 := congrArg Prod.snd hab
    exact Prod.ext (GA.rhoMap_injective A.lab I gI h1)
      (GA.rhoMap_injective A.lab (Finset.univ \ I) gJ h2)
  have hτ : Set.MapsTo τ {c 0}ᶜ {c 0}ᶜ := fun p hp h => hp (τinj (h.trans hfix.symm))
  have hc : Set.MapsTo c {(0 : GA.E A.lab Finset.univ)}ᶜ {c 0}ᶜ := fun p hp h =>
    hp ((GA.NormalProduct.coordinates A.lab hsub).injective h)
  have key : ∀ (a : GA.ObsLine A.lab I R) (b : GA.ObsLine A.lab (Finset.univ \ I) R),
      HA.pointMap R 0 (c 0) (GA.dimE A.lab Finset.univ) c hc (obsCross A R u I a b) =
        (GA.NormalProduct.inverseCross R u.leibniz
          (GA.NormalProduct.coordinates A.lab hsub 0) (0 : GA.E A.lab I)
          (0 : GA.E A.lab (Finset.univ \ I)) (GA.NormalProduct.coordinates_zero A.lab hsub)
          (GA.dimE A.lab Finset.univ) (GA.dimE A.lab I) (GA.dimE A.lab (Finset.univ \ I))
          (GA.NormalProduct.sum_dim A.lab hsub) (u.obs I Finset.univ hsub)).symm
          (a ⊗ₜ[R] b) := by
    intro a b
    show HA.pointHomeomorph R (GA.NormalProduct.coordinates A.lab hsub) 0
      (GA.dimE A.lab Finset.univ) (obsCross A R u I a b) = _
    unfold obsCross GA.obsDecomposition
    rw [LinearEquiv.symm_trans_apply]
    exact LinearEquiv.apply_symm_apply _ _
  apply (HA.pointHomeomorph R (GA.NormalProduct.coordinates A.lab hsub) 0
    (GA.dimE A.lab Finset.univ)).injective
  change HA.pointMap R 0 (c 0) (GA.dimE A.lab Finset.univ) c hc
      (HA.pointMap R 0 0 (GA.dimE A.lab Finset.univ) ρ
        (GA.rhoMap_mapsTo A.lab Finset.univ g) (obsCross A R u I w v)) =
    HA.pointMap R 0 (c 0) (GA.dimE A.lab Finset.univ) c hc (obsCross A R u I _ _)
  rw [pointMap_square R 0 0 (c 0) (c 0) _ ρ c c τ sq _ hc hc hτ, key, key]
  exact inverseCross_symm_natural R u.leibniz _ _ _ _ _ _ _ _ _ _ _
    (GA.rhoMap_mapsTo A.lab I gI) (GA.rhoMap_mapsTo A.lab (Finset.univ \ I) gJ) hτ w v

end Slice

/-! ## The main statement -/

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (ι : Type) [DecidableEq ι]
      [Fintype ι] (d : ℤ) (A : GA.Atlas X ι d) (R : Type) [CommRing R]
      (h : GA.UnitsAt A.lab R) (O : GA.OrientationSystem X R),
      GA.LocallyOrientable A →
      ∀ (u : GA.NormalProductLaws A R) (e : GA.OrientationIdentification A R O),
      GA.CompatibleIdentification A R O e →
      ∀ (I : Finset ι) (x : X), x ∉ VA.outsideFoot A I I ∪ A.boundary →
      ∃ θx : ((VA.partialRel A R I I).obj ⟨{x}, isCompact_singleton⟩).homology 0 ≃ₗ[R]
          HA.openStalk (VA.vanishingOpen O (VA.outsideFoot A I I ∪ A.boundary)) x,
          ∀ (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
              (hy : y.val ∉ A.charts.bd I)
              (hN : (chainIndex (VA.chainShift A)).f
                (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)) = 0)
              (c : (VA.sliceChains A R I ⟨{x}, isCompact_singleton⟩).homology
                (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)))
              (w : GA.ObsLine A.lab I R) (v : GA.ObsLine A.lab (Finset.univ \ I) R),
              (HomologicalComplex.homologyMap
                  (VA.evalChains A.lab Finset.univ _ (VA.sliceChainAct A R I ⟨{x}, isCompact_singleton⟩)
                      (VA.obsCross A R u I w v) ≫
                    VA.toPoint (VA.sliceSupport A I ⟨{x}, isCompact_singleton⟩) (y, 0)
                      (VA.slice_point_mem A I ⟨{x}, isCompact_singleton⟩ x rfl y p))
                  (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c =
                HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I))
                  (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
                  ((eqToHom (GA.chartLine_of_not_bd A I y hy R)).hom
                    (e I x y p
                      ((HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
                        (θx
                          (((VA.twistedChains A R I I ⟨{x}, isCompact_singleton⟩).extendHomologyIso
                              (chainIndex (VA.chainShift A)) hN).inv.hom
                            ((HomologicalComplex.homologyMap
                              (VA.sliceChainMap A R I ⟨{x}, isCompact_singleton⟩)
                              (GA.regDim A I + GA.dimE A.lab (Finset.univ \ I))).hom c)))) w) ⊗ₜ[R] v) := by
  intro X _ _ _ ι _ _ d A R _ hU O hL u e he I x hxB
  classical
  have hx : x ∉ A.boundary := fun h => hxB (Or.inr h)
  have hxV : x ∈ A.regularImage I := by
    by_contra h
    exact hxB (Or.inl fun h' => h h'.1)
  have hBclosed : IsClosed (VA.outsideFoot A I I ∪ A.boundary) :=
    (((A.regularImage_open I).inter (A.regularImage_open I)).isClosed_compl).union
      A.boundary_closed
  obtain ⟨y00, hy00, hf00⟩ := hxV
  let y0 : Fib A I x := ⟨⟨y00, hy00⟩, hf00⟩
  have hfinF : Finite (Fib A I x) := finite_fib A I x
  have := Fintype.ofFinite (Fib A I x)
  obtain ⟨eI⟩ := obsLine_free A.lab I R
  obtain ⟨eJ⟩ := obsLine_free A.lab (Finset.univ \ I) R
  let w0 : GA.ObsLine A.lab I R := eI.symm 1
  let v0 : GA.ObsLine A.lab (Finset.univ \ I) R := eJ.symm 1
  let ω0 : GA.ObsLine A.lab Finset.univ R := obsCross A R u I w0 v0
  have genI : ∀ a : GA.ObsLine A.lab I R, a = eI a • w0 := fun a => eI.injective (by
    rw [map_smul]
    show eI a = eI a • eI (eI.symm 1)
    rw [LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one])
  have genJ : ∀ a : GA.ObsLine A.lab (Finset.univ \ I) R, a = eJ a • v0 := fun a =>
    eJ.injective (by
      rw [map_smul]
      show eJ a = eJ a • eJ (eJ.symm 1)
      rw [LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one])
  have cross_smul : ∀ (a b : R), obsCross A R u I (a • w0) (b • v0) = (a * b) • ω0 := by
    intro a b
    show (GA.obsDecomposition A R u I Finset.univ (Finset.subset_univ I)).symm
        ((a • w0) ⊗ₜ[R] (b • v0)) = (a * b) • (GA.obsDecomposition A R u I Finset.univ
        (Finset.subset_univ I)).symm (w0 ⊗ₜ[R] v0)
    rw [TensorProduct.smul_tmul_smul, map_smul]
  let eU : GA.ObsLine A.lab Finset.univ R ≃ₗ[R] R :=
    (GA.obsDecomposition A R u I Finset.univ (Finset.subset_univ I)).trans
      ((TensorProduct.congr eI eJ).trans (TensorProduct.lid R R))
  have hω : eU ω0 = 1 := by
    show (TensorProduct.lid R R) (TensorProduct.congr eI eJ
      ((GA.obsDecomposition A R u I Finset.univ (Finset.subset_univ I))
        ((GA.obsDecomposition A R u I Finset.univ (Finset.subset_univ I)).symm
          (w0 ⊗ₜ[R] v0)))) = 1
    rw [LinearEquiv.apply_symm_apply, TensorProduct.congr_tmul]
    show (TensorProduct.lid R R) (eI (eI.symm 1) ⊗ₜ[R] eJ (eJ.symm 1)) = 1
    rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul,
      one_smul]
  have genU : ∀ a : GA.ObsLine A.lab Finset.univ R, a = eU a • ω0 := fun a => eU.injective (by
    rw [map_smul, hω, smul_eq_mul, mul_one])
  let θ : Module.Dual R (GA.ObsLine A.lab Finset.univ R) ≃ₗ[R] R :=
    eU.symm.dualMap.trans (LinearMap.ringLmapEquivSelf R R R)
  have θ_apply : ∀ φ : Module.Dual R (GA.ObsLine A.lab Finset.univ R), θ φ = φ ω0 := by
    intro φ
    show φ (eU.symm 1) = φ ω0
    exact congrArg φ (eU.symm_apply_eq.2 hω.symm)
  let act (g : GA.Gamma A.lab Finset.univ) :=
    (GA.obsLineAction (R := R) A.lab Finset.univ g).hom
  let χ : GA.Gamma A.lab Finset.univ → R := fun g => eU (act g ω0)
  have hχ : ∀ g, act g ω0 = χ g • ω0 := fun g => genU _
  have χ_mul : ∀ g h, χ (g * h) = χ h * χ g := by
    intro g h
    have e1 : act (g * h) ω0 = act g (act h ω0) := by
      show (GA.obsLineAction (R := R) A.lab Finset.univ (g * h)).hom ω0 = _
      rw [GA.obsLineAction_mul]
      rfl
    show eU (act (g * h) ω0) = χ h * χ g
    rw [e1, hχ h, map_smul, hχ g, map_smul, map_smul, hω, smul_eq_mul, smul_eq_mul, mul_one]
  have χ_one : χ 1 = 1 := by
    show eU (act 1 ω0) = 1
    have e1 : act 1 ω0 = ω0 := by
      show (GA.obsLineAction (R := R) A.lab Finset.univ 1).hom ω0 = ω0
      rw [GA.obsLineAction_one]
      rfl
    rw [e1, hω]
  have χ_inv : ∀ g, χ g * χ g⁻¹ = 1 := fun g => by
    rw [← χ_mul, inv_mul_cancel, χ_one]
  -- the chain level
  let K : KSet X := ⟨{x}, isCompact_singleton⟩
  let C := HA.singularPair R (sliceSupport A I K)ᶜ
  let ρ : GA.Gamma A.lab Finset.univ → (C ⟶ C) := sliceChainAct A R I K
  let N : ℕ := GA.regDim A I + GA.dimE A.lab (Finset.univ \ I)
  have hm : ∀ g h, ρ (g * h) = ρ h ≫ ρ g := fun g h =>
    ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.sliceChainAct_mul A R I K g h
  have hu : IsUnit (Fintype.card (GA.Gamma A.lab Finset.univ) : R) :=
    ImplicitAtlas.Full.GA.label_unitsAtGamma A.lab Finset.univ R hU
  let ic := fixedIncl R A.lab Finset.univ C ρ θ
  let av := fixedAvg R A.lab Finset.univ C ρ θ hm hu
  have untw : ∀ (n : ℕ) (g : GA.Gamma A.lab Finset.univ)
      (t : C.X n ⊗[R] Module.Dual R (GA.ObsLine A.lab Finset.univ R)),
      untwist R θ (C.X n) (VA.diagonal R A.lab Finset.univ C ρ n g t) =
        χ g⁻¹ • ((ρ g).f n).hom (untwist R θ (C.X n) t) := by
    intro n g t
    have un : ∀ (c : C.X n) (φ : Module.Dual R (GA.ObsLine A.lab Finset.univ R)),
        untwist R θ (C.X n) (c ⊗ₜ[R] φ) = θ φ • c := fun c φ => by
      simp [untwist]
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, smul_zero]
    | tmul c φ =>
      have e1 : VA.diagonal R A.lab Finset.univ C ρ n g (c ⊗ₜ[R] φ) =
          ((ρ g).f n).hom c ⊗ₜ[R] VA.dualObs R A.lab Finset.univ g φ := rfl
      have e2 : θ (VA.dualObs R A.lab Finset.univ g φ) = χ g⁻¹ * θ φ := by
        rw [θ_apply, θ_apply]
        show φ (act g⁻¹ ω0) = χ g⁻¹ * φ ω0
        rw [hχ, map_smul, smul_eq_mul]
      rw [e1, un, un, e2, map_smul, smul_smul]
    | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  have inv_chain : ∀ (g : GA.Gamma A.lab Finset.univ) (n : ℕ)
      (z : (fixedChains R A.lab Finset.univ C ρ).X n),
      (ic ≫ ρ g).f n z = χ g • ic.f n z := by
    intro g n z
    have h1 := untw n g (VA.fixedVal R A.lab Finset.univ C ρ n z)
    rw [VA.fixedVal_invariant] at h1
    have h2 : ic.f n z = χ g⁻¹ • ((ρ g).f n).hom (ic.f n z) := h1
    show ((ρ g).f n).hom (ic.f n z) = χ g • ic.f n z
    conv_rhs => rw [h2]
    rw [smul_smul, χ_inv, one_smul]
  let Equiv' : C.homology N → Prop := fun h =>
    ∀ g, HomologicalComplex.homologyMap (ρ g) N h = χ g • h
  have equiv_incl : ∀ z : (fixedChains R A.lab Finset.univ C ρ).homology N,
      Equiv' (HomologicalComplex.homologyMap ic N z) := by
    intro z g
    have h1 := hmap_comb (R := R) _ N (Finset.univ : Finset Unit) (fun _ => χ g) (fun _ => ic)
      (ic ≫ ρ g) (fun w => by rw [Fintype.sum_unique]; exact inv_chain g N w) z
    rw [Fintype.sum_unique, HomologicalComplex.homologyMap_comp] at h1
    exact h1
  have incl_avg : ∀ h : C.homology N, Equiv' h →
      HomologicalComplex.homologyMap ic N (HomologicalComplex.homologyMap av N h) = h := by
    intro h hh
    have hF : ∀ y : C.X N, (av ≫ ic).f N y =
        ∑ g : GA.Gamma A.lab Finset.univ, ((↑hu.unit⁻¹ : R) * χ g⁻¹) • (ρ g).f N y := by
      intro y
      have e1 : (av ≫ ic).f N y = untwist R θ (C.X N) (avg R A.lab Finset.univ C ρ θ hu N y) :=
        rfl
      rw [e1, avg_apply, map_smul, map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [untw, LinearEquiv.apply_symm_apply, smul_smul]
    have h1 := hmap_comb (R := R) C N Finset.univ _ ρ (av ≫ ic) hF h
    rw [HomologicalComplex.homologyMap_comp] at h1
    refine h1.trans ?_
    have h2 : ∀ g : GA.Gamma A.lab Finset.univ, ((↑hu.unit⁻¹ : R) * χ g⁻¹) •
        HomologicalComplex.homologyMap (ρ g) N h = (↑hu.unit⁻¹ : R) • h := by
      intro g
      rw [hh g, smul_smul, mul_assoc, mul_comm (χ g⁻¹), χ_inv, mul_one]
    rw [Finset.sum_congr rfl fun g _ => h2 g, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul R, smul_smul, IsUnit.mul_val_inv, one_smul]
  -- the points over `x`
  let pt := fibPt A I x
  have hpt : Function.Injective pt := fun a b hab => Subtype.ext (congrArg Prod.fst hab)
  have hS : sliceSupport A I K = Set.range pt := supp_eq_range A I x
  have hmem : ∀ y, pt y ∈ sliceSupport A I K := fun y =>
    slice_point_mem A I K x rfl y.val y.property
  let comp (y : Fib A I x) :=
    HomologicalComplex.homologyMap (VA.toPoint (R := R) (sliceSupport A I K) (pt y) (hmem y)) N
  let Dl : C.homology N →ₗ[R] ∀ y : Fib A I x,
      (HA.singularPair R ({pt y}ᶜ : Set (SliceSpace A I))).homology N :=
    LinearMap.pi fun y => (comp y).hom
  let D := LinearEquiv.ofBijective Dl
    (finite_decomp R pt hpt (sliceSupport A I K) hS hmem N)
  have D_apply : ∀ h y, D h y = comp y h := fun _ _ => rfl
  -- orientation values
  let E (y : Fib A I x) : GA.ObsLine A.lab I R →ₗ[R] O.fiber x →ₗ[R] HA.pointH R y.val
      (GA.regDim A I) :=
    LinearMap.flip ((LinearMap.llcomp R _ _ _
      (eqToHom (GA.chartLine_of_not_bd A I y.val (fib_not_bd A I x hx y) R)).hom) ∘ₗ
      (e I x y.val y.property).toLinearMap)
  have E_apply : ∀ y w o, E y w o =
      (eqToHom (GA.chartLine_of_not_bd A I y.val (fib_not_bd A I x hx y) R)).hom
        (e I x y.val y.property o w) := fun _ _ _ => rfl
  let cross (y : Fib A I x) := HA.pointCross R u.leibniz y.val
    (0 : GA.E A.lab (Finset.univ \ I)) (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I))
  have cross_bij' : ∀ y, Function.Bijective (cross y) := fun y =>
    cross_bij A R I u y.val (fib_not_bd A I x hx y)
  let κ : O.fiber x →ₗ[R] ∀ y : Fib A I x,
      (HA.singularPair R ({pt y}ᶜ : Set (SliceSpace A I))).homology N :=
    LinearMap.pi fun y => (cross y) ∘ₗ ((TensorProduct.mk R _ _).flip v0) ∘ₗ (E y w0)
  have κ_apply : ∀ o y, κ o y = cross y (E y w0 o ⊗ₜ[R] v0) := fun _ _ => rfl
  let H : O.fiber x →ₗ[R] C.homology N := D.symm.toLinearMap ∘ₗ κ
  have H_comp : ∀ o y, comp y (H o) = κ o y := fun o y => by
    rw [← D_apply]
    exact congrFun (D.apply_symm_apply (κ o)) y
  -- the action on components
  let gI (g : GA.Gamma A.lab Finset.univ) := GA.gammaRes A.lab (Finset.subset_univ I) g
  have hmap : ∀ (g : GA.Gamma A.lab Finset.univ) (y : Fib A I x),
      Set.MapsTo (sliceAct A I g) ({pt y}ᶜ : Set (SliceSpace A I))
        ({pt (fibAct A I x (gI g) y)}ᶜ : Set (SliceSpace A I)) := by
    intro g y m hm' h
    exact hm' (sliceAct_injective A I g (h.trans (sliceAct_fibPt A I x g y).symm))
  have comp_act : ∀ (g : GA.Gamma A.lab Finset.univ) (y : Fib A I x) (h : C.homology N),
      comp (fibAct A I x (gI g) y) (HomologicalComplex.homologyMap (ρ g) N h) =
        HA.pointMap R (pt y) (pt (fibAct A I x (gI g) y)) N (sliceAct A I g) (hmap g y)
          (comp y h) := by
    intro g y h
    have e1 : ρ g ≫ VA.toPoint (R := R) (sliceSupport A I K) (pt (fibAct A I x (gI g) y))
          (hmem _) =
        VA.toPoint (R := R) (sliceSupport A I K) (pt y) (hmem y) ≫
          HA.pairMap R ({pt y}ᶜ : Set (SliceSpace A I))
            ({pt (fibAct A I x (gI g) y)}ᶜ : Set (SliceSpace A I)) (sliceAct A I g) (hmap g y) := by
      show sliceChainAct A R I K g ≫ _ = _
      unfold sliceChainAct VA.toPoint
      rw [HA.pairMap_comp, HA.pairMap_comp]
      exact ImplicitAtlas.Full.VA.RelativePartial.pairCongr fun _ => rfl
    have e2 := ConcreteCategory.congr_hom
      (congrArg (fun m => HomologicalComplex.homologyMap m N) e1) h
    dsimp only at e2
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at e2
    exact e2
  have H_equiv : ∀ o, Equiv' (H o) := by
    intro o g
    apply D.injective
    funext y'
    obtain ⟨y, rfl⟩ : ∃ y, y' = fibAct A I x (gI g) y := by
      refine ⟨fibAct A I x (gI g)⁻¹ y', (fibAct_inv A I x (gI g) y').symm⟩
    rw [map_smul, Pi.smul_apply, D_apply, D_apply, comp_act, H_comp, H_comp, κ_apply, κ_apply]
    let gJ := GA.gammaRes A.lab (Finset.sdiff_subset : Finset.univ \ I ⊆ Finset.univ) g
    let y1 := fibAct A I x (gI g) y
    have mf : Set.MapsTo (GA.regCont A I (gI g)) {y.val}ᶜ {y1.val}ᶜ :=
      GA.regCont_mapsTo_any A I y.val (gI g)
    have mg : Set.MapsTo (GA.rhoMap A.lab (Finset.univ \ I) gJ)
        {(0 : GA.E A.lab (Finset.univ \ I))}ᶜ {0}ᶜ :=
      GA.rhoMap_mapsTo A.lab (Finset.univ \ I) gJ
    have mfg : Set.MapsTo (ContinuousMap.prodMap (GA.regCont A I (gI g))
        (GA.rhoMap A.lab (Finset.univ \ I) gJ))
        {(y.val, (0 : GA.E A.lab (Finset.univ \ I)))}ᶜ {(y1.val, 0)}ᶜ := hmap g y
    have nat := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R u.leibniz y.val
      (0 : GA.E A.lab (Finset.univ \ I)) y1.val (0 : GA.E A.lab (Finset.univ \ I))
      (GA.regCont A I (gI g)) (GA.rhoMap A.lab (Finset.univ \ I) gJ) mf mg mfg
      (GA.regDim A I) (GA.dimE A.lab (Finset.univ \ I)) (E y w0 o) v0
    refine nat.trans ?_
    let χI : R := eI ((GA.obsLineAction (R := R) A.lab I (gI g)).hom w0)
    let χJ : R := eJ ((GA.obsLineAction (R := R) A.lab (Finset.univ \ I) gJ).hom v0)
    have hI : (GA.obsLineAction (R := R) A.lab I (gI g)).hom w0 = χI • w0 := genI _
    have hJ : (GA.obsLineAction (R := R) A.lab (Finset.univ \ I) gJ).hom v0 = χJ • v0 := genJ _
    have hχIJ : χ g = χI * χJ := by
      have h1 : act g ω0 = obsCross A R u I (χI • w0) (χJ • v0) := by
        rw [← hI, ← hJ]
        exact obsCross_equivariant A R I u g w0 v0
      rw [cross_smul] at h1
      show eU (act g ω0) = χI * χJ
      rw [h1, map_smul, hω, smul_eq_mul, mul_one]
    have hE : E y1 ((GA.obsLineAction (R := R) A.lab I (gI g)).hom w0) o =
        HA.pointMap R y.val y1.val (GA.regDim A I) (GA.regCont A I (gI g)) mf (E y w0 o) := by
      have h1 := he.2.1.1 I x y.val y.property (gI g) y1.property o w0
      rw [GA.chartTransport_of_not_bd A R I y.val (fib_not_bd A I x hx y)] at h1
      rw [E_apply, E_apply]
      refine (congrArg (eqToHom (GA.chartLine_of_not_bd A I y1.val (fib_not_bd A I x hx y1)
        R)).hom h1).trans ?_
      have cancel : ∀ {P Q : ModuleCat.{0} R} (h : P = Q) (q : Q),
          (eqToHom h).hom ((eqToHom h.symm).hom q) = q := by
        intro P Q h q
        subst h
        rfl
      exact cancel _ _
    rw [hI, map_smul, LinearMap.smul_apply] at hE
    have hrho : HA.pointMap R (0 : GA.E A.lab (Finset.univ \ I)) 0
        (GA.dimE A.lab (Finset.univ \ I)) (GA.rhoMap A.lab (Finset.univ \ I) gJ) mg v0 =
        χJ • v0 := hJ
    rw [← hE, hrho, TensorProduct.smul_tmul_smul, map_smul, ← hχIJ]
  have unique : ∀ h h' : C.homology N, Equiv' h → Equiv' h' → comp y0 h = comp y0 h' →
      h = h' := by
    intro h h' hh hh' h0
    apply D.injective
    funext y
    obtain ⟨a, ha⟩ := fib_trans A I x y0 y
    let g := GA.gammaExtend A.lab (Finset.subset_univ I) a
    have hga : gI g = a := by
      funext b
      show GA.gammaExtend A.lab (Finset.subset_univ I) a ⟨b.val, _⟩ = a b
      unfold GA.gammaExtend
      rw [dif_pos b.property]
    have key : comp (fibAct A I x (gI g) y0) h = comp (fibAct A I x (gI g) y0) h' := by
      have e1 := comp_act g y0 h
      have e2 := comp_act g y0 h'
      rw [hh g, map_smul] at e1
      rw [hh' g, map_smul, ← h0, ← e1] at e2
      have := congrArg (fun t => χ g⁻¹ • t) e2
      simp only [smul_smul, mul_comm (χ g⁻¹), χ_inv, one_smul] at this
      exact this.symm
    rw [hga, ha] at key
    exact key
  let Φ : O.fiber x →ₗ[R] (fixedChains R A.lab Finset.univ C ρ).homology N :=
    (HomologicalComplex.homologyMap av N).hom ∘ₗ H
  have incl_Φ : ∀ o, HomologicalComplex.homologyMap ic N (Φ o) = H o := fun o =>
    incl_avg _ (H_equiv o)
  have Φinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro o ho
    have h1 : H o = 0 := by rw [← incl_Φ, ho, map_zero]
    have h2 : κ o y0 = 0 := by rw [← H_comp, h1, map_zero]
    rw [κ_apply] at h2
    have h3 : E y0 w0 o ⊗ₜ[R] v0 = 0 := (cross_bij' y0).1 (h2.trans (map_zero _).symm)
    have h4 := congrArg (fun t => TensorProduct.rid R _ (LinearMap.lTensor _ eJ.toLinearMap t)) h3
    simp only [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_zero] at h4
    have h5 : E y0 w0 o = 0 := by
      have e1 : eJ.toLinearMap v0 = 1 := eJ.apply_symm_apply 1
      rwa [e1, one_smul] at h4
    rw [E_apply] at h5
    have h6 : e I x y0.val y0.property o w0 = 0 := by
      have inj : ∀ {P Q : ModuleCat.{0} R} (h : P = Q) (q : P), (eqToHom h).hom q = 0 → q = 0 := by
        intro P Q h q hq
        subst h
        exact hq
      exact inj _ _ h5
    have h7 : e I x y0.val y0.property o = 0 := by
      apply LinearMap.ext
      intro w
      rw [genI w, map_smul, h6, smul_zero]
      rfl
    exact (e I x y0.val y0.property).injective (h7.trans (map_zero _).symm)
  have Φsurj : Function.Surjective Φ := by
    intro z
    let h := HomologicalComplex.homologyMap ic N z
    obtain ⟨t, ht⟩ := (cross_bij' y0).2 (comp y0 h)
    let lam := TensorProduct.rid R _ (LinearMap.lTensor _ eJ.toLinearMap t)
    have htl : t = lam ⊗ₜ[R] v0 := by
      have : ∀ t : HA.pointH R y0.val (GA.regDim A I) ⊗[R]
          HA.pointH R (0 : GA.E A.lab (Finset.univ \ I)) (GA.dimE A.lab (Finset.univ \ I)),
          t = (TensorProduct.rid R _ (LinearMap.lTensor _ eJ.toLinearMap t)) ⊗ₜ[R] v0 := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => simp only [map_zero, TensorProduct.zero_tmul]
        | tmul a b =>
          rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, TensorProduct.smul_tmul]
          exact congrArg (fun b' => a ⊗ₜ[R] b') (genJ b)
        | add a b ha hb =>
          simp only [map_add, TensorProduct.add_tmul]
          rw [← ha, ← hb]
      exact this t
    let f : GA.ObsLine A.lab I R →ₗ[R] GA.chartLine A I y0.val R :=
      eI.toLinearMap.smulRight ((eqToHom (GA.chartLine_of_not_bd A I y0.val
        (fib_not_bd A I x hx y0) R).symm).hom lam)
    let o := (e I x y0.val y0.property).symm f
    have hE : E y0 w0 o = lam := by
      rw [E_apply]
      have e1 : e I x y0.val y0.property o = f := (e I x y0.val y0.property).apply_symm_apply f
      have e2 : f w0 = (eqToHom (GA.chartLine_of_not_bd A I y0.val
          (fib_not_bd A I x hx y0) R).symm).hom lam := by
        rw [LinearMap.smulRight_apply]
        refine (congrArg (fun r : R => r • (eqToHom (GA.chartLine_of_not_bd A I y0.val
          (fib_not_bd A I x hx y0) R).symm).hom lam) (eI.apply_symm_apply 1)).trans ?_
        exact one_smul R _
      rw [e1, e2]
      have cancel : ∀ {P Q : ModuleCat.{0} R} (h : P = Q) (q : Q),
          (eqToHom h).hom ((eqToHom h.symm).hom q) = q := by
        intro P Q h q
        subst h
        rfl
      exact cancel _ _
    have hH : H o = h := by
      apply unique _ _ (H_equiv o) (equiv_incl z)
      rw [H_comp, κ_apply, hE, ← htl]
      exact ht
    refine ⟨o, ?_⟩
    show HomologicalComplex.homologyMap av N (H o) = z
    rw [hH]
    have h1 : ic ≫ av = 𝟙 _ := fixedIncl_avg R A.lab Finset.univ C ρ θ hm hu
    have h2 := ConcreteCategory.congr_hom
      (congrArg (fun m => HomologicalComplex.homologyMap m N) h1) z
    dsimp only at h2
    rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id] at h2
    exact h2
  -- assembly
  have hN0 : (chainIndex (VA.chainShift A)).f N = 0 := by
    have h1 := (A.regular_dimension I y00 hy00).1
    have h2 := GA.NormalProduct.sum_dim A.lab (Finset.subset_univ I)
    show d + (GA.dimE A.lab Finset.univ : ℤ) -
      ((GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 0
    unfold GA.regDim
    omega
  have hiso : IsIso (HomologicalComplex.homologyMap (sliceChainMap A R I K) N) := by
    rw [← quasiIsoAt_iff_isIso_homologyMap]
    exact (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Slice.proved X ι d A R hU hL I
      x).quasiIsoAt N
  let e1 := ((VA.twistedChains A R I I K).extendHomologyIso
    (chainIndex (VA.chainShift A)) hN0).toLinearEquiv
  let e2 := (asIso (HomologicalComplex.homologyMap (sliceChainMap A R I K) N)).toLinearEquiv
  let Φe := LinearEquiv.ofBijective Φ ⟨Φinj, Φsurj⟩
  let s := LinearEquiv.ofBijective
    (HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
    (vanishing_stalk_bijective R O _ hBclosed x hxB)
  refine ⟨e1.trans (e2.symm.trans (Φe.symm.trans s.symm)), ?_⟩
  intro y p hy hN c w v
  have hval : (HA.aroundStalkMap (VA.vanishingIncl O (VA.outsideFoot A I I ∪ A.boundary)) {x}).hom
      (e1.trans (e2.symm.trans (Φe.symm.trans s.symm))
        (((VA.twistedChains A R I I K).extendHomologyIso
          (chainIndex (VA.chainShift A)) hN).inv.hom
          ((HomologicalComplex.homologyMap (sliceChainMap A R I K) N).hom c))) = Φe.symm c := by
    have h1 : e1 (((VA.twistedChains A R I I K).extendHomologyIso
          (chainIndex (VA.chainShift A)) hN).inv.hom
          ((HomologicalComplex.homologyMap (sliceChainMap A R I K) N).hom c)) = e2 c :=
      e1.apply_symm_apply (e2 c)
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, h1,
      e2.symm_apply_apply]
    exact s.apply_symm_apply _
  erw [hval]
  obtain ⟨o, rfl⟩ := Φsurj c
  have ho : Φe.symm (Φ o) = o := Φe.symm_apply_apply o
  rw [ho]
  let yy : Fib A I x := ⟨y, p⟩
  have eval_eq : ∀ (n : ℕ) (z : (fixedChains R A.lab Finset.univ C ρ).X n),
      (VA.evalChains A.lab Finset.univ C ρ (VA.obsCross A R u I w v)).f n z =
        (eI w * eJ v) • ic.f n z := by
    intro n z
    have hω' : VA.obsCross A R u I w v = (eI w * eJ v) • ω0 := by
      conv_lhs => rw [genI w, genJ v]
      exact cross_smul _ _
    have gen : ∀ t : C.X n ⊗[R] Module.Dual R (GA.ObsLine A.lab Finset.univ R),
        (TensorProduct.rid R (C.X n)) (TensorProduct.map LinearMap.id
          (Module.Dual.eval R (GA.ObsLine A.lab Finset.univ R) (VA.obsCross A R u I w v)) t) =
        (eI w * eJ v) • untwist R θ (C.X n) t := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, smul_zero]
      | tmul c' φ =>
        have un : untwist R θ (C.X n) (c' ⊗ₜ[R] φ) = θ φ • c' := by simp [untwist]
        rw [TensorProduct.map_tmul, TensorProduct.rid_tmul, un, θ_apply]
        show φ (VA.obsCross A R u I w v) • c' = (eI w * eJ v) • φ ω0 • c'
        rw [hω', map_smul, smul_eq_mul, smul_smul]
      | add a b ha hb => simp only [map_add, ha, hb, smul_add]
    exact gen _
  have h1 := hmap_comb (R := R) (fixedChains R A.lab Finset.univ C ρ) N
    (Finset.univ : Finset Unit) (fun _ => eI w * eJ v)
    (fun _ => ic ≫ VA.toPoint (R := R) (sliceSupport A I K) (pt yy) (hmem yy))
    (VA.evalChains A.lab Finset.univ C ρ (VA.obsCross A R u I w v) ≫
      VA.toPoint (R := R) (sliceSupport A I K) (pt yy) (hmem yy))
    (fun z => by
      rw [Fintype.sum_unique]
      show (VA.toPoint (R := R) (sliceSupport A I K) (pt yy) (hmem yy)).f N
          ((VA.evalChains A.lab Finset.univ C ρ (VA.obsCross A R u I w v)).f N z) =
        (eI w * eJ v) • (VA.toPoint (R := R) (sliceSupport A I K) (pt yy) (hmem yy)).f N
          (ic.f N z)
      rw [eval_eq, map_smul]) (Φ o)
  have h2 : (HomologicalComplex.homologyMap
        (ic ≫ VA.toPoint (R := R) (sliceSupport A I K) (pt yy) (hmem yy)) N).hom (Φ o) =
      comp yy (HomologicalComplex.homologyMap ic N (Φ o)) := by
    have e3 := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp ic
      (VA.toPoint (R := R) (sliceSupport A I K) (pt yy) (hmem yy)) N) (Φ o)
    exact e3
  refine h1.trans ?_
  rw [Fintype.sum_unique]
  refine (congrArg (fun t => (eI w * eJ v) • t) h2).trans ?_
  show (eI w * eJ v) • comp yy (HomologicalComplex.homologyMap ic N (Φ o)) =
    cross yy (E yy w o ⊗ₜ[R] v)
  rw [incl_Φ, H_comp, κ_apply]
  have e4 : E yy w o = eI w • E yy w0 o := by
    conv_lhs => rw [genI w]
    rw [map_smul, LinearMap.smul_apply]
  refine Eq.trans (map_smul (cross yy) (eI w * eJ v) (E yy w0 o ⊗ₜ[R] v0)).symm ?_
  refine congrArg (cross yy) ?_
  rw [e4]
  conv_rhs => arg 3; rw [genJ v]
  rw [TensorProduct.smul_tmul_smul]

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint

end
