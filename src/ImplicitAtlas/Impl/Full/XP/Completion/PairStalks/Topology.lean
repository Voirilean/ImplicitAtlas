import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Prism
import ImplicitAtlas.Impl.Full.HA.LocalExcision.Basic
import ImplicitAtlas.Impl.Full.HA.PointHomology.Main
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Proof

/-!
# Topological inputs: excision around closed sets, the triple, deformations, point pairs
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.PairStalks

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem relativeMap_eq (A : Set X) (B : Set Y) (f : C(X,Y)) (hf : Set.MapsTo f A B) :
    relativeMap A B f hf = pairMap ℚ A B f hf := rfl

/-! ### Formal properties -/

theorem qiso_comp {K L M : CC} {f : K ⟶ L} {g : L ⟶ M} (hf : QIso f) (hg : QIso g) :
    QIso (f ≫ g) := fun n => by
  rw [HomologicalComplex.homologyMap_comp]
  exact (hg n).comp (hf n)

theorem qiso_right {K L M : CC} {f : K ⟶ L} {g : L ⟶ M} (hg : QIso g) (h : QIso (f ≫ g)) :
    QIso f := fun n => by
  have h' := h n
  rw [HomologicalComplex.homologyMap_comp] at h'
  exact (Function.Bijective.of_comp_iff' (hg n) _).1 h'

theorem qiso_left {K L M : CC} {f : K ⟶ L} {g : L ⟶ M} (hf : QIso f) (h : QIso (f ≫ g)) :
    QIso g := fun n => by
  have h' := h n
  rw [HomologicalComplex.homologyMap_comp] at h'
  exact (Function.Bijective.of_comp_iff _ (hf n)).1 h'

theorem qiso_of_isIso {K L : CC} (f : K ⟶ L) [IsIso f] : QIso f := fun n => by
  have : IsIso (HomologicalComplex.homologyMap f n) := by
    refine ⟨HomologicalComplex.homologyMap (inv f) n, ?_, ?_⟩
    · rw [← HomologicalComplex.homologyMap_comp, IsIso.hom_inv_id,
        HomologicalComplex.homologyMap_id]
    · rw [← HomologicalComplex.homologyMap_comp, IsIso.inv_hom_id,
        HomologicalComplex.homologyMap_id]
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

theorem qiso_homeo (h : X ≃ₜ Y) (A : Set X) (B : Set Y) (hAB : ∀ x, x ∈ A ↔ h x ∈ B)
    (f : C(X,Y)) (hfh : ∀ x, f x = h x) (hf : Set.MapsTo f A B) : QIso (pairMap ℚ A B f hf) := by
  let g : C(Y,X) := ⟨h.symm, h.symm.continuous⟩
  have hg : Set.MapsTo g B A := fun y hy => (hAB _).2 (by
    change h (h.symm y) ∈ B
    rwa [h.apply_symm_apply])
  have h1 : g.comp f = ContinuousMap.id X := ContinuousMap.ext fun x => by
    change h.symm (f x) = x
    rw [hfh, h.symm_apply_apply]
  have h2 : f.comp g = ContinuousMap.id Y := ContinuousMap.ext fun y => by
    change f (h.symm y) = y
    rw [hfh, h.apply_symm_apply]
  have e1 : pairMap ℚ A B f hf ≫ pairMap ℚ B A g hg = 𝟙 _ := by
    rw [pairMap_comp]
    convert pairMap_id ℚ A (fun _ hx => hx) using 1
    congr 1
  have e2 : pairMap ℚ B A g hg ≫ pairMap ℚ A B f hf = 𝟙 _ := by
    rw [pairMap_comp]
    convert pairMap_id ℚ B (fun _ hx => hx) using 1
    congr 1
  haveI : IsIso (pairMap ℚ A B f hf) := ⟨pairMap ℚ B A g hg, e1, e2⟩
  exact qiso_of_isIso _

theorem homologyMap_pair_congr {A : Set X} {B : Set Y} (n : ℕ) {f f' : C(X,Y)} (e : f = f')
    (hf : Set.MapsTo f A B) (hf' : Set.MapsTo f' A B) :
    HomologicalComplex.homologyMap (pairMap ℚ A B f hf) n =
      HomologicalComplex.homologyMap (pairMap ℚ A B f' hf') n := by
  subst e
  rfl

/-- A deformation retraction of pairs induces isomorphisms. -/
theorem qiso_equiv {A : Set X} {B : Set Y} (f : C(X,Y)) (g : C(Y,X)) (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g B A) (hgf : ∀ x, g (f x) = x) (H : C(Y × unitInterval, Y))
    (H0 : ∀ y, H (y, 0) = y) (H1 : ∀ y, H (y, 1) = f (g y)) (hH : ∀ y ∈ B, ∀ t, H (y, t) ∈ B) :
    QIso (pairMap ℚ A B f hf) := by
  intro n
  have e1 : HomologicalComplex.homologyMap (pairMap ℚ A B f hf) n ≫
      HomologicalComplex.homologyMap (pairMap ℚ B A g hg) n = 𝟙 _ := by
    have hid : Set.MapsTo (ContinuousMap.id X) A A := fun _ hx => hx
    have h1 : g.comp f = ContinuousMap.id X := ContinuousMap.ext hgf
    rw [← HomologicalComplex.homologyMap_comp, pairMap_comp,
      homologyMap_pair_congr n h1 (hg.comp hf) hid, pairMap_id, HomologicalComplex.homologyMap_id]
  have e2 : HomologicalComplex.homologyMap (pairMap ℚ B A g hg) n ≫
      HomologicalComplex.homologyMap (pairMap ℚ A B f hf) n = 𝟙 _ := by
    have hid : Set.MapsTo (ContinuousMap.id Y) B B := fun _ hx => hx
    rw [← HomologicalComplex.homologyMap_comp, pairMap_comp,
      ← pairMap_homotopy ℚ B B n H (ContinuousMap.id Y) (f.comp g) (fun y => (H0 y).symm)
        (fun y => (H1 y).symm) hH hid (hf.comp hg), pairMap_id, HomologicalComplex.homologyMap_id]
  have : IsIso (HomologicalComplex.homologyMap (pairMap ℚ A B f hf) n) :=
    ⟨_, e1, e2⟩
  exact (ConcreteCategory.isIso_iff_bijective _).mp this

theorem triv_univ (A : Set X) (hA : ∀ x, x ∈ A) : Triv (singularPair ℚ A) := by
  intro n x
  obtain ⟨c, rfl⟩ := proj_surjective ℚ A n x
  rw [proj_eq_zero]
  refine chain_induction ℚ n (P := fun c => c ∈ supp ℚ A n) (zero_mem _)
    (fun x y hx hy => add_mem hx hy) (fun σ r => ?_) c
  exact single_mem_supp ℚ (fun y _ => hA y) r

/-- A deformation of a pair into its subspace makes the relative homology vanish. -/
theorem ex_of_deform (A : Set X) (H : C(X × unitInterval, X)) (H0 : ∀ x, H (x, 0) = x)
    (H1 : ∀ x, H (x, 1) ∈ A) (hH : ∀ x ∈ A, ∀ t, H (x, t) ∈ A) (n : ℕ) :
    Ex (singularPair ℚ A) n := by
  let r' : C(X, A) := ⟨fun x => ⟨H (x, 1), H1 x⟩,
    (H.continuous.comp (continuous_id.prod_mk continuous_const)).subtype_mk _⟩
  have h1 : Set.MapsTo r' A (Set.univ : Set A) := fun _ _ => Set.mem_univ _
  have h2 : Set.MapsTo (incl A) (Set.univ : Set A) A := fun y _ => y.2
  have hid : Set.MapsTo (ContinuousMap.id X) A A := fun _ hx => hx
  have e : HomologicalComplex.homologyMap (pairMap ℚ A A (ContinuousMap.id X) hid) n =
      HomologicalComplex.homologyMap (pairMap ℚ A Set.univ r' h1) n ≫
        HomologicalComplex.homologyMap (pairMap ℚ Set.univ A (incl A) h2) n := by
    rw [← HomologicalComplex.homologyMap_comp, pairMap_comp]
    refine pairMap_homotopy ℚ A A n H _ _ (fun x => (H0 x).symm) (fun x => ?_) hH _ _
    rfl
  have hz : IsZero ((singularPair ℚ (Set.univ : Set A)).homology n) :=
    (ex_iff _ n).1 ((triv_univ _ (fun _ => Set.mem_univ _)).ex n)
  rw [ex_iff, IsZero.iff_id_eq_zero, ← HomologicalComplex.homologyMap_id,
    ← pairMap_id ℚ A hid, e, hz.eq_of_tgt (HomologicalComplex.homologyMap
      (pairMap ℚ A Set.univ r' h1) n) 0, zero_comp]

/-- Excision: an open neighbourhood of a closed set computes the relative homology of its
complement. -/
theorem excision (U F : Set X) (hU : IsOpen U) (hF : IsClosed F) (hFU : F ⊆ U)
    (A' : Set U) (hA' : ∀ u : U, u ∈ A' ↔ u.1 ∉ F) (hf : Set.MapsTo (incl U) A' Fᶜ) :
    QIso (pairMap ℚ A' Fᶜ (incl U) hf) := by
  intro n
  let R := ℚ
  let A : Set X := Fᶜ
  have hA : (Subtype.val ⁻¹' A : Set U) = A' := by
    ext u
    exact (hA' u).symm
  let 𝒰 : Bool → Set X := fun k => bif k then U else A
  have hopen : ∀ k, IsOpen (𝒰 k) := by
    intro k
    cases k
    · exact hF.isOpen_compl
    · exact hU
  have hcov : ∀ x : X, ∃ k, x ∈ 𝒰 k := by
    intro x
    by_cases h : x ∈ F
    · exact ⟨true, hFU h⟩
    · exact ⟨false, h⟩
  let Small (m : ℕ) : Submodule R (singularChain R X m) :=
    Submodule.span R {y : singularChain R X m | ∃ σ : C(stdSimplex m, X),
      (∃ k, Set.range σ ⊆ 𝒰 k) ∧ y = Finsupp.single σ (1 : R)}
  have hsmall (m : ℕ) (k : Bool) : supp R (𝒰 k) m ≤ Small m :=
    supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨k, hσ⟩, rfl⟩
  have hU' (m : ℕ) (e : singularChain R U m) : push R m (incl U) e ∈ Small m :=
    hsmall m true (push_mem_supp R U m e)
  have hdecomp (m : ℕ) (s : singularChain R X m) (hs : s ∈ Small m) :
      ∃ e : singularChain R U m, ∃ t ∈ supp R A m, s = push R m (incl U) e + t := by
    have hle : Small m ≤ LinearMap.range (push R m (incl U)) ⊔ supp R A m := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨σ, ⟨k, hk⟩, rfl⟩
      cases k
      · exact Submodule.mem_sup_right (single_mem_supp R hk 1)
      · exact Submodule.mem_sup_left (supp_le_range R U m (single_mem_supp R hk 1))
    obtain ⟨y, ⟨e, rfl⟩, t, ht, h⟩ := Submodule.mem_sup.mp (hle hs)
    exact ⟨e, t, ht, h.symm⟩
  have hφ (m : ℕ) (e : singularChain R U m) :
      (pairMap R A' A (incl U) hf).f m ((singularPairProj R A').f m e) =
        (singularPairProj R A).f m (push R m (incl U) e) :=
    congrArg (fun g : (singularFunctor R).obj (TopCat.of ↥U) ⟶ singularPair R A => g.f m e)
      (pairMap_proj R A' A (incl U) hf)
  change Function.Bijective (HomologicalComplex.homologyMap (pairMap R A' A (incl U) hf) n)
  apply homology_bijective
  · intro y hy
    obtain ⟨c, rfl⟩ := proj_surjective R A n y
    cases n with
    | zero =>
      have hc : c ∈ Small 0 := by
        refine chain_induction R 0 (P := fun c => c ∈ Small 0) (zero_mem _)
          (fun x y hx hy => add_mem hx hy) (fun σ r => ?_) c
        rw [single_eq_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
        obtain ⟨k, hk⟩ := hcov (σ (Classical.choice (show Nonempty (Pt 0) from
          ⟨⟨fun _ => 1, by
            change (∑ _j : Fin 1, (1 : NNReal)) = 1
            simp⟩⟩)))
        refine ⟨σ, ⟨k, ?_⟩, rfl⟩
        rintro x ⟨t, rfl⟩
        rw [point_zero t]
        exact hk
      obtain ⟨e, t, ht, rfl⟩ := hdecomp 0 c hc
      refine ⟨(singularPairProj R A').f 0 e, ?_, 0, ?_⟩
      · have h0 : (singularPair R A').d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
          (singularPair R A').shape _ _ (by simp)
        rw [h0]
        rfl
      · rw [map_zero, hφ, map_add, (proj_eq_zero R A 0 t).mpr ht, add_zero, sub_self]
    | succ m =>
      have hnext : (ComplexShape.down ℕ).next (m+1) = m := ChainComplex.next_nat_succ m
      rw [hnext] at hy ⊢
      rw [proj_d, proj_eq_zero] at hy
      obtain ⟨s, hs, b, hc⟩ := smallSimplices_boundary R X Bool 𝒰 hopen hcov m c
        (hsmall m false hy)
      change c = s + bd R (m+1) b at hc
      obtain ⟨e, t, ht, hs'⟩ := hdecomp (m+1) s hs
      refine ⟨(singularPairProj R A').f (m+1) e, ?_, (singularPairProj R A).f (m+2) b, ?_⟩
      · rw [proj_d, proj_eq_zero, ← hA]
        apply supp_reflect
        rw [← push_bd]
        have e1 : push R (m+1) (incl U) e = c - bd R (m+1) b - t := by
          rw [hc, hs']; abel
        rw [e1, map_sub, map_sub, bd_bd, sub_zero]
        exact sub_mem hy (bd_mem_supp R ht)
      · rw [proj_d, hφ, ← map_sub]
        have e1 : c - push R (m+1) (incl U) e = bd R (m+1) b + t := by
          rw [hc, hs']; abel
        rw [e1, map_add, (proj_eq_zero R A (m+1) t).mpr ht, add_zero]
  · intro x _ hw
    obtain ⟨e, rfl⟩ := proj_surjective R A' n x
    obtain ⟨w, hw⟩ := hw
    obtain ⟨b, rfl⟩ := proj_surjective R A (n+1) w
    rw [proj_d, hφ, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have hb : bd R n b ∈ Small n := by
      have e1 : bd R n b = push R n (incl U) e + (bd R n b - push R n (incl U) e) := by abel
      rw [e1]
      exact add_mem (hU' n e) (hsmall n false hw)
    obtain ⟨s, hs, b', hb'⟩ := smallSimplices_boundary R X Bool 𝒰 hopen hcov n b hb
    change b = s + bd R (n+1) b' at hb'
    obtain ⟨f, r, hr, hs'⟩ := hdecomp (n+1) s hs
    refine ⟨(singularPairProj R A').f (n+1) f, ?_⟩
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero, ← hA]
    apply supp_reflect
    have e1 : bd R n b = push R n (incl U) (bd R n f) + bd R n r := by
      rw [hb', map_add, bd_bd, add_zero, hs', map_add, push_bd]
    have e2 : push R n (incl U) (bd R n f - e) =
        (bd R n b - push R n (incl U) e) - bd R n r := by
      rw [map_sub, e1]; abel
    rw [e2]
    exact sub_mem hw (bd_mem_supp R hr)

/-- The triple: if the pair \`(X, S)\` is acyclic then \`(S, B) → (X, B)\` is an isomorphism. -/
theorem triple (S B : Set X) (hBS : B ⊆ S) (A : Set S) (hA : ∀ u : S, u ∈ A ↔ u.1 ∈ B)
    (hf : Set.MapsTo (incl S) A B) (hac : ∀ n, Ex (singularPair ℚ S) n) :
    QIso (pairMap ℚ A B (incl S) hf) := by
  intro n
  have hAe : (Subtype.val ⁻¹' B : Set S) = A := by
    ext u
    exact (hA u).symm
  have hmono (m : ℕ) : supp ℚ B m ≤ supp ℚ S m :=
    Finsupp.supported_mono fun σ hσ => Set.Subset.trans hσ hBS
  have hφ (m : ℕ) (e : singularChain ℚ S m) :
      (pairMap ℚ A B (incl S) hf).f m ((singularPairProj ℚ A).f m e) =
        (singularPairProj ℚ B).f m (push ℚ m (incl S) e) :=
    congrArg (fun g : (singularFunctor ℚ).obj (TopCat.of ↥S) ⟶ singularPair ℚ B => g.f m e)
      (pairMap_proj ℚ A B (incl S) hf)
  have h0 (C : Type) [TopologicalSpace C] (T : Set C) :
      (singularPair ℚ T).d 0 ((ComplexShape.down ℕ).next 0) = 0 :=
    (singularPair ℚ T).shape _ _ (by simp)
  apply homology_bijective
  · intro y hy
    obtain ⟨c, rfl⟩ := proj_surjective ℚ B n y
    have h1 : (singularPair ℚ S).d n ((ComplexShape.down ℕ).next n)
        ((singularPairProj ℚ S).f n c) = 0 := by
      cases n with
      | zero =>
        rw [h0]
        rfl
      | succ m =>
        rw [ChainComplex.next_nat_succ] at hy ⊢
        rw [proj_d, proj_eq_zero] at hy ⊢
        exact hmono m hy
    obtain ⟨b', hb'⟩ := hac n _ h1
    obtain ⟨b, rfl⟩ := proj_surjective ℚ S (n+1) b'
    rw [proj_d, eq_comm, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hb'
    obtain ⟨e, he⟩ := supp_le_range ℚ S n hb'
    refine ⟨(singularPairProj ℚ A).f n e, ?_, (singularPairProj ℚ B).f (n+1) b, ?_⟩
    · cases n with
      | zero =>
        rw [h0]
        rfl
      | succ m =>
        rw [ChainComplex.next_nat_succ] at hy ⊢
        rw [proj_d, proj_eq_zero] at hy ⊢
        rw [← hAe]
        apply supp_reflect
        rw [← push_bd, he, map_sub, bd_bd, sub_zero]
        exact hy
    · rw [proj_d, hφ, ← map_sub, he, sub_sub_cancel]
  · intro x hx hw
    obtain ⟨e, rfl⟩ := proj_surjective ℚ A n x
    obtain ⟨w, hw⟩ := hw
    obtain ⟨c, rfl⟩ := proj_surjective ℚ B (n+1) w
    rw [proj_d, hφ, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hw
    have h1 : (singularPair ℚ S).d (n+1) n ((singularPairProj ℚ S).f (n+1) c) = 0 := by
      rw [proj_d, proj_eq_zero]
      have e1 : bd ℚ n c = push ℚ n (incl S) e + (bd ℚ n c - push ℚ n (incl S) e) := by abel
      rw [e1]
      exact add_mem (push_mem_supp ℚ S n e) (hmono n hw)
    obtain ⟨d', hd'⟩ := hac (n+1) _ (by rw [ChainComplex.next_nat_succ]; exact h1)
    obtain ⟨b, rfl⟩ := proj_surjective ℚ S (n+2) d'
    rw [proj_d, eq_comm, ← sub_eq_zero, ← map_sub, proj_eq_zero] at hd'
    obtain ⟨g, hg⟩ := supp_le_range ℚ S (n+1) hd'
    refine ⟨(singularPairProj ℚ A).f (n+1) g, ?_⟩
    rw [proj_d, ← sub_eq_zero, ← map_sub, proj_eq_zero, ← hAe]
    apply supp_reflect
    have e2 : push ℚ n (incl S) (bd ℚ n g) = bd ℚ n c := by
      rw [← push_bd, hg, map_sub, bd_bd, sub_zero]
    rw [map_sub, e2]
    exact hw

/-- The homology of a point pair in a manifold vanishes outside the dimension. -/
theorem ex_point [T2Space X] (m : ℕ) (e : PartialHomeomorph X (EuclideanSpace ℝ (Fin m))) (q : X)
    (hq : q ∈ e.source) (n : ℕ) (hn : n ≠ m) : Ex (singularPair ℚ ({q}ᶜ : Set X)) n := by
  have h : Subsingleton (pointH ℚ (e q) n) := by
    by_cases hm : m = 0
    · subst hm
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      have hex : Ex (singularPair ℚ ({e q}ᶜ : Set (EuclideanSpace ℝ (Fin 0)))) (j+1) := by
        intro x hx
        obtain ⟨c, rfl⟩ := proj_surjective ℚ _ (j+1) x
        rw [ChainComplex.next_nat_succ] at hx
        rw [proj_d, proj_eq_zero] at hx
        have h0 : ({e q}ᶜ : Set (EuclideanSpace ℝ (Fin 0))) = ∅ := by
          ext y
          simp [Subsingleton.elim y (e q)]
        rw [h0] at hx
        have hbd : bd ℚ j c = 0 := PointHomology.InSet_empty ℚ hx
        have huniv : c ∈ PointHomology.InSet ℚ (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) (j+1) :=
          (PointHomology.mem_InSet ℚ c).2 fun _ _ => Set.subset_univ _
        obtain ⟨t, _, ht⟩ := PointHomology.acyclic_red ℚ (p := e q)
          (starConvex_univ (𝕜 := ℝ) (e q)) (j+1) c huniv hbd
        exact ⟨(singularPairProj ℚ _).f (j+2) t, by rw [proj_d, ht]⟩
      rw [ex_iff] at hex
      refine ⟨fun a b => ?_⟩
      have h0 := hex.eq_of_src (𝟙 _) 0
      have e : ∀ c : pointH ℚ (e q) (j+1), c = 0 := fun c =>
        congrArg (fun g : (singularPair ℚ ({e q}ᶜ : Set (EuclideanSpace ℝ (Fin 0)))).homology
          (j+1) ⟶ _ => g c) h0
      rw [e a, e b]
    · haveI : NeZero m := ⟨hm⟩
      exact (((ImplicitAtlas.Full.XP.local_models_proved ℚ m).1 (e q)).2 n hn)
  have h' : Subsingleton (pointH ℚ q n) :=
    (pointTransport ℚ (pointExcision ℚ) e q hq n).toEquiv.subsingleton
  rw [ex_iff]
  exact @ModuleCat.isZero_of_subsingleton _ _ _ h'

end ImplicitAtlas.Impl.Full.XP.Completion.PairStalks

end
