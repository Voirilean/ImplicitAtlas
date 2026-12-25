import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Deformation
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Result

/-!
# Point stalks of the supported two-chart cone

At a point `x` of `X` every term of the signed arrow is either acyclic or the pair of a manifold of
dimension `pairShift` with the complement of one point.
-/

open CategoryTheory CategoryTheory.Limits Set
open ImplicitAtlas ImplicitAtlas.PhaseOne ImplicitAtlas.Full.HA
open ImplicitAtlas.PhaseOne.PairModel

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.PairStalks

/-! ### Homological algebra -/

theorem elt_bij {ι : Type} {c : ComplexShape ι} {K L : HomologicalComplex (ModuleCat.{0} ℚ) c}
    (φ : K ⟶ L) (h i j : ι) (hh : c.prev i = h) (hj : c.next i = j)
    (Hs : ∀ b : L.X i, L.d i j b = 0 →
      ∃ s : K.X i, K.d i j s = 0 ∧ ∃ w : L.X h, b = φ.f i s + L.d h i w)
    (Hi : ∀ a : K.X i, K.d i j a = 0 → (∃ b : L.X h, L.d h i b = φ.f i a) →
      ∃ a' : K.X h, K.d h i a' = a) :
    Function.Bijective (HomologicalComplex.homologyMap φ i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (K.homologyπ i)) a
    rw [map_π, π_zero L h i hh, map_cyc] at ha
    rw [π_zero K h i hh]
    exact Hi _ (cyc_d K i j z) ha
  · intro y
    obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (L.homologyπ i)) y
    obtain ⟨s, hs, w, hw⟩ := Hs _ (cyc_d L i j b)
    obtain ⟨z, hz⟩ := lift_cyc K i j hj s hs
    refine ⟨K.homologyπ i z, ?_⟩
    rw [map_π, eq_comm, ← sub_eq_zero, ← map_sub, π_zero L h i hh]
    refine ⟨w, ?_⟩
    rw [map_sub, map_cyc, hz]
    exact eq_sub_of_add_eq' hw.symm

theorem homology_inj {K L : CC} (φ : K ⟶ L) (n : ℕ)
    (H : ∀ x : K.X n, K.d n ((ComplexShape.down ℕ).next n) x = 0 →
      (∃ w : L.X (n+1), L.d (n+1) n w = φ.f n x) → ∃ v : K.X (n+1), K.d (n+1) n v = x) :
    Function.Injective (HomologicalComplex.homologyMap φ n) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (K.homologyπ n)) a
  rw [map_π, π_zero L (n+1) n (ChainComplex.prev ℕ n), map_cyc] at ha
  rw [π_zero K (n+1) n (ChainComplex.prev ℕ n)]
  exact H _ (cyc_d K n _ z) ha

theorem regrade_map_injective (m : ℤ) {P Q : CC} (ψ : P ⟶ Q) (j : ℤ)
    (h : ∀ n : ℕ, m - (n : ℤ) = j → Function.Injective (HomologicalComplex.homologyMap ψ n)) :
    Function.Injective (HomologicalComplex.homologyMap ((chainRegrade m).map ψ) j) := by
  change Function.Injective
    (HomologicalComplex.homologyMap (HomologicalComplex.extendMap ψ (chainIndex m)) j)
  by_cases hj : ∃ n : ℕ, (chainIndex m).f n = j
  · obtain ⟨n, hn⟩ := hj
    have nat := HomologicalComplex.extendHomologyIso_hom_naturality ψ (chainIndex m) hn
    haveI : Mono (HomologicalComplex.homologyMap ψ n) :=
      (ModuleCat.mono_iff_injective _).mpr (h n hn)
    have e : HomologicalComplex.homologyMap (HomologicalComplex.extendMap ψ (chainIndex m)) j =
        (P.extendHomologyIso (chainIndex m) hn).hom ≫ HomologicalComplex.homologyMap ψ n ≫
          (Q.extendHomologyIso (chainIndex m) hn).inv := by
      rw [← Category.assoc, ← nat, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine (ModuleCat.mono_iff_injective _).mp ?_
    rw [e]
    infer_instance
  · have hP : IsZero ((P.extend (chainIndex m)).homology j) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        (P.extend_exactAt (chainIndex m) j (fun n hn => hj ⟨n, hn⟩))
    exact (ModuleCat.mono_iff_injective _).mp (hP.mono _)

instance chainRegrade_additive (m : ℤ) : (chainRegrade m).Additive where
  map_add {P Q f g} := by
    apply HomologicalComplex.hom_ext
    intro j
    change (HomologicalComplex.extendMap (f + g) (chainIndex m)).f j =
      (HomologicalComplex.extendMap f (chainIndex m)).f j +
        (HomologicalComplex.extendMap g (chainIndex m)).f j
    by_cases hj : ∃ n : ℕ, (chainIndex m).f n = j
    · obtain ⟨n, hn⟩ := hj
      rw [HomologicalComplex.extendMap_f _ _ hn, HomologicalComplex.extendMap_f _ _ hn,
        HomologicalComplex.extendMap_f _ _ hn]
      simp
    · exact (P.isZero_extend_X (chainIndex m) j (fun n hn => hj ⟨n, hn⟩)).eq_of_src _ _

/-- Vanishing of one cohomology group of a mapping cone. -/
theorem cone_vanish {F G : CochainComplex (ModuleCat.{0} ℚ) ℤ} (φ : F ⟶ G) (i : ℤ)
    (hS : ∀ a : F.X (i+1), F.d (i+1) (i+1+1) a = 0 →
      (∃ b : G.X i, G.d i (i+1) b = φ.f (i+1) a) → ∃ a' : F.X i, F.d i (i+1) a' = a)
    (hT : ∀ b : G.X i, G.d i (i+1) b = 0 → ∃ c : G.X (i-1), G.d (i-1) i c = b)
    (z : (CochainComplex.mappingCone φ).X i)
    (hz : (CochainComplex.mappingCone φ).d i (i+1) z = 0) :
    ∃ y : (CochainComplex.mappingCone φ).X (i-1),
      (CochainComplex.mappingCone φ).d (i-1) i y = z := by
  set a := (CochainComplex.mappingCone.fst φ).1.v i (i+1) rfl z with hadef
  set b := (CochainComplex.mappingCone.snd φ).v i i (add_zero i) z with hbdef
  have h1 : (CochainComplex.mappingCone.fst φ).1.v (i+1) (i+1+1) rfl
      ((CochainComplex.mappingCone φ).d i (i+1) z) = -(F.d (i+1) (i+1+1) a) := by
    have := ConcreteCategory.congr_hom
      (CochainComplex.mappingCone.d_fst_v φ i (i+1) (i+1+1) rfl rfl) z
    exact this
  have h2 : (CochainComplex.mappingCone.snd φ).v (i+1) (i+1) (add_zero _)
      ((CochainComplex.mappingCone φ).d i (i+1) z) = φ.f (i+1) a + G.d i (i+1) b := by
    have := ConcreteCategory.congr_hom
      (CochainComplex.mappingCone.d_snd_v φ i (i+1) rfl) z
    exact this
  rw [hz, map_zero] at h1 h2
  have ha : F.d (i+1) (i+1+1) a = 0 := neg_eq_zero.1 h1.symm
  have hb : G.d i (i+1) b = -(φ.f (i+1) a) := (neg_eq_of_add_eq_zero_right h2.symm).symm
  obtain ⟨a', ha'⟩ := hS a ha ⟨-b, by rw [map_neg, hb, neg_neg]⟩
  have hc : G.d i (i+1) (b + φ.f i a') = 0 := by
    rw [map_add, hb, ← elt_comm, ha', neg_add_cancel]
  obtain ⟨c, hc⟩ := hT _ hc
  refine ⟨-((CochainComplex.mappingCone.inl φ).v i (i-1) (by omega) a') +
    (CochainComplex.mappingCone.inr φ).f (i-1) c, ?_⟩
  have d1 : (CochainComplex.mappingCone φ).d (i-1) i
      ((CochainComplex.mappingCone.inl φ).v i (i-1) (by omega) a') =
      (CochainComplex.mappingCone.inr φ).f i (φ.f i a') -
        (CochainComplex.mappingCone.inl φ).v (i+1) i (by omega) a := by
    have := ConcreteCategory.congr_hom
      (CochainComplex.mappingCone.inl_v_d φ i (i-1) (i+1) (by omega) (by omega)) a'
    rw [← ha']
    exact this
  have d2 : (CochainComplex.mappingCone φ).d (i-1) i
      ((CochainComplex.mappingCone.inr φ).f (i-1) c) =
      (CochainComplex.mappingCone.inr φ).f i (G.d (i-1) i c) := by
    have := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_d φ (i-1) i) c
    exact this
  have tot : (CochainComplex.mappingCone.inl φ).v (i+1) i (by omega) a +
      (CochainComplex.mappingCone.inr φ).f i b = z := by
    have := ConcreteCategory.congr_hom (CochainComplex.mappingCone.id_X φ i (i+1) rfl) z
    exact this
  rw [map_add, map_neg, d1, d2, hc, map_add, ← tot]
  abel

/-- The comparison of one summand of the target with the cone, in degree zero. -/
theorem cone_stalk {W S T : CC} (m : ℤ) (φ : S ⟶ T) (κ : W ⟶ T)
    (hψ : QIso (biprod.desc κ φ)) (hS : ∀ n : ℕ, m - (n : ℤ) = 1 → Ex S n) :
    Function.Bijective (HomologicalComplex.homologyMap
      ((chainRegrade m).map κ ≫ CochainComplex.mappingCone.inr ((chainRegrade m).map φ)) 0) := by
  set Φ := (chainRegrade m).map φ with hΦ
  set Κ := (chainRegrade m).map κ with hΚ
  set Ψ := (chainRegrade m).map (biprod.desc κ φ) with hΨ
  set I₁ := (chainRegrade m).map (biprod.inl : W ⟶ W ⊞ S) with hI₁
  set I₂ := (chainRegrade m).map (biprod.inr : S ⟶ W ⊞ S) with hI₂
  set P₁ := (chainRegrade m).map (biprod.fst : W ⊞ S ⟶ W) with hP₁
  set P₂ := (chainRegrade m).map (biprod.snd : W ⊞ S ⟶ S) with hP₂
  have hΨbij : Function.Bijective (HomologicalComplex.homologyMap Ψ 0) :=
    regrade_map_bijective m _ 0 (fun n _ => hψ n)
  have e1 : I₁ ≫ Ψ = Κ := by rw [hI₁, hΨ, ← Functor.map_comp, biprod.inl_desc]
  have e2 : I₂ ≫ Ψ = Φ := by rw [hI₂, hΨ, ← Functor.map_comp, biprod.inr_desc]
  have p11 : I₁ ≫ P₁ = 𝟙 _ := by
    rw [hI₁, hP₁, ← Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]
  have p21 : I₂ ≫ P₁ = 0 := by rw [hI₂, hP₁, ← Functor.map_comp, biprod.inr_fst, Functor.map_zero]
  have tot : P₁ ≫ I₁ + P₂ ≫ I₂ = 𝟙 _ := by
    rw [hI₁, hI₂, hP₁, hP₂, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      biprod.total, CategoryTheory.Functor.map_id]
  have E1 : ∀ (i : ℤ) x, Ψ.f i (I₁.f i x) = Κ.f i x := fun i x =>
    congrArg (fun t : (chainRegrade m).obj W ⟶ (chainRegrade m).obj T => t.f i x) e1
  have E2 : ∀ (i : ℤ) x, Ψ.f i (I₂.f i x) = Φ.f i x := fun i x =>
    congrArg (fun t : (chainRegrade m).obj S ⟶ (chainRegrade m).obj T => t.f i x) e2
  refine elt_bij _ (-1) 0 1 (by simp) (by simp) (fun z hz => ?_) (fun l hl hw => ?_)
  · set a := (CochainComplex.mappingCone.fst Φ).1.v 0 1 (by norm_num) z with hadef
    set b := (CochainComplex.mappingCone.snd Φ).v 0 0 (add_zero 0) z with hbdef
    have h1 : (CochainComplex.mappingCone.fst Φ).1.v 1 2 (by norm_num)
        ((CochainComplex.mappingCone Φ).d 0 1 z) = -(((chainRegrade m).obj S).d 1 2 a) := by
      have := ConcreteCategory.congr_hom
        (CochainComplex.mappingCone.d_fst_v Φ 0 1 2 (by norm_num) (by norm_num)) z
      exact this
    have h2 : (CochainComplex.mappingCone.snd Φ).v 1 1 (add_zero _)
        ((CochainComplex.mappingCone Φ).d 0 1 z) =
        Φ.f 1 a + ((chainRegrade m).obj T).d 0 1 b := by
      have := ConcreteCategory.congr_hom
        (CochainComplex.mappingCone.d_snd_v Φ 0 1 (by norm_num)) z
      exact this
    rw [hz, map_zero] at h1 h2
    have ha : ((chainRegrade m).obj S).d 1 2 a = 0 := neg_eq_zero.1 h1.symm
    have hb : ((chainRegrade m).obj T).d 0 1 b = -(Φ.f 1 a) :=
      (neg_eq_of_add_eq_zero_right h2.symm).symm
    obtain ⟨a', ha'⟩ := regrade_boundary m S 0 1 2 (by norm_num) (by norm_num) hS a ha
    have hb' : ((chainRegrade m).obj T).d 0 1 (b + Φ.f 0 a') = 0 := by
      rw [map_add, hb, ← elt_comm, ha', neg_add_cancel]
    obtain ⟨u, hu, c, hc⟩ := elt_surj Ψ (-1) 0 1 (by simp) (by simp) hΨbij.2 _ hb'
    set l := P₁.f 0 u with hldef
    set s := P₂.f 0 u with hsdef
    have hl : ((chainRegrade m).obj W).d 0 1 l = 0 := by rw [hldef, ← elt_comm, hu, map_zero]
    have hs : ((chainRegrade m).obj S).d 0 1 s = 0 := by rw [hsdef, ← elt_comm, hu, map_zero]
    have hu' : I₁.f 0 l + I₂.f 0 s = u :=
      congrArg (fun t : (chainRegrade m).obj (W ⊞ S) ⟶ (chainRegrade m).obj (W ⊞ S) =>
        t.f 0 u) tot
    have hbc : b + Φ.f 0 a' = Κ.f 0 l + Φ.f 0 s + ((chainRegrade m).obj T).d (-1) 0 c := by
      rw [hc]
      congr 1
      conv_lhs => rw [← hu']
      rw [map_add, E1, E2]
    refine ⟨l, hl, (CochainComplex.mappingCone.inl Φ).v 0 (-1) (by norm_num) (s - a') +
      (CochainComplex.mappingCone.inr Φ).f (-1) c, ?_⟩
    have d1 : (CochainComplex.mappingCone Φ).d (-1) 0
        ((CochainComplex.mappingCone.inl Φ).v 0 (-1) (by norm_num) (s - a')) =
        (CochainComplex.mappingCone.inr Φ).f 0 (Φ.f 0 (s - a')) -
          (CochainComplex.mappingCone.inl Φ).v 1 0 (by norm_num)
            (((chainRegrade m).obj S).d 0 1 (s - a')) := by
      have := ConcreteCategory.congr_hom
        (CochainComplex.mappingCone.inl_v_d Φ 0 (-1) 1 (by norm_num) (by norm_num)) (s - a')
      exact this
    have d2 : (CochainComplex.mappingCone Φ).d (-1) 0
        ((CochainComplex.mappingCone.inr Φ).f (-1) c) =
        (CochainComplex.mappingCone.inr Φ).f 0 (((chainRegrade m).obj T).d (-1) 0 c) := by
      have := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_d Φ (-1) 0) c
      exact this
    have tz : (CochainComplex.mappingCone.inl Φ).v 1 0 (by norm_num) a +
        (CochainComplex.mappingCone.inr Φ).f 0 b = z := by
      have := ConcreteCategory.congr_hom (CochainComplex.mappingCone.id_X Φ 0 1 (by norm_num)) z
      exact this
    change z = (CochainComplex.mappingCone.inr Φ).f 0 (Κ.f 0 l) + _
    have hds : ((chainRegrade m).obj S).d 0 1 (s - a') = -a := by
      rw [map_sub, hs, ha', zero_sub]
    have hb2 : b = Κ.f 0 l + Φ.f 0 s + ((chainRegrade m).obj T).d (-1) 0 c - Φ.f 0 a' :=
      eq_sub_of_add_eq hbc
    rw [map_add, d1, d2, hds, ← tz, hb2]
    simp only [map_add, map_sub, map_neg]
    abel
  · obtain ⟨y, hy⟩ := hw
    change (CochainComplex.mappingCone Φ).d (-1) 0 y =
      (CochainComplex.mappingCone.inr Φ).f 0 (Κ.f 0 l) at hy
    set a := (CochainComplex.mappingCone.fst Φ).1.v (-1) 0 (by norm_num) y with hadef
    set b := (CochainComplex.mappingCone.snd Φ).v (-1) (-1) (add_zero _) y with hbdef
    have h1 : (CochainComplex.mappingCone.fst Φ).1.v 0 1 (by norm_num)
        ((CochainComplex.mappingCone Φ).d (-1) 0 y) = -(((chainRegrade m).obj S).d 0 1 a) := by
      have := ConcreteCategory.congr_hom
        (CochainComplex.mappingCone.d_fst_v Φ (-1) 0 1 (by norm_num) (by norm_num)) y
      exact this
    have h2 : (CochainComplex.mappingCone.snd Φ).v 0 0 (add_zero _)
        ((CochainComplex.mappingCone Φ).d (-1) 0 y) =
        Φ.f 0 a + ((chainRegrade m).obj T).d (-1) 0 b := by
      have := ConcreteCategory.congr_hom
        (CochainComplex.mappingCone.d_snd_v Φ (-1) 0 (by norm_num)) y
      exact this
    have k1 : (CochainComplex.mappingCone.fst Φ).1.v 0 1 (by norm_num)
        ((CochainComplex.mappingCone.inr Φ).f 0 (Κ.f 0 l)) = 0 := by
      have := ConcreteCategory.congr_hom
        (CochainComplex.mappingCone.inr_f_fst_v Φ 0 1 (by norm_num)) (Κ.f 0 l)
      exact this
    have k2 : (CochainComplex.mappingCone.snd Φ).v 0 0 (add_zero _)
        ((CochainComplex.mappingCone.inr Φ).f 0 (Κ.f 0 l)) = Κ.f 0 l := by
      have := ConcreteCategory.congr_hom (CochainComplex.mappingCone.inr_f_snd_v Φ 0) (Κ.f 0 l)
      exact this
    rw [hy, k1] at h1
    rw [hy, k2] at h2
    have ha : ((chainRegrade m).obj S).d 0 1 a = 0 := neg_eq_zero.1 h1.symm
    set u := I₁.f 0 l - I₂.f 0 a with hudef
    have hu : ((chainRegrade m).obj (W ⊞ S)).d 0 1 u = 0 := by
      rw [hudef, map_sub, ← elt_comm, ← elt_comm, hl, ha, map_zero, map_zero, sub_zero]
    have hΨu : ((chainRegrade m).obj T).d (-1) 0 b = Ψ.f 0 u := by
      rw [hudef, map_sub, E1, E2, h2]
      abel
    obtain ⟨u', hu'⟩ := elt_inj Ψ (-1) 0 1 (by simp) (by simp) hΨbij.1 u hu ⟨b, hΨu⟩
    refine ⟨P₁.f (-1) u', ?_⟩
    have q1 : P₁.f 0 (I₁.f 0 l) = l :=
      congrArg (fun t : (chainRegrade m).obj W ⟶ (chainRegrade m).obj W => t.f 0 l) p11
    have q2 : P₁.f 0 (I₂.f 0 a) = 0 :=
      congrArg (fun t : (chainRegrade m).obj S ⟶ (chainRegrade m).obj W => t.f 0 a) p21
    rw [← elt_comm, hu', hudef, map_sub, q1, q2, sub_zero]

theorem triv_biprod {P Q : CC} (hP : Triv P) (hQ : Triv Q) : Triv (P ⊞ Q) := by
  intro n x
  rw [← bi_total n x, hP n ((biprod.fst : P ⊞ Q ⟶ P).f n x),
    hQ n ((biprod.snd : P ⊞ Q ⟶ Q).f n x), map_zero, map_zero, add_zero]

/-! ### Transport of pair maps -/

theorem qiso_sets {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {A A' : Set Y}
    {B B' : Set Z} (hA : A = A') (hB : B = B') (j : C(Y, Z)) (h : MapsTo j A B)
    (h' : MapsTo j A' B') (H : QIso (pairMap ℚ A' B' j h')) : QIso (pairMap ℚ A B j h) := by
  subst hA hB
  exact H

theorem qiso_openEmb {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Z]
    (j : C(Y, Z)) (hj : Topology.IsOpenEmbedding j) (q : Y) {A : Set Y} {B : Set Z}
    (hA : A = {q}ᶜ) (hB : B = {j q}ᶜ) (h : MapsTo j A B) : QIso (pairMap ℚ A B j h) := by
  subst hA hB
  let κ : Y ≃ₜ range j := Homeomorph.ofIsEmbedding j hj.isEmbedding
  set A' : Set (range j) := {u | u.1 ∉ ({j q} : Set Z)} with hA'
  have h1 : MapsTo (⟨κ, κ.continuous⟩ : C(Y, range j)) {q}ᶜ A' := by
    intro y hy hc
    exact hy (hj.injective hc)
  have h2 : MapsTo (Full.HA.Impl.LocalExcision.incl (range j)) A' {j q}ᶜ := fun u hu => hu
  have q1 : QIso (pairMap ℚ {q}ᶜ A' ⟨κ, κ.continuous⟩ h1) :=
    qiso_homeo κ _ _ (fun y => not_congr hj.injective.eq_iff.symm) _ (fun _ => rfl) h1
  have q2 : QIso (pairMap ℚ A' {j q}ᶜ (Full.HA.Impl.LocalExcision.incl (range j)) h2) :=
    excision (range j) {j q} hj.isOpen_range isClosed_singleton
      (singleton_subset_iff.2 (mem_range_self q)) A' (fun _ => Iff.rfl) h2
  have e : pairMap ℚ {q}ᶜ {j q}ᶜ j h = pairMap ℚ {q}ᶜ A' ⟨κ, κ.continuous⟩ h1 ≫
      pairMap ℚ A' {j q}ᶜ (Full.HA.Impl.LocalExcision.incl (range j)) h2 := by
    rw [pairMap_comp]
    rfl
  rw [e]
  exact qiso_comp q1 q2

/-! ### The points of the charts over a point of the base -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ} (A : Atlas X Bool d)

/-- The point of the thickening `I` over a point of its footprint. -/
def footPt (I : Finset Bool) (b : A.charts.space ∅) (h : b ∈ A.charts.footprint ∅ I) :
    A.charts.space I :=
  ((A.transitions.psi ∅ I (Finset.empty_subset I)).symm ⟨b, h⟩).val

theorem foot_iff (I : Finset Bool) (b : A.charts.space ∅) (h : b ∈ A.charts.footprint ∅ I)
    (y : A.charts.space I) : Foot A.charts A.transitions ∅ I y b ↔ y = footPt A I b h := by
  constructor
  · rintro ⟨_, z, e⟩
    have : A.transitions.psi ∅ I (Finset.empty_subset I) ⟨y, z⟩ = ⟨b, h⟩ := Subtype.ext e
    rw [footPt, ← this, Homeomorph.symm_apply_apply]
  · rintro rfl
    exact ⟨Finset.empty_subset I,
      ((A.transitions.psi ∅ I (Finset.empty_subset I)).symm ⟨b, h⟩).property,
      congrArg Subtype.val ((A.transitions.psi ∅ I (Finset.empty_subset I)).apply_symm_apply ⟨b, h⟩)⟩

theorem foot_mem (I : Finset Bool) (b : A.charts.space ∅) (y : A.charts.space I)
    (h : Foot A.charts A.transitions ∅ I y b) : b ∈ A.charts.footprint ∅ I := by
  obtain ⟨_, z, e⟩ := h
  exact e ▸ (A.transitions.psi ∅ I _ ⟨y, z⟩).property

theorem footPt_zero (I : Finset Bool) (b : A.charts.space ∅) (h : b ∈ A.charts.footprint ∅ I)
    (a : ↥I) : A.charts.coord I a (footPt A I b h) = 0 :=
  ((A.transitions.psi ∅ I (Finset.empty_subset I)).symm ⟨b, h⟩).property a (by simp)

theorem foot_univ (b : A.charts.space ∅) : b ∈ A.charts.footprint ∅ Finset.univ ↔
    b ∈ A.charts.footprint ∅ {false} ∧ b ∈ A.charts.footprint ∅ {true} := by
  have h := A.valid.1.2.2.2.2.1 ∅ {false} {true} (Finset.empty_subset _) (Finset.empty_subset _)
  have e : ({false} : Finset Bool) ∪ {true} = Finset.univ := by decide
  rw [e] at h
  rw [← h]
  rfl

theorem foot_univ_le (i : Bool) (b : A.charts.space ∅)
    (h : b ∈ A.charts.footprint ∅ Finset.univ) : b ∈ A.charts.footprint ∅ {i} := by
  cases i
  · exact ((foot_univ A b).1 h).1
  · exact ((foot_univ A b).1 h).2

theorem leg_footPt (i : Bool) (b : A.charts.space ∅) (hp : b ∈ A.charts.footprint ∅ Finset.univ)
    (hi : b ∈ A.charts.footprint ∅ {i})
    (hz : footPt A Finset.univ b hp ∈ {z | pairCoord A (!i) z = 0}) :
    pairLeg A i ⟨footPt A Finset.univ b hp, hz⟩ = footPt A {i} b hi := by
  have h := (foot_iff A Finset.univ b hp (footPt A Finset.univ b hp)).2 rfl
  obtain ⟨y, h1, h2⟩ := (A.valid.1.2.1 ∅ {i} Finset.univ (Finset.empty_subset _)
    (Finset.subset_univ _) _ _).1 h
  rw [← (foot_iff A {i} b hi y).1 h2]
  have h3 := pairLeg_foot A i ⟨footPt A Finset.univ b hp, hz⟩
  obtain ⟨_, z, e⟩ := h1
  obtain ⟨_, z', e'⟩ := h3
  exact e'.symm.trans e

theorem over_point (I : Finset Bool) (x : X) (y : A.charts.space I) :
    over A I ⟨{x}, isCompact_singleton⟩ y ↔ Foot A.charts A.transitions ∅ I y (A.base x) := by
  constructor
  · rintro ⟨x', hx', h⟩
    rw [mem_singleton_iff.1 hx'] at h
    exact h
  · exact fun h => ⟨x, rfl, h⟩

/-! ### The complements of the five supports -/

variable (x : X)

theorem compl_one : (setOne A ⟨{x}, isCompact_singleton⟩)ᶜ =
    {y | pairCoord A false y.1.val = 0 ∧ y.2 = 0 ∧
      Foot A.charts A.transitions ∅ Finset.univ y.1.val (A.base x)} := by
  ext y
  change ¬ ((pairCoord A false y.1.val, y.2) ≠ (0 : _ × _) ∨
    ¬ over A Finset.univ ⟨{x}, isCompact_singleton⟩ y.1.val) ↔ _
  rw [not_or, not_not, not_not, over_point, Prod.mk_eq_zero, and_assoc]
  rfl

theorem compl_zero : (setZero A ⟨{x}, isCompact_singleton⟩)ᶜ =
    {y | y.1 = 0 ∧ pairCoord A true y.2.val = 0 ∧
      Foot A.charts A.transitions ∅ Finset.univ y.2.val (A.base x)} := by
  ext y
  change ¬ ((y.1, pairCoord A true y.2.val) ≠ (0 : _ × _) ∨
    ¬ over A Finset.univ ⟨{x}, isCompact_singleton⟩ y.2.val) ↔ _
  rw [not_or, not_not, not_not, over_point, Prod.mk_eq_zero, and_assoc]
  rfl

theorem compl_mid : (setMid A ⟨{x}, isCompact_singleton⟩)ᶜ =
    {m | m.val.1 = 0 ∧ Foot A.charts A.transitions ∅ Finset.univ m.val.2.2 (A.base x)} := by
  ext m
  change ¬ (m.val.1 ≠ 0 ∨ ¬ over A Finset.univ ⟨{x}, isCompact_singleton⟩ m.val.2.2) ↔ _
  rw [not_or, not_not, not_not, over_point]
  rfl

theorem compl_left : (setLeft A ⟨{x}, isCompact_singleton⟩)ᶜ =
    {y | outerCoord A false y.1 = 0 ∧ y.2 = 0 ∧
      Foot A.charts A.transitions ∅ {false} y.1 (A.base x)} := by
  ext y
  change ¬ ((outerCoord A false y.1, y.2) ≠ (0 : _ × _) ∨
    ¬ over A {false} ⟨{x}, isCompact_singleton⟩ y.1) ↔ _
  rw [not_or, not_not, not_not, over_point, Prod.mk_eq_zero, and_assoc]
  rfl

theorem compl_right : (setRight A ⟨{x}, isCompact_singleton⟩)ᶜ =
    {y | y.1 = 0 ∧ outerCoord A true y.2 = 0 ∧
      Foot A.charts A.transitions ∅ {true} y.2 (A.base x)} := by
  ext y
  change ¬ ((y.1, outerCoord A true y.2) ≠ (0 : _ × _) ∨
    ¬ over A {true} ⟨{x}, isCompact_singleton⟩ y.2) ↔ _
  rw [not_or, not_not, not_not, over_point, Prod.mk_eq_zero, and_assoc]
  rfl

theorem all_one (hp : A.base x ∉ A.charts.footprint ∅ Finset.univ)
    (y) : y ∈ setOne A ⟨{x}, isCompact_singleton⟩ := by
  by_contra hy
  have h : y ∈ (setOne A ⟨{x}, isCompact_singleton⟩)ᶜ := hy
  rw [compl_one] at h
  exact hp (foot_mem A _ _ _ h.2.2)

theorem all_zero (hp : A.base x ∉ A.charts.footprint ∅ Finset.univ)
    (y) : y ∈ setZero A ⟨{x}, isCompact_singleton⟩ := by
  by_contra hy
  have h : y ∈ (setZero A ⟨{x}, isCompact_singleton⟩)ᶜ := hy
  rw [compl_zero] at h
  exact hp (foot_mem A _ _ _ h.2.2)

theorem all_mid (hp : A.base x ∉ A.charts.footprint ∅ Finset.univ)
    (y) : y ∈ setMid A ⟨{x}, isCompact_singleton⟩ := by
  by_contra hy
  have h : y ∈ (setMid A ⟨{x}, isCompact_singleton⟩)ᶜ := hy
  rw [compl_mid] at h
  exact hp (foot_mem A _ _ _ h.2)

theorem all_left (hp : A.base x ∉ A.charts.footprint ∅ {false})
    (y) : y ∈ setLeft A ⟨{x}, isCompact_singleton⟩ := by
  by_contra hy
  have h : y ∈ (setLeft A ⟨{x}, isCompact_singleton⟩)ᶜ := hy
  rw [compl_left] at h
  exact hp (foot_mem A _ _ _ h.2.2)

theorem all_right (hp : A.base x ∉ A.charts.footprint ∅ {true})
    (y) : y ∈ setRight A ⟨{x}, isCompact_singleton⟩ := by
  by_contra hy
  have h : y ∈ (setRight A ⟨{x}, isCompact_singleton⟩)ᶜ := hy
  rw [compl_right] at h
  exact hp (foot_mem A _ _ _ h.2.2)

section Common

variable (hp : A.base x ∈ A.charts.footprint ∅ Finset.univ)

theorem zf : pairCoord A false (footPt A Finset.univ (A.base x) hp) = 0 :=
  footPt_zero A Finset.univ (A.base x) hp ⟨false, Finset.mem_univ _⟩

theorem zg : pairCoord A true (footPt A Finset.univ (A.base x) hp) = 0 :=
  footPt_zero A Finset.univ (A.base x) hp ⟨true, Finset.mem_univ _⟩

theorem set_one : setOne A ⟨{x}, isCompact_singleton⟩ =
    {(⟨footPt A Finset.univ (A.base x) hp, zg A x hp⟩, 0)}ᶜ := by
  rw [← compl_compl (setOne A ⟨{x}, isCompact_singleton⟩), compl_one]
  congr 1
  ext y
  rw [mem_setOf_eq, mem_singleton_iff, foot_iff A _ _ hp]
  constructor
  · rintro ⟨_, h2, h3⟩
    exact Prod.ext (Subtype.ext h3) h2
  · rintro rfl
    exact ⟨zf A x hp, rfl, rfl⟩

theorem set_zero : setZero A ⟨{x}, isCompact_singleton⟩ =
    {(0, ⟨footPt A Finset.univ (A.base x) hp, zf A x hp⟩)}ᶜ := by
  rw [← compl_compl (setZero A ⟨{x}, isCompact_singleton⟩), compl_zero]
  congr 1
  ext y
  rw [mem_setOf_eq, mem_singleton_iff, foot_iff A _ _ hp]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact Prod.ext h1 (Subtype.ext h3)
  · rintro rfl
    exact ⟨rfl, zg A x hp, rfl⟩

theorem set_mid : setMid A ⟨{x}, isCompact_singleton⟩ =
    (arc (pairCoord A false) (pairCoord A true) (footPt A Finset.univ (A.base x) hp))ᶜ := by
  rw [← compl_compl (setMid A ⟨{x}, isCompact_singleton⟩), compl_mid]
  congr 1
  ext m
  rw [mem_setOf_eq, foot_iff A _ _ hp]
  exact and_comm

end Common

theorem set_left (hl : A.base x ∈ A.charts.footprint ∅ {false}) :
    setLeft A ⟨{x}, isCompact_singleton⟩ = {(footPt A {false} (A.base x) hl, 0)}ᶜ := by
  rw [← compl_compl (setLeft A ⟨{x}, isCompact_singleton⟩), compl_left]
  congr 1
  ext y
  rw [mem_setOf_eq, mem_singleton_iff, foot_iff A _ _ hl]
  constructor
  · rintro ⟨_, h2, h3⟩
    exact Prod.ext h3 h2
  · rintro rfl
    exact ⟨footPt_zero A {false} (A.base x) hl ⟨false, by simp⟩, rfl, rfl⟩

theorem set_right (hr : A.base x ∈ A.charts.footprint ∅ {true}) :
    setRight A ⟨{x}, isCompact_singleton⟩ = {(0, footPt A {true} (A.base x) hr)}ᶜ := by
  rw [← compl_compl (setRight A ⟨{x}, isCompact_singleton⟩), compl_right]
  congr 1
  ext y
  rw [mem_setOf_eq, mem_singleton_iff, foot_iff A _ _ hr]
  constructor
  · rintro ⟨h1, _, h3⟩
    exact Prod.ext h1 h3
  · rintro rfl
    exact ⟨rfl, footPt_zero A {true} (A.base x) hr ⟨true, by simp⟩, rfl⟩

/-! ### Charts -/

theorem other_eq (i : Bool) (a : ↥(Finset.univ \ {i} : Finset Bool)) : a.val = !i := by
  obtain ⟨a, ha⟩ := a
  revert ha
  cases a <;> cases i <;> simp

def obsOther (k : Bool → ℕ) (i : Bool) : Obs k (Finset.univ \ {i}) ≃ₜ VFC.Rn (k (!i)) where
  toFun h := h ⟨!i, by cases i <;> decide⟩
  invFun v a := cast (by rw [other_eq i a]) v
  left_inv h := by
    funext a
    obtain ⟨a, ha⟩ := a
    obtain rfl : a = !i := other_eq i ⟨a, ha⟩
    rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hm : (!i) ∈ (Finset.univ \ {i} : Finset Bool) := by cases i <;> decide
    show Continuous fun h : (a : ↥(Finset.univ \ {i} : Finset Bool)) → VFC.Rn (k a.val) =>
      h ⟨!i, hm⟩
    exact continuous_apply _
  continuous_invFun := by
    refine continuous_pi fun a => ?_
    obtain ⟨a, ha⟩ := a
    obtain rfl : a = !i := other_eq i ⟨a, ha⟩
    exact continuous_id

theorem overlap_chart (hA : Proto A) (i : Bool) (p : A.charts.space Finset.univ)
    (hp : pairCoord A (!i) p = 0) :
    ∃ (m : ℕ) (e : PartialHomeomorph (A.charts.space Finset.univ)
        (VFC.Rn m × VFC.Rn (A.charts.dim (!i)))),
      p ∈ e.source ∧ ∀ z ∈ e.source, (e z).2 = pairCoord A (!i) z := by
  have hf := pairLeg_foot A i ⟨p, hp⟩
  have hr : pairLeg A i ⟨p, hp⟩ ∈ A.charts.reg {i} := by
    rw [hA.2 {i} (Finset.singleton_nonempty i)]
    trivial
  obtain ⟨_, m, _, e, hpe, he⟩ := A.valid.2.2.1 {i} Finset.univ p _ hf hr
  have hm : (!i) ∈ (Finset.univ \ {i} : Finset Bool) := by cases i <;> decide
  refine ⟨m, e.transHomeomorph ((Homeomorph.refl _).prodCongr (obsOther A.charts.dim i)), hpe, ?_⟩
  intro z hz
  change (e z).2 ⟨!i, hm⟩ = A.charts.coord Finset.univ ⟨!i, Finset.mem_univ _⟩ z
  exact he z hz ⟨!i, hm⟩

/-! ### The four maps of the signed arrow -/

theorem qiso_alpha (hA : Proto A) :
    QIso (relativeMap (setOne A ⟨{x}, isCompact_singleton⟩) (setMid A ⟨{x}, isCompact_singleton⟩)
      (atOne (pairCoord A false) (pairCoord A true)) (mapsTo_atOne A _)) := by
  rw [relativeMap_eq]
  by_cases hp : A.base x ∈ A.charts.footprint ∅ Finset.univ
  · haveI := A.charts.haus Finset.univ
    have hfp := zf A x hp
    have hgp := zg A x hp
    obtain ⟨m, e, hpe, he⟩ := overlap_chart A hA false _ hgp
    obtain ⟨m', e', hpe', he'⟩ := overlap_chart A hA true _ hfp
    have hm : MapsTo (atOne (pairCoord A false) (pairCoord A true))
        {(⟨footPt A Finset.univ (A.base x) hp, hgp⟩, 0)}ᶜ
        (arc (pairCoord A false) (pairCoord A true) (footPt A Finset.univ (A.base x) hp))ᶜ := by
      rw [← set_one A x hp, ← set_mid A x hp]
      exact mapsTo_atOne A _
    exact qiso_sets (set_one A x hp) (set_mid A x hp) _ _ hm
      (atOne_qiso _ _ _ hfp hgp e hpe he e' hpe' he' hm)
  · exact qiso_triv _ (triv_univ _ (all_one A x hp)) (triv_univ _ (all_mid A x hp))

theorem qiso_beta (hA : Proto A) :
    QIso (relativeMap (setZero A ⟨{x}, isCompact_singleton⟩) (setMid A ⟨{x}, isCompact_singleton⟩)
      (atZero (pairCoord A false) (pairCoord A true)) (mapsTo_atZero A _)) := by
  rw [relativeMap_eq]
  by_cases hp : A.base x ∈ A.charts.footprint ∅ Finset.univ
  · haveI := A.charts.haus Finset.univ
    have hfp := zf A x hp
    have hgp := zg A x hp
    obtain ⟨m, e, hpe, he⟩ := overlap_chart A hA false _ hgp
    obtain ⟨m', e', hpe', he'⟩ := overlap_chart A hA true _ hfp
    have hm : MapsTo (atZero (pairCoord A false) (pairCoord A true))
        {(0, ⟨footPt A Finset.univ (A.base x) hp, hfp⟩)}ᶜ
        (arc (pairCoord A false) (pairCoord A true) (footPt A Finset.univ (A.base x) hp))ᶜ := by
      rw [← set_zero A x hp, ← set_mid A x hp]
      exact mapsTo_atZero A _
    exact qiso_sets (set_zero A x hp) (set_mid A x hp) _ _ hm
      (atZero_qiso _ _ _ hfp hgp e hpe he e' hpe' he' hm)
  · exact qiso_triv _ (triv_univ _ (all_zero A x hp)) (triv_univ _ (all_mid A x hp))

theorem qiso_U (hx : A.base x ∈ A.charts.footprint ∅ {false} →
      A.base x ∈ A.charts.footprint ∅ Finset.univ) :
    QIso (relativeMap (setOne A ⟨{x}, isCompact_singleton⟩) (setLeft A ⟨{x}, isCompact_singleton⟩)
      (pairU A) (mapsTo_pairU A _)) := by
  rw [relativeMap_eq]
  by_cases hp : A.base x ∈ A.charts.footprint ∅ Finset.univ
  · haveI := A.charts.haus {false}
    have hgp := zg A x hp
    have hl := foot_univ_le A false _ hp
    refine qiso_openEmb (pairU A) ?_ (⟨footPt A Finset.univ (A.base x) hp, hgp⟩, 0)
      (set_one A x hp) ?_ _
    · exact (pairLeg_open A false).prodMap (Homeomorph.refl _).isOpenEmbedding
    · rw [set_left A x hl]
      congr 2
      exact Prod.ext (leg_footPt A false _ hp hl hgp).symm rfl
  · exact qiso_triv _ (triv_univ _ (all_one A x hp))
      (triv_univ _ (all_left A x (fun h => hp (hx h))))

theorem qiso_V (hx : A.base x ∈ A.charts.footprint ∅ {true} →
      A.base x ∈ A.charts.footprint ∅ Finset.univ) :
    QIso (relativeMap (setZero A ⟨{x}, isCompact_singleton⟩) (setRight A ⟨{x}, isCompact_singleton⟩)
      (pairV A) (mapsTo_pairV A _)) := by
  rw [relativeMap_eq]
  by_cases hp : A.base x ∈ A.charts.footprint ∅ Finset.univ
  · haveI := A.charts.haus {true}
    have hfp := zf A x hp
    have hr := foot_univ_le A true _ hp
    refine qiso_openEmb (pairV A) ?_ (0, ⟨footPt A Finset.univ (A.base x) hp, hfp⟩)
      (set_zero A x hp) ?_ _
    · exact (Homeomorph.refl _).isOpenEmbedding.prodMap (pairLeg_open A true)
    · rw [set_right A x hr]
      congr 2
      exact Prod.ext rfl (leg_footPt A true _ hp hr hfp).symm
  · exact qiso_triv _ (triv_univ _ (all_zero A x hp))
      (triv_univ _ (all_right A x (fun h => hp (hx h))))

/-! ### Concentration of the five terms -/

theorem ex_left (hA : Proto A) (n : ℕ) (hn : (n : ℤ) ≠ pairShift A) :
    Ex (relativeChains (setLeft A ⟨{x}, isCompact_singleton⟩)) n := by
  by_cases hl : A.base x ∈ A.charts.footprint ∅ {false}
  · haveI := A.charts.haus {false}
    have hq : Foot A.charts A.transitions {false} {false} (footPt A {false} (A.base x) hl)
        (footPt A {false} (A.base x) hl) := (A.valid.1.1 _ _ _).2 rfl
    have hr : footPt A {false} (A.base x) hl ∈ A.charts.reg {false} := by
      rw [hA.2 _ (Finset.singleton_nonempty _)]
      trivial
    obtain ⟨_, k, hk, e, hqe, _⟩ := A.valid.2.2.1 {false} {false} _ _ hq hr
    haveI : IsEmpty ↥(({false} : Finset Bool) \ {false}) :=
      ⟨fun a => (Finset.mem_sdiff.1 a.2).2 (Finset.mem_sdiff.1 a.2).1⟩
    have hdim : Module.finrank ℝ ((VFC.Rn k × Obs A.charts.dim ({false} \ {false})) ×
          VFC.Rn (A.charts.dim true)) =
        Module.finrank ℝ (VFC.Rn (k + A.charts.dim true)) := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype]
      simp
    let e2 := (e.prod (PartialHomeomorph.refl (VFC.Rn (A.charts.dim true)))).transHomeomorph
      (ContinuousLinearEquiv.ofFinrankEq hdim).toHomeomorph
    have hmem : (footPt A {false} (A.base x) hl, (0 : VFC.Rn (A.charts.dim true))) ∈ e2.source :=
      ⟨hqe, trivial⟩
    have key := ex_point _ e2 _ hmem n (by
      intro h
      apply hn
      rw [h]
      push_cast
      rw [hk, Finset.sum_singleton])
    exact (set_left A x hl).symm ▸ key
  · exact (triv_univ _ (all_left A x hl)).ex n

theorem ex_right (hA : Proto A) (n : ℕ) (hn : (n : ℤ) ≠ pairShift A) :
    Ex (relativeChains (setRight A ⟨{x}, isCompact_singleton⟩)) n := by
  by_cases hr' : A.base x ∈ A.charts.footprint ∅ {true}
  · haveI := A.charts.haus {true}
    have hq : Foot A.charts A.transitions {true} {true} (footPt A {true} (A.base x) hr')
        (footPt A {true} (A.base x) hr') := (A.valid.1.1 _ _ _).2 rfl
    have hr : footPt A {true} (A.base x) hr' ∈ A.charts.reg {true} := by
      rw [hA.2 _ (Finset.singleton_nonempty _)]
      trivial
    obtain ⟨_, k, hk, e, hqe, _⟩ := A.valid.2.2.1 {true} {true} _ _ hq hr
    haveI : IsEmpty ↥(({true} : Finset Bool) \ {true}) :=
      ⟨fun a => (Finset.mem_sdiff.1 a.2).2 (Finset.mem_sdiff.1 a.2).1⟩
    have hdim : Module.finrank ℝ (VFC.Rn (A.charts.dim false) ×
          (VFC.Rn k × Obs A.charts.dim ({true} \ {true}))) =
        Module.finrank ℝ (VFC.Rn (A.charts.dim false + k)) := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype]
      simp
    let e2 := ((PartialHomeomorph.refl (VFC.Rn (A.charts.dim false))).prod e).transHomeomorph
      (ContinuousLinearEquiv.ofFinrankEq hdim).toHomeomorph
    have hmem : ((0 : VFC.Rn (A.charts.dim false)), footPt A {true} (A.base x) hr') ∈ e2.source :=
      ⟨trivial, hqe⟩
    have key := ex_point _ e2 _ hmem n (by
      intro h
      apply hn
      rw [h]
      push_cast
      rw [hk, Finset.sum_singleton]
      unfold pairShift
      ring)
    exact (set_right A x hr').symm ▸ key
  · exact (triv_univ _ (all_right A x hr')).ex n

theorem ex_one (hA : Proto A) (n : ℕ) (hn : (n : ℤ) ≠ pairShift A) :
    Ex (relativeChains (setOne A ⟨{x}, isCompact_singleton⟩)) n := by
  by_cases hp : A.base x ∈ A.charts.footprint ∅ Finset.univ
  · exact ex_of_qiso (qiso_U A x (fun _ => hp)) n (ex_left A x hA n hn)
  · exact (triv_univ _ (all_one A x hp)).ex n

theorem ex_zero (hA : Proto A) (n : ℕ) (hn : (n : ℤ) ≠ pairShift A) :
    Ex (relativeChains (setZero A ⟨{x}, isCompact_singleton⟩)) n := by
  by_cases hp : A.base x ∈ A.charts.footprint ∅ Finset.univ
  · exact ex_of_qiso (qiso_V A x (fun _ => hp)) n (ex_right A x hA n hn)
  · exact (triv_univ _ (all_zero A x hp)).ex n

theorem ex_mid (hA : Proto A) (n : ℕ) (hn : (n : ℤ) ≠ pairShift A) :
    Ex (relativeChains (setMid A ⟨{x}, isCompact_singleton⟩)) n := by
  by_cases hp : A.base x ∈ A.charts.footprint ∅ Finset.univ
  · exact ex_of_qiso' (qiso_alpha A x hA) n (ex_one A x hA n hn)
  · exact (triv_univ _ (all_mid A x hp)).ex n

/-! ### The statement -/

theorem proved :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {d : ℤ}
    (A : Atlas X Bool d) (h : Proto A) (x : X),
    (∀ i : ℤ, i ≠ 0 → (pairModel A h).vanishes ⟨{x}, isCompact_singleton⟩ i) ∧
    (A.base x ∈ A.charts.footprint ∅ {false} →
      Function.Bijective (HomologicalComplex.homologyMap
        ((chainRegrade (pairShift A)).map
            (biprod.inl : relativeChains (PairModel.setLeft A ⟨{x}, isCompact_singleton⟩) ⟶
              PairModel.tgtK A ⟨{x}, isCompact_singleton⟩) ≫
          CochainComplex.mappingCone.inr
            (PairModel.arrowReg A ⟨{x}, isCompact_singleton⟩)) 0)) ∧
    (A.base x ∈ A.charts.footprint ∅ {true} →
      Function.Bijective (HomologicalComplex.homologyMap
        ((chainRegrade (pairShift A)).map
            ((biprod.inr : relativeChains (PairModel.setRight A ⟨{x}, isCompact_singleton⟩) ⟶
                biprod (relativeChains (PairModel.setMid A ⟨{x}, isCompact_singleton⟩))
                  (relativeChains (PairModel.setRight A ⟨{x}, isCompact_singleton⟩))) ≫
              (biprod.inr : biprod (relativeChains (PairModel.setMid A ⟨{x}, isCompact_singleton⟩))
                  (relativeChains (PairModel.setRight A ⟨{x}, isCompact_singleton⟩)) ⟶
                PairModel.tgtK A ⟨{x}, isCompact_singleton⟩)) ≫
          CochainComplex.mappingCone.inr
            (PairModel.arrowReg A ⟨{x}, isCompact_singleton⟩)) 0)) := by
  intro X _ _ _ d A hA x
  have hsrc : ∀ n : ℕ, (n : ℤ) ≠ pairShift A → Ex (srcK A ⟨{x}, isCompact_singleton⟩) n :=
    fun n hn => ex_biprod n (ex_one A x hA n hn) (ex_zero A x hA n hn)
  have htgt : ∀ n : ℕ, (n : ℤ) ≠ pairShift A → Ex (tgtK A ⟨{x}, isCompact_singleton⟩) n :=
    fun n hn => ex_biprod n (ex_left A x hA n hn)
      (ex_biprod n (ex_mid A x hA n hn) (ex_right A x hA n hn))
  have hinj : ∀ n, Function.Injective (HomologicalComplex.homologyMap
      (arrowK A ⟨{x}, isCompact_singleton⟩) n) := by
    intro n
    refine homology_inj _ n (fun y hy hw => ?_)
    obtain ⟨w, hw⟩ := hw
    by_cases hp : A.base x ∈ A.charts.footprint ∅ Finset.univ
    · exact arr_inj n (qiso_alpha A x hA) (qiso_V A x (fun _ => hp)) y hy w hw
    · have : Triv (srcK A ⟨{x}, isCompact_singleton⟩) :=
        triv_biprod (triv_univ _ (all_one A x hp)) (triv_univ _ (all_zero A x hp))
      exact ⟨0, by rw [map_zero]; exact (this n y).symm⟩
  refine ⟨fun i hi z hz => ?_, fun hl => ?_, fun hr => ?_⟩
  · refine cone_vanish (arrowReg A ⟨{x}, isCompact_singleton⟩) i (fun a ha hb => ?_)
      (fun b hb => ?_) z hz
    · by_cases h1 : i = -1
      · subst h1
        obtain ⟨b, hb⟩ := hb
        have := regrade_map_injective (pairShift A) (arrowK A ⟨{x}, isCompact_singleton⟩) 0
          (fun n _ => hinj n)
        exact elt_inj (arrowReg A ⟨{x}, isCompact_singleton⟩) (-1) 0 1 (by simp) (by simp) this
          a ha ⟨b, hb⟩
      · exact regrade_boundary (pairShift A) (srcK A ⟨{x}, isCompact_singleton⟩) i (i+1) (i+1+1)
          rfl rfl (fun n hn => hsrc n (by omega)) a ha
    · exact regrade_boundary (pairShift A) (tgtK A ⟨{x}, isCompact_singleton⟩) (i-1) i (i+1)
        (by omega) rfl (fun n hn => htgt n (by omega)) b hb
  · exact cone_stalk (pairShift A) (arrowK A ⟨{x}, isCompact_singleton⟩) biprod.inl
      (qiso_psiL (qiso_alpha A x hA)
        (qiso_V A x (fun ht => (foot_univ A _).2 ⟨hl, ht⟩)))
      (fun n hn => hsrc n (by omega))
  · exact cone_stalk (pairShift A) (arrowK A ⟨{x}, isCompact_singleton⟩)
      (biprod.inr ≫ biprod.inr)
      (qiso_psiR (qiso_U A x (fun hf => (foot_univ A _).2 ⟨hf, hr⟩))
        (qiso_beta A x hA))
      (fun n hn => hsrc n (by omega))

end ImplicitAtlas.Impl.Full.XP.Completion.PairStalks

end
