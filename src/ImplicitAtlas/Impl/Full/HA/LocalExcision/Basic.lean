import ImplicitAtlas.Specs.Full.HA.PointTransport
import ImplicitAtlas.Impl.Full.HA.SmallChains.Main

/-!
# Excision for point local homology (Pardon A.6.2; Hatcher, Theorem 2.20)

For a Hausdorff space `Z`, an open set `U` and `z ∈ U`, the inclusion induces bijections
`H_n(U, U ∖ z; R) → H_n(Z, Z ∖ z; R)`.

The proof applies the small simplices theorem to the open cover `Z = U ∪ (Z ∖ z)`.  Relative chains
are chains modulo the chains supported in the subspace, so it suffices to modify representatives:
a chain of `Z` with boundary away from `z` is, modulo boundaries and chains away from `z`, a chain
of `U`, and similarly for a primitive.
-/

open CategoryTheory CategoryTheory.Limits
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Full.HA.Impl.LocalExcision

/-! ## Homology of chain complexes of modules through representatives -/

section Homology

variable {R : Type} [CommRing R]

theorem lift_cycle (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (x : K.X n)
    (hx : K.d n ((ComplexShape.down ℕ).next n) x = 0) : ∃ z : K.cycles n, K.iCycles n z = x := by
  let S := ShortComplex.mk (K.iCycles n) (K.d n ((ComplexShape.down ℕ).next n))
    (K.iCycles_d n _)
  exact (ShortComplex.moduleCat_exact_iff S).mp
    (S.exact_of_f_is_kernel (K.cyclesIsKernel n _ rfl)) x hx

theorem homologyπ_eq_zero (K : ChainComplex (ModuleCat.{0} R) ℕ) (n : ℕ) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ b : K.X (n+1), K.d (n+1) n b = K.iCycles n z := by
  let S := ShortComplex.mk (K.toCycles (n+1) n) (K.homologyπ n)
    (K.toCycles_comp_homologyπ (n+1) n)
  have hi (b : K.X (n+1)) : K.iCycles n (K.toCycles (n+1) n b) = K.d (n+1) n b :=
    congrArg (fun f : K.X (n+1) ⟶ K.X n => f b) (K.toCycles_i (n+1) n)
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp
      (S.exact_of_g_is_cokernel (K.homologyIsCokernel (n+1) n (ChainComplex.prev ℕ n))) z h
    change K.toCycles (n+1) n b = z at hb
    exact ⟨b, by rw [← hb, hi]⟩
  · rintro ⟨b, hb⟩
    have hz : K.toCycles (n+1) n b = z :=
      (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (K.iCycles n)) ((hi b).trans hb)
    rw [← hz]
    exact congrArg (fun f : K.X (n+1) ⟶ K.homology n => f b)
      (K.toCycles_comp_homologyπ (n+1) n)

theorem homology_bijective {K L : ChainComplex (ModuleCat.{0} R) ℕ} (φ : K ⟶ L) (n : ℕ)
    (hsurj : ∀ y : L.X n, L.d n ((ComplexShape.down ℕ).next n) y = 0 →
      ∃ x : K.X n, K.d n ((ComplexShape.down ℕ).next n) x = 0 ∧
        ∃ w : L.X (n+1), L.d (n+1) n w = y - φ.f n x)
    (hinj : ∀ x : K.X n, K.d n ((ComplexShape.down ℕ).next n) x = 0 →
      (∃ w : L.X (n+1), L.d (n+1) n w = φ.f n x) → ∃ v : K.X (n+1), K.d (n+1) n v = x) :
    Function.Bijective (HomologicalComplex.homologyMap φ n) := by
  have nat (z : K.cycles n) : HomologicalComplex.homologyMap φ n (K.homologyπ n z) =
      L.homologyπ n (HomologicalComplex.cyclesMap φ n z) :=
    congrArg (fun g : K.cycles n ⟶ L.homology n => g z)
      (HomologicalComplex.homologyπ_naturality φ n)
  have iN (z : K.cycles n) : L.iCycles n (HomologicalComplex.cyclesMap φ n z) =
      φ.f n (K.iCycles n z) :=
    congrArg (fun g : K.cycles n ⟶ L.X n => g z) (HomologicalComplex.cyclesMap_i φ n)
  constructor
  · apply (injective_iff_map_eq_zero (HomologicalComplex.homologyMap φ n).hom).mpr
    intro a ha
    obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (K.homologyπ n)) a
    change HomologicalComplex.homologyMap φ n (K.homologyπ n z) = 0 at ha
    rw [nat, homologyπ_eq_zero] at ha
    obtain ⟨w, hw⟩ := ha
    rw [iN] at hw
    have hx : K.d n ((ComplexShape.down ℕ).next n) (K.iCycles n z) = 0 :=
      congrArg (fun g : K.cycles n ⟶ K.X _ => g z) (K.iCycles_d n _)
    obtain ⟨v, hv⟩ := hinj _ hx ⟨w, hw⟩
    exact (homologyπ_eq_zero K n z).mpr ⟨v, hv⟩
  · intro b
    obtain ⟨y, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
      (inferInstance : Epi (L.homologyπ n)) b
    have hy : L.d n ((ComplexShape.down ℕ).next n) (L.iCycles n y) = 0 :=
      congrArg (fun g : L.cycles n ⟶ L.X _ => g y) (L.iCycles_d n _)
    obtain ⟨x, hx, w, hw⟩ := hsurj _ hy
    obtain ⟨z, hz⟩ := lift_cycle K n x hx
    refine ⟨K.homologyπ n z, ?_⟩
    rw [nat]
    symm
    rw [← sub_eq_zero, ← map_sub, homologyπ_eq_zero]
    exact ⟨w, by rw [hw, map_sub, iN, hz]⟩

end Homology

/-! ## Chains supported in a subset -/

section Support

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- The chains all of whose simplices lie in `A`. -/
def supp (A : Set X) (n : ℕ) : Submodule R (singularChain R X n) :=
  Finsupp.supported R R {σ : C(Pt n, X) | Set.range σ ⊆ A}

/-- The inclusion of a subspace. -/
abbrev incl (A : Set X) : C(↥A, X) := ⟨Subtype.val, continuous_subtype_val⟩

theorem single_mem_supp {A : Set X} {n : ℕ} {σ : C(Pt n, X)} (h : Set.range σ ⊆ A) (a : R) :
    single R σ a ∈ supp R A n :=
  Finsupp.single_mem_supported R a h

theorem supp_le_of_single {A : Set X} {n : ℕ} (M : Submodule R (singularChain R X n))
    (h : ∀ σ : C(Pt n, X), Set.range σ ⊆ A → single R σ 1 ∈ M) : supp R A n ≤ M := by
  have e : supp R A n = Submodule.span R
      ((fun σ : C(Pt n, X) => single R σ (1 : R)) '' {σ | Set.range σ ⊆ A}) :=
    Finsupp.supported_eq_span_single R {σ : C(Pt n, X) | Set.range σ ⊆ A}
  rw [e, Submodule.span_le]
  rintro y ⟨σ, hσ, rfl⟩
  exact h σ hσ

theorem push_mem_supp (A : Set X) (n : ℕ) (a : singularChain R ↥A n) :
    push R n (incl A) a ∈ supp R A n := by
  refine chain_induction R n (P := fun a => push R n (incl A) a ∈ supp R A n) ?_ ?_ ?_ a
  · simp only [map_zero]; exact zero_mem _
  · intro x y hx hy; simp only [map_add]; exact add_mem hx hy
  · intro σ r
    rw [push_single]
    refine single_mem_supp R ?_ r
    rintro x ⟨t, rfl⟩
    exact (σ t).2

theorem supp_le_range (A : Set X) (n : ℕ) : supp R A n ≤ LinearMap.range (push R n (incl A)) := by
  refine supp_le_of_single R _ fun σ hσ => ?_
  let τ : C(Pt n, ↥A) := ⟨fun t => ⟨σ t, hσ ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩
  refine ⟨single R τ 1, ?_⟩
  rw [push_single]
  rfl

/-- A chain of a subspace whose image is supported in `V` is supported in the preimage of `V`. -/
theorem supp_reflect (A V : Set X) (n : ℕ) (a : singularChain R ↥A n)
    (h : push R n (incl A) a ∈ supp R V n) : a ∈ supp R (Subtype.val ⁻¹' V : Set ↥A) n := by
  let f : C(Pt n, ↥A) → C(Pt n, X) := fun σ => (incl A).comp σ
  have hf : Function.Injective f := by
    intro σ τ e
    refine ContinuousMap.ext fun t => Subtype.ext ?_
    exact DFunLike.congr_fun e t
  have e : ∀ b : singularChain R ↥A n, push R n (incl A) b =
      (Finsupp.mapDomain f (b : C(Pt n, ↥A) →₀ R) : C(Pt n, X) →₀ R) := by
    intro b
    refine chain_induction R n (P := fun b => push R n (incl A) b =
      (Finsupp.mapDomain f (b : C(Pt n, ↥A) →₀ R) : C(Pt n, X) →₀ R)) ?_ ?_ ?_ b
    · simp only [map_zero]
      exact (Finsupp.mapDomain_zero (f := f)).symm
    · intro x y hx hy
      simp only [map_add, hx, hy]
      exact (Finsupp.mapDomain_add (f := f) (v₁ := (x : C(Pt n, ↥A) →₀ R))
        (v₂ := (y : C(Pt n, ↥A) →₀ R))).symm
    · intro σ r
      rw [push_single]
      exact (Finsupp.mapDomain_single (f := f) (a := σ) (b := r)).symm
  rw [e] at h
  have h' := (Finsupp.mem_supported R _).mp h
  refine (Finsupp.mem_supported R (a : C(Pt n, ↥A) →₀ R)).mpr fun σ hσ => ?_
  have hmem : f σ ∈ (Finsupp.mapDomain f (a : C(Pt n, ↥A) →₀ R)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.mapDomain_apply hf]
    exact Finsupp.mem_support_iff.mp hσ
  have h'' : Set.range (f σ) ⊆ V := h' hmem
  intro x hx
  obtain ⟨t, rfl⟩ := hx
  exact h'' ⟨t, rfl⟩

theorem bd_mem_supp {A : Set X} {n : ℕ} {c : singularChain R X (n+1)}
    (h : c ∈ supp R A (n+1)) : bd R n c ∈ supp R A n := by
  obtain ⟨a, rfl⟩ := supp_le_range R A (n+1) h
  rw [push_bd]
  exact push_mem_supp R A n _

/-! ## The relative chains -/

theorem proj_surjective (A : Set X) (n : ℕ) :
    Function.Surjective ((singularPairProj R A).f n) := by
  have h : Epi ((HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n).map
      (singularPairProj R A)) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).mp h

theorem proj_sub (A : Set X) (n : ℕ) (a : singularChain R ↥A n) :
    (singularPairProj R A).f n (push R n (incl A) a) = 0 := by
  have w : subspaceChain R A ≫ singularPairProj R A = 0 := cokernel.condition _
  exact congrArg (fun g : (singularFunctor R).obj (TopCat.of ↥A) ⟶ singularPair R A => g.f n a) w

theorem proj_eq_zero (A : Set X) (n : ℕ) (c : singularChain R X n) :
    (singularPairProj R A).f n c = 0 ↔ c ∈ supp R A n := by
  constructor
  · intro h
    have w : (subspaceChain R A).f n ≫ (singularPairProj R A).f n = 0 := by
      have w' : subspaceChain R A ≫ singularPairProj R A = 0 := cokernel.condition _
      exact congrArg (fun g : (singularFunctor R).obj (TopCat.of ↥A) ⟶ singularPair R A => g.f n) w'
    let S := ShortComplex.mk ((subspaceChain R A).f n) ((singularPairProj R A).f n) w
    have hS : S.Exact := S.exact_of_g_is_cokernel
      (isColimitOfHasCokernelOfPreservesColimit
        (HomologicalComplex.eval (ModuleCat.{0} R) (ComplexShape.down ℕ) n) (subspaceChain R A))
    obtain ⟨a, ha⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS c h
    change push R n (incl A) a = c at ha
    rw [← ha]
    exact push_mem_supp R A n a
  · intro h
    obtain ⟨a, rfl⟩ := supp_le_range R A n h
    exact proj_sub R A n a

theorem proj_d (A : Set X) (n : ℕ) (c : singularChain R X (n+1)) :
    (singularPair R A).d (n+1) n ((singularPairProj R A).f (n+1) c) =
      (singularPairProj R A).f n (bd R n c) :=
  congrArg (fun g : ((singularFunctor R).obj (TopCat.of X)).X (n+1) ⟶ (singularPair R A).X n => g c)
    ((singularPairProj R A).comm (n+1) n)

end Support

/-! ## Excision -/

theorem point_zero (a b : Pt 0) : a = b := by
  have key : ∀ (c : Pt 0) i, c.1 i = 1 := by
    intro c i
    have h : (∑ j : Fin 1, (c.1 : Fin 1 → NNReal) j) = 1 := c.2
    rw [Fin.sum_univ_one] at h
    have hi : (show Fin 1 from i) = 0 := Subsingleton.elim _ _
    exact (congrArg (c.1 : Fin 1 → NNReal) hi).trans h
  exact Subtype.ext (funext fun i => (key a i).trans (key b i).symm)

/-- **Excision for point local homology** (Pardon A.6.2). -/
theorem pointExcision (R : Type) [CommRing R] : HA.PointExcision R := by
  intro Z _ _ U hU z hz n
  let z' : U := ⟨z, hz⟩
  let A : Set Z := {z}ᶜ
  let A' : Set U := {z'}ᶜ
  have hf : Set.MapsTo (incl U) A' A := fun _ h he => h (Subtype.ext he)
  change Function.Bijective (HomologicalComplex.homologyMap (pairMap R A' A (incl U) hf) n)
  have hA : (Subtype.val ⁻¹' A : Set U) = A' := by
    ext x
    exact ⟨fun h he => h (congrArg Subtype.val he), fun h he => h (Subtype.ext he)⟩
  -- the open cover
  let 𝒰 : Bool → Set Z := fun k => bif k then U else A
  have hopen : ∀ k, IsOpen (𝒰 k) := by
    intro k
    cases k
    · exact isOpen_compl_singleton
    · exact hU
  have hcov : ∀ x : Z, ∃ k, x ∈ 𝒰 k := by
    intro x
    by_cases h : x = z
    · exact ⟨true, h ▸ hz⟩
    · exact ⟨false, h⟩
  let Small (m : ℕ) : Submodule R (singularChain R Z m) :=
    Submodule.span R {y : singularChain R Z m | ∃ σ : C(stdSimplex m, Z),
      (∃ k, Set.range σ ⊆ 𝒰 k) ∧ y = Finsupp.single σ (1 : R)}
  have hsmall (m : ℕ) (k : Bool) : supp R (𝒰 k) m ≤ Small m :=
    supp_le_of_single R _ fun σ hσ => Submodule.subset_span ⟨σ, ⟨k, hσ⟩, rfl⟩
  have hU' (m : ℕ) (e : singularChain R U m) : push R m (incl U) e ∈ Small m :=
    hsmall m true (push_mem_supp R U m e)
  have hdecomp (m : ℕ) (s : singularChain R Z m) (hs : s ∈ Small m) :
      ∃ e : singularChain R U m, ∃ t ∈ supp R A m, s = push R m (incl U) e + t := by
    have hle : Small m ≤ LinearMap.range (push R m (incl U)) ⊔ supp R A m := by
      refine Submodule.span_le.mpr ?_
      rintro y ⟨σ, ⟨k, hk⟩, rfl⟩
      cases k
      · exact Submodule.mem_sup_right (single_mem_supp R hk 1)
      · exact Submodule.mem_sup_left (supp_le_range R U m (single_mem_supp R hk 1))
    obtain ⟨y, ⟨e, rfl⟩, t, ht, h⟩ := Submodule.mem_sup.mp (hle hs)
    exact ⟨e, t, ht, h.symm⟩
  -- the map on relative chains
  have hφ (m : ℕ) (e : singularChain R U m) :
      (pairMap R A' A (incl U) hf).f m ((singularPairProj R A').f m e) =
        (singularPairProj R A).f m (push R m (incl U) e) :=
    congrArg (fun g : (singularFunctor R).obj (TopCat.of ↥U) ⟶ singularPair R A => g.f m e)
      (pairMap_proj R A' A (incl U) hf)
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
      obtain ⟨s, hs, b, hc⟩ := smallSimplices_boundary R Z Bool 𝒰 hopen hcov m c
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
    obtain ⟨s, hs, b', hb'⟩ := smallSimplices_boundary R Z Bool 𝒰 hopen hcov n b hb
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

end ImplicitAtlas.Full.HA.Impl.LocalExcision
end
