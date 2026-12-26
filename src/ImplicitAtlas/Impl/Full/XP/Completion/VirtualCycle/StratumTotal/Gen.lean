import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.LocalConst
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Walk

/-! A relative cycle of a manifold which is a weighted sum of pushforwards generates the local
homology at a point as soon as, at nearby points, one summand does. -/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.StratumTotal
open scoped Classical
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R]

/-- Pushforward along an injective map which is an open embedding near `a` is bijective on the
local homology at `a`. -/
theorem pm_point_bij_open {A M : Type} [TopologicalSpace A] [TopologicalSpace M] [T2Space A]
    [T2Space M] (f : C(A, M)) (hf : Function.Injective f) (a : A) (U : Set A) (hU : IsOpen U)
    (ha : a ∈ U) (hfU : IsOpenEmbedding (fun u : U => f u.1))
    (h : Set.MapsTo f {a}ᶜ ({f a}ᶜ : Set M)) (n : ℕ) :
    Function.Bijective (pm (R := R) {a}ᶜ ({f a}ᶜ : Set M) f h n) := by
  haveI : T1Space A := T2Space.t1Space
  haveI : T1Space M := T2Space.t1Space
  let ι : C(U, A) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := hU.isOpenEmbedding_subtypeVal
  let g : C(U, M) := f.comp ι
  have hg : IsOpenEmbedding g := hfU
  let B : Set U := ι ⁻¹' {a}ᶜ
  have m1 : Set.MapsTo ι B {a}ᶜ := fun _ hu => hu
  have m2 : Set.MapsTo g B {f a}ᶜ := fun u hu => h (m1 hu)
  have b1 := emb_bij (R := R) ι hι {a} isClosed_singleton
    (Set.singleton_subset_iff.2 ⟨⟨a, ha⟩, rfl⟩) B rfl m1 n
  have hB : B = g ⁻¹' {f a}ᶜ := by
    ext u
    show u.1 ∉ ({a} : Set A) ↔ f u.1 ∉ ({f a} : Set M)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff, hf.eq_iff]
  have b2 := emb_bij (R := R) g hg {f a} isClosed_singleton
    (Set.singleton_subset_iff.2 ⟨⟨a, ha⟩, rfl⟩) B hB m2 n
  have e : pm (R := R) {a}ᶜ ({f a}ᶜ : Set M) f h n ∘ pm B {a}ᶜ ι m1 n =
      pm B ({f a}ᶜ : Set M) g m2 n := by
    funext u
    exact pm_comp (R := R) ι m1 f h n u
  refine (Function.Bijective.of_comp_iff _ b1).1 ?_
  rw [e]
  exact b2

/-- A locally constant weight acts near a point by its value there. -/
theorem weight_sub_mem {Y : Type} [TopologicalSpace Y] (φ : Y → R) (hφ : IsLocallyConstant φ)
    (p : Y) (k : ℕ) (z : singularChain R Y k) :
    (weightAt φ k).hom z - φ p • z ∈ supp R ({p}ᶜ : Set Y) k := by
  let g : singularChain R Y k →ₗ[R] singularChain R Y k :=
    (weightAt φ k).hom - φ p • LinearMap.id
  change g z ∈ _
  rw [← pr_eq_zero]
  have e : (pr R ({p}ᶜ : Set Y) k).comp g = 0 := by
    refine Finsupp.lhom_ext fun (σ : C(SPt k, Y)) b => ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply, pr_eq_zero]
    have eg : g (Finsupp.single σ b) =
        (show singularChain R Y k from Finsupp.single σ (b * φ (σ (vertex0 k)))) -
          φ p • (show singularChain R Y k from Finsupp.single σ b) :=
      congrArg (fun y : singularChain R Y k =>
          y - φ p • (show singularChain R Y k from Finsupp.single σ b))
        (weightAt_single φ k σ b)
    refine Eq.mp (congrArg (· ∈ supp R ({p}ᶜ : Set Y) k) eg.symm) ?_
    show Finsupp.single σ (b * φ (σ (vertex0 k))) - φ p • Finsupp.single σ b ∈
      supp R ({p}ᶜ : Set Y) k
    by_cases hp : p ∈ Set.range σ
    · obtain ⟨u, hu⟩ := hp
      have key : φ (σ (vertex0 k)) = φ p := by
        haveI := preconnectedSpace_SPt k
        rw [← hu]
        exact (hφ.comp_continuous σ.continuous).apply_eq_of_preconnectedSpace _ _
      rw [key, Finsupp.smul_single, smul_eq_mul, mul_comm, sub_self]
      exact Submodule.zero_mem _
    · have hs : Set.range σ ⊆ {p}ᶜ := fun y hy hyp => hp (by
        rw [← (show y = p from hyp)]
        exact hy)
      exact Submodule.sub_mem _ (single_mem_supp R hs _)
        (Submodule.smul_mem _ _ (single_mem_supp R hs _))
  exact LinearMap.congr_fun e z

/-- The criterion for a weighted sum of pushforwards to generate the local homology of a manifold
at `y0`. -/
theorem gen_of_family {M : Type} [TopologicalSpace M] [T2Space M] {N : ℕ}
    (e : PartialHomeomorph M (EuclideanSpace ℝ (Fin N))) (y0 : M) (hy0 : y0 ∈ e.source)
    {T : Type} [Fintype T] (Y : T → Type) [∀ s, TopologicalSpace (Y s)] [∀ s, T2Space (Y s)]
    (j : ∀ s, C(Y s, M)) (hj : ∀ s, Function.Injective (j s)) (k : ℕ)
    (z : ∀ s, singularChain R (Y s) k) (φ : ∀ s, Y s → R) (hφ : ∀ s, IsLocallyConstant (φ s))
    (c : singularChain R M k) (hc : c = ∑ s, push R k (j s) ((weightAt (φ s) k).hom (z s)))
    (hrel : Rel R ({y0}ᶜ : Set M) k c)
    (near : ∀ V : Set M, IsOpen V → y0 ∈ V → ∃ (s : T) (p : Y s) (U : Set (Y s)),
      j s p ∈ V ∧ IsOpen U ∧ p ∈ U ∧ IsOpenEmbedding (fun u : U => j s u.1) ∧
      (∀ t, t ≠ s → j s p ∉ Set.range (j t)) ∧ IsUnit (φ s p) ∧
      Rel R ({p}ᶜ : Set (Y s)) k (z s) ∧ Gen (R := R) (cl R ({p}ᶜ : Set (Y s)) k (z s))) :
    Gen (R := R) (cl R ({y0}ᶜ : Set M) k c) := by
  obtain ⟨C, hC, hCc, hrelC⟩ := compact_rel hrel
  have hW : IsOpen Cᶜ := hCc.isClosed.isOpen_compl
  have hy0W : y0 ∈ Cᶜ := fun h => hC h rfl
  obtain ⟨V, hV, hy0V, -, back⟩ := gen_back R e y0 hy0 Cᶜ hW hy0W
  obtain ⟨s, p, U, hpV, hU, hpU, hemb, hother, hunit, hzrel, hzgen⟩ := near V hV hy0V
  have hrelW : Rel R (Cᶜ)ᶜ k c := by rwa [compl_compl]
  refine (back _ hpV k c hrelW ?_).2
  have hm : Set.MapsTo (j s) {p}ᶜ ({j s p}ᶜ : Set M) := fun w hw h => hw ((hj s) h)
  have h1 := pm_cl (R := R) (j s) hm hzrel
  have diff : c - φ s p • push R k (j s) (z s) ∈ supp R ({j s p}ᶜ : Set M) k := by
    rw [hc, ← Finset.sum_erase_add _ _ (Finset.mem_univ s), add_sub_assoc]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun t ht => ?_) ?_
    · exact push_supp (j t) (A := Set.univ) (B := ({j s p}ᶜ : Set M))
        (fun w _ h => hother t (Finset.mem_erase.1 ht).1 ⟨w, h⟩) (mem_supp_univ _)
    · rw [← map_smul, ← map_sub]
      exact push_supp (j s) hm (weight_sub_mem R (φ s) (hφ s) p k (z s))
  have hdrel : Rel R ({j s p}ᶜ : Set M) k (c - φ s p • push R k (j s) (z s)) := by
    show _ = 0
    rw [(pr_eq_zero _ _ _).2 diff, map_zero]
  have hd0 : cl R ({j s p}ᶜ : Set M) k (c - φ s p • push R k (j s) (z s)) = 0 :=
    (cl_eq_zero_iff hdrel).2 ⟨0, by rw [map_zero, sub_zero]; exact diff⟩
  have hsm : Rel R ({j s p}ᶜ : Set M) k (φ s p • push R k (j s) (z s)) := rel_smul _ h1.1
  have ecl : cl R ({j s p}ᶜ : Set M) k c =
      φ s p • cl R ({j s p}ᶜ : Set M) k (push R k (j s) (z s)) := by
    have := cl_add hdrel hsm
    rw [sub_add_cancel, hd0, zero_add, cl_smul _ h1.1] at this
    exact this
  rw [ecl, ← h1.2]
  have bij := pm_point_bij_open R (j s) (hj s) p U hU hpU hemb hm k
  exact gen_unit_smul hunit (gen_map _ bij.2 hzgen)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
