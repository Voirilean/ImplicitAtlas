import Mathlib
import VirtualFundamentalClass.Specs.SingularHomology
import ImplicitAtlas.Impl.Homology.MayerVietoris.Basic

noncomputable section
open scoped Manifold ContDiff Topology

theorem verify_PR_ANALYSIS_DM2_CHARTS_NODE_KSFAM_PLUMB_EULER_MV :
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
    FiniteDimensional ℚ (VFC.HQ 0 X) ∧ Module.finrank ℚ (VFC.HQ 0 X) = 1) :=
  ImplicitAtlas.Impl.Homology.MayerVietoris.mayerVietoris
