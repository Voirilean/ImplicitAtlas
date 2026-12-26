import ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells.Local

/-!
# Splitting relative cycles along disjoint open sets
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open scoped NNReal

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

theorem preconnected_pt (n : ℕ) : PreconnectedSpace (Pt n) := by
  let g : stdSimplex ℝ (Fin (n+1)) → Pt n := fun f =>
    ⟨fun i => (f.1 i).toNNReal, by
      apply NNReal.coe_injective
      rw [NNReal.coe_sum, NNReal.coe_one]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) f.2.2
      exact Real.coe_toNNReal _ (f.2.1 i)⟩
  have hg : Continuous g := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    exact continuous_real_toNNReal.comp ((continuous_apply i).comp continuous_subtype_val)
  have hs : Function.Surjective g := by
    intro u
    refine ⟨⟨fun i => ((u.val i : ℝ≥0) : ℝ), fun i => (u.val i).coe_nonneg, ?_⟩, ?_⟩
    · rw [← NNReal.coe_sum]
      exact (congrArg NNReal.toReal u.property).trans NNReal.coe_one
    · apply Subtype.ext
      funext i
      exact Real.toNNReal_coe
  haveI : PreconnectedSpace (stdSimplex ℝ (Fin (n+1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (n+1))).isPreconnected
  exact hs.denseRange.preconnectedSpace hg

instance pt_nonempty (n : ℕ) : Nonempty (Pt n) := ⟨vertexPt 0⟩

section Split

variable {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι]

/-- A chain supported in a disjoint union of open sets splits into pieces. -/
theorem split_disjoint (N : ι → Set X) (hN : ∀ i, IsOpen (N i))
    (hd : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (n : ℕ) (c : singularChain ℤ X n)
    (hc : c ∈ supp ℤ (⋃ i, N i) n) :
    ∃ w : ι → singularChain ℤ X n, (∀ i, w i ∈ supp ℤ (N i) n) ∧ c = ∑ i, w i := by
  classical
  have key : supp ℤ (⋃ i, N i) n ≤ ⨆ i, supp ℤ (N i) n := by
    refine supp_le_of_single ℤ _ fun σ hσ => ?_
    haveI := preconnected_pt n
    have hr : IsPreconnected (Set.range σ) := isPreconnected_range σ.continuous
    obtain ⟨u⟩ := (inferInstance : Nonempty (Pt n))
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hσ ⟨u, rfl⟩)
    have hsub : Set.range σ ⊆ N i := by
      refine hr.subset_left_of_subset_union (hN i)
        (isOpen_iUnion fun j => isOpen_iUnion fun _ : j ≠ i => hN j) ?_ ?_ ⟨σ u, ⟨u, rfl⟩, hi⟩
      · refine Set.disjoint_iUnion_right.mpr fun j => Set.disjoint_iUnion_right.mpr fun h => ?_
        exact hd i j h.symm
      · intro x hx
        obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hσ hx)
        by_cases h : j = i
        · exact Or.inl (h ▸ hj)
        · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, h, hj⟩)
    exact (le_iSup (fun i => supp ℤ (N i) n) i) (single_mem_supp ℤ hsub 1)
  have h := key hc
  rw [← Finset.sup_univ_eq_iSup] at h
  have : ∀ s : Finset ι, ∀ d ∈ s.sup (fun i => supp ℤ (N i) n),
      ∃ w : ι → singularChain ℤ X n, (∀ i, w i ∈ supp ℤ (N i) n) ∧ d = ∑ i, w i := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro d hd'
      rw [Finset.sup_empty, Submodule.mem_bot] at hd'
      exact ⟨0, fun _ => Submodule.zero_mem _, by rw [hd']; simp⟩
    | insert has ih =>
      rename_i a s
      intro d hd'
      rw [Finset.sup_insert, Submodule.mem_sup] at hd'
      obtain ⟨x, hx, y, hy, rfl⟩ := hd'
      obtain ⟨w, hw, rfl⟩ := ih y hy
      refine ⟨fun i => (if i = a then x else 0) + w i, fun i => ?_, ?_⟩
      · refine Submodule.add_mem _ ?_ (hw i)
        by_cases h : i = a
        · rw [if_pos h, h]; exact hx
        · rw [if_neg h]; exact Submodule.zero_mem _
      · rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ a (fun _ => x),
          if_pos (Finset.mem_univ a)]
  exact this Finset.univ c h

/-- Pieces with disjoint supports are supported wherever their sum is. -/
theorem supp_component (N : ι → Set X) (hd : ∀ i j, i ≠ j → Disjoint (N i) (N j)) (n : ℕ)
    (w : ι → singularChain ℤ X n) (hw : ∀ i, w i ∈ supp ℤ (N i) n) (A : Set X)
    (h : ∑ i, w i ∈ supp ℤ A n) (i : ι) : w i ∈ supp ℤ A n := by
  classical
  let w' : ι → (C(Pt n, X) →₀ ℤ) := w
  refine (Finsupp.mem_supported ℤ (w' i)).mpr fun σ hσ => ?_
  have h1 : Set.range σ ⊆ N i := (Finsupp.mem_supported ℤ (w' i)).mp (hw i) hσ
  have h2 : ∀ j, j ≠ i → w' j σ = 0 := by
    intro j hj
    by_contra hne
    have h3 : Set.range σ ⊆ N j :=
      (Finsupp.mem_supported ℤ (w' j)).mp (hw j) (Finsupp.mem_support_iff.mpr hne)
    obtain ⟨u⟩ := (inferInstance : Nonempty (Pt n))
    exact Set.disjoint_left.mp (hd j i hj) (h3 ⟨u, rfl⟩) (h1 ⟨u, rfl⟩)
  have h4 : (∑ j, w' j) σ = w' i σ := by
    rw [Finsupp.finset_sum_apply]
    exact Finset.sum_eq_single i (fun j _ hj => h2 j hj)
      (fun h => absurd (Finset.mem_univ i) h)
  refine (Finsupp.mem_supported ℤ (∑ j, w' j)).mp h (Finsupp.mem_support_iff.mpr ?_)
  rw [h4]
  exact Finsupp.mem_support_iff.mp hσ

theorem cl_sum {A : Set X} {k : ℕ} (s : Finset ι) (w : ι → singularChain ℤ X k)
    (h : ∀ i ∈ s, Rel ℤ A k (w i)) :
    Rel ℤ A k (∑ i ∈ s, w i) ∧ cl ℤ A k (∑ i ∈ s, w i) = ∑ i ∈ s, cl ℤ A k (w i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    have h0 : Rel ℤ A k (0 : singularChain ℤ X k) := rel_of_supp (Submodule.zero_mem _)
    rw [Finset.sum_empty, Finset.sum_empty]
    exact ⟨h0, (cl_eq_zero_iff h0).mpr ⟨0, by rw [map_zero, sub_zero]; exact Submodule.zero_mem _⟩⟩
  | insert has ih =>
    rename_i a s
    have ha := h a (Finset.mem_insert_self a s)
    obtain ⟨hr, he⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert has, Finset.sum_insert has]
    exact ⟨rel_add ha hr, by rw [cl_add ha hr, he]⟩

/-- A relative cycle of the complement of finitely many disjoint closed sets splits into local
cycles, which compute the local classes. -/
theorem finite_closed (K : ι → Set X) (hKc : ∀ i, IsClosed (K i)) (N : ι → Set X)
    (hN : ∀ i, IsOpen (N i)) (hd : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (hKN : ∀ i, K i ⊆ N i) (k : ℕ) (z : singularChain ℤ X k)
    (hz : Rel ℤ (⋃ i, K i)ᶜ k z) :
    ∃ w : ι → singularChain ℤ X k,
      (∀ i, w i ∈ supp ℤ (N i) k) ∧ (∀ i, Rel ℤ (⋃ i, K i)ᶜ k (w i)) ∧
      cl ℤ (⋃ i, K i)ᶜ k z = ∑ i, cl ℤ (⋃ i, K i)ᶜ k (w i) ∧
      ∀ i, Rel ℤ (K i)ᶜ k (w i) ∧ cl ℤ (K i)ᶜ k (w i) = cl ℤ (K i)ᶜ k z := by
  classical
  let U : Set X := ⋃ i, N i
  have hU : IsOpen U := isOpen_iUnion hN
  have hK : IsClosed (⋃ i, K i) := isClosed_iUnion_of_finite hKc
  have hKU : (⋃ i, K i) ⊆ U := Set.iUnion_mono hKN
  have hf : Set.MapsTo (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U)
      (Subtype.val ⁻¹' (⋃ i, K i)ᶜ : Set U) (⋃ i, K i)ᶜ := fun _ h => h
  obtain ⟨u, hu⟩ := (compactExcision (R := ℤ) X U hU (⋃ i, K i) hK hKU k hf).surjective
    (cl ℤ (⋃ i, K i)ᶜ k z)
  obtain ⟨a, ha, rfl⟩ := cl_surj (R := ℤ) (Subtype.val ⁻¹' (⋃ i, K i)ᶜ : Set U) k u
  obtain ⟨hrel, hcl⟩ := pm_cl (R := ℤ) (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U) hf ha
  set c := push ℤ k (ImplicitAtlas.Full.HA.Impl.LocalExcision.incl U) a with hcdef
  have hcz : cl ℤ (⋃ i, K i)ᶜ k c = cl ℤ (⋃ i, K i)ᶜ k z := hcl.symm.trans hu
  have hcU : c ∈ supp ℤ U k := push_mem_supp ℤ U k a
  obtain ⟨w, hw, hsum⟩ := split_disjoint N hN hd k c hcU
  have hwrel : ∀ i, Rel ℤ (⋃ i, K i)ᶜ k (w i) := by
    intro i
    cases k with
    | zero => exact rel_zero _ _
    | succ j =>
      rw [rel_succ]
      have h1 : ∑ i, bd ℤ j (w i) ∈ supp ℤ (⋃ i, K i)ᶜ j := by
        rw [← map_sum, ← hsum]
        exact (rel_succ _ _ _).mp hrel
      exact supp_component N hd j (fun i => bd ℤ j (w i)) (fun i => bd_mem_supp ℤ (hw i)) _ h1 i
  have htot : cl ℤ (⋃ i, K i)ᶜ k z = ∑ i, cl ℤ (⋃ i, K i)ᶜ k (w i) := by
    rw [← hcz, hsum]
    exact (cl_sum Finset.univ w fun i _ => hwrel i).2
  refine ⟨w, hw, hwrel, htot, fun i => ?_⟩
  have hsub : (⋃ i, K i)ᶜ ⊆ (K i)ᶜ := Set.compl_subset_compl.mpr (Set.subset_iUnion K i)
  have hri : ∀ j, Rel ℤ (K i)ᶜ k (w j) := fun j => rel_mono hsub (hwrel j)
  refine ⟨hri i, ?_⟩
  have h1 := congrArg (rs (R := ℤ) (⋃ i, K i)ᶜ (K i)ᶜ hsub k) htot
  rw [rs_cl hsub hz, map_sum] at h1
  rw [h1]
  refine (Finset.sum_eq_single i (fun j _ hj => ?_)
    (fun h => absurd (Finset.mem_univ i) h)).trans (rs_cl hsub (hwrel i)) |>.symm
  rw [rs_cl hsub (hwrel j), cl_eq_zero_iff (hri j)]
  refine ⟨0, ?_⟩
  rw [map_zero, sub_zero]
  have hsubj : N j ⊆ (K i)ᶜ := fun x hx h =>
    Set.disjoint_left.mp (hd j i hj) hx (hKN i h)
  exact supp_mono hsubj k (hw j)

end Split

/-- Homotopic maps of pairs induce the same map in relative homology. -/
theorem pm_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (n : ℕ) (H : C(X × unitInterval, Y)) (f g : C(X,Y)) (hf0 : ∀ z, f z = H (z, 0))
    (hg1 : ∀ z, g z = H (z, 1)) (hH : ∀ z ∈ A, ∀ t, H (z, t) ∈ B) (hf : Set.MapsTo f A B)
    (hg : Set.MapsTo g A B) (x : (singularPair ℤ A).homology n) :
    pm A B f hf n x = pm A B g hg n x := by
  have h := ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.pairMap_homotopy ℤ A B n H f g hf0 hg1
    hH hf hg
  unfold pm
  rw [h]

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
