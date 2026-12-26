import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Prism

/-!
# Chain level tools for the cell filtration of the descending flow

* generators of infinite cyclic groups;
* reduced homology of a union of open convex sets;
* vanishing of the homology of `(E, E ∖ 0)` away from the dimension;
* the local generator of a retract of `E ∖ 0`;
* splitting of chains along disjoint open sets.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells

/-! ## Generators -/

/-- `v` generates the group freely. -/
def IsGen {M : Type} [AddCommGroup M] (v : M) : Prop :=
  Function.Bijective (fun r : ℤ => r • v)

theorem IsGen.eq_or_neg {M : Type} [AddCommGroup M] {v w : M}
    (hv : IsGen v) (hw : IsGen w) : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ w = ε • v := by
  obtain ⟨r, hr⟩ := hv.surjective w
  obtain ⟨s, hs⟩ := hw.surjective v
  have h1 : (s * r) • v = (1 : ℤ) • v := by
    rw [mul_smul, one_smul]
    change s • (r • v) = v
    rw [show r • v = w from hr]
    exact hs
  have h2 : s * r = 1 := hv.injective h1
  have h3 : r * s = 1 := by rw [mul_comm]; exact h2
  exact ⟨r, Int.eq_one_or_neg_one_of_mul_eq_one h3, hr.symm⟩

theorem IsGen.map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {v : M} (hv : IsGen v) (f : M →+ N) (hf : Function.Bijective f) : IsGen (f v) := by
  have : (fun r : ℤ => r • f v) = f ∘ fun r : ℤ => r • v := by
    funext r
    rw [Function.comp_apply, map_zsmul]
  unfold IsGen
  rw [this]
  exact hf.comp hv

theorem IsGen.of_map {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {v : M} (f : M →+ N) (hf : Function.Bijective f) (hv : IsGen (f v)) : IsGen v := by
  have : (fun r : ℤ => r • f v) = f ∘ fun r : ℤ => r • v := by
    funext r
    rw [Function.comp_apply, map_zsmul]
  unfold IsGen at hv
  rw [this] at hv
  exact (Function.Bijective.of_comp_iff' hf _).mp hv

/-! ## Reduced homology of unions of open convex sets -/

section Cover

variable (R : Type) [CommRing R]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every reduced cycle of degree `m` supported in `Y` bounds in `Y`. -/
def Vanish (Y : Set E) (m : ℕ) : Prop :=
  ∀ c ∈ InSet R Y m, IsRed R m c → ∃ t ∈ InSet R Y (m+1), bd R m t = c

theorem vanish_star {p : E} {Y : Set E} (hY : StarConvex ℝ p Y) (m : ℕ) : Vanish R Y m := by
  intro c hc h
  cases m with
  | zero => exact acyclic_zero R hY hc h
  | succ k => exact acyclic_succ R hY hc h

theorem aug_ptChain (x : E) : aug R (ptChain R x) = 1 := aug_single R _ 1

theorem zero_split {A B : Set E} {c : singularChain R E 0} (hc : c ∈ InSet R (A ∪ B) 0) :
    ∃ a ∈ InSet R A 0, ∃ b ∈ InSet R B 0, a + b = c := by
  refine split_small R ?_
  have : InSet R (A ∪ B) 0 ≤ Small R A B 0 := by
    refine InSet_le R fun σ hσ => ?_
    haveI := subsingleton_pt0
    have hr : ∀ u v : Pt 0, σ u = σ v := fun u v => by rw [Subsingleton.elim u v]
    have key : Set.range σ ⊆ A ∨ Set.range σ ⊆ B := by
      rcases hσ ⟨vertexPt 0, rfl⟩ with h | h
      · exact Or.inl fun y ⟨u, hu⟩ => hu ▸ hr (vertexPt 0) u ▸ h
      · exact Or.inr fun y ⟨u, hu⟩ => hu ▸ hr (vertexPt 0) u ▸ h
    exact Finsupp.single_mem_supported R (1 : R)
      (s := {σ : C(Pt 0, E) | Set.range σ ⊆ A ∨ Set.range σ ⊆ B}) key
  exact this hc

/-- Mayer–Vietoris step for reduced homology. -/
theorem vanish_union {A B : Set E} (hA : IsOpen A) (hB : IsOpen B) (hne : (A ∩ B).Nonempty)
    (m : ℕ) (hvA : Vanish R A m) (hvB : Vanish R B m)
    (hvI : ∀ k, m = k + 1 → Vanish R (A ∩ B) k) : Vanish R (A ∪ B) m := by
  intro c hc hred
  have hmA : InSet R A (m+1) ≤ InSet R (A ∪ B) (m+1) := fun _ h =>
    InSet_mono R Set.subset_union_left h
  have hmB : InSet R B (m+1) ≤ InSet R (A ∪ B) (m+1) := fun _ h =>
    InSet_mono R Set.subset_union_right h
  cases m with
  | zero =>
    obtain ⟨a, ha, b, hb, rfl⟩ := zero_split R hc
    obtain ⟨z, hz⟩ := hne
    have h0 : aug R a + aug R b = 0 := by
      have : aug R (a + b) = 0 := hred
      rwa [map_add] at this
    have ha' : IsRed R 0 (a - aug R a • ptChain R z) := by
      show aug R (a - aug R a • ptChain R z) = 0
      rw [map_sub, map_smul, aug_ptChain, smul_eq_mul, mul_one, sub_self]
    have hb' : IsRed R 0 (b + aug R a • ptChain R z) := by
      show aug R (b + aug R a • ptChain R z) = 0
      rw [map_add, map_smul, aug_ptChain, smul_eq_mul, mul_one, add_comm]
      exact h0
    obtain ⟨s, hs, hsb⟩ := hvA _ (Submodule.sub_mem _ ha
      (Submodule.smul_mem _ _ (ptChain_mem R hz.1))) ha'
    obtain ⟨t, ht, htb⟩ := hvB _ (Submodule.add_mem _ hb
      (Submodule.smul_mem _ _ (ptChain_mem R hz.2))) hb'
    refine ⟨s + t, Submodule.add_mem _ (hmA hs) (hmB ht), ?_⟩
    rw [map_add, hsb, htb]
    abel
  | succ k =>
    have hred' : bd R k c = 0 := hred
    obtain ⟨a, ha, b, hb, w, hw, hcw⟩ := small_decomp R hA hB hc (by
      rw [hred']; exact Submodule.zero_mem _)
    have hab : bd R k a + bd R k b = 0 := by
      have h := congrArg (bd R k) hcw
      rw [hred', map_add, map_add, bd_bd, add_zero] at h
      exact h.symm
    have hxA : bd R k a ∈ InSet R A k := bd_mem R ha
    have hxB : bd R k a ∈ InSet R B k := by
      rw [eq_neg_of_add_eq_zero_left hab]
      exact Submodule.neg_mem _ (bd_mem R hb)
    obtain ⟨y, hy, hyb⟩ := hvI k rfl _ (InSet_inter R hxA hxB) (isRed_bd R k a)
    have hyA : y ∈ InSet R A (k+1) := InSet_mono R Set.inter_subset_left hy
    have hyB : y ∈ InSet R B (k+1) := InSet_mono R Set.inter_subset_right hy
    have h1 : IsRed R (k+1) (a - y) := by
      show bd R k (a - y) = 0
      rw [map_sub, hyb, sub_self]
    have h2 : IsRed R (k+1) (b + y) := by
      show bd R k (b + y) = 0
      rw [map_add, hyb, add_comm]
      exact hab
    obtain ⟨s, hs, hsb⟩ := hvA _ (Submodule.sub_mem _ ha hyA) h1
    obtain ⟨t, ht, htb⟩ := hvB _ (Submodule.add_mem _ hb hyB) h2
    refine ⟨s + t + w, Submodule.add_mem _ (Submodule.add_mem _ (hmA hs) (hmB ht)) hw, ?_⟩
    rw [map_add, map_add, hsb, htb, hcw]
    abel

/-- A union of open convex sets with a common point has vanishing reduced homology. -/
theorem vanish_common : ∀ (k : ℕ) (U : Fin (k+1) → Set E), (∀ i, IsOpen (U i)) →
    (∀ i, Convex ℝ (U i)) → (⋂ i, U i).Nonempty → ∀ m, Vanish R (⋃ i, U i) m := by
  intro k
  induction k with
  | zero =>
    intro U hU hC hne m
    have h : ⋃ i, U i = U 0 := by
      apply Set.Subset.antisymm
      · exact Set.iUnion_subset fun i => by rw [Subsingleton.elim (α := Fin 1) i 0]
      · exact Set.subset_iUnion U 0
    rw [h]
    obtain ⟨z, hz⟩ := hne
    exact vanish_star R ((hC 0).starConvex (Set.mem_iInter.mp hz 0)) m
  | succ k ih =>
    intro U hU hC hne m
    obtain ⟨z, hz⟩ := hne
    rw [Set.mem_iInter] at hz
    let l : Fin (k+2) := Fin.last (k+1)
    let A : Set E := U l
    let B : Set E := ⋃ i : Fin (k+1), U i.castSucc
    have hsplit : ⋃ i, U i = A ∪ B := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun i => ?_
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Set.subset_union_left
        · exact (Set.subset_iUnion (fun j : Fin (k+1) => U j.castSucc) j).trans
            Set.subset_union_right
      · exact Set.union_subset (Set.subset_iUnion U l)
          (Set.iUnion_subset fun i => Set.subset_iUnion U _)
    have hI : A ∩ B = ⋃ i : Fin (k+1), U i.castSucc ∩ A := by
      rw [Set.inter_comm, Set.iUnion_inter]
    rw [hsplit]
    refine vanish_union R (hU l) (isOpen_iUnion fun i => hU _)
      ⟨z, hz l, Set.mem_iUnion.mpr ⟨0, hz _⟩⟩ m (vanish_star R ((hC l).starConvex (hz l)) m)
      (ih _ (fun i => hU _) (fun i => hC _) ⟨z, Set.mem_iInter.mpr fun i => hz _⟩ m) ?_
    intro j _
    rw [hI]
    exact ih _ (fun i => (hU _).inter (hU l)) (fun i => (hC _).inter (hC l))
      ⟨z, Set.mem_iInter.mpr fun i => ⟨hz _, hz l⟩⟩ j

/-- The reduced homology of the nerve of `k+2` convex sets (a `k`-sphere) is concentrated in
degree `k`. -/
theorem vanish_cover : ∀ (k : ℕ) (U : Fin (k+2) → Set E) (p : Fin (k+2) → E),
    (∀ i, IsOpen (U i)) → (∀ i, Convex ℝ (U i)) → (∀ j i, i ≠ j → p j ∈ U i) →
    (⋂ i, U i = ∅) → ∀ m, m ≠ k → Vanish R (⋃ i, U i) m := by
  intro k
  induction k with
  | zero =>
    intro U p hU hC hp hint m hm
    have h : ⋃ i, U i = U 0 ∪ U 1 := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun i => ?_
        fin_cases i
        · exact Set.subset_union_left
        · exact Set.subset_union_right
      · exact Set.union_subset (Set.subset_iUnion U 0) (Set.subset_iUnion U 1)
    have hI : U 0 ∩ U 1 = ∅ := by
      rw [← hint]
      apply Set.Subset.antisymm
      · rintro x ⟨h0, h1⟩
        rw [Set.mem_iInter]
        intro i
        fin_cases i
        · exact h0
        · exact h1
      · intro x hx
        rw [Set.mem_iInter] at hx
        exact ⟨hx 0, hx 1⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    have v0 : ∀ m, Vanish R (U 0) m := fun m =>
      vanish_star R ((hC 0).starConvex (hp 1 0 (by decide))) m
    have v1 : ∀ m, Vanish R (U 1) m := fun m =>
      vanish_star R ((hC 1).starConvex (hp 0 1 (by decide))) m
    rw [h]
    intro c hc hred
    have hred' : bd R k c = 0 := hred
    obtain ⟨a, ha, b, hb, w, hw, hcw⟩ := small_decomp R (hU 0) (hU 1) hc (by
      rw [hred']; exact Submodule.zero_mem _)
    have hab : bd R k a + bd R k b = 0 := by
      have h := congrArg (bd R k) hcw
      rw [hred', map_add, map_add, bd_bd, add_zero] at h
      exact h.symm
    have hx0 : bd R k a = 0 := by
      refine InSet_empty R (hI ▸ InSet_inter R (bd_mem R ha) ?_)
      rw [eq_neg_of_add_eq_zero_left hab]
      exact Submodule.neg_mem _ (bd_mem R hb)
    have hy0 : bd R k b = 0 := by rwa [hx0, zero_add] at hab
    obtain ⟨s, hs, hsb⟩ := v0 (k+1) a ha hx0
    obtain ⟨t, ht, htb⟩ := v1 (k+1) b hb hy0
    refine ⟨s + t + w, Submodule.add_mem _ (Submodule.add_mem _
      (InSet_mono R Set.subset_union_left hs) (InSet_mono R Set.subset_union_right ht)) hw, ?_⟩
    rw [map_add, map_add, hsb, htb, hcw]
  | succ k ih =>
    intro U p hU hC hp hint m hm
    let l : Fin (k+3) := Fin.last (k+2)
    let A : Set E := U l
    let B : Set E := ⋃ i : Fin (k+2), U i.castSucc
    have hsplit : ⋃ i, U i = A ∪ B := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun i => ?_
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact Set.subset_union_left
        · exact (Set.subset_iUnion (fun j : Fin (k+2) => U j.castSucc) j).trans
            Set.subset_union_right
      · exact Set.union_subset (Set.subset_iUnion U l)
          (Set.iUnion_subset fun i => Set.subset_iUnion U _)
    have hI : A ∩ B = ⋃ i : Fin (k+2), U i.castSucc ∩ A := by
      rw [Set.inter_comm, Set.iUnion_inter]
    have hcs : ∀ i : Fin (k+2), i.castSucc ≠ l := fun i => (Fin.castSucc_lt_last i).ne
    have h10 : (1 : Fin (k+3)) ≠ 0 := by
      rw [Ne, Fin.ext_iff, Fin.val_one, Fin.val_zero]; omega
    have h0l : (0 : Fin (k+3)) ≠ l := by
      rw [Ne, Fin.ext_iff, Fin.val_zero]
      show ¬ (0 = k+2)
      omega
    have hzA : p 0 ∈ A := hp 0 l h0l.symm
    have hzB : p 0 ∈ B := by
      refine Set.mem_iUnion.mpr ⟨1, hp 0 _ ?_⟩
      rw [Ne, Fin.ext_iff, Fin.coe_castSucc, Fin.val_one, Fin.val_zero]; omega
    have hB : ∀ m, Vanish R B m := fun m =>
      vanish_common R (k+1) _ (fun i => hU _) (fun i => hC _)
        ⟨p l, Set.mem_iInter.mpr fun i => hp l _ (hcs i)⟩ m
    rw [hsplit]
    refine vanish_union R (hU l) (isOpen_iUnion fun i => hU _) ⟨p 0, hzA, hzB⟩ m
      (vanish_star R ((hC l).starConvex hzA) m) (hB m) ?_
    intro j hj
    rw [hI]
    refine ih _ (fun i => p i.castSucc) (fun i => (hU _).inter (hU l))
      (fun i => (hC _).inter (hC l)) ?_ ?_ j (by omega)
    · intro a b hab
      refine ⟨hp _ _ (fun h => hab (Fin.castSucc_injective _ h)), hp _ _ (hcs a).symm⟩
    · refine Set.eq_empty_of_forall_not_mem fun x hx => ?_
      rw [Set.mem_iInter] at hx
      have : x ∈ ⋂ i, U i := by
        rw [Set.mem_iInter]
        intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · exact (hx 0).2
        · exact (hx j).1
      rw [hint] at this
      exact this

end Cover

end ImplicitAtlas.Impl.Full.MC.MorseHomologyTheorem.Cells
end
