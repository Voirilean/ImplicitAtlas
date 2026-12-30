import ImplicitAtlas.Impl.Full.EQ.MFAugE1.ColumnIso
import ImplicitAtlas.Impl.Full.EQ.MFCylHomotopy.Main

/-!
# Pardon §8.7 · Fixed multi-degree column homology and constant-generator representatives

Proves `EQ_MF_AUG_E1`:
1. `AugmentedE1Statement`: for every saturated MF-set `Y`, index set `A`, space `X`, and
   multi-degree `k : A →₀ ℕ`, the column homology `augmentedColumnHomology Y A X k (q + |k|)`
   is `ℤ`-linearly isomorphic to `mfHomology Y.toFaceIndex X q` via the chain isomorphism
   with `mfChain Y C(SimplexProd A k, X)` and homotopy invariance (`MFCylHomotopy.proved`).
2. Constant-generator representatives in `augmentedChainK Y A X k`: every cycle is homologous
   to a chain in the constant-generator submodule `S n`, and every boundary lying in `S n`
   is the boundary of an element of `S (n + 1)`.
-/

noncomputable section
set_option maxHeartbeats 800000

open Set Filter Topology
open Classical

namespace ImplicitAtlas.Full.EQ.MFAugE1

open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

/-! ### Functoriality and homotopy invariance of `mfHomology` -/

section PostMap

variable {I : Type} (Y : MFSet I)

/-- Post-composition on `mfChain` by a continuous map `a : C(W₁, W₂)`. -/
noncomputable def post {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (a : C(W₁, W₂)) (n : ℕ) :
    mfChain Y.toFaceIndex W₁ n →ₗ[ℤ] mfChain Y.toFaceIndex W₂ n :=
  DirectSum.toModule ℤ (MFGen Y.toFaceIndex W₁ n) (mfChain Y.toFaceIndex W₂ n) fun p =>
    DirectSum.lof ℤ (MFGen Y.toFaceIndex W₂ n) (fun r => MFOr Y.toFaceIndex r.1.1)
      ⟨⟨p.1.1, a.comp p.1.2⟩, p.2⟩

@[simp] theorem post_lof {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (a : C(W₁, W₂)) (n : ℕ) (p : MFGen Y.toFaceIndex W₁ n) (ω : MFOr Y.toFaceIndex p.1.1) :
    post Y a n (DirectSum.lof ℤ (MFGen Y.toFaceIndex W₁ n)
        (fun r => MFOr Y.toFaceIndex r.1.1) p ω) =
      DirectSum.lof ℤ (MFGen Y.toFaceIndex W₂ n) (fun r => MFOr Y.toFaceIndex r.1.1)
        ⟨⟨p.1.1, a.comp p.1.2⟩, p.2⟩ ω := by
  unfold post
  rw [DirectSum.toModule_lof]

theorem post_id {W : Type} [TopologicalSpace W] (n : ℕ) :
    post Y (ContinuousMap.id W) n = LinearMap.id := by
  refine DirectSum.linearMap_ext ℤ fun p => LinearMap.ext fun ω => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, post_lof]
  rfl

theorem post_comp {W₁ W₂ W₃ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W₃]
    (b : C(W₂, W₃)) (a : C(W₁, W₂)) (n : ℕ) :
    post Y (b.comp a) n = (post Y b n).comp (post Y a n) := by
  refine DirectSum.linearMap_ext ℤ fun p => LinearMap.ext fun ω => ?_
  simp only [LinearMap.comp_apply, post_lof]
  rfl

theorem post_diff {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (a : C(W₁, W₂)) (n : ℕ) (x : mfChain Y.toFaceIndex W₁ (n + 1)) :
    mfDiff Y.toFaceIndex W₂ n (post Y a (n + 1) x) =
      post Y a n (mfDiff Y.toFaceIndex W₁ n x) := by
  change ((mfDiff Y.toFaceIndex W₂ n).comp (post Y a (n + 1))) x =
    ((post Y a n).comp (mfDiff Y.toFaceIndex W₁ n)) x
  refine LinearMap.congr_fun ?_ x
  refine DirectSum.linearMap_ext ℤ fun p => LinearMap.ext fun ω => ?_
  rcases p with ⟨⟨i, α⟩, hi⟩
  letI : Fintype (Y.toFaceIndex.face i) := @Fintype.ofFinite _ (Y.valid.1 i).2.1
  simp only [LinearMap.comp_apply]
  rw [post_lof]
  unfold mfDiff
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  unfold mfDiffGen
  dsimp only
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    LinearMap.coeFn_sum, LinearMap.coeFn_sum, Finset.sum_apply, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hc1 : Continuous (restrictCell Y.toFaceIndex i s ⇑(a.comp α)) :=
    (a.comp α).continuous.comp (incl_continuous Y i s)
  have hc2 : Continuous (restrictCell Y.toFaceIndex i s ⇑α) :=
    α.continuous.comp (incl_continuous Y i s)
  by_cases hdim : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
      (Y.toFaceIndex.obj i).topDim
  · rw [dif_pos ⟨hdim, hc1⟩, dif_pos ⟨hdim, hc2⟩,
      LinearMap.comp_apply, LinearMap.comp_apply, post_lof]
    rfl
  · rw [dif_neg (fun h => hdim h.1), dif_neg (fun h => hdim h.1),
      LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem post_mem_cycles {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (a : C(W₁, W₂)) (n : ℕ) {z : mfChain Y.toFaceIndex W₁ n}
    (hz : z ∈ mfCycles Y.toFaceIndex W₁ n) :
    post Y a n z ∈ mfCycles Y.toFaceIndex W₂ n := by
  cases n with
  | zero => trivial
  | succ m =>
    change mfDiff Y.toFaceIndex W₂ m (post Y a (m + 1) z) = 0
    rw [post_diff, show mfDiff Y.toFaceIndex W₁ m z = 0 from hz, map_zero]

/-- Induced map on `mfHomology` by a continuous map `a : C(W₁, W₂)`. -/
noncomputable def postH {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (a : C(W₁, W₂)) (n : ℕ) :
    mfHomology Y.toFaceIndex W₁ n →ₗ[ℤ] mfHomology Y.toFaceIndex W₂ n :=
  Submodule.mapQ _ _
    { toFun := fun z => ⟨post Y a n z.1, post_mem_cycles Y a n z.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    (by
      rintro z ⟨b, hb⟩
      change post Y a n z.1 ∈ mfBoundaries Y.toFaceIndex W₂ n
      refine ⟨post Y a (n + 1) b, ?_⟩
      rw [post_diff, hb]
      rfl)

theorem postH_id {W : Type} [TopologicalSpace W] (n : ℕ) :
    postH Y (ContinuousMap.id W) n = LinearMap.id := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  change Submodule.Quotient.mk (⟨post Y (ContinuousMap.id W) n z.1, post_mem_cycles Y (ContinuousMap.id W) n z.2⟩ :
      mfCycles Y.toFaceIndex W n) = Submodule.Quotient.mk z
  congr 1
  apply Subtype.ext
  dsimp only
  rw [post_id]
  rfl

theorem postH_comp {W₁ W₂ W₃ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W₃]
    (b : C(W₂, W₃)) (a : C(W₁, W₂)) (n : ℕ) :
    postH Y (b.comp a) n = (postH Y b n).comp (postH Y a n) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  change Submodule.Quotient.mk (⟨post Y (b.comp a) n z.1, post_mem_cycles Y (b.comp a) n z.2⟩ :
      mfCycles Y.toFaceIndex W₃ n) =
    Submodule.Quotient.mk (⟨post Y b n (post Y a n z.1), post_mem_cycles Y b n (post_mem_cycles Y a n z.2)⟩ :
      mfCycles Y.toFaceIndex W₃ n)
  congr 1
  apply Subtype.ext
  dsimp only
  rw [post_comp]
  rfl

theorem postH_eq_of_homotopy (hsat : Y.toFaceIndex.IsSaturated)
    {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (f g : C(W₁, W₂)) (F : C(W₁ × unitInterval, W₂))
    (hF0 : ∀ x, F (x, 0) = f x) (hF1 : ∀ x, F (x, 1) = g x) (n : ℕ) :
    postH Y g n = postH Y f n := by
  obtain ⟨H, hH0, hHsucc⟩ := MFCylHomotopy.proved Y hsat W₁ W₂ f g F hF0 hF1
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  change Submodule.Quotient.mk (⟨post Y g n z.1, post_mem_cycles Y g n z.2⟩ :
      mfCycles Y.toFaceIndex W₂ n) =
    Submodule.Quotient.mk (⟨post Y f n z.1, post_mem_cycles Y f n z.2⟩ :
      mfCycles Y.toFaceIndex W₂ n)
  rw [Submodule.Quotient.eq]
  change post Y g n z.1 - post Y f n z.1 ∈ mfBoundaries Y.toFaceIndex W₂ n
  cases n with
  | zero =>
    refine ⟨H 0 z.1, ?_⟩
    have h0 := LinearMap.congr_fun hH0 z.1
    simpa only [LinearMap.comp_apply, LinearMap.sub_apply] using h0
  | succ m =>
    refine ⟨H (m + 1) z.1, ?_⟩
    have hm := LinearMap.congr_fun (hHsucc m) z.1
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply] at hm
    have hz : mfDiff Y.toFaceIndex W₁ m z.1 = 0 := z.2
    rw [hz, map_zero, add_zero] at hm
    exact hm

end PostMap

/-! ### Constant-generator projection on `augmentedChainK` -/

section ConstSubmodule

variable {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ)

/-- The constant-generator submodule `S n` in the column of multi-degree `k`. -/
def constSubK (n : ℕ) : Submodule ℤ (augmentedChainK Y A X k n) :=
  Submodule.span ℤ
    {x : augmentedChainK Y A X k n | ∃ g : AugmentedGenKN Y A X k n,
      (∀ (m : Y.toFaceIndex.cell g.1.1.i) (v w : (a : A) → mfSimplex (g.1.1.k a)),
        g.1.1.f (m, v) = g.1.1.f (m, w)) ∧
      x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenKN Y A X k n)
        (fun p => AugmentedOr Y A X p.1.1) g)}

/-- Projection onto constant generators via `constMap ∘ evalBase`. -/
noncomputable def constProj (q : ℕ) :
    augmentedChainK Y A X k (colDeg k + q) →ₗ[ℤ] augmentedChainK Y A X k (colDeg k + q) :=
  (fromColMF Y A X k q).comp
    ((post Y ((constMap A X k).comp (evalBase A X k)) q).comp (toColMF Y A X k q))

theorem constProj_mem (q : ℕ) (x : augmentedChainK Y A X k (colDeg k + q)) :
    constProj Y A X k q x ∈ constSubK Y A X k (colDeg k + q) := by
  refine DirectSum.induction_on x ?_ ?_ ?_
  · rw [map_zero]; exact (constSubK Y A X k (colDeg k + q)).zero_mem
  · intro g ω
    change constProj Y A X k q
      (DirectSum.lof ℤ (AugmentedGenKN Y A X k (colDeg k + q))
        (fun p => AugmentedOr Y A X p.1.1) g ω) ∈ constSubK Y A X k (colDeg k + q)
    rw [constProj, LinearMap.comp_apply, LinearMap.comp_apply, toColMF_lof, post_lof, fromColMF_lof]
    refine Submodule.subset_span ⟨(genToMF Y A X k q).symm
      ⟨⟨(genToMF Y A X k q g).1.1,
        ((constMap A X k).comp (evalBase A X k)).comp (genToMF Y A X k q g).1.2⟩,
        (genToMF Y A X k q g).2⟩, ?_, ⟨ω, rfl⟩⟩
    intro m v w
    rfl
  · intro u v hu hv
    rw [map_add]
    exact (constSubK Y A X k (colDeg k + q)).add_mem hu hv

private theorem lof_aug_congr' {n : ℕ} {g₁ g₂ : AugmentedGenKN Y A X k n} (he : g₁ = g₂)
    (u : AugmentedOr Y A X g₁.1.1) (v : AugmentedOr Y A X g₂.1.1) (huv : HEq u v) :
    DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun r => AugmentedOr Y A X r.1.1) g₁ u =
      DirectSum.lof ℤ (AugmentedGenKN Y A X k n) (fun r => AugmentedOr Y A X r.1.1) g₂ v := by
  subst he
  cases eq_of_heq huv
  rfl

theorem constProj_eq_self (q : ℕ) {x : augmentedChainK Y A X k (colDeg k + q)}
    (hx : x ∈ constSubK Y A X k (colDeg k + q)) :
    constProj Y A X k q x = x := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨g, hg, ω, rfl⟩
    rcases g with ⟨⟨⟨i, k', f, cont⟩, hdeg⟩, hk⟩
    change k' = k at hk
    subst k'
    rw [constProj, LinearMap.comp_apply, LinearMap.comp_apply, toColMF_lof, post_lof, fromColMF_lof]
    have hgen : (genToMF Y A X k q).symm
        ⟨⟨(genToMF Y A X k q ⟨⟨⟨i, k, f, cont⟩, hdeg⟩, rfl⟩).1.1,
          ((constMap A X k).comp (evalBase A X k)).comp
            (genToMF Y A X k q ⟨⟨⟨i, k, f, cont⟩, hdeg⟩, rfl⟩).1.2⟩,
          (genToMF Y A X k q ⟨⟨⟨i, k, f, cont⟩, hdeg⟩, rfl⟩).2⟩ =
        ⟨⟨⟨i, k, f, cont⟩, hdeg⟩, rfl⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      change AugmentedGen.mk i k (fun z => f (z.1, baseProd A k)) _ =
        AugmentedGen.mk i k f cont
      congr 1
      funext ⟨m, v⟩
      exact (hg m v (baseProd A k)).symm
    exact lof_aug_congr' Y A X k hgen ω ω HEq.rfl
  · rw [map_zero]
  · intro u v _ _ hu hv
    rw [map_add, hu, hv]
  · intro c u _ hu
    rw [map_smul, hu]

theorem constProj_diff (q : ℕ) (x : augmentedChainK Y A X k (colDeg k + q + 1)) :
    augmentedDiffK Y A X k (colDeg k + q) (constProj Y A X k (q + 1) x) =
      constProj Y A X k q (augmentedDiffK Y A X k (colDeg k + q) x) := by
  simp only [constProj, LinearMap.comp_apply]
  rw [fromColMF_diff, post_diff, toColMF_diff]

end ConstSubmodule

/-! ### Main theorem `EQ_MF_AUG_E1` -/

private noncomputable def columnHomologyCast {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X]
    (k : A →₀ ℕ) {n m : ℕ} (h : n = m) :
    augmentedColumnHomology Y A X k n ≃ₗ[ℤ] augmentedColumnHomology Y A X k m := by
  subst h
  exact LinearEquiv.refl ℤ _

theorem proved :
    AugmentedE1Statement ∧
    (∀ {I : Type} (Y : MFSet I), Y.toFaceIndex.IsSaturated →
      ∀ (A X : Type) [TopologicalSpace X] (k : A →₀ ℕ),
        let S := fun n => Submodule.span ℤ
          {x : augmentedChainK Y A X k n | ∃ g : AugmentedGenKN Y A X k n,
            (∀ (m : Y.toFaceIndex.cell g.1.1.i) (v w : (a : A) → mfSimplex (g.1.1.k a)),
              g.1.1.f (m, v) = g.1.1.f (m, w)) ∧
            x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenKN Y A X k n)
              (fun p => AugmentedOr Y A X p.1.1) g)}
        (∀ n (z : augmentedCyclesK Y A X k n),
          ∃ b : augmentedChainK Y A X k (n + 1), z.val - augmentedDiffK Y A X k n b ∈ S n) ∧
        (∀ n (x : augmentedChainK Y A X k (n + 1)), augmentedDiffK Y A X k n x ∈ S n →
          ∃ b ∈ S (n + 1), augmentedDiffK Y A X k n b = augmentedDiffK Y A X k n x)) := by
  constructor
  · -- Part 1: `AugmentedE1Statement`
    intro I Y hsat A X _ k
    refine ⟨fun q =>
      (postH Y (evalBase A X k) q).comp
        ((toColMFH Y A X k q).comp
          (columnHomologyCast Y A X k (Nat.add_comm q (colDeg k))).toLinearMap),
      fun q => ?_⟩
    have hleft : Function.LeftInverse (postH Y (evalBase A X k) q) (postH Y (constMap A X k) q) := by
      intro x
      change ((postH Y (evalBase A X k) q).comp (postH Y (constMap A X k) q)) x = x
      rw [← postH_comp, evalBase_comp_constMap, postH_id]
      rfl
    have hright : Function.RightInverse (postH Y (evalBase A X k) q) (postH Y (constMap A X k) q) := by
      intro x
      change ((postH Y (constMap A X k) q).comp (postH Y (evalBase A X k) q)) x = x
      rw [← postH_comp]
      have hhom := postH_eq_of_homotopy Y hsat
        (ContinuousMap.id _) ((constMap A X k).comp (evalBase A X k))
        (mapSpaceHomotopy A X k) (mapSpaceHomotopy_zero A X k) (mapSpaceHomotopy_one A X k) q
      rw [hhom, postH_id]
      rfl
    have hbij : Function.Bijective ⇑(postH Y (evalBase A X k) q) :=
      ⟨hright.injective, hleft.surjective⟩
    exact hbij.comp ((toColMFH_bijective Y A X k q).comp
      (columnHomologyCast Y A X k (Nat.add_comm q (colDeg k))).bijective)
  · -- Part 2: constant-generator representatives
    intro I Y hsat A X _ k
    dsimp only
    obtain ⟨H, hH0, hHsucc⟩ := MFCylHomotopy.proved Y hsat
      C(SimplexProd A k, X) C(SimplexProd A k, X)
      (ContinuousMap.id _) ((constMap A X k).comp (evalBase A X k))
      (mapSpaceHomotopy A X k) (mapSpaceHomotopy_zero A X k) (mapSpaceHomotopy_one A X k)
    constructor
    · -- Part 2a: every cycle is homologous to an element of `S n`
      intro n z
      by_cases hlt : n < colDeg k
      · refine ⟨0, ?_⟩
        rw [augmentedChainK_eq_zero_of_lt Y A X k hlt z.1, map_zero, sub_zero]
        exact Submodule.zero_mem _
      · obtain ⟨q, rfl⟩ : ∃ q, colDeg k + q = n := ⟨n - colDeg k, by omega⟩
        let b : augmentedChainK Y A X k (colDeg k + q + 1) :=
          -fromColMF Y A X k (q + 1) (H q (toColMF Y A X k q z.1))
        refine ⟨b, ?_⟩
        have hdiff_b : augmentedDiffK Y A X k (colDeg k + q) b =
            z.1 - constProj Y A X k q z.1 := by
          simp only [b, map_neg, fromColMF_diff]
          have hmf : mfDiff Y.toFaceIndex C(SimplexProd A k, X) q (H q (toColMF Y A X k q z.1)) =
              post Y ((constMap A X k).comp (evalBase A X k)) q (toColMF Y A X k q z.1) -
                toColMF Y A X k q z.1 := by
            cases q with
            | zero =>
              have h0 := LinearMap.congr_fun hH0 (toColMF Y A X k 0 z.1)
              change mfDiff Y.toFaceIndex C(SimplexProd A k, X) 0 (H 0 (toColMF Y A X k 0 z.1)) =
                post Y ((constMap A X k).comp (evalBase A X k)) 0 (toColMF Y A X k 0 z.1) -
                  post Y (ContinuousMap.id _) 0 (toColMF Y A X k 0 z.1) at h0
              rw [post_id, LinearMap.id_apply] at h0
              exact h0
            | succ m =>
              have hm := LinearMap.congr_fun (hHsucc m) (toColMF Y A X k (m + 1) z.1)
              change mfDiff Y.toFaceIndex C(SimplexProd A k, X) (m + 1)
                    (H (m + 1) (toColMF Y A X k (m + 1) z.1)) +
                  H m (mfDiff Y.toFaceIndex C(SimplexProd A k, X) m
                    (toColMF Y A X k (m + 1) z.1)) =
                post Y ((constMap A X k).comp (evalBase A X k)) (m + 1)
                    (toColMF Y A X k (m + 1) z.1) -
                  post Y (ContinuousMap.id _) (m + 1) (toColMF Y A X k (m + 1) z.1) at hm
              have hz0 : mfDiff Y.toFaceIndex C(SimplexProd A k, X) m
                  (toColMF Y A X k (m + 1) z.1) = 0 := by
                rw [← toColMF_diff]
                have hz : augmentedDiffK Y A X k (colDeg k + m) z.1 = 0 := z.2
                rw [hz, map_zero]
              rw [hz0, map_zero, add_zero, post_id, LinearMap.id_apply] at hm
              exact hm
          rw [hmf, map_sub, fromColMF_toColMF]
          change -(constProj Y A X k q z.1 - z.1) = z.1 - constProj Y A X k q z.1
          abel
        rw [hdiff_b, sub_sub_cancel]
        exact constProj_mem Y A X k q z.1
    · -- Part 2b: every boundary lying in `S n` is the boundary of an element of `S (n + 1)`
      intro n x hx
      by_cases hlt : n < colDeg k
      · refine ⟨0, Submodule.zero_mem _, ?_⟩
        rw [map_zero]
        exact (augmentedChainK_eq_zero_of_lt Y A X k hlt (augmentedDiffK Y A X k n x)).symm
      · obtain ⟨q, rfl⟩ : ∃ q, colDeg k + q = n := ⟨n - colDeg k, by omega⟩
        refine ⟨constProj Y A X k (q + 1) x, constProj_mem Y A X k (q + 1) x, ?_⟩
        rw [constProj_diff, constProj_eq_self Y A X k q hx]

end ImplicitAtlas.Full.EQ.MFAugE1

end
