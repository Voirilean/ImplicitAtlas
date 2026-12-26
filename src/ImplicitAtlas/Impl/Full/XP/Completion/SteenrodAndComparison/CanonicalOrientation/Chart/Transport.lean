import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Homology
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart.Product

/-! Independence of the local product structure and of the trivialization.  Two product structures
`ψ₀`, `ψ₁` at `y`, read in trivializations `e₀`, `e₁`, differ by `θ = ψ₀⁻¹ ∘ ψ₁`, and `θ` is
homotopic through maps of punctured pairs to the linear automorphism `e₀ ∘ e₁⁻¹` of `ℝ^r` at the
base point, times the identity of the regular locus. -/

noncomputable section
open Bundle TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart

open ImplicitAtlas ImplicitAtlas.Full

variable {B : Type} [TopologicalSpace B] [T2Space B] {n r : ℕ}
  [ChartedSpace (VFC.Rn n) B] [IsManifold 𝓘(ℝ, VFC.Rn n) ∞ B]
  {E : B → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace (VFC.Rn r) E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
  [ContMDiffVectorBundle ∞ (VFC.Rn r) E 𝓘(ℝ, VFC.Rn n)]
  {ι : Type} {k : ι → ℕ} (s : VFC.Sec n r E) (D : Thickening n r E k)

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem exists_transport (R : Type) [CommRing R] (I : Finset ι) (y : thickRegular s D I)
    (e₀ e₁ : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e₀] [MemTrivializationAtlas e₁]
    (h₀ : y.val.val.1 ∈ e₀.baseSet) (h₁ : y.val.val.1 ∈ e₁.baseSet)
    (M₀ M₁ : Opens (VFC.Rn r × thickRegular s D I))
    (hyM₀ : ((0 : VFC.Rn r), y) ∈ M₀) (hyM₁ : ((0 : VFC.Rn r), y) ∈ M₁)
    (ψ₀ : C(M₀, B × Obs k I)) (ψ₁ : C(M₁, B × Obs k I))
    (hψ₀ : Topology.IsOpenEmbedding ψ₀)
    (h0₀ : ∀ z : M₀, z.val.1 = 0 → ψ₀ z = z.val.2.val.val)
    (h0₁ : ∀ z : M₁, z.val.1 = 0 → ψ₁ z = z.val.2.val.val)
    (hb₀ : ∀ z, (ψ₀ z).1 ∈ e₀.baseSet) (hb₁ : ∀ z, (ψ₁ z).1 ∈ e₁.baseSet)
    (heq₀ : ∀ z, fibreEq s D e₀ I (ψ₀ z) = z.val.1)
    (heq₁ : ∀ z, fibreEq s D e₁ I (ψ₁ z) = z.val.1) :
    ∃ (M : Opens (VFC.Rn r × thickRegular s D I)) (hyM : ((0 : VFC.Rn r), y) ∈ M)
      (j : C(M, M₁)) (θ : C(M, M₀)),
      Topology.IsOpenEmbedding j ∧ (∀ z, (j z).val = z.val) ∧ (∀ z, ψ₀ (θ z) = ψ₁ (j z)) ∧
      (θ ⟨_, hyM⟩).val = ((0 : VFC.Rn r), y) ∧
      ∀ (f g : C(M, VFC.Rn r × thickRegular s D I)),
        (∀ z, f z = ((e₀.continuousLinearEquivAt ℝ _ h₀)
          ((e₁.continuousLinearEquivAt ℝ _ h₁).symm z.val.1), z.val.2)) →
        (∀ z, g z = (θ z).val) →
        ∀ (hf : Set.MapsTo f {(⟨_, hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
          (hg : Set.MapsTo g {(⟨_, hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ)
          (m : ℕ) (a : HA.pointH R (⟨_, hyM⟩ : M) m),
          HA.pointMap R (⟨_, hyM⟩ : M) ((0 : VFC.Rn r), y) m f hf a =
            HA.pointMap R (⟨_, hyM⟩ : M) ((0 : VFC.Rn r), y) m g hg a := by
  haveI : Nonempty M₀ := ⟨⟨_, hyM₀⟩⟩
  let g₀ := hψ₀.toPartialHomeomorph ψ₀
  have hg₀s : g₀.source = Set.univ := hψ₀.toPartialHomeomorph_source ψ₀
  have hg₀t : g₀.target = Set.range ψ₀ := hψ₀.toPartialHomeomorph_target ψ₀
  have hr : ∀ w ∈ Set.range ψ₀, ψ₀ (g₀.symm w) = w := by
    rintro _ ⟨a, rfl⟩
    have h : g₀.symm (ψ₀ a) = a := g₀.left_inv (x := a) (by rw [hg₀s]; trivial)
    rw [h]
  let W : Set (VFC.Rn r × thickRegular s D I) := Subtype.val '' (ψ₁ ⁻¹' Set.range ψ₀)
  have hW : IsOpen W :=
    M₁.2.isOpenMap_subtype_val _ (hψ₀.isOpen_range.preimage ψ₁.continuous)
  have hpt : ((0 : VFC.Rn r), y) ∈ W := by
    refine ⟨⟨_, hyM₁⟩, ⟨⟨_, hyM₀⟩, ?_⟩, rfl⟩
    rw [h0₀ _ rfl, h0₁ _ rfl]
  obtain ⟨u, v, hu, hv, h0u, hyv, huv⟩ := isOpen_prod_iff.1 hW 0 y hpt
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hu 0 h0u
  let M : Opens (VFC.Rn r × thickRegular s D I) :=
    ⟨Metric.ball 0 δ ×ˢ v, Metric.isOpen_ball.prod hv⟩
  have hyM : ((0 : VFC.Rn r), y) ∈ M := ⟨Metric.mem_ball_self hδ, hyv⟩
  have hMW : ∀ q ∈ M, q ∈ W := fun q hq => huv ⟨hball hq.1, hq.2⟩
  have hMM₁ : ∀ q ∈ M, q ∈ M₁ := fun q hq => by
    obtain ⟨z, _, rfl⟩ := hMW q hq
    exact z.2
  let j : C(M, M₁) := ⟨fun z => ⟨z.val, hMM₁ _ z.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hj : Topology.IsOpenEmbedding j :=
    (M₁.2.isOpenEmbedding_subtypeVal.of_comp_iff j).1 M.2.isOpenEmbedding_subtypeVal
  have hrange : ∀ z : M, ψ₁ (j z) ∈ Set.range ψ₀ := by
    intro z
    obtain ⟨w, hw, e⟩ := hMW z.val z.2
    have h : j z = w := Subtype.ext e.symm
    rw [h]
    exact hw
  have hscale : ∀ (z : M) (t : unitInterval), ((t : ℝ) • z.val.1, z.val.2) ∈ M := by
    intro z t
    refine ⟨?_, z.2.2⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) t.2.2) (mem_ball_zero_iff.1 z.2.1)
  have hv1 : Continuous fun p : M × unitInterval => p.1.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hv2 : Continuous fun p : M × unitInterval => p.1.val.2 :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous fun p : M × unitInterval => (p.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  let σ : C(M × unitInterval, M) :=
    ⟨fun p => ⟨((p.2 : ℝ) • p.1.val.1, p.1.val.2), hscale p.1 p.2⟩,
      Continuous.subtype_mk ((ht.smul hv1).prod_mk hv2) _⟩
  let τ : C(M × unitInterval, M₀) := ⟨fun p => g₀.symm (ψ₁ (j (σ p))),
    g₀.continuousOn_symm.comp_continuous (ψ₁.continuous.comp (j.continuous.comp σ.continuous))
      fun p => by
        rw [hg₀t]
        exact hrange (σ p)⟩
  have hτ : ∀ p, ψ₀ (τ p) = ψ₁ (j (σ p)) := fun p => hr _ (hrange (σ p))
  have hσ1 : ∀ z : M, σ (z, 1) = z := fun z =>
    Subtype.ext (Prod.ext (one_smul ℝ z.val.1) rfl)
  have hσ0 : ∀ z : M, ψ₁ (j (σ (z, 0))) = z.val.2.val.val := by
    intro z
    rw [h0₁ _ (zero_smul ℝ z.val.1)]
    rfl
  have hbase : ∀ z : M, z.val.2.val.val.1 ∈ e₁.baseSet ∩ e₀.baseSet := by
    intro z
    refine ⟨?_, ?_⟩
    · have h := hb₁ (j (σ (z, 0)))
      rwa [hσ0] at h
    · have h := hb₀ (τ (z, 0))
      rwa [hτ, hσ0] at h
  have hzeq : ∀ z : thickRegular s D I, z.val.val.1 ∈ e₀.baseSet →
      fibreEq s D e₀ I z.val.val = 0 := by
    intro z hz
    show (e₀ (TotalSpace.mk' (VFC.Rn r) z.val.val.1
      (thickEq s D I z.val.val.1 z.val.val.2))).2 = 0
    rw [z.val.property.2]
    exact (e₀.continuousLinearEquivAt ℝ _ hz).map_zero
  have hτ0 : ∀ z : M, (τ (z, 0)).val.2 = z.val.2 := by
    intro z
    have h1 : ψ₀ (τ (z, 0)) = z.val.2.val.val := by rw [hτ, hσ0]
    have h2 : (τ (z, 0)).val.1 = 0 := by
      rw [← heq₀, h1]
      exact hzeq _ (hbase z).2
    rw [h0₀ _ h2] at h1
    exact Subtype.ext (Subtype.ext h1)
  have hτt : ∀ z : M, z.val.1 = 0 → ∀ t, τ (z, t) = τ (z, 0) := by
    intro z hz t
    have h : σ (z, t) = σ (z, 0) := by
      apply Subtype.ext
      show ((t : ℝ) • z.val.1, z.val.2) = (((0 : unitInterval) : ℝ) • z.val.1, z.val.2)
      rw [hz, smul_zero, smul_zero]
    show g₀.symm (ψ₁ (j (σ (z, t)))) = g₀.symm (ψ₁ (j (σ (z, 0))))
    rw [h]
  let G : B → VFC.Rn r →L[ℝ] VFC.Rn r := fun b => (e₁.coordChangeL ℝ e₀ b : _)
  have hG : ∀ q : B × Obs k I, q.1 ∈ e₁.baseSet ∩ e₀.baseSet →
      fibreEq s D e₀ I q = G q.1 (fibreEq s D e₁ I q) := by
    intro q hq
    show _ = e₁.coordChangeL ℝ e₀ q.1 (fibreEq s D e₁ I q)
    rw [e₁.coordChangeL_apply e₀ hq]
    unfold fibreEq
    rw [e₁.symm_apply_apply_mk hq.1]
  have hGinj : ∀ b, b ∈ e₁.baseSet ∩ e₀.baseSet → ∀ w, G b w = 0 → w = 0 := by
    intro b _ w hw
    exact (e₁.coordChangeL ℝ e₀ b).map_eq_zero_iff.1 hw
  have hGcont := continuousOn_coordChange ℝ e₁ e₀
  have hθ1 : ∀ p : M × unitInterval,
      (τ p).val.1 = G (ψ₁ (j (σ p))).1 ((p.2 : ℝ) • p.1.val.1) := by
    intro p
    have hb1 : (ψ₁ (j (σ p))).1 ∈ e₁.baseSet := hb₁ _
    have hb0' : (ψ₁ (j (σ p))).1 ∈ e₀.baseSet := by
      have h := hb₀ (τ p)
      rwa [hτ] at h
    rw [← heq₀ (τ p), hτ, hG _ ⟨hb1, hb0'⟩, heq₁]
    rfl
  have hbψ : ∀ p : M × unitInterval, (ψ₁ (j (σ p))).1 ∈ e₁.baseSet ∩ e₀.baseSet := by
    intro p
    refine ⟨hb₁ _, ?_⟩
    have h := hb₀ (τ p)
    rwa [hτ] at h
  let θ : C(M, M₀) := τ.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const M 1))
  have hθψ : ∀ z, ψ₀ (θ z) = ψ₁ (j z) := by
    intro z
    show ψ₀ (τ (z, 1)) = _
    rw [hτ, hσ1]
  have hθpt : (θ ⟨_, hyM⟩).val = ((0 : VFC.Rn r), y) := by
    have h1 : τ (⟨_, hyM⟩, 1) = τ (⟨_, hyM⟩, 0) := hτt _ rfl 1
    refine Prod.ext ?_ ?_
    · show (τ (⟨_, hyM⟩, 1)).val.1 = 0
      rw [hθ1]
      show G _ (((1 : unitInterval) : ℝ) • (0 : VFC.Rn r)) = 0
      rw [smul_zero, map_zero]
    · show (τ (⟨_, hyM⟩, 1)).val.2 = y
      rw [h1, hτ0]
  refine ⟨M, hyM, j, θ, hj, fun _ => rfl, hθψ, hθpt, ?_⟩
  intro f g hfdef hgdef hf hg m a
  have hGx : ∀ w, G y.val.val.1 w = (e₀.continuousLinearEquivAt ℝ _ h₀)
      ((e₁.continuousLinearEquivAt ℝ _ h₁).symm w) := by
    intro w
    show e₁.coordChangeL ℝ e₀ y.val.val.1 w = _
    rw [e₁.coordChangeL_apply e₀ ⟨h₁, h₀⟩]
    rfl
  have hβ : Continuous fun z : M => z.val.2.val.val.1 :=
    continuous_fst.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val)))
  have hGc : Continuous fun z : M => G z.val.2.val.val.1 := hGcont.comp_continuous hβ hbase
  have hw1 : Continuous fun z : M => z.val.1 := continuous_fst.comp continuous_subtype_val
  have hw2 : Continuous fun z : M => z.val.2 := continuous_snd.comp continuous_subtype_val
  let mid : C(M, VFC.Rn r × thickRegular s D I) :=
    ⟨fun z => (G z.val.2.val.val.1 z.val.1, z.val.2), (hGc.clm_apply hw1).prod_mk hw2⟩
  have hne : ∀ z : M, z ≠ ⟨_, hyM⟩ → z.val.1 = 0 → z.val.2 = y → False := by
    intro z hz h1 h2
    exact hz (Subtype.ext (Prod.ext h1 h2))
  have hmid : Set.MapsTo mid {(⟨_, hyM⟩ : M)}ᶜ {((0 : VFC.Rn r), y)}ᶜ := by
    intro z hz h
    have h2 : z.val.2 = y := congrArg Prod.snd h
    have h1 : G z.val.2.val.val.1 z.val.1 = 0 := congrArg Prod.fst h
    exact hne z hz (hGinj _ (hbase z) _ h1) h2
  let Ha : C(M × unitInterval, VFC.Rn r × thickRegular s D I) :=
    ⟨fun p => (((1 - (p.2 : ℝ)) • G y.val.val.1 + (p.2 : ℝ) • G p.1.val.2.val.val.1) p.1.val.1,
        p.1.val.2),
      ((((continuous_const.sub ht).smul continuous_const).add
        (ht.smul (hGc.comp continuous_fst))).clm_apply hv1).prod_mk hv2⟩
  let Hb : C(M × unitInterval, VFC.Rn r × thickRegular s D I) :=
    ⟨fun p => (G (ψ₁ (j (σ p))).1 p.1.val.1, (τ p).val.2),
      ((hGcont.comp_continuous (continuous_fst.comp
        (ψ₁.continuous.comp (j.continuous.comp σ.continuous))) hbψ).clm_apply hv1).prod_mk
        (continuous_snd.comp (continuous_subtype_val.comp τ.continuous))⟩
  refine (pointMap_homotopy R _ _ m f mid hf hmid Ha ?_ ?_ ?_ a).trans
    (pointMap_homotopy R _ _ m mid g hmid hg Hb ?_ ?_ ?_ a)
  · intro z
    rw [hfdef, ← hGx]
    refine Prod.ext ?_ rfl
    show G y.val.val.1 z.val.1 = ((1 - ((0 : unitInterval) : ℝ)) • G y.val.val.1 +
      ((0 : unitInterval) : ℝ) • G z.val.2.val.val.1) z.val.1
    simp
  · intro z
    refine Prod.ext ?_ rfl
    show G z.val.2.val.val.1 z.val.1 = ((1 - ((1 : unitInterval) : ℝ)) • G y.val.val.1 +
      ((1 : unitInterval) : ℝ) • G z.val.2.val.val.1) z.val.1
    simp
  · intro z hz t h
    have h2 : z.val.2 = y := congrArg Prod.snd h
    have h1 : ((1 - (t : ℝ)) • G y.val.val.1 + (t : ℝ) • G z.val.2.val.val.1) z.val.1 = 0 :=
      congrArg Prod.fst h
    have h3 : (1 - (t : ℝ)) • G y.val.val.1 z.val.1 + (t : ℝ) • G y.val.val.1 z.val.1 =
        G y.val.val.1 z.val.1 := by
      rw [← add_smul, sub_add_cancel, one_smul]
    rw [h2] at h1
    exact hne z hz (hGinj _ ⟨h₁, h₀⟩ _ (h3.symm.trans h1)) h2
  · intro z
    show (G z.val.2.val.val.1 z.val.1, z.val.2) = (G (ψ₁ (j (σ (z, 0)))).1 z.val.1,
      (τ (z, 0)).val.2)
    rw [hσ0, hτ0]
  · intro z
    rw [hgdef]
    show (τ (z, 1)).val = (G (ψ₁ (j (σ (z, 1)))).1 z.val.1, (τ (z, 1)).val.2)
    refine Prod.ext ?_ rfl
    rw [hθ1]
    show G _ (((1 : unitInterval) : ℝ) • z.val.1) = _
    rw [Set.Icc.coe_one, one_smul]
  · intro z hz t h
    have h2 : (τ (z, t)).val.2 = y := congrArg Prod.snd h
    have h1 : G (ψ₁ (j (σ (z, t)))).1 z.val.1 = 0 := congrArg Prod.fst h
    have h0 := hGinj _ (hbψ (z, t)) _ h1
    rw [hτt z h0 t, hτ0] at h2
    exact hne z hz h0 h2

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.CanonicalOrientation.Chart
end
