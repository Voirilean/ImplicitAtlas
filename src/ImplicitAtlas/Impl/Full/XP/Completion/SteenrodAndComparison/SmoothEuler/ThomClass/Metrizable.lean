import Mathlib

/-!
The total space of a fibre bundle with normed model fibre over a metrizable base is metrizable.
A partition of unity `φ` subordinate to the trivialization domains embeds the total space into
`B × ℓ^∞(B, ℝ × F)` by `v ↦ (π v, i ↦ (φ_i (π v), φ_i (π v) • h (c_i v)))`, where `c_i` is the
fibre coordinate of the trivialization at `i` and `h` is the embedding of `F` onto its unit ball.
-/

noncomputable section
open Set Filter Topology Bundle TopologicalSpace
open scoped ENNReal

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass

theorem metrizableSpace_totalSpace (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Type) [TopologicalSpace B] [MetrizableSpace B] (E : B → Type)
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E] :
    MetrizableSpace (TotalSpace F E) := by
  classical
  letI := TopologicalSpace.metrizableSpaceMetric B
  set e : B → Trivialization F (TotalSpace.proj : TotalSpace F E → B) :=
    fun i => trivializationAt F E i with he
  obtain ⟨φ, hφ⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set B)) isClosed_univ
    (fun i => (e i).baseSet) (fun i => (e i).open_baseSet)
    (fun b _ => mem_iUnion.2 ⟨b, FiberBundle.mem_baseSet_trivializationAt F E b⟩)
  set h : F → F := fun w => (Homeomorph.unitBall w : F) with hh
  have hh1 : ∀ w, ‖h w‖ ≤ 1 := fun w => by
    have := (Homeomorph.unitBall w).2
    rw [mem_ball_zero_iff] at this
    exact this.le
  have hhind : IsInducing h := IsInducing.subtypeVal.comp Homeomorph.unitBall.isInducing
  have hhinj : Function.Injective h :=
    Subtype.val_injective.comp Homeomorph.unitBall.injective
  set ψ : B → TotalSpace F E → ℝ × F :=
    fun i v => (φ i v.proj, φ i v.proj • h (e i v).2) with hψ
  have hφ1 : ∀ i b, ‖φ i b‖ ≤ 1 := fun i b => by
    rw [Real.norm_of_nonneg (φ.nonneg i b)]
    exact φ.le_one i b
  have hψ1 : ∀ i v, ‖ψ i v‖ ≤ 1 := fun i v => by
    refine max_le (hφ1 i v.proj) ?_
    change ‖φ i v.proj • h (e i v).2‖ ≤ 1
    rw [norm_smul]
    exact mul_le_one₀ (hφ1 i v.proj) (norm_nonneg _) (hh1 _)
  have hmem : ∀ v, Memℓp (fun i => ψ i v) ∞ := fun v =>
    memℓp_infty ⟨1, by rintro _ ⟨i, rfl⟩; exact hψ1 i v⟩
  set Ψ : TotalSpace F E → lp (fun _ : B => ℝ × F) ∞ :=
    fun v => ⟨fun i => ψ i v, hmem v⟩ with hΨ
  have hproj : Continuous (TotalSpace.proj : TotalSpace F E → B) :=
    FiberBundle.continuous_proj F E
  have hψc : ∀ i, Continuous (ψ i) := by
    intro i
    refine (((φ i).continuous.comp hproj).prod_mk ?_)
    refine continuous_of_tsupport fun v hv => ?_
    have hv' : v.proj ∈ (e i).baseSet := by
      have h1 : tsupport (fun v : TotalSpace F E => φ i v.proj • h (e i v).2) ⊆
          TotalSpace.proj ⁻¹' tsupport (φ i) := by
        refine closure_minimal (fun w hw => ?_) ((isClosed_tsupport _).preimage hproj)
        refine subset_tsupport _ fun h0 => hw ?_
        change φ i w.proj • h (e i w).2 = 0
        rw [show φ i w.proj = 0 from h0, zero_smul]
      exact hφ i (h1 hv)
    have hsrc : v ∈ (e i).source := (e i).mem_source.2 hv'
    have hc : ContinuousAt (fun v => (e i v).2) v :=
      ((e i).continuousOn.continuousAt ((e i).open_source.mem_nhds hsrc)).snd
    exact ((φ i).continuous.comp hproj).continuousAt.smul (hhind.continuous.continuousAt.comp hc)
  have hΨc : Continuous Ψ := by
    rw [continuous_iff_continuousAt]
    intro v0
    obtain ⟨N, hN, hfin⟩ := φ.locallyFinite v0.proj
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have h1 : ∀ᶠ v in 𝓝 v0, v.proj ∈ N := hproj.continuousAt.preimage_mem_nhds hN
    have h2 : ∀ᶠ v in 𝓝 v0, ∀ i ∈ hfin.toFinset, dist (ψ i v) (ψ i v0) < ε / 2 := by
      rw [eventually_all_finset]
      intro i _
      exact Metric.tendsto_nhds.1 (hψc i).continuousAt (ε / 2) (half_pos hε)
    filter_upwards [h1, h2] with v hv1 hv2
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    rw [dist_eq_norm]
    refine lp.norm_le_of_forall_le (half_pos hε).le fun i => ?_
    change ‖ψ i v - ψ i v0‖ ≤ ε / 2
    by_cases hi : i ∈ hfin.toFinset
    · rw [← dist_eq_norm]
      exact (hv2 i hi).le
    · have hz : ∀ w : TotalSpace F E, w.proj ∈ N → ψ i w = 0 := by
        intro w hw
        have : φ i w.proj = 0 := by
          by_contra hne
          exact hi (hfin.mem_toFinset.2 ⟨w.proj, hne, hw⟩)
        simp [hψ, this]
      rw [hz v hv1, hz v0 (mem_of_mem_nhds hN), sub_zero, norm_zero]
      exact (half_pos hε).le
  set Φ : TotalSpace F E → B × lp (fun _ : B => ℝ × F) ∞ := fun v => (v.proj, Ψ v) with hΦ
  have hpos : ∀ b : B, ∃ i, 0 < φ i b := fun b => φ.exists_pos (mem_univ b)
  have hsrc : ∀ (i : B) (v : TotalSpace F E), 0 < φ i v.proj → v ∈ (e i).source := by
    intro i v hv
    exact (e i).mem_source.2 (hφ i (subset_tsupport _ hv.ne'))
  have hinj : Function.Injective Φ := by
    intro v w hvw
    have h1 : v.proj = w.proj := congrArg Prod.fst hvw
    obtain ⟨i, hi⟩ := hpos v.proj
    have h2 : ψ i v = ψ i w :=
      congrArg (fun x : B × lp (fun _ : B => ℝ × F) ∞ => (x.2 : B → ℝ × F) i) hvw
    have h3 : φ i v.proj • h (e i v).2 = φ i v.proj • h (e i w).2 := by
      have := congrArg Prod.snd h2
      simpa [hψ, ← h1] using this
    have h4 : (e i v).2 = (e i w).2 := hhinj (smul_right_injective F hi.ne' h3)
    have hv := hsrc i v hi
    have hw := hsrc i w (h1 ▸ hi)
    refine (e i).injOn hv hw (Prod.ext ?_ h4)
    exact ((e i).coe_fst hv).trans (h1.trans ((e i).coe_fst hw).symm)
  have hind : IsInducing Φ := by
    refine isInducing_iff_nhds.2 fun v0 => le_antisymm ?_ ?_
    · exact (hproj.prod_mk hΨc).continuousAt.le_comap
    obtain ⟨i, hi⟩ := hpos v0.proj
    have hv0 := hsrc i v0 hi
    set l := comap Φ (𝓝 (Φ v0)) with hl
    have hΦt : Tendsto Φ l (𝓝 (Φ v0)) := tendsto_comap
    have hbase : Tendsto (fun v => v.proj) l (𝓝 v0.proj) :=
      (continuous_fst.tendsto _).comp hΦt
    have heval : Tendsto (fun v => ψ i v) l (𝓝 (ψ i v0)) := by
      have hc : Continuous fun x : lp (fun _ : B => ℝ × F) ∞ => (x : B → ℝ × F) i :=
        (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by
          rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
          exact lp.norm_apply_le_norm ENNReal.top_ne_zero (x - y) i).continuous
      exact ((hc.comp continuous_snd).tendsto (Φ v0)).comp hΦt
    have hfst : Tendsto (fun v => φ i v.proj) l (𝓝 (φ i v0.proj)) :=
      (continuous_fst.tendsto _).comp heval
    have hsnd : Tendsto (fun v => φ i v.proj • h (e i v).2) l
        (𝓝 (φ i v0.proj • h (e i v0).2)) := (continuous_snd.tendsto _).comp heval
    have hev : ∀ᶠ v in l, 0 < φ i v.proj := hfst.eventually_const_lt hi
    have hcoord : Tendsto (fun v => h (e i v).2) l (𝓝 (h (e i v0).2)) := by
      have := (hfst.inv₀ hi.ne').smul hsnd
      rw [inv_smul_smul₀ hi.ne'] at this
      refine this.congr' ?_
      filter_upwards [hev] with v hv
      exact inv_smul_smul₀ hv.ne' _
    have hfib : Tendsto (fun v => (e i v).2) l (𝓝 (e i v0).2) :=
      hhind.tendsto_nhds_iff.2 hcoord
    have hpair : Tendsto (fun v => (v.proj, (e i v).2)) l (𝓝 (e i v0)) := by
      have h0 : e i v0 = (v0.proj, (e i v0).2) :=
        Prod.ext ((e i).coe_fst hv0) rfl
      rw [h0]
      exact hbase.prod_mk_nhds hfib
    have htgt : e i v0 ∈ (e i).target := (e i).map_source hv0
    have hsymm : ContinuousAt (e i).toPartialHomeomorph.symm (e i v0) :=
      (e i).toPartialHomeomorph.continuousAt_symm htgt
    have hfinal := hsymm.tendsto.comp hpair
    have hback : (e i).toPartialHomeomorph.symm (e i v0) = v0 :=
      (e i).toPartialHomeomorph.left_inv hv0
    rw [hback] at hfinal
    refine tendsto_id'.1 (hfinal.congr' ?_)
    filter_upwards [hev] with v hv
    have hvs := hsrc i v hv
    have h0 : (v.proj, (e i v).2) = e i v := Prod.ext ((e i).coe_fst hvs).symm rfl
    change (e i).toPartialHomeomorph.symm (v.proj, (e i v).2) = v
    rw [h0]
    exact (e i).toPartialHomeomorph.left_inv hvs
  exact (IsEmbedding.mk hind hinj).metrizableSpace

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass
