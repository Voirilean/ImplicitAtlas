import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.LocalPair

/-!
# Finitely many matched charts over a compact part of the smooth locus

`existsMatchedPair_nodal` gives matched unit product charts at every smooth point of the central
fibre.  Compactness of the image of `K ∪ {marks}` in the total space produces a finite subcover
by the radius `1/2` discs, and the base domains are intersected.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

theorem exists_matched_charts_nodal :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      ∀ (K : Set (F.obj b).val.curve.C), IsCompact K →
        (∀ x ∈ K, x ∉ (F.obj b).val.curve.nodes) →
        ∃ (m : ℕ) (V : Set F.B) (V' : Set Q.B) (W : Fin m → Set F.T) (W' : Fin m → Set Q.T)
          (φ : Fin m → F.T → ℂ) (φ' : Fin m → Q.T → ℂ)
          (ψ : Fin m → ℂ → F.B → F.T) (ψ' : Fin m → ℂ → Q.B → Q.T),
          IsOpen V ∧ b ∈ V ∧ IsOpen V' ∧ c ∈ V' ∧
          (∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
          ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
          ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
            (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
            ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
          (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)) ∧
          (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
            ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
            ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
              (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
            (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
              ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
            (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) ∧
          (∀ x ∈ K, ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = (F.realise b x).val) ∧
          (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
            (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) ∧
          (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
            (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
            ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) := by
  intro g n hst F b Q c e K hK hKsm
  classical
  set S : Set (F.obj b).val.curve.C := K ∪ Set.range (F.obj b).val.mark with hSdef
  have hSsm : ∀ x ∈ S, x ∉ (F.obj b).val.curve.nodes := by
    intro x hx
    rcases hx with hxK | ⟨k, rfl⟩
    · exact hKsm x hxK
    · exact (F.obj b).val.mark_not_mem_nodes k
  have hScomp : IsCompact S := by
    have h1 : IsCompact K := hK
    have h2 : IsCompact (Set.range (F.obj b).val.mark) := by
      exact Set.Finite.isCompact (Set.finite_range _)
    exact h1.union h2
  let pT : (F.obj b).val.curve.C → F.T := fun x => (F.realise b x).val
  have hpT_cont : Continuous pT :=
    continuous_subtype_val.comp (F.realise b).continuous
  let ST : Set F.T := pT '' S
  have hSTcomp : IsCompact ST := hScomp.image hpT_cont
  have hSTsm : ∀ y ∈ ST, F.F.proj y = b ∧
      y ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := hy
    exact ⟨(F.realise b x).2,
      (mem_smoothLocus_iff_not_mem_nodes F b x).2 (hSsm x hxS)⟩
  have hloc : ∀ x : S,
      ∃ (V : Set F.B) (V' : Set Q.B) (W : Set F.T) (W' : Set Q.T)
        (φ : F.T → ℂ) (φ' : Q.T → ℂ)
        (ψ : ℂ → F.B → F.T) (ψ' : ℂ → Q.B → Q.T),
      (IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ W ⊆ F.F.proj ⁻¹' V ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
          ψ z t ∈ W ∧ F.F.proj (ψ z t) = t ∧ φ (ψ z t) = z) ∧
        (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ (φ y) (F.F.proj y) = y)) ∧
      (IsOpen V' ∧ c ∈ V' ∧ IsOpen W' ∧ W' ⊆ Q.F.proj ⁻¹' V' ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ' W' ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × Q.B => ψ' p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
          ψ' z t ∈ W' ∧ Q.F.proj (ψ' z t) = t ∧ φ' (ψ' z t) = z) ∧
        (∀ y ∈ W', φ' y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' (φ' y) (Q.F.proj y) = y)) ∧
      ψ 0 b = (F.realise b x.1).val ∧
      ψ' 0 c = (Q.realise c (e.hom x.1)).val ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ y : (F.obj b).val.curve.C,
        (F.realise b y).val = ψ z b → (Q.realise c (e.hom y)).val = ψ' z c) ∧
      (∀ k : Fin n, (F.obj b).val.mark k = x.1 →
         (∀ t ∈ V, ψ 0 t = F.F.mark k t) ∧
         (∀ t ∈ V', ψ' 0 t = Q.F.mark k t)) ∧
      (∀ k : Fin n, (F.obj b).val.mark k ≠ x.1 →
         (∀ t ∈ V, F.F.mark k t ∉ W) ∧
         (∀ t ∈ V', Q.F.mark k t ∉ W')) :=
    fun x => existsMatchedPair_nodal g n hst F b Q c e x.1 (hSsm x.1 x.2)
  choose V V' W W' φ φ' ψ ψ' h1 h2 h3 h4 h5 h6 h7 using hloc
  let U : S → Set F.T := fun x => W x ∩ φ x ⁻¹' Metric.ball (0 : ℂ) (1/2)
  have hUo : ∀ x, IsOpen (U x) := fun x => by
    obtain ⟨-, -, hWo, -, hφ, -⟩ := h1 x
    exact hφ.continuousOn.isOpen_inter_preimage hWo Metric.isOpen_ball
  have hcov : ST ⊆ ⋃ x : S, U x := by
    intro y hy
    obtain ⟨x, hxS, rfl⟩ := hy
    refine mem_iUnion.2 ⟨⟨x, hxS⟩, ?_⟩
    obtain ⟨-, hbV, -, -, -, -, hsec, -⟩ := h1 ⟨x, hxS⟩
    have h3' := h3 ⟨x, hxS⟩
    obtain ⟨hmem, -, hφ⟩ := hsec 0 (Metric.mem_ball_self one_pos) b hbV
    rw [h3'] at hmem hφ
    refine ⟨hmem, ?_⟩
    rw [mem_preimage, hφ]
    exact Metric.mem_ball_self (by norm_num)
  obtain ⟨t, ht⟩ := hSTcomp.elim_finite_subcover U hUo hcov
  let markMem : ∀ k : Fin n, (F.obj b).val.mark k ∈ S :=
    fun k => Or.inr ⟨k, rfl⟩
  set Sfin : Finset S := t ∪ Finset.univ.image (fun k : Fin n => ⟨(F.obj b).val.mark k, markMem k⟩)
  set f : Fin Sfin.card → S := fun i => (Sfin.equivFin.symm i).1
  have hfi : Function.Injective f := Subtype.val_injective.comp Sfin.equivFin.symm.injective
  have hfs : ∀ x ∈ Sfin, ∃ i, f i = x := fun x hx =>
    ⟨Sfin.equivFin ⟨x, hx⟩, by simp only [f, Equiv.symm_apply_apply]⟩
  set V0 : Set F.B := ⋂ i, V (f i) with hV0
  set V0' : Set Q.B := ⋂ i, V' (f i) with hV0'
  have hV0o : IsOpen V0 := isOpen_iInter_of_finite fun i => (h1 (f i)).1
  have hV0o' : IsOpen V0' := isOpen_iInter_of_finite fun i => (h2 (f i)).1
  have hbV0 : b ∈ V0 := mem_iInter.2 fun i => (h1 (f i)).2.1
  have hcV0' : c ∈ V0' := mem_iInter.2 fun i => (h2 (f i)).2.1
  refine ⟨Sfin.card, V0, V0', fun i => W (f i) ∩ F.F.proj ⁻¹' V0,
    fun i => W' (f i) ∩ Q.F.proj ⁻¹' V0', fun i => φ (f i), fun i => φ' (f i), fun i => ψ (f i),
    fun i => ψ' (f i), hV0o, hbV0, hV0o', hcV0', fun i => ?_, fun i => ?_, fun x hx => ?_,
    fun i z hz x hx => h5 (f i) z hz x hx, fun k => ?_⟩
  · obtain ⟨hVo, -, hWo, -, hφ, hψ, hsec, hinv⟩ := h1 (f i)
    refine ⟨hWo.inter (hV0o.preimage F.F.proj_continuous), inter_subset_right,
      hφ.mono inter_subset_left, hψ.mono (prod_mono Subset.rfl (iInter_subset _ i)),
      fun z hz s hs => ?_, fun y hy => hinv y hy.1⟩
    obtain ⟨a1, a2, a3⟩ := hsec z hz s (mem_iInter.1 hs i)
    exact ⟨⟨a1, by rw [mem_preimage, a2]; exact hs⟩, a2, a3⟩
  · obtain ⟨hVo', -, hWo', -, hφ', hψ', hsec, hinv⟩ := h2 (f i)
    refine ⟨hWo'.inter (hV0o'.preimage Q.F.proj_continuous), inter_subset_right,
      hφ'.mono inter_subset_left, hψ'.mono (prod_mono Subset.rfl (iInter_subset _ i)),
      fun z hz s hs => ?_, fun y hy => hinv y hy.1⟩
    obtain ⟨a1, a2, a3⟩ := hsec z hz s (mem_iInter.1 hs i)
    exact ⟨⟨a1, by rw [mem_preimage, a2]; exact hs⟩, a2, a3⟩
  · have hxST : (F.realise b x).val ∈ ST := ⟨x, Or.inl hx, rfl⟩
    obtain ⟨x0, hx0t, hyx⟩ := mem_iUnion₂.1 (ht hxST)
    have hx0Sfin : x0 ∈ Sfin := Finset.mem_union_left _ hx0t
    obtain ⟨i, hi⟩ := hfs x0 hx0Sfin
    obtain ⟨-, -, -, -, -, -, -, hinv⟩ := h1 (f i)
    have hyx' : (F.realise b x).val ∈ W (f i) ∩ φ (f i) ⁻¹' Metric.ball (0 : ℂ) (1/2) := by
      rw [hi]
      exact hyx
    have h := (hinv ((F.realise b x).val) hyx'.1).2
    have hpx : F.F.proj ((F.realise b x).val) = b := (F.realise b x).2
    rw [hpx] at h
    refine ⟨i, φ (f i) ((F.realise b x).val), hyx'.2, ?_⟩
    show ψ (f i) (φ (f i) ((F.realise b x).val)) b = (F.realise b x).val
    exact h
  · obtain ⟨i, hi⟩ := hfs ⟨(F.obj b).val.mark k, markMem k⟩
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    have hfi_val : (f i).1 = (F.obj b).val.mark k := by
      have := congrArg Subtype.val hi
      simpa using this
    obtain ⟨a, a'⟩ := h6 (f i) k hfi_val.symm
    refine ⟨i, fun s hs => a s (mem_iInter.1 hs i), fun s hs => a' s (mem_iInter.1 hs i),
      fun j hj => ?_⟩
    have hne : (F.obj b).val.mark k ≠ (f j).1 := fun h => by
      have hij : i = j := hfi (Subtype.ext (hfi_val.trans h))
      exact hj hij.symm
    obtain ⟨a2, a2'⟩ := h7 (f j) k hne
    exact ⟨fun s hs h => a2 s (mem_iInter.1 hs j) h.1, fun s hs h => a2' s (mem_iInter.1 hs j) h.1⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

end
