import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize

/-!
# Finitely many matched charts along the compact central fibre

Given matched coordinate discs around every point of the central fibre, compactness of the fibre
(properness of the projection) selects finitely many of them; the discs centred at the marks are
always included, and the base domains are intersected.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

theorem finiteMatchedCharts :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
      (F.obj b).val.curve.nodes = ∅ →
      ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      (∀ (x : (F.obj b).val.curve.C),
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
      ψ 0 b = (F.realise b x).val ∧
      ψ' 0 c = (Q.realise c (e.hom x)).val ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ y : (F.obj b).val.curve.C,
        (F.realise b y).val = ψ z b → (Q.realise c (e.hom y)).val = ψ' z c) ∧
      (∀ k : Fin n, (F.obj b).val.mark k = x →
         (∀ t ∈ V, ψ 0 t = F.F.mark k t) ∧
         (∀ t ∈ V', ψ' 0 t = Q.F.mark k t)) ∧
      (∀ k : Fin n, (F.obj b).val.mark k ≠ x →
         (∀ t ∈ V, F.F.mark k t ∉ W) ∧
         (∀ t ∈ V', Q.F.mark k t ∉ W'))) →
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
      (∀ y : F.T, F.F.proj y = b → ∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) ∧
      (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
        (F.realise b x).val = ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) ∧
      (∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧ (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
        ∀ j, j ≠ i → (∀ t ∈ V, F.F.mark k t ∉ W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) := by
  intro g n _ F b _ Q c e h
  classical
  choose V V' W W' φ φ' ψ ψ' h1 h2 h3 _ h5 h6 h7 using h
  have hK : IsCompact (F.F.proj ⁻¹' {b}) := F.proper _ isCompact_singleton
  set U : (F.obj b).val.curve.C → Set F.T := fun x => W x ∩ φ x ⁻¹' Metric.ball 0 (1/2) with hU
  have hUo : ∀ x, IsOpen (U x) := fun x => by
    obtain ⟨-, -, hWo, -, hφ, -⟩ := h1 x
    exact hφ.continuousOn.isOpen_inter_preimage hWo Metric.isOpen_ball
  have hcov : F.F.proj ⁻¹' {b} ⊆ ⋃ x, U x := by
    intro y hy
    set x := (F.realise b).symm ⟨y, hy⟩ with hx
    have hxy : (F.realise b x).val = y := by
      rw [hx, (F.realise b).apply_symm_apply]
    refine mem_iUnion.2 ⟨x, ?_⟩
    obtain ⟨-, hbV, -, -, -, -, hsec, -⟩ := h1 x
    obtain ⟨hmem, -, hφ⟩ := hsec 0 (Metric.mem_ball_self one_pos) b hbV
    rw [(h3 x).trans hxy] at hmem hφ
    refine ⟨hmem, ?_⟩
    rw [mem_preimage, hφ]
    exact Metric.mem_ball_self (by norm_num)
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hUo hcov
  set S : Finset (F.obj b).val.curve.C := t ∪ Finset.univ.image (F.obj b).val.mark with hS
  set f : Fin S.card → (F.obj b).val.curve.C := fun i => (S.equivFin.symm i).1 with hf
  have hfi : Function.Injective f := Subtype.val_injective.comp S.equivFin.symm.injective
  have hfs : ∀ x ∈ S, ∃ i, f i = x := fun x hx =>
    ⟨S.equivFin ⟨x, hx⟩, by simp only [hf, Equiv.symm_apply_apply]⟩
  set V0 : Set F.B := ⋂ i, V (f i) with hV0
  set V0' : Set Q.B := ⋂ i, V' (f i) with hV0'
  have hV0o : IsOpen V0 := isOpen_iInter_of_finite fun i => (h1 (f i)).1
  have hV0o' : IsOpen V0' := isOpen_iInter_of_finite fun i => (h2 (f i)).1
  refine ⟨S.card, V0, V0', fun i => W (f i) ∩ F.F.proj ⁻¹' V0,
    fun i => W' (f i) ∩ Q.F.proj ⁻¹' V0', fun i => φ (f i), fun i => φ' (f i), fun i => ψ (f i),
    fun i => ψ' (f i), hV0o, mem_iInter.2 fun i => (h1 (f i)).2.1, hV0o',
    mem_iInter.2 fun i => (h2 (f i)).2.1, fun i => ?_, fun i => ?_, fun y hy => ?_,
    fun i z hz x hx => h5 (f i) z hz x hx, fun k => ?_⟩
  · obtain ⟨-, -, hWo, -, hφ, hψ, hsec, hinv⟩ := h1 (f i)
    refine ⟨hWo.inter (hV0o.preimage F.F.proj_continuous), inter_subset_right,
      hφ.mono inter_subset_left, hψ.mono (prod_mono Subset.rfl (iInter_subset _ i)),
      fun z hz s hs => ?_, fun y hy => hinv y hy.1⟩
    obtain ⟨a1, a2, a3⟩ := hsec z hz s (mem_iInter.1 hs i)
    exact ⟨⟨a1, by rw [mem_preimage, a2]; exact hs⟩, a2, a3⟩
  · obtain ⟨-, -, hWo, -, hφ, hψ, hsec, hinv⟩ := h2 (f i)
    refine ⟨hWo.inter (hV0o'.preimage Q.F.proj_continuous), inter_subset_right,
      hφ.mono inter_subset_left, hψ.mono (prod_mono Subset.rfl (iInter_subset _ i)),
      fun z hz s hs => ?_, fun y hy => hinv y hy.1⟩
    obtain ⟨a1, a2, a3⟩ := hsec z hz s (mem_iInter.1 hs i)
    exact ⟨⟨a1, by rw [mem_preimage, a2]; exact hs⟩, a2, a3⟩
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (show y ∈ F.F.proj ⁻¹' {b} from hy))
    obtain ⟨i, rfl⟩ := hfs x (Finset.mem_union_left _ hx)
    obtain ⟨-, -, -, -, -, -, -, hinv⟩ := h1 (f i)
    have h := (hinv y hyx.1).2
    rw [hy] at h
    exact ⟨i, φ (f i) y, hyx.2, h⟩
  · obtain ⟨i, hi⟩ := hfs ((F.obj b).val.mark k)
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
    obtain ⟨a, a'⟩ := h6 (f i) k hi.symm
    refine ⟨i, fun s hs => a s (mem_iInter.1 hs i), fun s hs => a' s (mem_iInter.1 hs i),
      fun j hj => ?_⟩
    have hne : (F.obj b).val.mark k ≠ f j := fun h => hj (hfi (h.symm.trans hi.symm))
    obtain ⟨a2, a2'⟩ := h7 (f j) k hne
    exact ⟨fun s hs h => a2 s (mem_iInter.1 hs j) h.1, fun s hs h => a2' s (mem_iInter.1 hs j) h.1⟩

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality
