import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BothCharts
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin.Coordinate

/-! Keep the matched node charts of the second family when constructing
a working cover for the first. The compact-core construction below is
adapted from BufferedCousin.Datum.exists_buffered_nodal_cover. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
variable {g n : ℕ}

theorem paired_inverse (hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
    (hne : (F.obj b).val.curve.nodes.Nonempty) (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) :
    ∃ (D : WorkingCover F b) (Vn' : Set Q.B) (O' : Fin D.δ → Set Q.T)
      (X' Y' : Fin D.δ → Q.T → ℂ) (τ' : Fin D.δ → Q.B → ℂ),
        (IsOpen Vn') ∧
        (c ∈ Vn') ∧
        (∀ j, IsOpen (O' j)) ∧
        (∀ j, (Q.realise c (e.hom (D.q j))).val ∈ O' j) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (O' j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (O' j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') ∧
        (∀ j, X' j (Q.realise c (e.hom (D.q j))).val = 0) ∧
        (∀ j, Y' j (Q.realise c (e.hom (D.q j))).val = 0) ∧
        (∀ j, τ' j c = 0) ∧
        (∀ j, ∀ z ∈ O' j, Q.F.proj z ∈ Vn') ∧
        (∀ j, ∀ z ∈ O' j, ‖X' j z‖ < D.δrPlus ∧ ‖Y' j z‖ < D.δrPlus) ∧
        (∀ j, ∀ z ∈ O' j, X' j z * Y' j z = τ' j (Q.F.proj z)) ∧
        (∀ j, ∀ z ∈ O' j, ∀ z' ∈ O' j, Q.F.proj z = Q.F.proj z' →
        X' j z = X' j z' → Y' j z = Y' j z' → z = z') ∧
        (∀ j, ∀ z ∈ O' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X' j z = 0 ∧ Y' j z = 0)) ∧
        (∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < D.δrPlus → ‖y‖ < D.δrPlus → x * y = τ' j a →
        ∃ z ∈ O' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) ∧
        (∀ j, ∀ x : (F.obj b).val.curve.C,
        ((F.realise b x).val ∈ D.Oplus j ↔ (Q.realise c (e.hom x)).val ∈ O' j)) ∧
        (∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.Oplus j →
        D.X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
        D.Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) ∧
        (∀ j j', j ≠ j' → ∀ a ∈ Vn', ∀ z ∈ O' j, Q.F.proj z = a →
        ∀ z' ∈ O' j', Q.F.proj z' = a → z ≠ z') ∧
        (∀ j k, Q.F.mark k c ∉ O' j) ∧
        inverseData Q Vn' D.δrPlus O' X' Y' τ' ∧
        ∃ (V' : Set Q.B) (W' : Fin D.m → Set Q.T) (φ' : Fin D.m → Q.T → ℂ)
          (ψ' : Fin D.m → ℂ → Q.B → Q.T), IsOpen V' ∧ c ∈ V' ∧
          (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
            ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
            ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
              (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
            (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
              ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
            (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) ∧
          (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
            (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) ∧
          (∀ k : Fin n, ∃ i, (∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) ∧
            (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
            ∀ j, j ≠ i → (∀ t ∈ D.V, F.F.mark k t ∉ D.W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) := by
  obtain ⟨δ, q, Vn, Vn', R, O, O', X, Y, X', Y', τ, τ', Z, hinj, hnodes, hsurj, hδ, hVn, hbVn,
    hR, hO, hpO, hX, hY, hτ, hX0, hY0, hτb, hproj, hbound, hprod, hinj2, hns, -, hZ, hholZ,
    hfib, hVn', hcVn', hO', hpO', hX', hY', hτ', hX0', hY0', hτc, hproj', hbound', hprod',
    hinj', hns', hsurj', hmatch, hmatchX, hdisj', -, hmO, hmO', hinverse⟩ :=
    charts_with_inverse g n hg F b hne Q c e
  haveI := (F.obj b).val.curve.compactSpace_C
  set inner : Fin δ → Set F.T := fun j =>
    O j ∩ (fun z => (X j z, Y j z)) ⁻¹' (ball 0 (R / 4) ×ˢ ball 0 (R / 4)) with hinnerdef
  have hsubo : ∀ (j : Fin δ) (r : ℝ),
      IsOpen (O j ∩ (fun z => (X j z, Y j z)) ⁻¹' (ball 0 r ×ˢ ball 0 r)) := fun j r =>
    ((hX j).continuousOn.prod (hY j).continuousOn).isOpen_inter_preimage (hO j)
      (isOpen_ball.prod isOpen_ball)
  have hpc : Continuous fun x => (F.realise b x).val :=
    continuous_subtype_val.comp (F.realise b).continuous
  set K : Set (F.obj b).val.curve.C := (⋃ j, (fun x => (F.realise b x).val) ⁻¹' inner j)ᶜ
    with hKdef
  have hKc : IsCompact K :=
    (isOpen_iUnion fun j => (hsubo j (R / 4)).preimage hpc).isClosed_compl.isCompact
  have hKsm : ∀ x ∈ K, x ∉ (F.obj b).val.curve.nodes := by
    intro x hx hxn
    obtain ⟨j, rfl⟩ := hsurj x hxn
    apply hx
    refine mem_iUnion.2 ⟨j, hpO j, ?_⟩
    rw [mem_preimage, mem_prod, hX0, hY0]
    exact ⟨mem_ball_self (by linarith), mem_ball_self (by linarith)⟩
  obtain ⟨m, V, V', W, W', φ, φ', ψ, ψ', hV, hbV, hV', hcV', hW, hW', hKcov, hψ, hmk⟩ :=
    exists_matched_charts_nodal g n hg F b Q c e K hKc hKsm
  set Ow : Fin δ → Set F.T := fun j => {z | z ∈ O j ∧ ‖X j z‖ < R / 2 ∧ ‖Y j z‖ < R / 2}
    with hOw
  have hOwo : ∀ j, IsOpen (Ow j) := by
    intro j
    have h : Ow j = O j ∩ (fun z => (X j z, Y j z)) ⁻¹' (ball 0 (R / 2) ×ˢ ball 0 (R / 2)) := by
      ext z
      simp only [hOw, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_prod, mem_ball_zero_iff]
    rw [h]
    exact hsubo j (R / 2)
  have hcov : ∀ y : F.T, F.F.proj y = b →
      (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) ∨
        ∃ j, y ∈ Ow j ∧ ‖X j y‖ < R / 2 / 2 ∧ ‖Y j y‖ < R / 2 / 2 := by
    intro y hy
    set x := (F.realise b).symm ⟨y, hy⟩ with hx
    have hxy : (F.realise b x).val = y := by
      rw [hx, Homeomorph.apply_symm_apply]
    by_cases hxK : x ∈ K
    · obtain ⟨i, z, hz, h⟩ := hKcov x hxK
      exact Or.inl ⟨i, z, hz, h.trans hxy⟩
    · have hxU : x ∈ ⋃ j, (fun x => (F.realise b x).val) ⁻¹' inner j := not_not.1 hxK
      obtain ⟨j, hj⟩ := mem_iUnion.1 hxU
      have hj' : y ∈ inner j := hxy ▸ hj
      obtain ⟨hyO, hyXY⟩ := hj'
      rw [mem_preimage, mem_prod, mem_ball_zero_iff, mem_ball_zero_iff] at hyXY
      obtain ⟨h1, h2⟩ := hyXY
      refine Or.inr ⟨j, ⟨hyO, by linarith, by linarith⟩, by linarith, by linarith⟩
  set D : BufferedNodalCover F b :=
    { δ := δ, q := q, hq_inj := hinj, hq_nodes := hnodes, hq_all := hsurj, hδle := hδ,
      Vn := Vn, hVn := hVn, hbVn := hbVn, δr := R / 2, δrPlus := R, hδr := by linarith,
      hδr_lt := by linarith, Oplus := O, O := Ow, X := X, Y := Y, τ := τ, Z := Z,
      hOplus := hO, hO := hOwo, hO_eq := fun _ => rfl,
      hpO := fun j => ⟨hpO j, by rw [hX0, norm_zero]; linarith, by rw [hY0, norm_zero]; linarith⟩,
      hX := hX, hY := hY, hτ := hτ, hZ := hholZ, hX0 := hX0, hY0 := hY0, hτb := hτb,
      hproj := hproj, hbound := hbound, hprod := hprod, hinj := hinj2, hns := hns,
      hinverse := hZ,
      hdisj := fun j j' hne' => Set.disjoint_left.2 fun z hz hz' =>
        hfib j j' hne' (F.F.proj z) (hproj j z hz) z hz rfl z hz' rfl rfl,
      hmark_node := hmO,
      m := m, V := V ∩ Vn, W := fun i => W i ∩ F.F.proj ⁻¹' Vn, φ := φ, ψ := ψ,
      hV := hV.inter hVn, hbV := ⟨hbV, hbVn⟩, hVVn := inter_subset_right,
      hW := by
        intro i
        obtain ⟨hWo, hWV, hφ, hψ, hsec, hinv⟩ := hW i
        refine ⟨hWo.inter (hVn.preimage F.F.proj_continuous), fun z hz => ⟨hWV hz.1, hz.2⟩,
          hφ.mono inter_subset_left, hψ.mono (prod_mono Subset.rfl inter_subset_left),
          fun z hz t ht => ?_, fun y hy => hinv y hy.1⟩
        obtain ⟨a1, a2, a3⟩ := hsec z hz t ht.1
        exact ⟨⟨a1, by rw [mem_preimage, a2]; exact ht.2⟩, a2, a3⟩
      hcov := hcov,
      hmark := by
        intro k
        obtain ⟨i, h1, -, h3⟩ := hmk k
        exact ⟨i, fun t ht => h1 t ht.1, fun j' hj' t ht h => (h3 j' hj').1 t ht.1 h.1⟩ }
    with hD

  let E : WorkingCover F b := ⟨D,3/4,le_rfl,by norm_num⟩
  refine ⟨E,Vn',O',X',Y',τ',hVn',hcVn',hO',hpO',hX',hY',hτ',hX0',hY0',hτc,hproj',
    hbound',hprod',hinj',hns',hsurj',hmatch,hmatchX,hdisj',hmO',hinverse,V',W',φ',ψ',hV',hcV',hW',hψ,?_⟩
  intro k
  obtain ⟨i,h1,h2,h3⟩ := hmk k
  exact ⟨i,fun t ht => h1 t ht.1,h2,fun j hj => ⟨fun t ht h => (h3 j hj).1 t ht.1 h.1,
    (h3 j hj).2⟩⟩

theorem paired (hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B)
    (hne : (F.obj b).val.curve.nodes.Nonempty) (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val) :
    ∃ (D : WorkingCover F b) (Vn' : Set Q.B) (O' : Fin D.δ → Set Q.T)
      (X' Y' : Fin D.δ → Q.T → ℂ) (τ' : Fin D.δ → Q.B → ℂ),
        (IsOpen Vn') ∧
        (c ∈ Vn') ∧
        (∀ j, IsOpen (O' j)) ∧
        (∀ j, (Q.realise c (e.hom (D.q j))).val ∈ O' j) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X' j) (O' j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y' j) (O' j)) ∧
        (∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ' j) Vn') ∧
        (∀ j, X' j (Q.realise c (e.hom (D.q j))).val = 0) ∧
        (∀ j, Y' j (Q.realise c (e.hom (D.q j))).val = 0) ∧
        (∀ j, τ' j c = 0) ∧
        (∀ j, ∀ z ∈ O' j, Q.F.proj z ∈ Vn') ∧
        (∀ j, ∀ z ∈ O' j, ‖X' j z‖ < D.δrPlus ∧ ‖Y' j z‖ < D.δrPlus) ∧
        (∀ j, ∀ z ∈ O' j, X' j z * Y' j z = τ' j (Q.F.proj z)) ∧
        (∀ j, ∀ z ∈ O' j, ∀ z' ∈ O' j, Q.F.proj z = Q.F.proj z' →
        X' j z = X' j z' → Y' j z = Y' j z' → z = z') ∧
        (∀ j, ∀ z ∈ O' j, (z ∉ Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔
        X' j z = 0 ∧ Y' j z = 0)) ∧
        (∀ j, ∀ a ∈ Vn', ∀ x y : ℂ, ‖x‖ < D.δrPlus → ‖y‖ < D.δrPlus → x * y = τ' j a →
        ∃ z ∈ O' j, Q.F.proj z = a ∧ X' j z = x ∧ Y' j z = y) ∧
        (∀ j, ∀ x : (F.obj b).val.curve.C,
        ((F.realise b x).val ∈ D.Oplus j ↔ (Q.realise c (e.hom x)).val ∈ O' j)) ∧
        (∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.Oplus j →
        D.X j (F.realise b x).val = X' j (Q.realise c (e.hom x)).val ∧
        D.Y j (F.realise b x).val = Y' j (Q.realise c (e.hom x)).val) ∧
        (∀ j j', j ≠ j' → ∀ a ∈ Vn', ∀ z ∈ O' j, Q.F.proj z = a →
        ∀ z' ∈ O' j', Q.F.proj z' = a → z ≠ z') ∧
        (∀ j k, Q.F.mark k c ∉ O' j) ∧
        ∃ (V' : Set Q.B) (W' : Fin D.m → Set Q.T) (φ' : Fin D.m → Q.T → ℂ)
          (ψ' : Fin D.m → ℂ → Q.B → Q.T), IsOpen V' ∧ c ∈ V' ∧
          (∀ i, IsOpen (W' i) ∧ W' i ⊆ Q.F.proj ⁻¹' V' ∧
            ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ' i) (W' i) ∧
            ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
              (fun p : ℂ × Q.B => ψ' i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V') ∧
            (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V',
              ψ' i z t ∈ W' i ∧ Q.F.proj (ψ' i z t) = t ∧ φ' i (ψ' i z t) = z) ∧
            (∀ y ∈ W' i, φ' i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ' i (φ' i y) (Q.F.proj y) = y)) ∧
          (∀ i, ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ x : (F.obj b).val.curve.C,
            (F.realise b x).val = D.ψ i z b → (Q.realise c (e.hom x)).val = ψ' i z c) ∧
          (∀ k : Fin n, ∃ i, (∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) ∧
            (∀ t ∈ V', ψ' i 0 t = Q.F.mark k t) ∧
            ∀ j, j ≠ i → (∀ t ∈ D.V, F.F.mark k t ∉ D.W j) ∧ (∀ t ∈ V', Q.F.mark k t ∉ W' j)) := by
  obtain ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,hX0,hY0,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,hm,_,h⟩ := paired_inverse hg F b hne Q c e
  exact ⟨D,U,O,X,Y,τ,hU,hc,hO,hp,hX,hY,hτ,hX0,hY0,h0,hpr,hbound,hprod,hinj,hns,
    hsurj,hmatch,hcoord,hdisj,hm,h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Smoothing
