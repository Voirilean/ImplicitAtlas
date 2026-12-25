import Mathlib
import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.NodeCharts.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.Basic

/-!
# Buffered nodal cover of a central fibre

`BufferedNodalCover F b` records node charts on a large radius `δrPlus`, the working
neighbourhoods `O j` of radius `δr < δrPlus` on which the same coordinates are used, and product
charts covering the complement of the inner nodal discs of radius `δr / 2` of the central fibre.
The exact holomorphic inverse `Z j` of the node coordinates is defined on the closed working disc.

This is additive: it does not change `CousinLinear.NodalCover` or the statements depending on it.

Deligne–Mumford 1969 §1; Kodaira–Spencer, Acta Math. 100 (1958).
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

variable {g n : ℕ}

/-- Node charts on a buffered radius together with product charts around the central fibre `b`. -/
structure BufferedNodalCover (F : CurveFamilyData g n) (b : F.B) where
  /-- Number of nodes of the central fibre. -/
  δ : ℕ
  /-- Enumeration of the nodes. -/
  q : Fin δ → (F.obj b).val.curve.C
  hq_inj : Function.Injective q
  hq_nodes : ∀ j, q j ∈ (F.obj b).val.curve.nodes
  hq_all : ∀ x, x ∈ (F.obj b).val.curve.nodes → ∃ j, q j = x
  hδle : δ ≤ 3 * g + n - 3
  /-- Base neighbourhood of the node charts. -/
  Vn : Set F.B
  hVn : IsOpen Vn
  hbVn : b ∈ Vn
  /-- Working radius. -/
  δr : ℝ
  /-- Buffered radius. -/
  δrPlus : ℝ
  hδr : 0 < δr
  hδr_lt : δr < δrPlus
  /-- Large node chart domains. -/
  Oplus : Fin δ → Set F.T
  /-- Working node chart domains. -/
  O : Fin δ → Set F.T
  X : Fin δ → F.T → ℂ
  Y : Fin δ → F.T → ℂ
  τ : Fin δ → F.B → ℂ
  Z : Fin δ → F.B → ℂ → ℂ → F.T
  hOplus : ∀ j, IsOpen (Oplus j)
  hO : ∀ j, IsOpen (O j)
  hO_eq : ∀ j, O j = {z | z ∈ Oplus j ∧ ‖X j z‖ < δr ∧ ‖Y j z‖ < δr}
  hpO : ∀ j, (F.realise b (q j)).val ∈ O j
  hX : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (X j) (Oplus j)
  hY : ∀ j, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (Y j) (Oplus j)
  hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) Vn
  hZ : ∀ j, ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
    𝓘(ℂ, TotalModel g n) ω (fun p : (F.B × ℂ) × ℂ => Z j p.1.1 p.1.2 p.2)
    {p | p.1.1 ∈ Vn ∧ ‖p.1.2‖ < δrPlus ∧ ‖p.2‖ < δrPlus ∧ p.1.2 * p.2 = τ j p.1.1}
  hX0 : ∀ j, X j (F.realise b (q j)).val = 0
  hY0 : ∀ j, Y j (F.realise b (q j)).val = 0
  hτb : ∀ j, τ j b = 0
  hproj : ∀ j, ∀ z ∈ Oplus j, F.F.proj z ∈ Vn
  hbound : ∀ j, ∀ z ∈ Oplus j, ‖X j z‖ < δrPlus ∧ ‖Y j z‖ < δrPlus
  hprod : ∀ j, ∀ z ∈ Oplus j, X j z * Y j z = τ j (F.F.proj z)
  hinj : ∀ j, ∀ z ∈ Oplus j, ∀ z' ∈ Oplus j, F.F.proj z = F.F.proj z' →
    X j z = X j z' → Y j z = Y j z' → z = z'
  hns : ∀ j, ∀ z ∈ Oplus j,
    (z ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) ↔ X j z = 0 ∧ Y j z = 0)
  hinverse : ∀ j, ∀ a ∈ Vn, ∀ x y : ℂ, ‖x‖ < δrPlus → ‖y‖ < δrPlus → x * y = τ j a →
    Z j a x y ∈ Oplus j ∧ F.F.proj (Z j a x y) = a ∧ X j (Z j a x y) = x ∧ Y j (Z j a x y) = y
  hdisj : ∀ j j', j ≠ j' → Disjoint (Oplus j) (Oplus j')
  hmark_node : ∀ j k, F.F.mark k b ∉ Oplus j
  /-- Number of product charts. -/
  m : ℕ
  /-- Base neighbourhood of the product charts. -/
  V : Set F.B
  W : Fin m → Set F.T
  φ : Fin m → F.T → ℂ
  ψ : Fin m → ℂ → F.B → F.T
  hV : IsOpen V
  hbV : b ∈ V
  hVVn : V ⊆ Vn
  hW : ∀ i, IsOpen (W i) ∧ W i ⊆ F.F.proj ⁻¹' V ∧
    ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (φ i) (W i) ∧
    ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
      (fun p : ℂ × F.B => ψ i p.1 p.2) (Metric.ball (0 : ℂ) 1 ×ˢ V) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ t ∈ V,
      ψ i z t ∈ W i ∧ F.F.proj (ψ i z t) = t ∧ φ i (ψ i z t) = z) ∧
    (∀ y ∈ W i, φ i y ∈ Metric.ball (0 : ℂ) 1 ∧ ψ i (φ i y) (F.F.proj y) = y)
  /-- The central fibre is covered by half discs of the product charts and inner nodal discs. -/
  hcov : ∀ y : F.T, F.F.proj y = b →
    (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), ψ i z b = y) ∨
      ∃ j, y ∈ O j ∧ ‖X j y‖ < δr / 2 ∧ ‖Y j y‖ < δr / 2
  hmark : ∀ k : Fin n, ∃ i, (∀ t ∈ V, ψ i 0 t = F.F.mark k t) ∧
    ∀ j', j' ≠ i → ∀ t ∈ V, F.F.mark k t ∉ W j'

/-- Every stable nodal fibre admits a buffered nodal cover. -/
theorem exists_buffered_nodal_cover : ∀ (g n : ℕ), stableRange g n →
    ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes.Nonempty → ∀ (Q : CurveFamilyData g n) (c : Q.B)
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
    ∃ D : BufferedNodalCover F b,
      0 < D.δr ∧ D.δr < D.δrPlus ∧ D.V ⊆ D.Vn ∧
      (∀ y, F.F.proj y = b → (∃ i, ∃ z ∈ Metric.ball (0 : ℂ) (1/2), D.ψ i z b = y) ∨
        ∃ j, y ∈ D.O j ∧ ‖D.X j y‖ < D.δr/2 ∧ ‖D.Y j y‖ < D.δr/2) ∧
      (∀ j a, a ∈ D.Vn → ∀ x y : ℂ, ‖x‖ ≤ D.δr → ‖y‖ ≤ D.δr → x*y = D.τ j a →
        D.Z j a x y ∈ D.Oplus j ∧ F.F.proj (D.Z j a x y) = a ∧
          D.X j (D.Z j a x y) = x ∧ D.Y j (D.Z j a x y) = y) := by
  intro g n hg F b hne Q c e
  obtain ⟨δ, q, Vn, Vn', R, O, O', X, Y, X', Y', τ, τ', Z, hinj, hnodes, hsurj, hδ, hVn, hbVn,
    hR, hO, hpO, hX, hY, hτ, hX0, hY0, hτb, hproj, hbound, hprod, hinj2, hns, -, hZ, hholZ,
    hfib, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmO, -⟩ :=
    exists_node_charts g n hg F b hne Q c e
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
  obtain ⟨m, V, V', W, W', φ, φ', ψ, ψ', hV, hbV, -, -, hW, -, hKcov, -, hmk⟩ :=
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
  refine ⟨D, D.hδr, D.hδr_lt, D.hVVn, D.hcov, fun j a ha x y hx hy hxy => ?_⟩
  exact D.hinverse j a ha x y (lt_of_le_of_lt hx D.hδr_lt) (lt_of_le_of_lt hy D.hδr_lt) hxy

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.BufferedCousin

end
