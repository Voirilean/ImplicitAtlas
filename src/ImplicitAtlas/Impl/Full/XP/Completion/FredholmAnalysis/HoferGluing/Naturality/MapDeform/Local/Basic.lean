import ImplicitAtlas.Specs.Full.EL.FloerGluingNaturalityMapSplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local.StabilizePad
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local.NeckTransport
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.RelClass.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue.ModelledDatum
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Existence.PathLocal.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence.Basic

/-!
# C.13.5 (`XT3_FA2_HOFER_GLUE_NAT_MAP_LOCAL`): local uniform gluing data with pointwise stabilizable transports

Proves `FloerMapDeformLocalPairStabilizable` (Child 2 of `XT3_FA2_HOFER_GLUE_NAT_MAP`):
given fixed-path continuous curves `γ₁, γ₂` matching at `0` and any `t₀ : unitInterval`,
constructs an open neighborhood `U ∋ t₀` such that for all `s, t ∈ U` there exist modelled data
`(m₁s, m₁t, m₂s, m₂t)` realizing `(γ₁ s, γ₁ t, γ₂ s, γ₂ t)` and satisfying
`FloerGluingPairStabilizable m₁s m₁t m₂s m₂t`.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 1200000

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local

open ImplicitAtlas.Full.EL ImplicitAtlas.Full.EL.FamilyDet
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.Coherence
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.ChoiceIndep.Neck
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Preglue

private theorem preglueTubeCondition_mono' {T : FloerTarget} {p q r : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m₁ : FloerModelledDatum T p q k δ} {m₂ : FloerModelledDatum T q r k δ}
    {A : FloerTube q} {L₁ L₂ : ℝ}
    (htube : PreglueTubeCondition m₁ m₂ A L₁) (hle : L₁ ≤ L₂) :
    PreglueTubeCondition m₁ m₂ A L₂ := by
  rcases htube with ⟨rA, hrA, hdom, hcond⟩
  exact ⟨rA, hrA, hdom, fun L y hL hy => hcond L y (hle.trans hL) hy⟩

/-- Main target theorem for `XT3_FA2_HOFER_GLUE_NAT_MAP_LOCAL`:
local uniform gluing data with pointwise stabilizable operator paths for fixed-path continuous
stage curves. -/
theorem proved : FloerMapDeformLocalPairStabilizable := by
  intro hpre hlin T p q r k δ R₁ R₂ γ₁ γ₂ hγ₁ hγ₂ hpath₁ hpath₂ hmatch t₀
  obtain ⟨U₁, hU₁_open, ht₀U₁, htr₁⟩ :=
    HoferLocal.Existence.PathLocal.Basic.proved T p q k δ R₁ γ₁ hγ₁ t₀
  obtain ⟨U₂, hU₂_open, ht₀U₂, htr₂⟩ :=
    HoferLocal.Existence.PathLocal.Basic.proved T q r k δ R₂ γ₂ hγ₂ t₀
  refine ⟨U₁ ∩ U₂, hU₁_open.inter hU₂_open, ⟨ht₀U₁, ht₀U₂⟩, fun s hs t ht => ?_⟩
  obtain ⟨m₁s, hm₁sP, hm₁sM⟩ := exists_modelledDatum (γ₁ s)
  obtain ⟨m₁t, hm₁tP, hm₁tM⟩ := exists_modelledDatum (γ₁ t)
  obtain ⟨m₂s, hm₂sP, hm₂sM⟩ := exists_modelledDatum (γ₂ s)
  obtain ⟨m₂t, hm₂tP, hm₂tM⟩ := exists_modelledDatum (γ₂ t)
  refine ⟨m₁s, m₁t, m₂s, m₂t, hm₁sP, hm₁sM, hm₁tP, hm₁tM, hm₂sP, hm₂sM, hm₂tP, hm₂tM, ?_⟩
  obtain ⟨t₁⟩ := htr₁ s hs.1 t ht.1 m₁s m₁t hm₁sP hm₁sM hm₁tP hm₁tM
  obtain ⟨t₂⟩ := htr₂ s hs.2 t ht.2 m₂s m₂t hm₂sP hm₂sM hm₂tP hm₂tM
  have hm0 : m₁s.stage.path.matches m₂s.stage.path := by
    change m₁s.stage.path.minus = m₂s.stage.path.plus
    rw [hm₁sP, hpath₁ s, hm₂sP, hpath₂ s]
    exact hmatch
  have hm1 : m₁t.stage.path.matches m₂t.stage.path := by
    change m₁t.stage.path.minus = m₂t.stage.path.plus
    rw [hm₁tP, hpath₁ t, hm₂tP, hpath₂ t]
    exact hmatch
  -- 1. Choose a tube `A : FloerTube q` and base compact stabilizations / inner products.
  obtain ⟨A, _, _, _⟩ := m₁s.stage.weighted.2 false
  obtain ⟨C₁₀b⟩ := hpre.2 m₁s
  obtain ⟨C₂₀b⟩ := hpre.2 m₂s
  obtain ⟨C₁₁b⟩ := hpre.2 m₁t
  obtain ⟨C₂₁b⟩ := hpre.2 m₂t
  let I₀b : AuxInnerProduct (C₁₀b.n + C₂₀b.n) := stdAuxInner (C₁₀b.n + C₂₀b.n)
  let I₁b : AuxInnerProduct (C₁₁b.n + C₂₁b.n) := stdAuxInner (C₁₁b.n + C₂₁b.n)
  -- 2. Obtain a single base threshold `L₀` BEFORE zero-padding.
  obtain ⟨L_pre0, hL_pre0⟩ := hpre.1 m₁s m₂s hm0 A
  obtain ⟨L_pre1, hL_pre1⟩ := hpre.1 m₁t m₂t hm1 A
  obtain ⟨L_lin0, hL_lin0⟩ := hlin m₁s m₂s hm0 A C₁₀b C₂₀b I₀b
  obtain ⟨L_lin1, hL_lin1⟩ := hlin m₁t m₂t hm1 A C₁₁b C₂₁b I₁b
  obtain ⟨L_tube0, htube0⟩ := exists_preglueTubeCondition m₁s m₂s A
  obtain ⟨L_tube1, htube1⟩ := exists_preglueTubeCondition m₁t m₂t A
  let L₀ : ℝ := max (max (max L_pre0 L_pre1) (max L_lin0 L_lin1))
    (max (max L_tube0 L_tube1)
      (max (max (m₁s.R : ℝ) (m₂s.R : ℝ)) (max (m₁t.R : ℝ) (m₂t.R : ℝ)) + 3))
  have hL₀_pre0 : L_pre0 ≤ L₀ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hL₀_pre1 : L_pre1 ≤ L₀ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hL₀_lin0 : L_lin0 ≤ L₀ :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hL₀_lin1 : L_lin1 ≤ L₀ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hL₀_tube0 : L_tube0 ≤ L₀ :=
    ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hL₀_tube1 : L_tube1 ≤ L₀ :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hL₀_rad0 : max (m₁s.R : ℝ) (m₂s.R : ℝ) + 2 ≤ L₀ := by
    have h1 : max (m₁s.R : ℝ) (m₂s.R : ℝ) + 3 ≤ L₀ :=
      ((add_le_add_right (le_max_left _ _) 3).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  have hL₀_rad1 : max (m₁t.R : ℝ) (m₂t.R : ℝ) + 2 ≤ L₀ := by
    have h1 : max (m₁t.R : ℝ) (m₂t.R : ℝ) + 3 ≤ L₀ :=
      ((add_le_add_right (le_max_right _ _) 3).trans (le_max_right _ _)).trans (le_max_right _ _)
    linarith
  -- 3. Canonical base pregluing and stabilization sections over `Set.Ici L₀`.
  have hsec0 : ∀ L : Set.Ici L₀,
      ∃ (d : FloerGluingDiagram m₁s m₂s) (S : FloerStabilization d)
        (κ : (stabilizedKernel m₁s.op S.L₁ × stabilizedKernel m₂s.op S.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S.L₃),
        d.IsPregluing A L.1 ∧ d.L2Sub = ⊤ ∧ S.Matches C₁₀b C₂₀b I₀b ∧ S.Glued κ := by
    intro L
    obtain ⟨d, hd, hL2⟩ := hL_pre0 L.1 (hL₀_pre0.trans L.2)
    obtain ⟨S, κ, hSm, hGl⟩ := hL_lin0 L.1 d hd hL2 (hL₀_lin0.trans L.2)
    exact ⟨d, S, κ, hd, hL2, hSm, hGl⟩
  have hsec1 : ∀ L : Set.Ici L₀,
      ∃ (d : FloerGluingDiagram m₁t m₂t) (S : FloerStabilization d)
        (κ : (stabilizedKernel m₁t.op S.L₁ × stabilizedKernel m₂t.op S.L₂) ≃ₗ[ℝ]
          stabilizedKernel d.glued.op S.L₃),
        d.IsPregluing A L.1 ∧ d.L2Sub = ⊤ ∧ S.Matches C₁₁b C₂₁b I₁b ∧ S.Glued κ := by
    intro L
    obtain ⟨d, hd, hL2⟩ := hL_pre1 L.1 (hL₀_pre1.trans L.2)
    obtain ⟨S, κ, hSm, hGl⟩ := hL_lin1 L.1 d hd hL2 (hL₀_lin1.trans L.2)
    exact ⟨d, S, κ, hd, hL2, hSm, hGl⟩
  choose d₀_fam S₀b_fam κ₀b_fam hd₀_fam _ hSm₀_fam hGl₀_fam using hsec0
  choose d₁_fam S₁b_fam κ₁b_fam hd₁_fam _ hSm₁_fam hGl₁_fam using hsec1
  -- 4. Fixed middle transport at `L₀` using relative-class preservation and transport existence.
  have hclass_mid : floerRelativeClass (d₀_fam ⟨L₀, Set.left_mem_Ici⟩).glued.stage.map =
      floerRelativeClass (d₁_fam ⟨L₀, Set.left_mem_Ici⟩).glued.stage.map := by
    rw [(d₀_fam ⟨L₀, Set.left_mem_Ici⟩).gluedClass, (d₁_fam ⟨L₀, Set.left_mem_Ici⟩).gluedClass,
      HoferGluing.Naturality.RelClass.proved t₁,
      HoferGluing.Naturality.RelClass.proved t₂]
  obtain ⟨t_mid⟩ :=
    HoferLocal.Existence.proved
      (fun _ _ _ _ _ _ _ _ a b => ⟨transportConcat a b⟩)
      T p r k δ (d₁_fam ⟨L₀, Set.left_mem_Ici⟩).glued (d₀_fam ⟨L₀, Set.left_mem_Ici⟩).glued hclass_mid
  -- 5. Compactness bounds for `t₁`, `t₂`, and `t_mid`, then zero-pad to common dimensions `(N₁, N₂)`.
  obtain ⟨M₁, hM₁⟩ := exists_pointwiseStabilizable_of_transport t₁
  obtain ⟨M₂, hM₂⟩ := exists_pointwiseStabilizable_of_transport t₂
  obtain ⟨M_mid, hM_mid⟩ := exists_pointwiseStabilizable_of_transport t_mid
  let N₁ : ℕ := max (max C₁₀b.n C₁₁b.n) (max M₁ M_mid)
  let N₂ : ℕ := max (max C₂₀b.n C₂₁b.n) M₂
  have hC₁₀_le : C₁₀b.n ≤ N₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₁₁_le : C₁₁b.n ≤ N₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hM₁_le : M₁ ≤ N₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hMmid_le : M_mid ≤ N₁ + N₂ :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (Nat.le_add_right N₁ N₂)
  have hC₂₀_le : C₂₀b.n ≤ N₂ := (le_max_left _ _).trans (le_max_left _ _)
  have hC₂₁_le : C₂₁b.n ≤ N₂ := (le_max_right _ _).trans (le_max_left _ _)
  have hM₂_le : M₂ ≤ N₂ := le_max_right _ _
  let C₁₀ : FloerCompactStabilization m₁s := padCompactStab C₁₀b hC₁₀_le
  let C₂₀ : FloerCompactStabilization m₂s := padCompactStab C₂₀b hC₂₀_le
  let C₁₁ : FloerCompactStabilization m₁t := padCompactStab C₁₁b hC₁₁_le
  let C₂₁ : FloerCompactStabilization m₂t := padCompactStab C₂₁b hC₂₁_le
  let I₀ : AuxInnerProduct (C₁₀.n + C₂₀.n) := padAuxInner I₀b hC₁₀_le hC₂₀_le
  let I₁ : AuxInnerProduct (C₁₁.n + C₂₁.n) := padAuxInner I₁b hC₁₁_le hC₂₁_le
  refine ⟨A, C₁₀, C₂₀, C₁₁, C₂₁, I₀, I₁, L₀, rfl, rfl, fun L hL => ?_⟩
  -- 6. For any `L ≥ L₀`, pad `(S₀b, κ₀b)` and `(S₁b, κ₁b)` and concatenate neck legs with `t_mid`.
  let d₀ := d₀_fam ⟨L, hL⟩
  let d₁ := d₁_fam ⟨L, hL⟩
  obtain ⟨S₀, κ₀, hSm₀, hGl₀⟩ :=
    padStabilization (S₀b_fam ⟨L, hL⟩) (κ₀b_fam ⟨L, hL⟩) (hSm₀_fam ⟨L, hL⟩) (hGl₀_fam ⟨L, hL⟩)
      hC₁₀_le hC₂₀_le
  obtain ⟨S₁, κ₁, hSm₁, hGl₁⟩ :=
    padStabilization (S₁b_fam ⟨L, hL⟩) (κ₁b_fam ⟨L, hL⟩) (hSm₁_fam ⟨L, hL⟩) (hGl₁_fam ⟨L, hL⟩)
      hC₁₁_le hC₂₁_le
  have hS₀n₁ : S₀.n₁ = N₁ := hSm₀.1
  have hS₀n₂ : S₀.n₂ = N₂ := hSm₀.2.1
  -- Build pointwise-stabilizable neck transports on `[L₀, L]` for both `(m₁s, m₂s)` and `(m₁t, m₂t)`.
  let d₀_seg : Set.Icc L₀ L → FloerGluingDiagram m₁s m₂s := fun x => d₀_fam ⟨x.1, x.2.1⟩
  have hd₀_seg : ∀ x : Set.Icc L₀ L, (d₀_seg x).IsPregluing A x.1 := fun x => hd₀_fam ⟨x.1, x.2.1⟩
  have hstab₀_seg : ∀ x : Set.Icc L₀ L, ∃ ℓ : Aux (N₁ + N₂) →ₗ[ℝ] (d₀_seg x).glued.Y,
      Function.Surjective (stabilizedValue (d₀_seg x).glued.op ℓ) := by
    intro x
    let Sx := S₀b_fam ⟨x.1, x.2.1⟩
    have hnx : Sx.n₁ + Sx.n₂ ≤ N₁ + N₂ := by
      have h1 : Sx.n₁ = C₁₀b.n := (hSm₀_fam ⟨x.1, x.2.1⟩).1
      have h2 : Sx.n₂ = C₂₀b.n := (hSm₀_fam ⟨x.1, x.2.1⟩).2.1
      omega
    refine ⟨Sx.L₃.comp (auxRestrict hnx), fun y => ?_⟩
    obtain ⟨⟨a, w⟩, hw⟩ := Sx.surj₃ y
    refine ⟨(auxEmbed hnx a, w), ?_⟩
    change Sx.L₃ (auxRestrict hnx (auxEmbed hnx a)) + (d₀_seg x).glued.op w = y
    rw [auxRestrict_embed]
    exact hw
  obtain ⟨t_leg0_fwd, ht_leg0_fwd⟩ :=
    neck_transport_pointwiseStabilizable hm0 hL hL₀_rad0
      (preglueTubeCondition_mono' htube0 hL₀_tube0) d₀_seg hd₀_seg (N₁ + N₂) hstab₀_seg
  let d₁_seg : Set.Icc L₀ L → FloerGluingDiagram m₁t m₂t := fun x => d₁_fam ⟨x.1, x.2.1⟩
  have hd₁_seg : ∀ x : Set.Icc L₀ L, (d₁_seg x).IsPregluing A x.1 := fun x => hd₁_fam ⟨x.1, x.2.1⟩
  have hstab₁_seg : ∀ x : Set.Icc L₀ L, ∃ ℓ : Aux (N₁ + N₂) →ₗ[ℝ] (d₁_seg x).glued.Y,
      Function.Surjective (stabilizedValue (d₁_seg x).glued.op ℓ) := by
    intro x
    let Sx := S₁b_fam ⟨x.1, x.2.1⟩
    have hnx : Sx.n₁ + Sx.n₂ ≤ N₁ + N₂ := by
      have h1 : Sx.n₁ = C₁₁b.n := (hSm₁_fam ⟨x.1, x.2.1⟩).1
      have h2 : Sx.n₂ = C₂₁b.n := (hSm₁_fam ⟨x.1, x.2.1⟩).2.1
      omega
    refine ⟨Sx.L₃.comp (auxRestrict hnx), fun y => ?_⟩
    obtain ⟨⟨a, w⟩, hw⟩ := Sx.surj₃ y
    refine ⟨(auxEmbed hnx a, w), ?_⟩
    change Sx.L₃ (auxRestrict hnx (auxEmbed hnx a)) + (d₁_seg x).glued.op w = y
    rw [auxRestrict_embed]
    exact hw
  obtain ⟨t_leg1, ht_leg1⟩ :=
    neck_transport_pointwiseStabilizable hm1 hL hL₀_rad1
      (preglueTubeCondition_mono' htube1 hL₀_tube1) d₁_seg hd₁_seg (N₁ + N₂) hstab₁_seg
  let t_leg0 : FloerTransport d₀.glued (d₀_fam ⟨L₀, Set.left_mem_Ici⟩).glued := transportRev t_leg0_fwd
  let t₃ : FloerTransport d₀.glued d₁.glued :=
    transportConcat t_leg0 (transportConcat t_mid t_leg1)
  have ht₃ : FloerPathPointwiseStabilizable t₃ (N₁ + N₂) :=
    pointwiseStabilizable_concat (pointwiseStabilizable_rev ht_leg0_fwd)
      (pointwiseStabilizable_concat (pointwiseStabilizable_mono hM_mid hMmid_le) ht_leg1)
  refine ⟨d₀, S₀, κ₀, d₁, S₁, κ₁, t₁, t₂, t₃,
    hd₀_fam ⟨L, hL⟩, hSm₀, hGl₀, hd₁_fam ⟨L, hL⟩, hSm₁, hGl₁, ?_, ?_, ?_⟩
  · rw [hS₀n₁]; exact pointwiseStabilizable_mono hM₁ hM₁_le
  · rw [hS₀n₂]; exact pointwiseStabilizable_mono hM₂ hM₂_le
  · rw [hS₀n₁, hS₀n₂]; exact ht₃

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.MapDeform.Local
end
