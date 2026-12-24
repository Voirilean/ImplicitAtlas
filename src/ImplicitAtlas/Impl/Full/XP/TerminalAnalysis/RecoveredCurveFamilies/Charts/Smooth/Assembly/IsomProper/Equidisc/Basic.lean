import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.DM.AutomorphismFlow.Atlas
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Separation.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Equicontinuity.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Gluing.Model.Family
import ImplicitAtlas.Impl.Full.GW.MarkedNodes.Topology

/-!
# Uniform equicontinuity of fibre isomorphisms in a continuous disc atlas

Deligne–Mumford, *The irreducibility of the space of curves of given genus*, §1.  Near a node-free
fibre the isomorphisms between nearby fibres are equicontinuous in the parametrisations of a disc
atlas that depends continuously on the base point.  The bound is uniform in the pair of fibres and in
the isomorphism.  It is obtained from the uniform equicontinuity of biholomorphisms matching
separated marks.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Equidisc

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow

theorem uniform_equidisc :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n)
      (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
      {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T},
      IsOpen V₀ → b ∈ V₀ →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀)) →
      (∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
        ∀ j, ∀ w ∈ ball (0 : ℂ) 4, (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a) →
      ∃ (V₁ : Set F.B) (r η : ℝ), IsOpen V₁ ∧ b ∈ V₁ ∧ IsCompact (closure V₁) ∧ closure V₁ ⊆ V₀ ∧
        0 < r ∧ r ≤ 1 ∧ 0 < η ∧ η ≤ 1 ∧
        ∀ a ∈ V₁, ∀ c ∈ V₁, ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
          ∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 → ∃ i : Fin m, ∃ z0 ∈ ball (0 : ℂ) 1,
            ∀ w ∈ ball a₀ r, ∀ x : (F.obj a).val.curve.C,
              (F.realise a x).val = Ψ j w a →
              ∃ z ∈ closedBall z0 η, (F.realise c (e.hom x)).val = Ψ i z c := by
  intro g n hg F hn b V₀ m Ψ hV₀ hbV₀ hΨ hA
  obtain ⟨V₁, d, hV₁, hbV₁, hcpt, hsub, hd, hd1, hsep⟩ :=
    Separation.uniform_mark_separation g n F hn b hV₀ hbV₀ hΨ hA
  obtain ⟨r, hr, hr1, huni⟩ := uniform_equicontinuity m d (1 / 2) hd (by norm_num)
  refine ⟨V₁, r, 1 / 2, hV₁, hbV₁, hcpt, hsub, hr, hr1, by norm_num, by norm_num, ?_⟩
  intro a ha c hc e j a₀ ha₀
  obtain ⟨A, σ, hAσ⟩ := hA a (hsub (subset_closure ha))
  obtain ⟨A', σ', hAσ'⟩ := hA c (hsub (subset_closure hc))
  -- Lifts of the marks to the normalizations.
  have hp : ∀ x : F.B, ∀ s : Fin n, ∃ z : (F.obj x).val.curve.N,
      (F.obj x).val.curve.ν z = (F.obj x).val.mark s :=
    fun x s => (F.obj x).val.curve.ν_surjective _
  choose p hp using hp
  have hνinj : ∀ x : F.B, Function.Injective (F.obj x).val.curve.ν := by
    intro x z w h
    by_contra hne
    have h2 : (F.obj x).val.curve.ν z ∈ (F.obj x).val.curve.nodes := ⟨z, w, hne, rfl, h.symm⟩
    rw [hn x] at h2
    exact h2
  -- Without nodes the normalization is homeomorphic to the curve, hence connected.
  have hconn : ∀ x : F.B, ConnectedSpace (F.obj x).val.curve.N := by
    intro x
    haveI := (curveTopologyStatement (F.obj x).val.curve).2
    haveI := (F.obj x).val.curve.connected
    let h : (F.obj x).val.curve.N ≃ₜ (F.obj x).val.curve.C :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective _ ⟨hνinj x, (F.obj x).val.curve.ν_surjective⟩)
        (F.obj x).val.curve.isQuotientMap.continuous
    exact h.symm.surjective.connectedSpace h.symm.continuous
  haveI := hconn a
  haveI := hconn c
  have hlift : ∀ s, e.lift (p a s) = p c s := by
    intro s
    apply hνinj c
    rw [← e.hom_ν, hp, hp, e.hom_mark]
  have hgenus : 3 ≤ n ∨ Module.finrank ℚ (VFC.HQ 1 (F.obj c).val.curve.N) ≠ 0 := by
    by_cases h3 : 3 ≤ n
    · exact Or.inl h3
    refine Or.inr fun h0 => ?_
    have h1 := KSFamily.Model.genus_smooth (F.obj c).val.curve (hn c)
    rw [(F.obj c).val.genus_eq, h0, Nat.zero_div] at h1
    have h2 : g = 0 := by exact_mod_cast h1
    unfold stableRange at hg
    omega
  -- The separation of the marks in either atlas.
  have hsepA : ∀ x ∈ V₁, ∀ (B : HoloAtlas (F.obj x).val.curve.N) (τ : B.J ≃ Fin m),
      (∀ k, ∀ w ∈ ball (0 : ℂ) 4,
        (F.realise x ((F.obj x).val.curve.ν (B.ψ k w))).val = Ψ (τ k) w x) →
      ∀ k (c' : ℂ), ‖c'‖ ≤ 2 → ∀ s t, p x s ∈ B.ψ k '' closedBall c' d →
        p x t ∈ B.ψ k '' closedBall c' d → s = t := by
    intro x hx B τ hB k c' hc' s t hs ht
    have key : ∀ s, p x s ∈ B.ψ k '' closedBall c' d →
        ∃ w ∈ closedBall c' d, Ψ (τ k) w x = F.F.mark s x := by
      rintro s ⟨w, hw, hws⟩
      have hw4 : w ∈ ball (0 : ℂ) 4 := by
        have h1 := norm_le_norm_add_norm_sub' w c'
        have h2 := mem_closedBall_iff_norm.1 hw
        rw [mem_ball_zero_iff]
        linarith
      refine ⟨w, hw, ?_⟩
      rw [← hB k w hw4, hws, hp, F.mark]
    exact hsep x hx (τ k) c' hc' s t (key s hs) (key t ht)
  have hcard : Fintype.card A'.J ≤ m := le_of_eq ((Fintype.card_congr σ').trans (Fintype.card_fin m))
  obtain ⟨i₀, z0, hz0, himg⟩ := huni (F.obj a).val.curve.N (F.obj c).val.curve.N A A' hcard n
    (p a) (p c) hgenus (hsepA a ha A σ hAσ) (hsepA c hc A' σ' hAσ') e.lift hlift (σ.symm j) a₀ ha₀
  refine ⟨σ' i₀, z0, hz0, fun w hw x hx => ?_⟩
  have hw4 : w ∈ ball (0 : ℂ) 4 := by
    have h1 := norm_le_norm_add_norm_sub' w a₀
    have h2 := mem_ball_iff_norm.1 hw
    rw [mem_ball_zero_iff]
    linarith
  have hx' : x = (F.obj a).val.curve.ν (A.ψ (σ.symm j) w) := by
    apply (F.realise a).injective
    apply Subtype.ext
    rw [hx, hAσ (σ.symm j) w hw4, Equiv.apply_symm_apply]
  obtain ⟨z, hz, hzw⟩ := himg w hw
  have hz4 : z ∈ ball (0 : ℂ) 4 := by
    have h1 := norm_le_norm_add_norm_sub' z z0
    have h2 := mem_closedBall_iff_norm.1 hz
    have h3 := mem_ball_zero_iff.1 hz0
    rw [mem_ball_zero_iff]
    linarith
  refine ⟨z, hz, ?_⟩
  rw [hx', e.hom_ν, ← hzw]
  exact hAσ' i₀ z hz4

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Equidisc

end
