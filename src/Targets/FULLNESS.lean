import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Fullness.Basic

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

/-- Near the centre of a holomorphic group action on a family of smooth stable curves which is
faithful on the central fibre and *full* there (every automorphism of the fibre over `b` is induced
by a group element, so `G ≅ Aut (F.obj b)`), every isomorphism of fibres is induced by exactly one
group element.  Fullness at the centre is the Deligne–Mumford picture `Γ_α = Aut C_α`
(Pardon, Def. 9.2.1(iv)); without it the conclusion at `b' = c = b` would force a surjectivity that
faithfulness alone does not provide (e.g. the trivial group acting on a universal genus 2 family). -/
theorem verify_pr_analysis_dm2_charts_smooth_asm_fullness :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ x : F.B, KSInjective F x ∧ (F.obj x).val.curve.nodes = ∅) →
    (∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (F.obj b).val.curve.nodes = ∅ → KSInjective F b →
    ∀ (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val),
      Nonempty (LocalClassification F Q b c e) ∧
      ∀ L₁ L₂ : LocalClassification F Q b c e, ∃ V : Set Q.B, IsOpen V ∧ c ∈ V ∧ V ⊆ L₁.U ∩ L₂.U ∧
        Set.EqOn L₁.f L₂.f V ∧ Set.EqOn L₁.u L₂.u (Q.F.proj ⁻¹' V)) →
    ∀ (G : Type) [Group G] [Finite G] [MulAction G F.B] [MulAction G F.T],
      (∀ γ : G, ContMDiff 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω (fun b' : F.B => γ • b')) →
      (∀ γ : G, ContMDiff 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, TotalModel g n) ω (fun z : F.T => γ • z)) →
      (∀ (γ : G) (z : F.T), F.F.proj (γ • z) = γ • F.F.proj z) →
      (∀ γ : G, γ • b = b) →
      ∀ (lift : ∀ (γ : G) (b' : F.B), MarkedCurve.Iso (F.obj b').val (F.obj (γ • b')).val),
      (∀ (γ : G) (b' : F.B) (x : (F.obj b').val.curve.C),
        γ • (F.realise b' x).val = (F.realise (γ • b') ((lift γ b').hom x)).val) →
      (∀ γ : G, (∀ x : (F.obj b).val.curve.C, γ • (F.realise b x).val = (F.realise b x).val) → γ = 1) →
      (∀ α : MarkedCurve.Iso (F.obj b).val (F.obj b).val, ∃ γ : G,
        ∀ x : (F.obj b).val.curve.C, γ • (F.realise b x).val = (F.realise b (α.hom x)).val) →
    ∃ (V : Set F.B) (hV : IsOpen V) (hVb : b ∈ V) (hinv : ∀ γ : G, ∀ x ∈ V, γ • x ∈ V),
      ∀ b' ∈ V, ∀ c ∈ V, ∀ e : MarkedCurve.Iso (F.obj b').val (F.obj c).val,
        ∃! γ : G, γ • b' = c ∧
          ∀ x : (F.obj b').val.curve.C, γ • (F.realise b' x).val = (F.realise c (e.hom x)).val :=
  ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.Fullness.full_near_centre