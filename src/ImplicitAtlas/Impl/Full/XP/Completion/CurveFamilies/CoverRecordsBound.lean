import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverTracked

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open ImplicitAtlas.Full.DM.Impl.TerminalAnalysis

/-- One prescribed combinatorial type. Empty types need no family. -/
def one_record (g n r d : ℕ) : Prop :=
  ∀ (Γ : StableMarked 0 r) (C : Cfg 0 r Γ), C.ρ < 1 → C.S.ρ = C.ρ →
    buffered (centres C) C.ρ → ∀ (F : Type) [Finite F]
      (V W : F → Set Γ.val.curve.N) (s : Finset Γ.val.curve.N), catalogue C V W s →
      ∀ c : Records C F s n d, Realized C V W s g c →
      ∃ U ∈ 𝓝 C.b0, ∃ (m : ℕ) (P : CurveFamilyData g (n+m)) (K : Set P.B), IsCompact K ∧
        ∀ b ∈ U, ∀ x, tracked C V W s c b x →
        ∃ z ∈ K, ∃ a : Stabilization (n := n) (r := m) (P.obj z).val,
          DMcoarsePoint _ a.target = x

theorem all_records {g n r d : ℕ} (hr : 3 ≤ r) (h : one_record g n r d) :
    bounded_lifts g n r d := by
  classical
  letI := WT.dmTopology 0 r
  intro y
  obtain ⟨Γ,rfl⟩ := Quotient.exists_rep y
  have hst : stableRange 0 r := by unfold stableRange;omega
  obtain ⟨C,hρ,he,hb,hk⟩ := buffered_cfg 0 r hst Γ
  obtain ⟨t,V,W,s,hV⟩ := catalogue_exists C hb
  obtain ⟨U,hU,k,m,P,K,hK,hu⟩ := uniform_parameters C V W s
    (h Γ C hρ he hb _ V W s hV)
  refine ⟨_,Bridge.cover_near C hst hk U hU,k,m,P,K,hK,?_⟩
  rintro x _ ⟨b,hb',rfl⟩ hx
  obtain ⟨c,hc⟩ := track C V W s hb he hV b x hx
  exact hu b hb' x c hc

theorem after_records
    (h : ∀ g n, stableRange g n → (n = 0 ∨ (g = 1 ∧ n = 1)) →
      ∀ r ≤ 3*g+n+4, ∀ d ≤ g+1, 3 ≤ r → 0 < d → one_record g n r d) :
    ImplicitAtlas.Full.DM.CurveFamilies :=
  after_covers fun g n hg hm r hr d hd k e => all_records k (h g n hg hm r hr d hd k e)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
