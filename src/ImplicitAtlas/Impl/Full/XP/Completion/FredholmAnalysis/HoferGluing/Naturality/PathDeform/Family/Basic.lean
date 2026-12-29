import ImplicitAtlas.Specs.Full.EL.FloerGluingPathDeformFamilySplit
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Stab
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.L3.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family.Kers.Basic

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family

open ImplicitAtlas.Full.EL

private def toSpecStab {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}
    {m m' : FloerModelledDatum T p q k δ}
    {t : FloerTransport m m'}
    {F : FloerDataFamily m m' t.W t.Y t.entry t.exit t.entry' t.exit' (fun s => (t.path s).1)}
    (U : UniformCompactStab t F) :
    ImplicitAtlas.Full.EL.UniformCompactStab t F where
  n := U.n
  L := U.L
  surj := U.surj
  C₀ := U.C₀
  C₁ := U.C₁
  hn₀ := U.hn₀
  hn₁ := U.hn₁
  hL₀ := U.hL₀
  hL₁ := U.hL₁
  R_supp := U.R_supp
  hR_supp_nonneg := U.hR_supp_nonneg
  ηBasis := U.ηBasis
  hηBasis_rel := U.hηBasis_rel
  hηBasis_supp := U.hηBasis_supp

theorem proved : FloerPathDeformFamilyStep := by
  intro hPreglue hLinear T p q r k δ m₁ m₁' m₂ m₂' hm₀ hm₁ hmap₁ hmap₂ hsm₁ hsm₂ hend₁ hend₂ g
  obtain ⟨U₁_raw⟩ := exists_uniformCompactStab g.t₁ g.F₁
  obtain ⟨U₂_raw⟩ := exists_uniformCompactStab g.t₂ g.F₂
  let U₁ : ImplicitAtlas.Full.EL.UniformCompactStab g.t₁ g.F₁ := toSpecStab U₁_raw
  let U₂ : ImplicitAtlas.Full.EL.UniformCompactStab g.t₂ g.F₂ := toSpecStab U₂_raw
  let I₀ : AuxInnerProduct (U₁.C₀.n + U₂.C₀.n) := stdAuxInnerProduct (U₁.C₀.n + U₂.C₀.n)
  let I₁ : AuxInnerProduct (U₁.C₁.n + U₂.C₁.n) := stdAuxInnerProduct (U₁.C₁.n + U₂.C₁.n)
  obtain ⟨L_lin₀, hL_lin₀⟩ := hLinear m₁ m₂ hm₀ g.A U₁.C₀ U₂.C₀ I₀
  obtain ⟨L_lin₁, hL_lin₁⟩ := hLinear m₁' m₂' hm₁ g.A U₁.C₁ U₂.C₁ I₁
  obtain ⟨L_stab, hL_stab_geom, hL_stab⟩ :=
    L3.proved hPreglue hLinear m₁ m₁' m₂ m₂' hm₀ hm₁ hmap₁ hmap₂ hsm₁ hsm₂ hend₁ hend₂ g U₁ U₂
  obtain ⟨L_ker, hL_ker_geom, hL_ker⟩ :=
    Kers.proved hPreglue hLinear m₁ m₁' m₂ m₂' hm₀ hm₁ hmap₁ hmap₂ hsm₁ hsm₂ hend₁ hend₂ g U₁ U₂
  refine ⟨g.A, U₁.C₀, U₂.C₀, U₁.C₁, U₂.C₁, I₀, I₁,
    max (max L_lin₀ L_lin₁) (max L_stab L_ker),
    U₁.hn₀.trans U₁.hn₁.symm, U₂.hn₀.trans U₂.hn₁.symm, ?_⟩
  intro L hL
  have hL_lin₀' : L_lin₀ ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hL_lin₁' : L_lin₁ ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hL_stab' : L_stab ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_ker' : L_ker ≤ L :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL_geom' : g.L_geom ≤ L := le_trans hL_stab_geom hL_stab'
  have hL3_at := hL_stab L hL_stab'
  have hKers_at := hL_ker L hL_ker'
  rcases hgd : g.gluedData L hL_geom' with
    ⟨d₀, d₁, t₃, F₃, hd₀_pre, hd₀_L2, hd₁_pre, hd₁_L2, _⟩
  rw [hgd] at hL3_at hKers_at
  dsimp only at hL3_at hKers_at
  obtain ⟨S₀, κ₀, hM₀, hG₀⟩ := hL_lin₀ L d₀ hd₀_pre hd₀_L2 hL_lin₀'
  obtain ⟨S₁, κ₁, hM₁, hG₁⟩ := hL_lin₁ L d₁ hd₁_pre hd₁_L2 hL_lin₁'
  obtain ⟨hL3⟩ := hL3_at
  exact ⟨d₀, S₀, κ₀, d₁, S₁, κ₁, g.t₁, g.t₂, t₃,
    hd₀_pre, hM₀, hG₀, hd₁_pre, hM₁, hG₁,
    hKers_at S₀ κ₀ S₁ κ₁ hM₀ hG₀ hM₁ hG₁ hL3⟩

end ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferGluing.Naturality.PathDeform.Family

end
