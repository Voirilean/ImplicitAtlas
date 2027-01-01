import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.BaseChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

/-!
# Local Smooth Projections onto the Central Normalization `a.domain.curve.N`

Constructs smooth local fibre projections `π : P.T → a.val.domain.curve.N` around every point of
the smooth central fibre `P.F.fibre s`, as well as mark-preserving shifted projections around each
of the `ℓ` auxiliary marked points `P.F.mark (Fin.natAdd n j) s`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

lemma contMDiffOn_real_of_complex {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {s : Set M} (hf : ContMDiffOn 𝓘(ℂ, E) 𝓘(ℂ, F) ω f s) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f s := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩

lemma contMDiff_real_of_complex_gen {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} (hf : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ, F) ω f) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f := by
  rw [← contMDiffOn_univ] at hf ⊢
  exact contMDiffOn_real_of_complex hf

section Setup

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} (setup : SmoothSliceSetup x)

/-- Because the central curve `a.val.domain.curve` has no nodes, every point of the central fibre
`setup.S.P.F.fibre setup.S.s` lies in `smoothLocus`. -/
theorem central_fibre_smooth {q : setup.S.P.T} (hq : setup.S.P.F.proj q = setup.S.s) :
    q ∈ setup.S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) := by
  by_contra hns
  obtain ⟨z, w, hzw, hlift⟩ :=
    (setup.S.P.geom.norm setup.S.s).two_lifts ⟨q, hq⟩ hns
  let z' : setup.a.val.domain.curve.N :=
    setup.S.iso.lift.symm ((setup.S.P.norm setup.S.s).symm z)
  let w' : setup.a.val.domain.curve.N :=
    setup.S.iso.lift.symm ((setup.S.P.norm setup.S.s).symm w)
  have hzw' : z' ≠ w' := fun heq => hzw (by
    have h1 := congrArg setup.S.iso.lift heq
    simp only [z', w', Diffeomorph.apply_symm_apply] at h1
    have h2 := congrArg (setup.S.P.norm setup.S.s) h1
    simpa [Diffeomorph.apply_symm_apply] using h2)
  have hval : ∀ u : (setup.S.P.geom.norm setup.S.s).surface.carrier,
      setup.S.P.realise setup.S.s (setup.S.iso.hom
        (setup.a.val.domain.curve.ν (setup.S.iso.lift.symm ((setup.S.P.norm setup.S.s).symm u)))) =
      (setup.S.P.geom.norm setup.S.s).ν u := by
    intro u
    have h1 : setup.S.iso.hom (setup.a.val.domain.curve.ν
        (setup.S.iso.lift.symm ((setup.S.P.norm setup.S.s).symm u))) =
        (setup.S.P.obj setup.S.s).val.curve.ν ((setup.S.P.norm setup.S.s).symm u) := by
      have hν := setup.S.iso.hom_ν (setup.S.iso.lift.symm ((setup.S.P.norm setup.S.s).symm u))
      simpa [Diffeomorph.apply_symm_apply] using hν
    rw [h1, setup.S.P.descent, Diffeomorph.apply_symm_apply]
  have hz_eq : (setup.S.P.geom.norm setup.S.s).ν z = ⟨q, hq⟩ := (hlift z).mpr (Or.inl rfl)
  have hw_eq : (setup.S.P.geom.norm setup.S.s).ν w = ⟨q, hq⟩ := (hlift w).mpr (Or.inr rfl)
  have hν_eq : setup.a.val.domain.curve.ν z' = setup.a.val.domain.curve.ν w' := by
    apply setup.S.iso.hom.injective
    apply (setup.S.P.realise setup.S.s).injective
    rw [hval z, hval w, hz_eq, hw_eq]
  have hmem : setup.a.val.domain.curve.ν z' ∈ setup.a.val.domain.curve.nodes :=
    ⟨z', w', hzw', rfl, hν_eq.symm⟩
  rw [setup.a_smooth] at hmem
  exact hmem

/-- A local smooth projection `π : P.T → a.val.domain.curve.N` defined on an open neighborhood `W`
of a central-fibre point `p`, recovering the canonical central-fibre identification. -/
structure LocalNormProj (p : setup.S.P.T) where
  W : Set setup.S.P.T
  hW_open : IsOpen W
  hp_W : p ∈ W
  π : setup.S.P.T → setup.a.val.domain.curve.N
  hπ_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ π W
  hπ_central : ∀ q ∈ W, ∀ c : setup.a.val.domain.curve.C,
    (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).val = q →
    setup.a.val.domain.curve.ν (π q) = c

/-- Pull back a normalizing-surface point to `a.val.domain.curve.N` via `P.norm s` and `S.iso`. -/
def centralNormToN (u : (setup.S.P.geom.norm setup.S.s).surface.carrier) :
    setup.a.val.domain.curve.N :=
  setup.S.iso.lift.symm ((setup.S.P.norm setup.S.s).symm u)

lemma contMDiff_centralNormToN :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (centralNormToN setup) := by
  have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (centralNormToN setup) :=
    setup.S.iso.lift.symm.contMDiff.comp (setup.S.P.norm setup.S.s).symm.contMDiff
  exact contMDiff_real_of_complex_gen h1

lemma ν_centralNormToN_of_val {u : (setup.S.P.geom.norm setup.S.s).surface.carrier}
    {c : setup.a.val.domain.curve.C}
    (h : ((setup.S.P.geom.norm setup.S.s).ν u).val =
      (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).val) :
    setup.a.val.domain.curve.ν (centralNormToN setup u) = c := by
  apply setup.S.iso.hom.injective
  apply (setup.S.P.realise setup.S.s).injective
  apply Subtype.ext
  have h1 : setup.S.iso.hom (setup.a.val.domain.curve.ν (centralNormToN setup u)) =
      (setup.S.P.obj setup.S.s).val.curve.ν ((setup.S.P.norm setup.S.s).symm u) := by
    have hν := setup.S.iso.hom_ν (centralNormToN setup u)
    simpa [centralNormToN, Diffeomorph.apply_symm_apply] using hν
  rw [h1, setup.S.P.descent, Diffeomorph.apply_symm_apply]
  exact h

/-- Around every point `p` of the central fibre, there is a smooth local projection
`LocalNormProj setup p`. -/
theorem exists_localNormProj {p : setup.S.P.T} (hp : setup.S.P.F.proj p = setup.S.s) :
    Nonempty (LocalNormProj setup p) := by
  obtain ⟨triv⟩ := exists_localFibreTriv setup.S.P setup.S.s p hp (central_fibre_smooth setup hp)
  obtain ⟨ψ, hψ_val, hψ_hol, -⟩ := triv.lift_norm_hol setup.hol_P triv.b₀_mem
  let π : setup.S.P.T → setup.a.val.domain.curve.N :=
    fun q => centralNormToN setup (ψ (triv.coord q))
  have hcoord_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞
      triv.coord triv.W_T := contMDiffOn_real_of_complex triv.coord_hol
  have hψ_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (ball (0 : ℂ) triv.R) :=
    contMDiffOn_real_of_complex hψ_hol
  have hπ_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ π triv.W_T :=
    (contMDiff_centralNormToN setup).comp_contMDiffOn
      (hψ_sm.comp hcoord_sm (fun q hq => triv.W_T_coord q hq))
  refine ⟨{
    W := triv.W_T
    hW_open := triv.W_T_open
    hp_W := triv.p_mem
    π := π
    hπ_sm := hπ_sm
    hπ_central := fun q hq c hc => by
      apply ν_centralNormToN_of_val setup
      rw [hψ_val (triv.coord q) (triv.W_T_coord q hq)]
      have hproj : setup.S.P.F.proj q = setup.S.s := by
        rw [← hc]; exact (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).property
      have hΦ := triv.Φ_coord q hq
      rw [hproj] at hΦ
      rw [hΦ, hc]
  }⟩

/-- Around each auxiliary mark `p_j = P.F.mark (Fin.natAdd n j) s`, shifting the fibre coordinate
by `m_j(b) = triv.coord (P.F.mark (Fin.natAdd n j) b)` yields a smooth local projection that maps
the entire section `P.F.mark (Fin.natAdd n j)` near `s` to `S.stab.y j`. -/
theorem exists_markedLocalNormProj (j : Fin setup.S.stab.ℓ) :
    ∃ (L : LocalNormProj setup (setup.S.P.F.mark (Fin.natAdd n j) setup.S.s))
      (B_j : Set setup.S.P.B),
      IsOpen B_j ∧ setup.S.s ∈ B_j ∧
      ∀ b ∈ B_j,
        setup.S.P.F.mark (Fin.natAdd n j) b ∈ L.W ∧
        setup.a.val.domain.curve.ν (L.π (setup.S.P.F.mark (Fin.natAdd n j) b)) =
          setup.S.stab.y j := by
  let k_idx : Fin (n + setup.S.stab.ℓ) := Fin.natAdd n j
  let p : setup.S.P.T := setup.S.P.F.mark k_idx setup.S.s
  have hp_proj : setup.S.P.F.proj p = setup.S.s := setup.S.P.F.mark_section k_idx setup.S.s
  obtain ⟨triv⟩ := exists_localFibreTriv setup.S.P setup.S.s p hp_proj
    (central_fibre_smooth setup hp_proj)
  obtain ⟨ψ, hψ_val, hψ_hol, -⟩ := triv.lift_norm_hol setup.hol_P triv.b₀_mem
  have hp_eq : p = (setup.S.P.realise setup.S.s (setup.S.iso.hom (setup.S.stab.y j))).val := by
    have hmark : (addMarks setup.a.val.domain setup.S.stab.ℓ setup.S.stab.y setup.S.stab.legal).mark
        k_idx = setup.S.stab.y j := by
      have hk : k_idx = finSumFinEquiv (Sum.inr j) := by
        ext; simp [k_idx, finSumFinEquiv_apply_right]
      rw [hk]
      exact addMarks_new _ _ _ _ j
    have hiso : setup.S.iso.hom (setup.S.stab.y j) = (setup.S.P.obj setup.S.s).val.mark k_idx := by
      rw [← hmark]; exact setup.S.iso.hom_mark k_idx
    rw [hiso, setup.S.P.mark]
  let m_fn : setup.S.P.B → ℂ := fun b => triv.coord (setup.S.P.F.mark k_idx b)
  have hm_zero : m_fn setup.S.s = 0 := by
    have h1 := triv.coord_Φ setup.S.s triv.b₀_mem 0 (mem_ball_self triv.R_pos)
    rwa [triv.Φ_center] at h1
  let B₀ : Set setup.S.P.B :=
    (setup.S.P.F.mark k_idx) ⁻¹' triv.W_T ∩ m_fn ⁻¹' ball (0 : ℂ) (triv.R / 2)
  have hm_cont_on : ContinuousOn m_fn ((setup.S.P.F.mark k_idx) ⁻¹' triv.W_T) :=
    triv.coord_cont.comp (setup.S.P.F.mark_continuous k_idx).continuousOn (mapsTo_preimage _ _)
  have hB₀_open : IsOpen B₀ :=
    hm_cont_on.isOpen_inter_preimage
      (triv.W_T_open.preimage (setup.S.P.F.mark_continuous k_idx)) isOpen_ball
  have hs_B₀ : setup.S.s ∈ B₀ :=
    ⟨triv.p_mem, by
      show m_fn setup.S.s ∈ ball (0 : ℂ) (triv.R / 2)
      rw [hm_zero]; exact mem_ball_self (half_pos triv.R_pos)⟩
  let W_j : Set setup.S.P.T :=
    triv.W_T ∩ triv.coord ⁻¹' ball (0 : ℂ) (triv.R / 2) ∩ setup.S.P.F.proj ⁻¹' B₀
  have hW_j_open : IsOpen W_j :=
    (triv.coord_cont.isOpen_inter_preimage triv.W_T_open isOpen_ball).inter
      (hB₀_open.preimage setup.S.P.F.proj_continuous)
  have hp_W_j : p ∈ W_j := by
    refine ⟨⟨triv.p_mem, ?_⟩, ?_⟩
    · change m_fn setup.S.s ∈ ball (0 : ℂ) (triv.R / 2)
      rw [hm_zero]; exact mem_ball_self (half_pos triv.R_pos)
    · simpa [hp_proj] using hs_B₀
  let coord' : setup.S.P.T → ℂ := fun q => triv.coord q - m_fn (setup.S.P.F.proj q)
  have hcoord'_ball : ∀ q ∈ W_j, coord' q ∈ ball (0 : ℂ) triv.R := by
    intro q hq
    have h1 : ‖triv.coord q‖ < triv.R / 2 := by simpa [mem_ball_zero_iff] using hq.1.2
    have h2 : ‖m_fn (setup.S.P.F.proj q)‖ < triv.R / 2 := by
      simpa [mem_ball_zero_iff] using hq.2.2
    rw [mem_ball_zero_iff]
    calc ‖coord' q‖ = ‖triv.coord q - m_fn (setup.S.P.F.proj q)‖ := rfl
      _ ≤ ‖triv.coord q‖ + ‖m_fn (setup.S.P.F.proj q)‖ := norm_sub_le _ _
      _ < triv.R / 2 + triv.R / 2 := add_lt_add h1 h2
      _ = triv.R := add_halves triv.R
  have hcoord_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞
      triv.coord W_j :=
    (contMDiffOn_real_of_complex triv.coord_hol).mono (fun _ h => h.1.1)
  have hproj_sm : ContMDiff 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.F.proj :=
    contMDiff_real_of_complex_gen setup.S.P.hol
  have hmark_sm : ContMDiff 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ (setup.S.P.F.mark k_idx) :=
    contMDiff_real_of_complex_gen (setup.S.P.sections k_idx)
  have hm_comp_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞
      (fun q => m_fn (setup.S.P.F.proj q)) W_j := by
    have h1 : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞
        triv.coord triv.W_T := contMDiffOn_real_of_complex triv.coord_hol
    have h2 : ContMDiff 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞
        (fun q => setup.S.P.F.mark k_idx (setup.S.P.F.proj q)) :=
      hmark_sm.comp hproj_sm
    exact h1.comp h2.contMDiffOn (fun q hq => hq.2.1)
  have hcoord'_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞
      coord' W_j := hcoord_sm.sub hm_comp_sm
  have hψ_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (ball (0 : ℂ) triv.R) :=
    contMDiffOn_real_of_complex hψ_hol
  let π : setup.S.P.T → setup.a.val.domain.curve.N :=
    fun q => centralNormToN setup (ψ (coord' q))
  have hπ_sm : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ π W_j :=
    (contMDiff_centralNormToN setup).comp_contMDiffOn (hψ_sm.comp hcoord'_sm hcoord'_ball)
  let L : LocalNormProj setup p := {
    W := W_j
    hW_open := hW_j_open
    hp_W := hp_W_j
    π := π
    hπ_sm := hπ_sm
    hπ_central := fun q hq c hc => by
      apply ν_centralNormToN_of_val setup
      have hproj : setup.S.P.F.proj q = setup.S.s := by
        rw [← hc]; exact (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).property
      have hc' : coord' q = triv.coord q := by
        simp [coord', hproj, hm_zero]
      rw [hc', hψ_val (triv.coord q) (triv.W_T_coord q hq.1.1)]
      have hΦ := triv.Φ_coord q hq.1.1
      rw [hproj] at hΦ
      rw [hΦ, hc]
  }
  refine ⟨L, B₀, hB₀_open, hs_B₀, fun b hb => ?_⟩
  have hmem : setup.S.P.F.mark k_idx b ∈ W_j := by
    refine ⟨⟨hb.1, hb.2⟩, ?_⟩
    simpa [setup.S.P.F.mark_section k_idx b] using hb
  refine ⟨hmem, ?_⟩
  have hc'0 : coord' (setup.S.P.F.mark k_idx b) = 0 := by
    simp [coord', m_fn, setup.S.P.F.mark_section k_idx b]
  have hπ_eq : π (setup.S.P.F.mark k_idx b) = π p := by
    simp only [π, hc'0]
    have hp0 : coord' p = 0 := by simp [coord', m_fn, hp_proj, p]
    rw [hp0]
  rw [show L.π (setup.S.P.F.mark k_idx b) = π (setup.S.P.F.mark k_idx b) from rfl, hπ_eq]
  exact L.hπ_central p hp_W_j (setup.S.stab.y j) hp_eq.symm

end Setup

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
