import ImplicitAtlas.Impl.Full.GW.OrbitChart.AuxAut
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

/-!
# Local `AuxAut`-action and germ uniqueness on a versal curve patch

Given a versal `DM.CurvePatch g (n + r)` `P` and basepoint `b₀ : P.B`, each element
`γ ∈ AuxAut (P.obj b₀)` lifts via `P.compatible (reindexPatch P γ.perm)` to a local
biholomorphic family automorphism `(f_γ, u_γ)` fixing `b₀`. Using openness of `P.F.proj`
and `P.full`, we prove germ uniqueness (`localIso_eventuallyEq`): any two continuous
local family isomorphisms inducing the same auxiliary isomorphism on the central fibre
agree on an open neighborhood of `b₀` and its preimage in `P.T`.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Compat.ProjOpen.Basic

namespace ImplicitAtlas.Impl.Full.GW.OrbitChart

variable {g n r : ℕ}

/-- A complex-analytic map on a subset of complex manifolds is smooth over `ℝ`. -/
lemma contMDiffOn_real_of_hol {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedSpace ℝ E₁] [IsScalarTower ℝ ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [NormedSpace ℝ E₂] [IsScalarTower ℝ ℂ E₂]
    {M₁ M₂ : Type*} [TopologicalSpace M₁] [ChartedSpace E₁ M₁]
    [TopologicalSpace M₂] [ChartedSpace E₂ M₂]
    {f : M₁ → M₂} {s : Set M₁}
    (hf : ContMDiffOn 𝓘(ℂ, E₁) 𝓘(ℂ, E₂) ω f s) :
    ContMDiffOn 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ f s := by
  intro x hx
  have h := hf x hx
  rw [contMDiffWithinAt_iff] at h ⊢
  refine ⟨h.1, ?_⟩
  exact (h.2.restrict_scalars ℝ).of_le le_top

/-- The family projection `P.F.proj : P.T → P.B` of any `CurvePatch` is an open map. -/
theorem curvePatch_proj_isOpenMap {m : ℕ} (P : CurvePatch g m) :
    IsOpenMap P.F.proj := by
  refine isOpenMap_iff_nhds_le.mpr fun c => ?_
  by_cases hc : c ∈ P.F.smoothLocus 𝓘(ℝ, BaseModel g m) 𝓘(ℝ, TotalModel g m)
  · exact (map_nhds_eq_of_surjective_mfderiv P.geom.projection c hc).ge
  · obtain ⟨k, a, b, hca, ha0, hm, -, -, -, -, heq⟩ := P.geom.nodes c hc
    intro s hs
    have hbp : P.F.proj c ∈ b.source := hm hca
    have hb0 : b (P.F.proj c) = 0 := by
      rw [heq c hca, ha0]
      simp
    have hU : a '' (P.F.proj ⁻¹' s ∩ a.source) ∈ 𝓝 (0 : ℂ × ℂ × (Fin k → ℂ)) := by
      rw [← ha0, ← a.map_nhds_eq hca]
      exact Filter.image_mem_map (Filter.inter_mem hs (a.open_source.mem_nhds hca))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    have hN : b.symm ⁻¹' s ∈ 𝓝 (b (P.F.proj c)) := by
      rw [hb0]
      refine Metric.mem_nhds_iff.mpr ⟨min (ε / 2) ((ε / 2) ^ 2),
        lt_min (by positivity) (by positivity), fun z hz => ?_⟩
      rw [mem_ball_zero_iff, lt_min_iff] at hz
      have h1 : ‖z.1‖ < (ε / 2) ^ 2 := lt_of_le_of_lt (norm_fst_le z) hz.2
      have h2 : ‖z.2‖ < ε / 2 := lt_of_le_of_lt (norm_snd_le z) hz.1
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z.1 (n := 2) (by norm_num)
      have hxn : ‖x‖ < ε / 2 := by
        have h : ‖x‖ ^ 2 < (ε / 2) ^ 2 := by
          rw [← norm_pow, hx]
          exact h1
        nlinarith [norm_nonneg x]
      have hmem : ((x, x, z.2) : ℂ × ℂ × (Fin k → ℂ)) ∈ Metric.ball 0 ε := by
        rw [mem_ball_zero_iff, Prod.norm_def, Prod.norm_def]
        exact max_lt (show ‖x‖ < ε by linarith)
          (max_lt (show ‖x‖ < ε by linarith) (show ‖z.2‖ < ε by linarith))
      obtain ⟨y, ⟨hys, hya⟩, hay⟩ := hball hmem
      have hbz : b (P.F.proj y) = z := by
        rw [heq y hya, hay]
        exact Prod.ext (show x * x = z.1 by rw [← hx, sq]) rfl
      change b.symm z ∈ s
      rw [← hbz, b.left_inv (hm hya)]
      exact hys
    have h := b.symm.map_nhds_eq (b.map_source hbp)
    rw [b.left_inv hbp] at h
    rw [← h]
    exact hN

/-- Germ uniqueness for local family isomorphisms `(f₁, u₁)` and `(f₂, u₂)` over an open
neighborhood `S` of `b₀` inducing the same central-fibre map: they agree on a smaller
open neighborhood `V ⊆ S` of `b₀` and its preimage `P.F.proj ⁻¹' V`. -/
theorem localIso_eventuallyEq (P : CurvePatch g (n + r)) (σ : Equiv.Perm (Fin r)) (b₀ : P.B)
    {S : Set P.B} (hS : IsOpen S) (hb₀ : b₀ ∈ S)
    {f₁ f₂ : P.B → P.B} {u₁ u₂ : P.T → P.T}
    (hf₁ : f₁ b₀ = b₀) (hf₂ : f₂ b₀ = b₀)
    (hu₁ : ContinuousOn u₁ (P.F.proj ⁻¹' S))
    (hu₂ : ContinuousOn u₂ (P.F.proj ⁻¹' S))
    (hiso₁ : ∀ a ∈ S, ∃ i : AuxiliaryIso (n := n) (P.obj a) (P.obj (f₁ a)) σ,
      ∀ x, u₁ (P.realise a x).val = (P.realise (f₁ a) (i.hom x)).val)
    (hiso₂ : ∀ a ∈ S, ∃ i : AuxiliaryIso (n := n) (P.obj a) (P.obj (f₂ a)) σ,
      ∀ x, u₂ (P.realise a x).val = (P.realise (f₂ a) (i.hom x)).val)
    (hcentral : ∀ x, u₁ (P.realise b₀ x).val = u₂ (P.realise b₀ x).val) :
    ∃ V : Set P.B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ S ∧
      (∀ b ∈ V, f₁ b = f₂ b) ∧ (∀ z ∈ P.F.proj ⁻¹' V, u₁ z = u₂ z) := by
  letI : T2Space P.T := P.geom.total_hausdorff
  have hrel : ∀ b ∈ S, ∃ g : P.G,
      g • f₁ b = f₂ b ∧ ∀ z : P.T, P.F.proj z = b → g • u₁ z = u₂ z := by
    intro b hb
    obtain ⟨i₁, hi₁⟩ := hiso₁ b hb
    obtain ⟨i₂, hi₂⟩ := hiso₂ b hb
    let e : MarkedCurve.Iso (P.obj (f₁ b)).val (P.obj (f₂ b)).val :=
      unreindexIso σ (i₁.symm.trans i₂)
    obtain ⟨g, ⟨hgf, hgu⟩, -⟩ := P.full (f₁ b) (f₂ b) e
    refine ⟨g, hgf, fun z hz => ?_⟩
    let x : (P.obj b).val.curve.C := (P.realise b).symm ⟨z, hz⟩
    have hx : (P.realise b x).val = z :=
      congrArg Subtype.val ((P.realise b).apply_symm_apply ⟨z, hz⟩)
    rw [← hx, hi₁ x, hi₂ x, hgu (i₁.hom x)]
    show (P.realise (f₂ b) (i₂.hom (i₁.hom.symm (i₁.hom x)))).val = _
    rw [Equiv.symm_apply_apply]
  have hsep : ∀ g : P.G, g ≠ 1 →
      ∃ Vg : Set P.B, IsOpen Vg ∧ b₀ ∈ Vg ∧
        ∀ b ∈ Vg, ∃ z : P.T, P.F.proj z = b ∧ g • u₁ z ≠ u₂ z := by
    intro g hg
    have hex : ∃ z : P.T, P.F.proj z = b₀ ∧ g • u₁ z ≠ u₂ z := by
      by_contra hall
      push_neg at hall
      obtain ⟨i₁, hi₁⟩ := hiso₁ b₀ hb₀
      have hfix : ∀ y : (P.obj b₀).val.curve.C, g • (P.realise b₀ y).val = (P.realise b₀ y).val := by
        intro y
        let y' : (P.obj (f₁ b₀)).val.curve.C := hf₁.symm ▸ y
        let x : (P.obj b₀).val.curve.C := i₁.hom.symm y'
        have hz : P.F.proj (P.realise b₀ x).val = b₀ := (P.realise b₀ x).property
        have h1 := hall (P.realise b₀ x).val hz
        rw [← hcentral x] at h1
        have h2 : u₁ (P.realise b₀ x).val = (P.realise b₀ y).val := by
          rw [hi₁ x, i₁.hom.apply_symm_apply y']
          have hcast : ∀ (b₁ : P.B) (h : b₁ = b₀),
              (P.realise b₁ (h.symm ▸ y)).val = (P.realise b₀ y).val := by
            rintro _ rfl; rfl
          exact hcast (f₁ b₀) hf₁
        rw [h2] at h1
        exact h1
      have hne : Nonempty (P.obj b₀).val.curve.C := by
        obtain ⟨z⟩ := (P.geom.norm b₀).surface.nonempty
        exact ⟨(P.realise b₀).symm ((P.geom.norm b₀).ν z)⟩
      obtain ⟨y₀⟩ := hne
      have hgb₀ : g • b₀ = b₀ := by
        have hp : P.F.proj (P.realise b₀ y₀).val = b₀ := (P.realise b₀ y₀).property
        calc g • b₀ = g • P.F.proj (P.realise b₀ y₀).val := by rw [hp]
          _ = P.F.proj (g • (P.realise b₀ y₀).val) := (P.equivariant g _).symm
          _ = P.F.proj (P.realise b₀ y₀).val := by rw [hfix y₀]
          _ = b₀ := hp
      obtain ⟨g', -, huniq⟩ := P.full b₀ b₀ (MarkedCurve.Iso.refl (P.obj b₀).val)
      have h1 : g = g' := huniq g ⟨hgb₀, hfix⟩
      have h2 : (1 : P.G) = g' := huniq 1 ⟨one_smul P.G b₀, fun y => one_smul P.G _⟩
      exact hg (h1.trans h2.symm)
    obtain ⟨z₀, hz₀, hne⟩ := hex
    have hopen : IsOpen (P.F.proj ⁻¹' S) := hS.preimage P.F.proj_continuous
    have hz₀S : z₀ ∈ P.F.proj ⁻¹' S := by simpa [hz₀] using hb₀
    have hcont1 : ContinuousAt (fun z => g • u₁ z) z₀ :=
      (P.actT g).continuous.continuousAt.comp (hu₁.continuousAt (hopen.mem_nhds hz₀S))
    have hcont2 : ContinuousAt u₂ z₀ := hu₂.continuousAt (hopen.mem_nhds hz₀S)
    obtain ⟨W₁, W₂, hW₁, hW₂, hmem₁, hmem₂, hdisj⟩ := t2_separation hne
    let W : Set P.T := (P.F.proj ⁻¹' S) ∩ ((fun z => g • u₁ z) ⁻¹' W₁) ∩ (u₂ ⁻¹' W₂)
    have hW_nhds : W ∈ 𝓝 z₀ :=
      Filter.inter_mem (Filter.inter_mem (hopen.mem_nhds hz₀S)
        (hcont1.preimage_mem_nhds (hW₁.mem_nhds hmem₁)))
        (hcont2.preimage_mem_nhds (hW₂.mem_nhds hmem₂))
    obtain ⟨W', hW'sub, hW'open, hz₀W'⟩ := mem_nhds_iff.mp hW_nhds
    refine ⟨P.F.proj '' W', curvePatch_proj_isOpenMap P W' hW'open, ⟨z₀, hz₀W', hz₀⟩, ?_⟩
    rintro b ⟨z, hzW', rfl⟩
    have hzW := hW'sub hzW'
    refine ⟨z, rfl, fun heq => Set.disjoint_left.mp hdisj hzW.1.2 ?_⟩
    change g • u₁ z ∈ W₂
    rw [heq]
    exact hzW.2
  letI : Fintype P.G := Fintype.ofFinite P.G
  let V : Set P.B := S ∩ ⋂ (g : {g : P.G // g ≠ 1}), (hsep g.1 g.2).choose
  have hV_open : IsOpen V :=
    hS.inter (isOpen_iInter_of_finite fun g => (hsep g.1 g.2).choose_spec.1)
  have hb₀V : b₀ ∈ V :=
    ⟨hb₀, Set.mem_iInter.mpr fun g => (hsep g.1 g.2).choose_spec.2.1⟩
  refine ⟨V, hV_open, hb₀V, Set.inter_subset_left, ?_, ?_⟩
  · intro b hb
    obtain ⟨g, hgf, hgu⟩ := hrel b hb.1
    have hg1 : g = 1 := by
      by_contra hne
      have hbg : b ∈ (hsep g hne).choose := Set.mem_iInter.mp hb.2 ⟨g, hne⟩
      obtain ⟨z, hzb, hzneq⟩ := (hsep g hne).choose_spec.2.2 b hbg
      exact hzneq (hgu z hzb)
    rw [hg1, one_smul] at hgf
    exact hgf
  · intro z hz
    have hb : P.F.proj z ∈ V := hz
    obtain ⟨g, -, hgu⟩ := hrel (P.F.proj z) hb.1
    have hg1 : g = 1 := by
      by_contra hne
      have hbg : P.F.proj z ∈ (hsep g hne).choose := Set.mem_iInter.mp hb.2 ⟨g, hne⟩
      obtain ⟨z', hzb', hzneq⟩ := (hsep g hne).choose_spec.2.2 (P.F.proj z) hbg
      exact hzneq (hgu z' hzb')
    have hz1 := hgu z rfl
    rw [hg1, one_smul] at hz1
    exact hz1

/-- Local family isomorphism data for one element `γ : AuxAut (P.obj b₀)` over `P`. -/
structure LocalStep (P : CurvePatch g (n + r)) (b₀ : P.B) (γ : AuxAut (P.obj b₀)) where
  f : PartialHomeomorph P.B P.B
  u : PartialHomeomorph P.T P.T
  mem_source : b₀ ∈ f.source
  map_base : f b₀ = b₀
  u_source : u.source = P.F.proj ⁻¹' f.source
  u_target : u.target = P.F.proj ⁻¹' f.target
  f_hol : ContMDiffOn 𝓘(ℂ, BaseModel g (n + r)) 𝓘(ℂ, BaseModel g (n + r)) ω f f.source
  f_symm_hol : ContMDiffOn 𝓘(ℂ, BaseModel g (n + r)) 𝓘(ℂ, BaseModel g (n + r)) ω f.symm f.target
  u_hol : ContMDiffOn 𝓘(ℂ, TotalModel g (n + r)) 𝓘(ℂ, TotalModel g (n + r)) ω u u.source
  u_symm_hol : ContMDiffOn 𝓘(ℂ, TotalModel g (n + r)) 𝓘(ℂ, TotalModel g (n + r)) ω u.symm u.target
  central : ∀ x, u (P.realise b₀ x).val = (P.realise b₀ (γ.hom x)).val
  fibre_iso : ∀ a ∈ f.source, ∃ i : AuxiliaryIso (n := n) (P.obj a) (P.obj (f a)) γ.perm,
    ∀ x, u (P.realise a x).val = (P.realise (f a) (i.hom x)).val

theorem LocalStep.proj_u {P : CurvePatch g (n + r)} {b₀ : P.B} {γ : AuxAut (P.obj b₀)}
    (L : LocalStep P b₀ γ) {z : P.T} (hz : z ∈ L.u.source) :
    P.F.proj (L.u z) = L.f (P.F.proj z) := by
  have ha : P.F.proj z ∈ L.f.source := by rwa [L.u_source] at hz
  obtain ⟨i, hi⟩ := L.fibre_iso (P.F.proj z) ha
  let x : (P.obj (P.F.proj z)).val.curve.C := (P.realise (P.F.proj z)).symm ⟨z, rfl⟩
  have hx : (P.realise (P.F.proj z) x).val = z :=
    congrArg Subtype.val ((P.realise (P.F.proj z)).apply_symm_apply ⟨z, rfl⟩)
  calc P.F.proj (L.u z)
      = P.F.proj (L.u (P.realise (P.F.proj z) x).val) := by rw [hx]
    _ = P.F.proj (P.realise (L.f (P.F.proj z)) (i.hom x)).val := by rw [hi x]
    _ = L.f (P.F.proj z) := (P.realise (L.f (P.F.proj z)) (i.hom x)).property

/-- Choose a `LocalStep` for any `γ : AuxAut (P.obj b₀)` from versality of `P`. -/
def chooseLocalStep (P : CurvePatch g (n + r)) (hP : VersalPatch P) (b₀ : P.B)
    (γ : AuxAut (P.obj b₀)) : LocalStep P b₀ γ := by
  have hcomp := hP.2 (reindexPatch P γ.perm) (holomorphic_reindexPatch P hP.1 γ.perm)
    b₀ b₀ γ.chosenIso
  let f := hcomp.choose
  let hcomp1 := hcomp.choose_spec
  let u := hcomp1.choose
  have h := hcomp1.choose_spec
  exact
    { f := f
      u := u
      mem_source := h.1
      map_base := h.2.1
      u_source := h.2.2.1
      u_target := h.2.2.2.1
      f_hol := h.2.2.2.2.1
      f_symm_hol := h.2.2.2.2.2.1
      u_hol := h.2.2.2.2.2.2.1
      u_symm_hol := h.2.2.2.2.2.2.2.1
      central := fun x =>
        (h.2.2.2.2.2.2.2.2.1 x).trans
          (congrArg (fun q => (P.realise b₀ q).val)
            (congrFun (congrArg DFunLike.coe γ.chosenIso_hom) x))
      fibre_iso := h.2.2.2.2.2.2.2.2.2 }

end ImplicitAtlas.Impl.Full.GW.OrbitChart
