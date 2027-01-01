import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.LocalProj
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract.Glue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth Fibrewise Inverse `ψ : P.B → N → P.T` of `(P.F.proj, triv.π_N)`

Given `setup : SmoothSliceSetup x`, `triv : SmoothFibreTriv setup`, and `C^∞` smoothness
`hπ_smooth` of `triv.π_N` on `triv.W_T`, constructs an open base neighborhood `V_B ∋ setup.S.s`
and a smooth map `ψ : P.B → N → P.T` inverting `(P.F.proj, triv.π_N)` globally on every fibre
over `V_B`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassCollapseRetract

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde

section PullbackDiffeo

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)

/-- Global smooth fibrewise inverse of `(P.F.proj, triv.π_N)` over an open neighborhood `V_B ∋ S.s`. -/
structure FibreDiffeo where
  V_B : Set setup.S.P.B
  isOpen_V_B : IsOpen V_B
  s_mem_V_B : setup.S.s ∈ V_B
  Ω₀ : Set (BaseModel g (n + setup.S.stab.ℓ))
  isOpen_Ω₀ : IsOpen Ω₀
  zero_mem_Ω₀ : (0 : BaseModel g (n + setup.S.stab.ℓ)) ∈ Ω₀
  Ω₀_sub : Ω₀ ⊆ triv.Ω_B
  b₀_maps : MapsTo triv.b₀ Ω₀ V_B
  fibre_smooth : ∀ b ∈ V_B, ∀ q : setup.S.P.T, setup.S.P.F.proj q = b →
    q ∈ setup.S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∧ q ∈ triv.W_T
  ψ : setup.S.P.B → setup.a.val.domain.curve.N → setup.S.P.T
  ψ_smooth : ContMDiffOn
    (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, ℂ))
    𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞
    (fun p : setup.S.P.B × setup.a.val.domain.curve.N => ψ p.1 p.2) (V_B ×ˢ Set.univ)
  proj_ψ : ∀ b ∈ V_B, ∀ z, setup.S.P.F.proj (ψ b z) = b
  π_N_ψ : ∀ b ∈ V_B, ∀ z, triv.π_N (ψ b z) = z
  ψ_π_N : ∀ b ∈ V_B, ∀ q, setup.S.P.F.proj q = b → ψ b (triv.π_N q) = q
  ψ_central : ∀ z, ψ setup.S.s z =
    (setup.S.P.realise setup.S.s (setup.S.iso.hom (setup.a.val.domain.curve.ν z))).val

/-- Canonical embedding of the central normalization `N` into `P.T`. -/
def centralEmb (z : setup.a.val.domain.curve.N) : setup.S.P.T :=
  (setup.S.P.realise setup.S.s (setup.S.iso.hom (setup.a.val.domain.curve.ν z))).val

lemma ν_injective : Function.Injective setup.a.val.domain.curve.ν := by
  intro z₁ z₂ h
  by_contra hne
  have hmem : setup.a.val.domain.curve.ν z₁ ∈ setup.a.val.domain.curve.nodes :=
    ⟨z₁, z₂, hne, rfl, h.symm⟩
  rw [setup.a_smooth] at hmem
  exact hmem

lemma centralEmb_eq_norm (z : setup.a.val.domain.curve.N) :
    centralEmb setup z =
      ((setup.S.P.geom.norm setup.S.s).ν (setup.S.P.norm setup.S.s (setup.S.iso.lift z))).val := by
  unfold centralEmb
  have hν : setup.S.iso.hom (setup.a.val.domain.curve.ν z) =
      (setup.S.P.obj setup.S.s).val.curve.ν (setup.S.iso.lift z) := setup.S.iso.hom_ν z
  rw [hν]
  exact congrArg Subtype.val (setup.S.P.descent setup.S.s (setup.S.iso.lift z))

lemma centralEmb_proj (z : setup.a.val.domain.curve.N) :
    setup.S.P.F.proj (centralEmb setup z) = setup.S.s :=
  (setup.S.P.realise setup.S.s _).property

lemma centralEmb_mem_W_T (z : setup.a.val.domain.curve.N) :
    centralEmb setup z ∈ triv.W_T :=
  triv.fibre_sub_W_T 0 triv.zero_mem_Ω_B _ (by rw [triv.b₀_zero]; exact centralEmb_proj setup z)

lemma π_N_centralEmb (z : setup.a.val.domain.curve.N) :
    triv.π_N (centralEmb setup z) = z :=
  ν_injective setup (triv.π_N_central (setup.a.val.domain.curve.ν z))

lemma centralEmb_contMDiff :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ (centralEmb setup) := by
  have h1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (fun z : setup.a.val.domain.curve.N => setup.S.P.norm setup.S.s (setup.S.iso.lift z)) :=
    contMDiff_real_of_complex_gen
      ((setup.S.P.norm setup.S.s).contMDiff.comp setup.S.iso.lift.contMDiff)
  have h2 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞
      (fun u => ((setup.S.P.geom.norm setup.S.s).ν u).val) :=
    (setup.S.P.geom.norm setup.S.s).smooth
  have heq : centralEmb setup =
      fun z => ((setup.S.P.geom.norm setup.S.s).ν
        (setup.S.P.norm setup.S.s (setup.S.iso.lift z))).val :=
    funext (centralEmb_eq_norm setup)
  rw [heq]
  exact h2.comp h1

lemma centralEmb_surj_fibre {q : setup.S.P.T} (hq : setup.S.P.F.proj q = setup.S.s) :
    ∃ z : setup.a.val.domain.curve.N, centralEmb setup z = q := by
  obtain ⟨z, hz⟩ := setup.a.val.domain.curve.ν_surjective
    (setup.S.iso.hom.symm ((setup.S.P.realise setup.S.s).symm ⟨q, hq⟩))
  exact ⟨z, by unfold centralEmb; rw [hz]; simp⟩

private lemma finrank_total_eq :
    Module.finrank ℝ (TotalModel g (n + setup.S.stab.ℓ)) =
      Module.finrank ℝ (BaseModel g (n + setup.S.stab.ℓ) × ℂ) := by
  simp only [TotalModel, BaseModel, Module.finrank_prod, Module.finrank_pi_fintype,
    Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]
  ring

/-- Composing a `ContDiffOn` map on `E₁ × E₂` with two `ContMDiffOn` maps into `E₁` and `E₂`,
avoiding `ChartedSpace (E₁ × E₂) (E₁ × E₂)` instance diamonds. -/
lemma contMDiffOn_comp_prod
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : WithTop ℕ∞} {f₁ : M → E₁} {f₂ : M → E₂} {g : E₁ × E₂ → F}
    {s : Set M} {t : Set (E₁ × E₂)}
    (hg : ContDiffOn ℝ n g t)
    (hf₁ : ContMDiffOn I 𝓘(ℝ, E₁) n f₁ s)
    (hf₂ : ContMDiffOn I 𝓘(ℝ, E₂) n f₂ s)
    (hmaps : ∀ x ∈ s, (f₁ x, f₂ x) ∈ t) :
    ContMDiffOn I 𝓘(ℝ, F) n (fun x => g (f₁ x, f₂ x)) s := by
  intro x hx
  rw [contMDiffWithinAt_iff]
  have h1 := contMDiffWithinAt_iff.mp (hf₁ x hx)
  have h2 := contMDiffWithinAt_iff.mp (hf₂ x hx)
  refine ⟨ContinuousWithinAt.comp (f := fun y => (f₁ y, f₂ y)) (g := g)
    (hg.continuousOn _ (hmaps x hx)) (h1.1.prod h2.1) hmaps, ?_⟩
  have hprod : ContDiffWithinAt ℝ n
      (fun y => (f₁ ((extChartAt I x).symm y), f₂ ((extChartAt I x).symm y)))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
    have h1' : ContDiffWithinAt ℝ n (fun y => f₁ ((extChartAt I x).symm y))
        ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
      simpa [Function.comp_def] using h1.2
    have h2' : ContDiffWithinAt ℝ n (fun y => f₂ ((extChartAt I x).symm y))
        ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
      simpa [Function.comp_def] using h2.2
    exact h1'.prod h2'
  have hval : (f₁ ((extChartAt I x).symm (extChartAt I x x)),
      f₂ ((extChartAt I x).symm (extChartAt I x x))) = (f₁ x, f₂ x) := by
    have hli : (extChartAt I x).symm (extChartAt I x x) = x :=
      (extChartAt I x).left_inv (mem_extChartAt_source x)
    rw [hli]
  have hg_at : ContDiffWithinAt ℝ n g t
      (f₁ ((extChartAt I x).symm (extChartAt I x x)),
        f₂ ((extChartAt I x).symm (extChartAt I x x))) := by
    rw [hval]
    exact hg _ (hmaps x hx)
  have hcomp := hg_at.comp (extChartAt I x x) hprod (fun y hy => hmaps _ hy.1)
  simpa [Function.comp_def] using hcomp

/-- At every `z₀ : N`, the map `Φ q = (P.F.proj q, triv.π_N q)` has bijective differential
in charts at `q₀ = centralEmb z₀`, hence admits a `C^∞` local inverse around `(S.s, z₀)`. -/
private lemma local_smooth_inverse
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    (z₀ : setup.a.val.domain.curve.N) :
    ∃ (Uq : Set setup.S.P.T) (Vb : Set setup.S.P.B) (On : Set setup.a.val.domain.curve.N)
      (ψloc : setup.S.P.B × setup.a.val.domain.curve.N → setup.S.P.T),
      IsOpen Uq ∧ centralEmb setup z₀ ∈ Uq ∧ Uq ⊆ triv.W_T ∧
      IsOpen Vb ∧ setup.S.s ∈ Vb ∧
      IsOpen On ∧ z₀ ∈ On ∧
      ContMDiffOn (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ ψloc (Vb ×ˢ On) ∧
      (∀ q ∈ Uq, setup.S.P.F.proj q ∈ Vb ∧ triv.π_N q ∈ On ∧
        ψloc (setup.S.P.F.proj q, triv.π_N q) = q) ∧
      (∀ p ∈ Vb ×ˢ On, ψloc p ∈ Uq ∧
        setup.S.P.F.proj (ψloc p) = p.1 ∧ triv.π_N (ψloc p) = p.2) := by
  classical
  let m := n + setup.S.stab.ℓ
  let EB := BaseModel g m
  let ET := TotalModel g m
  let P := setup.S.P
  let s := setup.S.s
  let q₀ := centralEmb setup z₀
  haveI : IsManifold 𝓘(ℝ, EB) ∞ P.B := isManifold_real_of_complex
  haveI : IsManifold 𝓘(ℝ, ET) ∞ P.T := isManifold_real_of_complex
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N := setup.a.val.domain.curve.surface.smooth
  haveI : T2Space P.T := P.geom.total_hausdorff
  let eT := chartAt ET q₀
  let eB := chartAt EB s
  let eN := chartAt ℂ z₀
  let x₀ : ET := eT q₀
  let y₀ : EB := eB s
  let w₀ : ℂ := eN z₀
  have hq₀_proj : P.F.proj q₀ = s := centralEmb_proj setup z₀
  have hq₀_π : triv.π_N q₀ = z₀ := π_N_centralEmb setup triv z₀
  have hq₀_W : q₀ ∈ triv.W_T := centralEmb_mem_W_T setup triv z₀
  have hq₀_sm : q₀ ∈ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) := central_fibre_smooth setup hq₀_proj
  let Φ : P.T → P.B × setup.a.val.domain.curve.N := fun q => (P.F.proj q, triv.π_N q)
  have hproj_sm : ContMDiff 𝓘(ℝ, ET) 𝓘(ℝ, EB) ∞ P.F.proj := P.geom.projection
  have hΦ_sm : ContMDiffOn 𝓘(ℝ, ET) (𝓘(ℝ, EB).prod 𝓘(ℝ, ℂ)) ∞ Φ triv.W_T :=
    hproj_sm.contMDiffOn.prod_mk hπ_smooth
  let G : ET → EB × ℂ := fun y => (eB (P.F.proj (eT.symm y)), eN (triv.π_N (eT.symm y)))
  have hG_x₀ : G x₀ = (y₀, w₀) := by
    simp only [G, x₀, y₀, w₀, eT.left_inv (mem_chart_source ET q₀), hq₀_proj, hq₀_π]
  let Udom' : Set P.T :=
    (eT.source ∩ P.F.proj ⁻¹' eB.source) ∩ (triv.W_T ∩ triv.π_N ⁻¹' eN.source)
  have hUdom'_open : IsOpen Udom' :=
    (eT.open_source.inter (eB.open_source.preimage P.F.proj_continuous)).inter
      (hπ_smooth.continuousOn.isOpen_inter_preimage triv.isOpen_W_T eN.open_source)
  have hq₀_Udom' : q₀ ∈ Udom' :=
    ⟨⟨mem_chart_source ET q₀, by show P.F.proj q₀ ∈ eB.source; rw [hq₀_proj]; exact mem_chart_source EB s⟩,
      ⟨hq₀_W, by show triv.π_N q₀ ∈ eN.source; rw [hq₀_π]; exact mem_chart_source ℂ z₀⟩⟩
  let Sx : Set ET := eT.target ∩ eT.symm ⁻¹' Udom'
  have hSx_open : IsOpen Sx :=
    eT.continuousOn_invFun.isOpen_inter_preimage eT.open_target hUdom'_open
  have hx₀_Sx : x₀ ∈ Sx :=
    ⟨mem_chart_target ET q₀, by simpa [x₀, eT.left_inv (mem_chart_source ET q₀)] using hq₀_Udom'⟩
  have hG_cd : ContDiffOn ℝ ∞ G Sx := by
    have heT_inv : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ eT.symm Sx :=
      contMDiffOn_chart_symm.mono inter_subset_left
    have h1 : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, EB) ∞ (fun y => eB (P.F.proj (eT.symm y))) Sx :=
      contMDiffOn_chart.comp (hproj_sm.comp_contMDiffOn heT_inv) fun y hy => hy.2.1.2
    have h2 : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) ∞ (fun y => eN (triv.π_N (eT.symm y))) Sx :=
      contMDiffOn_chart.comp (hπ_smooth.comp heT_inv fun y hy => hy.2.2.1) fun y hy => hy.2.2.2
    exact (contMDiffOn_iff_contDiffOn.mp h1).prod (contMDiffOn_iff_contDiffOn.mp h2)
  -- Compute `fderiv ℝ G x₀` and prove it is injective (hence a `ContinuousLinearEquiv`).
  let A : ET →L[ℝ] EB := mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj q₀
  let B : ET →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N q₀
  let L : ET →L[ℝ] EB × ℂ := A.prod B
  have hG_fderiv : HasFDerivAt G L x₀ := by
    have hA_md : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj q₀ :=
      (hproj_sm q₀).mdifferentiableAt (by simp)
    have hB_md : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N q₀ :=
      (hπ_smooth.contMDiffAt (triv.isOpen_W_T.mem_nhds hq₀_W)).mdifferentiableAt (by simp)
    have hA_fd : HasFDerivAt (fun y => eB (P.F.proj (eT.symm y))) A x₀ := by
      have h := hA_md.hasMFDerivAt.2
      simpa [writtenInExtChartAt, extChartAt, hq₀_proj, eB, eT, x₀,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id, hasFDerivWithinAt_univ] using h
    have hB_fd : HasFDerivAt (fun y => eN (triv.π_N (eT.symm y))) B x₀ := by
      have h := hB_md.hasMFDerivAt.2
      simpa [writtenInExtChartAt, extChartAt, hq₀_π, eN, eT, x₀,
        modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
        Set.range_id, hasFDerivWithinAt_univ] using h
    exact hA_fd.prod hB_fd
  have hL_inj : Function.Injective L := by
    intro v₁ v₂ hEq
    suffices ∀ v : ET, L v = 0 → v = 0 by
      have := this (v₁ - v₂) (by rw [map_sub, hEq, sub_self])
      exact sub_eq_zero.mp this
    intro v hv
    have hAv : A v = 0 := congrArg Prod.fst hv
    have hBv : B v = 0 := congrArg Prod.snd hv
    -- `d(centralEmb) z₀` maps `ℂ` injectively into `ker A = vertical q₀` of dimension 2.
    let dc : ℂ →L[ℝ] ET := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (centralEmb setup) z₀
    have hdc_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (centralEmb setup) z₀ :=
      (centralEmb_contMDiff setup z₀).mdifferentiableAt (by simp)
    have hA_md : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, EB) P.F.proj q₀ :=
      (hproj_sm q₀).mdifferentiableAt (by simp)
    have hB_md : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N q₀ :=
      (hπ_smooth.contMDiffAt (triv.isOpen_W_T.mem_nhds hq₀_W)).mdifferentiableAt (by simp)
    have hAdc : ∀ w : ℂ, A (dc w) = 0 := fun w => by
      have hcomp := mfderiv_comp z₀ (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ET)) (I'' := 𝓘(ℝ, EB))
        (f := centralEmb setup) (g := P.F.proj) hA_md hdc_md
      have hconst : P.F.proj ∘ centralEmb setup = fun _ => s := funext (centralEmb_proj setup)
      rw [hconst, mfderiv_const] at hcomp
      have := congrArg (fun f : ℂ →L[ℝ] EB => f w) hcomp.symm
      simpa [A, dc] using this
    have hBdc : ∀ w : ℂ, B (dc w) = w := fun w => by
      have hcomp := mfderiv_comp z₀ (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ET)) (I'' := 𝓘(ℝ, ℂ))
        (f := centralEmb setup) (g := triv.π_N) hB_md hdc_md
      have hid : triv.π_N ∘ centralEmb setup = id := funext (π_N_centralEmb setup triv)
      rw [hid, mfderiv_id] at hcomp
      have := congrArg (fun f : ℂ →L[ℝ] ℂ => f w) hcomp.symm
      simpa [B, dc] using this
    let K : Submodule ℝ ET := LinearMap.ker A.toLinearMap
    let dcK : ℂ →ₗ[ℝ] K :=
      { toFun := fun w => ⟨dc w, hAdc w⟩
        map_add' := fun w₁ w₂ => Subtype.ext (map_add dc w₁ w₂)
        map_smul' := fun r w => Subtype.ext (map_smul dc r w) }
    have hdcK_inj : Function.Injective dcK := fun w₁ w₂ h => by
      have h1 : dc w₁ = dc w₂ := congrArg Subtype.val h
      have h2 := congrArg B h1
      rwa [hBdc w₁, hBdc w₂] at h2
    have hsurjA : Function.Surjective A.toLinearMap := hq₀_sm
    have hrk : Module.finrank ℝ (LinearMap.range A.toLinearMap) +
        Module.finrank ℝ K = Module.finrank ℝ ET :=
      LinearMap.finrank_range_add_finrank_ker A.toLinearMap
    have hrange : LinearMap.range A.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr hsurjA
    rw [hrange, finrank_top] at hrk
    have hfinK : Module.finrank ℝ K = Module.finrank ℝ ℂ := by
      have htot : Module.finrank ℝ ET = Module.finrank ℝ EB + Module.finrank ℝ ℂ := by
        simpa [ET, EB, m, Module.finrank_prod] using finrank_total_eq setup
      omega
    have hdcK_bij : Function.Bijective dcK :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinK.symm).mp hdcK_inj
        |> fun hs => ⟨hdcK_inj, hs⟩
    obtain ⟨w, hw⟩ := hdcK_bij.2 ⟨v, hAv⟩
    have hv_eq : dc w = v := congrArg Subtype.val hw
    have hw0 : w = 0 := by rw [← hBdc w, hv_eq, hBv]
    rw [← hv_eq, hw0, map_zero]
  have hL_bij : Function.Bijective L.toLinearMap :=
    ⟨hL_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_total_eq setup)).mp hL_inj⟩
  let Le : ET ≃L[ℝ] EB × ℂ :=
    (LinearEquiv.ofBijective L.toLinearMap hL_bij).toContinuousLinearEquiv
  have hLe_coe : (Le : ET →L[ℝ] EB × ℂ) = L := by ext v <;> rfl
  have hG_strict : HasStrictFDerivAt G (Le : ET →L[ℝ] EB × ℂ) x₀ := by
    rw [hLe_coe]
    have hcd_at : ContDiffAt ℝ ∞ G x₀ := hG_cd.contDiffAt (hSx_open.mem_nhds hx₀_Sx)
    have hstrict := hcd_at.hasStrictFDerivAt (by simp)
    rwa [hG_fderiv.fderiv] at hstrict
  obtain ⟨Ψc, hΨc_0, hleft, hright, hΨc_cont⟩ :
      ∃ Ψc : EB × ℂ → ET,
        Ψc (y₀, w₀) = x₀ ∧
        (∀ᶠ x in 𝓝 x₀, Ψc (G x) = x) ∧
        (∀ᶠ p in 𝓝 (y₀, w₀), G (Ψc p) = p) ∧
        ContinuousAt Ψc (y₀, w₀) := by
    refine ⟨hG_strict.localInverse G Le x₀, ?_, hG_strict.eventually_left_inverse, ?_, ?_⟩
    · rw [← hG_x₀]; exact hG_strict.localInverse_apply_image
    · rw [← hG_x₀]; exact hG_strict.eventually_right_inverse
    · have hcd_inv : ContDiffAt ℝ ∞ (hG_strict.localInverse G Le x₀) (G x₀) :=
        (hG_cd.contDiffAt (hSx_open.mem_nhds hx₀_Sx)).to_localInverse hG_strict.hasFDerivAt (by simp)
      rw [hG_x₀] at hcd_inv
      exact hcd_inv.continuousAt
  -- Open neighborhood of `x₀` inside `Sx` where `fderiv ℝ G` stays invertible (`ContinuousLinearEquiv`).
  let Uf : Set ET := Sx ∩ {y | Function.Bijective (fderiv ℝ G y)}
  have hUf_nhds : Uf ∈ 𝓝 x₀ := by
    have hcont_fd : ContinuousAt (fderiv ℝ G) x₀ :=
      (hG_cd.fderiv_of_isOpen hSx_open (m := 0) (by norm_num)).continuousOn.continuousAt
        (hSx_open.mem_nhds hx₀_Sx)
    have hinv_open : IsOpen {T : ET →L[ℝ] EB × ℂ | ∃ e : ET ≃L[ℝ] EB × ℂ, (e : ET →L[ℝ] EB × ℂ) = T} :=
      ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ET) (F := EB × ℂ)
    have hmem_inv : fderiv ℝ G x₀ ∈ {T : ET →L[ℝ] EB × ℂ | ∃ e : ET ≃L[ℝ] EB × ℂ, (e : ET →L[ℝ] EB × ℂ) = T} :=
      ⟨Le, by rw [hLe_coe, hG_fderiv.fderiv]⟩
    filter_upwards [hSx_open.mem_nhds hx₀_Sx, hcont_fd.preimage_mem_nhds (hinv_open.mem_nhds hmem_inv)]
      with y hy ⟨e, he⟩
    exact ⟨hy, by change Function.Bijective (fderiv ℝ G y); rw [← he]; exact e.bijective⟩
  -- Shrink to an open ball `Bx ⊆ Sx` on which `Ψc (G y) = y` and `fderiv G` is bijective,
  -- and open product `B_y × B_w` where `G (Ψc p) = p` and `Ψc p ∈ Bx`.
  obtain ⟨rX, hrX, hBx⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hleft hUf_nhds)
  have hQ_nhds : {p | G (Ψc p) = p} ∩ Ψc ⁻¹' ball x₀ rX ∩
      (eB.target ×ˢ eN.target) ∈ 𝓝 (y₀, w₀) :=
    Filter.inter_mem
      (Filter.inter_mem hright
        (hΨc_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hΨc_0]; exact mem_ball_self hrX))))
      ((eB.open_target.prod eN.open_target).mem_nhds ⟨mem_chart_target EB s, mem_chart_target ℂ z₀⟩)
  obtain ⟨rQ, hrQ, hBQ⟩ := Metric.mem_nhds_iff.mp hQ_nhds
  let By : Set EB := ball y₀ rQ
  let Bw : Set ℂ := ball w₀ rQ
  have hprodQ : By ×ˢ Bw ⊆ ball (y₀, w₀) rQ := fun ⟨y, w⟩ ⟨hy, hw⟩ => by
    rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hy hw
  have hΨc_cd : ContDiffOn ℝ ∞ Ψc (By ×ˢ Bw) := by
    intro p hp
    have hpQ := hBQ (hprodQ hp)
    set y : ET := Ψc p with hy_def
    have hGp : G y = p := hpQ.1.1
    have hyB : y ∈ ball x₀ rX := hpQ.1.2
    have hyU : y ∈ Uf := (hBx hyB).2
    have hG_at : ContDiffAt ℝ ∞ G y := hG_cd.contDiffAt (hSx_open.mem_nhds hyU.1)
    let ep : ET ≃L[ℝ] EB × ℂ :=
      (LinearEquiv.ofBijective (fderiv ℝ G y).toLinearMap hyU.2).toContinuousLinearEquiv
    have hep_coe : (ep : ET →L[ℝ] EB × ℂ) = fderiv ℝ G y := by ext v <;> rfl
    have hGp_strict : HasStrictFDerivAt G (ep : ET →L[ℝ] EB × ℂ) y := by
      rw [hep_coe]
      exact hG_at.hasStrictFDerivAt (by simp)
    have hloc_cd : ContDiffAt ℝ ∞ (hGp_strict.localInverse G ep y) p := by
      have h := hG_at.to_localInverse hGp_strict.hasFDerivAt (by simp)
      rwa [hGp] at h
    have hinv_cont : ContinuousAt (hGp_strict.localInverse G ep y) p := hloc_cd.continuousAt
    have hinv_at : hGp_strict.localInverse G ep y p = y := by
      have h := hGp_strict.localInverse_apply_image
      rwa [hGp] at h
    have hinv_right : ∀ᶠ q in 𝓝 p, G (hGp_strict.localInverse G ep y q) = q := by
      have h := hGp_strict.eventually_right_inverse
      rwa [hGp] at h
    have hev_eq : Ψc =ᶠ[𝓝 p] hGp_strict.localInverse G ep y := by
      filter_upwards [hinv_right,
        hinv_cont.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hinv_at]; exact hyB))] with q hq1 hq2
      have hleft_q : Ψc (G (hGp_strict.localInverse G ep y q)) =
          hGp_strict.localInverse G ep y q := (hBx hq2).1
      rwa [hq1] at hleft_q
    exact (hloc_cd.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  -- Pull back to manifolds `P.B`, `N`, `P.T`.
  let Vb : Set P.B := eB.source ∩ eB ⁻¹' By
  let On : Set setup.a.val.domain.curve.N := eN.source ∩ eN ⁻¹' Bw
  let Uq : Set P.T := (eT.source ∩ eT ⁻¹' ball x₀ rX) ∩ (P.F.proj ⁻¹' Vb) ∩ (triv.W_T ∩ triv.π_N ⁻¹' On)
  let ψloc : P.B × setup.a.val.domain.curve.N → P.T := fun p => eT.symm (Ψc (eB p.1, eN p.2))
  have hVb_open : IsOpen Vb := eB.continuousOn_toFun.isOpen_inter_preimage eB.open_source isOpen_ball
  have hOn_open : IsOpen On := eN.continuousOn_toFun.isOpen_inter_preimage eN.open_source isOpen_ball
  have hUq_open : IsOpen Uq :=
    ((eT.continuousOn_toFun.isOpen_inter_preimage eT.open_source isOpen_ball).inter
      (hVb_open.preimage P.F.proj_continuous)).inter
      (hπ_smooth.continuousOn.isOpen_inter_preimage triv.isOpen_W_T hOn_open)
  have hs_Vb : s ∈ Vb := ⟨mem_chart_source EB s, mem_ball_self hrQ⟩
  have hz₀_On : z₀ ∈ On := ⟨mem_chart_source ℂ z₀, mem_ball_self hrQ⟩
  have hq₀_Uq : q₀ ∈ Uq :=
    ⟨⟨⟨mem_chart_source ET q₀, mem_ball_self hrX⟩, by rwa [mem_preimage, hq₀_proj]⟩,
      ⟨hq₀_W, by rwa [mem_preimage, hq₀_π]⟩⟩
  have hBx_sx : ∀ y ∈ ball x₀ rX, y ∈ Sx := fun y hy => (hBx hy).2.1
  have hBQ_bx : ∀ q ∈ By ×ˢ Bw, Ψc q ∈ ball x₀ rX := fun q hq => (hBQ (hprodQ hq)).1.2
  have hψloc_sm : ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ET) ∞ ψloc (Vb ×ˢ On) := by
    have h1 : ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ET) ∞
        (fun p : P.B × setup.a.val.domain.curve.N => Ψc (eB p.1, eN p.2)) (Vb ×ˢ On) :=
      contMDiffOn_comp_prod hΨc_cd
        (contMDiffOn_chart.comp contMDiffOn_fst fun p hp => hp.1.1)
        (contMDiffOn_chart.comp contMDiffOn_snd fun p hp => hp.2.1)
        (fun p hp => ⟨hp.1.2, hp.2.2⟩)
    have heT_inv : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, ET) ∞ eT.symm eT.target :=
      contMDiffOn_chart_symm (I := 𝓘(ℝ, ET)) (x := q₀)
    have hmaps : MapsTo (fun p : P.B × setup.a.val.domain.curve.N => Ψc (eB p.1, eN p.2))
        (Vb ×ˢ On) eT.target := by
      rintro ⟨b, z⟩ ⟨hb, hz⟩
      exact (hBx_sx (Ψc (eB b, eN z)) (hBQ_bx (eB b, eN z) ⟨hb.2, hz.2⟩)).1
    exact heT_inv.comp h1 hmaps
  refine ⟨Uq, Vb, On, ψloc, hUq_open, hq₀_Uq, fun q hq => hq.2.1, hVb_open, hs_Vb,
    hOn_open, hz₀_On, hψloc_sm, ?_, ?_⟩
  · intro q hq
    refine ⟨hq.1.2, hq.2.2, ?_⟩
    have hG_eq : (eB (P.F.proj q), eN (triv.π_N q)) = G (eT q) := by
      simp only [G, eT.left_inv hq.1.1.1]
    show eT.symm (Ψc (eB (P.F.proj q), eN (triv.π_N q))) = q
    rw [hG_eq, (hBx hq.1.1.2).1, eT.left_inv hq.1.1.1]
  · rintro ⟨b, z⟩ ⟨hb, hz⟩
    have hpQ := hBQ (hprodQ (show (eB b, eN z) ∈ By ×ˢ Bw from ⟨hb.2, hz.2⟩))
    have hΨ_bx : Ψc (eB b, eN z) ∈ ball x₀ rX := hpQ.1.2
    have hΨ_Sx : Ψc (eB b, eN z) ∈ Sx := (hBx hΨ_bx).2.1
    have hGp : G (Ψc (eB b, eN z)) = (eB b, eN z) := hpQ.1.1
    have hproj_eq : P.F.proj (ψloc (b, z)) = b := by
      have h1 : eB (P.F.proj (ψloc (b, z))) = eB b := congrArg Prod.fst hGp
      exact eB.injOn hΨ_Sx.2.1.2 hb.1 h1
    have hπ_eq : triv.π_N (ψloc (b, z)) = z := by
      have h2 : eN (triv.π_N (ψloc (b, z))) = eN z := congrArg Prod.snd hGp
      exact eN.injOn hΨ_Sx.2.2.2 hz.1 h2
    refine ⟨⟨⟨⟨eT.map_target hΨ_Sx.1, ?_⟩, by rwa [mem_preimage, hproj_eq]⟩,
      ⟨hΨ_Sx.2.2.1, by rwa [mem_preimage, hπ_eq]⟩⟩, hproj_eq, hπ_eq⟩
    show eT (eT.symm (Ψc (eB b, eN z))) ∈ ball x₀ rX
    rwa [eT.right_inv hΨ_Sx.1]

/-- Construct the global `FibreDiffeo setup triv` from `hπ_smooth`. -/
theorem buildFibreDiffeo
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T) :
    Nonempty (FibreDiffeo setup triv) := by
  classical
  let m := n + setup.S.stab.ℓ
  let EB := BaseModel g m
  let ET := TotalModel g m
  let P := setup.S.P
  let s := setup.S.s
  haveI : CompactSpace setup.a.val.domain.curve.N := setup.a.val.domain.curve.surface.compact
  haveI : T2Space P.T := P.geom.total_hausdorff
  haveI : T2Space setup.a.val.domain.curve.N := setup.a.val.domain.curve.surface.hausdorff
  have hloc := fun z : setup.a.val.domain.curve.N => local_smooth_inverse setup triv hπ_smooth z
  choose Uq Vb On ψloc hUq_open hq₀_Uq hUq_W hVb_open hs_Vb hOn_open hz₀_On
    hψ_sm hleft hright using hloc
  obtain ⟨finN, hcovN⟩ := isCompact_univ.elim_finite_subcover On hOn_open
    (fun z _ => mem_iUnion.mpr ⟨z, hz₀_On z⟩)
  -- Open neighborhood of the central fibre covered by `⋃ z ∈ finN, Uq z` and inside `smoothLocus ∩ W_T`.
  let Ω_cov : Set P.T :=
    (⋃ z ∈ finN, Uq z) ∩ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) ∩ triv.W_T
  have hΩ_open : IsOpen Ω_cov :=
    ((isOpen_biUnion fun z _ => hUq_open z).inter P.geom.open_smooth).inter triv.isOpen_W_T
  have hF_sub : P.F.fibre s ⊆ Ω_cov := by
    intro q hq
    obtain ⟨z₀, rfl⟩ := centralEmb_surj_fibre setup hq
    obtain ⟨z, hz_mem, hz₀_Onz⟩ := mem_iUnion₂.mp (hcovN (mem_univ z₀))
    have hq_in : centralEmb setup z₀ ∈ Uq z := by
      have h1 := (hright z (s, z₀) ⟨hs_Vb z, hz₀_Onz⟩)
      have h2 : ψloc z (s, z₀) = centralEmb setup z₀ := by
        obtain ⟨z', hz'⟩ := centralEmb_surj_fibre setup h1.2.1
        have hzz : z' = z₀ := by rw [← π_N_centralEmb setup triv z', hz', h1.2.2]
        rw [← hz', hzz]
      rw [← h2]; exact h1.1
    exact ⟨⟨mem_iUnion₂.mpr ⟨z, hz_mem, hq_in⟩,
      central_fibre_smooth setup (centralEmb_proj setup z₀)⟩,
      centralEmb_mem_W_T setup triv z₀⟩
  obtain ⟨V₁, hV₁_open, hs_V₁, hV₁_sub⟩ := proper_fibre_nhds P s Ω_cov hΩ_open hF_sub
  -- Ensure `(P.F.proj, triv.π_N)` is globally injective on `proj⁻¹(V₂)` via compactness of `C_s × C_s`.
  let diagOpen : Set (P.T × P.T) :=
    (⋃ z ∈ finN, Uq z ×ˢ Uq z) ∪
      ((triv.W_T ×ˢ triv.W_T) ∩ {p : P.T × P.T | triv.π_N p.1 ≠ triv.π_N p.2})
  have hdiag_open : IsOpen diagOpen := by
    refine (isOpen_biUnion fun z _ => (hUq_open z).prod (hUq_open z)).union ?_
    have hcont : ContinuousOn (fun p : P.T × P.T => (triv.π_N p.1, triv.π_N p.2))
        (triv.W_T ×ˢ triv.W_T) :=
      (hπ_smooth.continuousOn.comp continuousOn_fst fun _ h => h.1).prod
        (hπ_smooth.continuousOn.comp continuousOn_snd fun _ h => h.2)
    exact hcont.isOpen_inter_preimage (triv.isOpen_W_T.prod triv.isOpen_W_T)
      isClosed_diagonal.isOpen_compl
  have hCs_comp : IsCompact (P.F.fibre s) := P.proper {s} isCompact_singleton
  have hCs_prod : P.F.fibre s ×ˢ P.F.fibre s ⊆ diagOpen := by
    rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
    obtain ⟨z₁, rfl⟩ := centralEmb_surj_fibre setup hq₁
    obtain ⟨z₂, rfl⟩ := centralEmb_surj_fibre setup hq₂
    by_cases h12 : z₁ = z₂
    · subst h12
      obtain ⟨z, hz_mem, hqz⟩ := mem_iUnion₂.mp (hF_sub (centralEmb_proj setup z₁)).1.1
      exact Or.inl (mem_iUnion₂.mpr ⟨z, hz_mem, ⟨hqz, hqz⟩⟩)
    · refine Or.inr ⟨⟨centralEmb_mem_W_T setup triv z₁, centralEmb_mem_W_T setup triv z₂⟩, ?_⟩
      show triv.π_N (centralEmb setup z₁) ≠ triv.π_N (centralEmb setup z₂)
      rwa [π_N_centralEmb, π_N_centralEmb]
  obtain ⟨W₁, W₂, hW₁_open, hW₂_open, hCs₁, hCs₂, hWprod⟩ :=
    generalized_tube_lemma hCs_comp hCs_comp hdiag_open hCs_prod
  obtain ⟨V₂, hV₂_open, hs_V₂, hV₂_sub⟩ :=
    proper_fibre_nhds P s (W₁ ∩ W₂) (hW₁_open.inter hW₂_open) (fun q hq => ⟨hCs₁ hq, hCs₂ hq⟩)
  let V_B : Set P.B := V₁ ∩ V₂ ∩ ⋂ z ∈ finN, Vb z
  have hV_B_open : IsOpen V_B :=
    (hV₁_open.inter hV₂_open).inter (isOpen_biInter_finset fun z _ => hVb_open z)
  have hs_VB : s ∈ V_B := ⟨⟨hs_V₁, hs_V₂⟩, mem_iInter₂.mpr fun z _ => hs_Vb z⟩
  have hfibre_inj : ∀ b ∈ V_B, ∀ q₁ q₂ : P.T,
      P.F.proj q₁ = b → P.F.proj q₂ = b → triv.π_N q₁ = triv.π_N q₂ → q₁ = q₂ := by
    intro b hb q₁ q₂ h1 h2 hπeq
    have hq₁W : q₁ ∈ W₁ := (hV₂_sub (show P.F.proj q₁ ∈ V₂ by rw [h1]; exact hb.1.2)).1
    have hq₂W : q₂ ∈ W₂ := (hV₂_sub (show P.F.proj q₂ ∈ V₂ by rw [h2]; exact hb.1.2)).2
    rcases hWprod (show (q₁, q₂) ∈ W₁ ×ˢ W₂ from ⟨hq₁W, hq₂W⟩) with hsame | ⟨_, hne⟩
    · obtain ⟨z, _, hq₁U, hq₂U⟩ := mem_iUnion₂.mp hsame
      have hl1 := (hleft z q₁ hq₁U).2.2
      have hl2 := (hleft z q₂ hq₂U).2.2
      rw [← hl1, ← hl2, h1, h2, hπeq]
    · exact absurd hπeq hne
  -- Glue the local inverses `ψloc z` on `V_B ×ˢ Set.univ`.
  let pick (z : setup.a.val.domain.curve.N) : setup.a.val.domain.curve.N :=
    Classical.choose (mem_iUnion₂.mp (hcovN (mem_univ z)))
  have hpick_mem (z : setup.a.val.domain.curve.N) : pick z ∈ finN :=
    (Classical.choose_spec (mem_iUnion₂.mp (hcovN (mem_univ z)))).1
  have hpick_On (z : setup.a.val.domain.curve.N) : z ∈ On (pick z) :=
    (Classical.choose_spec (mem_iUnion₂.mp (hcovN (mem_univ z)))).2
  let ψ : P.B → setup.a.val.domain.curve.N → P.T := fun b z => ψloc (pick z) (b, z)
  have hψ_agree : ∀ z₀ ∈ finN, ∀ b ∈ V_B, ∀ z ∈ On z₀, ψ b z = ψloc z₀ (b, z) := by
    intro z₀ hz₀ b hb z hz
    have h1 := hright (pick z) (b, z) ⟨mem_iInter₂.mp hb.2 (pick z) (hpick_mem z), hpick_On z⟩
    have h2 := hright z₀ (b, z) ⟨mem_iInter₂.mp hb.2 z₀ hz₀, hz⟩
    exact hfibre_inj b hb _ _ h1.2.1 h2.2.1 (h1.2.2.trans h2.2.2.symm)
  have hproj_ψ : ∀ b ∈ V_B, ∀ z, P.F.proj (ψ b z) = b := fun b hb z =>
    (hright (pick z) (b, z) ⟨mem_iInter₂.mp hb.2 (pick z) (hpick_mem z), hpick_On z⟩).2.1
  have hπ_N_ψ : ∀ b ∈ V_B, ∀ z, triv.π_N (ψ b z) = z := fun b hb z =>
    (hright (pick z) (b, z) ⟨mem_iInter₂.mp hb.2 (pick z) (hpick_mem z), hpick_On z⟩).2.2
  have hψ_sm : ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ET) ∞
      (fun p : P.B × setup.a.val.domain.curve.N => ψ p.1 p.2) (V_B ×ˢ Set.univ) := by
    rintro ⟨b, z⟩ ⟨hb, _⟩
    let z₀ := pick z
    have hsub : V_B ×ˢ On z₀ ⊆ Vb z₀ ×ˢ On z₀ :=
      prod_mono (fun b' hb' => mem_iInter₂.mp hb'.2 z₀ (hpick_mem z)) Subset.rfl
    have heq : EqOn (fun p : P.B × setup.a.val.domain.curve.N => ψ p.1 p.2)
        (ψloc z₀) (V_B ×ˢ On z₀) := fun p hp => hψ_agree z₀ (hpick_mem z) p.1 hp.1 p.2 hp.2
    have hcd := ((hψ_sm z₀).mono hsub).congr heq
    exact (hcd.contMDiffAt ((hV_B_open.prod (hOn_open z₀)).mem_nhds ⟨hb, hpick_On z⟩)).contMDiffWithinAt
  -- Base chart preimage `Ω₀ ⊆ triv.Ω_B` mapping into `V_B`.
  let Ω₀ : Set EB := triv.Ω_B ∩ triv.b₀ ⁻¹' V_B
  have hΩ₀_open : IsOpen Ω₀ :=
    triv.contMDiffOn_b₀.continuousOn.isOpen_inter_preimage triv.isOpen_Ω_B hV_B_open
  have h0_Ω₀ : (0 : EB) ∈ Ω₀ := ⟨triv.zero_mem_Ω_B, by rwa [mem_preimage, triv.b₀_zero]⟩
  refine ⟨{
    V_B := V_B
    isOpen_V_B := hV_B_open
    s_mem_V_B := hs_VB
    Ω₀ := Ω₀
    isOpen_Ω₀ := hΩ₀_open
    zero_mem_Ω₀ := h0_Ω₀
    Ω₀_sub := inter_subset_left
    b₀_maps := fun _ ht => ht.2
    fibre_smooth := fun b hb q hq => by
      have hmem := hV₁_sub (show P.F.proj q ∈ V₁ by rw [hq]; exact hb.1.1)
      exact ⟨hmem.1.2, hmem.2⟩
    ψ := ψ
    ψ_smooth := hψ_sm
    proj_ψ := hproj_ψ
    π_N_ψ := hπ_N_ψ
    ψ_π_N := fun b hb q hq =>
      hfibre_inj b hb _ _ (hproj_ψ b hb (triv.π_N q)) hq (hπ_N_ψ b hb (triv.π_N q))
    ψ_central := fun z =>
      hfibre_inj s hs_VB _ _ (hproj_ψ s hs_VB z) (centralEmb_proj setup z)
        ((hπ_N_ψ s hs_VB z).trans (π_N_centralEmb setup triv z).symm)
  }⟩

end PullbackDiffeo

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
end
