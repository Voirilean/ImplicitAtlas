import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.PertRoot
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.PertComp
import ImplicitAtlas.Impl.Full.GW.LiftUniqueness.Main

/-!
# Unified moving-lift realizer for both ordinary charts and gluing rays

Given a high-regularity chart `b₁ : Chart M₁` and a thickening index `j : ↥I.B`, constructs a
**single** linear map `L : (∀ c, TangentSpace 𝓘(ℝ, I.V) (a.val.u c)) → M₁.U` such that:
1. For any ordinary model `M`, chart `f : Chart M`, and direction `v : M.U`, there is a `C¹` path
   `w : ℝ → M₁.U` with `w 0 = 0`, `HasDerivAt w (L (M.ξ v)) 0`, and
   `∀ᶠ t in 𝓝 0, f.φ (t • v) j = b₁.φ (w t) j`.
2. For any gluing-ray direction `ξ' : (w.f p).X` (with `ξ + t • ξ' ∈ w.dom p` near `0`), there is
   a `C¹` path `w_path : ℝ → M₁.U` with `w_path 0 = 0`,
   `HasDerivAt w_path (L (velDir ξ ξ' e)) 0`, and
   `∀ᶠ t in 𝓝 0, glueLift ξ ξ' e t j = b₁.φ (w_path t) j`.
-/

noncomputable section

set_option maxHeartbeats 1500000

open scoped Manifold ContDiff ENNReal Topology BigOperators
open Filter Set Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasFamily ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Up

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization

section PertRealize

private lemma continuousAt_pair {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [TopologicalSpace γ] {f : α → β} {g : α → γ} {x : α}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun a => (f a, g a)) x := by
  rw [ContinuousAt, nhds_prod_eq]
  exact Filter.tendsto_inf.mpr ⟨Filter.tendsto_comap_iff.mpr hf, Filter.tendsto_comap_iff.mpr hg⟩

variable {I : Context} {g : G I} {w : W g} {p : g.D.P}
  {a : StableThickened I.J I.β (FinFam I.data I.B)}

private def dropAuxIsoOfRemark {g₀ n₀ ℓ₀ r₀ : ℕ}
    {B : MarkedCurve g₀ (n₀ + ℓ₀)} {y : Fin r₀ → B.curve.C}
    {h : legalMarks B.curve.ν (newLabels (n := n₀) (ℓ := ℓ₀) B y)}
    {C : MarkedCurve g₀ (n₀ + r₀)}
    (e : MarkedCurve.Iso (remarkCurve (n := n₀) (ℓ := ℓ₀) B y h) C) :
    MarkedCurve.Iso (dropAux (n := n₀) (r := ℓ₀) B) (dropAux (n := n₀) (r := r₀) C) where
  lift := e.lift
  hom := e.hom
  hom_ν := e.hom_ν
  hom_mark i := by
    have h1 : (dropAux (n := n₀) (r := ℓ₀) B).mark i =
        (remarkCurve (n := n₀) (ℓ := ℓ₀) B y h).mark (finSumFinEquiv (Sum.inl i : Fin n₀ ⊕ Fin r₀)) :=
      (remarkCurve_old (n := n₀) (ℓ := ℓ₀) B y h i).symm
    have h2 : finSumFinEquiv (Sum.inl i : Fin n₀ ⊕ Fin r₀) = Fin.castAdd r₀ i :=
      finSumFinEquiv_apply_left i
    rw [h1, h2]
    exact e.hom_mark (Fin.castAdd r₀ i)

private def dropAuxIsoReindex {g₀ n₀ r₀ : ℕ} (C : MarkedCurve g₀ (n₀ + r₀))
    (σ : Equiv.Perm (Fin r₀)) :
    MarkedCurve.Iso (dropAux (n := n₀) (r := r₀) (reindex (n := n₀) C σ))
      (dropAux (n := n₀) (r := r₀) C) where
  lift := (MarkedCurve.Iso.refl (dropAux (n := n₀) (r := r₀) C)).lift
  hom := Equiv.refl _
  hom_ν _ := rfl
  hom_mark i := by
    change (reindex (n := n₀) C σ).mark (Fin.castAdd r₀ i) = C.mark (Fin.castAdd r₀ i)
    simp [reindex, auxIndex, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_apply_left, Fin.castAdd_lt]

/-- Realize both ordinary-chart lifts `f.φ (t • v) j` and gluing-ray lifts `glueLift ξ ξ' e t j`
along the same high-regularity chart `b₁ : Chart M₁` with the same derivative map `L`. -/
theorem exists_lift_realizer_both (hg : g.Good) (hp : p ∈ g.D.Ω) (hw_sp : w.SpacesAt p)
    (hw_eq : w.EquationAt p) {ξ : (w.f p).X} (hdom : ξ ∈ w.dom p)
    (e : MarkedCurve.Iso a.val.domain
      (dropAux (n := I.n) (r := g.D.S.stab.ℓ) (g.D.S.P.obj (g.D.base p)).val))
    (hmap : ∀ c, (w.tuple p ξ).map (g.D.S.P.realise (g.D.base p) (e.hom c)) = a.val.u c)
    (hdom_lift : ∀ i, (g.D.base p, fun r => (w.pts p ξ (g.D.S.index ⟨i, r⟩)).val) ∈ (g.D.S.lift i).domain)
    (hφ_same : ∀ i c, g.D.S.lifting (fun k => (w.pts p ξ k).val) i
      (g.D.S.P.realise (g.D.base p) (e.hom c)).val = a.val.φ i c)
    {k₁ : ℕ} (M₁ : Model a.val k₁ 2) (b₁ : Chart M₁) (j : ↥I.B) :
    letI := I.J.ac.manifold
    ∃ (L : (∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, I.V) (a.val.u c)) → M₁.U),
      (∀ {k : ℕ} {p' : ℝ} (M : Model a.val k p') (f : Chart M) (v : M.U),
        ∃ w_path : ℝ → M₁.U,
          w_path 0 = 0 ∧
          HasDerivAt w_path (L (M.ξ v)) 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • v) j = b₁.φ (w_path t) j) ∧
      (∀ (ξ' : (w.f p).X), (∀ᶠ t : ℝ in 𝓝 0, ξ + t • ξ' ∈ w.dom p) →
        ∃ w_path : ℝ → M₁.U,
          w_path 0 = 0 ∧
          HasDerivAt w_path (L (velDir (g := g) (w := w) (p := p) ξ ξ' e)) 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ), glueLift (g := g) (w := w) (p := p) ξ ξ' e t j = b₁.φ (w_path t) j) := by
  classical
  letI := I.J.ac.manifold
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ a.val.domain.curve.N := a.val.domain.curve.surface.smooth
  haveI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  haveI : T2Space a.val.domain.curve.N := a.val.domain.curve.surface.hausdorff
  set d := FinFam I.data I.B j
  have hmid0 : movingIdentification d a.val.domain a.val.u (a.val.φ j) := by
    have h := (b₁.extendsMap.2 j).2 0 b₁.zero_mem
    rwa [vary_zero b₁.toCoordinates, b₁.extendsMap.1] at h
  obtain ⟨m₀, iso₀, _, hcar₀⟩ := hmid0.2.2
  let pts0 : Fin d.r → a.val.domain.curve.C := fun s =>
    iso₀.hom.symm ((d.family.obj m₀).val.mark (Fin.natAdd I.n s))
  have hpts0_inj : Function.Injective pts0 := by
    intro s₁ s₂ hs
    have h1 := iso₀.hom.symm.injective hs
    have h2 := congrArg Fin.val ((d.family.obj m₀).val.legal.1 h1)
    simp only [Fin.coe_natAdd] at h2; exact Fin.ext (by omega)
  have hpts0_mem : ∀ s, a.val.u (pts0 s) ∈ d.D.carrier := fun s =>
    (hcar₀ (pts0 s)).mpr ⟨s, iso₀.hom.apply_symm_apply _⟩
  have hpts0_nbdry : ∀ s, a.val.u (pts0 s) ∉ d.D.bdry := fun s h => by
    have : pts0 s ∈ a.val.u ⁻¹' d.D.bdry := h
    rw [hmid0.1] at this; exact this
  have hpts0_nspec : ∀ s, pts0 s ∉ specialPoints a.val.domain := fun s => (hmid0.2.1 (pts0 s) (hpts0_mem s)).1
  have hpts0_trans : ∀ s, Function.Surjective (normalDerivative d.D a.val.domain a.val.u (pts0 s)) :=
    fun s => (hmid0.2.1 (pts0 s) (hpts0_mem s)).2
  -- Choose codim-2 data `D s` at each `pts0 s`.
  have hD_ex : ∀ s : Fin d.r, Nonempty (CodimTwoPointData M₁.H d (pts0 s)) := fun s =>
    exists_codimTwo_equiv M₁.H d (pts0 s) (hpts0_mem s) (hpts0_nbdry s) (hpts0_trans s)
  let D : ∀ s : Fin d.r, CodimTwoPointData M₁.H d (pts0 s) := fun s => Classical.choice (hD_ex s)
  let z : Fin d.r → a.val.domain.curve.N := fun s => branchAt a.val.domain (pts0 s)
  have hνz : ∀ s, a.val.domain.curve.ν (z s) = pts0 s := fun s => branchAt_spec a.val.domain (pts0 s)
  have hz_inj : Function.Injective z := fun s₁ s₂ h => hpts0_inj (by rw [← hνz s₁, ← hνz s₂, h])
  have hz_nbp : ∀ s, z s ∉ a.val.domain.curve.branchPoints := by
    intro s ⟨w', hne, heq⟩
    exact hpts0_nspec s (Or.inl ⟨z s, w', hne, hνz s, heq.symm.trans (hνz s)⟩)
  -- Pairwise disjoint open neighbourhoods `W_N s ⊆ branchPointsᶜ ∩ (M₁.H.coord (D s).i₀).source`.
  have hsep : ∀ s₁ s₂ : Fin d.r, s₁ ≠ s₂ →
      ∃ U V : Set a.val.domain.curve.N, IsOpen U ∧ IsOpen V ∧ z s₁ ∈ U ∧ z s₂ ∈ V ∧ Disjoint U V :=
    fun s₁ s₂ hne => t2_separation (hz_inj.ne hne)
  let W_N : Fin d.r → Set a.val.domain.curve.N := fun s =>
    a.val.domain.curve.branchPointsᶜ ∩ (M₁.H.coord (D s).i₀).source ∩
      (⋂ (s' : Fin d.r) (h : s ≠ s'), (hsep s s' h).choose) ∩
      (⋂ (s' : Fin d.r) (h : s' ≠ s), (hsep s' s h).choose_spec.choose)
  have hbp_closed : IsClosed a.val.domain.curve.branchPoints :=
    (branchPoints_finite a.val.domain.curve).isClosed
  have hW_open : ∀ s, IsOpen (W_N s) := fun s =>
    ((hbp_closed.isOpen_compl.inter (M₁.H.coord (D s).i₀).open_source).inter
      (isOpen_iInter_of_finite fun s' => isOpen_iInter_of_finite fun h =>
        (hsep s s' h).choose_spec.choose_spec.1)).inter
      (isOpen_iInter_of_finite fun s' => isOpen_iInter_of_finite fun h =>
        (hsep s' s h).choose_spec.choose_spec.2.1)
  have hz_W : ∀ s, z s ∈ W_N s := fun s =>
    ⟨⟨⟨hz_nbp s, (D s).hz₀_src⟩,
      Set.mem_iInter.mpr fun s' => Set.mem_iInter.mpr fun h =>
        (hsep s s' h).choose_spec.choose_spec.2.2.1⟩,
      Set.mem_iInter.mpr fun s' => Set.mem_iInter.mpr fun h =>
        (hsep s' s h).choose_spec.choose_spec.2.2.2.1⟩
  have hW_disj : Pairwise (Function.onFun Disjoint fun s => a.val.domain.curve.ν '' W_N s) := by
    intro s₁ s₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    rintro c ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, heq⟩
    have hw_eq : w₁ = w₂ := by
      by_contra hneq; exact hw₁.1.1.1 ⟨w₂, hneq, heq.symm⟩
    subst hw_eq
    have h1 : w₁ ∈ (hsep s₁ s₂ hne).choose := (Set.mem_iInter.mp (Set.mem_iInter.mp hw₁.1.2 s₂) hne)
    have h2 : w₁ ∈ (hsep s₁ s₂ hne).choose_spec.choose := (Set.mem_iInter.mp (Set.mem_iInter.mp hw₂.2 s₁) hne)
    exact Set.disjoint_left.mp (hsep s₁ s₂ hne).choose_spec.choose_spec.2.2.2.2 h1 h2
  -- Build bump sections `bump0 s, bump1 s : M₁.U` supported in `W_N s`.
  have hbasis_vec : ∀ s : Fin d.r, ∀ target : ℝ × ℝ,
      ∃ vec : TangentSpace 𝓘(ℝ, I.V) (a.val.u (pts0 s)),
        (D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)) vec) = target := by
    intro s target
    have hx₀_tgt := (M₁.H.coord (D s).i₀).map_source (D s).hz₀_src
    have hinv_x₀ := (M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src
    have hmd_inv : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₁.H.coord (D s).i₀).symm (M₁.H.coord (D s).i₀ (z s)) :=
      (M₁.H.inv (D s).i₀).mdifferentiableOn (mod_cast le_top) |>.mdifferentiableAt
        ((M₁.H.coord (D s).i₀).open_target.mem_nhds hx₀_tgt)
    have hmd_u : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (a.val.u ∘ a.val.domain.curve.ν) (z s) :=
      a.val.smooth.mdifferentiable (mod_cast le_top) (z s)
    have hmd_c₀ : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)) :=
      (contMDiffOn_of_mem_maximalAtlas (D s).hc₀_atlas).mdifferentiableOn (mod_cast le_top)
        |>.mdifferentiableAt ((D s).c₀.open_source.mem_nhds (D s).hu_src)
    have hmd_π₀ : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) (D s).π₀ ((D s).c₀ (a.val.u (pts0 s))) :=
      (D s).π₀.differentiableAt.mdifferentiableAt
    have hmd_c₀' : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (a.val.domain.curve.ν (z s))) := by
      simpa [hνz s] using hmd_c₀
    have hmd_π₀' : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) (D s).π₀ ((D s).c₀ (a.val.u (a.val.domain.curve.ν (z s)))) := by
      simpa [hνz s] using hmd_π₀
    have hcomp1 := mfderiv_comp (z s) hmd_c₀' hmd_u
    have hcomp2 := mfderiv_comp (z s) hmd_π₀' (hmd_c₀'.comp (z s) hmd_u)
    have hmd_f : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ)
        ((D s).π₀ ∘ ((D s).c₀ ∘ (a.val.u ∘ a.val.domain.curve.ν)))
        ((M₁.H.coord (D s).i₀).symm (M₁.H.coord (D s).i₀ (z s))) := by
      rw [hinv_x₀]; exact hmd_π₀'.comp (z s) (hmd_c₀'.comp (z s) hmd_u)
    have hcomp3 := mfderiv_comp (M₁.H.coord (D s).i₀ (z s)) hmd_f hmd_inv
    have hfeq : (D s).e₀.toContinuousLinearMap =
        ((D s).π₀.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (a.val.u ∘ a.val.domain.curve.ν) (z s)).comp
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₁.H.coord (D s).i₀).symm (M₁.H.coord (D s).i₀ (z s)))) := by
      have hmf : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℝ × ℝ)
          (fun x => (D s).π₀ ((D s).c₀ (a.val.u (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm x)))))
          (M₁.H.coord (D s).i₀ (z s)) = (D s).e₀.toContinuousLinearMap := by
        rw [mfderiv_eq_fderiv]; exact (D s).he₀.fderiv
      rw [← hmf]
      change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℝ × ℝ)
        (((D s).π₀ ∘ ((D s).c₀ ∘ (a.val.u ∘ a.val.domain.curve.ν))) ∘ (M₁.H.coord (D s).i₀).symm)
        (M₁.H.coord (D s).i₀ (z s)) = _
      rw [hcomp3, hinv_x₀]
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ)
          ((D s).π₀ ∘ ((D s).c₀.toPartialEquiv ∘ (a.val.u ∘ a.val.domain.curve.ν))) (z s)).comp _ = _
      rw [hcomp2]
      change ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) (D s).π₀ _).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) ((D s).c₀ ∘ (a.val.u ∘ a.val.domain.curve.ν)) (z s))).comp _ = _
      rw [hcomp1, mfderiv_eq_fderiv, (D s).π₀.fderiv]
      ext w
      dsimp only [Function.comp_apply, ContinuousLinearMap.comp_apply]
      rw [hνz s]
      rfl
    obtain ⟨x, hx⟩ := (D s).e₀.surjective target
    refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (a.val.u ∘ a.val.domain.curve.ν) (z s)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (M₁.H.coord (D s).i₀).symm (M₁.H.coord (D s).i₀ (z s)) x), ?_⟩
    have hpt := congrArg (fun L => L x) hfeq.symm
    simpa [hx] using hpt
  have hbump0 : ∀ s : Fin d.r, ∃ v : M₁.U,
      (D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)) (M₁.ξ v (pts0 s))) = (1, 0) ∧
      ∀ c, c ∉ a.val.domain.curve.ν '' W_N s → M₁.ξ v c = 0 := fun s => by
    obtain ⟨vec, hvec⟩ := hbasis_vec s (1, 0)
    obtain ⟨v, hv1, hv2⟩ := exists_bump_section M₁ (pts0 s) (hpts0_nspec s) (W_N s) (hW_open s) (hz_W s) vec
    exact ⟨v, by rw [hv1]; exact hvec, hv2⟩
  have hbump1 : ∀ s : Fin d.r, ∃ v : M₁.U,
      (D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)) (M₁.ξ v (pts0 s))) = (0, 1) ∧
      ∀ c, c ∉ a.val.domain.curve.ν '' W_N s → M₁.ξ v c = 0 := fun s => by
    obtain ⟨vec, hvec⟩ := hbasis_vec s (0, 1)
    obtain ⟨v, hv1, hv2⟩ := exists_bump_section M₁ (pts0 s) (hpts0_nspec s) (W_N s) (hW_open s) (hz_W s) vec
    exact ⟨v, by rw [hv1]; exact hvec, hv2⟩
  let bump0 : Fin d.r → M₁.U := fun s => (hbump0 s).choose
  let bump1 : Fin d.r → M₁.U := fun s => (hbump1 s).choose
  have hcomp_ex : ∀ s : Fin d.r,
      ∃ δ_of : PlaneCoord → ℝ × ℝ,
        δ_of (M₁.H.coord (D s).i₀ (z s)) = (0, 0) ∧
        HasFDerivAt δ_of (-(D s).e₀.toContinuousLinearMap) (M₁.H.coord (D s).i₀ (z s)) ∧
        ∀ᶠ x in 𝓝 (M₁.H.coord (D s).i₀ (z s)),
          vary b₁.toCoordinates ((δ_of x).1 • bump0 s + (δ_of x).2 • bump1 s)
            (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm x)) ∈ d.D.carrier :=
    fun s => exists_local_compensator_stab M₁ b₁ (bump0 s) (bump1 s) (D s) (hpts0_mem s)
      (hbump0 s).choose_spec.1 (hbump1 s).choose_spec.1
  let δ_of : Fin d.r → PlaneCoord → ℝ × ℝ := fun s => (hcomp_ex s).choose
  let W_lin : (Fin d.r → ℝ × ℝ) → M₁.U := fun α =>
    ∑ s : Fin d.r, ((α s).1 • bump0 s + (α s).2 • bump1 s)
  let L : (∀ c : a.val.domain.curve.C, TangentSpace 𝓘(ℝ, I.V) (a.val.u c)) → M₁.U := fun ξ_sec =>
    ∑ s : Fin d.r,
      let val := (D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)) (ξ_sec (pts0 s)))
      val.1 • bump0 s + val.2 • bump1 s
  refine ⟨L, ?_, ?_⟩
  · -- Part 1: Ordinary model ray `(M, f, v)`.
    intro k p' M f v
    have hroot : ∀ s : Fin d.r,
        ∃ x_path : ℝ → PlaneCoord,
          x_path 0 = M₁.H.coord (D s).i₀ (z s) ∧
          HasDerivAt x_path
            (-(D s).e₀.symm ((D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)) (M.ξ v (pts0 s))))) 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ),
            vary f.toCoordinates (t • v) (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path t))) ∈ d.D.carrier :=
      fun s => exists_moving_root M f v (D s) (hpts0_mem s)
    let x_path : Fin d.r → ℝ → PlaneCoord := fun s => (hroot s).choose
    have hx0_all : ∀ s, x_path s 0 = M₁.H.coord (D s).i₀ (z s) := fun s => (hroot s).choose_spec.1
    have hx_deriv_all : ∀ s, HasDerivAt (x_path s)
        (-(D s).e₀.symm ((D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)) (M.ξ v (pts0 s))))) 0 :=
      fun s => (hroot s).choose_spec.2.1
    let w_path : ℝ → M₁.U := fun t => W_lin (fun s => δ_of s (x_path s t))
    have hw0 : w_path 0 = 0 := by
      dsimp only [w_path, W_lin]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hx0_all s]
      have hδ0 : δ_of s (M₁.H.coord (D s).i₀ (z s)) = (0, 0) := (hcomp_ex s).choose_spec.1
      rw [hδ0]; simp
    have hw_deriv : HasDerivAt w_path (L (M.ξ v)) 0 := by
      dsimp only [w_path, W_lin, L]
      refine HasDerivAt.sum fun s _ => ?_
      have hδx : HasDerivAt (fun t => δ_of s (x_path s t))
          ((D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s)) (M.ξ v (pts0 s)))) 0 := by
        have hfd : HasFDerivAt (δ_of s) (-(D s).e₀.toContinuousLinearMap) (x_path s 0) := by
          rw [hx0_all s]; exact (hcomp_ex s).choose_spec.2.1
        simpa [ContinuousLinearMap.neg_apply, map_neg, neg_neg,
          ContinuousLinearEquiv.apply_symm_apply] using hfd.comp_hasDerivAt 0 (hx_deriv_all s)
      exact ((hasFDerivAt_fst.comp_hasDerivAt 0 hδx).smul_const (bump0 s)).add
        ((hasFDerivAt_snd.comp_hasDerivAt 0 hδx).smul_const (bump1 s))
    have hφ_eq : ∀ᶠ t in 𝓝 (0 : ℝ), f.φ (t • v) j = b₁.φ (w_path t) j := by
      by_cases hC : Nonempty a.val.domain.curve.C
      swap
      · exact Eventually.of_forall fun t => funext fun c => absurd ⟨c⟩ hC
      haveI : T2Space d.C := d.family.geom.total_hausdorff
      have ht_f : ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ f.radius :=
        (continuousAt_id.smul continuousAt_const).eventually (f.isOpen.mem_nhds (by simpa using f.zero_mem))
      have ht_b : ∀ᶠ t in 𝓝 (0 : ℝ), w_path t ∈ b₁.radius :=
        hw_deriv.continuousAt.eventually (b₁.isOpen.mem_nhds (hw0.symm ▸ b₁.zero_mem))
      have ht_each : ∀ s : Fin d.r, ∀ᶠ t in 𝓝 (0 : ℝ),
          (M₁.H.coord (D s).i₀).symm (x_path s t) ∈ W_N s ∧
          vary f.toCoordinates (t • v) (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))) ∈ d.D.carrier ∧
          vary b₁.toCoordinates (w_path t) (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))) ∈ d.D.carrier := by
        intro s
        have hx0 := hx0_all s
        have hx_cont : ContinuousAt (x_path s) 0 := (hx_deriv_all s).continuousAt
        have hinv_cont : ContinuousAt (fun t => (M₁.H.coord (D s).i₀).symm (x_path s t)) 0 :=
          ((M₁.H.inv (D s).i₀).continuousOn.continuousAt
            ((M₁.H.coord (D s).i₀).open_target.mem_nhds
              (by rw [hx0]; exact (M₁.H.coord (D s).i₀).map_source (D s).hz₀_src))).comp hx_cont
        have hW_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (M₁.H.coord (D s).i₀).symm (x_path s t) ∈ W_N s :=
          hinv_cont.eventually ((hW_open s).mem_nhds
            (by dsimp only; rw [hx0, (M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src]; exact hz_W s))
        have hD_b := hx_cont.eventually (by rw [hx0]; exact (hcomp_ex s).choose_spec.2.2)
        filter_upwards [hW_ev, (hroot s).choose_spec.2.2, hD_b] with t hWt hDf hDb
        refine ⟨hWt, hDf, ?_⟩
        set c := a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))
        have hξ_eq : M₁.ξ (w_path t) c =
            M₁.ξ ((δ_of s (x_path s t)).1 • bump0 s + (δ_of s (x_path s t)).2 • bump1 s) c := by
          dsimp only [w_path, W_lin]
          rw [map_sum, Finset.sum_apply, Finset.sum_eq_single s]
          · intro s' _ hne
            have hnot : c ∉ a.val.domain.curve.ν '' W_N s' :=
              Set.disjoint_left.mp (hW_disj hne.symm) ⟨_, hWt, rfl⟩
            rw [map_add, map_smul, map_smul]
            change (δ_of s' (x_path s' t)).1 • M₁.ξ (bump0 s') c +
              (δ_of s' (x_path s' t)).2 • M₁.ξ (bump1 s') c = 0
            rw [(hbump0 s').choose_spec.2 c hnot, (hbump1 s').choose_spec.2 c hnot,
              smul_zero, smul_zero, add_zero]
          · intro h; exact (h (Finset.mem_univ s)).elim
        simpa [vary, hξ_eq] using hDb
      have hpre_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
          vary f.toCoordinates (t • v) ⁻¹' d.D.carrier =
          vary b₁.toCoordinates (w_path t) ⁻¹' d.D.carrier := by
        filter_upwards [ht_f, ht_b, Filter.eventually_all.mpr ht_each] with t htf htb hall
        obtain ⟨mf, isof, _, hcarf⟩ := ((f.extendsMap.2 j).2 (t • v) htf).2.2
        obtain ⟨mb, isob, _, hcarb⟩ := ((b₁.extendsMap.2 j).2 (w_path t) htb).2.2
        let ef : ↥(vary f.toCoordinates (t • v) ⁻¹' d.D.carrier) ≃ Fin d.r :=
          (Equiv.ofBijective
            (fun s : Fin d.r => ⟨isof.hom.symm ((d.family.obj mf).val.mark (Fin.natAdd I.n s)),
              (hcarf _).mpr ⟨s, isof.hom.apply_symm_apply _⟩⟩)
            ⟨fun s₁ s₂ h => by
              have h1 := isof.hom.symm.injective (congrArg Subtype.val h)
              have h2 := congrArg Fin.val ((d.family.obj mf).val.legal.1 h1)
              simp only [Fin.coe_natAdd] at h2; exact Fin.ext (by omega),
            fun ⟨c, hc⟩ => by
              obtain ⟨s, hs⟩ := (hcarf c).mp hc
              exact ⟨s, Subtype.ext (by dsimp only; rw [← hs, isof.hom.symm_apply_apply])⟩⟩).symm
        let eb : ↥(vary b₁.toCoordinates (w_path t) ⁻¹' d.D.carrier) ≃ Fin d.r :=
          (Equiv.ofBijective
            (fun s : Fin d.r => ⟨isob.hom.symm ((d.family.obj mb).val.mark (Fin.natAdd I.n s)),
              (hcarb _).mpr ⟨s, isob.hom.apply_symm_apply _⟩⟩)
            ⟨fun s₁ s₂ h => by
              have h1 := isob.hom.symm.injective (congrArg Subtype.val h)
              have h2 := congrArg Fin.val ((d.family.obj mb).val.legal.1 h1)
              simp only [Fin.coe_natAdd] at h2; exact Fin.ext (by omega),
            fun ⟨c, hc⟩ => by
              obtain ⟨s, hs⟩ := (hcarb c).mp hc
              exact ⟨s, Subtype.ext (by dsimp only; rw [← hs, isob.hom.symm_apply_apply])⟩⟩).symm
        let q : Fin d.r → a.val.domain.curve.C := fun s =>
          a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))
        have hq_inj : Function.Injective q := fun s₁ s₂ h => by
          by_contra hne
          exact Set.disjoint_left.mp (hW_disj hne) ⟨_, (hall s₁).1, rfl⟩ ⟨_, (hall s₂).1, h.symm⟩
        exact (set_eq_range_of_equiv_injective ef q hq_inj (fun s => (hall s).2.1)).trans
          (set_eq_range_of_equiv_injective eb q hq_inj (fun s => (hall s).2.2)).symm
      have hkey : ∀ γ : d.family.Γ, γ ≠ 1 →
          ∀ᶠ t in 𝓝 (0 : ℝ), ¬ ∀ c, γ • f.φ (t • v) j c = b₁.φ (w_path t) j c := by
        intro γ hγ; by_contra hfreq
        rw [Filter.not_eventually] at hfreq
        have hfreq' : ∃ᶠ t in 𝓝 (0 : ℝ), ∀ c, γ • f.φ (t • v) j c = b₁.φ (w_path t) j c :=
          hfreq.mono fun _ h => not_not.mp h
        have h0 : ∀ c, γ • a.val.φ j c = a.val.φ j c := fun c => by
          have hcφ : ContinuousAt (fun t : ℝ => f.φ (t • v) j c) 0 := by
            have h1 : ContinuousAt (fun q : a.val.domain.curve.C × M.U => f.φ q.2 j q.1) (c, (0 : ℝ) • v) := by
              simpa using (f.extendsMap.2 j).1.continuousAt (prod_mem_nhds univ_mem (f.isOpen.mem_nhds f.zero_mem))
            have hp : ContinuousAt (fun t : ℝ => (c, t • v)) 0 :=
              continuousAt_pair continuousAt_const (continuousAt_id.smul continuousAt_const)
            exact h1.tendsto.comp hp.tendsto
          have hcψ : ContinuousAt (fun t : ℝ => b₁.φ (w_path t) j c) 0 := by
            have h1 : ContinuousAt (fun q : a.val.domain.curve.C × M₁.U => b₁.φ q.2 j q.1) (c, w_path 0) := by
              simpa [hw0] using (b₁.extendsMap.2 j).1.continuousAt (prod_mem_nhds univ_mem (b₁.isOpen.mem_nhds b₁.zero_mem))
            have hp : ContinuousAt (fun t : ℝ => (c, w_path t)) 0 :=
              continuousAt_pair continuousAt_const hw_deriv.continuousAt
            exact h1.tendsto.comp hp.tendsto
          have hlim := tendsto_nhds_unique_of_frequently_eq
            ((d.family.actC γ).continuous.continuousAt.comp hcφ).tendsto hcψ.tendsto
            (hfreq'.mono fun _ h => h c)
          simpa [zero_smul, hw0, f.extendsMap.1, b₁.extendsMap.1] using hlim
        exact hγ (LiftUniqueness.eq_one_of_smul_lift d a.val.domain a.val.u (a.val.φ j) hmid0 γ h0)
      have hall_γ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ γ : d.family.Γ, γ ≠ 1 →
          ¬ ∀ c, γ • f.φ (t • v) j c = b₁.φ (w_path t) j c := by
        rw [Filter.eventually_all]; intro γ
        by_cases hγ : γ = 1
        · exact Eventually.of_forall fun _ h => absurd hγ h
        · exact (hkey γ hγ).mono fun _ h _ => h
      filter_upwards [hall_γ, ht_f, ht_b, hpre_eq] with t ht htf htb hpre
      have hmid_f := (f.extendsMap.2 j).2 (t • v) htf
      have hmid_b := (b₁.extendsMap.2 j).2 (w_path t) htb
      have hmid_b' := movingIdentification_of_preimage_eq_stab hmid_f hmid_b hpre
      obtain ⟨γ, hγ⟩ := LiftUniqueness.exists_smul_eq d a.val.domain (vary f.toCoordinates (t • v))
        (f.φ (t • v) j) (b₁.φ (w_path t) j) hmid_f hmid_b'
      have h1 : γ = 1 := by by_contra hne; exact ht γ hne hγ
      funext c; have h2 := hγ c; rwa [h1, one_smul] at h2
    exact ⟨w_path, hw0, hw_deriv, hφ_eq⟩
  · -- Part 2: Gluing ray `(g, w, p, ξ, ξ', e)`.
    intro ξ' hdom_ev
    -- Match the `d.r` divisor-intersection points `pts0 s` with `w.pts p ξ (g.D.S.index ⟨j, r⟩)`.
    obtain ⟨hx_reg0, hpts_res0, _⟩ := hw_eq.1 ξ hdom
    let y0_raw : Fin d.r → (g.D.S.P.obj (g.D.base p)).val.curve.C := fun r =>
      (g.D.S.P.realise (g.D.base p)).symm (w.pts p ξ (g.D.S.index ⟨j, r⟩))
    have hlist0 : listPoints g.D.S.P (g.D.base p) y0_raw =
        fun r => (w.pts p ξ (g.D.S.index ⟨j, r⟩)).val := by
      funext r; dsimp only [listPoints, y0_raw]
      rw [(g.D.S.P.realise (g.D.base p)).apply_symm_apply]
    obtain ⟨hleg0, _, _, _, _⟩ := (g.D.S.lift j).classifies (g.D.base p) y0_raw
      (by rw [hlist0]; exact hdom_lift j)
    let y0_c : Fin d.r → a.val.domain.curve.C := fun r => e.hom.symm (y0_raw r)
    have hy0_inj : Function.Injective y0_c := by
      intro r₁ r₂ h
      have h1 := e.hom.symm.injective h
      have h2 := @hleg0.1 (finSumFinEquiv (Sum.inr r₁ : Fin I.n ⊕ Fin d.r))
        (finSumFinEquiv (Sum.inr r₂ : Fin I.n ⊕ Fin d.r))
        (by simpa [newLabels] using h1)
      have h3 := finSumFinEquiv.injective h2
      exact Sum.inr.inj h3
    have hy0_mem : ∀ r, a.val.u (y0_c r) ∈ d.D.carrier := fun r => by
      rw [← hmap (y0_c r)]
      have hreal : g.D.S.P.realise (g.D.base p) (e.hom (y0_c r)) = w.pts p ξ (g.D.S.index ⟨j, r⟩) := by
        dsimp only [y0_c, y0_raw]
        rw [e.hom.apply_symm_apply, (g.D.S.P.realise (g.D.base p)).apply_symm_apply]
      rw [hreal]
      have hint := (hpts_res0 (g.D.S.index ⟨j, r⟩)).2.1
      have hdpt : g.D.S.input.Dpt (g.D.S.index ⟨j, r⟩) = d.D.toCodimTwoSubmanifold := by
        simp [Slice.input, d]
      rw [hdpt] at hint
      exact hint.1
    -- Bijection `σ₀ : Fin d.r ≃ Fin d.r` with `pts0 s = y0_c (σ₀ s)`.
    have hmatch : ∀ s : Fin d.r, ∃ r : Fin d.r, pts0 s = y0_c r := by
      let e0 : ↥(a.val.u ⁻¹' d.D.carrier) ≃ Fin d.r :=
        (Equiv.ofBijective
          (fun s : Fin d.r => ⟨pts0 s, hpts0_mem s⟩)
          ⟨fun s₁ s₂ h => hpts0_inj (congrArg Subtype.val h),
           fun ⟨c, hc⟩ => by
             obtain ⟨s, hs⟩ := (hcar₀ c).mp hc
             exact ⟨s, Subtype.ext (by dsimp only [pts0]; rw [← hs, iso₀.hom.symm_apply_apply])⟩⟩).symm
      have hrange := set_eq_range_of_equiv_injective e0 y0_c hy0_inj hy0_mem
      intro s
      have hs : pts0 s ∈ Set.range y0_c := hrange ▸ hpts0_mem s
      obtain ⟨r, hr⟩ := hs
      exact ⟨r, hr.symm⟩
    choose σ0 hσ0 using hmatch
    have hreal_pts0 : ∀ s : Fin d.r,
        g.D.S.P.realise (g.D.base p) (e.hom (pts0 s)) = w.pts p ξ (g.D.S.index ⟨j, σ0 s⟩) := fun s => by
      rw [hσ0 s]; dsimp only [y0_c, y0_raw]
      rw [e.hom.apply_symm_apply, (g.D.S.P.realise (g.D.base p)).apply_symm_apply]
    have hx₀_reg : ∀ s : Fin d.r,
        M₁.H.coord (D s).i₀ (z s) ∉ nodeSet (g := g) (p := p) M₁.H (D s).i₀ e := by
      intro s hmem
      have hreg := hx_reg0 (g.D.S.index ⟨j, σ0 s⟩)
      have hq : (g.D.norm p).ν (normIso (g := g) (p := p) e ((M₁.H.coord (D s).i₀).symm (M₁.H.coord (D s).i₀ (z s)))) =
          w.pts p ξ (g.D.S.index ⟨j, σ0 s⟩) := by
        rw [(M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src, normIso_ν (g := g) (p := p) e (z s), hνz s, hreal_pts0 s]
      exact hmem.2 (hq ▸ hreg)
    -- Moving roots along the gluing ray.
    have hroot : ∀ s : Fin d.r,
        ∃ x_path : ℝ → PlaneCoord,
          x_path 0 = M₁.H.coord (D s).i₀ (z s) ∧
          HasDerivAt x_path
            (-(D s).e₀.symm ((D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s))
              (velDir (g := g) (w := w) (p := p) ξ ξ' e (pts0 s))))) 0 ∧
          ∀ᶠ t in 𝓝 (0 : ℝ),
            (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p)
              (e.hom (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path t))))) ∈ d.D.carrier :=
      fun s => exists_moving_root_glue hg hp hw_sp hdom ξ' e hmap M₁ (D s) (hpts0_mem s) (hx₀_reg s)
    let x_path : Fin d.r → ℝ → PlaneCoord := fun s => (hroot s).choose
    have hx0_all : ∀ s, x_path s 0 = M₁.H.coord (D s).i₀ (z s) := fun s => (hroot s).choose_spec.1
    have hx_deriv_all : ∀ s, HasDerivAt (x_path s)
        (-(D s).e₀.symm ((D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s))
          (velDir (g := g) (w := w) (p := p) ξ ξ' e (pts0 s))))) 0 :=
      fun s => (hroot s).choose_spec.2.1
    let w_path : ℝ → M₁.U := fun t => W_lin (fun s => δ_of s (x_path s t))
    have hw0 : w_path 0 = 0 := by
      dsimp only [w_path, W_lin]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [hx0_all s]
      have hδ0 : δ_of s (M₁.H.coord (D s).i₀ (z s)) = (0, 0) := (hcomp_ex s).choose_spec.1
      rw [hδ0]; simp
    have hw_deriv : HasDerivAt w_path (L (velDir (g := g) (w := w) (p := p) ξ ξ' e)) 0 := by
      dsimp only [w_path, W_lin, L]
      refine HasDerivAt.sum fun s _ => ?_
      have hδx : HasDerivAt (fun t => δ_of s (x_path s t))
          ((D s).π₀ (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (D s).c₀ (a.val.u (pts0 s))
            (velDir (g := g) (w := w) (p := p) ξ ξ' e (pts0 s)))) 0 := by
        have hfd : HasFDerivAt (δ_of s) (-(D s).e₀.toContinuousLinearMap) (x_path s 0) := by
          rw [hx0_all s]; exact (hcomp_ex s).choose_spec.2.1
        simpa [ContinuousLinearMap.neg_apply, map_neg, neg_neg,
          ContinuousLinearEquiv.apply_symm_apply] using hfd.comp_hasDerivAt 0 (hx_deriv_all s)
      exact ((hasFDerivAt_fst.comp_hasDerivAt 0 hδx).smul_const (bump0 s)).add
        ((hasFDerivAt_snd.comp_hasDerivAt 0 hδx).smul_const (bump1 s))
    -- Show `glueLift ξ ξ' e t j = b₁.φ (w_path t) j` for `t` near `0`.
    have hφ_eq : ∀ᶠ t in 𝓝 (0 : ℝ),
        glueLift (g := g) (w := w) (p := p) ξ ξ' e t j = b₁.φ (w_path t) j := by
      by_cases hC : Nonempty a.val.domain.curve.C
      swap
      · exact Eventually.of_forall fun t => funext fun c => absurd ⟨c⟩ hC
      haveI : T2Space d.C := d.family.geom.total_hausdorff
      have ht_b : ∀ᶠ t in 𝓝 (0 : ℝ), w_path t ∈ b₁.radius :=
        hw_deriv.continuousAt.eventually (b₁.isOpen.mem_nhds (hw0.symm ▸ b₁.zero_mem))
      -- Identify `w.pts p (ξ + t • ξ') (g.D.S.index ⟨j, σ0 s⟩)` with `q_t s` via uniqueness in `w.dom p`!
      have ht_each : ∀ s : Fin d.r, ∀ᶠ t in 𝓝 (0 : ℝ),
          (M₁.H.coord (D s).i₀).symm (x_path s t) ∈ W_N s ∧
          g.D.S.P.realise (g.D.base p)
            (e.hom (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t)))) =
            w.pts p (ξ + t • ξ') (g.D.S.index ⟨j, σ0 s⟩) ∧
          vary b₁.toCoordinates (w_path t)
            (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))) ∈ d.D.carrier := by
        intro s
        have hx0 := hx0_all s
        have hx_cont : ContinuousAt (x_path s) 0 := (hx_deriv_all s).continuousAt
        have hinv_cont : ContinuousAt (fun t => (M₁.H.coord (D s).i₀).symm (x_path s t)) 0 :=
          ((M₁.H.inv (D s).i₀).continuousOn.continuousAt
            ((M₁.H.coord (D s).i₀).open_target.mem_nhds
              (by rw [hx0]; exact (M₁.H.coord (D s).i₀).map_source (D s).hz₀_src))).comp hx_cont
        have hW_ev : ∀ᶠ t in 𝓝 (0 : ℝ), (M₁.H.coord (D s).i₀).symm (x_path s t) ∈ W_N s :=
          hinv_cont.eventually ((hW_open s).mem_nhds
            (by dsimp only; rw [hx0, (M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src]; exact hz_W s))
        -- Continuity of `t ↦ (g.D.S.P.realise (g.D.base p) (e.hom (ν (inv (x_path s t))))).val` into `g.D.S.P.T`.
        have hreal_cont : ContinuousAt (fun t : ℝ =>
            (g.D.S.P.realise (g.D.base p)
              (e.hom (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))))).val) 0 := by
          have h1 : ContinuousAt (fun t : ℝ =>
              ((g.D.norm p).ν (normIso (g := g) (p := p) e ((M₁.H.coord (D s).i₀).symm (x_path s t)))).val) 0 :=
            (continuous_subtype_val.continuousAt.comp
              ((g.D.norm p).continuous.continuousAt.comp
                ((contMDiff_normIso_real (g := g) (p := p) e).continuous.continuousAt.comp hinv_cont)))
          exact h1.congr (Eventually.of_forall fun t =>
            congrArg Subtype.val (normIso_ν (g := g) (p := p) e ((M₁.H.coord (D s).i₀).symm (x_path s t))))
        have hbr_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
            (g.D.S.P.realise (g.D.base p)
              (e.hom (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))))).val ∈
              g.branch (g.D.S.index ⟨j, σ0 s⟩) :=
          hreal_cont.eventually ((hg.2.2.2.2.2.1 (g.D.S.index ⟨j, σ0 s⟩)).1.mem_nhds (by
            dsimp only [Function.comp_apply]
            rw [hx0, (M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src, hνz s, hreal_pts0 s]
            exact (hpts_res0 (g.D.S.index ⟨j, σ0 s⟩)).1))
        -- Continuity of `u_t t (ν (inv (x_path s t)))` into `(D s).c₀.source` (so `∉ d.D.bdry`).
        have hnbdry_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
            (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p)
              (e.hom (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))))) ∈ (D s).c₀.source := by
          set q₀_pt := (g.D.norm p).ν (normIso (g := g) (p := p) e (z s))
          let c₁ := chartAt I.V (g.u p q₀_pt)
          let q_of : PlaneCoord → g.D.C p :=
            fun x => (g.D.norm p).ν (normIso (g := g) (p := p) e ((M₁.H.coord (D s).i₀).symm x))
          have hq_of_x0 : q_of (M₁.H.coord (D s).i₀ (z s)) = q₀_pt := by
            dsimp only [q_of]; rw [(M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src]
          have htriple := velChart_triple_contDiffAt (a := a) hg hp hw_sp ξ ξ' e M₁.H (D s).i₀
            (D s).hx₀_core (hx₀_reg s)
          have hb_c : ContinuousAt (fun x => c₁ (g.u p (q_of x))) (x_path s 0) := by
            rw [hx0]
            simpa [z, q_of, c₁, q₀_pt, (M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src] using htriple.1.continuousAt
          have hinv_z : (M₁.H.coord (D s).i₀).symm (M₁.H.coord (D s).i₀ (branchAt a.val.domain (pts0 s))) =
              branchAt a.val.domain (pts0 s) := (M₁.H.coord (D s).i₀).left_inv (D s).hz₀_src
          have hv0_c : ContinuousAt (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ (q_of x)))
              (x_path s 0) := by
            have h := htriple.2.1.continuousAt
            dsimp only at h
            rw [hinv_z] at h
            rw [hx0]
            exact h
          have hv'_c : ContinuousAt (fun x => mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of x)) (w.fld p ξ' (q_of x)))
              (x_path s 0) := by
            have h := htriple.2.2.continuousAt
            dsimp only at h
            rw [hinv_z] at h
            rw [hx0]
            exact h
          let arg_t : ℝ → I.V × I.V := fun t =>
            (c₁ (g.u p (q_of (x_path s t))),
              mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of (x_path s t))) (w.fld p ξ (q_of (x_path s t))) +
              t • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p (q_of (x_path s t))) (w.fld p ξ' (q_of (x_path s t))))
          have harg_c : ContinuousAt arg_t 0 :=
            continuousAt_pair (hb_c.comp hx_cont)
              ((hv0_c.comp hx_cont).add (continuousAt_id.smul (hv'_c.comp hx_cont)))
          have harg0 : arg_t 0 = (c₁ (g.u p q₀_pt),
              mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) c₁ (g.u p q₀_pt) (w.fld p ξ q₀_pt)) := by
            dsimp only [arg_t]
            rw [zero_smul, add_zero, hx0, hq_of_x0]
          have hsymm_cd : ContMDiffAt 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞
              (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg_t 0) := by
            rw [harg0]
            exact (contMDiffOn_extChartAt_symm (n := ∞) (I := 𝓘(ℝ, I.V).tangent)
              (x := (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX))).contMDiffAt
              ((isOpen_extChartAt_target (I := 𝓘(ℝ, I.V).tangent) _).mem_nhds
                (extChartAt_tangent_symm_val_and_mem (g.u p q₀_pt)
                  (c₁.map_source (mem_chart_source I.V _)) _).1)
          have hsymm0 : (extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg_t 0) =
              ⟨g.u p q₀_pt, w.fld p ξ q₀_pt⟩ := by
            rw [harg0, extChartAt_tangent_symm_val (g.u p q₀_pt) (c₁.map_source (mem_chart_source I.V _))]
            exact Bundle.TotalSpace.ext (c₁.left_inv (mem_chart_source I.V _))
              (heq_of_eq (mfderiv_chart_symm_comp_chart (g.u p q₀_pt) (mem_chart_source I.V _) _))
          have hexp_c : ContinuousAt (fun r : I.TX => g.tube.exp r.1 r.2)
              ((extChartAt 𝓘(ℝ, I.V).tangent (⟨g.u p q₀_pt, (0 : I.V)⟩ : I.TX)).symm (arg_t 0)) := by
            rw [hsymm0]; exact (hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds (hdom.2.2.1 q₀_pt))).continuousAt
          have hq0_eq : g.D.S.P.realise (g.D.base p) (e.hom (pts0 s)) = q₀_pt := by
            rw [← hνz s]; exact (normIso_ν (g := g) (p := p) e (z s)).symm
          have hq0_exp : g.tube.exp (g.u p q₀_pt) (w.fld p ξ q₀_pt) = a.val.u (pts0 s) := by
            rw [← hmap (pts0 s), hq0_eq]; rfl
          have h1 := ((hexp_c.comp hsymm_cd.continuousAt).comp harg_c).eventually
            ((D s).c₀.open_source.mem_nhds (by dsimp only [Function.comp_apply]; rw [hsymm0, hq0_exp]; exact (D s).hu_src))
          have h2 : ∀ᶠ t : ℝ in 𝓝 0, g.u p (q_of (x_path s t)) ∈ c₁.source := by
            have hcont : ContinuousAt (fun x => g.u p (q_of x)) (x_path s 0) := by
              rw [hx0]
              exact ((hg.2.2.2.2.1.2.2 p hp).1.continuous.continuousAt.comp
                (((contMDiff_normIso_real (g := g) (p := p) e).continuous.continuousAt).comp
                  ((M₁.H.inv (D s).i₀).continuousOn.continuousAt
                    ((M₁.H.coord (D s).i₀).open_target.mem_nhds ((M₁.H.coord (D s).i₀).map_source (D s).hz₀_src)))))
            exact (hcont.comp hx_cont).eventually
              (c₁.open_source.mem_nhds (by dsimp only [Function.comp_apply]; rw [hx0, hq_of_x0]; exact mem_chart_source I.V _))
          filter_upwards [h1, h2] with t ht1 ht2
          dsimp only [Function.comp_apply] at ht1
          rw [extChartAt_tangent_symm_val (g.u p q₀_pt) (c₁.map_source ht2), c₁.left_inv ht2] at ht1
          dsimp only at ht1; rw [map_add, map_smul] at ht1
          erw [mfderiv_chart_symm_comp_chart (g.u p q₀_pt) ht2 (w.fld p ξ (q_of (x_path s t))),
               mfderiv_chart_symm_comp_chart (g.u p q₀_pt) ht2 (w.fld p ξ' (q_of (x_path s t)))] at ht1
          have hsum : w.fld p ξ (q_of (x_path s t)) + t • w.fld p ξ' (q_of (x_path s t)) =
              w.fld p (ξ + t • ξ') (q_of (x_path s t)) := by rw [map_add, map_smul]; rfl
          rw [hsum] at ht1
          have hqn : g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t)))) =
              q_of (x_path s t) := (normIso_ν (g := g) (p := p) e ((M₁.H.coord (D s).i₀).symm (x_path s t))).symm
          rw [hqn]
          exact ht1
        have hD_b := hx_cont.eventually (by rw [hx0]; exact (hcomp_ex s).choose_spec.2.2)
        filter_upwards [hW_ev, hdom_ev, hbr_ev, hnbdry_ev, (hroot s).choose_spec.2.2, hD_b] with
          t hWt hdt hbr hsrc hD_g hDb
        refine ⟨hWt, ?_, ?_⟩
        · have huniq := hdt.2.2.2 (g.D.S.index ⟨j, σ0 s⟩)
          obtain ⟨_, hpts_t, _⟩ := hw_eq.1 (ξ + t • ξ') hdt
          have h1 := hpts_t (g.D.S.index ⟨j, σ0 s⟩)
          have hint_g : (w.tuple p (ξ + t • ξ')).map (g.D.S.P.realise (g.D.base p)
              (e.hom (a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))))) ∈
              (g.D.S.input.Dpt (g.D.S.index ⟨j, σ0 s⟩)).interior := by
            have hdpt : g.D.S.input.Dpt (g.D.S.index ⟨j, σ0 s⟩) = d.D.toCodimTwoSubmanifold := by
              simp [Slice.input, d]
            rw [hdpt]
            exact ⟨hD_g, ((D s).hcar _ hsrc).2⟩
          exact (huniq.unique ⟨hbr, hint_g⟩ ⟨h1.1, h1.2.1⟩)
        · set c := a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))
          have hξ_eq : M₁.ξ (w_path t) c =
              M₁.ξ ((δ_of s (x_path s t)).1 • bump0 s + (δ_of s (x_path s t)).2 • bump1 s) c := by
            dsimp only [w_path, W_lin]
            rw [map_sum, Finset.sum_apply, Finset.sum_eq_single s]
            · intro s' _ hne
              have hnot : c ∉ a.val.domain.curve.ν '' W_N s' :=
                Set.disjoint_left.mp (hW_disj hne.symm) ⟨_, hWt, rfl⟩
              rw [map_add, map_smul, map_smul]
              change (δ_of s' (x_path s' t)).1 • M₁.ξ (bump0 s') c +
                (δ_of s' (x_path s' t)).2 • M₁.ξ (bump1 s') c = 0
              rw [(hbump0 s').choose_spec.2 c hnot, (hbump1 s').choose_spec.2 c hnot,
                smul_zero, smul_zero, add_zero]
            · intro h; exact (h (Finset.mem_univ s)).elim
          simpa [vary, hξ_eq] using hDb
      -- Continuity of `t ↦ glueLift ξ ξ' e t j c` at `0` using `(g.D.S.lift j).smooth` and `ht_each`.
      have hσ0_inj : Function.Injective σ0 := fun s₁ s₂ h => hpts0_inj (by rw [hσ0 s₁, hσ0 s₂, h])
      let σ0_eq : Fin d.r ≃ Fin d.r := Equiv.ofBijective σ0 ⟨hσ0_inj, Finite.injective_iff_surjective.mp hσ0_inj⟩
      have hglue_cont : ∀ c : a.val.domain.curve.C,
          ContinuousAt (fun t : ℝ => glueLift (g := g) (w := w) (p := p) ξ ξ' e t j c) 0 := by
        intro c
        let pt_c : g.D.S.P.T := (g.D.S.P.realise (g.D.base p) (e.hom c)).val
        let pts_x : ℝ → Fin d.r → g.D.S.P.T := fun t r =>
          (g.D.S.P.realise (g.D.base p) (e.hom (a.val.domain.curve.ν
            ((M₁.H.coord (D (σ0_eq.symm r)).i₀).symm (x_path (σ0_eq.symm r) t))))).val
        have hpts_x_cont : ContinuousAt pts_x 0 := continuousAt_pi.mpr fun r => by
          have hx0 := hx0_all (σ0_eq.symm r)
          have hx_cont : ContinuousAt (x_path (σ0_eq.symm r)) 0 := (hx_deriv_all (σ0_eq.symm r)).continuousAt
          have hinv_c : ContinuousAt (fun t => (M₁.H.coord (D (σ0_eq.symm r)).i₀).symm (x_path (σ0_eq.symm r) t)) 0 :=
            ((M₁.H.inv (D (σ0_eq.symm r)).i₀).continuousOn.continuousAt
              ((M₁.H.coord (D (σ0_eq.symm r)).i₀).open_target.mem_nhds
                (by rw [hx0]; exact (M₁.H.coord (D (σ0_eq.symm r)).i₀).map_source (D (σ0_eq.symm r)).hz₀_src))).comp hx_cont
          have h1 : ContinuousAt (fun t : ℝ =>
              ((g.D.norm p).ν (normIso (g := g) (p := p) e
                ((M₁.H.coord (D (σ0_eq.symm r)).i₀).symm (x_path (σ0_eq.symm r) t)))).val) 0 :=
            continuous_subtype_val.continuousAt.comp ((g.D.norm p).continuous.continuousAt.comp
              ((contMDiff_normIso_real (g := g) (p := p) e).continuous.continuousAt.comp hinv_c))
          exact h1.congr (Eventually.of_forall fun t =>
            congrArg Subtype.val (normIso_ν (g := g) (p := p) e _))
        have hpts_x0 : pts_x 0 = fun r => (w.pts p ξ (g.D.S.index ⟨j, r⟩)).val := by
          funext r; dsimp only [pts_x]
          rw [hx0_all (σ0_eq.symm r), (M₁.H.coord (D (σ0_eq.symm r)).i₀).left_inv (D (σ0_eq.symm r)).hz₀_src,
            hνz (σ0_eq.symm r), hreal_pts0 (σ0_eq.symm r)]
          have hσr : σ0 (σ0_eq.symm r) = r := σ0_eq.apply_symm_apply r
          rw [hσr]
        have hlift_c : ContinuousAt (fun t : ℝ => (g.D.S.lift j).lift (pts_x t) pt_c) 0 := by
          have hsm := (g.D.S.lift j).smooth.continuousOn
          let dom_set := {q : (Fin d.r → g.D.S.P.T) × g.D.S.P.T |
            (g.D.S.P.F.proj q.2, q.1) ∈ (g.D.S.lift j).domain ∧ ∀ r, g.D.S.P.F.proj (q.1 r) = g.D.S.P.F.proj q.2}
          have hproj_c : g.D.S.P.F.proj pt_c = g.D.base p :=
            (g.D.S.P.realise (g.D.base p) (e.hom c)).property
          have hmem0 : (pts_x 0, pt_c) ∈ dom_set := by
            refine ⟨by rw [hproj_c, hpts_x0]; exact hdom_lift j, fun r => ?_⟩
            rw [hproj_c, hpts_x0]
            exact (w.pts p ξ (g.D.S.index ⟨j, r⟩)).property
          have hmem_ev : ∀ᶠ t : ℝ in 𝓝 0, (pts_x t, pt_c) ∈ dom_set := by
            have hdom_open : ∀ᶠ t : ℝ in 𝓝 0, (g.D.base p, pts_x t) ∈ (g.D.S.lift j).domain :=
              (continuousAt_pair continuousAt_const hpts_x_cont).eventually
                ((g.D.S.lift j).isOpen.mem_nhds (by dsimp only; rw [hpts_x0]; exact hdom_lift j))
            filter_upwards [hdom_open] with t ht
            refine ⟨by rw [hproj_c]; exact ht, fun r => ?_⟩
            rw [hproj_c]; exact (g.D.S.P.realise (g.D.base p) _).property
          have htend : Tendsto (fun t => (pts_x t, pt_c)) (𝓝 0) (𝓝[dom_set] (pts_x 0, pt_c)) :=
            tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_pair hpts_x_cont continuousAt_const).tendsto, hmem_ev⟩
          exact (hsm (pts_x 0, pt_c) hmem0).tendsto.comp htend
        refine hlift_c.congr ?_
        filter_upwards [Filter.eventually_all.mpr ht_each] with t hall
        dsimp only [glueLift, Slice.lifting, pt_c]
        congr 1; funext r
        have h1 := (hall (σ0_eq.symm r)).2.1
        have hσr : σ0 (σ0_eq.symm r) = r := σ0_eq.apply_symm_apply r
        rw [hσr] at h1
        exact congrArg Subtype.val h1
      -- Covering-group rigidity along `t → 0`.
      have hkey : ∀ γ : d.family.Γ, γ ≠ 1 →
          ∀ᶠ t in 𝓝 (0 : ℝ), ¬ ∀ c, γ • glueLift (g := g) (w := w) (p := p) ξ ξ' e t j c = b₁.φ (w_path t) j c := by
        intro γ hγ; by_contra hfreq
        rw [Filter.not_eventually] at hfreq
        have hfreq' : ∃ᶠ t in 𝓝 (0 : ℝ), ∀ c,
            γ • glueLift (g := g) (w := w) (p := p) ξ ξ' e t j c = b₁.φ (w_path t) j c :=
          hfreq.mono fun _ h => not_not.mp h
        have h0 : ∀ c, γ • a.val.φ j c = a.val.φ j c := fun c => by
          have hcψ : ContinuousAt (fun t : ℝ => b₁.φ (w_path t) j c) 0 := by
            have h1 : ContinuousAt (fun q : a.val.domain.curve.C × M₁.U => b₁.φ q.2 j q.1) (c, w_path 0) := by
              simpa [hw0] using (b₁.extendsMap.2 j).1.continuousAt (prod_mem_nhds univ_mem (b₁.isOpen.mem_nhds b₁.zero_mem))
            have hp : ContinuousAt (fun t : ℝ => (c, w_path t)) 0 :=
              continuousAt_pair continuousAt_const hw_deriv.continuousAt
            exact h1.tendsto.comp hp.tendsto
          have hlim := tendsto_nhds_unique_of_frequently_eq
            ((d.family.actC γ).continuous.continuousAt.comp (hglue_cont c)).tendsto hcψ.tendsto
            (hfreq'.mono fun _ h => h c)
          have hgl0 : glueLift (g := g) (w := w) (p := p) ξ ξ' e 0 j c = a.val.φ j c := by
            dsimp only [glueLift]; simp only [zero_smul, add_zero]; exact hφ_same j c
          simpa [hgl0, hw0, b₁.extendsMap.1] using hlim
        exact hγ (LiftUniqueness.eq_one_of_smul_lift d a.val.domain a.val.u (a.val.φ j) hmid0 γ h0)
      have hall_γ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ γ : d.family.Γ, γ ≠ 1 →
          ¬ ∀ c, γ • glueLift (g := g) (w := w) (p := p) ξ ξ' e t j c = b₁.φ (w_path t) j c := by
        rw [Filter.eventually_all]; intro γ
        by_cases hγ : γ = 1
        · exact Eventually.of_forall fun _ h => absurd hγ h
        · exact (hkey γ hγ).mono fun _ h _ => h
      filter_upwards [hall_γ, ht_b, hdom_ev, Filter.eventually_all.mpr ht_each] with t ht htb hdt hall
      have hmid_b := (b₁.extendsMap.2 j).2 (w_path t) htb
      obtain ⟨mb, isob, _, hcarb⟩ := hmid_b.2.2
      -- Build `movingIdentification d a.val.domain (vary b₁ (w_path t)) (glueLift ξ ξ' e t j)`.
      obtain ⟨_, hpts_t, _⟩ := hw_eq.1 (ξ + t • ξ') hdt
      have hdom_lt : (g.D.base p, fun r => (w.pts p (ξ + t • ξ') (g.D.S.index ⟨j, r⟩)).val) ∈
          (g.D.S.lift j).domain :=
        (hg.2.2.2.2.2.2 p hp).2.2 (fun k => (w.pts p (ξ + t • ξ') k).val) (fun k => (hpts_t k).1) |>.1 j
      let y_t : Fin d.r → (g.D.S.P.obj (g.D.base p)).val.curve.C := fun r =>
        (g.D.S.P.realise (g.D.base p)).symm (w.pts p (ξ + t • ξ') (g.D.S.index ⟨j, r⟩))
      have hlist_t : listPoints g.D.S.P (g.D.base p) y_t =
          fun r => (w.pts p (ξ + t • ξ') (g.D.S.index ⟨j, r⟩)).val := by
        funext r; dsimp only [listPoints, y_t]
        rw [(g.D.S.P.realise (g.D.base p)).apply_symm_apply]
      obtain ⟨hleg_t, m_t, σ_t, e_c, he_c⟩ := (g.D.S.lift j).classifies (g.D.base p) y_t
        (by rw [hlist_t]; exact hdom_lt)
      let iso_t : MarkedCurve.Iso a.val.domain (dropAux (n := I.n) (r := d.r) (d.family.obj m_t).val) :=
        e.trans ((dropAuxIsoOfRemark e_c).trans (dropAuxIsoReindex (d.family.obj m_t).val σ_t))
      let q : Fin d.r → a.val.domain.curve.C := fun s =>
        a.val.domain.curve.ν ((M₁.H.coord (D s).i₀).symm (x_path s t))
      have hq_inj : Function.Injective q := fun s₁ s₂ h => by
        by_contra hne
        exact Set.disjoint_left.mp (hW_disj hne) ⟨_, (hall s₁).1, rfl⟩ ⟨_, (hall s₂).1, h.symm⟩
      let eb : ↥(vary b₁.toCoordinates (w_path t) ⁻¹' d.D.carrier) ≃ Fin d.r :=
        (Equiv.ofBijective
          (fun s : Fin d.r => ⟨isob.hom.symm ((d.family.obj mb).val.mark (Fin.natAdd I.n s)),
            (hcarb _).mpr ⟨s, isob.hom.apply_symm_apply _⟩⟩)
          ⟨fun s₁ s₂ h => by
            have h1 := isob.hom.symm.injective (congrArg Subtype.val h)
            have h2 := congrArg Fin.val ((d.family.obj mb).val.legal.1 h1)
            simp only [Fin.coe_natAdd] at h2; exact Fin.ext (by omega),
          fun ⟨c, hc⟩ => by
            obtain ⟨s, hs⟩ := (hcarb c).mp hc
            exact ⟨s, Subtype.ext (by dsimp only; rw [← hs, isob.hom.symm_apply_apply])⟩⟩).symm
      have hpre_b : vary b₁.toCoordinates (w_path t) ⁻¹' d.D.carrier = Set.range q :=
        set_eq_range_of_equiv_injective eb q hq_inj (fun s => (hall s).2.2)
      have hmid_g : movingIdentification d a.val.domain (vary b₁.toCoordinates (w_path t))
          (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j) := by
        have hiso : ∀ x, iso_t.hom x = e_c.hom (e.hom x) := fun _ => rfl
        refine ⟨hmid_b.1, hmid_b.2.1, m_t, iso_t, ?_, ?_⟩
        · intro c
          have h1 := he_c (e.hom c)
          rw [hlist_t] at h1
          dsimp only [glueLift, Slice.lifting]
          rw [hiso c]
          exact h1
        · intro c
          have hmem_iff : vary b₁.toCoordinates (w_path t) c ∈ d.D.carrier ↔ c ∈ Set.range q :=
            Set.ext_iff.mp hpre_b c
          rw [hmem_iff]
          constructor
          · rintro ⟨s, rfl⟩
            refine ⟨σ_t.symm (σ0 s), ?_⟩
            have hq_eq : e.hom (q s) = y_t (σ0 s) := by
              apply (g.D.S.P.realise (g.D.base p)).injective
              rw [(g.D.S.P.realise (g.D.base p)).apply_symm_apply]
              exact (hall s).2.1
            have hm := e_c.hom_mark (finSumFinEquiv (Sum.inr (σ0 s) : Fin I.n ⊕ Fin d.r))
            rw [remarkCurve_new] at hm
            rw [hiso (q s), hq_eq, hm]
            simp [reindex, auxIndex, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]
            rfl
          · rintro ⟨r, hr⟩
            refine ⟨σ0_eq.symm (σ_t r), ?_⟩
            have hq_eq : e.hom (q (σ0_eq.symm (σ_t r))) = y_t (σ_t r) := by
              apply (g.D.S.P.realise (g.D.base p)).injective
              rw [(g.D.S.P.realise (g.D.base p)).apply_symm_apply]
              have h1 := (hall (σ0_eq.symm (σ_t r))).2.1
              have hσr : σ0 (σ0_eq.symm (σ_t r)) = σ_t r := σ0_eq.apply_symm_apply _
              rwa [hσr] at h1
            have hm := e_c.hom_mark (finSumFinEquiv (Sum.inr (σ_t r) : Fin I.n ⊕ Fin d.r))
            rw [remarkCurve_new] at hm
            have h2 : iso_t.hom (q (σ0_eq.symm (σ_t r))) =
                (d.family.obj m_t).val.mark (Fin.natAdd I.n r) := by
              rw [hiso, hq_eq, hm]
              simp [reindex, auxIndex, finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_apply_right]
              rfl
            exact iso_t.hom.injective (h2.trans hr.symm)
      obtain ⟨γ, hγ⟩ := LiftUniqueness.exists_smul_eq d a.val.domain (vary b₁.toCoordinates (w_path t))
        (glueLift (g := g) (w := w) (p := p) ξ ξ' e t j) (b₁.φ (w_path t) j) hmid_g hmid_b
      have h1 : γ = 1 := by by_contra hne; exact ht γ hne hγ
      funext c; have h2 := hγ c; rwa [h1, one_smul] at h2
    exact ⟨w_path, hw0, hw_deriv, hφ_eq⟩

end PertRealize

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization
