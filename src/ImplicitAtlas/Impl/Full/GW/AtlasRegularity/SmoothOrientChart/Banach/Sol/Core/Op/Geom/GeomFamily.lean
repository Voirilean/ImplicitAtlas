import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreOpStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange.VarySmoothOne
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv.BaseChart

/-!
# Geometric Family `(B_geom, b, κ, U)` for `SmoothBanachCoreOpGeom`

Constructs the geometric family components of `SmoothBanachOpGeom` from `SmoothSliceSetup` and
`SmoothFibreTriv`:
1. `dropAuxIso`: drops the `ℓ` auxiliary markings from `setup.S.iso`.
2. `mdifferentiableAt_exp_zero`: `v ↦ c.exp x v` is `MDifferentiableAt` at `0`.
3. `contDiffOn_kappa` and `fderiv_kappa`: `C¹` regularity and derivative of `φ ∘ κ`.
4. `contMDiffOn_U`: joint `C¹` regularity of `U` on `B_geom ×ˢ triv.W_T` (giving `BanachExtends`).
5. `deriv_inj_zero_geom`: injectivity of the combined differential at `0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.ChartStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.Change.Down.ClosedRange
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)}

/-- Parameter space `BaseModel × M.U × M.E` for the Banach slice. -/
abbrev ParamSpace (setup : SmoothSliceSetup x) : Type :=
  BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E

/-- Drop the `ℓ` auxiliary markings from `setup.S.iso`. -/
def dropAuxIso (setup : SmoothSliceSetup x) :
    MarkedCurve.Iso setup.a.val.domain (dropAux (setup.S.P.obj setup.S.s).val) where
  lift := setup.S.iso.lift
  hom := setup.S.iso.hom
  hom_ν := setup.S.iso.hom_ν
  hom_mark := fun i => by
    have h := setup.S.iso.hom_mark (Fin.castAdd setup.S.stab.ℓ i)
    simpa [addMarks, dropAux, finSumFinEquiv_symm_apply_castAdd] using h

omit τR in
/-- For a `Coordinates` structure, the fibre map `v ↦ c.exp x₀ v` is `MDifferentiableAt` at `0`. -/
theorem mdifferentiableAt_exp_zero {a : ThickenedMap J β α} {k : ℕ} {p : ℝ}
    {M : Model a k p} (c : Coordinates M) (x₀ : X) :
    letI := J.ac.manifold
    MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => c.exp x₀ v) (0 : V) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  let e := trivializationAt V (TangentSpace 𝓘(ℝ, V) : X → Type) x₀
  have hbase : x₀ ∈ e.baseSet := mem_chart_source V x₀
  have hpair : ContMDiffAt 𝓘(ℝ, V) (𝓘(ℝ, V).prod 𝓘(ℝ, V)) ∞ (fun v : V => (x₀, v)) (0 : V) :=
    contMDiffAt_const.prod_mk contMDiffAt_id
  have hsymm : ContMDiffAt (𝓘(ℝ, V).prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
      e.toPartialHomeomorph.symm (x₀, (0 : V)) :=
    (Trivialization.contMDiffOn_symm (IB := 𝓘(ℝ, V)) (n := ∞) e).contMDiffAt
      (e.open_target.mem_nhds (e.mem_target.2 hbase))
  have hmk_eq : (fun v : V => (⟨x₀, v⟩ : TangentBundle 𝓘(ℝ, V) X)) =
      fun v : V => e.toPartialHomeomorph.symm (x₀, v) := by
    funext v
    have hev : e ⟨x₀, v⟩ = (x₀, v) := by
      have h1 : e ⟨x₀, v⟩ = (x₀, tangentCoordChange 𝓘(ℝ, V) x₀ x₀ x₀ v) :=
        TangentBundle.trivializationAt_apply (I := 𝓘(ℝ, V)) x₀ ⟨x₀, v⟩
      rw [h1, tangentCoordChange_self (I := 𝓘(ℝ, V)) (mem_extChartAt_source x₀)]
    have hsrc : (⟨x₀, v⟩ : TangentBundle 𝓘(ℝ, V) X) ∈ e.source := e.mem_source.2 hbase
    have hinv : e.toPartialHomeomorph.symm (e.toPartialHomeomorph ⟨x₀, v⟩) = ⟨x₀, v⟩ :=
      e.toPartialHomeomorph.left_inv hsrc
    change e.toPartialHomeomorph ⟨x₀, v⟩ = (x₀, v) at hev
    rw [hev] at hinv
    exact hinv.symm
  have hmk : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V).tangent ∞
      (fun v : V => (⟨x₀, v⟩ : TangentBundle 𝓘(ℝ, V) X)) (0 : V) := by
    rw [hmk_eq]
    exact hsymm.comp (0 : V) hpair
  have hcomp : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞
      (fun v : V => c.exp x₀ v) (0 : V) :=
    (c.smooth x₀).comp (0 : V) hmk
  exact hcomp.mdifferentiableAt (by simp)

/-- The parameter map `κ` is affine in the finite-dimensional `M.E` factor, hence `C¹`. -/
theorem contDiffOn_kappa (setup : SmoothSliceSetup x) (B : Set (ParamSpace setup))
    (φ : Coeff α →ₗ[ℝ] ℝ) :
    ContDiffOn ℝ 1
      (fun w : ParamSpace setup => φ (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + w.2.2)))
      B := by
  let L : setup.M.E →L[ℝ] ℝ := (φ.comp setup.M.coeff.toLinearMap).toContinuousLinearMap
  have hEq : (fun w : ParamSpace setup =>
      φ (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + w.2.2))) =
      fun w : ParamSpace setup => φ setup.a.val.param + L w.2.2 := by
    funext w
    rw [map_add, map_add, LinearEquiv.apply_symm_apply]
    rfl
  rw [hEq]
  exact (contDiff_const.add (L.contDiff.comp (contDiff_snd.comp contDiff_snd))).contDiffOn

/-- Derivative of `φ ∘ κ` at `0` in direction `δ`. -/
theorem fderiv_kappa (setup : SmoothSliceSetup x) (φ : Coeff α →ₗ[ℝ] ℝ) (δ : ParamSpace setup) :
    fderiv ℝ
      (fun w : ParamSpace setup => φ (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + w.2.2)))
      0 δ = φ (setup.M.coeff δ.2.2) := by
  let L : setup.M.E →L[ℝ] ℝ := (φ.comp setup.M.coeff.toLinearMap).toContinuousLinearMap
  let Lfull : ParamSpace setup →L[ℝ] ℝ :=
    L.comp ((ContinuousLinearMap.snd ℝ setup.M.U setup.M.E).comp
      (ContinuousLinearMap.snd ℝ (BaseModel g (n + setup.S.stab.ℓ)) (setup.M.U × setup.M.E)))
  have hEq : (fun w : ParamSpace setup =>
      φ (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + w.2.2))) =
      fun w : ParamSpace setup => φ setup.a.val.param + Lfull w := by
    funext w
    rw [map_add, map_add, LinearEquiv.apply_symm_apply]
    rfl
  rw [hEq]
  have hhas : HasFDerivAt (fun w : ParamSpace setup => φ setup.a.val.param + Lfull w) Lfull 0 := by
    simpa using (hasFDerivAt_const (φ setup.a.val.param) (0 : ParamSpace setup)).add Lfull.hasFDerivAt
  rw [hhas.fderiv]
  rfl

/-- Joint `C¹` regularity of `U` on `B ×ˢ triv.W_T` when `B ⊆ triv.Ω_B ×ˢ R₁ ×ˢ Set.univ`. -/
theorem contMDiffOn_U (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
    {R₁ : Set setup.M.U}
    (hvary : letI := J.ac.manifold
      ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) (1 : ℕ)
        (fun q : setup.a.val.domain.curve.N × setup.M.U =>
          vary setup.ch.toCoordinates q.2 (setup.a.val.domain.curve.ν q.1))
        (Set.univ ×ˢ R₁))
    {B : Set (ParamSpace setup)} (hB_sub : ∀ w ∈ B, w.2.1 ∈ R₁) :
    ContMDiffOn (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
      𝓘(ℝ, V) 1
      (fun p : ParamSpace setup × setup.S.P.T =>
        vary setup.ch.toCoordinates p.1.2.1 (setup.a.val.domain.curve.ν (triv.π_N p.2)))
      (B ×ˢ triv.W_T) := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N :=
    setup.a.val.domain.curve.surface.smooth
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.T :=
    isManifold_real_of_complex
  have hπ : ContMDiffOn (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
      𝓘(ℝ, ℂ) 1
      (fun p : ParamSpace setup × setup.S.P.T => triv.π_N p.2) (B ×ˢ triv.W_T) :=
    triv.contMDiffOn_π_N.comp contMDiffOn_snd (fun p hp => hp.2)
  have hu : ContMDiffOn (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
      𝓘(ℝ, setup.M.U) 1
      (fun p : ParamSpace setup × setup.S.P.T => p.1.2.1) (B ×ˢ triv.W_T) :=
    (((contDiff_fst.comp contDiff_snd : ContDiff ℝ ∞ (fun w : ParamSpace setup => w.2.1)).contMDiff).comp_contMDiffOn
      contMDiffOn_fst).of_le (by simp)
  have hpair : ContMDiffOn (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 1
      (fun p : ParamSpace setup × setup.S.P.T => (triv.π_N p.2, p.1.2.1)) (B ×ˢ triv.W_T) :=
    hπ.prod_mk hu
  have hvary' : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, setup.M.U)) 𝓘(ℝ, V) 1
      (fun q : setup.a.val.domain.curve.N × setup.M.U =>
        vary setup.ch.toCoordinates q.2 (setup.a.val.domain.curve.ν q.1))
      (Set.univ ×ˢ R₁) := by
    exact_mod_cast hvary
  exact hvary'.comp hpair (fun p hp => ⟨mem_univ _, hB_sub p.1 hp.1⟩)

/-- Injectivity of the combined differential `(db, dκ, dU)` at `0`. -/
theorem deriv_inj_zero_geom (setup : SmoothSliceSetup x) (triv : SmoothFibreTriv setup)
    {B : Set (ParamSpace setup)} (hB_open : IsOpen B) (h0B : (0 : ParamSpace setup) ∈ B)
    (hB_sub : ∀ w ∈ B, w.1 ∈ triv.Ω_B)
    (hU_sm : ContMDiffOn (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
      𝓘(ℝ, V) 1
      (fun p : ParamSpace setup × setup.S.P.T =>
        vary setup.ch.toCoordinates p.1.2.1 (setup.a.val.domain.curve.ν (triv.π_N p.2)))
      (B ×ˢ triv.W_T))
    (δ : ParamSpace setup)
    (hb : mfderiv 𝓘(ℝ, ParamSpace setup) 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      (fun w : ParamSpace setup => triv.b₀ w.1) 0 δ = 0)
    (hκ : ∀ φ : Coeff α →ₗ[ℝ] ℝ,
      fderiv ℝ (fun w : ParamSpace setup =>
        φ (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + w.2.2))) 0 δ = 0)
    (hU : ∀ q : setup.S.P.T, setup.S.P.F.proj q = triv.b₀ 0 →
      ∀ (N : Set (ParamSpace setup × setup.S.P.T)) (G : ParamSpace setup × setup.S.P.T → X),
        (0, q) ∈ N →
        BanachExtends (V := V) setup.S.P B (fun w => triv.b₀ w.1)
          (fun p => vary setup.ch.toCoordinates p.1.2.1 (setup.a.val.domain.curve.ν (triv.π_N p.2)))
          G N →
        mfderiv (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          𝓘(ℝ, V) G (0, q)
          ((δ, 0) : ParamSpace setup × TotalModel g (n + setup.S.stab.ℓ)) = 0) :
    δ = 0 := by
  letI : IsManifold 𝓘(ℝ, V) ∞ X := J.ac.manifold
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.B :=
    isManifold_real_of_complex
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.T :=
    isManifold_real_of_complex
  -- Step 1: `δ.1 = 0` from `hb` and `triv.mfderiv_b₀_inj`.
  have hδ1 : δ.1 = 0 := by
    have hdiff_b₀ : MDifferentiableAt 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) triv.b₀ 0 :=
      (triv.contMDiffOn_b₀.contMDiffAt
        (triv.isOpen_Ω_B.mem_nhds triv.zero_mem_Ω_B)).mdifferentiableAt (by simp)
    have hfst : HasMFDerivAt 𝓘(ℝ, ParamSpace setup) 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        (Prod.fst : ParamSpace setup → BaseModel g (n + setup.S.stab.ℓ)) 0
        (ContinuousLinearMap.fst ℝ (BaseModel g (n + setup.S.stab.ℓ)) (setup.M.U × setup.M.E)) :=
      (ContinuousLinearMap.fst ℝ (BaseModel g (n + setup.S.stab.ℓ))
        (setup.M.U × setup.M.E)).hasFDerivAt.hasMFDerivAt
    have hcomp := (hdiff_b₀.hasMFDerivAt.comp (0 : ParamSpace setup) hfst).mfderiv
    have hzero : mfderiv 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) triv.b₀ 0 δ.1 = 0 := by
      have h1 : mfderiv 𝓘(ℝ, ParamSpace setup) 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
          (triv.b₀ ∘ Prod.fst) 0 δ = 0 := hb
      rw [hcomp] at h1
      exact h1
    exact triv.mfderiv_b₀_inj (hzero.trans (map_zero _).symm)
  -- Step 2: `δ.2.2 = 0` from `hκ`.
  have hδE : δ.2.2 = 0 := by
    have hcoeff : setup.M.coeff δ.2.2 = 0 := by
      by_contra hne
      let bas := Basis.ofVectorSpace ℝ (Coeff α)
      have hrepr : bas.repr (setup.M.coeff δ.2.2) ≠ 0 := fun h0 =>
        hne (bas.repr.injective (h0.trans (map_zero _).symm))
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hrepr
      let φ : Coeff α →ₗ[ℝ] ℝ := (Finsupp.lapply i).comp bas.repr.toLinearMap
      have h0 := hκ φ
      rw [fderiv_kappa] at h0
      exact hi h0
    exact setup.M.coeff.injective (hcoeff.trans (map_zero _).symm)
  -- Step 3: `δ.2.1 = 0` from `hU` applied to `N = B ×ˢ triv.W_T` and `G = U`.
  have hδU : δ.2.1 = 0 := by
    let Ufun : ParamSpace setup × setup.S.P.T → X :=
      fun p => vary setup.ch.toCoordinates p.1.2.1 (setup.a.val.domain.curve.ν (triv.π_N p.2))
    have hExt : BanachExtends (V := V) setup.S.P B (fun w => triv.b₀ w.1) Ufun Ufun (B ×ˢ triv.W_T) :=
      ⟨hB_open.prod triv.isOpen_W_T, hU_sm, fun _ _ _ _ => rfl⟩
    have hξ_zero : setup.M.ξ δ.2.1 = 0 := by
      funext c
      let q : setup.S.P.T := (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).val
      have hproj : setup.S.P.F.proj q = triv.b₀ 0 := by
        rw [triv.b₀_zero]
        exact (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).property
      have hqW : q ∈ triv.W_T := triv.fibre_sub_W_T 0 triv.zero_mem_Ω_B q hproj
      have hmf0 : mfderiv (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          𝓘(ℝ, V) Ufun (0, q)
          ((δ, 0) : ParamSpace setup × TotalModel g (n + setup.S.stab.ℓ)) = 0 :=
        hU q hproj (B ×ˢ triv.W_T) Ufun ⟨h0B, hqW⟩ hExt
      -- Differentiate `Ufun` along `γ(t) = (t • δ, q)` at `t = 0`.
      let γ : ℝ → ParamSpace setup × setup.S.P.T := fun t => (t • δ, q)
      let Lγ : ℝ →L[ℝ] ParamSpace setup × TotalModel g (n + setup.S.stab.ℓ) :=
        (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) δ).prod 0
      have hγ_has : HasMFDerivAt 𝓘(ℝ, ℝ)
          (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) γ 0 Lγ := by
        refine ⟨((continuous_id.smul continuous_const).prod_mk continuous_const).continuousAt, ?_⟩
        have hEq : writtenInExtChartAt 𝓘(ℝ, ℝ)
            (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) 0 γ =
            fun t : ℝ => (0, extChartAt 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) q q) + Lγ t := by
          funext t
          simp [writtenInExtChartAt, extChartAt, γ, Lγ]
        rw [hEq]
        exact (Lγ.hasFDerivAt.const_add _).hasFDerivWithinAt
      have hU_diff : MDifferentiableAt
          (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          𝓘(ℝ, V) Ufun (0, q) :=
        (hU_sm.contMDiffAt ((hB_open.prod triv.isOpen_W_T).mem_nhds ⟨h0B, hqW⟩)).mdifferentiableAt
          (by simp)
      have hγ0 : γ 0 = (0, q) := by simp [γ]
      have hU_has : HasMFDerivAt
          (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
          𝓘(ℝ, V) Ufun (γ 0)
          (mfderiv (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
            𝓘(ℝ, V) Ufun (0, q)) := by
        rw [hγ0]
        exact hU_diff.hasMFDerivAt
      have hcomp_lhs : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (Ufun ∘ γ) 0 (1 : ℝ) = 0 := by
        have hd := (hU_has.comp (0 : ℝ) hγ_has).mfderiv
        rw [hd]
        change (mfderiv (𝓘(ℝ, ParamSpace setup).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
            𝓘(ℝ, V) Ufun (0, q)) ((1 : ℝ) • δ, 0) = 0
        rw [one_smul]
        exact hmf0
      -- On the other hand, `(Ufun ∘ γ) t = setup.ch.exp (a.u c) (t • v₀)`.
      let v₀ : V := setup.M.ξ δ.2.1 c
      have hπc : setup.a.val.domain.curve.ν (triv.π_N q) = c := triv.π_N_central c
      have hcomp_eq : (Ufun ∘ γ) = fun t : ℝ =>
          setup.ch.exp (setup.a.val.u c) (t • v₀) := by
        funext t
        simp only [Function.comp_apply, Ufun, γ, vary, Prod.smul_snd, Prod.smul_fst,
          _root_.map_smul, Pi.smul_apply]
        change setup.ch.exp (setup.a.val.u (setup.a.val.domain.curve.ν (triv.π_N q)))
            (t • setup.M.ξ δ.2.1 (setup.a.val.domain.curve.ν (triv.π_N q))) =
          setup.ch.exp (setup.a.val.u c) (t • setup.M.ξ δ.2.1 c)
        generalize setup.a.val.domain.curve.ν (triv.π_N q) = c' at hπc ⊢
        subst hπc
        rfl
      have hlin : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V) (Ufun ∘ γ) 0 (1 : ℝ) = v₀ := by
        rw [hcomp_eq]
        have hexp_d : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V)
            (fun v : V => setup.ch.exp (setup.a.val.u c) v) (0 : V) :=
          mdifferentiableAt_exp_zero setup.ch.toCoordinates (setup.a.val.u c)
        have hray : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, V)
            (fun t : ℝ => t • v₀) 0
            (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) v₀) :=
          ((hasFDerivAt_id (0 : ℝ)).smul_const v₀).hasMFDerivAt
        have hexp_has : HasMFDerivAt 𝓘(ℝ, V) 𝓘(ℝ, V)
            (fun v : V => setup.ch.exp (setup.a.val.u c) v) ((0 : ℝ) • v₀)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (fun v : V => setup.ch.exp (setup.a.val.u c) v) (0 : V)) := by
          rw [zero_smul]
          exact hexp_d.hasMFDerivAt
        have hd := (hexp_has.comp (0 : ℝ) hray).mfderiv
        change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, V)
          ((fun v : V => setup.ch.exp (setup.a.val.u c) v) ∘ (fun t : ℝ => t • v₀)) 0 (1 : ℝ) = _
        rw [hd]
        change (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V)
            (fun v : V => setup.ch.exp (setup.a.val.u c) v) (0 : V)) ((1 : ℝ) • v₀) = v₀
        rw [one_smul]
        exact setup.ch.linearization (setup.a.val.u c) v₀
      change v₀ = 0
      rw [← hlin, hcomp_lhs]
    apply norm_eq_zero.mp
    rw [setup.M.snorm, hξ_zero]
    simpa [map_zero, norm_zero] using (setup.M.snorm 0).symm
  ext <;> simp [hδ1, hδU, hδE]

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Geom
