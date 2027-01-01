import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.PullbackDiffeo

/-!
# Pulled-Back Almost Complex Structure `j_b` and `(0,1)`-Projection

Given `fd : FibreDiffeo setup triv` and `hπ_smooth`:
1. Defines `pulledJ fd b z : ℂ →L[ℝ] ℂ` on `N = a.domain.curve.N`, proves `pulledJ² = -id`,
   `pulledJ_central : pulledJ fd S.s z = surface.j z`, and intertwining with
   `(P.geom.norm b).surface.j` along `θ_b u = triv.π_N ((P.geom.norm b).ν u).val`.
2. Expresses `pulledJ` in any `M.H.coord i` chart as a `C^∞` `2×2` matrix `pulledJMat fd i l`.
3. Defines the `(0,1)`-projection `proj01` onto `j₀`-antilinear forms and shrinks `fd.V_B` to an
   open `V_B' ∋ S.s` where `proj01` is injective on all `j_b`-antilinear forms (`proj01_eq_zero_iff`).
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde

section PulledComplex

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

/-- Fibrewise differential of `fd.ψ b : N → P.T` at `z`. -/
def dψ (fd : FibreDiffeo setup triv) (b : setup.S.P.B) (z : setup.a.val.domain.curve.N) :
    ℂ →L[ℝ] TotalModel g (n + setup.S.stab.ℓ) :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (fd.ψ b) z

lemma contMDiff_ψ_fibre (fd : FibreDiffeo setup triv) {b : setup.S.P.B} (hb : b ∈ fd.V_B) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ (fd.ψ b) := fun z =>
  (fd.ψ_smooth.contMDiffAt
    ((fd.isOpen_V_B.prod isOpen_univ).mem_nhds ⟨hb, mem_univ z⟩)).comp z
    (contMDiffAt_const.prod_mk contMDiffAt_id)

lemma dψ_mem_vertical (fd : FibreDiffeo setup triv) {b : setup.S.P.B} (hb : b ∈ fd.V_B)
    (z : setup.a.val.domain.curve.N) (v : ℂ) :
    dψ fd b z v ∈ setup.S.P.F.vertical 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (fd.ψ b z) := by
  have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (fd.ψ b) z :=
    (contMDiff_ψ_fibre fd hb z).mdifferentiableAt (by simp)
  have hproj_md : MDifferentiableAt 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) setup.S.P.F.proj (fd.ψ b z) :=
    (setup.S.P.geom.projection (fd.ψ b z)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z (I := 𝓘(ℝ, ℂ))
    (I' := 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
    (I'' := 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)))
    (f := fd.ψ b) (g := setup.S.P.F.proj) hproj_md hψ_md
  have hconst : setup.S.P.F.proj ∘ fd.ψ b = fun _ => b := funext (fd.proj_ψ b hb)
  rw [hconst, mfderiv_const] at hcomp
  have := congrArg (fun f : ℂ →L[ℝ] BaseModel g (n + setup.S.stab.ℓ) => f v) hcomp.symm
  simpa [AN.NodalCurveFamily.vertical, dψ] using this

lemma dπ_dψ (fd : FibreDiffeo setup triv)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    {b : setup.S.P.B} (hb : b ∈ fd.V_B) (z : setup.a.val.domain.curve.N) (v : ℂ) :
    mfderiv 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) triv.π_N (fd.ψ b z) (dψ fd b z v) = v := by
  have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (fd.ψ b) z :=
    (contMDiff_ψ_fibre fd hb z).mdifferentiableAt (by simp)
  have hW : fd.ψ b z ∈ triv.W_T := (fd.fibre_smooth b hb _ (fd.proj_ψ b hb z)).2
  have hπ_md : MDifferentiableAt 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ)
      triv.π_N (fd.ψ b z) :=
    (hπ_smooth.contMDiffAt (triv.isOpen_W_T.mem_nhds hW)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp z (I := 𝓘(ℝ, ℂ))
    (I' := 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) (I'' := 𝓘(ℝ, ℂ))
    (f := fd.ψ b) (g := triv.π_N) hπ_md hψ_md
  have hid : triv.π_N ∘ fd.ψ b = id := funext (fd.π_N_ψ b hb)
  rw [hid, mfderiv_id] at hcomp
  have := congrArg (fun f : ℂ →L[ℝ] ℂ => f v) hcomp.symm
  simpa [dψ] using this

lemma dψ_dπ_of_vertical (fd : FibreDiffeo setup triv)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    {b : setup.S.P.B} (hb : b ∈ fd.V_B) (z : setup.a.val.domain.curve.N)
    (w : setup.S.P.F.vertical 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (fd.ψ b z)) :
    dψ fd b z (mfderiv 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) triv.π_N (fd.ψ b z) w.val) =
      w.val := by
  let m := n + setup.S.stab.ℓ
  let EB := BaseModel g m
  let ET := TotalModel g m
  let A : ET →L[ℝ] EB := mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, EB) setup.S.P.F.proj (fd.ψ b z)
  let K : Submodule ℝ ET := LinearMap.ker A.toLinearMap
  let f : ℂ →ₗ[ℝ] K :=
    { toFun := fun v => ⟨dψ fd b z v, dψ_mem_vertical fd hb z v⟩
      map_add' := fun v₁ v₂ => Subtype.ext (map_add (dψ fd b z) v₁ v₂)
      map_smul' := fun r v => Subtype.ext (map_smul (dψ fd b z) r v) }
  have hfinj : Function.Injective f := fun v₁ v₂ h => by
    have h1 : dψ fd b z v₁ = dψ fd b z v₂ := congrArg Subtype.val h
    have h2 := congrArg (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N (fd.ψ b z)) h1
    rwa [dπ_dψ fd hπ_smooth hb z v₁, dπ_dψ fd hπ_smooth hb z v₂] at h2
  have hsm : Function.Surjective A.toLinearMap :=
    (fd.fibre_smooth b hb _ (fd.proj_ψ b hb z)).1
  have hrk : Module.finrank ℝ (LinearMap.range A.toLinearMap) +
      Module.finrank ℝ K = Module.finrank ℝ ET :=
    LinearMap.finrank_range_add_finrank_ker A.toLinearMap
  have hrange : LinearMap.range A.toLinearMap = ⊤ :=
    LinearMap.range_eq_top.mpr hsm
  rw [hrange, finrank_top] at hrk
  have hfinK : Module.finrank ℝ K = Module.finrank ℝ ℂ := by
    have htot : Module.finrank ℝ ET = Module.finrank ℝ EB + Module.finrank ℝ ℂ := by
      simp only [ET, EB, TotalModel, BaseModel, Module.finrank_pi_fintype,
        Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      ring
    omega
  have hsurj : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfinK.symm).mp hfinj
  obtain ⟨v, hv⟩ := hsurj ⟨w.val, w.property⟩
  have hv_val : dψ fd b z v = w.val := congrArg Subtype.val hv
  rw [← hv_val, dπ_dψ fd hπ_smooth hb z v]

/-- Pulled-back almost complex structure `j_b(z) : ℂ →L[ℝ] ℂ` on `N` for `b ∈ fd.V_B`. -/
def pulledJ (fd : FibreDiffeo setup triv) (b : setup.S.P.B) (z : setup.a.val.domain.curve.N) :
    ℂ →L[ℝ] ℂ := by
  classical
  exact if hb : b ∈ fd.V_B then
    let hsm := (fd.fibre_smooth b hb _ (fd.proj_ψ b hb z)).1
    let dψv : ℂ →ₗ[ℝ] setup.S.P.F.vertical 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (fd.ψ b z) :=
      { toFun := fun v => ⟨dψ fd b z v, dψ_mem_vertical fd hb z v⟩
        map_add' := fun v₁ v₂ => Subtype.ext (map_add (dψ fd b z) v₁ v₂)
        map_smul' := fun r v => Subtype.ext (map_smul (dψ fd b z) r v) }
    let dπ : TotalModel g (n + setup.S.stab.ℓ) →ₗ[ℝ] ℂ :=
      (mfderiv 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) triv.π_N (fd.ψ b z)).toLinearMap
    let jL : ℂ →ₗ[ℝ] ℂ :=
      dπ.comp ((Submodule.subtype _).comp ((setup.S.P.geom.j (fd.ψ b z) hsm).comp dψv))
    jL.toContinuousLinearMap
  else
    (LinearMap.mulLeft ℝ Complex.I).toContinuousLinearMap

lemma pulledJ_apply (fd : FibreDiffeo setup triv) {b : setup.S.P.B} (hb : b ∈ fd.V_B)
    (z : setup.a.val.domain.curve.N) (v : ℂ) :
    pulledJ fd b z v =
      mfderiv 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) triv.π_N (fd.ψ b z)
        ((setup.S.P.geom.j (fd.ψ b z) (fd.fibre_smooth b hb _ (fd.proj_ψ b hb z)).1
          ⟨dψ fd b z v, dψ_mem_vertical fd hb z v⟩).val) := by
  simp only [pulledJ, dif_pos hb]
  rfl

lemma dψ_pulledJ (fd : FibreDiffeo setup triv)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    {b : setup.S.P.B} (hb : b ∈ fd.V_B) (z : setup.a.val.domain.curve.N) (v : ℂ) :
    dψ fd b z (pulledJ fd b z v) =
      (setup.S.P.geom.j (fd.ψ b z) (fd.fibre_smooth b hb _ (fd.proj_ψ b hb z)).1
        ⟨dψ fd b z v, dψ_mem_vertical fd hb z v⟩).val := by
  rw [pulledJ_apply fd hb z v]
  exact dψ_dπ_of_vertical fd hπ_smooth hb z _

lemma pulledJ_sq (fd : FibreDiffeo setup triv)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    {b : setup.S.P.B} (hb : b ∈ fd.V_B) (z : setup.a.val.domain.curve.N) (v : ℂ) :
    pulledJ fd b z (pulledJ fd b z v) = -v := by
  rw [pulledJ_apply fd hb z (pulledJ fd b z v)]
  have h1 : (⟨dψ fd b z (pulledJ fd b z v), dψ_mem_vertical fd hb z (pulledJ fd b z v)⟩ :
      setup.S.P.F.vertical _ _ (fd.ψ b z)) =
      setup.S.P.geom.j (fd.ψ b z) (fd.fibre_smooth b hb _ (fd.proj_ψ b hb z)).1
        ⟨dψ fd b z v, dψ_mem_vertical fd hb z v⟩ :=
    Subtype.ext (dψ_pulledJ fd hπ_smooth hb z v)
  rw [h1, setup.S.P.geom.sq]
  change mfderiv _ _ triv.π_N (fd.ψ b z) (-(dψ fd b z v)) = -v
  rw [map_neg, dπ_dψ fd hπ_smooth hb z v]

private lemma j_congr {p q : setup.S.P.T} (hpq : p = q)
    (hp : p ∈ setup.S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
    (hq : q ∈ setup.S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
    (u₁ : setup.S.P.F.vertical 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) p)
    (u₂ : setup.S.P.F.vertical 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) q)
    (hu : u₁.val = u₂.val) :
    (setup.S.P.geom.j p hp u₁).val = (setup.S.P.geom.j q hq u₂).val := by
  subst hpq
  have : u₁ = u₂ := Subtype.ext hu
  rw [this]

lemma pulledJ_central (fd : FibreDiffeo setup triv)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    (z : setup.a.val.domain.curve.N) (v : ℂ) :
    pulledJ fd setup.S.s z v = setup.a.val.domain.curve.surface.j z v := by
  let s := setup.S.s
  have hs := fd.s_mem_V_B
  let φ : setup.a.val.domain.curve.N → (setup.S.P.geom.norm s).surface.carrier :=
    fun w => setup.S.P.norm s (setup.S.iso.lift w)
  have hφ_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ :=
    (setup.S.P.norm s).contMDiff.comp setup.S.iso.lift.contMDiff
  have hφ_R : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ := contMDiff_real_of_complex_gen hφ_hol
  have hψs : fd.ψ s = fun w => ((setup.S.P.geom.norm s).ν (φ w)).val := funext fun w =>
    (fd.ψ_central w).trans (centralEmb_eq_norm setup w)
  have hν_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))
      (fun u => ((setup.S.P.geom.norm s).ν u).val) (φ z) :=
    ((setup.S.P.geom.norm s).smooth (φ z)).mdifferentiableAt (by simp)
  have hφ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z := (hφ_R z).mdifferentiableAt (by simp)
  have hdψ_eq : ∀ w : ℂ, dψ fd s z w =
      ((setup.S.P.geom.norm s).dν (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z w)).val := fun w => by
    unfold dψ
    rw [hψs]
    have hc := mfderiv_comp z (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
      (I'' := 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
      (f := φ) (g := fun u => ((setup.S.P.geom.norm s).ν u).val) hν_md hφ_md
    exact congrArg (fun L : ℂ →L[ℝ] TotalModel g (n + setup.S.stab.ℓ) => L w) hc
  have hdφ_I : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z (setup.a.val.domain.curve.surface.j z v) =
      (setup.S.P.geom.norm s).surface.j (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) := by
    have hC := (hφ_hol z).mdifferentiableAt (by simp) |>.hasMFDerivAt
    have hR : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ z).restrictScalars ℝ) := by
      refine ⟨hC.1, ?_⟩
      have hf : HasFDerivAt (writtenInExtChartAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) z φ)
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ z) (extChartAt 𝓘(ℂ, ℂ) z z) :=
        hasFDerivWithinAt_univ.mp (by simpa [modelWithCornersSelf_coe] using hC.2)
      simpa [modelWithCornersSelf_coe] using hasFDerivWithinAt_univ.mpr (hf.restrictScalars ℝ)
    rw [hR.mfderiv]
    change (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ z) (Complex.I • v) =
      Complex.I • (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) φ z) v
    exact map_smul _ Complex.I v
  have hpoint : fd.ψ s z = ((setup.S.P.geom.norm s).ν (φ z)).val := congrFun hψs z
  have hsm_pt : ((setup.S.P.geom.norm s).ν (φ z)).val ∈
      setup.S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) := by
    rw [← hpoint]; exact (fd.fibre_smooth s hs _ (fd.proj_ψ s hs z)).1
  have hj_eq : (setup.S.P.geom.j (fd.ψ s z) (fd.fibre_smooth s hs _ (fd.proj_ψ s hs z)).1
        ⟨dψ fd s z v, dψ_mem_vertical fd hs z v⟩).val =
      dψ fd s z (setup.a.val.domain.curve.surface.j z v) := by
    have h1 := j_congr hpoint (fd.fibre_smooth s hs _ (fd.proj_ψ s hs z)).1 hsm_pt
      ⟨dψ fd s z v, dψ_mem_vertical fd hs z v⟩
      ((setup.S.P.geom.norm s).dν (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v)) (hdψ_eq v)
    rw [h1, setup.S.P.geom.compatible s (φ z) hsm_pt, ← hdφ_I, hdψ_eq]
  rw [pulledJ_apply fd hs z v, hj_eq, dπ_dψ fd hπ_smooth hs z]

/-- Intertwining between `(P.geom.norm b).surface.j` and `pulledJ fd b` along
`θ_b u = triv.π_N ((P.geom.norm b).ν u).val`. -/
lemma norm_proj_intertwines_j (fd : FibreDiffeo setup triv)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    {b : setup.S.P.B} (hb : b ∈ fd.V_B) (u : (setup.S.P.geom.norm b).surface.carrier) :
    let θ := fun q : (setup.S.P.geom.norm b).surface.carrier =>
      triv.π_N ((setup.S.P.geom.norm b).ν q).val
    Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u) ∧
    ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u ((setup.S.P.geom.norm b).surface.j u w) =
      pulledJ fd b (θ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w) := by
  intro θ
  let m := n + setup.S.stab.ℓ
  let EB := BaseModel g m
  let ET := TotalModel g m
  let q := ((setup.S.P.geom.norm b).ν u).val
  have hq_proj : setup.S.P.F.proj q = b := ((setup.S.P.geom.norm b).ν u).property
  have hq_sm : q ∈ setup.S.P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) := (fd.fibre_smooth b hb q hq_proj).1
  have hq_W : q ∈ triv.W_T := (fd.fibre_smooth b hb q hq_proj).2
  have hψ_q : fd.ψ b (θ u) = q := fd.ψ_π_N b hb q hq_proj
  have hν_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET)
      (fun r => ((setup.S.P.geom.norm b).ν r).val) u :=
    ((setup.S.P.geom.norm b).smooth u).mdifferentiableAt (by simp)
  have hπ_md : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N q :=
    (hπ_smooth.contMDiffAt (triv.isOpen_W_T.mem_nhds hq_W)).mdifferentiableAt (by simp)
  have hdθ : ∀ w : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w =
      mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N q (((setup.S.P.geom.norm b).dν u w).val) := fun w => by
    have hc := mfderiv_comp u (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ET)) (I'' := 𝓘(ℝ, ℂ))
      (f := fun r => ((setup.S.P.geom.norm b).ν r).val) (g := triv.π_N) hπ_md hν_md
    exact congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hc
  have hdψ_θ : ∀ w : ℂ, dψ fd b (θ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w) =
      ((setup.S.P.geom.norm b).dν u w).val := fun w => by
    have heq : (fun r => fd.ψ b (θ r)) = fun r => ((setup.S.P.geom.norm b).ν r).val :=
      funext fun r => fd.ψ_π_N b hb _ ((setup.S.P.geom.norm b).ν r).property
    have hθ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u := hπ_md.comp u hν_md
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fd.ψ b) (θ u) :=
      (contMDiff_ψ_fibre fd hb (θ u)).mdifferentiableAt (by simp)
    have hc := mfderiv_comp u (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ET))
      (f := θ) (g := fd.ψ b) hψ_md hθ_md
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fd.ψ b) (θ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w) = _
    have hc' := congrArg (fun L : ℂ →L[ℝ] ET => L w) hc.symm
    change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fd.ψ b) (θ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun r => fd.ψ b (θ r)) u w at hc'
    rw [hc', heq]
    rfl
  constructor
  · let dθL : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun w => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w
        map_add' := fun w₁ w₂ => map_add (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u) w₁ w₂
        map_smul' := fun r w => map_smul (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u) r w }
    have hinj : Function.Injective dθL := fun w₁ w₂ h => by
      have h1 : dψ fd b (θ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w₁) =
          dψ fd b (θ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w₂) := congrArg (dψ fd b (θ u)) h
      rw [hdψ_θ w₁, hdψ_θ w₂] at h1
      exact (setup.S.P.geom.norm b).immersion u h1
    have hsurj : Function.Surjective dθL :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ) (V := ℂ) (V₂ := ℂ)
        (f := dθL) rfl).mp hinj
    exact ⟨hinj, hsurj⟩
  · intro w
    rw [hdθ ((setup.S.P.geom.norm b).surface.j u w), ← setup.S.P.geom.compatible b u hq_sm w]
    rw [pulledJ_apply fd hb (θ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w)]
    have h1 := j_congr hψ_q (fd.fibre_smooth b hb _ (fd.proj_ψ b hb (θ u))).1 hq_sm
      ⟨dψ fd b (θ u) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ u w), dψ_mem_vertical fd hb (θ u) _⟩
      ((setup.S.P.geom.norm b).dν u w) (hdψ_θ w)
    have hcong_π : ∀ {p₁ p₂ : setup.S.P.T} (hp : p₁ = p₂) (v₁ v₂ : ET), v₁ = v₂ →
        mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N p₁ v₁ = mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N p₂ v₂ := by
      rintro p₁ _ rfl v₁ _ rfl; rfl
    exact hcong_π hψ_q.symm _ _ h1.symm

/-- Chart matrix of `pulledJ fd b` in `setup.M.H.coord i`:
`pulledJMat fd i l (b, y) m` is the `m`-th component of
`d(coord i) (pulledJ fd b ((coord i).symm y) (d(coord i).symm y (planeDir l)))`. -/
def pulledJMat (fd : FibreDiffeo setup triv) (i : Fin setup.M.H.count) (l : Fin 2)
    (p : setup.S.P.B × PlaneCoord) : PlaneCoord :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) (setup.M.H.coord i) ((setup.M.H.coord i).symm p.2)
    (pulledJ fd p.1 ((setup.M.H.coord i).symm p.2)
      (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (setup.M.H.coord i).symm p.2 (planeDir l)))

/-- `pulledJMat fd i l` is `C^∞` on `fd.V_B ×ˢ (setup.M.H.coord i).target`. -/
lemma contMDiffOn_pulledJMat (fd : FibreDiffeo setup triv)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    (i : Fin setup.M.H.count) (l : Fin 2) :
    ContMDiffOn (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, PlaneCoord))
      𝓘(ℝ, PlaneCoord) ∞ (pulledJMat fd i l) (fd.V_B ×ˢ (setup.M.H.coord i).target) := by
  let m := n + setup.S.stab.ℓ
  let EB := BaseModel g m
  let ET := TotalModel g m
  let P := setup.S.P
  let c := setup.M.H.coord i
  haveI : IsManifold 𝓘(ℝ, EB) ∞ P.B := isManifold_real_of_complex
  haveI : IsManifold 𝓘(ℝ, ET) ∞ P.T := isManifold_real_of_complex
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N := setup.a.val.domain.curve.surface.smooth
  obtain ⟨gJ, hgJ_sm, hgJ_eq⟩ := P.geom.smooth_j
  rintro ⟨b₀, y₀⟩ ⟨hb₀, hy₀⟩
  let eB := chartAt EB b₀
  let Ub : Set P.B := fd.V_B ∩ eB.source
  have hUb_open : IsOpen Ub := fd.isOpen_V_B.inter eB.open_source
  have hb₀_Ub : b₀ ∈ Ub := ⟨hb₀, mem_chart_source EB b₀⟩
  let Uchart : Set (EB × PlaneCoord) := (eB.target ∩ eB.symm ⁻¹' fd.V_B) ×ˢ c.target
  have hUchart_open : IsOpen Uchart :=
    (eB.continuousOn_invFun.isOpen_inter_preimage eB.open_target fd.isOpen_V_B).prod c.open_target
  let F : EB × PlaneCoord → P.T := fun p => fd.ψ (eB.symm p.1) (c.symm p.2)
  have hF_sm : ContMDiffOn 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) ∞ F Uchart := by
    have h1 : ContMDiffOn 𝓘(ℝ, EB × PlaneCoord) (𝓘(ℝ, EB).prod 𝓘(ℝ, ℂ)) ∞
        (fun p : EB × PlaneCoord => (eB.symm p.1, c.symm p.2)) Uchart :=
      (contMDiffOn_chart_symm.comp contDiff_fst.contMDiff.contMDiffOn fun _ h => h.1.1).prod_mk
        ((setup.M.H.inv i).comp contDiff_snd.contMDiff.contMDiffOn fun _ h => h.2)
    exact fd.ψ_smooth.comp h1 fun _ h => ⟨h.1.2, mem_univ _⟩
  -- Tangent vector field `p ↦ ⟨p, (0, planeDir l)⟩` on the model space `EB × PlaneCoord`.
  let sec : EB × PlaneCoord → TangentBundle 𝓘(ℝ, EB × PlaneCoord) (EB × PlaneCoord) :=
    fun p => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EB × PlaneCoord)).symm
      (p, ((0 : EB), planeDir l))
  have hsec_sm : ContMDiff 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, EB × PlaneCoord).tangent ∞ sec := by
    have h1 : ContMDiff 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, (EB × PlaneCoord) × (EB × PlaneCoord)) ∞
        (fun p : EB × PlaneCoord => (p, ((0 : EB), planeDir l))) :=
      (contDiff_id.prod contDiff_const).contMDiff
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm
      (E := EB × PlaneCoord) (I := 𝓘(ℝ, EB × PlaneCoord))).comp h1
  have htanF : ContMDiffOn 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET).tangent ∞
      (fun p => tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec p)) Uchart :=
    (hF_sm.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hUchart_open.uniqueMDiffOn).comp
      hsec_sm.contMDiffOn fun p hp => hp
  -- For `p = (x, y) ∈ Uchart`, `tangentMapWithin F Uchart (sec p) = ⟨F p, dψ fd (eB.symm x) (c.symm y) (d c.symm y (planeDir l))⟩`.
  have htanF_eq : ∀ p ∈ Uchart,
      tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec p) =
        ⟨F p, dψ fd (eB.symm p.1) (c.symm p.2)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm p.2 (planeDir l))⟩ := by
    intro p hp
    have hF_md : MDifferentiableAt 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F p :=
      (hF_sm.contMDiffAt (hUchart_open.mem_nhds hp)).mdifferentiableAt (by simp)
    rw [tangentMapWithin_eq_tangentMap (p := sec p) (hUchart_open.uniqueMDiffOn p hp) hF_md]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    change mfderiv 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F p ((0 : EB), planeDir l) = _
    let ιp : PlaneCoord → EB × PlaneCoord := fun y => (p.1, y)
    have hι_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EB × PlaneCoord) ιp p.2 :=
      (contDiffAt_const.prod contDiffAt_id).contMDiffAt.mdifferentiableAt le_top
    have hc1 := mfderiv_comp p.2 (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, EB × PlaneCoord)) (I'' := 𝓘(ℝ, ET))
      (f := ιp) (g := F) hF_md hι_md
    have hdι : mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, EB × PlaneCoord) ιp p.2 (planeDir l) =
        ((0 : EB), planeDir l) := by
      rw [mfderiv_eq_fderiv]
      have hhas : HasFDerivAt ιp ((0 : PlaneCoord →L[ℝ] EB).prod (ContinuousLinearMap.id ℝ PlaneCoord)) p.2 :=
        (hasFDerivAt_const p.1 p.2).prod (hasFDerivAt_id p.2)
      rw [hhas.fderiv]
      rfl
    have hcomp_eq : F ∘ ιp = fd.ψ (eB.symm p.1) ∘ c.symm := rfl
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fd.ψ (eB.symm p.1)) (c.symm p.2) :=
      (contMDiff_ψ_fibre fd hp.1.2 (c.symm p.2)).mdifferentiableAt (by simp)
    have hc_md : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm p.2 :=
      ((setup.M.H.inv i).contMDiffAt (c.open_target.mem_nhds hp.2)).mdifferentiableAt (by simp)
    have hc2 := mfderiv_comp p.2 (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ET))
      (f := c.symm) (g := fd.ψ (eB.symm p.1)) hψ_md hc_md
    have h1 := congrArg (fun L : PlaneCoord →L[ℝ] ET => L (planeDir l)) hc1
    have h2 := congrArg (fun L : PlaneCoord →L[ℝ] ET => L (planeDir l)) hc2
    rw [hcomp_eq] at h1
    rw [← hdι]
    exact h1.symm.trans h2
  -- Compose with `gJ` (vertical `j`) and `tangentMapWithin (c ∘ triv.π_N) Wc`.
  let Wc : Set P.T := triv.W_T ∩ triv.π_N ⁻¹' c.source
  have hWc_open : IsOpen Wc :=
    hπ_smooth.continuousOn.isOpen_inter_preimage triv.isOpen_W_T c.open_source
  have hcπ_sm : ContMDiffOn 𝓘(ℝ, ET) 𝓘(ℝ, PlaneCoord) ∞ (c ∘ triv.π_N) Wc :=
    (setup.M.H.smooth i).comp (hπ_smooth.mono inter_subset_left) fun _ h => h.2
  have hgJ_comp : ContMDiffOn 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET).tangent ∞
      (fun p => gJ (tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec p))) Uchart := by
    refine hgJ_sm.comp htanF fun p hp => ?_
    change (tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec p)).proj ∈ _ ∧
      (tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec p)).snd ∈ _
    rw [htanF_eq p hp]
    exact ⟨(fd.fibre_smooth _ hp.1.2 _ (fd.proj_ψ _ hp.1.2 _)).1,
      dψ_mem_vertical fd hp.1.2 _ _⟩
  have htanπ : ContMDiffOn 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, PlaneCoord).tangent ∞
      (fun p => tangentMapWithin 𝓘(ℝ, ET) 𝓘(ℝ, PlaneCoord) (c ∘ triv.π_N) Wc
        (gJ (tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec p)))) Uchart := by
    refine (hcπ_sm.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hWc_open.uniqueMDiffOn).comp
      hgJ_comp fun p hp => ?_
    change (gJ (tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec p))).proj ∈ Wc
    rw [htanF_eq p hp, hgJ_eq _ (fd.fibre_smooth _ hp.1.2 _ (fd.proj_ψ _ hp.1.2 _)).1
      ⟨dψ fd (eB.symm p.1) (c.symm p.2)
        (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm p.2 (planeDir l)),
        dψ_mem_vertical fd hp.1.2 _ _⟩]
    refine ⟨(fd.fibre_smooth _ hp.1.2 _ (fd.proj_ψ _ hp.1.2 _)).2, ?_⟩
    show triv.π_N (F p) ∈ c.source
    rw [show F p = fd.ψ (eB.symm p.1) (c.symm p.2) from rfl, fd.π_N_ψ _ hp.1.2]
    exact c.map_target hp.2
  let proj2Fn : EB × PlaneCoord → PlaneCoord := fun p =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, PlaneCoord)
      (tangentMapWithin 𝓘(ℝ, ET) 𝓘(ℝ, PlaneCoord) (c ∘ triv.π_N) Wc
        (gJ (tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec p))))).2
  have hproj2 : ContMDiffOn 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, PlaneCoord) ∞ proj2Fn Uchart :=
    (contDiff_snd.contMDiff.comp (contMDiff_tangentBundleModelSpaceHomeomorph
      (E := PlaneCoord) (I := 𝓘(ℝ, PlaneCoord)))).comp_contMDiffOn htanπ
  have hproj2_cd : ContDiffOn ℝ ∞ proj2Fn Uchart := contMDiffOn_iff_contDiffOn.1 hproj2
  -- Pull back along `(b, y) ↦ (eB b, y)` on `Ub ×ˢ c.target`.
  have hpull : ContMDiffOn (𝓘(ℝ, EB).prod 𝓘(ℝ, PlaneCoord)) 𝓘(ℝ, PlaneCoord) ∞
      (fun q : P.B × PlaneCoord => proj2Fn (eB q.1, q.2)) (Ub ×ˢ c.target) :=
    contMDiffOn_comp_prod hproj2_cd
      (contMDiffOn_chart.comp contMDiffOn_fst fun _ h => h.1.2)
      contMDiffOn_snd
      fun q hq => ⟨⟨eB.map_source hq.1.2, by simpa [eB.left_inv hq.1.2] using hq.1.1⟩, hq.2⟩
  have heq : EqOn (pulledJMat fd i l) (fun q : P.B × PlaneCoord => proj2Fn (eB q.1, q.2))
      (Ub ×ˢ c.target) := by
    rintro ⟨b, y⟩ ⟨⟨hb, hbe⟩, hy⟩
    have hpU : (eB b, y) ∈ Uchart :=
      ⟨⟨eB.map_source hbe, by simpa [eB.left_inv hbe] using hb⟩, hy⟩
    have hebb : eB.symm (eB b) = b := eB.left_inv hbe
    have htan_eq : tangentMapWithin 𝓘(ℝ, EB × PlaneCoord) 𝓘(ℝ, ET) F Uchart (sec (eB b, y)) =
        ⟨fd.ψ b (c.symm y), dψ fd b (c.symm y)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l))⟩ := by
      rw [htanF_eq _ hpU]
      exact Bundle.TotalSpace.ext (by simp only [F, hebb]) (by simp only [hebb]; exact HEq.rfl)
    dsimp only [proj2Fn]
    rw [htan_eq, hgJ_eq _ (fd.fibre_smooth b hb _ (fd.proj_ψ b hb _)).1
      ⟨dψ fd b (c.symm y) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l)),
        dψ_mem_vertical fd hb _ _⟩]
    have hq_Wc : fd.ψ b (c.symm y) ∈ Wc :=
      ⟨(fd.fibre_smooth b hb _ (fd.proj_ψ b hb _)).2, by
        show triv.π_N (fd.ψ b (c.symm y)) ∈ c.source
        rw [fd.π_N_ψ b hb]; exact c.map_target hy⟩
    have hcπ_md : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, PlaneCoord) (c ∘ triv.π_N) (fd.ψ b (c.symm y)) :=
      (hcπ_sm.contMDiffAt (hWc_open.mem_nhds hq_Wc)).mdifferentiableAt (by simp)
    rw [tangentMapWithin_eq_tangentMap (hWc_open.uniqueMDiffOn _ hq_Wc) hcπ_md]
    change pulledJMat fd i l (b, y) =
      mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, PlaneCoord) (c ∘ triv.π_N) (fd.ψ b (c.symm y))
        ((P.geom.j (fd.ψ b (c.symm y)) (fd.fibre_smooth b hb _ (fd.proj_ψ b hb _)).1
          ⟨dψ fd b (c.symm y) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l)),
            dψ_mem_vertical fd hb _ _⟩).val)
    have hπ_md : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) triv.π_N (fd.ψ b (c.symm y)) :=
      (hπ_smooth.contMDiffAt (triv.isOpen_W_T.mem_nhds
        (fd.fibre_smooth b hb _ (fd.proj_ψ b hb _)).2)).mdifferentiableAt (by simp)
    have hc_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) :=
      ((setup.M.H.smooth i).contMDiffAt (c.open_source.mem_nhds (c.map_target hy))).mdifferentiableAt
        (by simp)
    have hcomp := mfderiv_comp (fd.ψ b (c.symm y)) (I := 𝓘(ℝ, ET)) (I' := 𝓘(ℝ, ℂ))
      (I'' := 𝓘(ℝ, PlaneCoord)) (f := triv.π_N) (g := c)
      (by rwa [fd.π_N_ψ b hb]) hπ_md
    let v_j : ET := (P.geom.j (fd.ψ b (c.symm y)) (fd.fibre_smooth b hb _ (fd.proj_ψ b hb _)).1
      ⟨dψ fd b (c.symm y) (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l)),
        dψ_mem_vertical fd hb _ _⟩).val
    have h1 := congrArg (fun L : ET →L[ℝ] PlaneCoord => L v_j) hcomp
    dsimp only [ContinuousLinearMap.comp_apply] at h1
    rw [fd.π_N_ψ b hb] at h1
    unfold pulledJMat
    rw [pulledJ_apply fd hb]
    exact h1.symm
  exact ((hpull.congr heq).contMDiffAt
    ((hUb_open.prod c.open_target).mem_nhds ⟨hb₀_Ub, hy₀⟩)).contMDiffWithinAt

/-- Pointwise `(0,1)`-projection onto `j₀`-antilinear forms. -/
def proj01 (z : setup.a.val.domain.curve.N) (xpt : X)
    (α : TangentSpace 𝓘(ℝ, ℂ) z → TangentSpace 𝓘(ℝ, V) xpt)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) : TangentSpace 𝓘(ℝ, V) xpt :=
  (1 / 2 : ℝ) • (α v + J.ac.endo xpt (α (setup.a.val.domain.curve.surface.j z v)))

lemma proj01_antilinear (z : setup.a.val.domain.curve.N) (xpt : X)
    (α : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) xpt)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    proj01 (setup := setup) z xpt α (setup.a.val.domain.curve.surface.j z v) =
      -J.ac.endo xpt (proj01 (setup := setup) z xpt α v) := by
  unfold proj01
  rw [setup.a.val.domain.curve.surface.j_sq z v, map_neg, map_smul, map_add, J.ac.sq xpt,
    map_neg, ← smul_neg, neg_add, neg_neg, add_comm]

/-- For a `j_b`-antilinear linear map `α`, `proj01 α v = α (½(v - j_b(j₀ v)))`. -/
lemma proj01_of_pulledJ_antilinear (fd : FibreDiffeo setup triv)
    {b : setup.S.P.B} (_hb : b ∈ fd.V_B) (z : setup.a.val.domain.curve.N) (xpt : X)
    (α : ℂ →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) xpt)
    (hant : ∀ w, α (pulledJ fd b z w) = -J.ac.endo xpt (α w)) (v : ℂ) :
    proj01 (setup := setup) z xpt α v =
      α ((1 / 2 : ℝ) • (v - pulledJ fd b z (setup.a.val.domain.curve.surface.j z v))) := by
  have hJα : ∀ w, J.ac.endo xpt (α w) = -α (pulledJ fd b z w) := fun w => by
    have h := congrArg (fun u => -u) (hant w)
    simpa using h.symm
  unfold proj01
  rw [hJα (setup.a.val.domain.curve.surface.j z v), map_smul, map_sub]
  simp [sub_eq_add_neg]

/-- The linear endomorphism `A(b, z)(v) = ½(v - j_b(z)(j₀(z) v))` on `T_z N` is bijective for all
`b` in a shrunken open neighborhood `V_B' ⊆ fd.V_B` of `S.s` and all `z : N`. -/
lemma exists_open_proj01_bijective (fd : FibreDiffeo setup triv)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T) :
    ∃ V_B' : Set setup.S.P.B, IsOpen V_B' ∧ setup.S.s ∈ V_B' ∧ V_B' ⊆ fd.V_B ∧
      ∀ b ∈ V_B', ∀ z : setup.a.val.domain.curve.N,
        Function.Bijective (fun v : ℂ =>
          (1 / 2 : ℝ) • (v - pulledJ fd b z (setup.a.val.domain.curve.surface.j z v))) := by
  letI : CompactSpace setup.a.val.domain.curve.N := setup.a.val.domain.curve.surface.compact
  -- On each compact `closure (M.H.core i)`, the `2×2` matrix of `v ↦ ½(v - j_b(j₀ v))` is continuous in `(b, y)` and equals `I₂` at `b = S.s`.
  have hchart_open : ∀ i : Fin setup.M.H.count,
      ∃ Vi : Set setup.S.P.B, IsOpen Vi ∧ setup.S.s ∈ Vi ∧ Vi ⊆ fd.V_B ∧
        ∀ b ∈ Vi, ∀ y ∈ closure (setup.M.H.core i),
          Function.Bijective (fun v : ℂ =>
            (1 / 2 : ℝ) • (v - pulledJ fd b ((setup.M.H.coord i).symm y)
              (setup.a.val.domain.curve.surface.j ((setup.M.H.coord i).symm y) v))) := by
    intro i
    let c := setup.M.H.coord i
    let j0mat : PlaneCoord → Fin 2 → PlaneCoord := fun y l =>
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y)
        (setup.a.val.domain.curve.surface.j (c.symm y)
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l)))
    have hj0_cont : ∀ l, ContinuousOn (fun y => j0mat y l) c.target := by
      intro l
      -- `j0mat` is `pulledJMat fd i l (S.s, y)`!
      have heq : EqOn (fun y => j0mat y l) (fun y => pulledJMat fd i l (setup.S.s, y)) c.target :=
        fun y _ => by simp only [j0mat, pulledJMat, pulledJ_central fd hπ_smooth, c]
      have hsm := (contMDiffOn_pulledJMat fd hπ_smooth i l).continuousOn
      exact (hsm.comp (continuousOn_const.prod continuousOn_id)
        fun y hy => ⟨fd.s_mem_V_B, hy⟩).congr heq
    -- Matrix `M(b, y)` in `PlaneCoord` basis of `v ↦ ½(v - j_b(j₀ v))`.
    let Amat : setup.S.P.B × PlaneCoord → Matrix (Fin 2) (Fin 2) ℝ := fun p m l =>
      (1 / 2 : ℝ) * ((if m = l then (1 : ℝ) else 0) -
        ∑ k : Fin 2, pulledJMat fd i k p m * j0mat p.2 l k)
    have hAmat_cont : ContinuousOn (fun p => (Amat p).det) (fd.V_B ×ˢ c.target) := by
      have hentry : ∀ m l, ContinuousOn (fun p : setup.S.P.B × PlaneCoord => Amat p m l)
          (fd.V_B ×ˢ c.target) := fun m l => by
        refine continuousOn_const.mul (continuousOn_const.sub (continuousOn_finset_sum _ fun k _ => ?_))
        have h1 : ContinuousOn (fun p => pulledJMat fd i k p m) (fd.V_B ×ˢ c.target) :=
          (continuous_apply m).comp_continuousOn (contMDiffOn_pulledJMat fd hπ_smooth i k).continuousOn
        have h2 : ContinuousOn (fun p : setup.S.P.B × PlaneCoord => j0mat p.2 l k)
            (fd.V_B ×ˢ c.target) :=
          (continuous_apply k).comp_continuousOn
            ((hj0_cont l).comp continuousOn_snd fun _ h => h.2)
        exact h1.mul h2
      -- `Matrix.det` is a polynomial in entries
      simpa only [Matrix.det_apply] using
        continuousOn_finset_sum _ fun (σ : Equiv.Perm (Fin 2)) _ =>
          continuousOn_const.smul (continuousOn_finset_prod _ fun j _ => hentry (σ j) j)
    -- At `b = S.s`, `j_s ∘ j_0 = -id`, so `Amat (S.s, y) = 1`, hence `det = 1 ≠ 0`.
    have hAmat_id : ∀ y ∈ c.target, Amat (setup.S.s, y) = 1 := by
      intro y hy
      have hcoord_id : ∀ v : PlaneCoord,
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y v) = v := fun v => by
        have hcs : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y :=
          ((setup.M.H.inv i).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
        have hc_m : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) :=
          ((setup.M.H.smooth i).contMDiffAt (c.open_source.mem_nhds (c.map_target hy))).mdifferentiableAt
            (by simp)
        have hc_eq := mfderiv_comp y (I := 𝓘(ℝ, PlaneCoord)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, PlaneCoord))
          (f := c.symm) (g := c) hc_m hcs
        have hev : c ∘ c.symm =ᶠ[𝓝 y] id := by
          filter_upwards [c.open_target.mem_nhds hy] with u hu; exact c.right_inv hu
        rw [hev.mfderiv_eq, mfderiv_id] at hc_eq
        exact congrArg (fun L : PlaneCoord →L[ℝ] PlaneCoord => L v) hc_eq.symm
      have hcoord_id2 : ∀ w : ℂ,
          mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) w) = w := fun w => by
        have hcs : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y :=
          ((setup.M.H.inv i).contMDiffAt (c.open_target.mem_nhds hy)).mdifferentiableAt (by simp)
        have hc_m : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) :=
          ((setup.M.H.smooth i).contMDiffAt (c.open_source.mem_nhds (c.map_target hy))).mdifferentiableAt
            (by simp)
        have hc_eq := mfderiv_comp (c.symm y) (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ))
          (f := c) (g := c.symm) (by rwa [c.right_inv hy]) hc_m
        have hev : c.symm ∘ c =ᶠ[𝓝 (c.symm y)] id := by
          filter_upwards [c.open_source.mem_nhds (c.map_target hy)] with z hz; exact c.left_inv hz
        rw [hev.mfderiv_eq, mfderiv_id] at hc_eq
        have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hc_eq.symm
        dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
        rwa [c.right_inv hy] at h1
      ext m l
      have hsum : ∑ k : Fin 2, pulledJMat fd i k (setup.S.s, y) m * j0mat y l k =
          -(if m = l then (1 : ℝ) else 0) := by
        have hdecomp : j0mat y l = ∑ k : Fin 2, j0mat y l k • planeDir k := by
          ext a; simp [planeDir, Fin.sum_univ_two]; fin_cases a <;> simp
        have hlin : ∑ k : Fin 2, pulledJMat fd i k (setup.S.s, y) m * j0mat y l k =
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y)
              (pulledJ fd setup.S.s (c.symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (j0mat y l)))) m := by
          conv_rhs => rw [hdecomp]
          simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pulledJMat]
          refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        rw [hlin, hcoord_id2, pulledJ_central fd hπ_smooth,
          setup.a.val.domain.curve.surface.j_sq, map_neg, hcoord_id]
        show -(planeDir l m) = -(if m = l then (1 : ℝ) else 0)
        simp [planeDir, EuclideanSpace.single_apply]
      simp only [Amat, Matrix.one_apply, hsum]
      split_ifs <;> ring
    have hdet_open : IsOpen ((fd.V_B ×ˢ c.target) ∩ {p | (Amat p).det ≠ 0}) :=
      hAmat_cont.isOpen_inter_preimage (fd.isOpen_V_B.prod c.open_target) isOpen_ne
    have hK : IsCompact (closure (setup.M.H.core i)) := (setup.M.H.compact i).1
    have hK_sub : ({setup.S.s} : Set setup.S.P.B) ×ˢ closure (setup.M.H.core i) ⊆
        (fd.V_B ×ˢ c.target) ∩ {p | (Amat p).det ≠ 0} := by
      rintro ⟨b, y⟩ ⟨hb, hy⟩
      rw [mem_singleton_iff] at hb; subst hb
      have hyt : y ∈ c.target := (setup.M.H.compact i).2 hy
      exact ⟨⟨fd.s_mem_V_B, hyt⟩, by show (Amat (setup.S.s, y)).det ≠ 0; rw [hAmat_id y hyt, Matrix.det_one]; exact one_ne_zero⟩
    obtain ⟨Vi, Wi, hVi_open, _, hs_Vi, hK_Wi, hprod_sub⟩ :=
      generalized_tube_lemma isCompact_singleton hK hdet_open hK_sub
    refine ⟨Vi ∩ fd.V_B, hVi_open.inter fd.isOpen_V_B, ⟨hs_Vi rfl, fd.s_mem_V_B⟩, inter_subset_right,
      fun b hb y hy => ?_⟩
    have hp_det : (Amat (b, y)).det ≠ 0 := (hprod_sub ⟨hb.1, hK_Wi hy⟩).2
    have hyt : y ∈ c.target := (setup.M.H.compact i).2 hy
    -- Matrix `Amat (b, y)` represents the map in `c`-coordinates, so `det ≠ 0` implies bijectivity!
    have hcoord_id2 : ∀ w : ℂ,
        mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) w) = w := fun w => by
      have hcs : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y :=
        ((setup.M.H.inv i).contMDiffAt (c.open_target.mem_nhds hyt)).mdifferentiableAt (by simp)
      have hc_m : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) :=
        ((setup.M.H.smooth i).contMDiffAt (c.open_source.mem_nhds (c.map_target hyt))).mdifferentiableAt
          (by simp)
      have hc_eq := mfderiv_comp (c.symm y) (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, PlaneCoord)) (I'' := 𝓘(ℝ, ℂ))
        (f := c) (g := c.symm) (by rwa [c.right_inv hyt]) hc_m
      have hev : c.symm ∘ c =ᶠ[𝓝 (c.symm y)] id := by
        filter_upwards [c.open_source.mem_nhds (c.map_target hyt)] with z hz; exact c.left_inv hz
      rw [hev.mfderiv_eq, mfderiv_id] at hc_eq
      have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) hc_eq.symm
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1
      rwa [c.right_inv hyt] at h1
    let Amap : ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun v => (1 / 2 : ℝ) • (v - pulledJ fd b (c.symm y) (setup.a.val.domain.curve.surface.j (c.symm y) v))
        map_add' := fun v₁ v₂ => by
          simp only [AN.NormalizingSurface.j_apply, mul_add, map_add]
          module
        map_smul' := fun r v => by
          simp only [AN.NormalizingSurface.j_apply, RingHom.id_apply]
          have h1 : Complex.I * (r • v) = r • (Complex.I * v) := by
            simp only [Complex.real_smul]; ring
          rw [h1, map_smul]
          simp only [Complex.real_smul]; ring }
    have hinj : Function.Injective Amap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      let u : PlaneCoord := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) v
      have hu_decomp : u = ∑ l : Fin 2, u l • planeDir l := by
        ext a; simp [planeDir, Fin.sum_univ_two]; fin_cases a <;> simp
      have hv_eq : v = ∑ l : Fin 2, u l • mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l) := by
        calc v = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y u := (hcoord_id2 v).symm
          _ = mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (∑ l : Fin 2, u l • planeDir l) := by
              rw [← hu_decomp]
          _ = ∑ l : Fin 2, u l • mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l) := by
              rw [map_sum]; exact Finset.sum_congr rfl fun l _ => map_smul _ _ _
      have hmul0 : (Amat (b, y)).mulVec u = 0 := by
        ext m
        have h0 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) (Amap v)) m = 0 := by
          rw [hv, map_zero]; rfl
        change (Amat (b, y)).mulVec u m = 0
        rw [← h0]
        -- Expand `mfderiv c (Amap v) m = ∑ l, Amat (b, y) m l * u l`
        have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y)
            (pulledJ fd b (c.symm y) (setup.a.val.domain.curve.surface.j (c.symm y) v)) m =
            ∑ l : Fin 2, (∑ k : Fin 2, pulledJMat fd i k (b, y) m * j0mat y l k) * u l := by
          conv_lhs => rw [hv_eq]
          have hj_sum : setup.a.val.domain.curve.surface.j (c.symm y)
              (∑ l : Fin 2, u l • mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l)) =
              ∑ l : Fin 2, u l • setup.a.val.domain.curve.surface.j (c.symm y)
                (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l)) := by
            simp only [AN.NormalizingSurface.j_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => mul_smul_comm (u l) Complex.I _
          rw [hj_sum, map_sum, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [map_smul, map_smul]
          change u l * _ = _ * u l
          rw [mul_comm]
          congr 1
          have hjl : j0mat y l = ∑ k : Fin 2, j0mat y l k • planeDir k := by
            ext a; simp [planeDir, Fin.sum_univ_two]; fin_cases a <;> simp
          have hback := hcoord_id2 (setup.a.val.domain.curve.surface.j (c.symm y)
            (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (planeDir l)))
          change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y (j0mat y l) = _ at hback
          conv_lhs => rw [← hback, hjl, map_sum, map_sum, map_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, map_smul, map_smul]
          change j0mat y l k * pulledJMat fd i k (b, y) m = _
          exact mul_comm _ _
        have hAmap_val : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y) (Amap v)) m =
            (1 / 2 : ℝ) * (u m - ∑ l : Fin 2,
              (∑ k : Fin 2, pulledJMat fd i k (b, y) m * j0mat y l k) * u l) := by
          simp only [Amap, LinearMap.coe_mk, AddHom.coe_mk, map_smul, map_sub]
          change (1 / 2 : ℝ) * (u m - mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, PlaneCoord) c (c.symm y)
            (pulledJ fd b (c.symm y) (setup.a.val.domain.curve.surface.j (c.symm y) v)) m) = _
          rw [h1]
        rw [hAmap_val]
        simp only [Matrix.mulVec, dotProduct, Amat, mul_assoc, ← Finset.mul_sum, sub_mul,
          Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ↓reduceIte]
      have hu0 : u = 0 := Matrix.eq_zero_of_mulVec_eq_zero hp_det hmul0
      have hv0 := hcoord_id2 v
      change mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) c.symm y u = v at hv0
      rw [← hv0, hu0, map_zero]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  choose Vi hVi_open hs_Vi hVi_sub hVi_bij using hchart_open
  refine ⟨fd.V_B ∩ ⋂ i : Fin setup.M.H.count, Vi i,
    fd.isOpen_V_B.inter (isOpen_iInter_of_finite hVi_open),
    ⟨fd.s_mem_V_B, mem_iInter.mpr hs_Vi⟩, inter_subset_left, fun b hb z => ?_⟩
  obtain ⟨i, hz_src, hz_core⟩ := setup.M.H.covers z
  have hz_eq : (setup.M.H.coord i).symm (setup.M.H.coord i z) = z :=
    (setup.M.H.coord i).left_inv hz_src
  simpa [hz_eq] using hVi_bij i b (mem_iInter.mp hb.2 i) (setup.M.H.coord i z) (subset_closure hz_core)

end PulledComplex

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
end
