import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.PulledComplex
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde.MovingPts
import ImplicitAtlas.Specs.Full.GW.SmoothOrientBanachCoreOpStages

/-!
# Pointwise Pulled-Back PDE Residual `rawOp` and Exact Algebraic / Zero-Set Equivalences

Given `fd : FibreDiffeo setup triv`, `mp : MovingPtsData fd`, and `hπ_smooth`:
1. Defines the pulled-back unprojected residual `unproj` (`dbarTerm + pertTerm`) and the projected
   transported section `rawOp fd mp b u e : NormalizedSections J a.domain a.u`.
2. Proves `rawOp_isForm : Form setup.a.val (rawOp fd mp b u e)`.
3. Proves `rawOp_central_eq_raw`: at `b = S.s`, `rawOp` equals `Vertical.raw ch.toCoordinates ch.φ`
   on `mp.U_pts`, which yields both `F_pde_zero` and `F_pde_vert`!
4. Proves `rawOp_eq_zero_iff_equation`: on the open base neighborhood `V_B_eq` where `proj01` is
   injective on `pulledJ`-antilinear forms, `rawOp = 0 ↔ t.Equation setup.S.input hx` for every
   nearby `GWTuple` with `t.pts ∈ mp.N_pts`.
-/

noncomputable section
open scoped Manifold ContDiff Topology BigOperators
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde

section RawOperator

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

/-- Moving intersection points pushed forward into `P.T` on the fibre over `b`. -/
def movedPts (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (b : setup.S.P.B) (u : setup.M.U) : Fin (∑ i, (α i).r) → setup.S.P.T :=
  fun k => fd.ψ b (mp.z_mov u k)

lemma movedPts_inFibreProduct (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    {b : setup.S.P.B} (hb : b ∈ fd.V_B) (u : setup.M.U) (z : setup.a.val.domain.curve.N) :
    setup.S.P.F.InFibreProduct 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
      𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (movedPts fd mp b u) (fd.ψ b z) := by
  refine ⟨(fd.fibre_smooth b hb _ (fd.proj_ψ b hb z)).1, fun k => ⟨?_, ?_⟩⟩
  · exact (fd.fibre_smooth b hb _ (fd.proj_ψ b hb (mp.z_mov u k))).1
  · unfold movedPts
    rw [fd.proj_ψ b hb (mp.z_mov u k), fd.proj_ψ b hb z]

/-- Pulled-back `∂̄_{j_b, J}` term on `N`. -/
def dbarTerm (fd : FibreDiffeo setup triv) (b : setup.S.P.B) (u : setup.M.U)
    (z : setup.a.val.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    TangentSpace 𝓘(ℝ, V) (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) :=
  AN.antilinearPart (pulledJ fd b z)
    (⇑(J.ac.endo (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z))))
    (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
      (fun q => vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν q)) z)) v

/-- Pulled-back perturbation term `ψ_b^* λ` on `N`. -/
def pertTerm (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (b : setup.S.P.B) (u : setup.M.U) (e : setup.M.E)
    (z : setup.a.val.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    TangentSpace 𝓘(ℝ, V) (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) := by
  classical
  exact if hb : b ∈ fd.V_B then
    setup.S.lam.value
      (setup.S.coeff.symm (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + e)))
      ⟨(movedPts fd mp b u, fd.ψ b z), movedPts_inFibreProduct fd mp hb u z⟩
      (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z))
      ⟨dψ fd b z v, dψ_mem_vertical fd hb z v⟩
  else 0

/-- Unprojected pulled-back residual `dbarTerm + pertTerm` on `N`. -/
def unprojRes (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (b : setup.S.P.B) (u : setup.M.U) (e : setup.M.E)
    (z : setup.a.val.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    TangentSpace 𝓘(ℝ, V) (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) :=
  dbarTerm fd b u z v + pertTerm fd mp b u e z v

/-- Projected and parallel-transported PDE section in `NormalizedSections J a.domain a.u`. -/
def rawOp (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (b : setup.S.P.B) (u : setup.M.U) (e : setup.M.E) :
    NormalizedSections J setup.a.val.domain setup.a.val.u :=
  fun z v =>
    setup.ch.toCoordinates.transport
      (setup.a.val.u (setup.a.val.domain.curve.ν z))
      (setup.M.ξ u (setup.a.val.domain.curve.ν z))
      (proj01 (setup := setup) z (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z))
        (unprojRes fd mp b u e z) v)

private lemma dbarTerm_add (fd : FibreDiffeo setup triv) (b : setup.S.P.B) (u : setup.M.U)
    (z : setup.a.val.domain.curve.N) (v₁ v₂ : TangentSpace 𝓘(ℝ, ℂ) z) :
    dbarTerm fd b u z (v₁ + v₂) = dbarTerm fd b u z v₁ + dbarTerm fd b u z v₂ := by
  unfold dbarTerm AN.antilinearPart
  simp only [map_add, smul_add]; abel

private lemma dbarTerm_smul (fd : FibreDiffeo setup triv) (b : setup.S.P.B) (u : setup.M.U)
    (z : setup.a.val.domain.curve.N) (r : ℝ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    dbarTerm fd b u z (r • v) = r • dbarTerm fd b u z v := by
  unfold dbarTerm AN.antilinearPart
  simp only [map_smul, smul_add, smul_comm (1 / 2 : ℝ) r]

private lemma pertTerm_add (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (b : setup.S.P.B) (u : setup.M.U) (e : setup.M.E)
    (z : setup.a.val.domain.curve.N) (v₁ v₂ : TangentSpace 𝓘(ℝ, ℂ) z) :
    pertTerm fd mp b u e z (v₁ + v₂) = pertTerm fd mp b u e z v₁ + pertTerm fd mp b u e z v₂ := by
  unfold pertTerm
  dsimp only
  split_ifs with hb
  · have hv : (⟨dψ fd b z (v₁ + v₂), dψ_mem_vertical fd hb z (v₁ + v₂)⟩ :
        setup.S.P.F.vertical _ _ (fd.ψ b z)) =
        ⟨dψ fd b z v₁, dψ_mem_vertical fd hb z v₁⟩ +
          ⟨dψ fd b z v₂, dψ_mem_vertical fd hb z v₂⟩ :=
      Subtype.ext (map_add (dψ fd b z) v₁ v₂)
    exact (congrArg (setup.S.lam.value
      (setup.S.coeff.symm (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + e)))
      ⟨(movedPts fd mp b u, fd.ψ b z), movedPts_inFibreProduct fd mp hb u z⟩
      (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z))) hv).trans (map_add _ _ _)
  · exact (add_zero 0).symm

private lemma pertTerm_smul (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (b : setup.S.P.B) (u : setup.M.U) (e : setup.M.E)
    (z : setup.a.val.domain.curve.N) (r : ℝ) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    pertTerm fd mp b u e z (r • v) = r • pertTerm fd mp b u e z v := by
  unfold pertTerm
  dsimp only
  split_ifs with hb
  · have hv : (⟨dψ fd b z (r • v), dψ_mem_vertical fd hb z (r • v)⟩ :
        setup.S.P.F.vertical _ _ (fd.ψ b z)) =
        r • ⟨dψ fd b z v, dψ_mem_vertical fd hb z v⟩ :=
      Subtype.ext (map_smul (dψ fd b z) r v)
    exact (congrArg (setup.S.lam.value
      (setup.S.coeff.symm (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + e)))
      ⟨(movedPts fd mp b u, fd.ψ b z), movedPts_inFibreProduct fd mp hb u z⟩
      (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z))) hv).trans (map_smul _ _ _)
  · exact (smul_zero r).symm

/-- `unprojRes fd mp b u e z` as an `ℝ`-linear map `ℂ →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) x_u`. -/
def unprojResLin (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (b : setup.S.P.B) (u : setup.M.U) (e : setup.M.E)
    (z : setup.a.val.domain.curve.N) :
    TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, V) (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) where
  toFun := unprojRes fd mp b u e z
  map_add' v₁ v₂ := by
    unfold unprojRes
    rw [dbarTerm_add, pertTerm_add]; abel
  map_smul' r v := by
    unfold unprojRes
    simp only [RingHom.id_apply, dbarTerm_smul, pertTerm_smul, smul_add]

lemma unprojRes_antilinear (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    {b : setup.S.P.B} (hb : b ∈ fd.V_B) (u : setup.M.U) (e : setup.M.E)
    (z : setup.a.val.domain.curve.N) (v : ℂ) :
    unprojRes fd mp b u e z (pulledJ fd b z v) =
      -J.ac.endo (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z))
        (unprojRes fd mp b u e z v) := by
  have hd : dbarTerm fd b u z (pulledJ fd b z v) =
      -J.ac.endo _ (dbarTerm fd b u z v) := by
    apply AN.isAntilinear_antilinearPart (J.ac.endo _).toLinearMap (J.ac.sq _)
    intro w
    rw [pulledJ_sq fd hπ_smooth hb z w, map_neg]
  have hp : pertTerm fd mp b u e z (pulledJ fd b z v) =
      -J.ac.endo _ (pertTerm fd mp b u e z v) := by
    simp only [pertTerm, hb, ↓reduceDIte]
    have h1 : (⟨dψ fd b z (pulledJ fd b z v), dψ_mem_vertical fd hb z (pulledJ fd b z v)⟩ :
        setup.S.P.F.vertical _ _ (fd.ψ b z)) =
        setup.S.P.geom.j (fd.ψ b z) (fd.fibre_smooth b hb _ (fd.proj_ψ b hb z)).1
          ⟨dψ fd b z v, dψ_mem_vertical fd hb z v⟩ :=
      Subtype.ext (dψ_pulledJ fd hπ_smooth hb z v)
    rw [h1]
    exact setup.S.lam.antilinear _ ⟨(movedPts fd mp b u, fd.ψ b z), movedPts_inFibreProduct fd mp hb u z⟩ _ _
  unfold unprojRes
  rw [hd, hp, map_add, neg_add]

/-- `rawOp fd mp b u e` is always a `j₀`-antilinear form (`Form setup.a.val`). -/
lemma rawOp_isForm (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (b : setup.S.P.B) (u : setup.M.U) (e : setup.M.E) :
    Form setup.a.val (rawOp fd mp b u e) := by
  intro z
  let L0 := unprojResLin fd mp b u e z
  let x_u := vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)
  let j0L : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) z := LinearMap.mulLeft ℝ Complex.I
  let P0 : TangentSpace 𝓘(ℝ, ℂ) z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) x_u :=
    (1 / 2 : ℝ) • (L0 + (J.ac.endo x_u).toLinearMap.comp (L0.comp j0L))
  let T := (setup.ch.toCoordinates.transport
    (setup.a.val.u (setup.a.val.domain.curve.ν z))
    (setup.M.ξ u (setup.a.val.domain.curve.ν z))).toLinearMap
  refine ⟨⟨T.comp P0, funext fun v => rfl⟩, fun v => ?_⟩
  unfold rawOp
  change setup.ch.toCoordinates.transport _ _ (proj01 (setup := setup) z x_u L0 _) = _
  rw [proj01_antilinear (setup := setup) z x_u L0 v, map_neg]
  unfold x_u vary
  rw [setup.ch.toCoordinates.complexLinear]
  rfl

/-- At the central fibre `b = S.s`, `rawOp` agrees identically with `Vertical.raw` on `mp.U_pts`! -/
lemma rawOp_central_eq_raw (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    {u : setup.M.U} (hu : u ∈ mp.U_pts) (e : setup.M.E) :
    rawOp fd mp setup.S.s u e =
      Vertical.raw setup.ch.toCoordinates setup.ch.φ
        (u, setup.M.coeff.symm setup.a.val.param + e) := by
  let s := setup.S.s
  have hs := fd.s_mem_V_B
  have hs_pts := mp.s_mem_V_B_pts
  obtain ⟨χ, hχ1, hχdom, hχpull⟩ := mp.chi_one
  funext z v
  unfold rawOp Vertical.raw
  congr 1
  -- Since `pulledJ fd s = surface.j`, `unprojRes` is already `j₀`-antilinear, so `proj01` is the identity!
  have hant0 : ∀ w, unprojRes fd mp s u e z (setup.a.val.domain.curve.surface.j z w) =
      -J.ac.endo _ (unprojRes fd mp s u e z w) := fun w => by
    rw [← pulledJ_central fd hπ_smooth z w]
    exact unprojRes_antilinear fd mp hπ_smooth hs u e z w
  have hproj_id : proj01 (setup := setup) z _ (unprojRes fd mp s u e z) v =
      unprojRes fd mp s u e z v := by
    have h0 := proj01_of_pulledJ_antilinear fd hs z _ (unprojResLin fd mp s u e z)
      (fun w => unprojRes_antilinear fd mp hπ_smooth hs u e z w) v
    let vc : ℂ := v
    have h1 : pulledJ fd s z (setup.a.val.domain.curve.surface.j z vc) = -vc := by
      rw [pulledJ_central fd hπ_smooth, setup.a.val.domain.curve.surface.j_sq]
    have h2 : (1 / 2 : ℝ) • (vc - pulledJ fd s z (setup.a.val.domain.curve.surface.j z vc)) = vc := by
      rw [h1, sub_neg_eq_add, ← two_smul ℝ vc, smul_smul]; norm_num
    exact h0.trans (by rw [h2]; rfl)
  rw [hproj_id]
  unfold unprojRes GW.residual
  dsimp only [Pi.add_apply]
  congr 1
  · -- `dbarTerm fd s u z v = normalizedDbar ... z v`
    unfold dbarTerm normalizedDbar curveDbar AN.antilinearPart
    rw [pulledJ_central fd hπ_smooth z v]
    rfl
  · -- `pertTerm fd mp s u e z v = ∑ i, (α i).pulled domain (vary u) (ch.φ u i) (M.coeff (e₀ + e) i) z v`
    let eS := setup.S.coeff.symm (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + e))
    let qpts := movedPts fd mp s u
    have hqpts_N : qpts ∈ mp.N_pts := mp.pts_mem_N_pts s hs_pts u hu
    have hqpts_ht : ∀ k, qpts k ∈ setup.S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∧ setup.S.P.F.proj (qpts k) = s := fun k =>
      ⟨(fd.fibre_smooth s hs _ (fd.proj_ψ s hs (mp.z_mov u k))).1, fd.proj_ψ s hs _⟩
    let φ : setup.a.val.domain.curve.N → (setup.S.P.geom.norm s).surface.carrier :=
      fun w => setup.S.P.norm s (setup.S.iso.lift w)
    have hφ_R : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ :=
      contMDiff_real_of_complex_gen
        ((setup.S.P.norm s).contMDiff.comp setup.S.iso.lift.contMDiff)
    have hψs : fd.ψ s = fun w => ((setup.S.P.geom.norm s).ν (φ w)).val := funext fun w =>
      (fd.ψ_central w).trans (centralEmb_eq_norm setup w)
    have hν_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))
        (fun w => ((setup.S.P.geom.norm s).ν w).val) (φ z) :=
      ((setup.S.P.geom.norm s).smooth (φ z)).mdifferentiableAt (by simp)
    have hφ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z := (hφ_R z).mdifferentiableAt (by simp)
    have hdψ_eq : dψ fd s z v =
        ((setup.S.P.geom.norm s).dν (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v)).val := by
      unfold dψ
      rw [hψs]
      have hc := mfderiv_comp z (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        (I'' := 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
        (f := φ) (g := fun w => ((setup.S.P.geom.norm s).ν w).val) hν_md hφ_md
      exact congrArg (fun L : ℂ →L[ℝ] TotalModel g (n + setup.S.stab.ℓ) => L v) hc
    have hpt_eq : fd.ψ s z = ((setup.S.P.geom.norm s).ν (φ z)).val := congrFun hψs z
    have hsm_pt : ((setup.S.P.geom.norm s).ν (φ z)).val ∈
        setup.S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) := by
      rw [← hpt_eq]; exact (fd.fibre_smooth s hs _ (fd.proj_ψ s hs z)).1
    -- Identify `pertTerm` with `setup.S.lam.pullback` at `φ z`, `dφ z v`.
    have hpert_eq_pull : pertTerm fd mp s u e z v =
        setup.S.lam.pullback eS s qpts hqpts_ht (φ z)
          (vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) := by
      simp only [pertTerm, AN.NodalPerturbation.pullback, hsm_pt, ↓reduceDIte]
      rw [dif_pos hs]
      let xpt := vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)
      have hcong : ∀ {p₁ p₂ : setup.S.P.T} (hp : p₁ = p₂)
          (h1 : setup.S.P.F.InFibreProduct _ _ qpts p₁)
          (h2 : setup.S.P.F.InFibreProduct _ _ qpts p₂)
          (w₁ : setup.S.P.F.vertical _ _ p₁) (w₂ : setup.S.P.F.vertical _ _ p₂),
          w₁.val = w₂.val →
          setup.S.lam.value eS ⟨(qpts, p₁), h1⟩ xpt w₁ =
            setup.S.lam.value eS ⟨(qpts, p₂), h2⟩ xpt w₂ := by
        rintro p₁ _ rfl h1 h2 w₁ w₂ hw
        have : w₁ = w₂ := Subtype.ext hw
        rw [this]
      exact hcong hpt_eq (movedPts_inFibreProduct fd mp hs u z) _
        ⟨dψ fd s z v, dψ_mem_vertical fd hs z v⟩
        ((setup.S.P.geom.norm s).dν (φ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v)) hdψ_eq
    rw [hpert_eq_pull, hχpull, hχ1 s hs_pts qpts hqpts_N, one_smul]
    unfold Slice.sum
    simp only [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    -- Compare `Slice.term qpts i eS s (φ z) x_u (dφ z v)` with `(α i).pulled domain (vary u) (ch.φ u i) (M.coeff ... i) z v`!
    unfold Slice.term ThickeningDatum.pulled ThickeningDatum.pulledForm
    dsimp only
    have hcoeff_eq : setup.S.coeff eS i =
        setup.M.coeff (setup.M.coeff.symm setup.a.val.param + e) i :=
      congrFun (setup.S.coeff.apply_symm_apply _) i
    -- Show `f ∘ φ = fun q => ch.φ u i (ν q)`!
    let f_S := fun q => setup.S.lifting qpts i ((setup.S.P.geom.norm s).ν q).val
    let g_ch := fun q => setup.ch.φ u i (setup.a.val.domain.curve.ν q)
    have hcomp_fg : f_S ∘ φ = g_ch := funext fun q => by
      have hq_emb : ((setup.S.P.geom.norm s).ν (φ q)).val = centralEmb setup q :=
        (centralEmb_eq_norm setup q).symm
      change setup.S.lifting qpts i ((setup.S.P.geom.norm s).ν (φ q)).val = _
      rw [hq_emb]
      exact mp.lift_eq_ch_φ u hu i (setup.a.val.domain.curve.ν q)
    have hf_val : f_S (φ z) = g_ch z := congrFun hcomp_fg z
    have hdw_eq : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) f_S (φ z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ z v) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) g_ch z v := by
      have hdom_i : (s, fun j => qpts (setup.S.index ⟨i, j⟩)) ∈ (setup.S.lift i).domain :=
        hχdom s qpts (by rw [hχ1 s hs_pts qpts hqpts_N]; exact one_ne_zero) i
      have hcomp_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) ∞ f_S := by
        have hall : ContMDiff 𝓘(ℝ, ℂ)
            ((ModelWithCorners.pi fun _ : Fin (α i).r => 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))).prod
              𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) ∞
            (fun q => (fun j => qpts (setup.S.index ⟨i, j⟩), ((setup.S.P.geom.norm s).ν q).val)) :=
          contMDiff_const.prod_mk (setup.S.P.geom.norm s).smooth
        refine (setup.S.lift i).smooth.comp_contMDiff hall fun q => ⟨?_, fun j => ?_⟩
        · rw [((setup.S.P.geom.norm s).ν q).property]; exact hdom_i
        · rw [(hqpts_ht _).2, ((setup.S.P.geom.norm s).ν q).property]
      have hf_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) f_S (φ z) :=
        (hcomp_sm (φ z)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp z (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        (I'' := 𝓘(ℝ, TotalModel g (n + (α i).r))) (f := φ) (g := f_S) hf_md hφ_md
      have hcong_m : ∀ {f₁ f₂ : setup.a.val.domain.curve.N → (α i).C}, f₁ = f₂ →
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) f₁ z v =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r)) f₂ z v := by
        rintro f₁ _ rfl; rfl
      exact (congrArg (fun L : ℂ →L[ℝ] TotalModel g (n + (α i).r) => L v) hc.symm).trans
        (hcong_m hcomp_fg)
    -- Now both `if` branches have identical condition and identical arguments!
    classical
    let xpt := vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)
    have hif_congr : ∀ {e₁ e₂ : (α i).E} (he : e₁ = e₂)
        {c₁ c₂ : (α i).C} (hc : c₁ = c₂)
        {w₁ w₂ : TotalModel g (n + (α i).r)} (hw : w₁ = w₂),
        (if h : c₁ ∈ (α i).family.regular ∧ w₁ ∈ (α i).family.vertical c₁ then
          (α i).lam e₁ ((α i).family.atRegular c₁ h.1) xpt ⟨w₁, h.2⟩ else 0) =
        (if h : c₂ ∈ (α i).family.regular ∧ w₂ ∈ (α i).family.vertical c₂ then
          (α i).lam e₂ ((α i).family.atRegular c₂ h.1) xpt ⟨w₂, h.2⟩ else 0) := by
      rintro e₁ _ rfl c₁ _ rfl w₁ _ rfl; rfl
    exact hif_congr hcoeff_eq hf_val hdw_eq

/-- Zero-set equivalence between `rawOp fd mp b u e = 0` and `t.Equation setup.S.input hx`
for any `b ∈ V_B_eq` (where `proj01` is injective on `pulledJ`-antilinear forms) and any nearby
`GWTuple` with `(fun k => (t.pts k).1) ∈ mp.N_pts`. -/
lemma rawOp_eq_zero_iff_equation (fd : FibreDiffeo setup triv) (mp : MovingPtsData fd)
    (hπ_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, ℂ) ∞ triv.π_N triv.W_T)
    {b : setup.S.P.B} (hb : b ∈ mp.V_B_pts)
    (hbij_A : ∀ z : setup.a.val.domain.curve.N,
      Function.Bijective (fun v : ℂ =>
        (1 / 2 : ℝ) • (v - pulledJ fd b z (setup.a.val.domain.curve.surface.j z v))))
    {u : setup.M.U} (hu : u ∈ mp.U_pts) (e : setup.M.E)
    (t : AN.GWTuple setup.S.input)
    (hbase : t.base = b)
    (hparam : setup.S.coeff t.param = setup.M.coeff (setup.M.coeff.symm setup.a.val.param + e))
    (hmap : ∀ z, t.map z = vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν (triv.π_N z.val)))
    (hpts_N : (fun k => (t.pts k).1) ∈ mp.N_pts)
    (hx : ∀ k, (t.pts k).1 ∈ setup.S.input.family.smoothLocus
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)))
    (hint : ∀ k, t.map (t.pts k) ∈ (setup.S.input.Dpt k).interior) :
    rawOp fd mp b u e = 0 ↔ t.Equation setup.S.input hx := by
  have hb_fd : b ∈ fd.V_B := mp.V_B_pts_sub hb
  -- Step 1: Uniqueness of `t.pts`: `(t.pts k).1 = movedPts fd mp b u k`.
  have hpts_eq : (fun k => (t.pts k).1) = movedPts fd mp b u := funext fun k =>
    mp.pts_unique b hb u hu (fun k => (t.pts k).1) hpts_N
      (fun k => (t.pts k).2.trans hbase)
      (fun k => by rw [← hmap (t.pts k)]; exact hint k) k
  -- Step 2: `rawOp = 0 ↔ ∀ z v, unprojRes fd mp b u e z v = 0`.
  have hraw_iff : rawOp fd mp b u e = 0 ↔ ∀ z v, unprojRes fd mp b u e z v = 0 := by
    constructor
    · intro h0 z v
      have h1 : rawOp fd mp b u e z (Classical.choose ((hbij_A z).2 v)) = 0 := by
        rw [h0]; rfl
      have h2 : proj01 (setup := setup) z _ (unprojResLin fd mp b u e z)
          (Classical.choose ((hbij_A z).2 v)) = 0 :=
        (setup.ch.toCoordinates.transport
          (setup.a.val.u (setup.a.val.domain.curve.ν z))
          (setup.M.ξ u (setup.a.val.domain.curve.ν z))).injective
          (by rw [map_zero]; exact h1)
      have h3 := proj01_of_pulledJ_antilinear fd hb_fd z _ (unprojResLin fd mp b u e z)
        (fun w => unprojRes_antilinear fd mp hπ_smooth hb_fd u e z w)
        (Classical.choose ((hbij_A z).2 v))
      have h4 : unprojRes fd mp b u e z
          ((1 / 2 : ℝ) • (Classical.choose ((hbij_A z).2 v) -
            pulledJ fd b z (setup.a.val.domain.curve.surface.j z (Classical.choose ((hbij_A z).2 v))))) = 0 :=
        h3.symm.trans h2
      have hspec : (1 / 2 : ℝ) • (Classical.choose ((hbij_A z).2 v) -
          pulledJ fd b z (setup.a.val.domain.curve.surface.j z (Classical.choose ((hbij_A z).2 v)))) =
          (v : ℂ) := Classical.choose_spec ((hbij_A z).2 v)
      rwa [hspec] at h4
    · intro hun
      funext z v
      unfold rawOp proj01
      simp only [hun, map_zero, add_zero, smul_zero, Pi.zero_apply]
  -- Step 3: Compare `t.Equation` on `(P.geom.norm t.base).surface` with `unprojRes` on `N`!
  subst hbase
  let θ : (setup.S.P.geom.norm t.base).surface.carrier → setup.a.val.domain.curve.N :=
    fun q => triv.π_N ((setup.S.P.geom.norm t.base).ν q).val
  have hθ_surj : Function.Surjective θ := fun z => by
    obtain ⟨q, hq⟩ := (setup.S.P.geom.norm t.base).onto ⟨fd.ψ t.base z, fd.proj_ψ t.base hb_fd z⟩
    exact ⟨q, by simp only [θ, hq, fd.π_N_ψ t.base hb_fd z]⟩
  have hres_eq : ∀ (q : (setup.S.P.geom.norm t.base).surface.carrier) (w : ℂ),
      t.residualSection setup.S.input hx q w =
        unprojRes fd mp t.base u e (θ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q w) := by
    intro q w
    have hmap_comp : (fun r => t.map ((setup.S.P.geom.norm t.base).ν r)) =
        (fun z => vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) ∘ θ :=
      funext fun r => hmap ((setup.S.P.geom.norm t.base).ν r)
    have hθ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q := by
      have hν_md := ((setup.S.P.geom.norm t.base).smooth q).mdifferentiableAt (by simp)
      have hW := (fd.fibre_smooth t.base hb_fd _ ((setup.S.P.geom.norm t.base).ν q).property).2
      have hπ_md := (hπ_smooth.contMDiffAt (triv.isOpen_W_T.mem_nhds hW)).mdifferentiableAt (by simp)
      exact hπ_md.comp q hν_md
    have hv_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
        (fun z => vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) (θ q) :=
      (setup.ch.toCoordinates.continuousRep u (mp.U_pts_sub hu) (θ q)).mdifferentiableAt le_rfl
    have hdm : ∀ w' : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
        (fun r => t.map ((setup.S.P.geom.norm t.base).ν r)) q w' =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
          (fun z => vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) (θ q)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q w') := fun w' => by
      have hcong_f : ∀ {f₁ f₂ : (setup.S.P.geom.norm t.base).surface.carrier → X}, f₁ = f₂ →
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f₁ q w' = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) f₂ q w' := by
        rintro f₁ _ rfl; rfl
      have hc := mfderiv_comp q (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, V))
        (f := θ) (g := fun z => vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z))
        hv_md hθ_md
      exact (hcong_f hmap_comp).trans (congrArg (fun L : ℂ →L[ℝ] V => L w') hc)
    have hint_j := (norm_proj_intertwines_j fd hπ_smooth hb_fd q).2 w
    -- Pullback of `S.lam` equals `pertTerm`:
    have hq_sm : ((setup.S.P.geom.norm t.base).ν q).val ∈
        setup.S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
          𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) :=
      (fd.fibre_smooth t.base hb_fd _ ((setup.S.P.geom.norm t.base).ν q).property).1
    have hψ_q : fd.ψ t.base (θ q) = ((setup.S.P.geom.norm t.base).ν q).val :=
      fd.ψ_π_N t.base hb_fd _ ((setup.S.P.geom.norm t.base).ν q).property
    have hdψ_q : dψ fd t.base (θ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q w) =
        ((setup.S.P.geom.norm t.base).dν q w).val := by
      have heq : (fun r => fd.ψ t.base (θ r)) = fun r => ((setup.S.P.geom.norm t.base).ν r).val :=
        funext fun r => fd.ψ_π_N t.base hb_fd _ ((setup.S.P.geom.norm t.base).ν r).property
      have hψ_md := (contMDiff_ψ_fibre fd hb_fd (θ q)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp q (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
        (I'' := 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) (f := θ) (g := fd.ψ t.base) hψ_md hθ_md
      have hc' := congrArg (fun L => L w) hc.symm
      change dψ fd t.base (θ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q w) =
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) (fun r => fd.ψ t.base (θ r)) q w at hc'
      have hcong_f : ∀ {f₁ f₂ : (setup.S.P.geom.norm t.base).surface.carrier → setup.S.P.T}, f₁ = f₂ →
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) f₁ q w =
            mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) f₂ q w := by
        rintro f₁ _ rfl; rfl
      exact hc'.trans (hcong_f heq)
    have hparam_eq : t.param =
        setup.S.coeff.symm (setup.M.coeff (setup.M.coeff.symm setup.a.val.param + e)) := by
      apply setup.S.coeff.injective
      rw [hparam, LinearEquiv.apply_symm_apply]
    have hpert : setup.S.lam.pullback t.param t.base (fun k => (t.pts k).1)
        (fun k => ⟨hx k, (t.pts k).2⟩) q (t.map ((setup.S.P.geom.norm t.base).ν q)) w =
        pertTerm fd mp t.base u e (θ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q w) := by
      simp only [AN.NodalPerturbation.pullback, hq_sm, ↓reduceDIte, pertTerm, hb_fd]
      have hcong : ∀ {e₁ e₂ : setup.S.E} (he : e₁ = e₂)
          {qs₁ qs₂ : Fin (∑ i, (α i).r) → setup.S.P.T} (hqs : qs₁ = qs₂)
          {p₁ p₂ : setup.S.P.T} (hp : p₁ = p₂)
          {x₁ x₂ : X} (hxpt : x₁ = x₂)
          (h1 : setup.S.P.F.InFibreProduct _ _ qs₁ p₁)
          (h2 : setup.S.P.F.InFibreProduct _ _ qs₂ p₂)
          (w₁ : setup.S.P.F.vertical _ _ p₁) (w₂ : setup.S.P.F.vertical _ _ p₂),
          w₁.val = w₂.val →
          setup.S.lam.value e₁ ⟨(qs₁, p₁), h1⟩ x₁ w₁ =
            setup.S.lam.value e₂ ⟨(qs₂, p₂), h2⟩ x₂ w₂ := by
        rintro e₁ _ rfl qs₁ _ rfl p₁ _ rfl x₁ _ rfl h1 h2 w₁ w₂ hw
        have : w₁ = w₂ := Subtype.ext hw
        rw [this]
      exact hcong hparam_eq hpts_eq hψ_q.symm (hmap _) _ _ _ _ hdψ_q.symm
    have hxq : t.map ((setup.S.P.geom.norm t.base).ν q) =
        vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν (θ q)) := hmap _
    have hdbar : AN.antilinearPart ((setup.S.P.geom.norm t.base).surface.j q)
        (⇑(J.ac.endo (t.map ((setup.S.P.geom.norm t.base).ν q))))
        (⇑(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun r => t.map ((setup.S.P.geom.norm t.base).ν r)) q)) w =
        dbarTerm fd t.base u (θ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q w) := by
      let Jfun : X → V → V := fun x b => J.ac.endo x b
      have halg : ∀ {x₁ x₂ : X} {a₁ a₂ b₁ b₂ : V}, x₁ = x₂ → a₁ = a₂ → b₁ = b₂ →
          (1 / 2 : ℝ) • (a₁ + Jfun x₁ b₁) = (1 / 2 : ℝ) • (a₂ + Jfun x₂ b₂) := by
        rintro _ _ _ _ _ _ rfl rfl rfl; rfl
      have hdm_j : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun r => t.map ((setup.S.P.geom.norm t.base).ν r)) q
            ((setup.S.P.geom.norm t.base).surface.j q w) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V)
            (fun z => vary setup.ch.toCoordinates u (setup.a.val.domain.curve.ν z)) (θ q)
            (pulledJ fd t.base (θ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q w)) :=
        (hdm ((setup.S.P.geom.norm t.base).surface.j q w)).trans (congrArg _ hint_j)
      exact halg hxq (hdm w) hdm_j
    unfold AN.GWTuple.residualSection AN.gwResidual unprojRes
    exact congrArg₂ (· + ·) hdbar hpert
  rw [hraw_iff, AN.GWTuple.equation_iff]
  constructor
  · intro hun q w
    rw [hres_eq q w]
    exact hun (θ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) θ q w)
  · intro heq z v
    obtain ⟨q, rfl⟩ := hθ_surj z
    obtain ⟨w, hw⟩ := (norm_proj_intertwines_j fd hπ_smooth hb_fd q).1.2 v
    rw [← hw, ← hres_eq q w]
    exact heq q w

end RawOperator

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Pde
end
