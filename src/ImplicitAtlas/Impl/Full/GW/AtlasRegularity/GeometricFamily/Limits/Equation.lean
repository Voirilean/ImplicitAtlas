import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits.Residual

/-! The limit of solutions solves the equation: convergence of the tangent
maps of the pre-glued graphs, of the nodal complex structure and of the
perturbation, and the resulting limit of the pointwise residual. -/

noncomputable section
open MeasureTheory Filter Metric Set
open scoped Manifold Topology ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.GW.AtlasFamily

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits

/-! ### Tangent maps of graph-like families -/

section TangentGraph

variable {S M EY : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
  [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace EY Y] [IsManifold 𝓘(ℝ,EY) ∞ Y]

local instance smoothOneEquation : IsManifold 𝓘(ℝ,EY) 1 Y :=
  IsManifold.of_le (I := 𝓘(ℝ,EY)) (M := Y) (m := 1) (n := ∞) (WithTop.coe_le_coe.2 le_top)

theorem tbundle_ext {x x' : Y} {v : TangentSpace 𝓘(ℝ,EY) x} {v' : TangentSpace 𝓘(ℝ,EY) x'}
    (h : x = x') (hv : (v : EY) = (v' : EY)) :
    (⟨x, v⟩ : TangentBundle 𝓘(ℝ,EY) Y) = ⟨x', v'⟩ := by
  subst h
  exact congrArg (Bundle.TotalSpace.mk' EY x) hv

/-- The tangent map of `y ↦ K (σ, y, f y)` converges when `σ` converges and
`f` converges pointwise with two bounded derivatives. -/
theorem tendsto_tangent_graph {K : S × PlaneCoord × M → Y} {U : Set (S × PlaneCoord × M)}
    (hU : IsOpen U) (hK : ContMDiffOn 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) ∞ K U)
    {σ : ℕ → S} {σ0 : S} (hσ : Tendsto σ atTop (𝓝 σ0)) {f : ℕ → PlaneCoord → M}
    {f0 : PlaneCoord → M} {y0 : PlaneCoord} (h0 : (σ0, y0, f0 y0) ∈ U) {r B : ℝ} (hr : 0 < r)
    (hb : ∀ᶠ n in atTop, Bounded2 (f n) (ball y0 r) B)
    (hp : ∀ y ∈ ball y0 r, Tendsto (fun n => f n y) atTop (𝓝 (f0 y))) (a : PlaneCoord) :
    Tendsto (fun n => (⟨K (σ n, y0, f n y0),
        mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EY) (fun y => K (σ n, y, f n y)) y0 a⟩ :
          TangentBundle 𝓘(ℝ,EY) Y)) atTop
      (𝓝 ⟨K (σ0, y0, f0 y0),
        mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EY) (fun y => K (σ0, y, f0 y)) y0 a⟩) := by
  have hy0 : y0 ∈ ball y0 r := mem_ball_self hr
  have hd : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r, DifferentiableAt ℝ (f n) y :=
    hb.mono fun n hn y hy => (hn.1 y hy).differentiableAt (by norm_num)
  have hL : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r,
      ‖fderiv ℝ (f n) y - fderiv ℝ (f n) y0‖ ≤ max B 0 * ‖y - y0‖ :=
    hb.mono fun n hn y hy => (hn.mono subset_rfl (le_max_left _ _)).fderiv_lipschitz
      (convex_ball _ _) hy hy0
  obtain ⟨L, hLt, hLd⟩ := hasFDerivAt_of_tendsto_bounded hr (le_max_right B 0) hd hL hp
  have hpt : Tendsto (fun n => (σ n, y0, f n y0)) atTop (𝓝 (σ0, y0, f0 y0)) :=
    hσ.prod_mk_nhds (tendsto_const_nhds.prod_mk_nhds (hp y0 hy0))
  have hmem : ∀ᶠ n in atTop, (σ n, y0, f n y0) ∈ U := hpt.eventually (hU.mem_nhds h0)
  have chain : ∀ (s : S) (h : PlaneCoord → M) (h' : PlaneCoord →L[ℝ] M), HasFDerivAt h h' y0 →
      (s, y0, h y0) ∈ U →
      (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EY) (fun y => K (s, y, h y)) y0 a : EY) =
        mfderiv 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) K (s, y0, h y0) (0, a, h' a) := by
    intro s h h' hh hm
    have hι : HasFDerivAt (fun y => (s, y, h y))
        ((0 : PlaneCoord →L[ℝ] S).prod ((ContinuousLinearMap.id ℝ PlaneCoord).prod h')) y0 :=
      (hasFDerivAt_const s y0).prod ((hasFDerivAt_id y0).prod hh)
    have hKd : MDifferentiableAt 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) K (s, y0, h y0) :=
      (hK.contMDiffAt (hU.mem_nhds hm)).mdifferentiableAt (by exact_mod_cast le_top)
    have hc := mfderiv_comp (I := 𝓘(ℝ,PlaneCoord)) y0 (f := fun y => (s, y, h y)) hKd
      hι.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hι.fderiv] at hc
    exact DFunLike.congr_fun hc a
  have hV : Tendsto (fun n => (⟨(σ n, y0, f n y0), (0, a, fderiv ℝ (f n) y0 a)⟩ :
      TangentBundle 𝓘(ℝ,S × PlaneCoord × M) (S × PlaneCoord × M))) atTop
      (𝓝 ⟨(σ0, y0, f0 y0), (0, a, L a)⟩) := by
    have h : Tendsto (fun n => (((σ n, y0, f n y0), (0, a, fderiv ℝ (f n) y0 a)) :
        ModelProd (S × PlaneCoord × M) (S × PlaneCoord × M))) atTop
        (𝓝 (((σ0, y0, f0 y0), (0, a, L a)))) :=
      hpt.prod_mk_nhds (tendsto_const_nhds.prod_mk_nhds (tendsto_const_nhds.prod_mk_nhds
        (((ContinuousLinearMap.apply ℝ M a).continuous.tendsto _).comp hLt)))
    exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,S × PlaneCoord × M)).symm.continuous.tendsto
      _).comp h
  have hT := hK.continuousOn_tangentMapWithin (by exact_mod_cast le_top) hU.uniqueMDiffOn
  have htm : ∀ t ∈ U, ∀ z : S × PlaneCoord × M,
      tangentMapWithin 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) K U ⟨t, z⟩ =
        ⟨K t, mfderiv 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) K t z⟩ := by
    intro t ht z
    show (⟨K t, mfderivWithin 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) K U t z⟩ :
      TangentBundle 𝓘(ℝ,EY) Y) = _
    rw [mfderivWithin_of_isOpen hU ht]
  have hVw := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    (s := Bundle.TotalSpace.proj ⁻¹' U) _ hV hmem
  have hlim := (hT (⟨(σ0, y0, f0 y0), (0, a, L a)⟩ :
    TangentBundle 𝓘(ℝ,S × PlaneCoord × M) (S × PlaneCoord × M)) h0).tendsto.comp hVw
  have e0 : (⟨K (σ0, y0, f0 y0),
      mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EY) (fun y => K (σ0, y, f0 y)) y0 a⟩ :
        TangentBundle 𝓘(ℝ,EY) Y) =
      tangentMapWithin 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) K U
        ⟨(σ0, y0, f0 y0), (0, a, L a)⟩ := by
    rw [htm _ h0]
    exact tbundle_ext rfl (chain σ0 f0 L hLd h0)
  rw [e0]
  refine hlim.congr' ?_
  filter_upwards [hmem, hd] with n hn hdn
  dsimp only [Function.comp_apply]
  rw [htm _ hn]
  exact tbundle_ext rfl (chain (σ n) (f n) _ (hdn y0 hy0).hasFDerivAt hn).symm

/-- The limit graph map in `tendsto_tangent_graph` is differentiable. -/
theorem mdifferentiableAt_graph_limit {K : S × PlaneCoord × M → Y} {U : Set (S × PlaneCoord × M)}
    (hU : IsOpen U) (hK : ContMDiffOn 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) ∞ K U)
    {σ0 : S} {f : ℕ → PlaneCoord → M} {f0 : PlaneCoord → M} {y0 : PlaneCoord}
    (h0 : (σ0, y0, f0 y0) ∈ U) {r B : ℝ} (hr : 0 < r)
    (hb : ∀ᶠ n in atTop, Bounded2 (f n) (ball y0 r) B)
    (hp : ∀ y ∈ ball y0 r, Tendsto (fun n => f n y) atTop (𝓝 (f0 y))) :
    MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EY) (fun y => K (σ0, y, f0 y)) y0 := by
  have hy0 : y0 ∈ ball y0 r := mem_ball_self hr
  have hd : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r, DifferentiableAt ℝ (f n) y :=
    hb.mono fun n hn y hy => (hn.1 y hy).differentiableAt (by norm_num)
  have hL : ∀ᶠ n in atTop, ∀ y ∈ ball y0 r,
      ‖fderiv ℝ (f n) y - fderiv ℝ (f n) y0‖ ≤ max B 0 * ‖y - y0‖ :=
    hb.mono fun n hn y hy => (hn.mono subset_rfl (le_max_left _ _)).fderiv_lipschitz
      (convex_ball _ _) hy hy0
  obtain ⟨L, -, hLd⟩ := hasFDerivAt_of_tendsto_bounded hr (le_max_right B 0) hd hL hp
  have hι : HasFDerivAt (fun y => (σ0, y, f0 y))
      ((0 : PlaneCoord →L[ℝ] S).prod ((ContinuousLinearMap.id ℝ PlaneCoord).prod L)) y0 :=
    (hasFDerivAt_const σ0 y0).prod ((hasFDerivAt_id y0).prod hLd)
  have hKd : MDifferentiableAt 𝓘(ℝ,S × PlaneCoord × M) 𝓘(ℝ,EY) K (σ0, y0, f0 y0) :=
    (hK.contMDiffAt (hU.mem_nhds h0)).mdifferentiableAt (by exact_mod_cast le_top)
  exact hKd.comp (I := 𝓘(ℝ,PlaneCoord)) y0 hι.differentiableAt.mdifferentiableAt

/-- The same for a smooth family of parametrizations of the source. -/
theorem tendsto_source {Φ : S × PlaneCoord → Y} {O : Set (S × PlaneCoord)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ,S × PlaneCoord) 𝓘(ℝ,EY) ∞ Φ O) {p : ℕ → S} {q : S}
    (hp : Tendsto p atTop (𝓝 q)) {y0 : PlaneCoord} (h0 : (q, y0) ∈ O) (a : PlaneCoord) :
    Tendsto (fun n => (⟨Φ (p n, y0),
        mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EY) (fun y => Φ (p n, y)) y0 a⟩ :
          TangentBundle 𝓘(ℝ,EY) Y)) atTop
      (𝓝 ⟨Φ (q, y0), mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EY) (fun y => Φ (q, y)) y0 a⟩) := by
  have hs : ContDiff ℝ ∞ (fun t : S × PlaneCoord × ℝ => (t.1, t.2.1)) :=
    contDiff_fst.prod (contDiff_fst.comp contDiff_snd)
  refine tendsto_tangent_graph (M := ℝ) (K := fun t : S × PlaneCoord × ℝ => Φ (t.1, t.2.1))
    (U := (fun t : S × PlaneCoord × ℝ => (t.1, t.2.1)) ⁻¹' O) (hO.preimage hs.continuous)
    (hΦ.comp hs.contMDiff.contMDiffOn subset_rfl) hp (f := fun _ _ => 0) (f0 := fun _ => 0)
    h0 (r := 1) (B := 0) one_pos (Eventually.of_forall fun _ => ?_)
    (fun _ _ => tendsto_const_nhds) a
  have h1 : fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) = fun _ => 0 := by
    funext y
    exact fderiv_const_apply 0
  refine ⟨fun _ _ => contDiffAt_const, fun y _ => ?_, fun y _ => ?_⟩
  · show ‖fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ)) y‖ ≤ 0
    rw [h1]
    simp
  · show ‖fderiv ℝ (fderiv ℝ (fun _ : PlaneCoord => (0 : ℝ))) y‖ ≤ 0
    rw [h1, fderiv_const_apply]
    exact (norm_zero (E := PlaneCoord →L[ℝ] PlaneCoord →L[ℝ] ℝ)).le

end TangentGraph

/-! ### The nodal source and the perturbation -/

section Surface

variable {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C] {m : ℕ}
  {F : NodalCurveFamily Mbar C m} {EM EC : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [ChartedSpace EM Mbar] [ChartedSpace EC C]
  [IsManifold 𝓘(ℝ,EC) ∞ C] (G : NodalGeometry F 𝓘(ℝ,EM) 𝓘(ℝ,EC))
  {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]

local instance smoothOneSurface : IsManifold 𝓘(ℝ,EC) 1 C :=
  IsManifold.of_le (I := 𝓘(ℝ,EC)) (M := C) (m := 1) (n := ∞) (WithTop.coe_le_coe.2 le_top)

theorem tendsto_surface {Φ : S × PlaneCoord → C} {O : Set (S × PlaneCoord)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ,S × PlaneCoord) 𝓘(ℝ,EC) ∞ Φ O) {p : ℕ → S} {q : S}
    (hp : Tendsto p atTop (𝓝 q)) {y0 : PlaneCoord} (h0 : (q, y0) ∈ O)
    {s : ℕ → Mbar} {s0 : Mbar} {φ : ∀ n, PlaneCoord → (G.norm (s n)).surface.carrier}
    {φ0 : PlaneCoord → (G.norm s0).surface.carrier}
    (hφ : ∀ᶠ n in atTop, MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0)
    (hφ0 : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0)
    (hΦn : ∀ᶠ n in atTop,
      (fun y => Φ (p n, y)) =ᶠ[𝓝 y0] fun y => ((G.norm (s n)).ν (φ n y)).val)
    (hΦ0 : (fun y => Φ (q, y)) =ᶠ[𝓝 y0] fun y => ((G.norm s0).ν (φ0 y)).val)
    (a : PlaneCoord) :
    Tendsto (fun n => (⟨((G.norm (s n)).ν (φ n y0)).val,
        ((G.norm (s n)).dν (φ n y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 a)).val⟩ :
          TangentBundle 𝓘(ℝ,EC) C)) atTop
      (𝓝 ⟨((G.norm s0).ν (φ0 y0)).val,
        ((G.norm s0).dν (φ0 y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 a)).val⟩) := by
  have key : ∀ (s : Mbar) (ψ : PlaneCoord → (G.norm s).surface.carrier) (r : S),
      MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ψ y0 →
      (fun y => Φ (r, y)) =ᶠ[𝓝 y0] (fun y => ((G.norm s).ν (ψ y)).val) →
      (⟨Φ (r, y0), mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,EC) (fun y => Φ (r, y)) y0 a⟩ :
          TangentBundle 𝓘(ℝ,EC) C) =
        ⟨((G.norm s).ν (ψ y0)).val,
          ((G.norm s).dν (ψ y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ψ y0 a)).val⟩ := by
    intro s ψ r hψ h
    refine tbundle_ext h.eq_of_nhds ?_
    rw [h.mfderiv_eq]
    have hν : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,EC) (fun z => ((G.norm s).ν z).val) (ψ y0) :=
      ((G.norm s).smooth _).mdifferentiableAt (by exact_mod_cast le_top)
    exact DFunLike.congr_fun (mfderiv_comp (I' := 𝓘(ℝ,ℂ)) y0 hν hψ) a
  rw [← key s0 φ0 q hφ0 hΦ0]
  refine (tendsto_source hO hΦ hp h0 a).congr' ?_
  filter_upwards [hφ, hΦn] with n h1 h2
  exact key (s n) (φ n) (p n) h1 h2

/-- The preimage of the rotated tangent vector converges. -/
theorem tendsto_rotation [FiniteDimensional ℝ EC]
    {Φ : S × PlaneCoord → C} {O : Set (S × PlaneCoord)} (hO : IsOpen O)
    (hΦ : ContMDiffOn 𝓘(ℝ,S × PlaneCoord) 𝓘(ℝ,EC) ∞ Φ O) {p : ℕ → S} {q : S}
    (hp : Tendsto p atTop (𝓝 q)) {y0 : PlaneCoord} (h0 : (q, y0) ∈ O)
    (hreg : Φ (q, y0) ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC))
    {s : ℕ → Mbar} {s0 : Mbar} {φ : ∀ n, PlaneCoord → (G.norm (s n)).surface.carrier}
    {φ0 : PlaneCoord → (G.norm s0).surface.carrier}
    (hφ : ∀ᶠ n in atTop, MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0)
    (hφ0 : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0)
    (hΦn : ∀ᶠ n in atTop,
      (fun y => Φ (p n, y)) =ᶠ[𝓝 y0] fun y => ((G.norm (s n)).ν (φ n y)).val)
    (hΦ0 : (fun y => Φ (q, y)) =ᶠ[𝓝 y0] fun y => ((G.norm s0).ν (φ0 y)).val)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0))
    (a : PlaneCoord) {b : ℕ → PlaneCoord} {b0 : PlaneCoord}
    (hb : ∀ᶠ n in atTop, mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 (b n) =
      (G.norm (s n)).surface.j (φ n y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 a))
    (hb0 : mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 b0 =
      (G.norm s0).surface.j (φ0 y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 a)) :
    Tendsto b atTop (𝓝 b0) := by
  obtain ⟨gj, hgj, hgv⟩ := G.smooth_j
  have key : ∀ (s : Mbar) (z : (G.norm s).surface.carrier) (u : TangentSpace 𝓘(ℝ,ℂ) z),
      ((G.norm s).ν z).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) →
      gj ⟨((G.norm s).ν z).val, ((G.norm s).dν z u).val⟩ =
        ⟨((G.norm s).ν z).val, ((G.norm s).dν z ((G.norm s).surface.j z u)).val⟩ := by
    intro s z u h
    rw [hgv _ h ((G.norm s).dν z u), G.compatible s z h u]
  have ha := tendsto_surface G hO hΦ hp h0 hφ hφ0 hΦn hΦ0 a
  have hreg0 : ((G.norm s0).ν (φ0 y0)).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) :=
    hΦ0.eq_of_nhds ▸ hreg
  have hcs : ∀ᶠ n in atTop,
      ((G.norm (s n)).ν (φ n y0)).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) :=
    (((FiberBundle.continuous_proj EC (TangentSpace 𝓘(ℝ,EC))).tendsto _).comp ha).eventually
      (G.open_smooth.mem_nhds hreg0)
  have hg0 := (hgj.continuousOn (⟨((G.norm s0).ν (φ0 y0)).val,
      ((G.norm s0).dν (φ0 y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 a)).val⟩ :
        TangentBundle 𝓘(ℝ,EC) C)
    ⟨hreg0, ((G.norm s0).dν (φ0 y0) _).property⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha
        (hcs.mono fun n h => ⟨h, ((G.norm (s n)).dν (φ n y0) _).property⟩))
  rw [key _ _ _ hreg0, ← hb0] at hg0
  have hw : Tendsto (fun n => (⟨((G.norm (s n)).ν (φ n y0)).val,
      ((G.norm (s n)).dν (φ n y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 (b n))).val⟩ :
        TangentBundle 𝓘(ℝ,EC) C)) atTop
      (𝓝 ⟨((G.norm s0).ν (φ0 y0)).val,
        ((G.norm s0).dν (φ0 y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 b0)).val⟩) := by
    refine hg0.congr' ?_
    filter_upwards [hcs, hb] with n h1 h2
    dsimp only [Function.comp_apply]
    rw [key _ _ _ h1, ← h2]
  set e := trivializationAt EC (TangentSpace 𝓘(ℝ,EC)) ((G.norm s0).ν (φ0 y0)).val
  let A : ℕ → PlaneCoord →L[ℝ] EC := fun n => LinearMap.toContinuousLinearMap
    (((e.continuousLinearMapAt ℝ ((G.norm (s n)).ν (φ n y0)).val).toLinearMap).comp
      (((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EC) (fun z => ((G.norm (s n)).ν z).val) (φ n y0)).toLinearMap).comp
        (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0).toLinearMap))
  let A0 : PlaneCoord →L[ℝ] EC := LinearMap.toContinuousLinearMap
    (((e.continuousLinearMapAt ℝ ((G.norm s0).ν (φ0 y0)).val).toLinearMap).comp
      (((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,EC) (fun z => ((G.norm s0).ν z).val) (φ0 y0)).toLinearMap).comp
        (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0).toLinearMap))
  have hA : Tendsto A atTop (𝓝 A0) := tendsto_clm_of_apply fun v =>
    triv_tendsto (tendsto_surface G hO hΦ hp h0 hφ hφ0 hΦn hΦ0 v)
  have hbase : ((G.norm s0).ν (φ0 y0)).val ∈ e.baseSet :=
    mem_baseSet_trivializationAt EC (TangentSpace 𝓘(ℝ,EC)) _
  have hA0 : Function.Injective A0 := by
    intro x y h
    exact hinj ((G.norm s0).immersion (φ0 y0) (triv_injective hbase h))
  exact tendsto_solve hA hA0 (triv_tendsto hw)

variable {EX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] [TopologicalSpace X]
  [ChartedSpace EX X] [IsManifold 𝓘(ℝ,EX) ∞ X] {J : AlmostComplexStructure 𝓘(ℝ,EX) X}
  {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance smoothOneTarget : IsManifold 𝓘(ℝ,EX) 1 X :=
  IsManifold.of_le (I := 𝓘(ℝ,EX)) (M := X) (m := 1) (n := ∞) (WithTop.coe_le_coe.2 le_top)

/-- The pulled-back perturbation converges in all of its slots. -/
theorem tendsto_lambda (L : NodalPerturbation G J r E) {κ : ℕ → E} {κ0 : E}
    (hκ : Tendsto κ atTop (𝓝 κ0)) {s : ℕ → Mbar} {s0 : Mbar} {t : ℕ → Fin r → C}
    {t0 : Fin r → C} (htt : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (t0 i)))
    (ht : ∀ n i, t n i ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) ∧ F.proj (t n i) = s n)
    (ht0 : ∀ i, t0 i ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) ∧ F.proj (t0 i) = s0)
    {z : ∀ n, (G.norm (s n)).surface.carrier} {z0 : (G.norm s0).surface.carrier}
    {v : ∀ n, TangentSpace 𝓘(ℝ,ℂ) (z n)} {v0 : TangentSpace 𝓘(ℝ,ℂ) z0}
    (hv : Tendsto (fun n => (⟨((G.norm (s n)).ν (z n)).val, ((G.norm (s n)).dν (z n) (v n)).val⟩ :
        TangentBundle 𝓘(ℝ,EC) C)) atTop
      (𝓝 ⟨((G.norm s0).ν z0).val, ((G.norm s0).dν z0 v0).val⟩))
    (h0 : ((G.norm s0).ν z0).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC))
    {x : ℕ → X} {x0 : X} (hx : Tendsto x atTop (𝓝 x0)) :
    Tendsto (fun n => (trivializationAt EX (TangentSpace 𝓘(ℝ,EX)) x0).continuousLinearMapAt ℝ
        (x n) (L.pullback (κ n) (s n) (t n) (ht n) (z n) (x n) (v n))) atTop
      (𝓝 ((trivializationAt EX (TangentSpace 𝓘(ℝ,EX)) x0).continuousLinearMapAt ℝ x0
        (L.pullback κ0 s0 t0 ht0 z0 x0 v0))) := by
  have hlin : ∀ (k : E) (s : Mbar) (t : Fin r → C)
      (ht : ∀ i, t i ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) ∧ F.proj (t i) = s)
      (z : (G.norm s).surface.carrier) (x : X) (v : TangentSpace 𝓘(ℝ,ℂ) z),
      L.pullback k s t ht z x v = ∑ i, (Module.finBasis ℝ E).repr k i •
        L.pullback (Module.finBasis ℝ E i) s t ht z x v := by
    intro k s t ht z x v
    unfold NodalPerturbation.pullback
    dsimp only
    by_cases hc : ((G.norm s).ν z).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC)
    · simp only [dif_pos hc]
      conv_lhs => rw [← (Module.finBasis ℝ E).sum_repr k]
      simp only [map_sum, _root_.map_smul, Finset.sum_apply, Pi.smul_apply,
        LinearMap.sum_apply, LinearMap.smul_apply]
    · simp only [dif_neg hc, smul_zero, Finset.sum_const_zero]
  have hcs : ∀ᶠ n in atTop,
      ((G.norm (s n)).ν (z n)).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) :=
    (((FiberBundle.continuous_proj EC (TangentSpace 𝓘(ℝ,EC))).tendsto _).comp hv).eventually
      (G.open_smooth.mem_nhds h0)
  have hvec : ∀ k : E, Tendsto (fun n => (⟨x n,
        L.pullback k (s n) (t n) (ht n) (z n) (x n) (v n)⟩ : TangentBundle 𝓘(ℝ,EX) X)) atTop
      (𝓝 ⟨x0, L.pullback k s0 t0 ht0 z0 x0 v0⟩) := by
    intro k
    obtain ⟨gk, hgk, hgv⟩ := L.smooth k
    have hfp : ∀ (s : Mbar) (t : Fin r → C)
        (ht : ∀ i, t i ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) ∧ F.proj (t i) = s)
        (z : (G.norm s).surface.carrier),
        ((G.norm s).ν z).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) →
        F.InFibreProduct 𝓘(ℝ,EM) 𝓘(ℝ,EC) t ((G.norm s).ν z).val :=
      fun s t ht z hc => ⟨hc, fun i => ⟨(ht i).1, (ht i).2.trans
        (show F.proj ((G.norm s).ν z).val = s from ((G.norm s).ν z).property).symm⟩⟩
    have hpb : ∀ (s : Mbar) (t : Fin r → C)
        (ht : ∀ i, t i ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) ∧ F.proj (t i) = s)
        (z : (G.norm s).surface.carrier) (x : X) (v : TangentSpace 𝓘(ℝ,ℂ) z),
        ((G.norm s).ν z).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) →
        gk (t, ⟨((G.norm s).ν z).val, ((G.norm s).dν z v).val⟩, x) =
          ⟨x, L.pullback k s t ht z x v⟩ := by
      intro s t ht z x v hc
      rw [hgv t _ (hfp s t ht z hc) x ((G.norm s).dν z v)]
      unfold NodalPerturbation.pullback
      dsimp only
      rw [dif_pos hc]
    have hP : Tendsto (fun n => ((t n, (⟨((G.norm (s n)).ν (z n)).val,
          ((G.norm (s n)).dν (z n) (v n)).val⟩ : TangentBundle 𝓘(ℝ,EC) C), x n) :
            (Fin r → C) × TangentBundle 𝓘(ℝ,EC) C × X)) atTop
        (𝓝 (t0, ⟨((G.norm s0).ν z0).val, ((G.norm s0).dν z0 v0).val⟩, x0)) :=
      (tendsto_pi_nhds.2 htt).prod_mk_nhds (hv.prod_mk_nhds hx)
    have hlim := (hgk.continuousOn (t0, (⟨((G.norm s0).ν z0).val,
          ((G.norm s0).dν z0 v0).val⟩ : TangentBundle 𝓘(ℝ,EC) C), x0)
      ⟨hfp s0 t0 ht0 z0 h0, ((G.norm s0).dν z0 v0).property⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hP
          (hcs.mono fun n h => ⟨hfp (s n) (t n) (ht n) (z n) h,
            ((G.norm (s n)).dν (z n) (v n)).property⟩))
    rw [hpb s0 t0 ht0 z0 x0 v0 h0] at hlim
    refine hlim.congr' (hcs.mono fun n hn => ?_)
    exact hpb (s n) (t n) (ht n) (z n) (x n) (v n) hn
  have hcoef : ∀ i, Tendsto (fun n => (Module.finBasis ℝ E).repr (κ n) i) atTop
      (𝓝 ((Module.finBasis ℝ E).repr κ0 i)) := fun i =>
    (((Module.finBasis ℝ E).coord i).continuous_of_finiteDimensional.tendsto κ0).comp hκ
  have hsum := tendsto_finset_sum Finset.univ fun i _ =>
    (hcoef i).smul (triv_tendsto (hvec (Module.finBasis ℝ E i)))
  rw [hlin κ0, map_sum]
  simp only [_root_.map_smul]
  refine hsum.congr fun n => ?_
  rw [hlin (κ n), map_sum]
  simp only [_root_.map_smul]

end Surface

/-! ### The limit of the residual -/

variable {I : Context} {g : G I}

local instance vfinEquation (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

local instance manifoldEquation (I : Context) : IsManifold 𝓘(ℝ,I.V) ∞ I.X := I.J.ac.manifold

local instance manifoldOneEquation (I : Context) : IsManifold 𝓘(ℝ,I.V) 1 I.X :=
  IsManifold.of_le (I := 𝓘(ℝ,I.V)) (M := I.X) (m := 1) (n := ∞) (WithTop.coe_le_coe.2 le_top)

/-- Pointwise passage to the limit in the Gromov-Witten equation, in planar
source coordinates. -/
theorem limit_residual (hg : g.Good)
    {Mbar C : Type} [TopologicalSpace Mbar] [TopologicalSpace C] {m : ℕ}
    {F : NodalCurveFamily Mbar C m} {EM EC : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [NormedAddCommGroup EC] [NormedSpace ℝ EC] [FiniteDimensional ℝ EC] [ChartedSpace EM Mbar]
    [ChartedSpace EC C] [IsManifold 𝓘(ℝ,EC) ∞ C] (G : NodalGeometry F 𝓘(ℝ,EM) 𝓘(ℝ,EC))
    {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : NodalPerturbation G I.J.ac r E)
    {S : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] {p : ℕ → S} {q : S}
    (hp : Tendsto p atTop (𝓝 q)) {Φ : S × PlaneCoord → C} {O : Set (S × PlaneCoord)}
    (hO : IsOpen O) (hΦ : ContMDiffOn 𝓘(ℝ,S × PlaneCoord) 𝓘(ℝ,EC) ∞ Φ O)
    {y0 : PlaneCoord} (h0 : (q, y0) ∈ O)
    (hreg : Φ (q, y0) ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC))
    {s : ℕ → Mbar} {s0 : Mbar} {φ : ∀ n, PlaneCoord → (G.norm (s n)).surface.carrier}
    {φ0 : PlaneCoord → (G.norm s0).surface.carrier}
    (hφ : ∀ᶠ n in atTop, MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 ∧
      Function.Surjective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0))
    (hφ0 : MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 ∧
      Function.Bijective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0))
    (hΦn : ∀ᶠ n in atTop,
      (fun y => Φ (p n, y)) =ᶠ[𝓝 y0] fun y => ((G.norm (s n)).ν (φ n y)).val)
    (hΦ0 : (fun y => Φ (q, y)) =ᶠ[𝓝 y0] fun y => ((G.norm s0).ν (φ0 y)).val)
    {κ : ℕ → E} {κ0 : E} (hκ : Tendsto κ atTop (𝓝 κ0)) {t : ℕ → Fin r → C} {t0 : Fin r → C}
    (htt : ∀ i, Tendsto (fun n => t n i) atTop (𝓝 (t0 i)))
    (ht : ∀ n i, t n i ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) ∧ F.proj (t n i) = s n)
    (ht0 : ∀ i, t0 i ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) ∧ F.proj (t0 i) = s0)
    {U : ∀ n, (G.norm (s n)).surface.carrier → I.X} {U0 : (G.norm s0).surface.carrier → I.X}
    (hU : ∀ n, MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (U n) (φ n y0))
    (hU0 : MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) U0 (φ0 y0))
    {P : ℕ → PlaneCoord → I.X} {P0 : PlaneCoord → I.X}
    (hP : ∀ᶠ n in atTop, P n =ᶠ[𝓝 y0] fun y => U n (φ n y))
    (hP0 : P0 =ᶠ[𝓝 y0] fun y => U0 (φ0 y))
    (hD : ∀ c : PlaneCoord, Tendsto (fun n => (⟨P n y0,
        mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) (P n) y0 c⟩ : TangentBundle 𝓘(ℝ,I.V) I.X)) atTop
      (𝓝 ⟨P0 y0, mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) P0 y0 c⟩))
    (heq : ∀ᶠ n in atTop, ∀ v, gwResidual ((G.norm (s n)).surface.j (φ n y0))
        (⇑(I.J.ac.endo (U n (φ n y0))))
        (⇑(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (U n) (φ n y0)))
        (fun a => L.pullback (κ n) (s n) (t n) (ht n) (φ n y0) (U n (φ n y0)) a) v = 0)
    (v : TangentSpace 𝓘(ℝ,ℂ) (φ0 y0)) :
    gwResidual ((G.norm s0).surface.j (φ0 y0)) (⇑(I.J.ac.endo (U0 (φ0 y0))))
      (⇑(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) U0 (φ0 y0)))
      (fun a => L.pullback κ0 s0 t0 ht0 (φ0 y0) (U0 (φ0 y0)) a) v = 0 := by
  have hDU : ∀ c : PlaneCoord, Tendsto (fun n => (⟨U n (φ n y0),
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (U n) (φ n y0)
          (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 c)⟩ : TangentBundle 𝓘(ℝ,I.V) I.X)) atTop
      (𝓝 ⟨U0 (φ0 y0), mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) U0 (φ0 y0)
        (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 c)⟩) := by
    intro c
    have key : ∀ (Q : PlaneCoord → I.X) {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
        (W : N → I.X) (ψ : PlaneCoord → N), MDifferentiableAt 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) W (ψ y0) →
        MDifferentiableAt 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ψ y0 → Q =ᶠ[𝓝 y0] (fun y => W (ψ y)) →
        (⟨Q y0, mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,I.V) Q y0 c⟩ : TangentBundle 𝓘(ℝ,I.V) I.X) =
          ⟨W (ψ y0), mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) W (ψ y0)
            (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) ψ y0 c)⟩ := by
      intro Q N _ _ W ψ hW hψ h
      refine tbundle_ext h.eq_of_nhds ?_
      rw [h.mfderiv_eq]
      exact DFunLike.congr_fun (mfderiv_comp (I' := 𝓘(ℝ,ℂ)) y0 hW hψ) c
    rw [← key P0 U0 φ0 hU0 hφ0.1 hP0]
    refine (hD c).congr' ?_
    filter_upwards [hφ, hP] with n h1 h2
    exact key (P n) (U n) (φ n) (hU n) h1.1 h2
  have hxt : Tendsto (fun n => U n (φ n y0)) atTop (𝓝 (U0 (φ0 y0))) :=
    ((FiberBundle.continuous_proj I.V (TangentSpace 𝓘(ℝ,I.V))).tendsto _).comp (hDU 0)
  set e := trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) (U0 (φ0 y0))
  have hbase : U0 (φ0 y0) ∈ e.baseSet :=
    mem_baseSet_trivializationAt I.V (TangentSpace 𝓘(ℝ,I.V)) _
  obtain ⟨a, ha⟩ := hφ0.2.2 v
  obtain ⟨b0, hb0⟩ := hφ0.2.2 ((G.norm s0).surface.j (φ0 y0) v)
  have hex : ∀ n, ∃ b : PlaneCoord,
      Function.Surjective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0) →
      mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 b =
        (G.norm (s n)).surface.j (φ n y0) (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 a) := by
    intro n
    by_cases h : Function.Surjective (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0)
    · obtain ⟨b, hb⟩ := h ((G.norm (s n)).surface.j (φ n y0)
        (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 a))
      exact ⟨b, fun _ => hb⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using hex
  have hbt : Tendsto b atTop (𝓝 b0) :=
    tendsto_rotation G hO hΦ hp h0 hreg (hφ.mono fun _ h => h.1) hφ0.1 hΦn hΦ0 hφ0.2.1 a
      (hφ.mono fun n h => hb n h.2) (by rw [hb0, ha])
  let A : ℕ → PlaneCoord →L[ℝ] I.V := fun n => LinearMap.toContinuousLinearMap
    (((e.continuousLinearMapAt ℝ (U n (φ n y0))).toLinearMap).comp
      (((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (U n) (φ n y0)).toLinearMap).comp
        (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0).toLinearMap))
  let A0 : PlaneCoord →L[ℝ] I.V := LinearMap.toContinuousLinearMap
    (((e.continuousLinearMapAt ℝ (U0 (φ0 y0))).toLinearMap).comp
      (((mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) U0 (φ0 y0)).toLinearMap).comp
        (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0).toLinearMap))
  have hA : Tendsto A atTop (𝓝 A0) := tendsto_clm_of_apply fun c => triv_tendsto (hDU c)
  have hAb : Tendsto (fun n => A n (b n)) atTop (𝓝 (A0 b0)) :=
    ((ContinuousLinearMap.apply ℝ I.V).continuous₂.tendsto _).comp (hbt.prod_mk_nhds hA)
  have hJ := tendsto_endo hg hxt
    (y := fun n => mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) (U n) (φ n y0)
      (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 (b n)))
    (y0 := mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) U0 (φ0 y0)
      (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) φ0 y0 b0)) hAb
  have hsm0 : ((G.norm s0).ν (φ0 y0)).val ∈ F.smoothLocus 𝓘(ℝ,EM) 𝓘(ℝ,EC) :=
    hΦ0.eq_of_nhds ▸ hreg
  have hlam := tendsto_lambda G L hκ htt ht ht0 (z := fun n => φ n y0)
    (v := fun n => mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 a)
    (tendsto_surface G hO hΦ hp h0 (hφ.mono fun _ h => h.1) hφ0.1 hΦn hΦ0 a) hsm0 hxt
  have hsum := (((triv_tendsto (hDU a)).add hJ).const_smul (1/2 : ℝ)).add hlam
  have hzero := tendsto_nhds_unique hsum (tendsto_const_nhds.congr' (by
    filter_upwards [heq, hφ] with n h1 h2
    have h3 := congrArg (e.continuousLinearMapAt ℝ (U n (φ n y0)))
      (h1 (mfderiv 𝓘(ℝ,PlaneCoord) 𝓘(ℝ,ℂ) (φ n) y0 a))
    rw [map_zero] at h3
    unfold gwResidual antilinearPart at h3
    rw [← hb n h2.2, map_add, _root_.map_smul, map_add] at h3
    exact h3.symm) : Tendsto _ atTop (𝓝 (0 : I.V)))
  have hres : e.continuousLinearMapAt ℝ (U0 (φ0 y0))
      (gwResidual ((G.norm s0).surface.j (φ0 y0)) (⇑(I.J.ac.endo (U0 (φ0 y0))))
        (⇑(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,I.V) U0 (φ0 y0)))
        (fun a => L.pullback κ0 s0 t0 ht0 (φ0 y0) (U0 (φ0 y0)) a) v) = 0 := by
    unfold gwResidual antilinearPart
    rw [← hb0, map_add, _root_.map_smul, map_add, ← ha]
    exact hzero
  exact triv_injective hbase (hres.trans (map_zero _).symm)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Limits
