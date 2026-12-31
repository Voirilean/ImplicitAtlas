import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails.Disk

/-!
# The actual map on a moving coordinate patch

For a family of coordinate patches in the curve which depends smoothly on the parameter and lies
in the regular locus at the centre, the actual map written in a target chart is smooth, has
uniformly bounded jets and converges uniformly to the preglued map.
-/

noncomputable section

open Set Filter Metric Bundle MeasureTheory
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

local instance patchManifold (I : Context) : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold

local instance patchFinite (I : Context) : FiniteDimensional ℝ I.V := I.J.ac.finite

local instance patchTotalP (g k : ℕ) (Q : CurvePatch g k) :
    IsManifold 𝓘(ℝ, TotalModel g k) ∞ Q.T := Q.geom.total

theorem JetBounded.congr' {ι E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {l : Filter ι} {f f' : ι → E → V} {s : Set E}
    (hs : IsOpen s) (h : JetBounded l f s) (he : ∀ᶠ i in l, EqOn (f i) (f' i) s) :
    JetBounded l f' s := by
  intro m
  obtain ⟨B, hB⟩ := h m
  refine ⟨B, ?_⟩
  filter_upwards [hB, he] with i hi hei w hw
  have e : iteratedFDeriv ℝ m (f' i) w = iteratedFDeriv ℝ m (f i) w := by
    rw [← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m hs hw,
      ← iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) m hs hw]
    exact iteratedFDerivWithin_congr (fun y hy => (hei hy).symm) hw m
  rw [e]
  exact hi w hw

theorem patch_data {I : Context} {g : G I} (hg : g.Good) (σ : Seq g)
    (hconv : Tendsto σ.tuple atTop (𝓝 g.D.S.center))
    (hmod : ∀ᶠ i in atTop, (σ.tuple i).IsModuliPoint g.D.S.input)
    (pos : ∀ p : g.D.P, PlaneCoord → g.D.C p)
    (κ : g.D.P × PlaneCoord → g.D.S.P.T) {W0 : Set (g.D.P × PlaneCoord)} (hW0 : IsOpen W0)
    (hκ : ContMDiffOn 𝓘(ℝ, g.D.P × PlaneCoord)
      𝓘(ℝ, TotalModel I.g (I.n + g.D.S.stab.ℓ)) ∞ κ W0)
    (hpos : ∀ q ∈ W0, (pos q.1 q.2).val = κ q)
    {z0 : PlaneCoord} (h00 : ((0 : g.D.P), z0) ∈ W0) (hreg : κ (0, z0) ∈ g.D.reg)
    {s : Set PlaneCoord} (hs : IsOpen s) (hz0 : z0 ∈ s)
    (hu : ∀ᶠ i in atTop, ∀ z ∈ s, g.u (σ.p i) (pos (σ.p i) z) = g.u 0 (pos 0 z)) :
    ∃ ρ > (0:ℝ), ball z0 ρ ⊆ s ∧
      (∀ z ∈ ball z0 ρ, ((0 : g.D.P), z) ∈ W0) ∧
      ContinuousOn (fun z => g.u 0 (pos 0 z)) (ball z0 ρ) ∧
      (∀ z ∈ ball z0 ρ, g.u 0 (pos 0 z) ∈ (chartAt I.V (g.u 0 (pos 0 z0))).source) ∧
      (∀ᶠ i in atTop, ∀ z ∈ ball z0 ρ,
        σ.map i (pos (σ.p i) z) ∈ (chartAt I.V (g.u 0 (pos 0 z0))).source) ∧
      (∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun z =>
        chartAt I.V (g.u 0 (pos 0 z0)) (σ.map i (pos (σ.p i) z))) (ball z0 ρ)) ∧
      JetBounded atTop (fun i z =>
        chartAt I.V (g.u 0 (pos 0 z0)) (σ.map i (pos (σ.p i) z))) (ball z0 ρ) ∧
      (∀ ε > (0:ℝ), ∀ᶠ i in atTop, ∀ z ∈ ball z0 ρ,
        ‖chartAt I.V (g.u 0 (pos 0 z0)) (σ.map i (pos (σ.p i) z)) -
          chartAt I.V (g.u 0 (pos 0 z0)) (g.u 0 (pos 0 z))‖ ≤ ε) := by
  classical
  haveI := I.M.hausdorff
  haveI := I.M.compact
  have hT := hg.2.2.2.1
  obtain ⟨q0, hq0⟩ : ∃ q0 : g.D.C 0, q0 = pos 0 z0 := ⟨_, rfl⟩
  have hq0v : q0.val = κ (0, z0) := by
    rw [hq0]
    exact hpos (0, z0) h00
  have hproj : g.D.S.P.F.proj (κ (0, z0)) = g.D.S.s := by
    have h2 : g.D.S.P.F.proj q0.val = g.D.base 0 := q0.2
    rw [hq0v] at h2
    exact h2.trans (base_zero hg)
  obtain ⟨pp, hpp⟩ : ∃ pp : g.D.S.P.T, pp = κ (0, z0) := ⟨_, rfl⟩
  obtain ⟨triv⟩ := exists_localFibreTriv g.D.S.P g.D.S.s pp (by rw [hpp]; exact hproj)
    (by rw [hpp]; exact hreg)
  obtain ⟨hxs, -⟩ := center_moduli hg
  have T : ∀ a, LocalFibreTriv g.D.S.P g.D.S.s (g.D.S.center.pts a).val := fun a =>
    Classical.choice (exists_localFibreTriv g.D.S.P g.D.S.s (g.D.S.center.pts a).val
      (g.D.S.center.pts a).2 (hxs a))
  have hQ : CurvePatchHolomorphic g.D.S.P := by
    obtain ⟨x, hx'⟩ := g.D.S.fromAtlas
    rw [hx']
    exact I.hol _ _ _ x
  obtain ⟨xc, hxc0⟩ : ∃ xc : I.X, xc = g.u 0 q0 := ⟨_, rfl⟩
  have hxc00 : g.u 0 (pos 0 z0) = xc := by rw [hxc0, hq0]
  rw [hxc00]
  obtain ⟨φ, hφdef⟩ : ∃ φ : PartialHomeomorph I.X I.V, φ = chartAt I.V xc := ⟨_, rfl⟩
  rw [← hφdef]
  have hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, I.V) ∞ I.X := by
    rw [hφdef]
    exact IsManifold.subset_maximalAtlas (chart_mem_atlas I.V xc)
  have hxc : xc ∈ φ.source := by
    rw [hφdef]
    exact mem_chart_source I.V xc
  obtain ⟨N, cf, hN, heqn⟩ := exists_chart_equation hQ I.J g.D.S.lam triv T φ hφ
  have hbase : ∀ {p' : g.D.S.P.T} (T' : LocalFibreTriv g.D.S.P g.D.S.s p'),
      extChartAt 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.s g.D.S.s ∈ trivBaseDom T' := by
    intro p' T'
    refine ⟨mem_extChartAt_target (I := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))) _, ?_⟩
    rw [mem_preimage, (extChartAt 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.s).left_inv
      (mem_extChartAt_source (I := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))) g.D.S.s)]
    exact T'.b₀_mem
  let p0 : PertParam I.g (I.n + g.D.S.stab.ℓ) I.r (Module.finrank ℝ g.D.S.E) :=
    (extChartAt 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.s g.D.S.s,
      fun a => (T a).coord (g.D.S.center.pts a).val, cf g.D.S.center.param)
  have h0 : (p0, (0:ℂ), φ xc) ∈ pertDom triv T φ (Module.finrank ℝ g.D.S.E) :=
    ⟨⟨hbase triv, mem_ball_self triv.R_pos, φ.map_source hxc⟩,
      fun a => ⟨hbase (T a), (T a).W_T_coord _ (T a).p_mem⟩⟩
  obtain ⟨η, hη, hint⟩ := uniform_interior (J := chartJ I.J φ) (Q := φ.target) φ.open_target
    (chartJ_contDiffOn I.J φ hφ) (fun y hy v => chartJ_sq I.J φ hφ hy v)
    (isOpen_pertDom triv T φ _) hN (p0 := p0) (x0 := (0 : ℂ)) h0 (φ.map_source hxc)
  obtain ⟨O, hOdef⟩ : ∃ O : Set I.X, O = φ.source ∩ φ ⁻¹' ball (φ xc) η := ⟨_, rfl⟩
  have hOo : IsOpen O := by
    rw [hOdef]
    exact φ.isOpen_inter_preimage isOpen_ball
  have hxcO : xc ∈ O := by
    rw [hOdef]
    exact ⟨hxc, mem_ball_self hη⟩
  have hbaseT : Tendsto (fun i => g.D.base (σ.p i)) atTop (𝓝 g.D.S.s) :=
    ((AN.GWTuple.continuous_base g.D.S.input).tendsto g.D.S.center).comp hconv
  have hclaim : ∀ᶠ k : ℕ × ℂ in atTop ×ˢ 𝓝 0, ∀ w : g.D.C (σ.p k.1),
      w.val = triv.Φ (g.D.base (σ.p k.1), k.2) → σ.map k.1 w ∈ O := by
    by_contra hc
    rw [not_eventually] at hc
    let S : Set (ℕ × ℂ) := {k | ∃ w : g.D.C (σ.p k.1),
      w.val = triv.Φ (g.D.base (σ.p k.1), k.2) ∧ σ.map k.1 w ∉ O}
    have hfreq : ∃ᶠ k in atTop ×ˢ 𝓝 (0:ℂ), k ∈ S := hc.mono fun k hk => by
      obtain ⟨w, hw⟩ := not_forall.1 hk
      exact ⟨w, Classical.not_imp.1 hw⟩
    haveI : ((atTop ×ˢ 𝓝 (0:ℂ)) ⊓ 𝓟 S).NeBot := frequently_mem_iff_neBot.1 hfreq
    let U := Ultrafilter.of ((atTop ×ˢ 𝓝 (0:ℂ)) ⊓ 𝓟 S)
    have hU1 : (U : Filter (ℕ × ℂ)) ≤ atTop ×ˢ 𝓝 0 := (Ultrafilter.of_le _).trans inf_le_left
    have hfst : Tendsto Prod.fst (U : Filter (ℕ × ℂ)) atTop := tendsto_fst.mono_left hU1
    have hsnd : Tendsto Prod.snd (U : Filter (ℕ × ℂ)) (𝓝 (0:ℂ)) := tendsto_snd.mono_left hU1
    have hUS : ∀ᶠ k in (U : Filter (ℕ × ℂ)), k ∈ S :=
      (Ultrafilter.of_le ((atTop ×ˢ 𝓝 (0:ℂ)) ⊓ 𝓟 S)).trans inf_le_right (mem_principal_self S)
    have hex : ∀ k : ℕ × ℂ, ∃ w : g.D.C (σ.p k.1), k ∈ S →
        w.val = triv.Φ (g.D.base (σ.p k.1), k.2) ∧ σ.map k.1 w ∉ O := by
      intro k
      by_cases h : k ∈ S
      · obtain ⟨w, hw⟩ := h
        exact ⟨w, fun _ => hw⟩
      · have : Nonempty (g.D.C (σ.p k.1)) :=
          ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph.nonempty_fibre
            (I := g.D.S.input) (g.D.base (σ.p k.1))
        exact ⟨Classical.choice this, fun h' => absurd h' h⟩
    choose w hw using hex
    have hpt : Tendsto (fun k => (w k).val) U (𝓝 q0.val) := by
      have hb : Tendsto (fun k : ℕ × ℂ => (g.D.base (σ.p k.1), k.2)) U
          (𝓝 (g.D.S.s, (0:ℂ))) := (hbaseT.comp hfst).prod_mk_nhds hsnd
      have hΦc : ContinuousAt triv.Φ (g.D.S.s, (0:ℂ)) :=
        triv.Φ_cont.continuousAt ((triv.U_B_open.prod isOpen_ball).mem_nhds
          ⟨triv.b₀_mem, mem_ball_self triv.R_pos⟩)
      have hc : triv.Φ (g.D.S.s, (0:ℂ)) = q0.val :=
        triv.Φ_center.trans (hpp.trans hq0v.symm)
      have h : Tendsto (fun k : ℕ × ℂ => triv.Φ (g.D.base (σ.p k.1), k.2)) U (𝓝 q0.val) := by
        rw [← hc]
        exact hΦc.tendsto.comp hb
      refine h.congr' ?_
      filter_upwards [hUS] with k hk
      exact (hw k hk).1.symm
    have hm := tendsto_map_val hg σ hconv U (n := fun k => k.1) hfst w q0 hpt
    rw [← hxc0] at hm
    obtain ⟨k, hk1, hk2⟩ := (hUS.and (hm.eventually (hOo.mem_nhds hxcO))).exists
    exact (hw k hk1).2 hk2
  obtain ⟨pa, hpa, pb, hpb, hP⟩ := eventually_prod_iff.1 hclaim
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  let R₁ : ℝ := min δ triv.R
  have hR₁ : 0 < R₁ := lt_min hδ triv.R_pos
  let H : ℕ → ℂ → I.V := fun i ζ =>
    if h : g.D.S.P.F.proj (triv.Φ (g.D.base (σ.p i), ζ)) = g.D.base (σ.p i) then
      φ (σ.map i ⟨triv.Φ (g.D.base (σ.p i), ζ), h⟩)
    else φ xc
  have hΦ : ∀ᶠ i in atTop, ∀ ζ ∈ ball (0:ℂ) R₁, ∃ w : g.D.C (σ.p i),
      w.val = triv.Φ (g.D.base (σ.p i), ζ) ∧ H i ζ = φ (σ.map i w) ∧ σ.map i w ∈ O := by
    filter_upwards [hpa, hbaseT.eventually (triv.U_B_open.mem_nhds triv.b₀_mem)]
      with i hi hU ζ hζ
    have hζR : ζ ∈ ball (0:ℂ) triv.R := ball_subset_ball (min_le_right _ _) hζ
    have hpr := triv.Φ_proj _ hU ζ hζR
    refine ⟨⟨_, hpr⟩, rfl, ?_, hP hi (hb ζ (ball_subset_ball (min_le_left _ _) hζ)) _ rfl⟩
    exact dif_pos hpr
  let P : ℕ → PertParam I.g (I.n + g.D.S.stab.ℓ) I.r (Module.finrank ℝ g.D.S.E) := fun i =>
    (extChartAt 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)) g.D.S.s (g.D.base (σ.p i)),
      fun a => (T a).coord (σ.pts i a).val, cf (σ.param i))
  have hptsT : Tendsto (fun i => fun a => (σ.pts i a).val) atTop
      (𝓝 fun a => (g.D.S.center.pts a).val) :=
    ((AN.GWTuple.continuous_pts g.D.S.input).tendsto g.D.S.center).comp hconv
  have hTev : ∀ᶠ i in atTop, ∀ a, g.D.base (σ.p i) ∈ (T a).U_B ∧
      (σ.pts i a).val ∈ (T a).W_T := by
    rw [eventually_all]
    intro a
    exact (hbaseT.eventually ((T a).U_B_open.mem_nhds (T a).b₀_mem)).and
      ((((continuous_apply a).tendsto _).comp hptsT).eventually
        ((T a).W_T_open.mem_nhds (T a).p_mem))
  have hPt : Tendsto P atTop (𝓝 p0) := by
    refine Tendsto.prod_mk_nhds ?_ (Tendsto.prod_mk_nhds (tendsto_pi_nhds.2 fun a => ?_) ?_)
    · exact (continuousAt_extChartAt (I := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ)))
        g.D.S.s).tendsto.comp hbaseT
    · exact ((T a).coord_cont.continuousAt ((T a).W_T_open.mem_nhds (T a).p_mem)).tendsto.comp
        (((continuous_apply a).tendsto _).comp hptsT)
    · exact (cf.continuous.tendsto _).comp
        (((AN.GWTuple.continuous_param g.D.S.input).tendsto g.D.S.center).comp hconv)
  have hev : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (H i) (ball 0 R₁) ∧
      (∀ ζ ∈ ball (0:ℂ) R₁, fderiv ℝ (H i) ζ Complex.I =
        chartJ I.J φ (H i ζ) (fderiv ℝ (H i) ζ 1) + N (P i, ζ, H i ζ)) ∧ P i ∈ ball p0 η := by
    filter_upwards [hΦ, hbaseT.eventually (triv.U_B_open.mem_nhds triv.b₀_mem),
      hbaseT.eventually (extChartAt_source_mem_nhds
        (I := 𝓘(ℝ, BaseModel I.g (I.n + g.D.S.stab.ℓ))) g.D.S.s), hTev, hmod,
      hPt.eventually (ball_mem_nhds _ hη)] with i hi hU hsrc hTi hm hPi
    obtain ⟨hx, hs', -, -, -, -, heq⟩ := hm
    have hcond : ∀ ζ ∈ ball (0:ℂ) R₁, ∀ w : g.D.C (σ.p i),
        w.val = triv.Φ (g.D.base (σ.p i), ζ) →
          σ.map i w ∈ φ.source ∧ H i ζ = φ (σ.map i w) := by
      intro ζ hζ w hw
      obtain ⟨w', hw', hH, hO'⟩ := hi ζ hζ
      have e : w = w' := Subtype.ext (hw.trans hw'.symm)
      rw [e]
      rw [hOdef] at hO'
      exact ⟨hO'.1, hH⟩
    have hsol := heqn (g.D.base (σ.p i)) hU hsrc (σ.map i) hs' (σ.pts i) hTi (σ.param i)
      (fun _ z v => heq z v) (H i) R₁ (min_le_right _ _) hcond
    exact ⟨hsol.1, hsol.2, hPi⟩
  let r : ℝ := min R₁ η / 2
  have hr : 0 < r := half_pos (lt_min hR₁ hη)
  have hrR : r + r ≤ R₁ := by
    have := min_le_left R₁ η
    show min R₁ η / 2 + min R₁ η / 2 ≤ R₁
    linarith
  have hrη : r ≤ η := by
    have h1 := min_le_right R₁ η
    show min R₁ η / 2 ≤ η
    linarith
  have hsub : ∀ x ∈ ball (0:ℂ) r, ball x r ⊆ ball 0 R₁ := by
    intro x hx w hw
    rw [mem_ball] at hx hw ⊢
    calc dist w 0 ≤ dist w x + dist x 0 := dist_triangle _ _ _
      _ < r + r := add_lt_add hw hx
      _ ≤ R₁ := hrR
  have hHb : JetBounded atTop H (ball 0 r) := by
    intro m
    obtain ⟨C, hC⟩ := hint r hr hrη m
    refine ⟨C, ?_⟩
    filter_upwards [hev, hΦ] with i hi hiΦ x hx'
    refine hC (P i) hi.2.2 x (ball_subset_ball hrη hx') (H i)
      (fun w hw => hi.1.contDiffAt (isOpen_ball.mem_nhds (hsub x hx' hw))) (fun w hw => ?_)
      (fun w hw => hi.2.1 w (hsub x hx' hw))
    obtain ⟨w', -, hH, hO'⟩ := hiΦ w (hsub x hx' hw)
    rw [hH, ← dist_eq_norm]
    rw [hOdef] at hO'
    exact hO'.2
  let Z : g.D.P × PlaneCoord → ℂ := fun q => triv.coord (κ q)
  let OZ : Set (g.D.P × PlaneCoord) := W0 ∩ κ ⁻¹' triv.W_T
  have hOZo : IsOpen OZ := hκ.continuousOn.isOpen_inter_preimage hW0 triv.W_T_open
  have hZc : ContDiffOn ℝ ∞ Z OZ :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_real_of_hol triv.W_T_open triv.coord_hol).comp
      (hκ.mono inter_subset_left) (fun q hq => hq.2))
  have hz0' : κ (0, z0) = triv.Φ (g.D.S.s, 0) := hpp.symm.trans triv.Φ_center.symm
  have hOZ0 : ((0 : g.D.P), z0) ∈ OZ := by
    refine ⟨h00, ?_⟩
    show κ (0, z0) ∈ triv.W_T
    rw [hz0']
    exact triv.Φ_mem _ triv.b₀_mem _ (mem_ball_self triv.R_pos)
  have hZ0 : Z (0, z0) = 0 := by
    show triv.coord (κ (0, z0)) = 0
    rw [hz0']
    exact triv.coord_Φ _ triv.b₀_mem _ (mem_ball_self triv.R_pos)
  have hV0 : IsOpen (OZ ∩ Z ⁻¹' ball 0 r) :=
    hZc.continuousOn.isOpen_inter_preimage hOZo isOpen_ball
  have hV00 : ((0 : g.D.P), z0) ∈ OZ ∩ Z ⁻¹' ball 0 r :=
    ⟨hOZ0, by rw [mem_preimage, hZ0]; exact mem_ball_self hr⟩
  let TW : Set PlaneCoord := {z | ((0 : g.D.P), z) ∈ W0}
  have hTWo : IsOpen TW := hW0.preimage (continuous_const.prod_mk continuous_id)
  have hpos0c : ContinuousOn (fun z => pos 0 z) TW := by
    rw [continuousOn_iff_continuous_restrict]
    refine continuous_induced_rng.2 ?_
    have e : (Subtype.val ∘ TW.restrict (fun z => pos 0 z)) =
        TW.restrict (fun z => κ (0, z)) := funext fun z => hpos (0, z.1) z.2
    rw [e]
    exact continuousOn_iff_continuous_restrict.1
      (hκ.continuousOn.comp (continuousOn_const.prod continuousOn_id) fun z hz => hz)
  have hy0c : ContinuousOn (fun z => g.u 0 (pos 0 z)) TW :=
    (continuous_u0 hg).comp_continuousOn hpos0c
  obtain ⟨W, hWn, hWc, hWs⟩ := exists_mem_nhds_isClosed_subset (φ.open_source.mem_nhds hxc)
  have hy0z : g.u 0 (pos 0 z0) = xc := hxc00
  have hy0W : ∀ᶠ z in 𝓝 z0, g.u 0 (pos 0 z) ∈ interior W := by
    have hc : ContinuousAt (fun z => g.u 0 (pos 0 z)) z0 :=
      hy0c.continuousAt (hTWo.mem_nhds h00)
    have hn : interior W ∈ 𝓝 (g.u 0 (pos 0 z0)) := by
      rw [hy0z]
      exact interior_mem_nhds.2 hWn
    exact hc.tendsto.eventually hn
  have hnhds : (OZ ∩ Z ⁻¹' ball 0 r) ∩
      (univ ×ˢ ({z | g.u 0 (pos 0 z) ∈ interior W} ∩ s)) ∈ 𝓝 ((0 : g.D.P), z0) :=
    inter_mem (hV0.mem_nhds hV00)
      (prod_mem_nhds univ_mem (inter_mem hy0W (hs.mem_nhds hz0)))
  obtain ⟨ρ, hρ, hρs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hnhds
  have hy0ρ : ∀ z ∈ ball z0 ρ,
      ((0 : g.D.P), z) ∈ W0 ∧ g.u 0 (pos 0 z) ∈ interior W ∧ z ∈ s := by
    intro z hz
    have hmemq : ((0 : g.D.P), z) ∈ closedBall ((0 : g.D.P), z0) ρ := by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le (by rw [dist_self]; exact hρ.le) (le_of_lt (mem_ball.1 hz))
    have hq := hρs hmemq
    exact ⟨hq.1.1.1, hq.2.2.1, hq.2.2.2⟩
  let h : ℕ → PlaneCoord → I.V := fun i z => H i (Z (σ.p i, z))
  have hpρ : ∀ᶠ i in atTop, dist (σ.p i) 0 < ρ := Metric.tendsto_nhds.1 σ.hp ρ hρ
  have hmap : ∀ᶠ i in atTop, MapsTo (fun z => (σ.p i, z)) (ball z0 ρ)
      (ball ((0 : g.D.P), z0) ρ) := by
    filter_upwards [hpρ] with i hi z hz
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hi (mem_ball.1 hz)
  have hin : JetBounded atTop (fun i (z : PlaneCoord) => (σ.p i, z)) (ball z0 ρ) :=
    JetBounded.prodMk isOpen_ball (Eventually.of_forall fun _ => contDiffOn_const)
      (Eventually.of_forall fun _ => contDiffOn_id) (jetBounded_const σ.hp _)
      (jetBounded_id z0 ρ)
  have hcsub : closedBall ((0 : g.D.P), z0) ρ ⊆ OZ := fun q hq => (hρs hq).1.1
  have hZb : JetBounded atTop (fun _ : ℕ => Z) (ball ((0 : g.D.P), z0) ρ) :=
    (jetBounded_fixed hOZo hZc (isCompact_closedBall _ _) hcsub).mono ball_subset_closedBall
  have hZin : JetBounded atTop (fun i z => Z (σ.p i, z)) (ball z0 ρ) :=
    JetBounded.comp (G := fun _ => Z) (h := fun i z => (σ.p i, z)) isOpen_ball isOpen_ball
      (Eventually.of_forall fun _ => hZc.mono (ball_subset_closedBall.trans hcsub)) hZb
      (Eventually.of_forall fun _ => contDiffOn_const.prod contDiffOn_id) hmap hin
  have hZm : ∀ᶠ i in atTop, MapsTo (fun z => Z (σ.p i, z)) (ball z0 ρ) (ball (0:ℂ) r) := by
    filter_upwards [hmap] with i hi z hz
    exact (hρs (ball_subset_closedBall (hi hz))).1.2
  have hZd : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (fun z => Z (σ.p i, z)) (ball z0 ρ) := by
    filter_upwards [hmap] with i hi
    exact hZc.comp (contDiffOn_const.prod contDiffOn_id) fun z hz =>
      hcsub (ball_subset_closedBall (hi hz))
  have hrR₁ : ball (0:ℂ) r ⊆ ball 0 R₁ := ball_subset_ball (by linarith)
  have hHd : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (H i) (ball 0 r) :=
    hev.mono fun i hi => hi.1.mono hrR₁
  have hhb : JetBounded atTop h (ball z0 ρ) :=
    JetBounded.comp (G := H) (h := fun i z => Z (σ.p i, z)) isOpen_ball isOpen_ball
      hHd hHb hZd hZm hZin
  have hhd : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (h i) (ball z0 ρ) := by
    filter_upwards [hHd, hZd, hZm] with i h1 h2 h3
    exact h1.comp h2 h3
  have hrep : ∀ᶠ i in atTop, ∀ z ∈ ball z0 ρ,
      h i z = φ (σ.map i (pos (σ.p i) z)) ∧ σ.map i (pos (σ.p i) z) ∈ φ.source := by
    filter_upwards [hZm, hmap, hΦ] with i hm1 hm2 hiΦ z hz
    have hZr : Z (σ.p i, z) ∈ ball (0:ℂ) R₁ := hrR₁ (hm1 hz)
    obtain ⟨w, hw, hH, hO'⟩ := hiΦ _ hZr
    have hq : (σ.p i, z) ∈ OZ := hcsub (ball_subset_closedBall (hm2 hz))
    have hw' : w = pos (σ.p i) z := by
      apply Subtype.ext
      have hv : (pos (σ.p i) z).val = κ (σ.p i, z) := hpos (σ.p i, z) hq.1
      rw [hw, hv]
      have hpr : g.D.S.P.F.proj (κ (σ.p i, z)) = g.D.base (σ.p i) := by
        rw [← hv]
        exact (pos (σ.p i) z).2
      have e := triv.Φ_coord (κ (σ.p i, z)) hq.2
      rw [hpr] at e
      exact e
    rw [hw'] at hH hO'
    rw [hOdef] at hO'
    exact ⟨hH, hO'.1⟩
  have heqf : ∀ᶠ i in atTop, EqOn (h i) (fun z => φ (σ.map i (pos (σ.p i) z))) (ball z0 ρ) :=
    hrep.mono fun i hi z hz => (hi z hz).1
  refine ⟨ρ, hρ, fun z hz => (hy0ρ z hz).2.2, fun z hz => (hy0ρ z hz).1,
    hy0c.mono fun z hz => (hy0ρ z hz).1,
    fun z hz => hWs (interior_subset (hy0ρ z hz).2.1),
    hrep.mono fun i hi z hz => (hi z hz).2, ?_,
    JetBounded.congr' isOpen_ball hhb heqf, ?_⟩
  · filter_upwards [hhd, heqf] with i h1 h2
    exact h1.congr fun z hz => (h2 hz).symm
  · intro ε hε
    obtain ⟨Oε, hOε'⟩ : ∃ Oε : Set (I.X × I.X), Oε = ((φ.source ×ˢ φ.source) ∩
        (fun a => φ a.2 - φ a.1) ⁻¹' ball 0 ε) ∪ (Wᶜ ×ˢ univ) := ⟨_, rfl⟩
    have hOε : IsOpen Oε := by
      rw [hOε']
      refine IsOpen.union ?_ (hWc.isOpen_compl.prod isOpen_univ)
      exact ((φ.continuousOn.comp continuousOn_snd fun a ha => ha.2).sub
        (φ.continuousOn.comp continuousOn_fst fun a ha => ha.1)).isOpen_inter_preimage
        (φ.open_source.prod φ.open_source) isOpen_ball
    have hdiag : ∀ a, (a, a) ∈ Oε := by
      intro a
      rw [hOε']
      by_cases ha : a ∈ W
      · refine Or.inl ⟨⟨hWs ha, hWs ha⟩, ?_⟩
        show φ a - φ a ∈ ball (0 : I.V) ε
        rw [sub_self]
        exact mem_ball_self hε
      · exact Or.inr ⟨ha, mem_univ _⟩
    filter_upwards [eventually_close hg σ hconv hOε hdiag, hu] with i hcl hui z hz
    have hu' : g.u (σ.p i) (pos (σ.p i) z) = g.u 0 (pos 0 z) := hui z (hy0ρ z hz).2.2
    have hm := hcl (pos (σ.p i) z)
    rw [hu', hOε'] at hm
    rcases hm with hm | hm
    · exact (mem_ball_zero_iff.1 hm.2).le
    · exact absurd (interior_subset (hy0ρ z hz).2.1) hm.1

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Tails

end
