import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Analytic
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Graph
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Lift
import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Comparison
import ImplicitAtlas.Specs.Full.GW.AtlasCoverage

/-!
# Persistence of the transverse crossings of the incidence divisor

For a slice of a thickened moduli space with no thickening data, the solutions of the slice are
`J`-holomorphic.  The curve of the centre meets the divisor of the stabilizer transversely, away
from nodes and marks.  Every solution near the centre meets the divisor in the same number of
points, one near each of the central ones, and nowhere else.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Persist

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
  (mem_smoothLocus_iff_not_mem_nodes)
open ImplicitAtlas.Impl.Full.GW.GromovLocal.Interior (exists_atlas)

/-- Two families with different limits are eventually different. -/
theorem eventually_ne_of_tendsto {Y K : Type} [TopologicalSpace Y] [T2Space Y] {l : Filter K}
    {f g : K → Y} {x y : Y} (hf : Tendsto f l (𝓝 x)) (hg : Tendsto g l (𝓝 y)) (h : x ≠ y) :
    ∀ᶠ k in l, f k ≠ g k :=
  (hf.prod_mk_nhds hg).eventually
    (isClosed_diagonal.isOpen_compl.mem_nhds (show (x, y) ∈ (Set.diagonal Y)ᶜ from h))

theorem cr_of_residual {E : Type} [AddCommGroup E] [Module ℝ E] (K : E →ₗ[ℝ] E)
    (hK : ∀ v, K (K v) = -v) (p q : E) (h : (1 / 2 : ℝ) • (p + K q) = 0) : q = K p := by
  have h1 : p + K q = 0 := (smul_eq_zero.1 h).resolve_left (by norm_num)
  have h2 := congrArg K h1
  rw [map_add, map_zero, hK, ← sub_eq_add_neg, sub_eq_zero] at h2
  exact h2.symm

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}

/-- An almost complex structure forces the model to be even dimensional. -/
theorem exists_half_dim (J : TameJ M) (x : X) : ∃ m, Module.finrank ℝ V = 2 * m := by
  haveI := J.ac.finite
  let T : V →ₗ[ℝ] V := (show V →L[ℝ] V from J.ac.endo x).toLinearMap
  have hT : T.comp T = (-1 : ℝ) • (LinearMap.id : V →ₗ[ℝ] V) := by
    rw [neg_one_smul]
    exact LinearMap.ext fun v => J.ac.sq x v
  have hd := congrArg LinearMap.det hT
  rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one] at hd
  rcases Nat.even_or_odd (Module.finrank ℝ V) with h | h
  · obtain ⟨m, hm⟩ := h
    exact ⟨m, by omega⟩
  · rw [h.neg_one_pow] at hd
    nlinarith [mul_self_nonneg (LinearMap.det T)]

theorem curveDerivative_apply {m : ℕ} (A : MarkedCurve g m) (u : A.curve.C → X)
    (z : A.curve.C) (w : ℂ) :
    (curveDerivative (V := V) A u z w : V) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (u ∘ A.curve.ν) (branchAt A z) w := by
  have key : ∀ {x y : A.curve.C} (h : x = y)
      (d : branchTangent A z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u x)) (v : branchTangent A z),
      (((congrArg (fun x => branchTangent A z →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) (u x)) h ▸ d) v :
        TangentSpace 𝓘(ℝ, V) (u y)) : V) = (d v : V) := by
    intro x y h d v
    subst h
    rfl
  exact key (branchAt_spec A z) _ w

theorem holomorphicOn_congr {u v : ℂ → X} {U : Set ℂ} (hU : IsOpen U)
    (h : HolomorphicOn J u U) (he : ∀ w ∈ U, v w = u w) : HolomorphicOn J v U := by
  refine ⟨h.1.congr he, fun w hw => ?_⟩
  have heq : v =ᶠ[𝓝 w] u := by
    filter_upwards [hU.mem_nhds hw] with y hy using he y hy
  have e1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v w : ℂ →L[ℝ] V) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u w :=
    heq.mfderiv_eq
  have h1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v w Complex.I : V) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u w Complex.I := DFunLike.congr_fun e1 Complex.I
  have h2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v w (1 : ℂ) : V) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u w (1 : ℂ) := DFunLike.congr_fun e1 (1 : ℂ)
  have key : ∀ (p q : X) (c d : V), p = q → c = d → (J.ac.endo p c : V) = J.ac.endo q d := by
    intro p q c d hp hc
    subst hp hc
    rfl
  exact h1.trans ((h.2 w hw).trans (key _ _ _ _ heq.eq_of_nhds.symm h2.symm))

variable {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

theorem holomorphicPatch (hol : atlas.Holomorphic) : WT.HolomorphicPatch S.P := by
  obtain ⟨x, hx⟩ := S.fromAtlas
  rw [hx]
  exact fun b => hol g (n + S.stab.ℓ) S.stab.range_ok x b

/-- With no thickening data the solutions of the slice are `J`-holomorphic. -/
theorem cauchyRiemann [IsEmpty ι] (hass : S.Assembled) (t : AN.GWTuple S.input)
    (ht : t.IsModuliPoint S.input) (z : (S.P.geom.norm t.base).surface.carrier) (b : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q => t.map ((S.P.geom.norm t.base).ν q)) z
        (Complex.I * b : ℂ) =
      J.ac.endo (t.map ((S.P.geom.norm t.base).ν z))
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (fun q => t.map ((S.P.geom.norm t.base).ν q)) z b) := by
  obtain ⟨χ, -, -, hpull⟩ := hass
  obtain ⟨hx, -, -, -, -, -, heq⟩ := ht
  have h0 : (S.input.perturbation.pullback t.param t.base (fun i => (t.pts i).1)
      (fun i => ⟨hx i, (t.pts i).2⟩) z (t.map ((S.input.geometry.norm t.base).ν z))) b = 0 := by
    refine (hpull _ _ _ _ _ _ _).trans ?_
    have hs : S.sum (fun i => (t.pts i).1) t.param t.base z
        (t.map ((S.P.geom.norm t.base).ν z)) b = 0 := Finset.sum_of_isEmpty _
    exact (congrArg _ hs).trans (smul_zero _)
  have h1 := heq z b
  unfold AN.gwResidual AN.antilinearPart at h1
  dsimp only at h1
  rw [h0, add_zero] at h1
  exact cr_of_residual
    ((show V →L[ℝ] V from J.ac.endo (t.map ((S.P.geom.norm t.base).ν z))).toLinearMap)
    (J.ac.sq _) _ _ h1

theorem continuous_iso_hom :
    Continuous (fun c : a.domain.curve.C => (S.iso.hom c : (S.P.obj S.s).val.curve.C)) := by
  refine (a.domain.curve.isQuotientMap.continuous_iff).2 ?_
  have h : (fun c : a.domain.curve.C => (S.iso.hom c : (S.P.obj S.s).val.curve.C)) ∘
      a.domain.curve.ν = fun p => (S.P.obj S.s).val.curve.ν (S.iso.lift p) :=
    funext fun p => S.iso.hom_ν p
  rw [h]
  exact (S.P.obj S.s).val.curve.isQuotientMap.continuous.comp S.iso.lift.continuous

theorem iso_not_mem_nodes {z : a.domain.curve.C} (hz : z ∉ a.domain.curve.nodes) :
    (S.iso.hom z : (S.P.obj S.s).val.curve.C) ∉ (S.P.obj S.s).val.curve.nodes := by
  rintro ⟨b, b', hne, hb, hb'⟩
  have key : ∀ c, (S.P.obj S.s).val.curve.ν c = S.iso.hom z →
      a.domain.curve.ν (S.iso.lift.symm c) = z := by
    intro c hc
    apply S.iso.hom.injective
    refine (S.iso.hom_ν _).trans ?_
    exact (congrArg _ (S.iso.lift.apply_symm_apply c)).trans hc
  exact hz ⟨S.iso.lift.symm b, S.iso.lift.symm b',
    fun h => hne (S.iso.lift.toEquiv.symm.injective h), key b hb, key b' hb'⟩

theorem center_map (q : a.domain.curve.C) :
    S.center.map (S.P.realise S.s (S.iso.hom q)) = a.u q := by
  show a.u (S.iso.hom.symm ((S.P.realise S.s).symm (S.P.realise S.s (S.iso.hom q)))) = a.u q
  rw [Homeomorph.symm_apply_apply]
  exact congrArg a.u (S.iso.hom.symm_apply_apply q)

/-- The crossing of the central curve with the divisor at `z` persists, uniquely, for the
nearby solutions. -/
theorem local_crossing [IsEmpty ι] (hP : WT.HolomorphicPatch S.P) (hass : S.Assembled)
    (hc : S.center.IsModuliPoint S.input) {z : a.domain.curve.C}
    (hz : a.u z ∈ S.stab.D.carrier) {K : Type} (U : Ultrafilter K) (t : K → S.Solutions)
    (ht : Tendsto t U (𝓝 ⟨S.center, hc⟩)) :
    ∃ N : Set S.P.T, IsOpen N ∧ (S.P.realise S.s (S.iso.hom z)).val ∈ N ∧
      N ⊆ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∧
      (∀ q : S.P.F.fibre S.s, q.val ∈ N → S.center.map q ∈ S.stab.D.carrier →
        q.val = (S.P.realise S.s (S.iso.hom z)).val) ∧
      ∃ y : K → S.P.T, Tendsto y U (𝓝 (S.P.realise S.s (S.iso.hom z)).val) ∧
        ∀ᶠ k in (U : Filter K), y k ∈ N ∧
          (∃ h : y k ∈ S.P.F.fibre (t k).val.base,
            (t k).val.map ⟨y k, h⟩ ∈ S.stab.D.carrier) ∧
          ∀ q : S.P.F.fibre (t k).val.base, q.val ∈ N →
            (t k).val.map q ∈ S.stab.D.carrier → q.val = y k := by
  classical
  haveI : T2Space X := M.hausdorff
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  have hst : stableRange g (n + S.stab.ℓ) := S.stab.range_ok
  have hxs : S.P.F.proj (S.P.realise S.s (S.iso.hom z)).val = S.s :=
    (S.P.realise S.s (S.iso.hom z)).property
  have htr := S.stab.transverse.2.2 z hz
  have hzn : z ∉ a.domain.curve.nodes := fun h => htr.1 (Or.inl h)
  have hxsm : (S.P.realise S.s (S.iso.hom z)).val ∈ S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) :=
    (mem_smoothLocus_iff_not_mem_nodes (S.P.toData hP) S.s (S.iso.hom z)).2
      (iso_not_mem_nodes S hzn)
  obtain ⟨r, Vb, W, φ, ψ, hr, hVo, hbV, hWo, hxW, hψc, hφc, hφx, hψ0, hWV0, hψ1, hlift0⟩ :=
    Lift.exists_fibre_chart (S.P.toData hP) hst S.s _ hxs hxsm
  have hWV : ∀ y ∈ W, y ∈ S.P.F.smoothLocus 𝓘(ℝ, BaseModel g (n + S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) ∧
      S.P.F.proj y ∈ Vb ∧ φ y ∈ ball (0 : ℂ) r ∧ ψ (φ y) (S.P.F.proj y) = y := hWV0
  have hψ : ∀ w ∈ ball (0 : ℂ) r, ∀ s ∈ Vb,
      ψ w s ∈ W ∧ S.P.F.proj (ψ w s) = s ∧ φ (ψ w s) = w := hψ1
  have hlift : ∀ s ∈ Vb, ∃ h : ℂ → (S.P.geom.norm s).surface.carrier, ∀ w ∈ ball (0 : ℂ) r,
      ((S.P.geom.norm s).ν (h w)).val = ψ w s ∧ ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w ∧
      mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) h w (1 : ℂ) ≠ 0 := hlift0
  have htv : Tendsto (fun k => (t k).val) U (𝓝 S.center) :=
    (continuous_subtype_val.tendsto _).comp ht
  have hbase : Tendsto (fun k => (t k).val.base) U (𝓝 S.s) :=
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp htv
  have hcs : (S.P.geom.norm S.s).IsSmooth 𝓘(ℝ, V) S.center.map := hc.choose_spec.1
  have htk : ∀ k, (S.P.geom.norm (t k).val.base).IsSmooth 𝓘(ℝ, V) (t k).val.map :=
    fun k => (t k).property.choose_spec.1
  let v : ℂ → X := fun w =>
    if h : S.P.F.proj (ψ w S.s) = S.s then S.center.map ⟨ψ w S.s, h⟩ else a.u z
  let u : K → ℂ → X := fun k w =>
    if h : S.P.F.proj (ψ w (t k).val.base) = (t k).val.base then
      (t k).val.map ⟨ψ w (t k).val.base, h⟩ else a.u z
  have hu : ∀ k w, w ∈ ball (0 : ℂ) r → (t k).val.base ∈ Vb →
      ∃ h : ψ w (t k).val.base ∈ S.input.family.fibre (t k).val.base,
        u k w = (t k).val.map ⟨_, h⟩ := by
    intro k w hw hk
    have h := (hψ w hw _ hk).2.1
    exact ⟨h, dif_pos h⟩
  have hv : ∀ w ∈ ball (0 : ℂ) r, ∃ h : ψ w S.center.base ∈ S.input.family.fibre S.center.base,
      v w = S.center.map ⟨_, h⟩ := by
    intro w hw
    have h := (hψ w hw _ hbV).2.1
    exact ⟨h, dif_pos h⟩
  -- the central disc
  obtain ⟨h0, hh0⟩ := hlift S.s hbV
  let N0 := S.P.geom.norm S.s
  let w0 : N0.surface.carrier → X := fun p => S.center.map (N0.ν p)
  have hv_eq : ∀ w ∈ ball (0 : ℂ) r, v w = (w0 ∘ h0) w := by
    intro w hw
    have h1 := (hψ w hw S.s hbV).2.1
    have h2 : N0.ν (h0 w) = ⟨ψ w S.s, h1⟩ := Subtype.ext (hh0 w hw).1
    show v w = S.center.map (N0.ν (h0 w))
    rw [h2]
    exact dif_pos h1
  have hvH : HolomorphicOn J v (ball 0 r) :=
    holomorphicOn_congr isOpen_ball
      (Lift.holomorphicOn_comp J N0.surface w0 h0 hcs (fun w hw => (hh0 w hw).2.1)
        (fun p b => cauchyRiemann S hass S.center hc p b)) hv_eq
  have huH : ∀ᶠ k in (U : Filter K), HolomorphicOn J (u k) (ball 0 r) := by
    filter_upwards [hbase.eventually (hVo.mem_nhds hbV)] with k hk
    obtain ⟨h1, hh1⟩ := hlift _ hk
    let N1 := S.P.geom.norm (t k).val.base
    let w1 : N1.surface.carrier → X := fun p => (t k).val.map (N1.ν p)
    have heq : ∀ w ∈ ball (0 : ℂ) r, u k w = (w1 ∘ h1) w := by
      intro w hw
      have h2 := (hψ w hw _ hk).2.1
      have h3 : N1.ν (h1 w) = ⟨ψ w (t k).val.base, h2⟩ := Subtype.ext (hh1 w hw).1
      show u k w = (t k).val.map (N1.ν (h1 w))
      rw [h3]
      exact dif_pos h2
    exact holomorphicOn_congr isOpen_ball
      (Lift.holomorphicOn_comp J N1.surface w1 h1 (htk k) (fun w hw => (hh1 w hw).2.1)
        (fun p b => cauchyRiemann S hass (t k).val (t k).property p b)) heq
  obtain ⟨m, hm⟩ := exists_half_dim J (a.u z)
  obtain ⟨A⟩ := exists_atlas J m hm
  have hconv : ∀ s : ℝ, s < r → ∀ b : ℝ, 0 < b → ∀ᶠ k in (U : Filter K),
      ∀ w ∈ closedBall (0 : ℂ) s, ‖A.e (u k w) - A.e (v w)‖ < b := by
    intro s hs b hb
    have h := Graph.uniform_coordinates (I := S.input) A.e A.e_cont U (fun k => (t k).val)
      S.center (Graph.continuous_map S.center hcs) htv ψ hVo hbV hψc u v hu hv hs hb
    simpa only [dist_eq_norm] using h
  have hv0 : v 0 = a.u z := by
    have h1 : S.P.F.proj (ψ 0 S.s) = S.s := by rw [hψ0]; exact hxs
    have h2 : (⟨ψ 0 S.s, h1⟩ : S.P.F.fibre S.s) = S.P.realise S.s (S.iso.hom z) :=
      Subtype.ext hψ0
    show dite _ _ _ = _
    rw [dif_pos h1, h2, center_map]
  have hzD : a.u z ∈ S.stab.D.toCodimTwoSubmanifold.interior := by
    refine ⟨hz, fun h => ?_⟩
    have h1 : z ∈ a.u ⁻¹' S.stab.D.bdry := h
    rw [S.stab.transverse.2.1] at h1
    exact h1
  have htrv : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0).toLinearMap ⊔
      S.stab.D.tangent (v 0) = ⊤ := by
    have htot := (normalDerivative_surjective_iff S.stab.D a.domain a.u z).1 htr.2
    have htan : ∀ y : X, y = a.u z →
        (show Submodule ℝ V from S.stab.D.tangent (a.u z)) = S.stab.D.tangent y := by
      rintro y rfl
      rfl
    have hle : (show Submodule ℝ V from
          LinearMap.range (curveDerivative (V := V) a.domain a.u z)) ≤
        (show Submodule ℝ V from
          LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0).toLinearMap) := by
      rintro y ⟨q, rfl⟩
      let f : a.domain.curve.N → N0.surface.carrier := fun p => S.P.norm S.s (S.iso.lift p)
      have hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f :=
        contMDiff_real_of_complex ((S.P.norm S.s).contMDiff.comp S.iso.lift.contMDiff)
      have hfac : a.u ∘ a.domain.curve.ν = w0 ∘ f := by
        funext p
        show a.u (a.domain.curve.ν p) = S.center.map (N0.ν (S.P.norm S.s (S.iso.lift p)))
        have h1 : N0.ν (S.P.norm S.s (S.iso.lift p)) =
            S.P.realise S.s (S.iso.hom (a.domain.curve.ν p)) := by
          show (S.P.geom.norm S.s).ν (S.P.norm S.s (S.iso.lift p)) = _
          rw [← S.P.descent]
          exact congrArg (S.P.realise S.s) (S.iso.hom_ν p).symm
        rw [h1, center_map]
      let b : a.domain.curve.N := S.iso.lift.symm ((S.P.norm S.s).symm (h0 0))
      have hfb : f b = h0 0 := by
        show S.P.norm S.s (S.iso.lift (S.iso.lift.symm ((S.P.norm S.s).symm (h0 0)))) = h0 0
        rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
      have hbz : a.domain.curve.ν b = z := by
        have h1 : N0.ν (h0 0) = S.P.realise S.s (S.iso.hom z) :=
          Subtype.ext ((hh0 0 (mem_ball_self hr)).1.trans hψ0)
        have h2 : N0.ν (h0 0) = S.P.realise S.s (S.iso.hom (a.domain.curve.ν b)) := by
          rw [← hfb]
          show (S.P.geom.norm S.s).ν (S.P.norm S.s (S.iso.lift b)) = _
          rw [← S.P.descent]
          exact congrArg (S.P.realise S.s) (S.iso.hom_ν b).symm
        exact S.iso.hom.injective ((S.P.realise S.s).injective (h2.symm.trans h1))
      have hbr : branchAt a.domain z = b :=
        branchAt_unique a.domain z htr.1 b hbz
      have hm' : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (a.u ∘ a.domain.curve.ν) (branchAt a.domain z)
            (show ℂ from q) : V) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (w0 ∘ f) b (show ℂ from q) := by
        rw [hbr, hfac]
      have hw0d : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w0 (f b) :=
        (hcs (f b)).mdifferentiableAt (by decide)
      have hfd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f b := (hf b).mdifferentiableAt (by decide)
      have hchain := mfderiv_comp b hw0d hfd
      let a' : ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f b (show ℂ from q)
      have hv1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (w0 ∘ f) b (show ℂ from q) : V) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w0 (h0 0) a' := by
        rw [hchain, ← hfb]
        rfl
      have hw0d' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w0 (h0 0) :=
        (hcs (h0 0)).mdifferentiableAt (by decide)
      obtain ⟨c, hc'⟩ := (Lift.range_mfderiv_comp N0.surface w0 h0 hw0d'
        (hh0 0 (mem_ball_self hr)).2.1 (hh0 0 (mem_ball_self hr)).2.2
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w0 (h0 0) a')).2 ⟨a', rfl⟩
      refine ⟨c, ?_⟩
      have hev : v =ᶠ[𝓝 (0 : ℂ)] (w0 ∘ h0) := by
        filter_upwards [ball_mem_nhds (0 : ℂ) hr] with w hw using hv_eq w hw
      have e1 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 : ℂ →L[ℝ] V) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (w0 ∘ h0) 0 := hev.mfderiv_eq
      have e2 : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) v 0 c : V) =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) (w0 ∘ h0) 0 c := DFunLike.congr_fun e1 c
      exact e2.trans (hc'.trans (hv1.symm.trans (hm'.symm.trans
        (curveDerivative_apply a.domain a.u z (show ℂ from q)).symm)))
    exact top_le_iff.1 (htot.ge.trans (sup_le_sup hle (le_of_eq (htan _ hv0))))
  obtain ⟨δ, hδ, hδr, hex, huniq⟩ :=
    Analytic.exists_unique_crossing A S.stab.D.toCodimTwoSubmanifold (U : Filter K) u v hr hvH huH
      hconv (by rw [hv0]; exact hzD) htrv
  obtain ⟨δ2, hδ2, -, -, huniq2⟩ :=
    Analytic.exists_unique_crossing A S.stab.D.toCodimTwoSubmanifold (pure () : Filter Unit)
      (fun _ => v) v hr hvH (Filter.eventually_pure.2 hvH)
      (fun s _ b hb => Filter.eventually_pure.2 (fun w _ => by simpa using hb))
      (by rw [hv0]; exact hzD) htrv
  have hcent : ∀ w ∈ closedBall (0 : ℂ) δ2, v w ∈ S.stab.D.carrier → w = 0 := by
    intro w hw hD
    have h : ‖w‖ ≤ 0 := le_of_forall_pos_le_add (fun ε hε => by
      rw [zero_add]
      exact Filter.eventually_pure.1 (huniq2 ε hε) w hw hD)
    exact norm_le_zero_iff.1 h
  have hδ' : 0 < min δ δ2 := lt_min hδ hδ2
  have hNo : IsOpen (W ∩ φ ⁻¹' ball (0 : ℂ) (min δ δ2)) :=
    ContinuousOn.isOpen_inter_preimage hφc hWo isOpen_ball
  have hxN : (S.P.realise S.s (S.iso.hom z)).val ∈ W ∩ φ ⁻¹' ball (0 : ℂ) (min δ δ2) := by
    refine ⟨hxW, ?_⟩
    show φ _ ∈ ball (0 : ℂ) (min δ δ2)
    rw [hφx]
    exact mem_ball_self hδ'
  have hex' : ∀ k, ∃ w : ℂ,
      (∃ w', w' ∈ closedBall (0 : ℂ) δ ∧ u k w' ∈ S.stab.D.carrier) →
        w ∈ closedBall (0 : ℂ) δ ∧ u k w ∈ S.stab.D.carrier := by
    intro k
    by_cases h : ∃ w', w' ∈ closedBall (0 : ℂ) δ ∧ u k w' ∈ S.stab.D.carrier
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose wk hwk using hex'
  have hwk' : ∀ᶠ k in (U : Filter K),
      wk k ∈ closedBall (0 : ℂ) δ ∧ u k (wk k) ∈ S.stab.D.carrier := by
    filter_upwards [hex] with k hk
    exact hwk k hk.exists
  have hwk0 : Tendsto wk U (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [huniq (ε / 2) (half_pos hε), hwk'] with k h1 h2
    rw [dist_zero_right]
    exact (h1 _ h2.1 h2.2).trans_lt (half_lt_self hε)
  have hy : Tendsto (fun k => ψ (wk k) (t k).val.base) U
      (𝓝 (S.P.realise S.s (S.iso.hom z)).val) := by
    have h1 : ContinuousAt (fun p : ℂ × S.P.B => ψ p.1 p.2) (0, S.s) :=
      ContinuousOn.continuousAt hψc ((isOpen_ball.prod hVo).mem_nhds ⟨mem_ball_self hr, hbV⟩)
    have h2 : Tendsto (fun k => ψ (wk k) (t k).val.base) U (𝓝 (ψ 0 S.s)) :=
      h1.tendsto.comp (hwk0.prod_mk_nhds hbase)
    rwa [hψ0] at h2
  refine ⟨W ∩ φ ⁻¹' ball (0 : ℂ) (min δ δ2), hNo, hxN, fun y hy => (hWV y hy.1).1, ?_,
    fun k => ψ (wk k) (t k).val.base, hy, ?_⟩
  · intro q hqN hqD
    have hq : S.P.F.proj q.val = S.s := q.property
    have h4 := (hWV q.val hqN.1).2.2.2
    rw [hq] at h4
    have h5 : v (φ q.val) = S.center.map q := by
      have h1 : S.P.F.proj (ψ (φ q.val) S.s) = S.s := by rw [h4]; exact hq
      have h2 : (⟨ψ (φ q.val) S.s, h1⟩ : S.P.F.fibre S.s) = q := Subtype.ext h4
      show dite _ _ _ = _
      rw [dif_pos h1, h2]
    have h6 : φ q.val = 0 :=
      hcent _ (closedBall_subset_closedBall (min_le_right _ _) (ball_subset_closedBall hqN.2))
        (by rw [h5]; exact hqD)
    rw [h6, hψ0] at h4
    exact h4.symm
  · filter_upwards [hwk', hex, hbase.eventually (hVo.mem_nhds hbV),
      hy.eventually (hNo.mem_nhds hxN)] with k hw huk hk hyN
    have hwr : wk k ∈ ball (0 : ℂ) r := closedBall_subset_ball hδr hw.1
    refine ⟨hyN, ?_, ?_⟩
    · have h := (hψ (wk k) hwr _ hk).2.1
      refine ⟨h, ?_⟩
      have e : u k (wk k) = (t k).val.map ⟨ψ (wk k) (t k).val.base, h⟩ := dif_pos h
      exact e ▸ hw.2
    · intro q hqN hqD
      have hq : S.P.F.proj q.val = (t k).val.base := q.property
      have h4 := (hWV q.val hqN.1).2.2.2
      rw [hq] at h4
      have h5 : u k (φ q.val) = (t k).val.map q := by
        have h1 : S.P.F.proj (ψ (φ q.val) (t k).val.base) = (t k).val.base := by
          rw [h4]; exact hq
        have h2 : (⟨ψ (φ q.val) (t k).val.base, h1⟩ : S.P.F.fibre (t k).val.base) = q :=
          Subtype.ext h4
        show dite _ _ _ = _
        rw [dif_pos h1, h2]
      have h6 : φ q.val = wk k :=
        huk.unique ⟨closedBall_subset_closedBall (min_le_left _ _)
          (ball_subset_closedBall hqN.2), by rw [h5]; exact hqD⟩ hw
      rw [h6] at h4
      exact h4.symm

/-- All crossings of the central curve with the divisor persist, and the nearby solutions have
no others. -/
theorem persist [IsEmpty ι] (hol : atlas.Holomorphic) (hass : S.Assembled)
    (hc : S.center.IsModuliPoint S.input) {K : Type} (U : Ultrafilter K) (t : K → S.Solutions)
    (ht : Tendsto t U (𝓝 ⟨S.center, hc⟩)) :
    Finite ↥(a.u ⁻¹' S.stab.D.carrier) ∧
    ∃ y : ↥(a.u ⁻¹' S.stab.D.carrier) → ∀ k, (S.P.obj (t k).val.base).val.curve.C,
      (∀ z, Tendsto (fun k => (S.P.realise _ (y z k)).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom z.val)).val)) ∧
      ∀ᶠ k in (U : Filter K),
        (∀ z, y z k ∉ (S.P.obj (t k).val.base).val.curve.nodes) ∧
        (∀ z (i : Fin n),
          (S.P.obj (t k).val.base).val.mark (Fin.castAdd S.stab.ℓ i) ≠ y z k) ∧
        Function.Injective (fun z => y z k) ∧
        (∀ q, (t k).val.map (S.P.realise _ q) ∈ S.stab.D.carrier ↔ ∃ z, q = y z k) := by
  classical
  haveI : T2Space X := M.hausdorff
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  haveI : T2Space S.P.B := S.P.geom.base_hausdorff
  have hP := holomorphicPatch S hol
  choose N hNo hxN hsm hcent y hy hev using
    fun z : ↥(a.u ⁻¹' S.stab.D.carrier) => local_crossing S hP hass hc z.2 U t ht
  have hinj : Function.Injective
      (fun z : ↥(a.u ⁻¹' S.stab.D.carrier) => (S.P.realise S.s (S.iso.hom z.val)).val) :=
    fun z z' h => Subtype.ext (S.iso.hom.injective
      ((S.P.realise S.s).injective (Subtype.ext h)))
  have hfin : Finite ↥(a.u ⁻¹' S.stab.D.carrier) := by
    have hu : Continuous a.u :=
      (a.domain.curve.isQuotientMap.continuous_iff).2 (ContMDiff.continuous a.smooth)
    haveI : CompactSpace a.domain.curve.C :=
      ⟨(a.domain.curve.ν_surjective.range_eq) ▸
        isCompact_range a.domain.curve.isQuotientMap.continuous⟩
    haveI : CompactSpace ↥(a.u ⁻¹' S.stab.D.carrier) :=
      isCompact_iff_compactSpace.1 (S.stab.D.compact.isClosed.preimage hu).isCompact
    haveI : DiscreteTopology ↥(a.u ⁻¹' S.stab.D.carrier) := by
      refine singletons_open_iff_discrete.1 (fun z => ?_)
      have ho : IsOpen ((fun w : ↥(a.u ⁻¹' S.stab.D.carrier) =>
          (S.P.realise S.s (S.iso.hom w.val)).val) ⁻¹' N z) :=
        (hNo z).preimage (continuous_subtype_val.comp ((S.P.realise S.s).continuous.comp
          ((continuous_iso_hom S).comp continuous_subtype_val)))
      have he : ({z} : Set ↥(a.u ⁻¹' S.stab.D.carrier)) =
          (fun w => (S.P.realise S.s (S.iso.hom w.val)).val) ⁻¹' N z := by
        ext w
        refine ⟨fun h => ?_, fun h => ?_⟩
        · rw [Set.mem_singleton_iff] at h
          subst h
          exact hxN w
        · refine hinj (hcent z _ h ?_)
          rw [center_map]
          exact w.2
      rw [he]
      exact ho
    exact finite_of_compact_of_discrete
  haveI := hfin
  let y' : ↥(a.u ⁻¹' S.stab.D.carrier) → ∀ k, (S.P.obj (t k).val.base).val.curve.C :=
    fun z k =>
      if h : S.P.F.proj (y z k) = (t k).val.base then (S.P.realise _).symm ⟨y z k, h⟩
      else Classical.choice (S.P.obj (t k).val.base).val.curve.connected.toNonempty
  have hreal : ∀ᶠ k in (U : Filter K), ∀ z, (S.P.realise _ (y' z k)).val = y z k := by
    refine eventually_all.2 (fun z => ?_)
    filter_upwards [hev z] with k hk
    obtain ⟨-, ⟨h, -⟩, -⟩ := hk
    have h' : S.P.F.proj (y z k) = (t k).val.base := h
    have e : y' z k = (S.P.realise _).symm ⟨y z k, h'⟩ := dif_pos h'
    rw [e, Homeomorph.apply_symm_apply]
  refine ⟨hfin, y', fun z => ?_, ?_⟩
  · refine (hy z).congr' ?_
    filter_upwards [hreal] with k hk using (hk z).symm
  have htv : Tendsto (fun k => (t k).val) U (𝓝 S.center) :=
    (continuous_subtype_val.tendsto _).comp ht
  have hbase : Tendsto (fun k => (t k).val.base) U (𝓝 S.s) :=
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp htv
  have hmarks : ∀ᶠ k in (U : Filter K), ∀ z (i : Fin n),
      S.P.F.mark (Fin.castAdd S.stab.ℓ i) (t k).val.base ≠ y z k := by
    refine eventually_all.2 (fun z => eventually_all.2 (fun i => ?_))
    have h1 : Tendsto (fun k => S.P.F.mark (Fin.castAdd S.stab.ℓ i) (t k).val.base) U
        (𝓝 (S.P.F.mark (Fin.castAdd S.stab.ℓ i) S.s)) :=
      ((S.P.sections _).continuous.tendsto _).comp hbase
    refine eventually_ne_of_tendsto h1 (hy z) (fun h => ?_)
    have h2 : (S.iso.hom (a.domain.mark i) : (S.P.obj S.s).val.curve.C) =
        (S.P.obj S.s).val.mark (Fin.castAdd S.stab.ℓ i) := by
      have h3 := S.iso.hom_mark (finSumFinEquiv (Sum.inl i))
      rw [addMarks_old] at h3
      rwa [finSumFinEquiv_apply_left] at h3
    have h4 : (S.P.realise S.s (S.iso.hom (a.domain.mark i))).val =
        (S.P.realise S.s (S.iso.hom z.val)).val := by
      rw [h2, S.P.mark]
      exact h
    have h5 : a.domain.mark i = z.val :=
      S.iso.hom.injective ((S.P.realise S.s).injective (Subtype.ext h4))
    exact (S.stab.transverse.2.2 z.val z.2).1 (Or.inr ⟨i, h5⟩)
  have hsep : ∀ᶠ k in (U : Filter K), ∀ z z', y z k = y z' k → z = z' := by
    refine eventually_all.2 (fun z => eventually_all.2 (fun z' => ?_))
    by_cases h : z = z'
    · exact Eventually.of_forall (fun _ _ => h)
    · filter_upwards [eventually_ne_of_tendsto (hy z) (hy z') (fun e => h (hinj e))] with k hk e
      exact (hk e).elim
  have hcov : ∀ᶠ k in (U : Filter K), ∀ q : S.P.F.fibre (t k).val.base,
      (t k).val.map q ∈ S.stab.D.carrier → ∃ z, q.val ∈ N z := by
    by_contra hcon
    rw [← Ultrafilter.eventually_not] at hcon
    have hne : ∀ k, Nonempty (S.P.F.fibre (t k).val.base) :=
      fun k => Graph.nonempty_fibre (I := S.input) (t k).val.base
    have hch : ∀ k, ∃ q : S.P.F.fibre (t k).val.base,
        (¬ ∀ q : S.P.F.fibre (t k).val.base,
          (t k).val.map q ∈ S.stab.D.carrier → ∃ z, q.val ∈ N z) →
        (t k).val.map q ∈ S.stab.D.carrier ∧ ∀ z, q.val ∉ N z := by
      intro k
      by_cases h : ∀ q : S.P.F.fibre (t k).val.base,
          (t k).val.map q ∈ S.stab.D.carrier → ∃ z, q.val ∈ N z
      · exact ⟨Classical.choice (hne k), fun h' => (h' h).elim⟩
      · obtain ⟨q, hq⟩ := not_forall.1 h
        rw [Classical.not_imp, not_exists] at hq
        exact ⟨q, fun _ => hq⟩
    choose q hq using hch
    have hq' : ∀ᶠ k in (U : Filter K),
        (t k).val.map (q k) ∈ S.stab.D.carrier ∧ ∀ z, (q k).val ∉ N z := by
      filter_upwards [hcon] with k hk using hq k hk
    haveI : LocallyCompactSpace S.P.B :=
      ChartedSpace.locallyCompactSpace (BaseModel g (n + S.stab.ℓ)) S.P.B
    obtain ⟨Kc, hKc, hKn⟩ := exists_compact_mem_nhds S.s
    have hmem : (U.map (fun k => (q k).val) : Filter S.P.T) ≤ 𝓟 (S.P.F.proj ⁻¹' Kc) := by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      filter_upwards [hbase.eventually hKn] with k hk
      show S.P.F.proj (q k).val ∈ Kc
      have h : S.P.F.proj (q k).val = (t k).val.base := (q k).property
      rw [h]
      exact hk
    obtain ⟨p, -, hp⟩ := (S.P.proper Kc hKc).ultrafilter_le_nhds _ hmem
    have hqp : Tendsto (fun k => (q k).val) U (𝓝 p) := hp
    have hcs : (S.P.geom.norm S.s).IsSmooth 𝓘(ℝ, V) S.center.map := hc.choose_spec.1
    obtain ⟨hps, hmap⟩ := Graph.tendsto_map (I := S.input) U (fun k => (t k).val) S.center
      (Graph.continuous_map S.center hcs) htv q hqp
    have hD : S.center.map ⟨p, hps⟩ ∈ S.stab.D.carrier :=
      S.stab.D.compact.isClosed.mem_of_tendsto hmap (hq'.mono fun k hk => hk.1)
    let z0 : a.domain.curve.C := S.iso.hom.symm ((S.P.realise S.s).symm ⟨p, hps⟩)
    have hz0 : (S.P.realise S.s (S.iso.hom z0)) = ⟨p, hps⟩ := by
      have h : (S.iso.hom z0 : (S.P.obj S.s).val.curve.C) = (S.P.realise S.s).symm ⟨p, hps⟩ :=
        S.iso.hom.apply_symm_apply _
      rw [h, Homeomorph.apply_symm_apply]
    have hz0D : z0 ∈ a.u ⁻¹' S.stab.D.carrier := by
      show a.u z0 ∈ S.stab.D.carrier
      rw [← center_map S z0, hz0]
      exact hD
    have hpN : p ∈ N ⟨z0, hz0D⟩ := by
      have h := hxN ⟨z0, hz0D⟩
      rwa [show (S.P.realise S.s (S.iso.hom z0)).val = p from congrArg Subtype.val hz0] at h
    have hfalse : ∀ᶠ k in (U : Filter K), False := by
      filter_upwards [hqp.eventually ((hNo ⟨z0, hz0D⟩).mem_nhds hpN), hq'] with k h1 h2
      exact h2.2 _ h1
    exact (Filter.eventually_false_iff_eq_bot.1 hfalse ▸ U.neBot').ne rfl
  filter_upwards [hreal, hmarks, hsep, hcov, eventually_all.2 hev] with k hr hm hs hcv he
  refine ⟨fun z => ?_, fun z i h => ?_, fun z z' h => ?_, fun q => ⟨fun hD => ?_, ?_⟩⟩
  · refine (mem_smoothLocus_iff_not_mem_nodes (S.P.toData hP) _ (y' z k)).1 ?_
    have h : (S.P.realise _ (y' z k)).val ∈ S.P.F.smoothLocus
        𝓘(ℝ, BaseModel g (n + S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + S.stab.ℓ)) := by
      rw [hr z]
      exact hsm z (he z).1
    exact h
  · refine hm z i ?_
    rw [← S.P.mark, h, hr z]
  · refine hs z z' ?_
    have h' : y' z k = y' z' k := h
    rw [← hr z, ← hr z', h']
  · obtain ⟨z, hz⟩ := hcv _ hD
    have h1 := (he z).2.2 _ hz hD
    refine ⟨z, (S.P.realise _).injective (Subtype.ext ?_)⟩
    rw [h1, hr z]
  · rintro ⟨z, rfl⟩
    obtain ⟨-, ⟨h, hD⟩, -⟩ := he z
    have e : S.P.realise _ (y' z k) = ⟨y z k, h⟩ := Subtype.ext (hr z)
    rw [e]
    exact hD

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Persist
