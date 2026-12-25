import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Normal.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly.Basic

/-!
# A diagonal subsequence of fibre isomorphisms on the smooth locus

Deligne–Mumford 1969, §1, Theorem (1.11).  Countably many product charts cover the smooth part
of the central fibre.  On each of them the isomorphisms form a normal family, and a diagonal
subsequence converges on all of them at once.  A point of a nearby fibre close to `z₀` lies on
a disc of the same product chart as `z₀`, with disc coordinate close to that of `z₀`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Limit

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly

/-- Sequential continuous convergence gives convergence along the product filter. -/
theorem tendsto_prod_of_seq {X : Type*} [TopologicalSpace X] (G : ℕ → ℂ → X) (w₀ : ℂ) (y : X)
    (h : ∀ w : ℕ → ℂ, Tendsto w atTop (𝓝 w₀) → Tendsto (fun k => G k (w k)) atTop (𝓝 y)) :
    Tendsto (fun z : ℕ × ℂ => G z.1 z.2) (atTop ×ˢ 𝓝 w₀) (𝓝 y) := by
  classical
  rw [_root_.tendsto_nhds]
  intro O hO hyO
  by_contra hcon
  have hfr : ∀ m : ℕ, ∃ᶠ k in atTop, ∃ w ∈ ball w₀ (1 / ((m : ℝ) + 1)), G k w ∉ O := by
    intro m
    by_contra hm
    refine hcon ?_
    rw [not_frequently] at hm
    have h1 : ∀ᶠ k in atTop, ∀ w ∈ ball w₀ (1 / ((m : ℝ) + 1)), G k w ∈ O := by
      filter_upwards [hm] with k hk w hw
      by_contra hc
      exact hk ⟨w, hw, hc⟩
    have h2 : ball w₀ (1 / ((m : ℝ) + 1)) ∈ 𝓝 w₀ := ball_mem_nhds _ (by positivity)
    have h3 : ∀ᶠ z : ℕ × ℂ in atTop ×ˢ 𝓝 w₀,
        (∀ w ∈ ball w₀ (1 / ((m : ℝ) + 1)), G z.1 w ∈ O) ∧
          z.2 ∈ ball w₀ (1 / ((m : ℝ) + 1)) :=
      (h1.prod_inl _).and (Eventually.prod_inr h2 _)
    exact h3.mono fun z hz => hz.1 _ hz.2
  obtain ⟨φ, hφ, hP⟩ := extraction_forall_of_frequently hfr
  choose W hW hWO using hP
  set w : ℕ → ℂ := fun k => if h : ∃ m, φ m = k then W h.choose else w₀ with hwdef
  have hwφ : ∀ m, w (φ m) = W m := by
    intro m
    have hex : ∃ m', φ m' = φ m := ⟨m, rfl⟩
    have h1 : w (φ m) = W hex.choose := dif_pos hex
    rw [h1, hφ.injective hex.choose_spec]
  have hwt : Tendsto w atTop (𝓝 w₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
    refine ⟨φ M, fun k hk => ?_⟩
    by_cases hex : ∃ m, φ m = k
    · obtain ⟨m, rfl⟩ := hex
      rw [hwφ]
      have hMm : M ≤ m := hφ.le_iff_le.1 hk
      exact lt_of_lt_of_le (mem_ball.1 (hW m)) (le_trans (Nat.one_div_le_one_div hMm) hM.le)
    · have h1 : w k = w₀ := dif_neg hex
      rw [h1, dist_self]
      exact hε
  have h1 := (h w hwt).comp hφ.tendsto_atTop
  obtain ⟨m, hm⟩ := (h1.eventually (hO.mem_nhds hyO)).exists
  refine hWO m ?_
  rw [← hwφ m]
  exact hm

variable {g n : ℕ} (F : CurveFamilyData g n)

/-- A family of holomorphic discs in the nearby fibres around a smooth point, together with a
continuous disc coordinate on a neighbourhood of that point. -/
theorem exists_discs (b : F.B) {p : F.T} (hp : F.F.proj p = b) (hs : p ∈ Sm F) :
    ∃ (V : Set F.B) (U : Set F.T) (Ψ : ℂ → F.B → F.T) (κ : F.T → ℂ),
      IsOpen V ∧ b ∈ V ∧ IsOpen U ∧ p ∈ U ∧ ContinuousOn κ U ∧
      ContinuousOn (fun q : ℂ × F.B => Ψ q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V) ∧
      (∀ a ∈ V, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => Ψ w a)
        (ball (0 : ℂ) 4)) ∧
      (∀ a ∈ V, InjOn (fun w => Ψ w a) (ball (0 : ℂ) 4)) ∧
      (∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, F.F.proj (Ψ w a) = a ∧ Ψ w a ∈ Sm F) ∧
      (∀ z ∈ U, F.F.proj z ∈ V → κ z ∈ ball (0 : ℂ) 1 ∧ Ψ (κ z) (F.F.proj z) = z) := by
  letI : IsManifold 𝓘(ℂ, TotalModel g n) ω F.T := F.analyticT
  letI : IsManifold 𝓘(ℂ, BaseModel g n) ω F.B := F.analyticB
  obtain ⟨Φ, hpΦ, hΦp, -, hsymm, hover⟩ := exists_disc F b hp hs
  set e := chartAt (BaseModel g n) b with he
  have hbs : b ∈ e.source := mem_chart_source _ b
  have h0 : (e b, (0 : ℂ)) ∈ Φ.target := hΦp ▸ Φ.map_source hpΦ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Φ.open_target _ h0
  have hbox : ∀ s ∈ ball (e b) ε, ∀ ζ : ℂ, ‖ζ‖ < ε → (s, ζ) ∈ Φ.target := by
    intro s hs' ζ hζ
    apply hball
    rw [← ball_prod_same]
    exact ⟨hs', by simpa using hζ⟩
  set r : ℂ := ((ε / 4 : ℝ) : ℂ) with hr
  have hrn : ‖r‖ = ε / 4 := by
    rw [hr, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hr0 : r ≠ 0 := by
    rw [← norm_ne_zero_iff, hrn]
    positivity
  set V : Set F.B := e.source ∩ e ⁻¹' ball (e b) ε with hV
  set U : Set F.T := Φ.source ∩ Φ ⁻¹' {q | ‖q.2‖ < ε / 4} with hU
  have htarget : ∀ a ∈ V, ∀ w ∈ ball (0 : ℂ) 4, (e a, r * w) ∈ Φ.target := by
    intro a ha w hw
    refine hbox _ ha.2 _ ?_
    rw [norm_mul, hrn]
    have h1 := mem_ball_zero_iff.1 hw
    calc ε / 4 * ‖w‖ < ε / 4 * 4 := mul_lt_mul_of_pos_left h1 (by positivity)
      _ = ε := by ring
  have hlin : ContDiff ℂ ω fun w : ℂ => r * w := contDiff_const.mul contDiff_id
  refine ⟨V, U, fun w a => Φ.symm (e a, r * w), fun z => r⁻¹ * (Φ z).2,
    e.isOpen_inter_preimage isOpen_ball, ⟨hbs, mem_ball_self hε⟩,
    Φ.isOpen_inter_preimage (isOpen_lt continuous_snd.norm continuous_const), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · refine ⟨hpΦ, ?_⟩
    change ‖(Φ p).2‖ < ε / 4
    rw [hΦp]
    change ‖(0 : ℂ)‖ < ε / 4
    rw [norm_zero]
    positivity
  · exact continuousOn_const.mul
      ((continuous_snd.comp_continuousOn Φ.continuousOn).mono inter_subset_left)
  · have h1 : ContinuousOn (fun q : ℂ × F.B => (e q.2, r * q.1)) (ball (0 : ℂ) 4 ×ˢ V) := by
      refine ContinuousOn.prod ?_ ?_
      · exact e.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2.1
      · exact (continuous_const.mul continuous_fst).continuousOn
    exact Φ.continuousOn_symm.comp h1 fun q hq => htarget q.2 hq.2 q.1 hq.1
  · intro a ha
    have h1 : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun w : ℂ => (e a, r * w)) :=
      (contDiff_const.prod hlin).contMDiff
    exact hsymm.comp h1.contMDiffOn fun w hw => htarget a ha w hw
  · intro a ha w hw w' hw' hww
    have h1 := Φ.symm.injOn (by simpa using htarget a ha w hw)
      (by simpa using htarget a ha w' hw') hww
    exact mul_left_cancel₀ hr0 (Prod.ext_iff.1 h1).2
  · intro a ha w hw
    have hq := htarget a ha w hw
    set x := Φ.symm (e a, r * w) with hx
    have hxs : x ∈ Φ.source := Φ.map_target hq
    have hΦx : Φ x = (e a, r * w) := Φ.right_inv hq
    have hpa : F.F.proj x = a := by
      have h1 := hover x hxs
      refine e.injOn h1.1 ha.1 ?_
      rw [← h1.2, hΦx]
    refine ⟨hpa, ?_⟩
    change Function.Surjective
      (mfderiv 𝓘(ℝ, TotalModel g n) 𝓘(ℝ, BaseModel g n) F.F.proj x)
    rw [surjective_real_iff (E := TotalModel g n) (F' := BaseModel g n) F.F.proj x
      (F.hol.mdifferentiableAt le_top)]
    set σ : F.B → F.T := fun s => Φ.symm (e s, r * w) with hσ
    have hbase : ∀ᶠ s in 𝓝 a, s ∈ e.source ∧ (e s, r * w) ∈ Φ.target := by
      have h1 : ContinuousAt (fun s => (e s, r * w)) a :=
        (e.continuousAt ha.1).prod continuousAt_const
      exact Filter.Eventually.and (e.open_source.mem_nhds ha.1)
        (h1.preimage_mem_nhds (Φ.open_target.mem_nhds hq))
    have hsec : F.F.proj ∘ σ =ᶠ[𝓝 a] id := by
      filter_upwards [hbase] with s hs'
      have hys : σ s ∈ Φ.source := Φ.map_target hs'.2
      have h1 := hover (σ s) hys
      refine e.injOn h1.1 hs'.1 ?_
      rw [← h1.2]
      change (Φ (Φ.symm (e s, r * w))).1 = e (id s)
      rw [Φ.right_inv hs'.2]
      rfl
    have hσd : MDifferentiableAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) σ a := by
      have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω
          (fun s => (e s, r * w)) a := by
        have h2 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω e a :=
          contMDiffAt_of_mem_maximalAtlas
            (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, BaseModel g n)) (n := ω) b) ha.1
        exact h2.prod_mk_space contMDiffAt_const
      have h3 := hsymm.contMDiffAt (Φ.open_target.mem_nhds hq)
      exact (h3.comp a h1).mdifferentiableAt le_top
    have hpd : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (σ a) :=
      F.hol.mdifferentiableAt le_top
    have hid : mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) (F.F.proj ∘ σ) a =
        ContinuousLinearMap.id ℂ (BaseModel g n) := by
      rw [hsec.mfderiv_eq, mfderiv_id]
      rfl
    rw [mfderiv_comp a hpd hσd] at hid
    intro v
    refine ⟨mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) σ a v, ?_⟩
    exact DFunLike.congr_fun hid v
  · intro z hz hzV
    refine ⟨?_, ?_⟩
    · have h1 : ‖(Φ z).2‖ < ε / 4 := hz.2
      rw [mem_ball_zero_iff, norm_mul, norm_inv, hrn, inv_mul_lt_iff₀ (by positivity), mul_one]
      exact h1
    · change Φ.symm (e (F.F.proj z), r * (r⁻¹ * (Φ z).2)) = z
      rw [mul_inv_cancel_left₀ hr0, ← (hover z hz.1).2]
      exact Φ.left_inv hz.1

/-- **A diagonal subsequence converges on the whole smooth part of the central fibre.** -/
theorem exists_limit : ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B)
    (a c : ℕ → F.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z₀ : F.T, F.F.proj z₀ = b →
        z₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ y₀ : F.T, F.F.proj y₀ = b ∧
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            Tendsto (fun k => (F.realise (a (φ k)) (x k)).val) atTop (𝓝 z₀) →
            Tendsto (fun k => (F.realise (c (φ k)) ((e (φ k)).hom (x k))).val) atTop (𝓝 y₀) := by
  intro g n hs F b a c ha hc e
  classical
  choose V U Ψ κ hVo hbV hUo hpU hκ hΨc hΨh hΨi hΨp hcov using
    fun p : {p : F.T // F.F.proj p = b ∧ p ∈ Sm F} => exists_discs F b p.2.1 p.2.2
  have hsc : SecondCountableTopology (F.obj b).val.curve.N := by
    apply ChartedSpace.secondCountable_of_sigmaCompact ℂ
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun p => mu F b ⁻¹' U p) (fun p => (hUo p).preimage (contMDiff_mu F b).continuous)
  have hcover : ∀ z₀ : F.T, F.F.proj z₀ = b → z₀ ∈ Sm F → ∃ p ∈ T, z₀ ∈ U p := by
    intro z₀ h1 h2
    obtain ⟨z, hz⟩ := mu_surj F b h1
    have hz' : z ∈ ⋃ p, mu F b ⁻¹' U p := by
      refine mem_iUnion.2 ⟨⟨z₀, h1, h2⟩, ?_⟩
      change mu F b z ∈ U ⟨z₀, h1, h2⟩
      rw [hz]
      exact hpU ⟨z₀, h1, h2⟩
    rw [← hTU] at hz'
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 hz'
    exact ⟨p, hp, hz ▸ hzp⟩
  rcases T.eq_empty_or_nonempty with hT0 | hTne
  · refine ⟨id, strictMono_id, fun z₀ h1 h2 => ?_⟩
    obtain ⟨p, hp, -⟩ := hcover z₀ h1 h2
    rw [hT0] at hp
    exact hp.elim
  obtain ⟨q, hq⟩ := hT.exists_eq_range hTne
  have step : ∀ (i : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ (χ : ℕ → ℕ) (h : ℂ → F.T),
      StrictMono χ ∧ (∀ w ∈ ball (0 : ℂ) 2, F.F.proj (h w) = b) ∧
      ∀ w₀ ∈ ball (0 : ℂ) 2,
        Tendsto (fun z : ℕ × ℂ => Rm F a c e (ψ (χ z.1)) (Ψ (q i) z.2 (a (ψ (χ z.1)))))
          (atTop ×ˢ 𝓝 w₀) (𝓝 (h w₀)) := by
    intro i ψ hψ
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ha.comp hψ.tendsto_atTop).eventually ((hVo (q i)).mem_nhds (hbV (q i))))
    obtain ⟨φ, h, hφ, -, hproj, hlim⟩ := Normal.normal_on_discs g n hs F b (V (q i)) 1
      (fun _ => Ψ (q i)) (hVo _) (hbV _) (fun _ => hΨc _) (fun _ => hΨh _) (fun _ => hΨi _)
      (fun _ => hΨp _)
      (fun k => a (ψ (k + N))) (fun k => c (ψ (k + N))) (fun k => hN _ (Nat.le_add_left N k))
      (ha.comp (hψ.tendsto_atTop.comp (tendsto_add_atTop_nat N)))
      (hc.comp (hψ.tendsto_atTop.comp (tendsto_add_atTop_nat N)))
      (fun k => e (ψ (k + N)))
    refine ⟨fun k => φ k + N, h 0, fun k l hkl => Nat.add_lt_add_right (hφ hkl) N, hproj 0,
      fun w₀ hw₀ => ?_⟩
    refine tendsto_prod_of_seq
      (fun k w => Rm F a c e (ψ (φ k + N)) (Ψ (q i) w (a (ψ (φ k + N))))) w₀ _ (fun w hw => ?_)
    have hb4 : ∀ᶠ k in atTop, w k ∈ ball (0 : ℂ) 4 :=
      hw.eventually (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hw₀))
    have hV : ∀ k, a (ψ (φ k + N)) ∈ V (q i) := fun k => hN _ (Nat.le_add_left N (φ k))
    have hne : ∀ k, Nonempty (F.obj (a (ψ (φ k + N)))).val.curve.C := fun k =>
      (F.obj (a (ψ (φ k + N)))).val.curve.connected.toNonempty
    let x : ∀ k, (F.obj (a (ψ (φ k + N)))).val.curve.C := fun k =>
      if h : w k ∈ ball (0 : ℂ) 4 then
        (F.realise (a (ψ (φ k + N)))).symm
          ⟨Ψ (q i) (w k) (a (ψ (φ k + N))), (hΨp (q i) _ (hV k) _ h).1⟩
      else Classical.choice (hne k)
    have hx : ∀ᶠ k in atTop, (F.realise (a (ψ (φ k + N))) (x k)).val =
        Ψ (q i) (w k) (a (ψ (φ k + N))) := by
      filter_upwards [hb4] with k hk
      simp only [x, dif_pos hk, Homeomorph.apply_symm_apply]
    refine (hlim 0 w w₀ hw₀ hw x hx).congr' ?_
    filter_upwards [hx] with k hk
    show _ = Rm F a c e (ψ (φ k + N)) (Ψ (q i) (w k) (a (ψ (φ k + N))))
    rw [← hk, Rm_realise]
  choose χ h hχ hproj hlim using step
  let S : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun i => Nat.rec
    ⟨χ 0 id strictMono_id, hχ 0 id strictMono_id⟩
    (fun i prev => ⟨prev.1 ∘ χ (i + 1) prev.1 prev.2,
      prev.2.comp (hχ (i + 1) prev.1 prev.2)⟩) i
  have hS : ∀ i, ∃ y : ℂ → F.T, (∀ w ∈ ball (0 : ℂ) 2, F.F.proj (y w) = b) ∧
      ∀ w₀ ∈ ball (0 : ℂ) 2,
        Tendsto (fun z : ℕ × ℂ => Rm F a c e ((S i).1 z.1) (Ψ (q i) z.2 (a ((S i).1 z.1))))
          (atTop ×ˢ 𝓝 w₀) (𝓝 (y w₀)) := by
    intro i
    cases i with
    | zero => exact ⟨h 0 id strictMono_id, hproj 0 id strictMono_id, hlim 0 id strictMono_id⟩
    | succ i =>
      exact ⟨h (i + 1) (S i).1 (S i).2, hproj (i + 1) (S i).1 (S i).2,
        hlim (i + 1) (S i).1 (S i).2⟩
  have hnest : ∀ i k, i ≤ k → ∃ τ : ℕ → ℕ, StrictMono τ ∧ (S k).1 = (S i).1 ∘ τ := by
    intro i k hik
    induction k, hik using Nat.le_induction with
    | base => exact ⟨id, strictMono_id, rfl⟩
    | succ k _ ih =>
      obtain ⟨τ, hτ, hτe⟩ := ih
      refine ⟨τ ∘ χ (k + 1) (S k).1 (S k).2, hτ.comp (hχ _ _ _), ?_⟩
      change (S k).1 ∘ χ (k + 1) (S k).1 (S k).2 = (S i).1 ∘ (τ ∘ χ (k + 1) (S k).1 (S k).2)
      exact congrArg (· ∘ χ (k + 1) (S k).1 (S k).2) hτe
  have hmono : StrictMono fun k => (S k).1 k := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (S k).1 k < (S k).1 (χ (k + 1) (S k).1 (S k).2 (k + 1))
    exact (S k).2 (lt_of_lt_of_le k.lt_succ_self ((hχ _ _ _).id_le _))
  refine ⟨fun k => (S k).1 k, hmono, fun z₀ h1 h2 => ?_⟩
  obtain ⟨p, hp, hzp⟩ := hcover z₀ h1 h2
  rw [hq] at hp
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨y, hy, hylim⟩ := hS i
  have hpb : F.F.proj z₀ ∈ V (q i) := by rw [h1]; exact hbV _
  have hw1 := (hcov (q i) z₀ hzp hpb).1
  have hw2 : κ (q i) z₀ ∈ ball (0 : ℂ) 2 := ball_subset_ball (by norm_num) hw1
  refine ⟨y (κ (q i) z₀), hy _ hw2, fun x hx => ?_⟩
  have hev : ∀ᶠ k in atTop, (F.realise (a ((S k).1 k)) (x k)).val ∈ U (q i) ∧
      a ((S k).1 k) ∈ V (q i) :=
    (hx.eventually ((hUo _).mem_nhds hzp)).and
      ((ha.comp hmono.tendsto_atTop).eventually ((hVo _).mem_nhds (hbV _)))
  have hθ : ∀ k, ∃ m, k ≤ m ∧ (i ≤ k → (S k).1 k = (S i).1 m) := by
    intro k
    by_cases hik : i ≤ k
    · obtain ⟨τ, hτ, hτe⟩ := hnest i k hik
      exact ⟨τ k, hτ.id_le k, fun _ => congrFun hτe k⟩
    · exact ⟨k, le_rfl, fun h' => absurd h' hik⟩
  choose θ hθk hθe using hθ
  have hθt : Tendsto θ atTop atTop := tendsto_atTop_mono hθk tendsto_id
  have hκt : Tendsto (fun k => κ (q i) (F.realise (a ((S k).1 k)) (x k)).val) atTop
      (𝓝 (κ (q i) z₀)) :=
    ((hκ (q i)).continuousAt ((hUo _).mem_nhds hzp)).tendsto.comp hx
  refine ((hylim _ hw2).comp (hθt.prod_mk hκt)).congr' ?_
  filter_upwards [hev, eventually_ge_atTop i] with k hk hik
  have hp' : F.F.proj (F.realise (a ((S k).1 k)) (x k)).val = a ((S k).1 k) :=
    (F.realise _ (x k)).property
  have hrep := (hcov (q i) _ hk.1 (by rw [hp']; exact hk.2)).2
  rw [hp'] at hrep
  show Rm F a c e ((S i).1 (θ k))
    (Ψ (q i) (κ (q i) (F.realise (a ((S k).1 k)) (x k)).val) (a ((S i).1 (θ k)))) = _
  rw [← hθe k hik, hrep, Rm_realise]

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Limit

end
