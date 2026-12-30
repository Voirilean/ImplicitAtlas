import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoMaps
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoNormal
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Limit.Basic

/-! Two-family diagonal extraction on discs of F. Adapted from
Node.IsomProper.NoCollapse.Limit.Basic 198–330.
Deligne–Mumford, Theorem 1.11, as used for Pardon 9.1.1.
The source family F over b and target family R over d are independent. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Limit
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation

theorem two_discs : ∀ (g n : ℕ), stableRange g n → ∀ (F R : CurveFamilyData g n) (b : F.B) (d : R.B)
    (a : ℕ → F.B) (c : ℕ → R.B), Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 d) →
    ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (R.obj (c k)).val,
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ z₀ : F.T, F.F.proj z₀ = b →
        z₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ y₀ : R.T, R.F.proj y₀ = d ∧
          ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
            Tendsto (fun k => (F.realise (a (φ k)) (x k)).val) atTop (𝓝 z₀) →
            Tendsto (fun k => (R.realise (c (φ k)) ((e (φ k)).hom (x k))).val) atTop (𝓝 y₀) := by
  intro g n hs F R b d a c ha hc e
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
  have step : ∀ (i : ℕ) (ψ : ℕ → ℕ), StrictMono ψ → ∃ (χ : ℕ → ℕ) (h : ℂ → R.T),
      StrictMono χ ∧ (∀ w ∈ ball (0 : ℂ) 2, R.F.proj (h w) = d) ∧
      ∀ w₀ ∈ ball (0 : ℂ) 2,
        Tendsto (fun z : ℕ × ℂ => Bim F R a c e (ψ (χ z.1)) (Ψ (q i) z.2 (a (ψ (χ z.1)))))
          (atTop ×ˢ 𝓝 w₀) (𝓝 (h w₀)) := by
    intro i ψ hψ
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ha.comp hψ.tendsto_atTop).eventually ((hVo (q i)).mem_nhds (hbV (q i))))
    obtain ⟨φ, h, hφ, -, hproj, hlim⟩ := two_normal g n hs F R b d (V (q i)) 1
      (fun _ => Ψ (q i)) (hVo _) (hbV _) (fun _ => hΨc _) (fun _ => hΨh _) (fun _ => hΨi _)
      (fun _ => hΨp _)
      (fun k => a (ψ (k + N))) (fun k => c (ψ (k + N))) (fun k => hN _ (Nat.le_add_left N k))
      (ha.comp (hψ.tendsto_atTop.comp (tendsto_add_atTop_nat N)))
      (hc.comp (hψ.tendsto_atTop.comp (tendsto_add_atTop_nat N)))
      (fun k => e (ψ (k + N)))
    refine ⟨fun k => φ k + N, h 0, fun k l hkl => Nat.add_lt_add_right (hφ hkl) N, hproj 0,
      fun w₀ hw₀ => ?_⟩
    refine tendsto_prod_of_seq
      (fun k w => Bim F R a c e (ψ (φ k + N)) (Ψ (q i) w (a (ψ (φ k + N))))) w₀ _ (fun w hw => ?_)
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
    show _ = Bim F R a c e (ψ (φ k + N)) (Ψ (q i) (w k) (a (ψ (φ k + N))))
    rw [← hk, Bim_realise]
  choose χ h hχ hproj hlim using step
  let S : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := fun i => Nat.rec
    ⟨χ 0 id strictMono_id, hχ 0 id strictMono_id⟩
    (fun i prev => ⟨prev.1 ∘ χ (i + 1) prev.1 prev.2,
      prev.2.comp (hχ (i + 1) prev.1 prev.2)⟩) i
  have hS : ∀ i, ∃ y : ℂ → R.T, (∀ w ∈ ball (0 : ℂ) 2, R.F.proj (y w) = d) ∧
      ∀ w₀ ∈ ball (0 : ℂ) 2,
        Tendsto (fun z : ℕ × ℂ => Bim F R a c e ((S i).1 z.1) (Ψ (q i) z.2 (a ((S i).1 z.1))))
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
  show Bim F R a c e ((S i).1 (θ k))
    (Ψ (q i) (κ (q i) (F.realise (a ((S k).1 k)) (x k)).val) (a ((S i).1 (θ k)))) = _
  rw [← hθe k hik, hrep, Bim_realise]

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation
