import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Atlas.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.Equidisc.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.MontelDisc.Basic

/-!
# Normal-family limits of fibre isomorphisms

Deligne–Mumford, *The irreducibility of the space of curves of given genus*, §1, Theorem (1.11):
properness of the scheme of isomorphisms.  In the analytic substitute used here, a sequence of
isomorphisms between fibres over base points tending to `b` is read in a continuous disc atlas of
radius four.  It is then a sequence of holomorphic functions bounded by two, and Montel's theorem
together with a diagonal argument gives a common subsequence along which all these functions
converge locally uniformly.
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Metric Filter Set

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.NormalLimit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.AutomorphismFlow
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper

/-- The fibre isomorphism `e`, viewed as a map of the total space.  It is the identity away from
the fibre over `a`. -/
def realisedIso (g n : ℕ) (F : CurveFamilyData g n) (a c : F.B)
    (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val) (y : F.T) : F.T :=
  if h : y ∈ F.F.fibre a then (F.realise c (e.hom ((F.realise a).symm ⟨y, h⟩))).val else y

theorem realisedIso_fibreMap (g n : ℕ) (F : CurveFamilyData g n) (a c : F.B)
    (e : MarkedCurve.Iso (F.obj a).val (F.obj c).val) (z : (F.obj a).val.curve.N) :
    realisedIso g n F a c e (fibreMap F a z) = fibreMap F c (e.lift z) := by
  have h : fibreMap F a z ∈ F.F.fibre a := (F.realise a ((F.obj a).val.curve.ν z)).property
  have h' : (⟨fibreMap F a z, h⟩ : ↥(F.F.fibre a)) = F.realise a ((F.obj a).val.curve.ν z) :=
    Subtype.ext rfl
  unfold realisedIso
  rw [dif_pos h, h', Homeomorph.symm_apply_apply, e.hom_ν]
  rfl

/-- Diagonal form of Montel's theorem: countably many sequences of holomorphic functions bounded
by two, each carrying a label in a finite set, have a common subsequence along which every label is
eventually constant and every function converges continuously to a holomorphic limit. -/
theorem exists_common_subseq {Q : Type} [Countable Q] {m : ℕ} (centre : Q → ℂ) (r : ℝ)
    (hr : 0 < r) (i : ℕ → Q → Fin m) (f : ℕ → Q → ℂ → ℂ)
    (hf : ∀ k q, DifferentiableOn ℂ (f k q) (ball (centre q) r))
    (hb : ∀ k q, ∀ w ∈ ball (centre q) r, ‖f k q w‖ ≤ 2) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ q, ∃ (i₀ : Fin m) (h : ℂ → ℂ),
      (∀ᶠ k in atTop, i (ψ k) q = i₀) ∧ DifferentiableOn ℂ h (ball (centre q) r) ∧
      (∀ w ∈ ball (centre q) r, ‖h w‖ ≤ 2) ∧
      ∀ (w : ℕ → ℂ) (w₁ : ℂ), Tendsto w atTop (𝓝 w₁) → w₁ ∈ ball (centre q) r →
        Tendsto (fun k => f (ψ k) q (w k)) atTop (𝓝 (h w₁)) := by
  classical
  let u : ℕ → ℂ := TopologicalSpace.denseSeq ℂ
  let v : ℕ → Q × ℕ → ℂ := fun k p =>
    if u p.2 ∈ ball (centre p.1) r then f k p.1 (u p.2) else 0
  have hmem : ∀ k, (i k, v k) ∈
      (univ : Set (Q → Fin m)) ×ˢ Set.pi univ (fun _ : Q × ℕ => closedBall (0 : ℂ) 2) := by
    intro k
    refine ⟨mem_univ _, fun p _ => ?_⟩
    rw [mem_closedBall_zero_iff]
    simp only [v]
    split_ifs with h
    · exact hb k p.1 _ h
    · simp
  obtain ⟨⟨I, L⟩, -, ψ, hψ, hlim⟩ :=
    (isCompact_univ.prod (isCompact_univ_pi fun _ : Q × ℕ =>
      isCompact_closedBall (0 : ℂ) 2)).tendsto_subseq hmem
  have hL : ∀ p, Tendsto (fun k => v (ψ k) p) atTop (𝓝 (L p)) := fun p =>
    (tendsto_pi_nhds.1 ((continuous_snd.tendsto (I, L)).comp hlim)) p
  refine ⟨ψ, hψ, fun q => ?_⟩
  have hI : ∀ᶠ k in atTop, i (ψ k) q = I q := by
    have h : Tendsto (fun k => i (ψ k) q) atTop (𝓝 (I q)) :=
      (tendsto_pi_nhds.1 ((continuous_fst.tendsto (I, L)).comp hlim)) q
    rw [nhds_discrete] at h
    exact tendsto_pure.1 h
  obtain ⟨χ, h, hχ, hhd, hLU⟩ := MontelDisc.montel_ball (centre q) r 2 hr (by norm_num)
    (fun k => f (ψ k) q) (fun k => hf _ _) (fun k => hb _ _)
  -- Every locally uniform limit of a further subsequence takes the values `L` on the dense set.
  have key : ∀ (σ : ℕ → ℕ), Tendsto σ atTop atTop → ∀ B : ℂ → ℂ,
      TendstoLocallyUniformlyOn (fun k => f (ψ (σ k)) q) B atTop (ball (centre q) r) →
      ∀ p, u p ∈ ball (centre q) r → B (u p) = L (q, p) := by
    intro σ hσ B hB p hp
    have h1 : Tendsto (fun k => f (ψ (σ k)) q (u p)) atTop (𝓝 (B (u p))) := hB.tendsto_at hp
    have h2 : Tendsto (fun k => f (ψ (σ k)) q (u p)) atTop (𝓝 (L (q, p))) := by
      refine ((hL (q, p)).comp hσ).congr fun k => ?_
      simp only [Function.comp_apply, v]
      exact if_pos hp
    exact tendsto_nhds_unique h1 h2
  refine ⟨I q, h, hI, hhd, fun w hw => ?_, fun w w₁ hw hw₁ => ?_⟩
  · exact le_of_tendsto (hLU.tendsto_at hw).norm (Eventually.of_forall fun k => hb _ _ w hw)
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨χ', B, hχ', hBd, hLU'⟩ := MontelDisc.montel_ball (centre q) r 2 hr (by norm_num)
    (fun k => f (ψ (ns k)) q) (fun k => hf _ _) (fun k => hb _ _)
  refine ⟨χ', ?_⟩
  have hBh : EqOn B h (ball (centre q) r) := by
    have h1 : EqOn B h (ball (centre q) r ∩ range u) := by
      rintro z ⟨hz, p, rfl⟩
      rw [key (fun k => ns (χ' k)) (hns.comp hχ'.tendsto_atTop) B hLU' p hz,
        key χ hχ.tendsto_atTop h hLU p hz]
    exact h1.of_subset_closure hBd.continuousOn hhd.continuousOn inter_subset_left
      ((TopologicalSpace.denseRange_denseSeq ℂ).open_subset_closure_inter isOpen_ball)
  rw [← hBh hw₁]
  refine hLU'.tendsto_comp (hBd.continuousOn.continuousWithinAt hw₁) hw₁ ?_
  refine tendsto_nhdsWithin_iff.2 ⟨hw.comp (hns.comp hχ'.tendsto_atTop), ?_⟩
  exact (hw.comp (hns.comp hχ'.tendsto_atTop)).eventually (isOpen_ball.mem_nhds hw₁)

theorem normal_family_limit :
    ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n)
      (hn : ∀ x : F.B, (F.obj x).val.curve.nodes = ∅) (b : F.B)
      {V₀ : Set F.B} {m : ℕ} {Ψ : Fin m → ℂ → F.B → F.T},
      IsOpen V₀ → b ∈ V₀ →
      (∀ j, ContinuousOn (fun q : ℂ × F.B => Ψ j q.1 q.2) (ball (0 : ℂ) 4 ×ˢ V₀)) →
      (∀ a ∈ V₀, ∃ A : HoloAtlas (F.obj a).val.curve.N, ∃ σ : A.J ≃ Fin m,
        ∀ j, ∀ w ∈ ball (0 : ℂ) 4, (F.realise a ((F.obj a).val.curve.ν (A.ψ j w))).val = Ψ (σ j) w a) →
      ∀ (a c : ℕ → F.B), (∀ k, a k ∈ V₀) → (∀ k, c k ∈ V₀) →
        Tendsto a atTop (𝓝 b) → Tendsto c atTop (𝓝 b) →
        ∀ e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (F.obj (c k)).val,
        ∃ (ρ : ℝ) (φ : ℕ → ℕ), 0 < ρ ∧ ρ ≤ 1 ∧ StrictMono φ ∧
          (∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
            ∃ (i : Fin m) (h : ℂ → ℂ),
              DifferentiableOn ℂ h (ball a₀ ρ) ∧ (∀ w ∈ ball a₀ ρ, ‖h w‖ ≤ 2) ∧
              ∀ (w : ℕ → ℂ) (w₁ : ℂ), Tendsto w atTop (𝓝 w₁) → w₁ ∈ ball a₀ ρ →
                Tendsto (fun k => realisedIso g n F (a (φ k)) (c (φ k)) (e (φ k)) (Ψ j (w k) (a (φ k))))
                  atTop (𝓝 (Ψ i (h w₁) b))) ∧
          (∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 →
            ∃ (i : Fin m) (h : ℂ → ℂ),
              DifferentiableOn ℂ h (ball a₀ ρ) ∧ (∀ w ∈ ball a₀ ρ, ‖h w‖ ≤ 2) ∧
              ∀ (w : ℕ → ℂ) (w₁ : ℂ), Tendsto w atTop (𝓝 w₁) → w₁ ∈ ball a₀ ρ →
                Tendsto (fun k => realisedIso g n F (c (φ k)) (a (φ k)) ((e (φ k)).symm) (Ψ j (w k) (c (φ k))))
                  atTop (𝓝 (Ψ i (h w₁) b))) := by
  intro g n hg F hn b V₀ m Ψ hV₀ hbV₀ hΨ hA a c _ _ hab hcb e
  obtain ⟨V₁, r, η, hV₁, hbV₁, -, hsub, hr, hr1, -, hη1, hmain⟩ :=
    Equidisc.uniform_equidisc g n hg F hn b hV₀ hbV₀ hΨ hA
  -- One isomorphism between two fibres near `b`, read in the disc atlas.
  have data : ∀ a ∈ V₁, ∀ c ∈ V₁, ∀ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
      ∀ j : Fin m, ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 → ∃ (i : Fin m) (f : ℂ → ℂ),
        DifferentiableOn ℂ f (ball a₀ r) ∧ (∀ w ∈ ball a₀ r, ‖f w‖ ≤ 2) ∧
        ∀ w ∈ ball a₀ r, realisedIso g n F a c e (Ψ j w a) = Ψ i (f w) c := by
    intro a ha c hc e j a₀ ha₀
    obtain ⟨A, σ, hAσ⟩ := hA a (hsub (subset_closure ha))
    obtain ⟨A', σ', hAσ'⟩ := hA c (hsub (subset_closure hc))
    obtain ⟨i, z0, hz0, himg⟩ := hmain a ha c hc e j a₀ ha₀
    have hw4 : ∀ w ∈ ball a₀ r, w ∈ ball (0 : ℂ) 4 := by
      intro w hw
      have h1 := norm_le_norm_add_norm_sub' w a₀
      have h2 := mem_ball_iff_norm.1 hw
      rw [mem_ball_zero_iff]
      linarith
    have hΨa : ∀ w ∈ ball a₀ r, fibreMap F a (A.ψ (σ.symm j) w) = Ψ j w a := by
      intro w hw
      have h := hAσ (σ.symm j) w (hw4 w hw)
      rwa [Equiv.apply_symm_apply] at h
    have main : ∀ w ∈ ball a₀ r, ∃ z : ℂ, ‖z‖ ≤ 2 ∧ z ∈ ball (0 : ℂ) 4 ∧
        e.lift (A.ψ (σ.symm j) w) = A'.ψ (σ'.symm i) z ∧
        fibreMap F c (e.lift (A.ψ (σ.symm j) w)) = Ψ i z c := by
      intro w hw
      obtain ⟨z, hz, hzw⟩ := himg w hw ((F.obj a).val.curve.ν (A.ψ (σ.symm j) w)) (hΨa w hw)
      have hz2 : ‖z‖ ≤ 2 := by
        have h1 := norm_le_norm_add_norm_sub' z z0
        have h2 := mem_closedBall_iff_norm.1 hz
        have h3 := mem_ball_zero_iff.1 hz0
        linarith
      have hz4 : z ∈ ball (0 : ℂ) 4 := by
        rw [mem_ball_zero_iff]
        linarith
      have h1 : fibreMap F c (e.lift (A.ψ (σ.symm j) w)) = Ψ i z c := by
        unfold fibreMap
        rw [← e.hom_ν]
        exact hzw
      refine ⟨z, hz2, hz4, ?_, h1⟩
      apply injective_fibreMap F c (hn c)
      rw [h1]
      have h := hAσ' (σ'.symm i) z hz4
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    refine ⟨i, fun w => A'.κ (σ'.symm i) (e.lift (A.ψ (σ.symm j) w)), ?_, ?_, ?_⟩
    · have hsub4 : ball a₀ r ⊆ ball (0 : ℂ) 4 := hw4
      have h1 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun w => e.lift (A.ψ (σ.symm j) w)) (ball a₀ r) :=
        e.lift.contMDiff.comp_contMDiffOn ((A.ψ_smooth (σ.symm j)).mono hsub4)
      have h2 : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun w => A'.κ (σ'.symm i) (e.lift (A.ψ (σ.symm j) w))) (ball a₀ r) := by
        refine (A'.κ_smooth (σ'.symm i)).comp h1 fun w hw => ?_
        obtain ⟨z, -, hz4, hz, -⟩ := main w hw
        exact ⟨z, hz4, hz.symm⟩
      exact (contMDiffOn_iff_contDiffOn.1 h2).differentiableOn le_top
    · intro w hw
      obtain ⟨z, hz2, hz4, hz, -⟩ := main w hw
      simp only [hz, A'.κψ _ z hz4]
      exact hz2
    · intro w hw
      obtain ⟨z, -, hz4, hz, hΨc⟩ := main w hw
      rw [← hΨa w hw, realisedIso_fibreMap, hΨc]
      simp only [hz, A'.κψ _ z hz4]
  obtain ⟨K, hK⟩ : ∃ K, ∀ k ≥ K, a k ∈ V₁ ∧ c k ∈ V₁ :=
    eventually_atTop.1 ((hab.eventually (hV₁.mem_nhds hbV₁)).and
      (hcb.eventually (hV₁.mem_nhds hbV₁)))
  have : Nonempty (closedBall (0 : ℂ) 2) := ⟨⟨0, mem_closedBall_self (by norm_num)⟩⟩
  let d : ℕ → closedBall (0 : ℂ) 2 := TopologicalSpace.denseSeq _
  have hd : ∀ p, ‖(d p : ℂ)‖ ≤ 2 := fun p => mem_closedBall_zero_iff.1 (d p).2
  choose i1 f1 h1d h1b h1e using fun (k : ℕ) (p : Fin m × ℕ) =>
    data (a (k + K)) (hK _ (Nat.le_add_left _ _)).1 (c (k + K)) (hK _ (Nat.le_add_left _ _)).2
      (e (k + K)) p.1 (d p.2) (hd _)
  choose i2 f2 h2d h2b h2e using fun (k : ℕ) (p : Fin m × ℕ) =>
    data (c (k + K)) (hK _ (Nat.le_add_left _ _)).2 (a (k + K)) (hK _ (Nat.le_add_left _ _)).1
      (e (k + K)).symm p.1 (d p.2) (hd _)
  obtain ⟨ψ, hψ, hex⟩ := exists_common_subseq (Q := (Fin m × ℕ) ⊕ (Fin m × ℕ))
    (Sum.elim (fun p => (d p.2 : ℂ)) (fun p => (d p.2 : ℂ))) r hr
    (fun k => Sum.elim (i1 k) (i2 k)) (fun k => Sum.elim (f1 k) (f2 k))
    (fun k q => by
      rcases q with p | p
      · exact h1d k p
      · exact h2d k p)
    (fun k q => by
      rcases q with p | p
      · exact h1b k p
      · exact h2b k p)
  have hshift : Tendsto (fun k => ψ k + K) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right (ψ k) K) hψ.tendsto_atTop
  have hnear : ∀ a₀ : ℂ, ‖a₀‖ ≤ 2 → ∃ p, ball a₀ (r / 2) ⊆ ball (d p : ℂ) r := by
    intro a₀ ha₀
    obtain ⟨p, hp⟩ : ∃ p, dist (⟨a₀, mem_closedBall_zero_iff.2 ha₀⟩ : closedBall (0 : ℂ) 2)
        (d p) < r / 4 :=
      (TopologicalSpace.denseRange_denseSeq (closedBall (0 : ℂ) 2)).exists_dist_lt _
        (by linarith : 0 < r / 4)
    rw [Subtype.dist_eq] at hp
    exact ⟨p, ball_subset_ball' (by linarith)⟩
  have hΨc : ∀ i : Fin m, ∀ z : ℂ, ‖z‖ ≤ 2 →
      ContinuousAt (fun q : ℂ × F.B => Ψ i q.1 q.2) (z, b) := by
    intro i z hz
    refine (hΨ i).continuousAt ((isOpen_ball.prod hV₀).mem_nhds ⟨?_, hbV₀⟩)
    rw [mem_ball_zero_iff]
    linarith
  refine ⟨r / 2, fun k => ψ k + K, by linarith, by linarith,
    fun x y h => Nat.add_lt_add_right (hψ h) K, ?_, ?_⟩
  · intro j a₀ ha₀
    obtain ⟨p, hsubb⟩ := hnear a₀ ha₀
    obtain ⟨i₀, h, hI, hhd, hhb, hmv⟩ := hex (Sum.inl (j, p))
    refine ⟨i₀, h, hhd.mono hsubb, fun w hw => hhb w (hsubb hw), fun w w₁ hw hw₁ => ?_⟩
    have hf : Tendsto (fun k => f1 (ψ k) (j, p) (w k)) atTop (𝓝 (h w₁)) :=
      hmv w w₁ hw (hsubb hw₁)
    have hpair : Tendsto (fun k => (f1 (ψ k) (j, p) (w k), c (ψ k + K))) atTop (𝓝 (h w₁, b)) :=
      hf.prod_mk_nhds (hcb.comp hshift)
    refine ((hΨc i₀ (h w₁) (hhb w₁ (hsubb hw₁))).tendsto.comp hpair).congr' ?_
    filter_upwards [hI, hw.eventually (isOpen_ball.mem_nhds hw₁)] with k hk hwk
    have hk' : i1 (ψ k) (j, p) = i₀ := hk
    simp only [Function.comp_apply]
    rw [h1e (ψ k) (j, p) (w k) (hsubb hwk), hk']
  · intro j a₀ ha₀
    obtain ⟨p, hsubb⟩ := hnear a₀ ha₀
    obtain ⟨i₀, h, hI, hhd, hhb, hmv⟩ := hex (Sum.inr (j, p))
    refine ⟨i₀, h, hhd.mono hsubb, fun w hw => hhb w (hsubb hw), fun w w₁ hw hw₁ => ?_⟩
    have hf : Tendsto (fun k => f2 (ψ k) (j, p) (w k)) atTop (𝓝 (h w₁)) :=
      hmv w w₁ hw (hsubb hw₁)
    have hpair : Tendsto (fun k => (f2 (ψ k) (j, p) (w k), a (ψ k + K))) atTop (𝓝 (h w₁, b)) :=
      hf.prod_mk_nhds (hab.comp hshift)
    refine ((hΨc i₀ (h w₁) (hhb w₁ (hsubb hw₁))).tendsto.comp hpair).congr' ?_
    filter_upwards [hI, hw.eventually (isOpen_ball.mem_nhds hw₁)] with k hk hwk
    have hk' : i2 (ψ k) (j, p) = i₀ := hk
    simp only [Function.comp_apply]
    rw [h2e (ψ k) (j, p) (w k) (hsubb hwk), hk']

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Assembly.IsomProper.NormalLimit

end
