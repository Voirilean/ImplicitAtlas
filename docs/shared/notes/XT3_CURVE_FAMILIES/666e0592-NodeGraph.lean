import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Graph
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.BothCharts
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Uniform

/-! Shrinking a source family along a closed core of its original plumbing chart. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
variable {g n : ℕ}

variable (Q : CurveFamilyData g n) (c : Q.B)
    {O : Set Q.T} {X Y : Q.T → ℂ} {τ : Q.B → ℂ} {V : Set Q.B}
    {Z : Q.B → ℂ → ℂ → Q.T} {R s : ℝ}

theorem near_node (ho : IsOpen V) (hc : c ∈ V) (hs : s < R)
    (hτ : ContinuousAt τ c)
    (hi : ∀ y ∈ O, ∀ z ∈ O, Q.F.proj y = Q.F.proj z → X y = X z → Y y = Y z → y = z)
    (hz : ∀ t ∈ V, ∀ x y : ℂ, ‖x‖ < R → ‖y‖ < R → x * y = τ t →
      Z t x y ∈ O ∧ Q.F.proj (Z t x y) = t ∧ X (Z t x y) = x ∧ Y (Z t x y) = y)
    (hh : ContMDiffOn ((𝓘(ℂ, BaseModel g n).prod 𝓘(ℂ, ℂ)).prod 𝓘(ℂ, ℂ))
      𝓘(ℂ, TotalModel g n) ω (fun p : (Q.B × ℂ) × ℂ => Z p.1.1 p.1.2 p.2)
      {p | p.1.1 ∈ V ∧ ‖p.1.2‖ < R ∧ ‖p.2‖ < R ∧ p.1.2 * p.2 = τ p.1.1})
    (f : ℂ → Q.B → Q.T) (P : ℂ → Q.B → Prop)
    (hf : ∀ z ∈ closedBall (0 : ℂ) (3/4), ContinuousAt (fun p : ℂ × Q.B => f p.1 p.2) (z,c))
    (h : ∀ z ∈ closedBall (0 : ℂ) (3/4), f z c ∈ O →
      ‖X (f z c)‖ ≤ s → ‖Y (f z c)‖ ≤ s → ∀ᶠ p in 𝓝 (z,c), P p.1 p.2) :
    ∀ᶠ t in 𝓝 c, ∀ z ∈ closedBall (0 : ℂ) (3/4), f z t ∈ O →
      Q.F.proj (f z t) = t → X (f z t) * Y (f z t) = τ t →
      ‖X (f z t)‖ < s → ‖Y (f z t)‖ < s → P z t := by
  haveI := Q.geom.total_hausdorff
  let L := {p : (ℂ × ℂ) × Q.B | p.1.1 * p.1.2 = τ p.2}
  let G := fun p : (ℂ × ℂ) × Q.B => Z p.2 p.1.1 p.1.2
  have hl : ∀ y ∈ closedBall (0 : ℂ × ℂ) s, (y,c) ∉ L → ∀ᶠ p in 𝓝 (y,c), p ∉ L := by
    intro y _ hne
    have h₁ : ContinuousAt (fun p : (ℂ × ℂ) × Q.B => p.1.1 * p.1.2) (y,c) :=
      (continuousAt_fst.comp continuousAt_fst).mul (continuousAt_snd.comp continuousAt_fst)
    have h₂ : ContinuousAt (fun p : (ℂ × ℂ) × Q.B => τ p.2) (y,c) :=
      hτ.comp (f := Prod.snd) continuousAt_snd
    exact (h₁.prod h₂) (isClosed_diagonal.isOpen_compl.mem_nhds hne)
  have hg : ∀ y ∈ closedBall (0 : ℂ × ℂ) s, (y,c) ∈ L → ContinuousWithinAt G L (y,c) := by
    intro y hy hm
    have h₁ := mem_closedBall_zero_iff.mp hy
    rw [Prod.norm_def,max_le_iff] at h₁
    let k := fun p : (ℂ × ℂ) × Q.B => ((p.2,p.1.1),p.1.2)
    have hk : ContinuousAt k (y,c) :=
      (continuousAt_snd.prod (continuousAt_fst.comp continuousAt_fst)).prod
        (continuousAt_snd.comp continuousAt_fst)
    let S := {p : (Q.B × ℂ) × ℂ | p.1.1 ∈ V ∧ ‖p.1.2‖ < R ∧ ‖p.2‖ < R ∧ p.1.2 * p.2 = τ p.1.1}
    have hmem : k (y,c) ∈ S := ⟨hc,h₁.1.trans_lt hs,h₁.2.trans_lt hs,hm⟩
    have ht : Tendsto k (𝓝[L] (y,c)) (𝓝[S] (k (y,c))) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hk.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      have hw : ∀ᶠ p in 𝓝 (y,c), p.2 ∈ V ∧ p.1 ∈ ball (0 : ℂ × ℂ) R :=
        Filter.Eventually.and (continuousAt_snd.preimage_mem_nhds (ho.mem_nhds hc) : ∀ᶠ p in 𝓝 (y,c), p.2 ∈ V)
          (continuousAt_fst.preimage_mem_nhds (isOpen_ball.mem_nhds (closedBall_subset_ball hs hy)))
      filter_upwards [self_mem_nhdsWithin,hw.filter_mono nhdsWithin_le_nhds] with p hp hq
      have hb := mem_ball_zero_iff.mp hq.2
      rw [Prod.norm_def,max_lt_iff] at hb
      exact ⟨hq.1,hb.1,hb.2,hp⟩
    exact (hh.continuousOn _ hmem).tendsto.comp ht
  have he := graph (g := G) (isCompact_closedBall _ _) (isCompact_closedBall _ _) hf hl hg P
    (by
      intro z hz' y hy hm he
      have hb := mem_closedBall_zero_iff.mp hy
      rw [Prod.norm_def,max_le_iff] at hb
      obtain ⟨hO,_,hx,hy'⟩ := hz c hc y.1 y.2 (hb.1.trans_lt hs) (hb.2.trans_lt hs) hm
      change f z c = Z c y.1 y.2 at he
      exact h z hz' (by rw [he];exact hO) (by rw [he,hx];exact hb.1)
        (by rw [he,hy'];exact hb.2))
  filter_upwards [he,ho.mem_nhds hc] with t ht hv z hu hm hp hprod hx hy
  let w := (X (f z t),Y (f z t))
  have hw : w ∈ closedBall (0 : ℂ × ℂ) s := mem_closedBall_zero_iff.mpr
    (by rw [Prod.norm_def]; exact max_le hx.le hy.le)
  obtain ⟨hO,ha,hx',hy'⟩ := hz t hv _ _ (hx.trans hs) (hy.trans hs) hprod
  exact ht z hu w hw hprod (hi _ hm _ hO (hp.trans ha.symm) hx'.symm hy'.symm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
