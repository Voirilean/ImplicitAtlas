import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.InwardCost

/-! Closing the estimate on the nodal formal solution. The same
small radius and the same summable scalar bounds work for all
directions in the unit ball and the whole outer chart system. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
open Higher Buffer
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)
variable {I : Type} {l : Filter I} {δ : I → ℝ}
variable {W : Type*} (P : Fin D.m → ℂ × BaseModel g n → W) (φ : Fin D.m → W → ℂ)
    (X Y : Fin D.δ → W → ℂ) (σ : Fin D.δ → BaseModel g n → ℂ)
    {x : I → BaseModel g n → ℕ → Sol (outer D)}

set_option maxHeartbeats 800000 in
theorem all_orders (hg : stableRange g n) (hks : KSInjective F b)
    (hj : joint (outer (outer D)) P φ X Y)
    (hp : ∀ r v, source (outer D) (along (outer D) P r v) φ X Y)
    (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (h0 : ∀ j, σ j 0 = 0)
    (hδ : Tendsto δ l (𝓝 0)) (hn : ∀ᶠ i in l, 0 ≤ δ i)
    (hx : family (outer D) P φ X Y σ δ x) :
    ∀ᶠ i in l, ∀ m, partialBound D (closedBall (0 : BaseModel g n) 1)
      (fun k v => x i v k) (δ i) m := by
  apply absorb D hg hks hδ hn (fun i k v => x i v k) (rhs (outer D) P φ X Y σ δ x)
  · intro i k v _
    obtain ⟨hf,ha,hs⟩ := hx i v k
    exact ⟨dat_ok (outer D) _ _ _ _ _ _ (Nat.succ_pos k) _ (hp (δ i) v).1
      hf.1.2.2.1 hf.1.1 hf.1.2.1 hf.2.1,ha,hs⟩
  intro N β hb hh
  apply inward_cost D P φ X Y σ hj hσ h0 hδ hn hx hb
  filter_upwards [hh] with i hi
  exact fun k hk v hv => ⟨(hx i v k).2.1,hi k hk v hv⟩

def bounded (D : WorkingCover F b) (x : BaseModel g n → ℕ → Sol D) (r : ℝ) :=
  ∀ v ∈ closedBall (0 : BaseModel g n) 1, ∀ k, field_bound D (x v k) r

theorem bounded_of_partial {x : BaseModel g n → ℕ → Sol (outer D)} {r : ℝ}
    (hx : ∀ m, partialBound D (closedBall (0 : BaseModel g n) 1) (fun k v => x v k) r m) :
    bounded (outer D) x r := by
  intro v hv k
  obtain ⟨β,hn,hs,hb⟩ := hx (k+1)
  obtain ⟨ha,hw,hu⟩ := hb k (Nat.lt_succ_self k) v hv
  have hk : β k ≤ r := (Finset.single_le_sum (f := β) (fun i _ => hn i)
    (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hs
  exact ⟨ha.trans hk,fun j p hp => (hw j p hp).trans hk,
    fun j p hp => ⟨(hu j p hp).1.trans hk,(hu j p hp).2.trans hk⟩⟩

set_option maxHeartbeats 800000 in
theorem common_radius (hg : stableRange g n) (hks : KSInjective F b)
    (hj : joint (outer (outer D)) P φ X Y)
    (hp : ∀ r v, source (outer D) (along (outer D) P r v) φ X Y)
    (hσ : ∀ j, AnalyticAt ℂ (σ j) 0) (h0 : ∀ j, σ j 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ x, bounded (outer D) x r ∧
      ∀ v, formal (outer D) (along (outer D) P r v) φ X Y (parameter (outer D) σ r v) (x v) := by
  have hs (r : ℝ) (v : BaseModel g n) (j : Fin D.δ) :
      AnalyticAt ℂ (parameter (outer D) σ r v j) 0 := by
    have he : AnalyticAt ℂ (σ j) (line r v 0) := by simpa [line] using hσ j
    exact he.comp (f := line r v) (line_an _ _ _)
  choose x hx using fun r v => exists_formal (outer D) _ _ _ _ _ hg hks (hp r v) (hs r v)
    (fun j => by simp [parameter,line,h0])
  have hδ : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hn : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have hh := all_orders D P φ X Y σ hg hks hj hp hσ h0 hδ (hn.mono fun _ hr => hr.le)
    (x := x) hx
  obtain ⟨r,hr,h⟩ := (hn.and hh).exists
  exact ⟨r,hr,x r,bounded_of_partial D h,hx r⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Majorant
