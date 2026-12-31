import ImplicitAtlas.Specs.Full.GW.NormalizationIndexSplit

/-! Punctured-column descriptions of the bounded divisor spaces. -/
noncomputable section
open scoped Manifold ContDiff Topology Classical
open Filter Set
open ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
open ImplicitAtlas.Full.GW.NodalIndex

namespace ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison

variable {Γ : NodalCurve} {n : ℕ} {d : Divisors Γ n}
  {K : ConnectedComponents Γ.N}

def Regular (d : Divisors Γ n) {K : ConnectedComponents Γ.N} (p : Piece ℂ K) : Prop :=
  ∀ j, d K j p = 0

def column (f : Functions d) {K : ConnectedComponents Γ.N} (p : Piece ℂ K) : Fin n → ℂ :=
  fun j => (f K j).val p

abbrev Raw (Γ : NodalCurve) (n : ℕ) :=
  ∀ K : ConnectedComponents Γ.N, Piece ℂ K → Fin n → ℂ

/-- The center is included only when the entire divisor vector vanishes there. -/
def HasGerm (d : Divisors Γ n) (g : Raw Γ n) {K : ConnectedComponents Γ.N}
    (p : Piece ℂ K) (j : Fin n) (h : ℂ → ℂ) : Prop :=
  AnalyticAt ℂ h (chartAt ℂ p p) ∧
    ∀ᶠ z in 𝓝 (chartAt ℂ p p),
      let q := (chartAt ℂ p).symm z
      Regular d q ∧ g K q j = (z - chartAt ℂ p p) ^ (-d K j p) * h z
        ∨ z = chartAt ℂ p p ∧ ¬Regular d p

theorem column_germ (f : Functions d) (p : Piece ℂ K) (j : Fin n) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ p p) ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p),
        column f ((chartAt ℂ p).symm z) j =
          (z - chartAt ℂ p p) ^ (-d K j p) * h z := by
  obtain ⟨h, hh, he⟩ := (f K j).property p
  refine ⟨h, hh, ?_⟩
  filter_upwards [he] with z hz
  simpa only [pow_zero, mul_one] using hz

theorem of_germs (g : Raw Γ n)
    (hg : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (j : Fin n),
      ∃ h, HasGerm d g p j h) :
    ∃ f : Functions d, ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K),
      Regular d p → column f p = g K p := by
  choose h hh using hg
  let F (K : ConnectedComponents Γ.N) (j : Fin n) (p : Piece ℂ K) :=
    ((0 : ℂ) ^ (-d K j p)) * h K p j (chartAt ℂ p p)
  have reg (K : ConnectedComponents Γ.N) (p : Piece ℂ K) (hp : Regular d p) (j : Fin n) :
      F K j p = g K p j := by
    have hw := (hh K p j).2.self_of_nhds
    dsimp only at hw
    rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p), sub_self] at hw
    exact (hw.resolve_right fun ht => ht.2 hp).2.symm
  have hm (K : ConnectedComponents Γ.N) (j : Fin n) :
      F K j ∈ diffSpace (Piece ℂ K) 0 (d K j) := by
    intro p
    refine ⟨h K p j, (hh K p j).1, ?_⟩
    filter_upwards [(hh K p j).2] with z hz
    rw [pow_zero, mul_one]
    rcases hz with ⟨hr, he⟩ | ⟨rfl, _⟩
    · exact (reg K _ hr j).trans he
    · rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p), sub_self]
  exact ⟨fun K j => ⟨F K j, hm K j⟩, fun K p hp => funext (reg K p hp)⟩

variable {A ι : Type} [Fintype A] [Fintype ι] [DecidableEq ι]
  {B : CompactNormalizedBundle Γ.N A ι} {τ : FrameFamily Γ A ι n}

theorem regular_punctured (hs : SplitFrames Γ B d τ) (p : Piece ℂ K) :
    ∀ᶠ z in 𝓝[≠] (chartAt ℂ p p), Regular d ((chartAt ℂ p).symm z) := by
  obtain ⟨a,U,e,hU,hp,-,-,-,-,hd,-⟩ := hs K p
  let c := chartAt ℂ p
  have hct : c p ∈ c.target := mem_chart_target ℂ p
  have ht : Tendsto c.symm (𝓝 (c p)) (𝓝 p) := by
    simpa only [c.left_inv (mem_chart_source ℂ p)] using
      (c.continuousAt_symm hct).tendsto
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ht (hU.mem_nhds hp)),
      mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds hct),
      self_mem_nhdsWithin] with z hz hz' hne
  apply hd _ hz
  intro heq
  exact hne ((c.right_inv hz').symm.trans (congrArg c heq))

theorem functions_ext (hs : SplitFrames Γ B d τ) {f f' : Functions d}
    (he : ∀ (K : ConnectedComponents Γ.N) (p : Piece ℂ K),
      Regular d p → column f p = column f' p) : f = f' := by
  funext K j
  apply Subtype.ext
  funext p
  obtain ⟨h, hh, h₁⟩ := column_germ f p j
  obtain ⟨h', hh', h₂⟩ := column_germ f' p j
  let x := chartAt ℂ p p
  have hEq : h =ᶠ[𝓝[≠] x] h' := by
    filter_upwards [regular_punctured hs p,
        h₁.filter_mono nhdsWithin_le_nhds, h₂.filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with z hz h₁z h₂z hzne
    rw [he K _ hz] at h₁z
    exact mul_left_cancel₀ (zpow_ne_zero _ (sub_ne_zero.mpr (show z ≠ x from hzne)))
      (h₁z.symm.trans h₂z)
  have eq : h x = h' x :=
    tendsto_nhds_unique
      ((hh.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hEq)
      (hh'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  have u := h₁.self_of_nhds
  have v := h₂.self_of_nhds
  rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p), eq] at u
  rw [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)] at v
  exact u.trans v.symm

end ImplicitAtlas.Impl.Full.GW.NormalizationIndexParts.KernelComparison
