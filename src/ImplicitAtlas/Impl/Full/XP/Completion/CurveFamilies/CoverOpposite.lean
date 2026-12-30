import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverSwap

noncomputable section
open scoped Topology Real
open Set Filter TopologicalSpace
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  {s t : ℂ} {r : ℝ} {e : ℕ}

theorem reciprocal_hol {z : ℂ} (hz : z ≠ 0) (t : ℂ) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun w => t / w) z :=
  contMDiffAt_iff_contDiffAt.mpr (contDiffAt_const.div contDiffAt_id hz)

theorem neck_opposite (c : PartialHomeomorph ℂ M) (hs : s ≠ 0) (hr : 0 < r) (he : 0 < e)
    (ht : t^e = s) (hD : c.source = neckDomain s r e)
    (hc : ∀ z ∈ c.source, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c z)
    (hi : ∀ x ∈ c.target, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω c.symm x) :
    ∃ d : PartialHomeomorph ℂ M,
      d.source = c.source ∧ d.target = c.target ∧
      (∀ z, d z = c (t / z)) ∧ (∀ y, d.symm y = t / c.symm y) ∧
      (∀ z ∈ d.source, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω d z) ∧
      (∀ y ∈ d.target, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω d.symm y) := by
  have h0 : t ≠ 0 := fun h => hs (ht.symm.trans (by rw [h,zero_pow he.ne']))
  have hmem : ∀ z ∈ c.source, t / z ∈ c.source := by
    rw [hD]
    exact fun z hz => neck_swap hs hr he ht hz
  have hn : ∀ z ∈ c.source, z ≠ 0 := fun z hz =>
    ((neck_mem hr).mp (show z ∈ neckDomain s r e from hD ▸ hz)).1
  have h1 : ∀ z ∈ c.source, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun w => c (t / w)) z :=
    fun z hz => (hc _ (hmem _ hz)).comp z (reciprocal_hol (hn _ hz) t)
  have h2 : ∀ x ∈ c.target, ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (fun y => t / c.symm y) x :=
    fun x hx => (reciprocal_hol (hn _ (c.map_target hx)) t).comp x (hi _ hx)
  let d : PartialHomeomorph ℂ M :=
    { toFun := fun z => c (t / z)
      invFun := fun y => t / c.symm y
      source := c.source
      target := c.target
      map_source' := fun z hz => c.map_source (hmem _ hz)
      map_target' := fun y hy => hmem _ (c.map_target hy)
      left_inv' := fun z hz => by change t / c.symm (c (t / z)) = z;rw [c.left_inv (hmem _ hz),div_div_cancel₀ h0]
      right_inv' := fun y hy => by change c (t / (t / c.symm y)) = y;rw [div_div_cancel₀ h0,c.right_inv hy]
      open_source := c.open_source
      open_target := c.open_target
      continuousOn_toFun := fun z hz => (h1 _ hz).continuousAt.continuousWithinAt
      continuousOn_invFun := fun y hy => (h2 _ hy).continuousAt.continuousWithinAt }
  exact ⟨d,rfl,rfl,fun _ => rfl,fun _ => rfl,h1,h2⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
