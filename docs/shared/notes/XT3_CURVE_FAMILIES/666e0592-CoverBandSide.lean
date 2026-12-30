import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverTargetNeck
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRim

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)
  (j : {e : Fin C.δ // C.σ b e ≠ 0})

theorem band_lo : ‖C.σ b j.val‖ / C.ρ < C.ρ/2 :=
  (div_lt_iff₀ C.H.pos).mpr (by nlinarith [C.hσ b j.val,C.H.pos])

theorem band_recip {z : ℂ} (hz : z ∈ band C b j) :
    C.σ b j.val / z ∈ band C b j := by
  obtain ⟨hz₀,hz₁⟩ := Nrm.flip_lt C.H j hz.1
  have hn := norm_pos_iff.mpr j.property
  refine ⟨?_,hz₁⟩
  rw [norm_div]
  exact div_lt_div_of_pos_left hn (norm_pos_iff.mpr hz₀) hz.2

theorem side_inj (v : Bool) : InjOn (axis C b i j v) (band C b j) := by
  cases v
  · intro z hz w hw he
    have eq := band_inj C b i j (band_recip C b j hz) (band_recip C b j hw) he
    simpa only [div_div_cancel₀ j.property] using congrArg (fun t => C.σ b j.val / t) eq
  exact band_inj C b i j

theorem side_image (v : Bool) :
    axis C b i j v '' band C b j = axis C b i j true '' band C b j := by
  cases v
  · ext y
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨_,band_recip C b j hw,rfl⟩
    rintro ⟨w,hw,rfl⟩
    exact ⟨_,band_recip C b j hw,congrArg (axis C b i j true) (div_div_cancel₀ j.property)⟩
  rfl

theorem side_rim {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] {d : ℕ}
    {p : M → RiemannSphere} {P : Equiv.Perm (Fin d)} {L : Finset (Fin d)}
    (v : Bool) (c : Fin d → PartialHomeomorph ℂ M)
    (hs : ∀ l, (c l).source = neckDomain (C.σ b j.val) C.ρ (degreeAt P l))
    (hp : ∀ l z, z ∈ (c l).source → p (c l z) = axis C b i j v (z ^ degreeAt P l))
    (hh : ∀ l z, z ∈ (c l).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c l) z)
    (hd : ∀ l ∈ L, ∀ k ∈ L, l ≠ k → Disjoint (c l).target (c k).target)
    (hc : p ⁻¹' (axis C b i j v '' band C b j) = ⋃ l ∈ L, (c l).target) :
    on_rim p C.ρ C.ρ (axis C b i j v) P L (fun l => c l) := by
  have lo := band_lo C b j
  refine rim_chart c ?_ hh hp hd ?_ ?_
  · intro l z ha hb
    rw [hs]
    have hn : z ≠ 0 := by
      intro he
      rw [he,zero_pow (degreeAt_pos P l).ne',norm_zero] at ha
      linarith [C.H.pos]
    exact ⟨hn,lo.trans_le ha,hb⟩
  · intro w ha hb x he
    have hm : x ∈ p ⁻¹' (axis C b i j v '' band C b j) := ⟨w,⟨lo.trans ha,hb⟩,he.symm⟩
    rw [hc] at hm
    obtain ⟨l,hl,ht⟩ := mem_iUnion₂.mp hm
    exact ⟨l,hl,ht⟩
  intro l z hz w ha hb he
  rw [hs] at hz
  exact side_inj C b i j v hz.2 ⟨lo.trans ha,hb⟩ he

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
