import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverNoMark
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverPaired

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

def axis (v : Bool) (z : ℂ) : RiemannSphere :=
  i.lift ((C.Q b).h j (if v then z else C.σ b j.val / z))

def band := ringDomain (‖C.σ b j.val‖ / C.ρ) C.ρ

theorem band_source : ((C.Q b).h j).source = band C b j := (C.Q b).h_source j

theorem band_positive : ‖C.σ b j.val‖ / C.ρ < C.ρ :=
  (div_lt_iff₀ C.H.pos).mpr (by nlinarith [C.hσ b j.val,C.H.pos])

theorem band_hol (z : ℂ) (hz : z ∈ band C b j) :
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (axis C b i j true) z := by
  have h := ((C.Q b).h_hol j).contMDiffAt (((C.Q b).h j).open_source.mem_nhds
    (show z ∈ ((C.Q b).h j).source from (band_source C b j).symm ▸ hz))
  exact (i.lift.contMDiff _).comp z h

theorem band_inj : InjOn (axis C b i j true) (band C b j) := by
  rw [← band_source]
  intro z hz w hw h
  exact ((C.Q b).h j).injOn hz hw (i.lift.toEquiv.injective h)

theorem band_reg : MapsTo (axis C b i j true) (band C b j) (Set.range q)ᶜ := by
  rw [← band_source]
  exact fun _ hz => neck_no_mark C b i j hz

theorem band_cover {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
    {p : M → RiemannSphere} {d : ℕ}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (Set.range q)ᶜ), x ∈ T.baseSet) :
    ∃ (P : Equiv.Perm (Fin d)) (L : Finset (Fin d)),
      ∀ t : Fin d → ℂ, (∀ l, (t l) ^ degreeAt P l = C.σ b j.val) →
      ∃ c : Fin d → Bool → PartialHomeomorph ℂ M,
        (∀ l v, (c l v).source = neckDomain (C.σ b j.val) C.ρ (degreeAt P l)) ∧
        (∀ l v z, z ∈ (c l v).source → p (c l v z) = axis C b i j v (z ^ degreeAt P l)) ∧
        (∀ l v z, z ∈ (c l v).source → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c l v) z) ∧
        (∀ l v y, y ∈ (c l v).target → ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (c l v).symm y) ∧
        (∀ l, (c l false).target = (c l true).target) ∧
        (∀ l z, c l false z = c l true (t l / z)) ∧
        (∀ l y, y ∈ (c l true).target → (c l true).symm y * (c l false).symm y = t l) ∧
        (∀ l ∈ L, ∀ k ∈ L, l ≠ k → Disjoint (c l true).target (c k true).target) ∧
        p ⁻¹' (axis C b i j true '' band C b j) = ⋃ l ∈ L, (c l true).target :=
  lifted_neck hp hf hT j.property C.H.pos (band_positive C b j) (axis C b i j)
    (band_hol C b i j) (band_inj C b i j) (band_reg C b i j) (fun _ _ => rfl)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
