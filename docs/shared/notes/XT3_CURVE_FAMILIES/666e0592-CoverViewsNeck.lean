import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverViews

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
variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
  {p : M → RiemannSphere} {d : ℕ}

def linked (p : M → RiemannSphere) (P : Equiv.Perm (Fin d)) (L : Finset (Fin d))
    (t : Fin d → ℂ) (u : Bool → Fin d → ℂ → M) : Prop :=
  (∀ k, t k ^ degreeAt P k = C.σ b j.val) ∧
  (∀ k, ∀ z, u false k z = u true k (t k / z)) ∧
  (∀ k v, InjOn (u v k) (neckDomain (C.σ b j.val) C.ρ (degreeAt P k))) ∧
  (∀ k v z, z ∈ neckDomain (C.σ b j.val) C.ρ (degreeAt P k) →
    p (u v k z) = axis C b i j v (z ^ degreeAt P k)) ∧
  (∀ k v z, z ∈ neckDomain (C.σ b j.val) C.ρ (degreeAt P k) →
    ContMDiffAt 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (u v k) z) ∧
  (∀ k ∈ L, ∀ l ∈ L, k ≠ l → Disjoint
    (u true k '' neckDomain (C.σ b j.val) C.ρ (degreeAt P k))
    (u true l '' neckDomain (C.σ b j.val) C.ρ (degreeAt P l))) ∧
  p ⁻¹' (axis C b i j true '' band C b j) =
    ⋃ k ∈ L, u true k '' neckDomain (C.σ b j.val) C.ρ (degreeAt P k)

theorem paired_lifts
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (Set.range q)ᶜ), x ∈ T.baseSet) :
    ∃ (P : Equiv.Perm (Fin d)) (L : Finset (Fin d)) (t : Fin d → ℂ)
      (u : Bool → Fin d → ℂ → M), linked C b i j p P L t u ∧
      ∀ v, on_rim p C.ρ C.ρ (axis C b i j v) P L (u v) := by
  obtain ⟨P,L,hc⟩ := band_cover C b i j hp hf hT
  let t := fun k => rootExp (degreeAt P k) (Complex.log (C.σ b j.val))
  have ht : ∀ k, t k ^ degreeAt P k = C.σ b j.val :=
    fun k => neck_root (degreeAt_pos _ _) j.property
  obtain ⟨c,hs,he,hh,_,hopp,hm,_,hd,hcov⟩ := hc t ht
  have htar : ∀ k v, (c k v).target = (c k true).target := by
    intro k v
    cases v
    · exact hopp k
    rfl
  have himg : ∀ k, c k true '' neckDomain (C.σ b j.val) C.ρ (degreeAt P k) =
      (c k true).target := by
    intro k
    rw [← hs k true,(c k true).image_source_eq_target]
  refine ⟨P,L,t,fun v k => c k v,⟨ht,hm,?_,?_,?_,?_,?_⟩,?_⟩
  · intro k v
    rw [← hs k v]
    exact (c k v).injOn
  · intro k v
    rw [← hs k v]
    exact he k v
  · intro k v
    rw [← hs k v]
    exact hh k v
  · simp only [himg]
    exact hd
  · simp only [himg]
    exact hcov
  intro v
  refine side_rim C b i j v (fun k => c k v) (fun k => hs k v) (fun k => he k v)
    (fun k => hh k v) ?_ ?_
  · intro k hk l hl h
    rw [htar k v,htar l v]
    exact hd k hk l hl h
  rw [side_image,hcov]
  exact iUnion_congr fun k => iUnion_congr fun _ => (htar k v).symm

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
