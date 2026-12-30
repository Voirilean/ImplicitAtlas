import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverRound

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

open Metric
variable {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N] {m δ n : ℕ}

abbrev Spots (m δ n : ℕ) := Fin m ⊕ ((Fin δ × Bool) ⊕ Fin n)

def spots (p : Fin m → N) (br : Fin δ × Bool → N) (q : Fin n → N) :
    Spots m δ n → N := Sum.elim p (Sum.elim br q)

omit [TopologicalSpace N] [ChartedSpace ℂ N] in
theorem spots_injective (p : Fin m → N) (br : Fin δ × Bool → N) (q : Fin n → N)
    (hp : Function.Injective p) (hb : Function.Injective br) (hq : Function.Injective q)
    (h₁ : ∀ i, p i ∉ range br ∪ range q) (h₂ : ∀ k, br k ∉ range q) :
    Function.Injective (spots p br q) := by
  rintro (i|j|k) (i'|j'|k') h
  · exact congrArg Sum.inl (hp h)
  · exact False.elim (h₁ i (Or.inl ⟨j',h.symm⟩))
  · exact False.elim (h₁ i (Or.inr ⟨k',h.symm⟩))
  · exact False.elim (h₁ i' (Or.inl ⟨j,h⟩))
  · exact congrArg Sum.inr (congrArg Sum.inl (hb h))
  · exact False.elim (h₂ j ⟨k',h.symm⟩)
  · exact False.elim (h₁ i' (Or.inr ⟨k,h⟩))
  · exact False.elim (h₂ j' ⟨k,h⟩)
  · exact congrArg Sum.inr (congrArg Sum.inr (hq h))

theorem round_setup (p : Fin m → N) (br : Fin δ × Bool → N) (q : Fin n → N)
    {r : ℝ} (hr : 0 < r) (hb : buffered (spots p br q) r) :
    ∃ S : Setup N m, S.p = p ∧ S.ρ = r := by
  have h : r ≤ 2*r := by linarith
  refine ⟨⟨p,r,hr,?_,?_⟩,rfl,rfl⟩
  · intro i
    exact (closedBall_subset_closedBall h).trans ((window_target _).mp (hb.1 (Sum.inl i)))
  intro i j hij
  rw [← window_translate,← window_translate]
  have hd := hb.2 (i := Sum.inl i) (j := Sum.inl j) (fun he => hij (Sum.inl.inj he))
  exact hd.mono (image_mono (closedBall_subset_closedBall h))
    (image_mono (closedBall_subset_closedBall h))

variable {S : Setup N m} {br : Fin δ × Bool → N} {q : Fin n → N}

theorem round_other (hb : buffered (spots S.p br q) S.ρ)
    (j : (Fin δ × Bool) ⊕ Fin n) :
    (window (Sum.elim br q j)).symm '' closedBall 0 (2*S.ρ) ⊆ S.O := by
  intro x hx hc
  obtain ⟨i,hi⟩ := mem_iUnion.mp hc
  have h : x ∈ (window (S.p i)).symm '' closedBall 0 (2*S.ρ) := by
    rw [window_translate]
    exact image_mono (closedBall_subset_closedBall (show S.ρ/2 ≤ 2*S.ρ by linarith [S.pos])) hi
  exact disjoint_left.mp (hb.2 (i := Sum.inl i) (j := Sum.inr j) (by simp)) h hx

theorem round_other_point (hb : buffered (spots S.p br q) S.ρ)
    (j : (Fin δ × Bool) ⊕ Fin n) : Sum.elim br q j ∈ S.O :=
  round_other hb j ⟨0,mem_closedBall_self (by linarith [S.pos]),window_self _⟩

variable [T2Space N] [CompactSpace N] [IsManifold 𝓘(ℂ,ℂ) ω N]

theorem round_discs (hb : buffered (spots S.p br q) S.ρ) :
    Discs S br S.ρ ∧ ∀ i k, q i ∉ (nodeChart S (br k)).symm '' closedBall 0 S.ρ := by
  have h : S.ρ ≤ 2*S.ρ := by linarith [S.pos]
  have hw : ∀ k, ((nodeChart S (br k)).symm : ℂ → N) = (window (br k)).symm :=
    fun k => funext fun z => by rw [nodeChart_symm,window_inv]
  refine ⟨⟨S.pos,?_,?_,fun k => round_other_point hb (Sum.inl k)⟩,?_⟩
  · intro k z hz
    have hz' := closedBall_subset_closedBall h hz
    have hm : z ∈ (window (br k)).target := hb.1 (Sum.inr (Sum.inl k)) hz'
    have ho : (window (br k)).symm z ∈ S.O := round_other hb (Sum.inl k) ⟨z,hz',rfl⟩
    have hs : (window (br k)).symm z ∈ (nodeChart S (br k)).source :=
      ⟨(window (br k)).map_target hm,ho⟩
    exact (window (br k)).right_inv hm ▸
      (show window (br k) ((window (br k)).symm z) ∈ (nodeChart S (br k)).target from
        (nodeChart S (br k)).map_source hs)
  · intro j k hjk
    rw [hw,hw]
    have hd := hb.2 (i := Sum.inr (Sum.inl j)) (j := Sum.inr (Sum.inl k))
      (by simp [hjk])
    exact hd.mono (image_mono (closedBall_subset_closedBall h))
      (image_mono (closedBall_subset_closedBall h))
  intro i k hh
  rw [hw] at hh
  have hd := hb.2 (i := Sum.inr (Sum.inl k)) (j := Sum.inr (Sum.inr i)) (by simp)
  exact disjoint_left.mp hd (image_mono (closedBall_subset_closedBall h) hh)
    ⟨0,mem_closedBall_self (by linarith [S.pos]),window_self _⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
