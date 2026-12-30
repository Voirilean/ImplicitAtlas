import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.NodeBudget
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Points.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.Differentials.Basic

/-! Schiffer points for stable normalization components with arbitrary special
sets. Chart restriction follows Node.Universality.Existence.VectorCohomology.Local
28–50. The poles are numbered by the sum of the component dimensions. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.ElementaryContraction
open ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

/-- Charts and chart change factors of an open submanifold agree with the ambient ones. -/
private lemma chart_restrict {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (W : TopologicalSpace.Opens N) (p : W) :
    chartAt ℂ p p = chartAt ℂ p.val p.val ∧
      ∀ᶠ z in 𝓝 (chartAt ℂ p p),
        ((chartAt ℂ p).symm z).val = (chartAt ℂ p.val).symm z ∧
          chartFactor W p z = chartFactor N p.val z := by
  refine ⟨rfl, ?_⟩
  have hW : Nonempty W := ⟨p⟩
  have hsymm : EqOn (chartAt ℂ p.val).symm (Subtype.val ∘ (chartAt ℂ p).symm)
      (chartAt ℂ p).target :=
    (chartAt ℂ p.val).subtypeRestr_symm_eqOn hW
  have ht : (chartAt ℂ p).target ∈ 𝓝 (chartAt ℂ p p) :=
    (chartAt ℂ p).open_target.mem_nhds (mem_chart_target ℂ p)
  filter_upwards [ht] with z hz
  have h1 : ((chartAt ℂ p).symm z).val = (chartAt ℂ p.val).symm z := (hsymm hz).symm
  refine ⟨h1, ?_⟩
  unfold chartFactor
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(chartAt ℂ p).open_target.mem_nhds hz] with w hw
  have h2 : ((chartAt ℂ p).symm w).val = (chartAt ℂ p.val).symm w := (hsymm hw).symm
  rw [← h1, ← h2]
  rfl


theorem schiffer (g n : ℕ) (hg : stableRange g n) (A : StableMarked g n) :
    A.val.curve.numNodes ≤ 3*g+n-3 ∧
    ∃ p : Fin (3*g+n-3 - A.val.curve.numNodes) → A.val.curve.N, Function.Injective p ∧
      (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) ∧
      (∀ i, p i ∉ A.val.curve.branchPoints) ∧
      ∀ (w : Fin (3*g+n-3 - A.val.curve.numNodes) → ℂ) (η : A.val.curve.N → ℂ),
      (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
        (∀ᶠ z in 𝓝 (chartAt ℂ x x),
          η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
        ((x ∈ A.val.curve.branchPoints ∨ ∃ j : Fin n, A.val.curve.ν x = A.val.mark j) →
          h (chartAt ℂ x x) = 0)) →
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
        ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
          η ((chartAt ℂ (p i)).symm z) / chartFactor A.val.curve.N (p i) z =
          w i / (z - chartAt ℂ (p i) (p i)) + h z) → w = 0 := by
  classical
  haveI : LocallyConnectedSpace A.val.curve.N := ChartedSpace.locallyConnectedSpace ℂ _
  haveI : Finite (ConnectedComponents A.val.curve.N) := finite_connectedComponents A.val.curve.N
  letI : Fintype (ConnectedComponents A.val.curve.N) := Fintype.ofFinite _
  let m := fun K => 3 * A.val.curve.componentGenus K + (specialOn A.val K).ncard - 3
  let W := compOpen A.val
  let S := fun K => (specialSet_finite A.val K).toFinset
  have step : ∀ K, ∃ p : Fin (m K) → W K, Function.Injective p ∧
      (∀ i, p i ∉ S K) ∧
      ∀ (v : Fin (m K) → ℂ) (ξ : W K → ℂ),
        (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
          (∀ᶠ z in 𝓝 (chartAt ℂ x x), ξ ((chartAt ℂ x).symm z) / chartFactor (W K) x z = h z) ∧
          (x ∈ S K → h (chartAt ℂ x x) = 0)) →
        (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
          ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
            ξ ((chartAt ℂ (p i)).symm z) / chartFactor (W K) (p i) z =
              v i / (z - chartAt ℂ (p i) (p i)) + h z) →
        v = 0 := by
    intro K
    haveI : CompactSpace (W K) := compOpen_compactSpace A.val K
    haveI : ConnectedSpace (W K) := compOpen_connectedSpace A.val K
    have hcard : (S K).card = (specialOn A.val K).ncard := by
      rw [← specialSet_ncard A.val K]
      exact (Set.ncard_eq_toFinset_card _ (specialSet_finite A.val K)).symm
    have hgen : Module.finrank ℂ (diffSpace (W K) 1 0) = A.val.curve.componentGenus K := by
      change _ = Module.finrank ℚ (VFC.HQ 1 (W K)) / 2
      rw [(DM.Impl.Deformation.holDiff_finrank (W K)).2]
      omega
    have hs : 3 ≤ 2 * Module.finrank ℂ (diffSpace (W K) 1 0) + (S K).card := by
      rw [hcard, hgen]
      exact condition A.val hg K (noUnstableRational_of_isStable g n A.val A.property K)
    have h := DM.Impl.Deformation.exists_schiffer_points (W K) (S K) hs
    rw [hgen, hcard] at h
    exact h
  choose p hp avoid hind using step
  obtain ⟨hδ, hsum⟩ := budget A.val hg A.property
  let e : (Σ K, Fin (m K)) ≃ Fin (3*g+n-3 - A.val.curve.numNodes) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      exact hsum)
  let q := fun i => (p (e.symm i).1 (e.symm i).2).val
  have hq : ∀ K i, q (e ⟨K,i⟩) = (p K i).val := fun K i =>
    congrArg (fun a : Σ K, Fin (m K) => (p a.1 a.2).val) (e.symm_apply_apply ⟨K,i⟩)
  have hK : ∀ K i, ConnectedComponents.mk (p K i).val = K := fun K i => (p K i).property
  have havoid : ∀ K i, (p K i).val ∉ specialOn A.val K :=
    fun K i hx => avoid K i ((specialSet_finite A.val K).mem_toFinset.mpr hx)
  refine ⟨hδ, q, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    obtain ⟨⟨K,i⟩,rfl⟩ := e.surjective a
    obtain ⟨⟨L,j⟩,rfl⟩ := e.surjective b
    rw [hq,hq] at hab
    have he := (hK K i).symm.trans ((congrArg ConnectedComponents.mk hab).trans (hK L j))
    subst L
    exact congrArg (fun u => e ⟨K,u⟩) (hp K (Subtype.ext hab))
  · intro a j ha
    obtain ⟨⟨K,i⟩,rfl⟩ := e.surjective a
    rw [hq] at ha
    exact havoid K i ⟨hK K i, Or.inr ⟨j,ha.symm⟩⟩
  · intro a ha
    obtain ⟨⟨K,i⟩,rfl⟩ := e.surjective a
    rw [hq] at ha
    exact havoid K i ⟨hK K i, Or.inl ha⟩
  intro w η hreg hpole
  funext a
  obtain ⟨⟨K,i⟩,rfl⟩ := e.surjective a
  suffices (fun j : Fin (m K) => w (e ⟨K,j⟩)) = 0 from congrFun this i
  apply hind K _ (fun x => η x.val)
  · intro x hx
    have hn : ∀ b, q b ≠ x.val := by
      intro b hb
      obtain ⟨⟨L,j⟩,rfl⟩ := e.surjective b
      rw [hq] at hb
      have hxK : ConnectedComponents.mk x.val = K := x.property
      have he := (hK L j).symm.trans ((congrArg ConnectedComponents.mk hb).trans hxK)
      subst L
      exact hx j (Subtype.ext hb)
    obtain ⟨h,hh,hev,hzero⟩ := hreg x.val hn
    obtain ⟨hc, hr⟩ := chart_restrict (W K) x
    rw [← hc] at hh hev hzero
    refine ⟨h, hh, ?_, ?_⟩
    · filter_upwards [hev, hr] with z hz ⟨h1,h2⟩
      rw [h1,h2]
      exact hz
    · intro hxS
      have hs : x.val ∈ specialOn A.val K := (specialSet_finite A.val K).mem_toFinset.mp hxS
      apply hzero
      rcases hs.2 with hb | ⟨j,hj⟩
      · exact Or.inl hb
      · exact Or.inr ⟨j,hj.symm⟩
  · intro j
    obtain ⟨h,hh,hev⟩ := hpole (e ⟨K,j⟩)
    obtain ⟨hc,hr⟩ := chart_restrict (W K) (p K j)
    rw [hq, ← hc] at hh hev
    refine ⟨h, hh, ?_⟩
    filter_upwards [hev, hr.filter_mono nhdsWithin_le_nhds] with z hz ⟨h1,h2⟩
    rw [h1,h2]
    exact hz

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
