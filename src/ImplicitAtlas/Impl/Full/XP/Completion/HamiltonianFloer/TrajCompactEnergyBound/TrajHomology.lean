import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.BubbleArea
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceApprox
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv

/-!
# Trajectory Singular Chain Homology Comparison

Constructs the singular 2-chain `trajSingChain` of a broken Floer trajectory `a` (compactified
main cylinders plus bubble spheres) and proves that any two trajectories with the same capped
endpoints `γm`, `γp` differ by a singular boundary, hence have eventually identical `valX`
evaluations under barycentric subdivision.
-/

set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 800000

noncomputable section

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Metric Filter MeasureTheory intervalIntegral VFC
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Forms
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Chains
open ImplicitAtlas.Impl.Full.GW.GromovEnergyBound.Target
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactLimitMorse
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.AreaPeriod
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.AreaAction.DiskIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.SimplexEquiv
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.BubbleArea
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.FloerIntegral
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripChains
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.CylinderStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.StripHomology
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceStokes
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.HamEndLimit
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.PieceApprox

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TrajHomology

local instance (priority := high) {Y : Type} : AddCommGroup (AN.FloerCap.Chains Y) :=
  FreeAbelianGroup.addCommGroup _

local instance (priority := high) {Y : Type} : AddCommMonoid (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddCommMonoid

local instance (priority := high) {Y : Type} : AddGroup (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddGroup

local instance (priority := high) {Y : Type} : AddMonoid (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddMonoid

local instance (priority := high) {Y : Type} : AddZeroClass (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddZeroClass

local instance (priority := high) {Y : Type} : Add (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAdd

local instance (priority := high) {Y : Type} : Sub (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toSub

local instance (priority := high) {Y : Type} : Neg (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toNeg

local instance (priority := high) {Y : Type} : Zero (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toZero

local instance (priority := high) {Y : Type} : AddCommMagma (AN.FloerCap.Chains Y) :=
  (FreeAbelianGroup.addCommGroup _).toAddCommMagma

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MetricSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

private lemma orbit_cap_rep {v₁ v₂ : Fin (n + 1)} (hv : v₁ = v₂)
    {γ₁ : σ.Orbit v₁} {γ₂ : σ.Orbit v₂} (hγ : cast (congrArg σ.Orbit hv) γ₁ = γ₂)
    (D₂ : AN.FloerCap γ₂.loop) (hD₂ : D₂.toClass = γ₂.cap) :
    ∃ D₁ : AN.FloerCap γ₁.loop, D₁.toClass = γ₁.cap ∧ D₁.chain = D₂.chain := by
  subst hv; subst hγ; exact ⟨D₂, hD₂, rfl⟩

private lemma orbit_eq_data {v₁ v₂ : Fin (n + 1)} (hv : v₁ = v₂)
    {γ₁ : σ.Orbit v₁} {γ₂ : σ.Orbit v₂} (hγ : cast (congrArg σ.Orbit hv) γ₁ = γ₂) :
    γ₁.angleLoop = γ₂.angleLoop ∧
    hamOrbitInt σ v₁ γ₁ = hamOrbitInt σ v₂ γ₂ ∧
    coordSum (AN.FloerSimplex.vertex v₁) = coordSum (AN.FloerSimplex.vertex v₂) := by
  subst hv; subst hγ; exact ⟨rfl, rfl, rfl⟩

lemma orbit_first_eq {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    (a.building.orbit 0).angleLoop = γm.angleLoop ∧
    hamOrbitInt σ (a.line.vertex 0) (a.building.orbit 0) = hamOrbitInt σ 0 γm ∧
    coordSum (AN.FloerSimplex.vertex (a.line.vertex 0)) =
      coordSum (AN.FloerSimplex.vertex (0 : Fin (n + 1))) :=
  orbit_eq_data a.line.first a.building.orbit_first

lemma orbit_last_eq {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    (a.building.orbit (Fin.last k)).angleLoop = γp.angleLoop ∧
    hamOrbitInt σ (a.line.vertex (Fin.last k)) (a.building.orbit (Fin.last k)) =
      hamOrbitInt σ (Fin.last n) γp ∧
    coordSum (AN.FloerSimplex.vertex (a.line.vertex (Fin.last k))) =
      coordSum (AN.FloerSimplex.vertex (Fin.last n)) :=
  orbit_eq_data a.line.last a.building.orbit_last

lemma fin_telescope {G : Type*} [AddCommGroup G] {k : ℕ} (f : Fin (k + 1) → G) :
    ∑ i : Fin k, (f i.succ - f i.castSucc) = f (Fin.last k) - f 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun j : Fin (k + 1) => f j.castSucc)
    have h0 : (0 : Fin (k + 1)).castSucc = 0 := Fin.ext rfl
    have h1 : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext rfl
    simp only [h0] at h
    rw [show (∑ i : Fin k, (f i.castSucc.succ - f i.castSucc.castSucc)) =
      ∑ i : Fin k, (f i.succ.castSucc - f i.castSucc.castSucc) from
        Finset.sum_congr rfl fun _ _ => rfl, h, h1]
    abel

/-- Singular 2-chain representing the entire broken trajectory `a`: sum of compactified main
cylinders and bubble spheres. -/
def trajSingChain {k : ℕ} (a : FloerTrajectory σ γm γp k) : Chain 2 X :=
  (∑ i : Fin k, stdStripChain (compactCylMap a i) (-1) 1) +
    ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      if h : c ≠ a.tree.main (a.tree.pieceOf c) then
        pushChain ⟨a.building.map (a.tree.pieceOf c) c,
          (bubble_smooth_and_cr a c h).1.continuous⟩ 2 sphereParamCycle
      else 0

private lemma chainToFloer_sum {ι : Type*} (s : Finset ι) (f : ι → Chain 2 X) :
    chainToFloer (∑ i ∈ s, f i) = ∑ i ∈ s, chainToFloer (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact chainToFloer.map_zero
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, chainToFloer.map_add, ih]

private lemma chainToFloer_trajSingChain {k : ℕ} (a : FloerTrajectory σ γm γp k) :
    chainToFloer (trajSingChain a) =
      ∑ i : Fin k, a.tree.pieceChain a.building.map
        (a.building.orbit i.castSucc).angleLoop (a.building.orbit i.succ).angleLoop i := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  unfold trajSingChain
  rw [chainToFloer.map_add, chainToFloer_sum, chainToFloer_sum]
  have hpart :
      ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
        chainToFloer (if h : c ≠ a.tree.main (a.tree.pieceOf c) then
          pushChain ⟨a.building.map (a.tree.pieceOf c) c,
            (bubble_smooth_and_cr a c h).1.continuous⟩ 2 sphereParamCycle
        else 0) =
      ∑ i : Fin k,
        ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => a.tree.pieceOf c = i ∧ c ≠ a.tree.main i),
          AN.sphereChain (a.building.map i c) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := a.tree.pieceOf) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfilt : (Finset.univ.filter fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)).filter
        (fun c => a.tree.pieceOf c = i) =
        Finset.univ.filter (fun c : a.tree.Branch => a.tree.pieceOf c = i ∧ c ≠ a.tree.main i) := by
      ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h2, by rwa [h2] at h1⟩, fun ⟨h2, h1⟩ => ⟨by rwa [h2], h2⟩⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun c hc => ?_
    have ⟨hpi, hne⟩ := (Finset.mem_filter.mp hc).2
    have hne' : c ≠ a.tree.main (a.tree.pieceOf c) := by rwa [hpi]
    rw [dif_pos hne', chainToFloer_push_sphereParamCycle]
    subst hpi; rfl
  rw [hpart, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold AN.FloerCylinderTree.pieceChain
  congr 1
  simpa [stdStripChain_neg_one_one, compactCylMap] using
    chainToFloer_stdAnnulusChain (compactCylMap a i)

lemma trajSingChain_sub_mem_relBoundaries {k k₀ : ℕ}
    (a : FloerTrajectory σ γm γp k) (a₀ : FloerTrajectory σ γm γp k₀) :
    trajSingChain a - trajSingChain a₀ ∈ relBoundaries (∅ : Set X) 2 := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  rw [mem_relBoundaries_iff_mem_floerBoundaries, chainToFloer.map_sub,
    chainToFloer_trajSingChain a, chainToFloer_trajSingChain a₀]
  obtain ⟨Dm, hDm⟩ := Quotient.exists_rep γm.cap
  obtain ⟨Dp, hDp⟩ := Quotient.exists_rep γp.cap
  have htel : ∀ {m : ℕ} (b : FloerTrajectory σ γm γp m),
      Dp.chain - Dm.chain -
        ∑ i : Fin m, b.tree.pieceChain b.building.map
          (b.building.orbit i.castSucc).angleLoop (b.building.orbit i.succ).angleLoop i ∈
        AN.FloerCap.boundaries X := fun {m} b => by
    obtain ⟨D0, hD0, hD0c⟩ := orbit_cap_rep b.line.first b.building.orbit_first Dm hDm
    obtain ⟨Dk, hDk, hDkc⟩ := orbit_cap_rep b.line.last b.building.orbit_last Dp hDp
    by_cases hm0 : m = 0
    · subst hm0
      have hsame : Dk.toClass = D0.toClass := hDk.trans hD0.symm
      have hbd : Dk.chain - D0.chain ∈ AN.FloerCap.boundaries X :=
        (AN.FloerCap.toClass_eq_iff Dk D0).mp hsame
      simpa [hD0c, hDkc] using hbd
    · have hrep' : ∀ j : Fin (m + 1), ∃ D : AN.FloerCap (b.building.orbit j).loop,
          D.toClass = (b.building.orbit j).cap ∧
          (j = 0 → D.chain = Dm.chain) ∧ (j = Fin.last m → D.chain = Dp.chain) := fun j => by
        by_cases h0 : j = 0
        · subst h0
          refine ⟨D0, hD0, fun _ => hD0c, fun hlast =>
            absurd (congrArg Fin.val hlast) (by simp [Ne.symm hm0])⟩
        · by_cases hlast : j = Fin.last m
          · subst hlast; exact ⟨Dk, hDk, fun h => absurd h h0, fun _ => hDkc⟩
          · obtain ⟨D, hD⟩ := Quotient.exists_rep (b.building.orbit j).cap
            exact ⟨D, hD, fun h => absurd h h0, fun h => absurd h hlast⟩
      choose D hD hD_0 hD_last using hrep'
      have hsum : ∑ i : Fin m, ((D i.succ).chain - (D i.castSucc).chain -
          b.tree.pieceChain b.building.map
            (b.building.orbit i.castSucc).angleLoop (b.building.orbit i.succ).angleLoop i) ∈
          AN.FloerCap.boundaries X :=
        AddSubgroup.sum_mem _ fun i _ => b.building.homology i (D i.castSucc) (D i.succ) (hD _) (hD _)
      have hrew : ∑ i : Fin m, ((D i.succ).chain - (D i.castSucc).chain -
          b.tree.pieceChain b.building.map
            (b.building.orbit i.castSucc).angleLoop (b.building.orbit i.succ).angleLoop i) =
          Dp.chain - Dm.chain - ∑ i : Fin m, b.tree.pieceChain b.building.map
            (b.building.orbit i.castSucc).angleLoop (b.building.orbit i.succ).angleLoop i := by
        rw [Finset.sum_sub_distrib, fin_telescope (fun j => (D j).chain),
          hD_last (Fin.last m) rfl, hD_0 0 rfl]
      rwa [hrew] at hsum
  have hdiff := AddSubgroup.sub_mem (AN.FloerCap.boundaries X) (htel a₀) (htel a)
  convert hdiff using 1; abel

lemma ev_trajSingChain_eventually_eq (gX : GoodAtlas E X) {k k₀ : ℕ}
    (a : FloerTrajectory σ γm γp k) (a₀ : FloerTrajectory σ γm γp k₀) :
    ∀ᶠ m in atTop,
      ev (valX M gX) (Sp X 2 m (toQ 2 (trajSingChain a))) =
      ev (valX M gX) (Sp X 2 m (toQ 2 (trajSingChain a₀))) := by
  haveI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  filter_upwards [ev_zero_of_mem_relBoundaries M gX (trajSingChain_sub_mem_relBoundaries a a₀)]
    with m hm
  rw [map_sub, map_sub, map_sub] at hm
  linarith

lemma ev_trajSingChain_eq_sum [IsManifold 𝓘(ℝ, E) ∞ X] (gX : GoodAtlas E X) {k : ℕ}
    (a : FloerTrajectory σ γm γp k) :
    ∀ᶠ m in atTop,
      ev (valX M gX) (Sp X 2 m (toQ 2 (trajSingChain a))) =
      (∑ i : Fin k, ev (valX M gX) (Sp X 2 m (toQ 2 (stdStripChain (compactCylMap a i) (-1) 1)))) +
      ∑ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
        if h : c ≠ a.tree.main (a.tree.pieceOf c) then
          omegaVal M gX (relClass
            (pushChain ⟨a.building.map (a.tree.pieceOf c) c,
              (bubble_smooth_and_cr a c h).1.continuous⟩ 2 sphereParamCycle)
            (pushChain_relCycles _ (fun _ h0 => h0.elim) 2 sphereParamCycle_mem_cycles))
        else 0 := by
  have hbub : ∀ c ∈ Finset.univ.filter (fun c : a.tree.Branch => c ≠ a.tree.main (a.tree.pieceOf c)),
      ∀ᶠ m in atTop,
        ev (valX M gX) (Sp X 2 m (toQ 2
          (if h : c ≠ a.tree.main (a.tree.pieceOf c) then
            pushChain ⟨a.building.map (a.tree.pieceOf c) c,
              (bubble_smooth_and_cr a c h).1.continuous⟩ 2 sphereParamCycle
          else 0))) =
        if h : c ≠ a.tree.main (a.tree.pieceOf c) then
          omegaVal M gX (relClass
            (pushChain ⟨a.building.map (a.tree.pieceOf c) c,
              (bubble_smooth_and_cr a c h).1.continuous⟩ 2 sphereParamCycle)
            (pushChain_relCycles _ (fun _ h0 => h0.elim) 2 sphereParamCycle_mem_cycles))
        else 0 := fun c hc => by
    have hne : c ≠ a.tree.main (a.tree.pieceOf c) := (Finset.mem_filter.mp hc).2
    simp only [dif_pos hne]
    exact omegaVal_spec M gX _ _
  filter_upwards [(Filter.eventually_all_finset _).mpr hbub] with m hm
  unfold trajSingChain
  rw [map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum, map_sum, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun c hc => hm c hc

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactEnergyBound.TrajHomology
end
