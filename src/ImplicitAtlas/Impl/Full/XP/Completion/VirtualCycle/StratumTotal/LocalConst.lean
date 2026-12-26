import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Points

/-! Local homology of a manifold at interior points is locally constant: a relative cycle which
generates it at all points near `y0` generates it at `y0`. -/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable (R : Type) [CommRing R] {M : Type} [TopologicalSpace M] [T2Space M] {N : ℕ}
  (e : PartialHomeomorph M (EuclideanSpace ℝ (Fin N)))

/-- Restriction from the complement of a convex chart ball to the complement of one of its points
is bijective on homology. -/
theorem chartBall_restrict_bij (C : Set (EuclideanSpace ℝ (Fin N))) (hCc : IsCompact C)
    (hC : Convex ℝ C) (hCt : C ⊆ e.target) (x : EuclideanSpace ℝ (Fin N)) (hx : x ∈ C)
    (h : Set.MapsTo (ContinuousMap.id M) (e.symm '' C)ᶜ ({e.symm x}ᶜ : Set M)) (k : ℕ) :
    Function.Bijective (pm (R := R) (e.symm '' C)ᶜ ({e.symm x}ᶜ : Set M) (ContinuousMap.id M) h k) := by
  haveI : T1Space M := T2Space.t1Space
  haveI : T2Space (EuclideanSpace ℝ (Fin N)) := ⟨fun a b hab => by
    have h0 : 0 < dist a b / 2 := half_pos (dist_pos.2 hab)
    exact ⟨Metric.ball a (dist a b / 2), Metric.ball b (dist a b / 2), Metric.isOpen_ball,
      Metric.isOpen_ball, Metric.mem_ball_self h0, Metric.mem_ball_self h0,
      Metric.ball_disjoint_ball (by linarith)⟩⟩
  have hx1 : IsClosed ({x} : Set (EuclideanSpace ℝ (Fin N))) := by
    rw [← Metric.closedBall_zero]
    exact Metric.isClosed_ball
  let T : Set (EuclideanSpace ℝ (Fin N)) := e.target
  let f1 : C(T, M) := ⟨T.restrict e.symm, e.symm.continuousOn.restrict⟩
  have hf1 : IsOpenEmbedding f1 := e.symm.isOpenEmbedding_restrict
  let f2 : C(T, EuclideanSpace ℝ (Fin N)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf2 : IsOpenEmbedding f2 := e.open_target.isOpenEmbedding_subtypeVal
  have hKc : IsCompact (e.symm '' C) := hCc.image_of_continuousOn (e.symm.continuousOn.mono hCt)
  have hK1 : e.symm '' C ⊆ Set.range f1 := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨⟨c, hCt hc⟩, rfl⟩
  have hK2 : C ⊆ Set.range f2 := fun c hc => ⟨⟨c, hCt hc⟩, rfl⟩
  have hinj : ∀ z w, z ∈ T → w ∈ T → e.symm z = e.symm w → z = w := fun z w hz hw hzw => by
    have := congrArg e hzw
    rwa [e.right_inv hz, e.right_inv hw] at this
  let A : Set T := f2 ⁻¹' Cᶜ
  let B : Set T := f2 ⁻¹' {x}ᶜ
  have hA : A = f1 ⁻¹' (e.symm '' C)ᶜ := by
    ext z
    change z.val ∉ C ↔ e.symm z.val ∉ e.symm '' C
    refine not_congr ⟨fun hz => ⟨_, hz, rfl⟩, ?_⟩
    rintro ⟨c, hc, hcz⟩
    rwa [hinj c z.val (hCt hc) z.property hcz] at hc
  have hB : B = f1 ⁻¹' ({e.symm x} : Set M)ᶜ := by
    ext z
    change z.val ∉ ({x} : Set _) ↔ e.symm z.val ∉ ({e.symm x} : Set M)
    rw [Set.mem_singleton_iff, Set.mem_singleton_iff]
    refine not_congr ⟨fun hz => by rw [hz], fun hz => hinj _ _ z.property (hCt hx) hz⟩
  have m1 : Set.MapsTo f1 A (e.symm '' C)ᶜ := fun z hz => by
    rw [hA] at hz
    exact hz
  have m1' : Set.MapsTo f1 B ({e.symm x} : Set M)ᶜ := fun z hz => by
    rw [hB] at hz
    exact hz
  have m2 : Set.MapsTo f2 A Cᶜ := fun z hz => hz
  have m2' : Set.MapsTo f2 B {x}ᶜ := fun z hz => hz
  have mAB : Set.MapsTo (ContinuousMap.id T) A B := fun z hz hzx => hz (by
    have : z.val = x := hzx
    change z.val ∈ C
    rw [this]
    exact hx)
  have mC : Set.MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin N))) Cᶜ {x}ᶜ :=
    fun z hz hzx => hz (by
      have : z = x := hzx
      rw [this]
      exact hx)
  have b1 := emb_bij (R := R) f1 hf1 (e.symm '' C) hKc.isClosed hK1 A hA m1 k
  have b1' := emb_bij (R := R) f1 hf1 {e.symm x} isClosed_singleton
    (Set.singleton_subset_iff.2 ⟨⟨x, hCt hx⟩, rfl⟩) B hB m1' k
  have b2 := emb_bij (R := R) f2 hf2 C hCc.isClosed hK2 A rfl m2 k
  have b2' := emb_bij (R := R) f2 hf2 {x} hx1
    (Set.singleton_subset_iff.2 ⟨⟨x, hCt hx⟩, rfl⟩) B rfl m2' k
  have br : Function.Bijective (pm (R := R) Cᶜ {x}ᶜ (ContinuousMap.id _) mC k) :=
    ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.proved.1 R N C hCc hC x hx k
  -- the restriction on the chart domain is bijective
  have sq2 : ∀ u, pm (R := R) B {x}ᶜ f2 m2' k (pm A B (ContinuousMap.id T) mAB k u) =
      pm Cᶜ {x}ᶜ (ContinuousMap.id _) mC k (pm A Cᶜ f2 m2 k u) := by
    intro u
    have c1 := pm_comp (R := R) (ContinuousMap.id T) mAB f2 m2' k u
    have c2 := pm_comp (R := R) f2 m2 (ContinuousMap.id _) mC k u
    exact c1.trans c2.symm
  have bmid : Function.Bijective (pm (R := R) A B (ContinuousMap.id T) mAB k) := by
    refine (Function.Bijective.of_comp_iff' b2' _).1 ?_
    have e1 : pm (R := R) B {x}ᶜ f2 m2' k ∘ pm A B (ContinuousMap.id T) mAB k =
        pm Cᶜ {x}ᶜ (ContinuousMap.id _) mC k ∘ pm A Cᶜ f2 m2 k := funext sq2
    rw [e1]
    exact br.comp b2
  have sq1 : ∀ u, pm (R := R) (e.symm '' C)ᶜ ({e.symm x}ᶜ : Set M) (ContinuousMap.id M) h k
      (pm A (e.symm '' C)ᶜ f1 m1 k u) =
      pm B ({e.symm x}ᶜ : Set M) f1 m1' k (pm A B (ContinuousMap.id T) mAB k u) := by
    intro u
    have c1 := pm_comp (R := R) f1 m1 (ContinuousMap.id M) h k u
    have c2 := pm_comp (R := R) (ContinuousMap.id T) mAB f1 m1' k u
    exact c1.trans c2.symm
  refine (Function.Bijective.of_comp_iff _ b1).1 ?_
  have e1 : pm (R := R) (e.symm '' C)ᶜ ({e.symm x}ᶜ : Set M) (ContinuousMap.id M) h k ∘
      pm A (e.symm '' C)ᶜ f1 m1 k =
      pm B ({e.symm x}ᶜ : Set M) f1 m1' k ∘ pm A B (ContinuousMap.id T) mAB k := funext sq1
  rw [e1]
  exact b1'.comp bmid

/-- A relative cycle which generates the local homology at some point near `y0`, among points of
an explicit neighbourhood, generates it at `y0`. -/
theorem gen_back (y0 : M) (hy0 : y0 ∈ e.source) (W : Set M) (hW : IsOpen W) (hy0W : y0 ∈ W) :
    ∃ V : Set M, IsOpen V ∧ y0 ∈ V ∧ V ⊆ W ∧ ∀ q ∈ V, ∀ (k : ℕ) (c : singularChain R M k),
      Rel R Wᶜ k c → Gen (R := R) (cl R ({q}ᶜ : Set M) k c) →
      Rel R ({y0}ᶜ : Set M) k c ∧ Gen (R := R) (cl R ({y0}ᶜ : Set M) k c) := by
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm hW
  have hmem : e y0 ∈ e.target ∩ e.symm ⁻¹' W :=
    ⟨e.map_source hy0, show e.symm (e y0) ∈ W by rw [e.left_inv hy0]; exact hy0W⟩
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds hmem)
  let C := Metric.closedBall (e y0) r
  have hCc : IsCompact C := isCompact_closedBall _ _
  have hC : Convex ℝ C := convex_closedBall _ _
  have hCt : C ⊆ e.target := fun z hz => (hball hz).1
  let V : Set M := e.source ∩ e ⁻¹' Metric.ball (e y0) r
  have hV : IsOpen V := e.isOpen_inter_preimage Metric.isOpen_ball
  have hKW : e.symm '' C ⊆ W := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hball hc).2
  have hVK : ∀ q ∈ V, q ∈ e.symm '' C := fun q hq =>
    ⟨e q, Metric.ball_subset_closedBall hq.2, e.left_inv hq.1⟩
  have hy0V : y0 ∈ V := ⟨hy0, Metric.mem_ball_self hr⟩
  refine ⟨V, hV, hy0V, fun q hq => hKW (hVK q hq), fun q hq k c hc hg => ?_⟩
  have hcK : Rel R (e.symm '' C)ᶜ k c := rel_mono (Set.compl_subset_compl.2 hKW) hc
  have key : ∀ p ∈ V, Rel R ({p}ᶜ : Set M) k c ∧ ∃ h : Set.MapsTo (ContinuousMap.id M)
      (e.symm '' C)ᶜ ({p}ᶜ : Set M),
      pm (R := R) (e.symm '' C)ᶜ ({p}ᶜ : Set M) (ContinuousMap.id M) h k
        (cl R (e.symm '' C)ᶜ k c) = cl R ({p}ᶜ : Set M) k c ∧
      Function.Bijective (pm (R := R) (e.symm '' C)ᶜ ({p}ᶜ : Set M) (ContinuousMap.id M) h k) := by
    intro p hp
    have h : Set.MapsTo (ContinuousMap.id M) (e.symm '' C)ᶜ ({p}ᶜ : Set M) :=
      fun z hz hzp => hz (by
        have : z = p := hzp
        rw [this]
        exact hVK p hp)
    have h1 := pm_cl (R := R) (ContinuousMap.id M) h hcK
    rw [push_id] at h1
    refine ⟨h1.1, h, h1.2, ?_⟩
    have hp' : e.symm (e p) = p := e.left_inv hp.1
    have h' : Set.MapsTo (ContinuousMap.id M) (e.symm '' C)ᶜ ({e.symm (e p)}ᶜ : Set M) := by
      rw [hp']
      exact h
    have b := chartBall_restrict_bij R e C hCc hC hCt (e p)
      (Metric.ball_subset_closedBall hp.2) h' k
    have gen : ∀ (p' : M) (_ : p' = p) (h'' : Set.MapsTo (ContinuousMap.id M)
        (e.symm '' C)ᶜ ({p'}ᶜ : Set M)),
        Function.Bijective (pm (R := R) (e.symm '' C)ᶜ ({p'}ᶜ : Set M) (ContinuousMap.id M) h'' k) →
        Function.Bijective (pm (R := R) (e.symm '' C)ᶜ ({p}ᶜ : Set M) (ContinuousMap.id M) h k) := by
      rintro p' rfl h'' b''
      exact b''
    exact gen _ hp' h' b
  obtain ⟨-, hq1, eq1, bq⟩ := key q hq
  obtain ⟨hr0, hy1, ey, by0⟩ := key y0 hy0V
  refine ⟨hr0, ?_⟩
  rw [← eq1] at hg
  have hgK : Gen (R := R) (cl R (e.symm '' C)ᶜ k c) := gen_of_map _ bq.1 hg
  rw [← ey]
  exact gen_map _ by0.2 hgK

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
