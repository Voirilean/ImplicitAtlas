import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components.Symplectic

/-!
# Flow restriction, regularity inheritance, and contractible fixed-point bijection

Restricts a Hamiltonian flow `F : Flow H` to each connected component `Piece c`, proves that
`Regular F` is inherited by each component flow, and constructs the canonical bijection
`fixedSet F ≃ Σ c, fixedSet (pieceFlow M H F c)`.
-/

noncomputable section
open scoped Classical Manifold Topology ContDiff
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components

section FlowRestriction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  (M : Full.GW.ClosedSymplectic E X) (H : Full.HF.Hamiltonian M) (F : Full.HF.Flow H)

/-- On `[0, 1]`, the flow starting in component `c` stays in `compSet c`. -/
theorem flow_mem_compSet {c : ConnectedComponents X} (p : Piece E c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    F.evolution t p.val ∈ compSet c := by
  have hcont : ContinuousOn (fun s : ℝ => F.evolution s p.val) (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun q : ℝ × X => F.evolution q.1 q.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      F.smooth.continuousOn
    exact h1.comp (continuous_id.prod_mk continuous_const).continuousOn
      (fun s hs => ⟨hs, Set.mem_univ _⟩)
  have hconn : IsConnected ((fun s : ℝ => F.evolution s p.val) '' Set.Icc (0 : ℝ) 1) :=
    (isConnected_Icc (by norm_num : (0 : ℝ) ≤ 1)).image _ hcont
  have h0 : p.val ∈ (fun s : ℝ => F.evolution s p.val) '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, by norm_num⟩, F.initial p.val⟩
  have hsub : (fun s : ℝ => F.evolution s p.val) '' Set.Icc (0 : ℝ) 1 ⊆ connectedComponent p.val :=
    hconn.subset_connectedComponent h0
  have hmem : F.evolution t p.val ∈ connectedComponent p.val := hsub ⟨t, ht, rfl⟩
  have hp : ((p.val : X) : ConnectedComponents X) = c := p.property
  rw [← compSet_mk, hp] at hmem
  exact hmem

/-- Near every `t ∈ [0, 1]` (including the endpoints `0` and `1`), the ambient flow curve stays
inside the open set `compSet c`. -/
theorem flow_eventually_mem_compSet {c : ConnectedComponents X} (p : Piece E c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᶠ s in 𝓝 t, F.evolution s p.val ∈ compSet c := by
  have hcont : ContinuousAt (fun s : ℝ => F.evolution s p.val) t :=
    (F.solves p.val t ht).1.continuousAt
  exact hcont.preimage_mem_nhds
    ((compSet_isOpen E c).mem_nhds (flow_mem_compSet M H F p ht))

/-- Component-restricted evolution map. Outside `compSet c` (which can only occur outside an open
neighborhood of `[0, 1]`), it falls back to `p`. -/
def pieceEvolution (c : ConnectedComponents X) (t : ℝ) (p : Piece E c) :
    Piece E c :=
  if h : F.evolution t p.val ∈ compSet c then ⟨F.evolution t p.val, h⟩ else p

theorem pieceEvolution_val {c : ConnectedComponents X} (p : Piece E c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (pieceEvolution M H F c t p : X) = F.evolution t p.val := by
  simp only [pieceEvolution, dif_pos (flow_mem_compSet M H F p ht)]

theorem pieceEvolution_eventually_val {c : ConnectedComponents X} (p : Piece E c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (fun s => (pieceEvolution M H F c s p : X)) =ᶠ[𝓝 t] (fun s => F.evolution s p.val) := by
  filter_upwards [flow_eventually_mem_compSet M H F p ht] with s hs
  simp only [pieceEvolution, dif_pos hs]

/-- Restricted Hamiltonian flow on component `c`. -/
def pieceFlow (c : ConnectedComponents X) :
    Full.HF.Flow (pieceHamiltonian M H c) where
  evolution := pieceEvolution M H F c
  initial p := by
    apply Subtype.ext
    rw [pieceEvolution_val M H F p ⟨le_rfl, by norm_num⟩]
    exact F.initial p.val
  smooth := by
    letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
    rw [contMDiffOn_piece_iff]
    have hcomp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × Piece E c => F.evolution q.1 (compIncl E c q.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
      F.smooth.comp (ContMDiff.prod_map contMDiff_id (compIncl_smooth c)).contMDiffOn
        (fun q hq => ⟨hq.1, Set.mem_univ _⟩)
    refine hcomp.congr ?_
    intro q hq
    exact pieceEvolution_val M H F q.2 hq.1
  solves p t ht := by
    letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
    have hev := pieceEvolution_eventually_val M H F p ht
    have hsol := F.solves p.val t ht
    have hmd_val : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
        (fun s => (pieceEvolution M H F c s p : X)) t :=
      hsol.1.congr_of_eventuallyEq hev
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => pieceEvolution M H F c s p) t :=
      (mdifferentiableAt_piece_iff c).mpr hmd_val
    refine ⟨hmd, ?_⟩
    have hι_md : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c)
        (pieceEvolution M H F c t p) :=
      (compIncl_smooth c).mdifferentiableAt (by simp)
    have hd_ι := mfderiv_compIncl c (pieceEvolution M H F c t p)
    have hchain :
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) (pieceEvolution M H F c t p)
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => pieceEvolution M H F c s p) t (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => F.evolution s p.val) t (1 : ℝ) := by
      have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) t hι_md hmd
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (compIncl E c ∘ fun s => pieceEvolution M H F c s p) t =
          mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => F.evolution s p.val) t :=
        Filter.EventuallyEq.mfderiv_eq hev
      exact (congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) (hc.symm.trans h1))
    have hvec := piece_hamiltonianField_eq M H c (t : Full.AN.FloerTime)
      (pieceEvolution M H F c t p)
    have hval_t : compIncl E c (pieceEvolution M H F c t p) = F.evolution t p.val :=
      pieceEvolution_val M H F p ht
    rw [hd_ι] at hchain hvec
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => pieceEvolution M H F c s p) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun s => F.evolution s p.val) t (1 : ℝ) at hchain
    change Full.AN.hamiltonianField (pieceClosedSymplectic M c).symp
        (fun q => (pieceHamiltonian M H c).value q (t : Full.AN.FloerTime))
        (pieceEvolution M H F c t p) =
      Full.AN.hamiltonianField M.symp (fun x => H.value x (t : Full.AN.FloerTime))
        (compIncl E c (pieceEvolution M H F c t p)) at hvec
    rw [hchain, hsol.2, hvec, hval_t]
  slice t ht := by
    letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
    rw [contMDiff_piece_iff]
    have hcomp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun p : Piece E c =>
        F.evolution t (compIncl E c p)) :=
      (F.slice t ht).comp (compIncl_smooth c)
    have heq : (fun p : Piece E c => (pieceEvolution M H F c t p : X)) =
        (fun p : Piece E c => F.evolution t (compIncl E c p)) := by
      funext p
      exact pieceEvolution_val M H F p ht
    rwa [heq]

theorem pieceFlow_actual (c : ConnectedComponents X) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (p : Piece E c) :
    compIncl E c ((pieceFlow M H F c).evolution t p) =
      F.evolution t (compIncl E c p) :=
  pieceEvolution_val M H F p ht

private theorem castTangent_eq {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y]
    {y z : Y} (hyz : y = z) (u : TangentSpace 𝓘(ℝ, E) y) :
    (hyz ▸ u : TangentSpace 𝓘(ℝ, E) z) = (u : E) := by
  cases hyz
  rfl

/-- Regularity of `F` is inherited by every component flow. -/
theorem pieceFlow_regular (hreg : Full.HF.Regular F) (c : ConnectedComponents X) :
    Full.HF.Regular (pieceFlow M H F c) := by
  letI : IsManifold 𝓘(ℝ, E) ∞ X := M.symp.manifold
  intro p hp v hv
  have hx : Full.HF.timeOne F (compIncl E c p) = compIncl E c p := by
    have h1 := pieceFlow_actual M H F c 1 ⟨by norm_num, le_rfl⟩ p
    change compIncl E c (Full.HF.timeOne (pieceFlow M H F c) p) =
      Full.HF.timeOne F (compIncl E c p) at h1
    rw [hp] at h1
    exact h1.symm
  have hcast_p :
      (hp ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne (pieceFlow M H F c)) p v :
        TangentSpace 𝓘(ℝ, E) p) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne (pieceFlow M H F c)) p v : E) :=
    castTangent_eq (E := E) hp _
  have hcast_x :
      (hx ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne F) (compIncl E c p) v :
        TangentSpace 𝓘(ℝ, E) (compIncl E c p)) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne F) (compIncl E c p) v : E) :=
    castTangent_eq (E := E) hx _
  have hfun : compIncl E c ∘ Full.HF.timeOne (pieceFlow M H F c) =
      Full.HF.timeOne F ∘ compIncl E c := by
    funext q
    exact pieceFlow_actual M H F c 1 ⟨by norm_num, le_rfl⟩ q
  have hmd_fp : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne (pieceFlow M H F c)) p :=
    ((pieceFlow M H F c).slice 1 ⟨by norm_num, le_rfl⟩).mdifferentiableAt (by simp)
  have hmd_fx : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne F) (compIncl E c p) :=
    (F.slice 1 ⟨by norm_num, le_rfl⟩).mdifferentiableAt (by simp)
  have hmd_ι1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c)
      (Full.HF.timeOne (pieceFlow M H F c) p) :=
    (compIncl_smooth c).mdifferentiableAt (by simp)
  have hmd_ι2 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p :=
    (compIncl_smooth c).mdifferentiableAt (by simp)
  have hchainL := mfderiv_comp p hmd_ι1 hmd_fp
  have hchainR := mfderiv_comp p hmd_fx hmd_ι2
  rw [hfun] at hchainL
  have heq_deriv :
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) (Full.HF.timeOne (pieceFlow M H F c) p)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne (pieceFlow M H F c)) p) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne F) (compIncl E c p)).comp
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (compIncl E c) p) :=
    hchainL.symm.trans hchainR
  rw [mfderiv_compIncl c _, mfderiv_compIncl c p] at heq_deriv
  apply hreg (compIncl E c p) hx v
  rw [hcast_x]
  rw [hcast_p] at hv
  have hvw : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne (pieceFlow M H F c)) p v : E) =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Full.HF.timeOne F) (compIncl E c p) v : E) :=
    congrArg (fun L : E →L[ℝ] E => L v) heq_deriv
  exact hvw.symm.trans hv

/-- Helper: the component flow loop maps via `compIncl` to the ambient flow loop. -/
theorem pieceFlow_loop (c : ConnectedComponents X) (p : Piece E c)
    (z : Full.HF.LoopCircle) :
    compIncl E c (Full.HF.flowLoop (pieceFlow M H F c) p z) =
      Full.HF.flowLoop F (compIncl E c p) z := by
  unfold Full.HF.flowLoop
  have h := (AddCircle.equivIco (1 : ℝ) 0 (Full.HF.turn.symm z)).property
  have hi : (AddCircle.equivIco (1 : ℝ) 0 (Full.HF.turn.symm z)).val ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨h.1, by simpa only [zero_add] using le_of_lt h.2⟩
  exact pieceFlow_actual M H F c _ hi p

/-- `CappingDisk` is connected (it is the closed unit ball in `ℂ`). -/
theorem cappingDisk_connected : ConnectedSpace Full.HF.CappingDisk := by
  have heq : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
    ext z
    simp only [Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
  have hconn : IsConnected {z : ℂ | ‖z‖ ≤ 1} := by
    rw [heq]
    exact (convex_closedBall (0 : ℂ) 1).isConnected
      (Metric.nonempty_closedBall.mpr (by norm_num))
  exact isConnected_iff_connectedSpace.mp hconn

/-- Bijection between contractible fixed points of `F` and the disjoint union of component
contractible fixed points. -/
def pieceFixedEquiv :
    ↥(Full.HF.fixedSet F) ≃ Σ c : ConnectedComponents X, ↥(Full.HF.fixedSet (pieceFlow M H F c)) where
  toFun y :=
    let c : ConnectedComponents X := (y.val : ConnectedComponents X)
    let p : Piece E c := ⟨y.val, rfl⟩
    ⟨c, ⟨p, by
      obtain ⟨hfix, u, hu⟩ := y.property
      refine ⟨?_, ?_⟩
      · apply Subtype.ext
        have h1 : compIncl E c (Full.HF.timeOne (pieceFlow M H F c) p) =
            Full.HF.timeOne F (compIncl E c p) :=
          pieceFlow_actual M H F c 1 ⟨by norm_num, le_rfl⟩ p
        exact h1.trans hfix
      · haveI : ConnectedSpace Full.HF.CappingDisk := cappingDisk_connected
        have hrange : IsConnected (Set.range u) := isConnected_range u.continuous
        let z0 : Full.HF.LoopCircle := Full.HF.turn (0 : Full.AN.FloerTime)
        have hmem0 : u (Full.HF.boundaryPoint z0) ∈ compSet c := by
          rw [hu z0]
          unfold Full.HF.flowLoop
          have h := (AddCircle.equivIco (1 : ℝ) 0 (Full.HF.turn.symm z0)).property
          have hi : (AddCircle.equivIco (1 : ℝ) 0 (Full.HF.turn.symm z0)).val ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨h.1, by simpa only [zero_add] using le_of_lt h.2⟩
          exact flow_mem_compSet M H F p hi
        have hu_mem : ∀ w : Full.HF.CappingDisk, u w ∈ compSet c := by
          have hsub : Set.range u ⊆ connectedComponent (u (Full.HF.boundaryPoint z0)) :=
            hrange.subset_connectedComponent ⟨Full.HF.boundaryPoint z0, rfl⟩
          intro w
          have hw := hsub ⟨w, rfl⟩
          have hc0 : ((u (Full.HF.boundaryPoint z0) : X) : ConnectedComponents X) = c := hmem0
          rw [← compSet_mk, hc0] at hw
          exact hw
        refine ⟨⟨fun w => ⟨u w, hu_mem w⟩, u.continuous.subtype_mk hu_mem⟩, ?_⟩
        intro z
        apply Subtype.ext
        have hloop : compIncl E c (Full.HF.flowLoop (pieceFlow M H F c) p z) =
            Full.HF.flowLoop F (compIncl E c p) z :=
          pieceFlow_loop M H F c p z
        exact (hu z).trans hloop.symm⟩⟩
  invFun q :=
    ⟨compIncl E q.1 q.2.val, by
      obtain ⟨hp, u, hu⟩ := q.2.property
      refine ⟨?_, ⟨(compIncl E q.1).comp u, ?_⟩⟩
      · have h1 := pieceFlow_actual M H F q.1 1 ⟨by norm_num, le_rfl⟩ q.2.val
        change compIncl E q.1 (Full.HF.timeOne (pieceFlow M H F q.1) q.2.val) =
          Full.HF.timeOne F (compIncl E q.1 q.2.val) at h1
        rw [hp] at h1
        exact h1.symm
      · intro z
        change compIncl E q.1 (u (Full.HF.boundaryPoint z)) =
          Full.HF.flowLoop F (compIncl E q.1 q.2.val) z
        rw [hu z]
        exact pieceFlow_loop M H F q.1 q.2.val z⟩
  left_inv y := Subtype.ext rfl
  right_inv := by
    rintro ⟨c, ⟨⟨x, hx⟩, hprop⟩⟩
    change (x : ConnectedComponents X) = c at hx
    subst hx
    rfl

theorem pieceFixedEquiv_actual (y : ↥(Full.HF.fixedSet F)) :
    compIncl E (pieceFixedEquiv M H F y).1 (pieceFixedEquiv M H F y).2.val = y.val :=
  rfl

end FlowRestriction

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Components
end
