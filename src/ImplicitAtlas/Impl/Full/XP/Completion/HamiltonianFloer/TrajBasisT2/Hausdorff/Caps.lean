import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Iso
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Chains
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Approx

/-! The capped orbits of two trajectories with matching pieces agree: the loops by uniqueness of
uniform limits, the cap classes by the homology condition of the pieces. -/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajCompactCapHomology.SphereModel

/-! The group structure of the chain group, given explicitly: with a charted space in scope the
instance search for it runs out of time. -/

local instance (priority := 10000) chainsAddCommGroup {X : Type} :
    AddCommGroup (FloerCap.Chains X) :=
  (inferInstance : AddCommGroup (FreeAbelianGroup (FloerSimplex 2 → X)))

local instance (priority := 10000) chainsAddGroup {X : Type} : AddGroup (FloerCap.Chains X) :=
  chainsAddCommGroup.toAddGroup

local instance (priority := 10000) chainsAddCommMonoid {X : Type} :
    AddCommMonoid (FloerCap.Chains X) :=
  chainsAddCommGroup.toAddCommMonoid

local instance (priority := 10000) chainsSub {X : Type} : Sub (FloerCap.Chains X) :=
  chainsAddCommGroup.toSub

local instance (priority := 10000) chainsAdd {X : Type} : Add (FloerCap.Chains X) :=
  chainsAddCommGroup.toAdd

theorem continuous_coord : Continuous Cylinder.coord := by
  unfold Cylinder.coord
  have h : Continuous (fun p : Cylinder => (AddCircle.toCircle p.1 : ℂ)) :=
    continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_fst)
  exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_snd)).mul h

theorem tendsto_of_loopUniformly {X : Type} [TopologicalSpace X] {U : Cylinder → X}
    {γ : AngleCircle → X} {l : Filter ℝ} (h : TendstoLoopUniformly U γ l) (θ : AngleCircle) :
    Tendsto (fun s => U (θ, s)) l (𝓝 (γ θ)) := by
  -- Points of the circle are closed: given from the metric, instance search is slow here.
  haveI : T1Space AngleCircle :=
    ⟨fun x => by rw [← Metric.closedBall_zero (x := x)]; exact Metric.isClosed_ball⟩
  rw [tendsto_nhds]
  intro V hV hθ
  have hW : IsOpen (V ×ˢ (univ : Set AngleCircle) ∪ univ ×ˢ ({θ}ᶜ : Set AngleCircle)) :=
    (hV.prod isOpen_univ).union (isOpen_univ.prod isOpen_compl_singleton)
  have hg : ∀ t, (γ t, t) ∈
      V ×ˢ (univ : Set AngleCircle) ∪ univ ×ˢ ({θ}ᶜ : Set AngleCircle) := by
    intro t
    by_cases ht : t = θ
    · subst ht
      exact Or.inl ⟨hθ, trivial⟩
    · exact Or.inr ⟨trivial, ht⟩
  refine (h _ hW hg).mono fun s hs => ?_
  rcases hs θ with h1 | h1
  · exact h1.1
  · exact absurd (mem_singleton θ) h1.2

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n k : ℕ} {σ : FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

theorem continuous_orbit_loop {v : Fin (n + 1)} (γ : σ.Orbit v) : Continuous γ.loop := by
  have hquot : Topology.IsQuotientMap (fun t : ℝ => (t : FloerTime)) :=
    QuotientAddGroup.isOpenMap_coe.isQuotientMap continuous_quot_mk
      QuotientAddGroup.mk_surjective
  rw [hquot.continuous_iff]
  exact γ.smooth.continuous

theorem loop_eq_of_angle {v w : Fin (n + 1)} (γ : σ.Orbit v) (γ' : σ.Orbit w)
    (h : ∀ θ, γ.angleLoop θ = γ'.angleLoop θ) : γ.loop = γ'.loop := by
  funext t
  have h1 := h (unitCircleToAngle t)
  simpa [FloerCappedOrbit.angleLoop] using h1

theorem cappedOrbit_heq {v w : Fin (n + 1)} (h : v = w) (γ : σ.Orbit v) (γ' : σ.Orbit w)
    (hl : γ.loop = γ'.loop)
    (hc : ∀ (D : FloerCap γ.loop) (D' : FloerCap γ'.loop), D.toClass = γ.cap →
      D'.toClass = γ'.cap → D'.chain - D.chain ∈ FloerCap.boundaries M) : HEq γ γ' := by
  subst h
  obtain ⟨l, s, o, c⟩ := γ
  obtain ⟨l', s', o', c'⟩ := γ'
  change l = l' at hl
  subst hl
  obtain ⟨D, hD⟩ := Quotient.exists_rep c
  obtain ⟨D', hD'⟩ := Quotient.exists_rep c'
  have h1 := hc D D' hD hD'
  have e : c = c' := by
    rw [← hD, ← hD']
    exact ((FloerCap.toClass_eq_iff D' D).2 h1).symm
  subst e
  rfl

theorem chain_sub_mem_of_heq {v w : Fin (n + 1)} (h : v = w) (γ : σ.Orbit v) (γ' : σ.Orbit w)
    (hh : HEq γ γ') (D : FloerCap γ.loop) (D' : FloerCap γ'.loop) (hD : D.toClass = γ.cap)
    (hD' : D'.toClass = γ'.cap) : D'.chain - D.chain ∈ FloerCap.boundaries M := by
  subst h
  obtain rfl := eq_of_heq hh
  exact (FloerCap.toClass_eq_iff D' D).1 (hD'.trans hD.symm)

theorem continuous_mainCylinder (a : FloerTrajectory σ γm γp k) (i : Fin k) :
    Continuous (a.tree.mainCylinderMap a.building.map i) := by
  obtain ⟨ψ, -, -, hax⟩ := exists_main_normal a.tree i
  have hx : ∀ q, ((a.tree.mainEquiv i).symm q).1 = ψ.symm (OnePoint.some q.coord) := by
    intro q
    have hmem := ((a.tree.mainEquiv i).symm q).2
    have h1 := hax _ hmem.1 hmem.2
    have h2 : a.tree.cylinder i (a.tree.main i) ((a.tree.mainEquiv i).symm q).1 = q :=
      (a.tree.mainEquiv i).apply_symm_apply q
    rw [h2] at h1
    rw [← h1, ψ.symm_apply_apply]
  have hc : Continuous (fun q => ((a.tree.mainEquiv i).symm q).1) := by
    rw [funext hx]
    exact ψ.symm.continuous.comp (OnePoint.continuous_coe.comp continuous_coord)
  have hs := (a.building.map_smooth i (a.tree.main i) (a.tree.main_piece i)).continuousOn
  exact hs.comp_continuous hc
    (fun q => (mem_main_domain a.tree i _).2 ((a.tree.mainEquiv i).symm q).2)

/-! ### Comparison of two trajectories with matching pieces -/

variable (a b : FloerTrajectory σ γm γp k) (Φ : a.tree.Preimage ≃ₜ b.tree.Preimage)
  (hΦ : Respects a.tree b.tree Φ) (he : EndsFixed a.tree b.tree Φ) (τ : Fin k → ℝ)
  (hshift : ∀ i c, a.tree.pieceOf c = i →
    ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      b.tree.cylinder i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x) =
        ((a.tree.cylinder i c x).1, (a.tree.cylinder i c x).2 + τ i))
  (hmap : ∀ i c, a.tree.pieceOf c = i →
    ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      b.building.map i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x) =
        a.building.map i c x)
  (hhol : ∀ c, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (Φ (c, x)).2))
  (hhol' : ∀ d, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => (Φ.symm (d, y)).2))

include hΦ he hshift hmap in
theorem mainCylinder_shift (i : Fin k) (θ : AngleCircle) (s : ℝ) :
    a.tree.mainCylinderMap a.building.map i (θ, s) =
      b.tree.mainCylinderMap b.building.map i (θ, s + τ i) := by
  obtain ⟨⟨x, hx⟩, e⟩ := (a.tree.cylinder_main_bijective i).surjective ((θ, s) : Cylinder)
  have hxd := (mem_main_domain a.tree i x).2 hx
  have hc := hshift i (a.tree.main i) (a.tree.main_piece i) x hxd
  have hm := hmap i (a.tree.main i) (a.tree.main_piece i) x hxd
  have hbm := branch_main a.tree b.tree Φ hΦ he i
  rw [hbm] at hc hm
  have e' : a.tree.cylinder i (a.tree.main i) x = (θ, s) := e
  rw [e'] at hc
  have hneg : mobOf a b Φ (a.tree.main i) (a.tree.negEnd i) = b.tree.negEnd i :=
    congrArg Prod.snd (map_negPoint a.tree b.tree Φ hΦ he i)
  have hpos : mobOf a b Φ (a.tree.main i) (a.tree.posEnd i) = b.tree.posEnd i :=
    congrArg Prod.snd (map_posPoint a.tree b.tree Φ hΦ he i)
  have hy : mobOf a b Φ (a.tree.main i) x ≠ b.tree.negEnd i ∧
      mobOf a b Φ (a.tree.main i) x ≠ b.tree.posEnd i :=
    ⟨fun h => hx.1 ((mobOf a b Φ (a.tree.main i)).injective (h.trans hneg.symm)),
      fun h => hx.2 ((mobOf a b Φ (a.tree.main i)).injective (h.trans hpos.symm))⟩
  have hsa : (a.tree.mainEquiv i).symm (θ, s) = ⟨x, hx⟩ := by
    rw [Equiv.symm_apply_eq]
    exact e'.symm
  have hsb : (b.tree.mainEquiv i).symm (θ, s + τ i) =
      ⟨mobOf a b Φ (a.tree.main i) x, hy⟩ := by
    rw [Equiv.symm_apply_eq]
    exact hc.symm
  show a.building.map i (a.tree.main i) ((a.tree.mainEquiv i).symm (θ, s)).1 =
    b.building.map i (b.tree.main i) ((b.tree.mainEquiv i).symm (θ, s + τ i)).1
  rw [hsa, hsb]
  exact hm.symm

include hΦ he hshift hmap hhol hhol' in
theorem pieceChain_sub_mem (i : Fin k) (γ₀ γ₁ : FloerTime → M) (hγ₀ : Continuous γ₀)
    (hγ₁ : Continuous γ₁)
    (hneg : TendstoLoopUniformly (b.tree.mainCylinderMap b.building.map i)
      (fun t => γ₀ (unitCircleToAngle.symm t)) atBot)
    (hpos : TendstoLoopUniformly (b.tree.mainCylinderMap b.building.map i)
      (fun t => γ₁ (unitCircleToAngle.symm t)) atTop)
    (D₀ : FloerCap γ₀) (D₁ : FloerCap γ₁) :
    a.tree.pieceChain a.building.map (fun t => γ₀ (unitCircleToAngle.symm t))
          (fun t => γ₁ (unitCircleToAngle.symm t)) i -
        b.tree.pieceChain b.building.map (fun t => γ₀ (unitCircleToAngle.symm t))
          (fun t => γ₁ (unitCircleToAngle.symm t)) i ∈ FloerCap.boundaries M := by
  have hA := annulusChain_shift (U := b.tree.mainCylinderMap b.building.map i)
    (V := a.tree.mainCylinderMap a.building.map i) (continuous_mainCylinder b i) hγ₀ hγ₁ hneg
    hpos D₀ D₁ (τ i)
    (fun θ s => mainCylinder_shift a b Φ hΦ he τ hshift hmap i θ s)
  have hsum : ∀ (s : Finset a.tree.Branch) (t : Finset b.tree.Branch),
      (∀ c, c ∈ s ↔ branchEquiv a.tree b.tree Φ c ∈ t) →
      (∀ c ∈ s, AN.sphereChain (a.building.map i c) -
          AN.sphereChain (b.building.map i (branchEquiv a.tree b.tree Φ c)) ∈
        FloerCap.boundaries M) →
      (∑ c ∈ s, AN.sphereChain (a.building.map i c)) -
          ∑ d ∈ t, AN.sphereChain (b.building.map i d) ∈ FloerCap.boundaries M := by
    intro s t hst hmem
    rw [← Finset.sum_equiv (branchEquiv a.tree b.tree Φ) hst
      (f := fun c => AN.sphereChain (b.building.map i (branchEquiv a.tree b.tree Φ c)))
      (g := fun d => AN.sphereChain (b.building.map i d)) (fun _ _ => rfl),
      ← Finset.sum_sub_distrib]
    exact (FloerCap.boundaries M).sum_mem hmem
  unfold FloerCylinderTree.pieceChain
  rw [add_sub_add_comm]
  refine (FloerCap.boundaries M).add_mem hA (hsum _ _ ?_ ?_)
  · intro c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pieceOf_branch a.tree b.tree Φ hΦ he c, ← branch_main a.tree b.tree Φ hΦ he i]
    simp only [ne_eq, EmbeddingLike.apply_eq_iff_eq]
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hbm : branchEquiv a.tree b.tree Φ c ≠ b.tree.main i := fun h =>
      hc2 ((branchEquiv a.tree b.tree Φ).injective
        (h.trans (branch_main a.tree b.tree Φ hΦ he i).symm))
    have hp : b.tree.pieceOf (branchEquiv a.tree b.tree Φ c) = i :=
      (pieceOf_branch a.tree b.tree Φ hΦ he c).trans hc1
    have hcont : Continuous (b.building.map i (branchEquiv a.tree b.tree Φ c)) := by
      rw [continuous_iff_continuousOn_univ]
      exact (b.building.map_smooth i _ hp).continuousOn.mono
        (fun x _ => mem_bubble_domain b.tree i _ hbm x)
    let m : SphereAut :=
      { toEquiv := mobOf a b Φ c
        contMDiff_toFun := hhol c
        contMDiff_invFun := hhol' (branchEquiv a.tree b.tree Φ c) }
    have h := sphereChain_comp_biholo ⟨_, hcont⟩ m
    have e : a.building.map i c =
        fun x => b.building.map i (branchEquiv a.tree b.tree Φ c) (m x) :=
      funext fun x => (hmap i c hc1 x (mem_bubble_domain a.tree i c hc2 x)).symm
    rw [e]
    exact h

/-- The difference of two caps follows from the two class conditions, the difference of the caps
one step before and the difference of the piece chains. -/
theorem mem_of_cap_relations {G : Type*} [AddCommGroup G] (S : AddSubgroup G)
    {x₀ x₁ y₀ y₁ p q : G} (H1 : x₁ - x₀ - p ∈ S) (H2 : y₁ - y₀ - q ∈ S) (h0 : y₀ - x₀ ∈ S)
    (hP : p - q ∈ S) : y₁ - x₁ ∈ S := by
  have key := S.sub_mem (S.add_mem (S.sub_mem H2 H1) h0) hP
  have e : y₁ - y₀ - q - (x₁ - x₀ - p) + (y₀ - x₀) - (p - q) = y₁ - x₁ := by abel
  rwa [e] at key

include hΦ he hshift hmap hhol hhol' in
theorem orbit_heq (hvert : ∀ j, a.line.vertex j = b.line.vertex j) (j : Fin (k + 1)) :
    HEq (a.building.orbit j) (b.building.orbit j) := by
  have hloop : ∀ i : Fin k,
      (a.building.orbit i.castSucc).loop = (b.building.orbit i.castSucc).loop ∧
        (a.building.orbit i.succ).loop = (b.building.orbit i.succ).loop := by
    intro i
    refine ⟨loop_eq_of_angle _ _ fun θ => ?_, loop_eq_of_angle _ _ fun θ => ?_⟩
    · have ha := tendsto_of_loopUniformly (a.building.asymptotic_neg i) θ
      have hb := (tendsto_of_loopUniformly (b.building.asymptotic_neg i) θ).comp
        (tendsto_atBot_add_const_right atBot (τ i) tendsto_id)
      exact tendsto_nhds_unique ha
        (hb.congr fun s => (mainCylinder_shift a b Φ hΦ he τ hshift hmap i θ s).symm)
    · have ha := tendsto_of_loopUniformly (a.building.asymptotic_pos i) θ
      have hb := (tendsto_of_loopUniformly (b.building.asymptotic_pos i) θ).comp
        (tendsto_atTop_add_const_right atTop (τ i) tendsto_id)
      exact tendsto_nhds_unique ha
        (hb.congr fun s => (mainCylinder_shift a b Φ hΦ he τ hshift hmap i θ s).symm)
  induction j using Fin.induction with
  | zero =>
    have ha : HEq (a.building.orbit 0) γm :=
      (cast_heq _ _).symm.trans (heq_of_eq a.building.orbit_first)
    have hb : HEq (b.building.orbit 0) γm :=
      (cast_heq _ _).symm.trans (heq_of_eq b.building.orbit_first)
    exact ha.trans hb.symm
  | succ i ih =>
    refine cappedOrbit_heq (hvert i.succ) _ _ (hloop i).2 fun D₁ D₁' hD₁ hD₁' => ?_
    obtain ⟨D₀, hD₀⟩ := (a.building.orbit i.castSucc).boundsDisk
    obtain ⟨D₀', hD₀'⟩ := (b.building.orbit i.castSucc).boundsDisk
    have h0 := chain_sub_mem_of_heq (hvert i.castSucc) _ _ ih D₀ D₀' hD₀ hD₀'
    have H1 := a.building.homology i D₀ D₁ hD₀ hD₁
    have H2 := b.building.homology i D₀' D₁' hD₀' hD₁'
    have e₀ : (b.building.orbit i.castSucc).angleLoop =
        fun t => (a.building.orbit i.castSucc).loop (unitCircleToAngle.symm t) := by
      rw [(hloop i).1]
      rfl
    have e₁ : (b.building.orbit i.succ).angleLoop =
        fun t => (a.building.orbit i.succ).loop (unitCircleToAngle.symm t) := by
      rw [(hloop i).2]
      rfl
    have hneg := b.building.asymptotic_neg i
    have hpos := b.building.asymptotic_pos i
    rw [e₀] at hneg H2
    rw [e₁] at hpos H2
    have hP := pieceChain_sub_mem a b Φ hΦ he τ hshift hmap hhol hhol' i _ _
      (continuous_orbit_loop (a.building.orbit i.castSucc))
      (continuous_orbit_loop (a.building.orbit i.succ)) hneg hpos D₀ D₁
    exact mem_of_cap_relations (FloerCap.boundaries M) H1 H2 h0 hP

include hΦ he hhol hhol' in
/-- All fields of an isomorphism of trajectories except the gluing. -/
theorem match_data_caps (H : ∀ q, Dom a q → Dom b (Φ q) → obs a q = obs b (Φ q)) :
    ∃ τ : Fin k → ℝ,
      (∀ i c, a.tree.pieceOf c = i →
        ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
          b.tree.cylinder i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x) =
            ((a.tree.cylinder i c x).1, (a.tree.cylinder i c x).2 + τ i)) ∧
      (∀ i s, a.line.line i s = b.line.line i (s + τ i)) ∧
      (∀ j, a.line.vertex j = b.line.vertex j) ∧
      (∀ i c, a.tree.pieceOf c = i →
        ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
          b.building.map i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x) =
            a.building.map i c x) ∧
      (∀ j, HEq (a.building.orbit j) (b.building.orbit j)) := by
  obtain ⟨τ, h1, h2, h3, h4⟩ := match_data a b Φ hΦ he H hhol
  exact ⟨τ, h1, h2, h3, h4,
    fun j => orbit_heq a b Φ hΦ he τ h1 h4 hhol hhol' h3 j⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff
end
