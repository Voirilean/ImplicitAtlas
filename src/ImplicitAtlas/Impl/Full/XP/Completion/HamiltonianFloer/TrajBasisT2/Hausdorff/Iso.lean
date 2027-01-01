import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff.Struct

/-! A homeomorphism of the normalizations of two trajectories which respects the gluing, fixes
the two ends, is holomorphic on every branch and preserves the observations is induced by branch
Möbius maps and translations of the flow parameters. -/

noncomputable section

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

open scoped Manifold ContDiff Topology Classical
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff

open ImplicitAtlas.Full ImplicitAtlas.Full.AN ImplicitAtlas.Full.HF ImplicitAtlas.Full.GW

/-! ### Holomorphy of the branch maps of an isomorphism of presented curves -/

section Holo

variable {ka kb : ℕ} {T : FloerCylinderTree ka} {T' : FloerCylinderTree kb}
  (P : FloerCurvePresentation T) (Q : FloerCurvePresentation T')
  (e : MarkedCurve.Iso P.marked Q.marked)

theorem contMDiff_domMap (c : T.Branch) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (domMap P Q e (c, x)).2) :=
  (Q.forwardHolomorphic (branchEquiv T T' (domMap P Q e) c)).comp_contMDiff
    (e.lift.contMDiff.comp (P.inverseHolomorphic c))
    (fun x => branchEquiv_spec T T' (domMap P Q e) (c, x))

theorem contMDiff_domMap_symm (d : T'.Branch) :
    ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun y => ((domMap P Q e).symm (d, y)).2) :=
  (P.forwardHolomorphic (branchEquiv T' T (domMap P Q e).symm d)).comp_contMDiff
    (e.lift.symm.contMDiff.comp (Q.inverseHolomorphic d))
    (fun y => branchEquiv_spec T' T (domMap P Q e).symm (d, y))

end Holo

/-! ### Scalings of the sphere -/

theorem contMDiffOn_toC :
    ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω RiemannSphere.toC RiemannSphere.chart0.source := by
  have h := contMDiffOn_chart (I := 𝓘(ℂ, ℂ)) (n := ω)
    (x := (OnePoint.some (0 : ℂ) : RiemannSphere))
  have hchart : chartAt ℂ (OnePoint.some (0 : ℂ) : RiemannSphere) = RiemannSphere.chart0 := by
    show (if (OnePoint.some (0 : ℂ) : RiemannSphere) = OnePoint.infty then RiemannSphere.chartInf
      else RiemannSphere.chart0) = _
    rw [if_neg (OnePoint.coe_ne_infty 0)]
  rw [hchart] at h
  exact h

/-- An injective holomorphic self-map of the sphere fixing `0` and `∞` is a scaling. -/
theorem sphere_linear (h : RiemannSphere → RiemannSphere)
    (hh : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h) (hinj : Function.Injective h)
    (h0 : h (OnePoint.some 0) = OnePoint.some 0) (hinf : h OnePoint.infty = OnePoint.infty) :
    ∃ a : ℂ, a ≠ 0 ∧ ∀ z : ℂ, h (OnePoint.some z) = OnePoint.some (a * z) := by
  have hfin : ∀ z : ℂ, h (OnePoint.some z) ≠ OnePoint.infty := fun z hz =>
    OnePoint.coe_ne_infty z (hinj (hz.trans hinf.symm))
  choose F hF using fun z => OnePoint.ne_infty_iff_exists.mp (hfin z)
  have hFt : F = fun z => RiemannSphere.toC (h (OnePoint.some z)) := by
    funext z
    rw [← hF z]
    rfl
  have hFd : Differentiable ℂ F := by
    have h1 := contMDiffOn_toC.comp_contMDiff (hh.comp contMDiff_some)
      (fun z => (RiemannSphere.mem_chart0_source _).2 (hfin z))
    rw [hFt]
    exact (contMDiff_iff_contDiff.mp h1).differentiable le_top
  have hFinj : Function.Injective F := by
    intro z w e
    exact OnePoint.coe_injective (hinj (by rw [← hF z, ← hF w, e]))
  have hF0 : F 0 = 0 := OnePoint.coe_injective ((hF 0).trans h0)
  have hFtop : Tendsto F (cocompact ℂ) (cocompact ℂ) := by
    rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    have h1 : Tendsto (fun z : ℂ => h (OnePoint.some z)) (cocompact ℂ) (𝓝 OnePoint.infty) := by
      have h2 := OnePoint.tendsto_coe_infty (X := ℂ)
      rw [coclosedCompact_eq_cocompact] at h2
      have h3 := (hh.continuous.tendsto OnePoint.infty).comp h2
      rwa [hinf] at h3
    have hU : (OnePoint.some '' K)ᶜ ∈ 𝓝 (OnePoint.infty : RiemannSphere) :=
      (OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩).mem_nhds
        (fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw)
    filter_upwards [h1 hU] with z hz
    intro hzK
    exact hz ⟨F z, hzK, hF z⟩
  obtain ⟨a, ha, hl⟩ := linear_of_injective F hFd hFinj hF0 hFtop
  exact ⟨a, ha, fun z => by rw [← hF z, hl]⟩

/-! ### Domains and linked points of a tree -/

section Tree

variable {k : ℕ} (T : FloerCylinderTree k)

theorem mem_main_domain (i : Fin k) (x : RiemannSphere) :
    x ∈ cylinderDomain T.main T.negEnd T.posEnd i (T.main i) ↔
      x ≠ T.negEnd i ∧ x ≠ T.posEnd i := by
  rw [cylinderDomain, if_pos rfl]
  simp [not_or]

theorem mem_bubble_domain (i : Fin k) (c : T.Branch) (hc : c ≠ T.main i) (x : RiemannSphere) :
    x ∈ cylinderDomain T.main T.negEnd T.posEnd i c := by
  rw [cylinderDomain, if_neg hc]
  trivial

theorem bubble_mem_domain (i : Fin k) (n : Fin T.nBubble) (s : Fin 2) :
    (T.bubbleNode n s).2 ∈ cylinderDomain T.main T.negEnd T.posEnd i (T.bubbleNode n s).1 := by
  by_cases h : (T.bubbleNode n s).1 = T.main i
  · rw [h, mem_main_domain]
    exact ⟨fun e => negPoint_ne_bubble T i n s (Prod.ext h.symm e.symm),
      fun e => posPoint_ne_bubble T i n s (Prod.ext h.symm e.symm)⟩
  · exact mem_bubble_domain T i _ h _

theorem cylinder_linked (i : Fin k) {x y : T.Preimage} (l : Linked T x y)
    (hx : T.pieceOf x.1 = i) (hy : T.pieceOf y.1 = i) :
    T.cylinder i x.1 x.2 = T.cylinder i y.1 y.2 := by
  rcases linked_cases T l with ⟨n, s, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩
  · have hn : T.pieceOf (T.bubbleNode n 0).1 = i := by
      fin_cases s
      · exact hx
      · exact hy
    have h := T.cylinder_node n
    rw [hn] at h
    fin_cases s
    · exact h
    · exact h.symm
  · exfalso
    have h1 : T.pieceOf (T.main a) = i := hx
    have h2 : T.pieceOf (T.main ⟨a.val + 1, ha⟩) = i := hy
    rw [T.main_piece] at h1 h2
    have h3 : a.val = a.val + 1 := congrArg (fun a : Fin k => a.val) (h1.trans h2.symm)
    omega
  · exfalso
    have h1 : T.pieceOf (T.main ⟨a.val + 1, ha⟩) = i := hx
    have h2 : T.pieceOf (T.main a) = i := hy
    rw [T.main_piece] at h1 h2
    have h3 : a.val + 1 = a.val := congrArg (fun a : Fin k => a.val) (h1.trans h2.symm)
    omega

end Tree

/-! ### Simplex vertices -/

theorem floerVertex_injective (n : ℕ) :
    Function.Injective (FloerSimplex.vertex : Fin (n + 1) → FloerSimplex n) := by
  have key : ∀ i i' : Fin (n + 1), i.val < i'.val →
      FloerSimplex.vertex i ≠ FloerSimplex.vertex i' := by
    intro i i' hlt h
    have hi := i'.isLt
    have hj : n - i'.val < n := by omega
    have h1 : (FloerSimplex.vertex i).val ⟨n - i'.val, hj⟩ = 0 :=
      if_neg (show ¬ n ≤ n - i'.val + i.val by omega)
    have h2 : (FloerSimplex.vertex i').val ⟨n - i'.val, hj⟩ = 1 :=
      if_pos (show n ≤ n - i'.val + i'.val by omega)
    rw [h, h2] at h1
    exact one_ne_zero h1
  intro i i' h
  rcases lt_trichotomy i.val i'.val with hlt | he | hlt
  · exact absurd h (key i i' hlt)
  · exact Fin.ext he
  · exact absurd h.symm (key i' i hlt)

/-! ### The match data -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M] {symp : SymplecticStructure I M}
  {n k : ℕ} {σ : FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
  (a b : FloerTrajectory σ γm γp k) (Φ : a.tree.Preimage ≃ₜ b.tree.Preimage)

theorem apply_eq (q : a.tree.Preimage) :
    Φ q = (branchEquiv a.tree b.tree Φ q.1, (Φ q).2) :=
  Prod.ext (branchEquiv_spec a.tree b.tree Φ q) rfl

/-- The map of the sphere induced on the branch `c`. -/
def mobOf (c : a.tree.Branch) : RiemannSphere ≃ RiemannSphere where
  toFun x := (Φ (c, x)).2
  invFun y := (Φ.symm (branchEquiv a.tree b.tree Φ c, y)).2
  left_inv x := by
    have h : (branchEquiv a.tree b.tree Φ c, (Φ (c, x)).2) = Φ (c, x) :=
      (apply_eq a b Φ (c, x)).symm
    show (Φ.symm (branchEquiv a.tree b.tree Φ c, (Φ (c, x)).2)).2 = x
    rw [h, Φ.symm_apply_apply]
  right_inv y := by
    have h1 : (Φ.symm (branchEquiv a.tree b.tree Φ c, y)).1 = c := by
      rw [branchEquiv_spec b.tree a.tree Φ.symm]
      exact (branchEquiv a.tree b.tree Φ).symm_apply_apply c
    have h : (c, (Φ.symm (branchEquiv a.tree b.tree Φ c, y)).2) =
        Φ.symm (branchEquiv a.tree b.tree Φ c, y) := Prod.ext h1.symm rfl
    show (Φ (c, (Φ.symm (branchEquiv a.tree b.tree Φ c, y)).2)).2 = y
    rw [h, Φ.apply_symm_apply]

theorem apply_mob (c : a.tree.Branch) (x : RiemannSphere) :
    Φ (c, x) = (branchEquiv a.tree b.tree Φ c, mobOf a b Φ c x) :=
  apply_eq a b Φ (c, x)

variable (hΦ : Respects a.tree b.tree Φ) (he : EndsFixed a.tree b.tree Φ)
  (H : ∀ q, Dom a q → Dom b (Φ q) → obs a q = obs b (Φ q))
  (hhol : ∀ c, ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun x => (Φ (c, x)).2))

include hΦ he H in
theorem obs_branch (c : a.tree.Branch) (x : RiemannSphere) (i : Fin k)
    (hi : a.tree.pieceOf c = i)
    (hx : x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c) :
    a.building.map i c x =
        b.building.map i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x) ∧
      (a.tree.cylinder i c x).1 =
        (b.tree.cylinder i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x)).1 ∧
      a.line.line i (a.tree.cylinder i c x).2 =
        b.line.line i
          (b.tree.cylinder i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x)).2 := by
  have hd : Dom a (c, x) := by
    show x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd (a.tree.pieceOf c) c
    rw [hi]
    exact hx
  have hd' : Dom b (Φ (c, x)) := (mem_domain_map a.tree b.tree Φ hΦ he (c, x)).2 hd
  have h := H _ hd hd'
  have hp : b.tree.pieceOf (branchEquiv a.tree b.tree Φ c) = i :=
    (pieceOf_branch a.tree b.tree Φ hΦ he c).trans hi
  rw [apply_mob a b Φ c x] at h
  have h' : (a.building.map (a.tree.pieceOf c) c x, (a.tree.cylinder (a.tree.pieceOf c) c x).1,
        a.line.line (a.tree.pieceOf c) (a.tree.cylinder (a.tree.pieceOf c) c x).2) =
      (b.building.map (b.tree.pieceOf (branchEquiv a.tree b.tree Φ c))
          (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x),
        (b.tree.cylinder (b.tree.pieceOf (branchEquiv a.tree b.tree Φ c))
          (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x)).1,
        b.line.line (b.tree.pieceOf (branchEquiv a.tree b.tree Φ c))
          (b.tree.cylinder (b.tree.pieceOf (branchEquiv a.tree b.tree Φ c))
            (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x)).2) := h
  rw [hi, hp] at h'
  simp only [Prod.mk.injEq] at h'
  exact h'

include hΦ he H hhol in
/-- On the main branches the two cylinder coordinates differ by a translation of `s`. -/
theorem main_shift (i : Fin k) : ∃ τ : ℝ, ∀ x, x ≠ a.tree.negEnd i → x ≠ a.tree.posEnd i →
    b.tree.cylinder i (b.tree.main i) (mobOf a b Φ (a.tree.main i) x) =
      ((a.tree.cylinder i (a.tree.main i) x).1,
        (a.tree.cylinder i (a.tree.main i) x).2 + τ) := by
  obtain ⟨ψa, han, hap, hax⟩ := exists_main_normal a.tree i
  obtain ⟨ψb, hbn, hbp, hbx⟩ := exists_main_normal b.tree i
  have hneg : mobOf a b Φ (a.tree.main i) (a.tree.negEnd i) = b.tree.negEnd i :=
    congrArg Prod.snd (map_negPoint a.tree b.tree Φ hΦ he i)
  have hpos : mobOf a b Φ (a.tree.main i) (a.tree.posEnd i) = b.tree.posEnd i :=
    congrArg Prod.snd (map_posPoint a.tree b.tree Φ hΦ he i)
  have hsa : ψa.symm (OnePoint.some 0) = a.tree.negEnd i := by rw [← han, ψa.symm_apply_apply]
  have hsi : ψa.symm OnePoint.infty = a.tree.posEnd i := by rw [← hap, ψa.symm_apply_apply]
  have hmc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (mobOf a b Φ (a.tree.main i)) := hhol _
  obtain ⟨α, hα, hl⟩ := sphere_linear
    (fun z => ψb (mobOf a b Φ (a.tree.main i) (ψa.symm z)))
    (ψb.contMDiff.comp (hmc.comp ψa.symm.contMDiff))
    (ψb.toEquiv.injective.comp ((mobOf a b Φ (a.tree.main i)).injective.comp
      ψa.symm.toEquiv.injective))
    (by
      show ψb (mobOf a b Φ (a.tree.main i) (ψa.symm (OnePoint.some 0))) = _
      rw [hsa, hneg, hbn])
    (by
      show ψb (mobOf a b Φ (a.tree.main i) (ψa.symm OnePoint.infty)) = _
      rw [hsi, hpos, hbp])
  have hends : ∀ x, x ≠ a.tree.negEnd i → x ≠ a.tree.posEnd i →
      mobOf a b Φ (a.tree.main i) x ≠ b.tree.negEnd i ∧
        mobOf a b Φ (a.tree.main i) x ≠ b.tree.posEnd i := fun x hn hp =>
    ⟨fun h => hn ((mobOf a b Φ (a.tree.main i)).injective (h.trans hneg.symm)),
      fun h => hp ((mobOf a b Φ (a.tree.main i)).injective (h.trans hpos.symm))⟩
  have hcoord : ∀ x, x ≠ a.tree.negEnd i → x ≠ a.tree.posEnd i →
      (b.tree.cylinder i (b.tree.main i) (mobOf a b Φ (a.tree.main i) x)).coord =
        α * (a.tree.cylinder i (a.tree.main i) x).coord := by
    intro x hn hp
    have h1 : ψb (mobOf a b Φ (a.tree.main i)
          (ψa.symm (OnePoint.some (a.tree.cylinder i (a.tree.main i) x).coord))) =
        OnePoint.some (α * (a.tree.cylinder i (a.tree.main i) x).coord) := hl _
    have h2 : ψa.symm (OnePoint.some (a.tree.cylinder i (a.tree.main i) x).coord) = x := by
      rw [← hax x hn hp, ψa.symm_apply_apply]
    rw [h2, hbx _ (hends x hn hp).1 (hends x hn hp).2] at h1
    exact OnePoint.coe_injective h1
  obtain ⟨p0, hp0⟩ := Cylinder.exists_coord_eq hα
  have heq : ∀ x, x ≠ a.tree.negEnd i → x ≠ a.tree.posEnd i →
      b.tree.cylinder i (b.tree.main i) (mobOf a b Φ (a.tree.main i) x) =
        ((a.tree.cylinder i (a.tree.main i) x).1 + p0.1,
          (a.tree.cylinder i (a.tree.main i) x).2 + p0.2) := by
    intro x hn hp
    apply Cylinder.coord_injective
    rw [coord_translate (a.tree.cylinder i (a.tree.main i) x), hcoord x hn hp, ← hp0]
    rfl
  have hθ : p0.1 = 0 := by
    obtain ⟨⟨x, hx⟩, -⟩ := (a.tree.cylinder_main_bijective i).surjective 0
    have h := (obs_branch a b Φ hΦ he H (a.tree.main i) x i (a.tree.main_piece i)
      ((mem_main_domain a.tree i x).2 hx)).2.1
    rw [branch_main a.tree b.tree Φ hΦ he, heq x hx.1 hx.2] at h
    exact self_eq_add_right.mp h
  refine ⟨p0.2, fun x hn hp => ?_⟩
  rw [heq x hn hp, hθ, add_zero]

include hΦ he in
/-- The translation propagates from the main branch over the bubbles of the piece. -/
theorem cylinder_shift (i : Fin k) (τ : ℝ)
    (hτ : ∀ x, x ≠ a.tree.negEnd i → x ≠ a.tree.posEnd i →
      b.tree.cylinder i (b.tree.main i) (mobOf a b Φ (a.tree.main i) x) =
        ((a.tree.cylinder i (a.tree.main i) x).1,
          (a.tree.cylinder i (a.tree.main i) x).2 + τ))
    (c : a.tree.Branch) (hc : a.tree.pieceOf c = i) :
    ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
      b.tree.cylinder i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x) =
        ((a.tree.cylinder i c x).1, (a.tree.cylinder i c x).2 + τ) := by
  have hmain := branch_main a.tree b.tree Φ hΦ he i
  let P : a.tree.Branch → Prop := fun v =>
    ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i v,
      b.tree.cylinder i (branchEquiv a.tree b.tree Φ v) (mobOf a b Φ v x) =
        ((a.tree.cylinder i v x).1, (a.tree.cylinder i v x).2 + τ)
  have hmainP : P (a.tree.main i) := by
    intro x hx
    rw [mem_main_domain] at hx
    rw [hmain]
    exact hτ x hx.1 hx.2
  have step : ∀ v w, a.tree.pieceOf v = i → a.tree.pieceOf w = i →
      (nodeAdjacency a.tree.bubbleNode).Adj v w → P v → P w := by
    intro v w hv hw hvw ih
    by_cases hwm : w = a.tree.main i
    · rw [hwm]
      exact hmainP
    have hnode : ∃ (m : Fin a.tree.nBubble) (s t : Fin 2),
        (a.tree.bubbleNode m s).1 = v ∧ (a.tree.bubbleNode m t).1 = w ∧
          Linked a.tree (a.tree.bubbleNode m s) (a.tree.bubbleNode m t) := by
      unfold nodeAdjacency at hvw
      rw [SimpleGraph.fromRel_adj] at hvw
      rcases hvw.2 with ⟨m, h0, h1⟩ | ⟨m, h0, h1⟩
      · exact ⟨m, 0, 1, h0, h1, Or.inl (Or.inl ⟨m, rfl, rfl⟩)⟩
      · exact ⟨m, 1, 0, h1, h0, Or.inr (Or.inl ⟨m, rfl, rfl⟩)⟩
    obtain ⟨m, s, t, hxv, hyw, hl⟩ := hnode
    have hxd := bubble_mem_domain a.tree i m s
    rw [hxv] at hxd
    have hx1 := ih _ hxd
    have ha := cylinder_linked a.tree i hl (by rw [hxv]; exact hv) (by rw [hyw]; exact hw)
    have hl' := (linked_map_iff a.tree b.tree Φ hΦ _ _).1 hl
    rw [apply_mob a b Φ (a.tree.bubbleNode m s).1 (a.tree.bubbleNode m s).2,
      apply_mob a b Φ (a.tree.bubbleNode m t).1 (a.tree.bubbleNode m t).2] at hl'
    have hb := cylinder_linked b.tree i hl'
      (show b.tree.pieceOf (branchEquiv a.tree b.tree Φ (a.tree.bubbleNode m s).1) = i by
        rw [pieceOf_branch a.tree b.tree Φ hΦ he, hxv]; exact hv)
      (show b.tree.pieceOf (branchEquiv a.tree b.tree Φ (a.tree.bubbleNode m t).1) = i by
        rw [pieceOf_branch a.tree b.tree Φ hΦ he, hyw]; exact hw)
    change b.tree.cylinder i (branchEquiv a.tree b.tree Φ (a.tree.bubbleNode m s).1)
        (mobOf a b Φ (a.tree.bubbleNode m s).1 (a.tree.bubbleNode m s).2) =
      b.tree.cylinder i (branchEquiv a.tree b.tree Φ (a.tree.bubbleNode m t).1)
        (mobOf a b Φ (a.tree.bubbleNode m t).1 (a.tree.bubbleNode m t).2) at hb
    rw [hxv, hyw] at hb
    rw [hxv, hyw] at ha
    rw [hb, ha] at hx1
    obtain ⟨p, hp⟩ := cylinder_bubble_const a.tree i w hw hwm
    have hbw : branchEquiv a.tree b.tree Φ w ≠ b.tree.main i := fun h =>
      hwm ((branchEquiv a.tree b.tree Φ).injective (h.trans hmain.symm))
    obtain ⟨q, hq⟩ := cylinder_bubble_const b.tree i (branchEquiv a.tree b.tree Φ w)
      (by rw [pieceOf_branch a.tree b.tree Φ hΦ he]; exact hw) hbw
    rw [hq, hp] at hx1
    intro z _
    rw [hp z, hq]
    exact hx1
  have key : ∀ u v : {d | a.tree.pieceOf d = i},
      Relation.ReflTransGen ((nodeAdjacency a.tree.bubbleNode).induce _).Adj u v →
      P u.1 → P v.1 := by
    intro u v h hu
    induction h with
    | refl => exact hu
    | @tail v w _ hvw ih => exact step v.1 w.1 v.2 w.2 hvw ih
  have h := (a.tree.piece_connected i).preconnected
    ⟨a.tree.main i, a.tree.main_piece i⟩ ⟨c, hc⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  exact key _ _ h hmainP

include hΦ he H in
theorem line_shift (i : Fin k) (τ : ℝ)
    (hτ : ∀ x, x ≠ a.tree.negEnd i → x ≠ a.tree.posEnd i →
      b.tree.cylinder i (b.tree.main i) (mobOf a b Φ (a.tree.main i) x) =
        ((a.tree.cylinder i (a.tree.main i) x).1,
          (a.tree.cylinder i (a.tree.main i) x).2 + τ))
    (s : ℝ) : a.line.line i s = b.line.line i (s + τ) := by
  obtain ⟨⟨x, hx⟩, e⟩ :=
    (a.tree.cylinder_main_bijective i).surjective ((0, s) : Cylinder)
  have h := (obs_branch a b Φ hΦ he H (a.tree.main i) x i (a.tree.main_piece i)
    ((mem_main_domain a.tree i x).2 hx)).2.2
  rw [branch_main a.tree b.tree Φ hΦ he, hτ x hx.1 hx.2] at h
  have e' : a.tree.cylinder i (a.tree.main i) x = (0, s) := e
  rw [e'] at h
  exact h

theorem vertex_eq (τ : Fin k → ℝ) (hl : ∀ i s, a.line.line i s = b.line.line i (s + τ i))
    (j : Fin (k + 1)) : a.line.vertex j = b.line.vertex j := by
  -- Uniqueness of limits in the simplex, proved coordinate by coordinate.
  -- The separation of `ℝ` is given explicitly: instance search for it runs out of time here.
  haveI : T2Space ℝ := by
    refine ⟨fun x y hxy => ?_⟩
    have hd : 0 < |x - y| / 2 := half_pos (abs_pos.2 (sub_ne_zero.2 hxy))
    exact ⟨Metric.ball x (|x - y| / 2), Metric.ball y (|x - y| / 2), Metric.isOpen_ball,
      Metric.isOpen_ball, Metric.mem_ball_self hd, Metric.mem_ball_self hd,
      Metric.ball_disjoint_ball (by rw [Real.dist_eq]; linarith)⟩
  have uniq : ∀ (l : Filter ℝ), l.NeBot → ∀ (f : ℝ → FloerSimplex n) (p q : FloerSimplex n),
      Tendsto f l (𝓝 p) → Tendsto f l (𝓝 q) → p = q := by
    intro l _ f p q hp hq
    apply Subtype.val_injective
    funext r
    have cont : Continuous (fun y : FloerSimplex n => y.val r) :=
      (continuous_apply r).comp continuous_subtype_val
    exact tendsto_nhds_unique ((cont.tendsto p).comp hp) ((cont.tendsto q).comp hq)
  have left : ∀ i : Fin k, a.line.vertex i.castSucc = b.line.vertex i.castSucc := by
    intro i
    apply floerVertex_injective n
    refine uniq atBot inferInstance (a.line.line i) _ _ (a.line.leftLimit i) ?_
    have h := (b.line.leftLimit i).comp
      (tendsto_atBot_add_const_right atBot (τ i) tendsto_id)
    exact h.congr fun s => (hl i s).symm
  have right : ∀ i : Fin k, a.line.vertex i.succ = b.line.vertex i.succ := by
    intro i
    apply floerVertex_injective n
    refine uniq atTop inferInstance (a.line.line i) _ _ (a.line.rightLimit i) ?_
    have h := (b.line.rightLimit i).comp
      (tendsto_atTop_add_const_right atTop (τ i) tendsto_id)
    exact h.congr fun s => (hl i s).symm
  by_cases h : j.val < k
  · exact left ⟨j.val, h⟩
  · have hk := a.tree.one_le
    have hj := j.isLt
    have e : j = (⟨k - 1, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
    rw [e]
    exact right _

include hΦ he H hhol in
/-- All fields of an isomorphism of trajectories except the gluing and the capped orbits. -/
theorem match_data : ∃ τ : Fin k → ℝ,
    (∀ i c, a.tree.pieceOf c = i →
      ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
        b.tree.cylinder i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x) =
          ((a.tree.cylinder i c x).1, (a.tree.cylinder i c x).2 + τ i)) ∧
    (∀ i s, a.line.line i s = b.line.line i (s + τ i)) ∧
    (∀ j, a.line.vertex j = b.line.vertex j) ∧
    (∀ i c, a.tree.pieceOf c = i →
      ∀ x ∈ cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd i c,
        b.building.map i (branchEquiv a.tree b.tree Φ c) (mobOf a b Φ c x) =
          a.building.map i c x) := by
  choose τ hτ using fun i => main_shift a b Φ hΦ he H hhol i
  refine ⟨τ, fun i c hc => cylinder_shift a b Φ hΦ he i (τ i) (hτ i) c hc,
    fun i => line_shift a b Φ hΦ he H i (τ i) (hτ i), ?_, fun i c hc x hx =>
      (obs_branch a b Φ hΦ he H c x i hc hx).1.symm⟩
  exact vertex_eq a b τ fun i => line_shift a b Φ hΦ he H i (τ i) (hτ i)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajBasisT2.Hausdorff
end
