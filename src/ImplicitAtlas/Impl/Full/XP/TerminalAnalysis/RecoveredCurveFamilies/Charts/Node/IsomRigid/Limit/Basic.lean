import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.NodeTools.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.ThickCover.Basic
import ImplicitAtlas.Impl.Full.DM.Deformation.SchifferFamily.Openness.Neck.Montel

/-!
# Near-identity isomorphisms of nodal fibres produce a holomorphic lift

Deligne–Mumford 1969, Theorem (1.11), the unramified part, for nodal fibres.  Suppose that
arbitrarily close to `b` there are two fibres with an isomorphism which is close to the identity
but is not the identity.  On the outer part of the central fibre the isomorphisms are holomorphic
maps of discs; on the necks `x y = τ` they are controlled multiplicatively by their size on the
outer part.  Dividing `h - id` and the difference of the base points by their size and passing to a
limit (Montel) gives a base vector `v` and a holomorphic lift `ξ` of `v` along the central fibre,
tangent to the marks, with `(v, ξ) ≠ 0`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.Basic

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.DM.Impl.Deformation.SchifferNeck (neckAnnulus montel_annuli)

variable {g n : ℕ}

/-! ## Montel for finitely many sequences -/

theorem montel_disc (u : ℕ → ℂ → ℂ) (hu : ∀ k, DifferentiableOn ℂ (u k) (ball 0 2))
    (hb : ∀ k, ∀ x ∈ ball (0 : ℂ) 2, ‖u k x‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ℂ → ℂ, DifferentiableOn ℂ A (ball 0 2) ∧
      TendstoUniformlyOn (fun k => u (φ k)) A atTop (closedBall 0 (7/4)) := by
  have hann : neckAnnulus 2 0 ⊆ ball (0 : ℂ) 2 := fun x hx => mem_ball_zero_iff.2 hx.2
  obtain ⟨φ, hφ, A, hA, hlim⟩ := montel_annuli 2 1 (by norm_num) (fun _ => 0)
    tendsto_const_nhds u (fun k => (hu k).mono hann) (fun k x hx => hb k x (hann hx))
  refine ⟨φ, hφ, A, hA, ?_⟩
  have h74 : (7/4 : ℝ) ≠ 0 := by norm_num
  have hs : sphere (0 : ℂ) (7/4) ⊆ ball 0 2 \ {0} := by
    intro x hx
    have hx' : ‖x‖ = 7/4 := mem_sphere_zero_iff_norm.1 hx
    refine ⟨mem_ball_zero_iff.2 (by rw [hx']; norm_num), ?_⟩
    rw [mem_singleton_iff]
    intro h
    rw [h, norm_zero] at hx'
    exact h74 hx'.symm
  have hsu : TendstoUniformlyOn (fun k => u (φ k)) A atTop (sphere (0 : ℂ) (7/4)) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere _ _)).1
      (hlim.mono hs)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(Metric.tendstoUniformlyOn_iff.1 hsu) (ε / 2) (half_pos hε)] with k hk x hx
  have hsub : closedBall (0 : ℂ) (7/4) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hd : DiffContOnCl ℂ (fun z => A z - u (φ k) z) (ball (0 : ℂ) (7/4)) :=
    (hA.sub (hu (φ k))).diffContOnCl_ball hsub
  have hfr : ∀ z ∈ frontier (ball (0 : ℂ) (7/4)), ‖A z - u (φ k) z‖ ≤ ε / 2 := by
    intro z hz
    rw [frontier_ball (0 : ℂ) h74] at hz
    rw [← dist_eq_norm]
    exact (hk z hz).le
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd hfr
    (z := x) (by rw [closure_ball (0 : ℂ) h74]; exact hx)
  rw [dist_eq_norm]
  exact h.trans_lt (half_lt_self hε)

theorem montel_finite {ι : Type*} [Finite ι] (u : ℕ → ι → ℂ → ℂ)
    (hu : ∀ k i, DifferentiableOn ℂ (u k i) (ball 0 2))
    (hb : ∀ k i, ∀ x ∈ ball (0 : ℂ) 2, ‖u k i x‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ι → ℂ → ℂ, ∀ i, DifferentiableOn ℂ (A i) (ball 0 2) ∧
      TendstoUniformlyOn (fun k => u (φ k) i) (A i) atTop (closedBall 0 (7/4)) := by
  classical
  haveI := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ι → ℂ → ℂ, ∀ i ∈ s,
      DifferentiableOn ℂ (A i) (ball 0 2) ∧
        TendstoUniformlyOn (fun k => u (φ k) i) (A i) atTop (closedBall 0 (7/4)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ _ => 0, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨φ, hφ, A, hA⟩ := ih
      obtain ⟨ψ, hψ, B, hB, hlim⟩ := montel_disc (fun k => u (φ k) j) (fun k => hu _ _)
        (fun k => hb _ _)
      refine ⟨φ ∘ ψ, hφ.comp hψ, Function.update A j B, fun i hi => ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_same]
        exact ⟨hB, hlim⟩
      · rw [Function.update_noteq hij]
        have h := hA i ((Finset.mem_insert.1 hi).resolve_left hij)
        exact ⟨h.1, fun U hU => hψ.tendsto_atTop.eventually (h.2 U hU)⟩
  obtain ⟨φ, hφ, A, hA⟩ := key Finset.univ
  exact ⟨φ, hφ, A, fun i => hA i (Finset.mem_univ i)⟩

/-- Subsequences of a locally uniformly convergent sequence. -/
theorem tendstoLocallyUniformlyOn_subseq {u : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {s : Set ℂ}
    (h : TendstoLocallyUniformlyOn u A atTop s) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    TendstoLocallyUniformlyOn (fun k => u (ψ k)) A atTop s := by
  intro U hU x hx
  obtain ⟨V, hV, hev⟩ := h U hU x hx
  exact ⟨V, hV, hψ.eventually hev⟩

theorem montel_annuli_finite {ι : Type*} [Finite ι] (r M : ℝ) (hr : 0 < r) (t : ℕ → ι → ℂ)
    (ht : ∀ i, Tendsto (fun k => t k i) atTop (𝓝 0)) (u : ℕ → ι → ℂ → ℂ)
    (hu : ∀ k i, DifferentiableOn ℂ (u k i) (neckAnnulus r (t k i)))
    (hb : ∀ k i, ∀ x ∈ neckAnnulus r (t k i), ‖u k i x‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ι → ℂ → ℂ, ∀ i, DifferentiableOn ℂ (A i) (ball 0 r) ∧
      TendstoLocallyUniformlyOn (fun k => u (φ k) i) (A i) atTop (ball 0 r \ {0}) := by
  classical
  haveI := Fintype.ofFinite ι
  have key : ∀ s : Finset ι, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ A : ι → ℂ → ℂ, ∀ i ∈ s,
      DifferentiableOn ℂ (A i) (ball 0 r) ∧
        TendstoLocallyUniformlyOn (fun k => u (φ k) i) (A i) atTop (ball 0 r \ {0}) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun _ _ => 0, by simp⟩
    | @insert j s hj ih =>
      obtain ⟨φ, hφ, A, hA⟩ := ih
      obtain ⟨ψ, hψ, B, hB, hlim⟩ := montel_annuli r M hr (fun k => t (φ k) j)
        ((ht j).comp hφ.tendsto_atTop) (fun k => u (φ k) j) (fun k => hu _ _) (fun k => hb _ _)
      refine ⟨φ ∘ ψ, hφ.comp hψ, Function.update A j B, fun i hi => ?_⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [Function.update_same]
        exact ⟨hB, hlim⟩
      · rw [Function.update_noteq hij]
        have h := hA i ((Finset.mem_insert.1 hi).resolve_left hij)
        exact ⟨h.1, tendstoLocallyUniformlyOn_subseq h.2 hψ.tendsto_atTop⟩
  obtain ⟨φ, hφ, A, hA⟩ := key Finset.univ
  exact ⟨φ, hφ, A, fun i => hA i (Finset.mem_univ i)⟩

/-! ## Difference quotients -/

theorem tendsto_quotient {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F} {L : E →L[ℂ] F} {x0 : E}
    (hf : HasStrictFDerivAt f L x0) {x y : ℕ → E} {t : ℕ → ℝ} {X : E} (ht : ∀ᶠ k in atTop, 0 < t k)
    (hx : Tendsto x atTop (𝓝 x0)) (hy : Tendsto y atTop (𝓝 x0))
    (hX : Tendsto (fun k => (t k)⁻¹ • (y k - x k)) atTop (𝓝 X)) :
    Tendsto (fun k => (t k)⁻¹ • (f (y k) - f (x k))) atTop (𝓝 (L X)) := by
  have hO : (fun k => y k - x k) =O[atTop] t := by
    refine Asymptotics.IsBigO.of_bound (‖X‖ + 1) ?_
    filter_upwards [hX.norm.eventually_le_const (lt_add_one ‖X‖), ht] with k hk htk
    rw [norm_smul, norm_inv, Real.norm_of_nonneg htk.le, inv_mul_le_iff₀ htk] at hk
    rw [Real.norm_of_nonneg htk.le, mul_comm]
    exact hk
  have ho : (fun k => f (y k) - f (x k) - L (y k - x k)) =o[atTop] t :=
    (hf.isLittleO.comp_tendsto (hy.prod_mk_nhds hx)).trans_isBigO hO
  have h0 : Tendsto (fun k => (t k)⁻¹ • (f (y k) - f (x k) - L (y k - x k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ho.norm_left.tendsto_div_nhds_zero
    filter_upwards [ht] with k htk
    rw [norm_smul, norm_inv, Real.norm_of_nonneg htk.le, inv_mul_eq_div]
  have h1 := h0.add ((L.continuous.tendsto X).comp hX)
  rw [zero_add] at h1
  refine h1.congr fun k => ?_
  simp only [Function.comp_apply, L.map_smul_of_tower, ← smul_add, sub_add_cancel]

/-- The points `y k = x k + t k • X k` converge to the limit of `x k` when `t k → 0`. -/
theorem tendsto_of_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℕ → E} {t : ℕ → ℝ} {x0 X : E} (ht : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (hx : Tendsto x atTop (𝓝 x0)) (hX : Tendsto (fun k => (t k)⁻¹ • (y k - x k)) atTop (𝓝 X)) :
    Tendsto y atTop (𝓝 x0) := by
  have h1 := hx.add (ht0.smul hX)
  rw [zero_smul, add_zero] at h1
  refine h1.congr fun k => ?_
  rw [smul_inv_smul₀ (ht k).ne', add_sub_cancel]

/-- Limit of the difference quotient along a branch of a neck. -/
theorem tendsto_branch {r K : ℝ} {u : ℕ → ℂ → ℂ} {A : ℂ → ℂ}
    (hu : TendstoLocallyUniformlyOn u A atTop (ball 0 r \ {0}))
    (hA : ContinuousOn A (ball 0 r)) (hA0 : A 0 = 0)
    {x : ℕ → ℂ} {xs : ℂ} (hx : Tendsto x atTop (𝓝 xs)) (hxs : ‖xs‖ < r) {d : ℕ → ℂ}
    (hb : ∀ᶠ k in atTop, ‖d k‖ ≤ K * ‖x k‖) (he : ∀ᶠ k in atTop, x k ≠ 0 → d k = u k (x k)) :
    Tendsto d atTop (𝓝 (A xs)) := by
  by_cases h0 : xs = 0
  · rw [h0, hA0]
    rw [h0] at hx
    refine squeeze_zero_norm' hb ?_
    have h := hx.norm.const_mul K
    rwa [norm_zero, mul_zero] at h
  · have hmem : xs ∈ ball (0 : ℂ) r \ {0} := ⟨mem_ball_zero_iff.2 hxs, h0⟩
    have hev : ∀ᶠ k in atTop, x k ∈ ball (0 : ℂ) r \ {0} :=
      hx.eventually ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hmem)
    have h1 := hu.tendsto_comp ((hA.continuousAt
      (isOpen_ball.mem_nhds hmem.1)).continuousWithinAt) hmem
      (tendsto_nhdsWithin_iff.2 ⟨hx, hev⟩)
    refine h1.congr' ?_
    filter_upwards [he, hev] with k hk hk'
    exact (hk hk'.2).symm

/-- The derivative of the node map `(x, y, w) ↦ (x y, w)`. -/
theorem hasStrictFDerivAt_nodeMap {m : ℕ} (u : ℂ × ℂ × (Fin m → ℂ)) :
    ∃ DM : (ℂ × ℂ × (Fin m → ℂ)) →L[ℂ] (ℂ × (Fin m → ℂ)),
      HasStrictFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => (w.1 * w.2.1, w.2.2)) DM u ∧
      ∀ w, DM w = (u.1 * w.2.1 + u.2.1 * w.1, w.2.2) := by
  have h1 : HasStrictFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.1)
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))) u :=
    (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin m → ℂ))).hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.2.1)
      ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))) u :=
    ((ContinuousLinearMap.fst ℂ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).hasStrictFDerivAt
  have h3 : HasStrictFDerivAt (fun w : ℂ × ℂ × (Fin m → ℂ) => w.2.2)
      ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
        (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))) u :=
    ((ContinuousLinearMap.snd ℂ ℂ (Fin m → ℂ)).comp
      (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin m → ℂ)))).hasStrictFDerivAt
  exact ⟨_, (h1.mul h2).prod h3, fun w => rfl⟩

/-! ## The central fibre -/

/-- The nodes of a fibre are finite. -/
theorem finite_nodes (hg : stableRange g n) (F : CurveFamilyData g n) (b : F.B) :
    {p : F.T | F.F.proj p = b ∧
      p ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)}.Finite := by
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  set S : Set F.T := {p : F.T | F.F.proj p = b ∧
    p ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)} with hSdef
  have hS : IsCompact S :=
    (F.proper {b} isCompact_singleton).inter_right F.geom.open_smooth.isClosed_compl
  have h : ∀ p : S, ∃ N : NodeChart F, p.1 ∈ N.a.source ∧ ∀ z ∈ S, z ∈ N.a.source → z = p.1 := by
    rintro ⟨p, hpb, hp⟩
    obtain ⟨N, hN, h0⟩ := exists_nodeChart hg F p hp
    refine ⟨N, hN, fun z hz hzs => N.a.injOn hzs hN ?_⟩
    have h1 := N.smooth_iff hzs
    have h2 := hz.2
    rw [h1, not_not] at h2
    have hβ : N.β b = 0 := by
      rw [← hpb, N.eq p hN, h0]
      exact Prod.ext (mul_zero _) rfl
    have h3 := N.eq z hzs
    rw [hz.1, hβ] at h3
    rw [h0]
    exact Prod.ext h2.1 (Prod.ext h2.2 (congrArg Prod.snd h3).symm)
  choose N hN hu using h
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun p : S => (N p).a.source)
    (fun p => (N p).a.open_source) (fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, hN _⟩)
  refine (t.finite_toSet.image Subtype.val).subset fun z hz => ?_
  obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.1 (ht hz)
  exact ⟨p, hp, (hu p z hz hzp).symm⟩

/-- Fibres close to `b` lie in any neighbourhood of the fibre over `b`. -/
theorem fibre_tube (F : CurveFamilyData g n) (b : F.B) (G : Set F.T) (hG : IsOpen G)
    (h : ∀ z, F.F.proj z = b → z ∈ G) :
    ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧ ∀ z, F.F.proj z ∈ V → z ∈ G := by
  haveI := F.geom.base_hausdorff
  haveI : LocallyCompactSpace F.B := ChartedSpace.locallyCompactSpace (BaseModel g n) F.B
  obtain ⟨Kb, hKb, hbKb⟩ := exists_compact_mem_nhds b
  have hC : IsCompact (F.F.proj ⁻¹' Kb \ G) := (F.proper Kb hKb).diff hG
  have hI : IsClosed (F.F.proj '' (F.F.proj ⁻¹' Kb \ G)) :=
    (hC.image F.F.proj_continuous).isClosed
  refine ⟨interior Kb ∩ (F.F.proj '' (F.F.proj ⁻¹' Kb \ G))ᶜ, isOpen_interior.inter hI.isOpen_compl,
    ⟨mem_interior_iff_mem_nhds.2 hbKb, ?_⟩, ?_⟩
  · rintro ⟨z, hz, hzb⟩
    exact hz.2 (h z hzb)
  · intro z hz
    by_contra hzG
    exact hz.2 ⟨z, ⟨show F.F.proj z ∈ Kb from interior_subset hz.1, hzG⟩, rfl⟩

/-- A uniform bound in a node chart from bounds in the outer product charts. -/
theorem collar_bound (F : CurveFamilyData g n) (b : F.B) {m : ℕ}
    (chart : Fin m → PartialHomeomorph F.T (BaseModel g n × ℂ))
    (hh : ∀ i, ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (chart i)
      (chart i).source)
    (hhs : ∀ i, ContMDiffOn 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω (chart i).symm
      (chart i).target)
    (N : NodeChart F) (Kc : Set F.T) (hKc : IsCompact Kc) (hKcs : Kc ⊆ N.a.source)
    (hcov : ∀ y ∈ Kc, F.F.proj y = b → ∃ i, y ∈ (chart i).source ∧ ‖(chart i y).2‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧
      ∀ z ∈ Kc, F.F.proj z ∈ V → ∀ (q : F.T) (β : ℝ), 0 ≤ β → β ≤ ρ0 →
        (∀ i, z ∈ (chart i).source → ‖(chart i z).2‖ < 3/2 →
          q ∈ (chart i).source ∧ ‖chart i q - chart i z‖ ≤ β) →
        q ∈ N.a.source ∧ ‖N.a q - N.a z‖ ≤ C * β := by
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  set P : Set F.T → Prop := fun S => ∃ G : Set F.T, IsOpen G ∧ S ⊆ G ∧ ∃ C : ℝ, 0 ≤ C ∧
    ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∀ z ∈ G, ∀ (q : F.T) (β : ℝ), 0 ≤ β → β ≤ ρ0 →
      (∀ i, z ∈ (chart i).source → ‖(chart i z).2‖ < 3/2 →
        q ∈ (chart i).source ∧ ‖chart i q - chart i z‖ ≤ β) →
      q ∈ N.a.source ∧ ‖N.a q - N.a z‖ ≤ C * β with hP
  have hK0 : IsCompact (Kc ∩ F.F.proj ⁻¹' {b}) :=
    hKc.inter_right (isClosed_singleton.preimage F.F.proj_continuous)
  have h : P (Kc ∩ F.F.proj ⁻¹' {b}) := by
    refine hK0.induction_on (p := P) ?_ ?_ ?_ ?_
    · exact ⟨∅, isOpen_empty, subset_rfl, 0, le_rfl, 1, one_pos,
        fun z hz => absurd hz (not_mem_empty z)⟩
    · rintro s t hst ⟨G, hG, htG, h⟩
      exact ⟨G, hG, hst.trans htG, h⟩
    · rintro s t ⟨G, hG, hsG, C, hC, ρ0, hρ0, h⟩ ⟨G', hG', htG', C', hC', ρ1, hρ1, h'⟩
      refine ⟨G ∪ G', hG.union hG', union_subset_union hsG htG', max C C',
        le_max_of_le_left hC, min ρ0 ρ1, lt_min hρ0 hρ1, ?_⟩
      rintro z (hz | hz) q β hβ0 hβ H
      · obtain ⟨h1, h2⟩ := h z hz q β hβ0 (hβ.trans (min_le_left _ _)) H
        exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ0)⟩
      · obtain ⟨h1, h2⟩ := h' z hz q β hβ0 (hβ.trans (min_le_right _ _)) H
        exact ⟨h1, h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hβ0)⟩
    · rintro y ⟨hyK, hyb⟩
      obtain ⟨i, hi, hw⟩ := hcov y hyK hyb
      set p0 := chart i y with hp0
      set Ψ := fun p => N.a ((chart i).symm p) with hΨdef
      have hp0t : p0 ∈ (chart i).target := (chart i).map_source hi
      have hΨ : ContDiffAt ℂ ω Ψ p0 := by
        have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω (chart i).symm p0 :=
          (hhs i).contMDiffAt ((chart i).open_target.mem_nhds hp0t)
        have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin N.m → ℂ)) ω N.a
            ((chart i).symm p0) := by
          rw [hp0, (chart i).left_inv hi]
          exact N.holo.contMDiffAt (N.a.open_source.mem_nhds (hKcs hyK))
        exact contMDiffAt_iff_contDiffAt.mp (h3.comp p0 h1)
      obtain ⟨L, S, hS, hL⟩ := (hΨ.hasStrictFDerivAt le_top).exists_lipschitzOnWith
      have hnb : ∀ᶠ p in 𝓝 p0, p ∈ S ∧ p ∈ (chart i).target ∧ (chart i).symm p ∈ N.a.source := by
        refine Filter.Eventually.and hS
          (Filter.Eventually.and ((chart i).open_target.mem_nhds hp0t) ?_)
        refine ((chart i).continuousAt_symm hp0t).preimage_mem_nhds (N.a.open_source.mem_nhds ?_)
        rw [hp0, (chart i).left_inv hi]
        exact hKcs hyK
      obtain ⟨ρ1, hρ1, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnb
      set ρ := min (ρ1/2) (1/4) with hρ
      have hρ0 : 0 < ρ := lt_min (by linarith) (by norm_num)
      have hρ1' : ρ ≤ ρ1/2 := min_le_left _ _
      have hρ4 : ρ ≤ 1/4 := min_le_right _ _
      set t := (chart i).source ∩ chart i ⁻¹' ball p0 ρ with ht
      have hto : IsOpen t :=
        (chart i).continuousOn.isOpen_inter_preimage (chart i).open_source isOpen_ball
      have hyt : y ∈ t := ⟨hi, mem_ball_self hρ0⟩
      refine ⟨t, mem_nhdsWithin_of_mem_nhds (hto.mem_nhds hyt), t, hto, subset_rfl, L,
        L.coe_nonneg, ρ/2, half_pos hρ0, ?_⟩
      intro z hz q β _ hβ H
      have hzd : ‖chart i z - p0‖ < ρ := by
        rw [← dist_eq_norm]
        exact hz.2
      have hz32 : ‖(chart i z).2‖ < 3/2 := by
        have h1 : ‖(chart i z).2 - p0.2‖ ≤ ‖chart i z - p0‖ := norm_snd_le (chart i z - p0)
        have h2 := norm_sub_norm_le (chart i z).2 p0.2
        linarith
      obtain ⟨hq, hqd⟩ := H i hz.1 hz32
      have hzb : chart i z ∈ ball p0 ρ1 := by
        rw [mem_ball, dist_eq_norm]
        linarith
      have hqb : chart i q ∈ ball p0 ρ1 := by
        rw [mem_ball, dist_eq_norm]
        have h1 := norm_sub_le_norm_sub_add_norm_sub (chart i q) (chart i z) p0
        linarith
      obtain ⟨hzS, -, hzN⟩ := hball _ hzb
      obtain ⟨hqS, -, hqN⟩ := hball _ hqb
      rw [(chart i).left_inv hz.1] at hzN
      rw [(chart i).left_inv hq] at hqN
      refine ⟨hqN, ?_⟩
      have h1 := hL.norm_sub_le hqS hzS
      simp only [hΨdef, (chart i).left_inv hz.1, (chart i).left_inv hq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hqd L.coe_nonneg)
  obtain ⟨G, hG, hKG, C, hC, ρ0, hρ0, h⟩ := h
  have hI : IsClosed (F.F.proj '' (Kc \ G)) := ((hKc.diff hG).image F.F.proj_continuous).isClosed
  refine ⟨C, hC, ρ0, hρ0, (F.F.proj '' (Kc \ G))ᶜ, hI.isOpen_compl, ?_, ?_⟩
  · rintro ⟨z, hz, hzb⟩
    exact hz.2 (hKG ⟨hz.1, hzb⟩)
  · intro z hz hzV
    refine h z ?_
    by_contra hzG
    exact hzV ⟨z, ⟨hz, hzG⟩, rfl⟩

/-! ## The limit -/

set_option maxHeartbeats 6400000 in
/-- Near-identity, non-identity isomorphisms arbitrarily close to `b` give a nonzero
holomorphic lift along the central fibre. -/
theorem isom_rigid_limit_nodal :
  ∀ (g n : ℕ), stableRange g n → ∀ (F : CurveFamilyData g n) (b : F.B),
    (∀ V : Set F.B, IsOpen V → b ∈ V → ∀ W : Set (F.T × F.T), IsOpen W →
      (∀ x : (F.obj b).val.curve.C, ((F.realise b x).val, (F.realise b x).val) ∈ W) →
      ∃ a ∈ V, ∃ c ∈ V, ∃ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
        (∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W) ∧
        ¬(a = c ∧ ∀ x, (F.realise c (e.hom x)).val = (F.realise a x).val)) →
    ∃ (v : BaseModel g n) (ξ : (F.geom.norm b).surface.carrier → TotalModel g n),
      ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
        (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
          TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) ∧
      (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') ∧
      (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
        ((F.geom.norm b).ν z).val (ξ z)) = v) ∧
      (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
        ξ z = (show TotalModel g n from
          mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b v)) ∧
      (v ≠ 0 ∨ ∃ z, ξ z ≠ 0) := by
  intro g n hg F b hbad
  classical
  haveI := F.geom.total_hausdorff
  haveI := F.geom.base_hausdorff
  set cb := chartAt (BaseModel g n) b with hcb
  set s0 : BaseModel g n := cb b with hs0
  have hbs : b ∈ cb.source := mem_chart_source _ b
  have hs0t : s0 ∈ cb.target := cb.map_source hbs
  have hbb : cb.symm s0 = b := cb.left_inv hbs
  have hcbω : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb cb.source :=
    contMDiffOn_chart
  have hcbsω : ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm cb.target :=
    contMDiffOn_chart_symm
  -- the nodes of the central fibre
  set S : Set F.T := {p : F.T | F.F.proj p = b ∧
    p ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)} with hSdef
  have hSfin : S.Finite := finite_nodes hg F b
  haveI : Fintype S := hSfin.fintype
  have hNex : ∀ p : S, ∃ N : NodeChart F, p.1 ∈ N.a.source ∧ N.a p.1 = 0 :=
    fun p => exists_nodeChart hg F p.1 p.2.2
  choose Nc hNs hN0 using hNex
  have hβ0 : ∀ p : S, b ∈ (Nc p).β.source ∧ (Nc p).β b = 0 := by
    intro p
    have h1 := (Nc p).maps (hNs p)
    have h2 := (Nc p).eq p.1 (hNs p)
    rw [p.2.1] at h1 h2
    refine ⟨h1, ?_⟩
    rw [h2, hN0]
    exact Prod.ext (mul_zero _) rfl
  have hmarkS : ∀ m : Fin n, F.F.mark m b ∉ S := fun m h => h.2 (F.geom.marked_smooth m b)
  -- the radius
  obtain ⟨D, hD, hDd⟩ := hSfin.t2_separation
  have hr1 : ∀ p : S, ∀ᶠ r in 𝓝[>] (0:ℝ),
      closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) (4 * r) ⊆ (Nc p).a.target ∧
      (∀ v ∈ closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) (4 * r), (Nc p).a.symm v ∈ D p.1) ∧
      (∀ m : Fin n, F.F.mark m b ∈ (Nc p).a.source → 4 * r < ‖(Nc p).a (F.F.mark m b)‖) := by
    intro p
    have h0t : (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) ∈ (Nc p).a.target := by
      rw [← hN0 p]
      exact (Nc p).a.map_source (hNs p)
    have h0s : (Nc p).a.symm 0 = p.1 := by rw [← hN0 p, (Nc p).a.left_inv (hNs p)]
    have h0 : ∀ᶠ v in 𝓝 (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)),
        v ∈ (Nc p).a.target ∧ (Nc p).a.symm v ∈ D p.1 := by
      refine Filter.Eventually.and ((Nc p).a.open_target.mem_nhds h0t) ?_
      refine ((Nc p).a.continuousAt_symm h0t).preimage_mem_nhds ((hD p.1).2.mem_nhds ?_)
      rw [h0s]
      exact (hD p.1).1
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 h0
    have h1 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < ε / 5 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
    have h2 : ∀ m : Fin n, ∀ᶠ r in 𝓝[>] (0:ℝ),
        F.F.mark m b ∈ (Nc p).a.source → 4 * r < ‖(Nc p).a (F.F.mark m b)‖ := by
      intro m
      by_cases hm : F.F.mark m b ∈ (Nc p).a.source
      · have hpos : 0 < ‖(Nc p).a (F.F.mark m b)‖ := by
          refine norm_pos_iff.2 fun h => ?_
          have h3 : F.F.mark m b = p.1 :=
            (Nc p).a.injOn hm (hNs p) (by rw [h, hN0])
          exact hmarkS m (h3 ▸ p.2)
        have h4 : ∀ᶠ r in 𝓝[>] (0:ℝ), r < ‖(Nc p).a (F.F.mark m b)‖ / 4 :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity))
        exact h4.mono fun r hr _ => by linarith
      · exact Eventually.of_forall fun r h => absurd h hm
    filter_upwards [h1, eventually_all.2 h2, self_mem_nhdsWithin] with r hr hm hr0
    have hr0' : (0:ℝ) < r := hr0
    have hsub : closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) (4 * r) ⊆ ball 0 ε :=
      closedBall_subset_ball (by linarith)
    exact ⟨fun v hv => (h v (hsub hv)).1, fun v hv => (h v (hsub hv)).2, hm⟩
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, (∀ p : S,
      closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) (4 * r) ⊆ (Nc p).a.target ∧
      (∀ v ∈ closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) (4 * r), (Nc p).a.symm v ∈ D p.1) ∧
      (∀ m : Fin n, F.F.mark m b ∈ (Nc p).a.source → 4 * r < ‖(Nc p).a (F.F.mark m b)‖)) ∧
      0 < r := by
    obtain ⟨r, h1, h2⟩ := ((eventually_all.2 hr1).and self_mem_nhdsWithin).exists
    exact ⟨r, h1, h2⟩
  -- the node cores
  set Core : S → Set F.T := fun p => (Nc p).a.source ∩ (Nc p).a ⁻¹' ball 0 r with hCore
  have hCoreo : ∀ p, IsOpen (Core p) := fun p =>
    (Nc p).a.continuousOn.isOpen_inter_preimage (Nc p).a.open_source isOpen_ball
  have hCoreN : ∀ p q, q ∈ Core p → q ∈ (Nc p).a.source ∧ ‖(Nc p).a q‖ < r := fun p q hq =>
    ⟨hq.1, mem_ball_zero_iff.1 hq.2⟩
  have hCoreD : ∀ (p : S) q, q ∈ (Nc p).a.source → ‖(Nc p).a q‖ ≤ 4 * r → q ∈ D p.1 := by
    intro p q hq hqr
    have h := (hr p).2.1 ((Nc p).a q) (mem_closedBall_zero_iff.2 hqr)
    rwa [(Nc p).a.left_inv hq] at h
  have hdisjD : ∀ p p' : S, ∀ q, q ∈ D p.1 → q ∈ D p'.1 → p = p' := by
    intro p p' q h h'
    by_contra hne
    have := hDd p.2 p'.2 (fun he => hne (Subtype.ext he))
    exact Set.disjoint_left.1 this h h'
  have hdisj : ∀ p p' : S, ∀ q, q ∈ Core p → q ∈ Core p' → p = p' := by
    intro p p' q h h'
    exact hdisjD p p' q (hCoreD p q h.1 (by linarith [(hCoreN p q h).2]))
      (hCoreD p' q h'.1 (by linarith [(hCoreN p' q h').2]))
  -- the outer part
  set Fb : Set F.T := F.F.proj ⁻¹' {b} with hFbdef
  have hFb : IsCompact Fb := F.proper _ isCompact_singleton
  set K : Set F.T := Fb \ ⋃ p : S, (Nc p).a.source ∩ (Nc p).a ⁻¹' ball 0 (r/4) with hKdef
  have hKc : IsCompact K := hFb.diff (isOpen_iUnion fun p =>
    (Nc p).a.continuousOn.isOpen_inter_preimage (Nc p).a.open_source isOpen_ball)
  have hKs : ∀ z ∈ K, F.F.proj z = b ∧
      z ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    intro z hz
    refine ⟨hz.1, ?_⟩
    by_contra h
    refine hz.2 (mem_iUnion.2 ⟨⟨z, hz.1, h⟩, hNs _, ?_⟩)
    show (Nc ⟨z, hz.1, h⟩).a z ∈ ball _ (r/4)
    rw [hN0 ⟨z, hz.1, h⟩]
    exact mem_ball_self (by linarith)
  obtain ⟨U, O, mm, chart, hUo, hbU, hUs, hOo, hKO, hh, hhs, hbase0, htgt0, hcovO⟩ :=
    ThickCover.exists_thick_product_cover g n F b K hKc hKs
  have hbase : ∀ i, ∀ x ∈ (chart i).source, ∀ a ∈ cb.source,
      (chart i x).1 = cb a → F.F.proj x = a := by
    intro i x hx a ha h
    have h' := hbase0 i x hx
    exact cb.injOn h'.1 ha (h'.2.symm.trans h)
  have himg : IsOpen (cb '' U) := cb.isOpen_image_of_subset_source hUo hUs
  obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, closedBall s0 ρ ⊆ cb '' U :=
    nhds_basis_closedBall.mem_iff.1 (himg.mem_nhds ⟨b, hbU, rfl⟩)
  have htgt : ∀ i, ∀ s ∈ closedBall s0 ρ, ∀ w ∈ ball (0 : ℂ) 3, (s, w) ∈ (chart i).target := by
    intro i s hs w hw
    obtain ⟨a, ha, rfl⟩ := hρs hs
    exact htgt0 i a ha w hw
  have hcovK : ∀ z ∈ K, ∃ i, z ∈ (chart i).source ∧ ‖(chart i z).2‖ < 1 := fun z hz =>
    hcovO z (hKO hz) (by rw [(hKs z hz).1]; exact hbU)
  -- the collars
  set Kcol : S → Set F.T := fun p =>
    (Nc p).a.symm '' {v | ‖v‖ ≤ r ∧ r/2 ≤ max ‖v.1‖ ‖v.2.1‖} with hKcol
  have hcolT : ∀ (p : S) (v : ℂ × ℂ × (Fin (Nc p).m → ℂ)), ‖v‖ ≤ r → v ∈ (Nc p).a.target :=
    fun p v hv => (hr p).1 (mem_closedBall_zero_iff.2 (by linarith))
  have hcol : ∀ p : S, ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ0 : ℝ, 0 < ρ0 ∧ ∃ V : Set F.B, IsOpen V ∧ b ∈ V ∧
      ∀ z ∈ Kcol p, F.F.proj z ∈ V → ∀ (q : F.T) (β : ℝ), 0 ≤ β → β ≤ ρ0 →
        (∀ i, z ∈ (chart i).source → ‖(chart i z).2‖ < 3/2 →
          q ∈ (chart i).source ∧ ‖chart i q - chart i z‖ ≤ β) →
        q ∈ (Nc p).a.source ∧ ‖(Nc p).a q - (Nc p).a z‖ ≤ C * β := by
    intro p
    have hset : IsCompact {v : ℂ × ℂ × (Fin (Nc p).m → ℂ) |
        ‖v‖ ≤ r ∧ r/2 ≤ max ‖v.1‖ ‖v.2.1‖} := by
      refine (isCompact_closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) r).of_isClosed_subset ?_
        (fun v hv => mem_closedBall_zero_iff.2 hv.1)
      exact (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const
        (continuous_fst.norm.max continuous_snd.fst.norm))
    refine collar_bound F b chart hh hhs (Nc p) (Kcol p)
      (hset.image_of_continuousOn ((Nc p).a.continuousOn_symm.mono fun v hv => hcolT p v hv.1))
      ?_ ?_
    · rintro y ⟨v, hv, rfl⟩
      exact (Nc p).a.map_target (hcolT p v hv.1)
    · rintro y ⟨v, hv, rfl⟩ hyb
      refine hcovK _ ⟨hyb, fun h => ?_⟩
      obtain ⟨p', hp's, hp'r⟩ := mem_iUnion.1 h
      have hp'r' : ‖(Nc p').a ((Nc p).a.symm v)‖ < r/4 := mem_ball_zero_iff.1 hp'r
      have hys : (Nc p).a.symm v ∈ (Nc p).a.source := (Nc p).a.map_target (hcolT p v hv.1)
      have hay : (Nc p).a ((Nc p).a.symm v) = v := (Nc p).a.right_inv (hcolT p v hv.1)
      have heq : p = p' := hdisjD p p' _ (hCoreD p _ hys (by rw [hay]; linarith [hv.1]))
        (hCoreD p' _ hp's (by linarith))
      subst heq
      rw [hay] at hp'r'
      have h1 : max ‖v.1‖ ‖v.2.1‖ ≤ ‖v‖ := max_le (norm_fst_le v)
        ((norm_fst_le v.2).trans (norm_snd_le v))
      linarith [hv.2]
  choose Cp hCp ρp hρp Vp hVpo hbVp hcolb using hcol
  set C : ℝ := ∑ p : S, Cp p with hCdef
  have hC : 0 ≤ C := Finset.sum_nonneg fun p _ => hCp p
  have hCpC : ∀ p : S, Cp p ≤ C := fun p =>
    Finset.single_le_sum (f := Cp) (fun p _ => hCp p) (Finset.mem_univ p)
  -- nearby fibres
  obtain ⟨Vc, hVco, hbVc, hVc⟩ := fibre_tube F b (O ∪ ⋃ p, Core p)
    (hOo.union (isOpen_iUnion hCoreo)) (fun z hz => by
      by_cases h : z ∈ K
      · exact Or.inl (hKO h)
      · right
        have h1 : z ∈ ⋃ p : S, (Nc p).a.source ∩ (Nc p).a ⁻¹' ball 0 (r/4) :=
          by_contra fun h' => h ⟨hz, h'⟩
        obtain ⟨p, hp⟩ := mem_iUnion.1 h1
        exact mem_iUnion.2 ⟨p, hp.1, ball_subset_ball (by linarith) hp.2⟩)
  set Vn : S → Set F.B := fun p =>
    (Nc p).β.source ∩ (Nc p).β ⁻¹' {y | ‖y.1‖ < r^2/4 ∧ ‖y.2‖ < r} with hVn
  have hVno : ∀ p, IsOpen (Vn p) := fun p =>
    (Nc p).β.continuousOn.isOpen_inter_preimage (Nc p).β.open_source
      ((isOpen_lt continuous_fst.norm continuous_const).inter
        (isOpen_lt continuous_snd.norm continuous_const))
  have hbVn : ∀ p, b ∈ Vn p := by
    intro p
    refine ⟨(hβ0 p).1, ?_⟩
    show ‖((Nc p).β b).1‖ < r^2/4 ∧ ‖((Nc p).β b).2‖ < r
    rw [(hβ0 p).2]
    refine ⟨?_, ?_⟩
    · rw [Prod.fst_zero, norm_zero]; positivity
    · rw [Prod.snd_zero, norm_zero]; exact hr0
  set G0 : Set F.B := U ∩ Vc ∩ ⋂ p, (Vp p ∩ Vn p) with hG0
  have hG0o : IsOpen G0 :=
    (hUo.inter hVco).inter (isOpen_iInter_of_finite fun p => (hVpo p).inter (hVno p))
  have hbG0 : b ∈ G0 := ⟨⟨hbU, hbVc⟩, mem_iInter.2 fun p => ⟨hbVp p, hbVn p⟩⟩
  -- closeness on the total space
  have h52 : closedBall (0 : ℂ) (5/2) ⊆ ball 0 3 := closedBall_subset_ball (by norm_num)
  set KI : Fin mm → Set F.T := fun i =>
    (chart i).symm '' (closedBall s0 ρ ×ˢ closedBall (0 : ℂ) (5/2)) with hKI
  have hKIc : ∀ i, IsCompact (KI i) := fun i =>
    ((isCompact_closedBall s0 ρ).prod (isCompact_closedBall (0 : ℂ) (5/2))).image_of_continuousOn
      ((chart i).continuousOn_symm.mono fun q hq => htgt i q.1 hq.1 q.2 (h52 hq.2))
  set KN : S → Set F.T := fun p =>
    (Nc p).a.symm '' closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) (3 * r) with hKN
  have h34 : ∀ p : S, closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) (3 * r) ⊆ (Nc p).a.target :=
    fun p => (closedBall_subset_closedBall (by linarith)).trans (hr p).1
  have hKNc : ∀ p, IsCompact (KN p) := fun p =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((Nc p).a.continuousOn_symm.mono (h34 p))
  set W : ℝ → Set (F.T × F.T) := fun ε => (⋂ i, ((KI i)ᶜ ×ˢ univ) ∪
    (((chart i).source ×ˢ (chart i).source) ∩
      (fun q : F.T × F.T => ‖chart i q.2 - chart i q.1‖) ⁻¹' Iio ε)) ∩
    (⋂ p : S, ((KN p)ᶜ ×ˢ univ) ∪ (((Nc p).a.source ×ˢ (Nc p).a.source) ∩
      (fun q : F.T × F.T => ‖(Nc p).a q.2 - (Nc p).a q.1‖) ⁻¹' Iio ε)) with hW
  have hWo : ∀ ε, IsOpen (W ε) := by
    intro ε
    refine IsOpen.inter ?_ ?_
    · refine isOpen_iInter_of_finite fun i =>
        ((hKIc i).isClosed.isOpen_compl.prod isOpen_univ).union ?_
      have hc : ContinuousOn (fun q : F.T × F.T => ‖chart i q.2 - chart i q.1‖)
          ((chart i).source ×ˢ (chart i).source) :=
        (((chart i).continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2).sub
          ((chart i).continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1)).norm
      exact hc.isOpen_inter_preimage ((chart i).open_source.prod (chart i).open_source)
        isOpen_Iio
    · refine isOpen_iInter_of_finite fun p =>
        ((hKNc p).isClosed.isOpen_compl.prod isOpen_univ).union ?_
      have hc : ContinuousOn (fun q : F.T × F.T => ‖(Nc p).a q.2 - (Nc p).a q.1‖)
          ((Nc p).a.source ×ˢ (Nc p).a.source) :=
        (((Nc p).a.continuousOn.comp continuous_snd.continuousOn fun q hq => hq.2).sub
          ((Nc p).a.continuousOn.comp continuous_fst.continuousOn fun q hq => hq.1)).norm
      exact hc.isOpen_inter_preimage ((Nc p).a.open_source.prod (Nc p).a.open_source)
        isOpen_Iio
  have hWd : ∀ ε, 0 < ε → ∀ x : (F.obj b).val.curve.C,
      ((F.realise b x).val, (F.realise b x).val) ∈ W ε := by
    intro ε hε x
    refine ⟨mem_iInter.2 fun i => ?_, mem_iInter.2 fun p => ?_⟩
    · by_cases h : (F.realise b x).val ∈ KI i
      · right
        obtain ⟨q, hq, hqe⟩ := h
        have hs : (F.realise b x).val ∈ (chart i).source := by
          rw [← hqe]
          exact (chart i).map_target (htgt i q.1 hq.1 q.2 (h52 hq.2))
        refine ⟨⟨hs, hs⟩, ?_⟩
        show ‖_ - _‖ < ε
        rw [sub_self, norm_zero]
        exact hε
      · exact Or.inl ⟨h, mem_univ _⟩
    · by_cases h : (F.realise b x).val ∈ KN p
      · right
        obtain ⟨q, hq, hqe⟩ := h
        have hs : (F.realise b x).val ∈ (Nc p).a.source := by
          rw [← hqe]
          exact (Nc p).a.map_target (h34 p hq)
        refine ⟨⟨hs, hs⟩, ?_⟩
        show ‖_ - _‖ < ε
        rw [sub_self, norm_zero]
        exact hε
      · exact Or.inl ⟨h, mem_univ _⟩
  -- the bad sequence
  obtain ⟨δs, ⟨hδρ', hδp, hδC⟩, hδs⟩ : ∃ d : ℝ, (d ≤ ρ ∧ (∀ p : S, 3 * d ≤ ρp p) ∧
      120 * C * d ≤ r) ∧ 0 < d := by
    have h1 : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ ρ := mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hρ)
    have h2 : ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ p : S, 3 * d ≤ ρp p := by
      refine eventually_all.2 fun p => ?_
      have h : ∀ᶠ d in 𝓝[>] (0:ℝ), d ≤ ρp p / 3 :=
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by have := hρp p; positivity))
      exact h.mono fun d hd => by linarith
    have h3 : ∀ᶠ d in 𝓝[>] (0:ℝ), 120 * C * d ≤ r := by
      have h : Tendsto (fun d : ℝ => 120 * C * d) (𝓝 0) (𝓝 0) :=
        (continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero _)
      exact mem_nhdsWithin_of_mem_nhds (h.eventually_le_const hr0)
    obtain ⟨d, ⟨⟨h4, h5⟩, h6⟩, h7⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
    exact ⟨d, ⟨h4, h5, h6⟩, h7⟩
  set δ : ℕ → ℝ := fun k => δs / (k + 1) with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => div_pos hδs (by positivity)
  have hδs' : ∀ k, δ k ≤ δs := fun k =>
    div_le_self hδs.le (by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith)
  have hδρ : ∀ k, δ k ≤ ρ := fun k => (hδs' k).trans hδρ'
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := h1.const_mul δs
    rw [mul_zero] at h
    exact h.congr fun k => by simp only [hδ, mul_one_div]
  set V : ℕ → Set F.B := fun k => G0 ∩ (cb.source ∩ cb ⁻¹' ball s0 (δ k)) with hV
  have H : ∀ k : ℕ, ∃ a ∈ V k, ∃ c ∈ V k, ∃ e : MarkedCurve.Iso (F.obj a).val (F.obj c).val,
      (∀ x, ((F.realise a x).val, (F.realise c (e.hom x)).val) ∈ W (δ k)) ∧
      ¬(a = c ∧ ∀ x, (F.realise c (e.hom x)).val = (F.realise a x).val) := fun k =>
    hbad (V k) (hG0o.inter (cb.isOpen_inter_preimage isOpen_ball))
      ⟨hbG0, hbs, mem_ball_self (hδ0 k)⟩ (W (δ k)) (hWo _) (hWd _ (hδ0 k))
  choose a ha c hc e he hne using H
  set s : ℕ → BaseModel g n := fun k => cb (a k) with hs
  set s' : ℕ → BaseModel g n := fun k => cb (c k) with hs'
  have hsn : ∀ k, ‖s k - s0‖ < δ k := fun k => by
    rw [← dist_eq_norm]; exact (ha k).2.2
  have hs'n : ∀ k, ‖s' k - s0‖ < δ k := fun k => by
    rw [← dist_eq_norm]; exact (hc k).2.2
  have hsρ : ∀ k, s k ∈ closedBall s0 ρ := fun k => by
    rw [mem_closedBall, dist_eq_norm]; exact (hsn k).le.trans (hδρ k)
  have hsymm : ∀ k, cb.symm (s k) = a k := fun k => cb.left_inv (ha k).2.1
  have hs'symm : ∀ k, cb.symm (s' k) = c k := fun k => cb.left_inv (hc k).2.1
  set f : ℕ → F.T → F.T := fun k p =>
    if h : p ∈ F.F.fibre (a k) then
      (F.realise (c k) ((e k).hom ((F.realise (a k)).symm ⟨p, h⟩))).val else p with hf
  have hfr : ∀ k x, f k (F.realise (a k) x).val = (F.realise (c k) ((e k).hom x)).val := by
    intro k x
    have h : (F.realise (a k) x).val ∈ F.F.fibre (a k) := (F.realise (a k) x).2
    simp only [hf, dif_pos h, Subtype.coe_eta, Homeomorph.symm_apply_apply]
  have hfib : ∀ k p, F.F.proj p = a k → ∃ x, (F.realise (a k) x).val = p := by
    intro k p hp
    exact ⟨(F.realise (a k)).symm ⟨p, hp⟩, by rw [Homeomorph.apply_symm_apply]⟩
  have hfproj : ∀ k p, F.F.proj p = a k → F.F.proj (f k p) = c k := by
    intro k p hp
    obtain ⟨x, rfl⟩ := hfib k p hp
    rw [hfr]
    exact (F.realise (c k) _).2
  have hfmark : ∀ k m, f k (F.F.mark m (a k)) = F.F.mark m (c k) := by
    intro k m
    rw [← F.mark (a k) m, hfr, (e k).hom_mark, F.mark]
  have hnear : ∀ k i p, p ∈ KI i → F.F.proj p = a k →
      f k p ∈ (chart i).source ∧ ‖chart i (f k p) - chart i p‖ < δ k := by
    intro k i p hpK hp
    obtain ⟨x, hx⟩ := hfib k p hp
    have h := mem_iInter.1 (he k x).1 i
    rw [hx, ← hfr, hx] at h
    rcases h with h | h
    · exact absurd hpK h.1
    · exact ⟨h.1.2, h.2⟩
  have hnearN : ∀ k (p : S) z, z ∈ KN p → F.F.proj z = a k →
      f k z ∈ (Nc p).a.source ∧ ‖(Nc p).a (f k z) - (Nc p).a z‖ < δ k := by
    intro k p z hzK hz
    obtain ⟨x, hx⟩ := hfib k z hz
    have h := mem_iInter.1 (he k x).2 p
    rw [hx, ← hfr, hx] at h
    rcases h with h | h
    · exact absurd hzK h.1
    · exact ⟨h.1.2, h.2⟩
  set h : ℕ → Fin mm → ℂ → ℂ := fun k i w => (chart i (f k ((chart i).symm (s k, w)))).2 with hh'
  have hP : ∀ k i, ∀ w ∈ closedBall (0 : ℂ) (5/2),
      (chart i).symm (s k, w) ∈ (chart i).source ∧
      chart i ((chart i).symm (s k, w)) = (s k, w) ∧
      F.F.proj ((chart i).symm (s k, w)) = a k ∧ (chart i).symm (s k, w) ∈ KI i := by
    intro k i w hw
    have ht := htgt i (s k) (hsρ k) w (h52 hw)
    have h1 := (chart i).map_target ht
    have h2 := (chart i).right_inv ht
    exact ⟨h1, h2, hbase i _ h1 (a k) (ha k).2.1 (by rw [h2]), ⟨(s k, w), ⟨hsρ k, hw⟩, rfl⟩⟩
  have hQ : ∀ k i, ∀ w ∈ closedBall (0 : ℂ) (5/2),
      f k ((chart i).symm (s k, w)) ∈ (chart i).source ∧
      chart i (f k ((chart i).symm (s k, w))) = (s' k, h k i w) ∧
      ‖h k i w - w‖ < δ k := by
    intro k i w hw
    obtain ⟨h1, h2, h3, h4⟩ := hP k i w hw
    obtain ⟨h5, h6⟩ := hnear k i _ h4 h3
    have h7 : (chart i (f k ((chart i).symm (s k, w)))).1 = s' k := by
      rw [(hbase0 i _ h5).2, hfproj k _ h3]
    have h8 : chart i (f k ((chart i).symm (s k, w))) = (s' k, h k i w) := Prod.ext h7 rfl
    rw [h8, h2, Prod.mk_sub_mk] at h6
    exact ⟨h5, h8, (norm_snd_le (s' k - s k, h k i w - w)).trans_lt h6⟩
  have hdiff : ∀ k i, DifferentiableOn ℂ (h k i) (ball 0 (5/2)) := by
    intro k i w hw
    have hw' : w ∈ closedBall (0 : ℂ) (5/2) := ball_subset_closedBall hw
    obtain ⟨h1, h2, h3, h4⟩ := hP k i w hw'
    have hfst : ∀ x ∈ (chart i).source, F.F.proj x = a k → (chart i x).1 = s k := by
      intro x hx hpx
      rw [(hbase0 i x hx).2, hpx]
    have hG : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun z => (chart i z).2)
        (f k ((chart i).symm (s k, w))) :=
      ((contDiff_snd (𝕜 := ℂ) (E := BaseModel g n) (F := ℂ) (n := ω)).contMDiff.contMDiffAt).comp
        _ ((hh i).contMDiffAt ((chart i).open_source.mem_nhds (hQ k i w hw').1))
    exact (differentiableAt_iso F (a k) (c k) (e k) (chart i) (hh i) (hhs i) (f k) (hfr k) (s k)
      hfst w (htgt i (s k) (hsρ k) w (h52 hw')) h3 (fun z => (chart i z).2)
      hG).differentiableWithinAt
  -- the size of the isomorphism
  have h2 : closedBall (0 : ℂ) 2 ⊆ closedBall 0 (5/2) := closedBall_subset_closedBall (by norm_num)
  set Sh : ℕ → Set ℝ := fun k =>
    (fun x : Fin mm × ℂ => ‖h k x.1 x.2 - x.2‖) '' (univ ×ˢ closedBall (0 : ℂ) 2) with hSh
  set M : ℕ → ℝ := fun k => sSup (Sh k) with hM
  have hSb : ∀ k, ∀ y ∈ Sh k, y ≤ δ k := by
    rintro k y ⟨x, hx, rfl⟩
    exact (hQ k x.1 x.2 (h2 hx.2)).2.2.le
  have hMle : ∀ k i, ∀ w ∈ closedBall (0 : ℂ) 2, ‖h k i w - w‖ ≤ M k := fun k i w hw =>
    le_csSup ⟨δ k, hSb k⟩ ⟨(i, w), ⟨mem_univ _, hw⟩, rfl⟩
  have hMδ : ∀ k, M k ≤ δ k := fun k => Real.sSup_le (hSb k) (hδ0 k).le
  have hM0 : ∀ k, 0 ≤ M k := fun k => Real.sSup_nonneg fun y hy => by
    obtain ⟨x, _, rfl⟩ := hy
    exact norm_nonneg _
  set t : ℕ → ℝ := fun k => ‖s' k - s k‖ + M k with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k => add_nonneg (norm_nonneg _) (hM0 k)
  have htδ : ∀ k, t k ≤ 3 * δ k := fun k => by
    have h1 : ‖s' k - s k‖ ≤ ‖s' k - s0‖ + ‖s k - s0‖ := by
      have := norm_sub_le (s' k - s0) (s k - s0)
      rwa [sub_sub_sub_cancel_right] at this
    have h3 : t k = ‖s' k - s k‖ + M k := rfl
    rw [h3]
    linarith [(hsn k).le, (hs'n k).le, hMδ k]
  have htC : ∀ k, C * t k ≤ r / 40 := by
    intro k
    have h1 : t k ≤ 3 * δs := (htδ k).trans (by linarith [hδs' k])
    calc C * t k ≤ C * (3 * δs) := mul_le_mul_of_nonneg_left h1 hC
      _ = 3 * (120 * C * δs) / 120 := by ring
      _ ≤ 3 * r / 120 := by linarith only [hδC]
      _ = r / 40 := by ring
  have h20 : ∀ k, 2 * C * t k / r ≤ 1/20 := by
    intro k
    rw [div_le_iff₀ hr0]
    linarith [htC k]
  have hsmall : ∀ k, C * t k < r / 2 := fun k => (htC k).trans_lt (by linarith)
  -- the parameters of the necks
  set τ : S → ℕ → ℂ := fun p k => ((Nc p).β (a k)).1 with hτ
  set om : (p : S) → ℕ → (Fin (Nc p).m → ℂ) := fun p k => ((Nc p).β (a k)).2 with hom
  have haVn : ∀ (p : S) k, a k ∈ (Nc p).β.source ∧ ‖τ p k‖ < r^2/4 ∧ ‖om p k‖ < r := by
    intro p k
    have h := (mem_iInter.1 (ha k).1.2 p).2
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hsrcN : ∀ k (p : S), ∀ z ∈ (Nc p).a.source, F.F.proj z = a k → ‖(Nc p).a z‖ ≤ 2 * r →
      f k z ∈ (Nc p).a.source := by
    intro k p z hz hza hzr
    refine (hnearN k p z ⟨(Nc p).a z, ?_, (Nc p).a.left_inv hz⟩ hza).1
    exact mem_closedBall_zero_iff.2 (by linarith)
  have hcolk : ∀ k (p : S), ∀ z ∈ (Nc p).a.source, F.F.proj z = a k → ‖(Nc p).a z‖ ≤ r →
      r / 2 ≤ max ‖((Nc p).a z).1‖ ‖((Nc p).a z).2.1‖ →
      ‖(Nc p).a (f k z) - (Nc p).a z‖ ≤ C * t k := by
    intro k p z hz hza hzr hzm
    have hzK : z ∈ Kcol p := ⟨(Nc p).a z, ⟨hzr, hzm⟩, (Nc p).a.left_inv hz⟩
    have hzV : F.F.proj z ∈ Vp p := by
      rw [hza]
      exact (mem_iInter.1 (ha k).1.2 p).1
    have htρ : t k ≤ ρp p := (htδ k).trans (by linarith [hδs' k, hδp p])
    have H' : ∀ i, z ∈ (chart i).source → ‖(chart i z).2‖ < 3/2 →
        f k z ∈ (chart i).source ∧ ‖chart i (f k z) - chart i z‖ ≤ t k := by
      intro i hi hw
      set w : ℂ := (chart i z).2 with hwdef
      have hw2 : w ∈ closedBall (0 : ℂ) 2 := by
        rw [mem_closedBall_zero_iff]; linarith
      have hΦz : chart i z = (s k, w) := Prod.ext (by rw [(hbase0 i z hi).2, hza]) rfl
      have hPz : (chart i).symm (s k, w) = z := by rw [← hΦz, (chart i).left_inv hi]
      obtain ⟨h5, h6, _⟩ := hQ k i w (h2 hw2)
      rw [hPz] at h5 h6
      refine ⟨h5, ?_⟩
      rw [h6, hΦz, Prod.mk_sub_mk, Prod.norm_def]
      have h7 := hMle k i w hw2
      have h8 : t k = ‖s' k - s k‖ + M k := rfl
      exact max_le (by linarith [hM0 k]) (by linarith [norm_nonneg (s' k - s k)])
    have h := (hcolb p z hzK hzV (f k z) (t k) (ht0 k) htρ H').2
    exact h.trans (mul_le_mul_of_nonneg_right (hCpC p) (ht0 k))
  have hbounds : ∀ k (p : S), ∀ z ∈ (Nc p).a.source, F.F.proj z = a k → ‖(Nc p).a z‖ < r →
      ‖((Nc p).a (f k z)).1 - ((Nc p).a z).1‖ ≤ 64 * C / r * t k * ‖((Nc p).a z).1‖ ∧
      ‖((Nc p).a (f k z)).2.1 - ((Nc p).a z).2.1‖ ≤ 64 * C / r * t k * ‖((Nc p).a z).2.1‖ :=
    fun k p z hz hza hzr =>
      node_bounds (Nc p) cb hcbω hcbsω (e k) (f k) (hfr k) (ha k).2.1 (haVn p k).1 hr0 (hr p).1
        (haVn p k).2.1 (haVn p k).2.2 hC (ht0 k) (h20 k) (hsmall k) (hsrcN k p) (hcolk k p)
        z hz hza hzr
  have htpos : ∀ k, 0 < t k := by
    intro k
    refine lt_of_le_of_ne (ht0 k) fun h0 => ?_
    have h00 : ‖s' k - s k‖ + M k = 0 := h0.symm
    have hn0 : ‖s' k - s k‖ = 0 := by linarith [hM0 k, norm_nonneg (s' k - s k)]
    have hm0 : M k = 0 := by linarith [hM0 k, norm_nonneg (s' k - s k)]
    have hss : s' k = s k := sub_eq_zero.1 (norm_eq_zero.1 hn0)
    have hca : a k = c k := cb.injOn (ha k).2.1 (hc k).2.1 hss.symm
    refine hne k ⟨hca, fun x => ?_⟩
    rw [← hfr]
    set q : F.T := (F.realise (a k) x).val with hq
    have hqa : F.F.proj q = a k := (F.realise (a k) x).2
    have hqc : q ∈ O ∪ ⋃ p, Core p := hVc q (by rw [hqa]; exact (ha k).1.1.2)
    rcases hqc with hqO | hqC
    · obtain ⟨i, hi, hw⟩ := hcovO q hqO (by rw [hqa]; exact (ha k).1.1.1)
      set w : ℂ := (chart i q).2 with hwdef
      have hw2 : w ∈ closedBall (0 : ℂ) 2 := by
        rw [mem_closedBall_zero_iff]; linarith
      have hΦq : chart i q = (s k, w) := Prod.ext (by rw [(hbase0 i q hi).2, hqa]) rfl
      have hPq : (chart i).symm (s k, w) = q := by rw [← hΦq, (chart i).left_inv hi]
      have hhw : h k i w = w := by
        have := hMle k i w hw2
        rw [hm0] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      obtain ⟨h5, h6, _⟩ := hQ k i w (h2 hw2)
      rw [hPq] at h5 h6
      exact (chart i).injOn h5 hi (by rw [h6, hhw, hss, hΦq])
    · obtain ⟨p, hp⟩ := mem_iUnion.1 hqC
      have hpr := (hCoreN p q hp).2
      have hb := hbounds k p q hp.1 hqa hpr
      rw [← h0, mul_zero, zero_mul, zero_mul] at hb
      have hfs := hsrcN k p q hp.1 hqa (by linarith)
      have h1 := (Nc p).eq (f k q) hfs
      rw [hfproj k q hqa, ← hca, ← hqa, (Nc p).eq q hp.1] at h1
      have hX : ((Nc p).a (f k q)).1 = ((Nc p).a q).1 :=
        sub_eq_zero.1 (norm_le_zero_iff.1 hb.1)
      have hY : ((Nc p).a (f k q)).2.1 = ((Nc p).a q).2.1 :=
        sub_eq_zero.1 (norm_le_zero_iff.1 hb.2)
      have hw : ((Nc p).a (f k q)).2.2 = ((Nc p).a q).2.2 := (congrArg Prod.snd h1).symm
      exact (Nc p).a.injOn hfs hp.1 (Prod.ext hX (Prod.ext hY hw))
  have htt : Tendsto t atTop (𝓝 0) := by
    have h := hδt.const_mul 3
    rw [mul_zero] at h
    exact squeeze_zero ht0 htδ h
  have hst : Tendsto s atTop (𝓝 s0) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun k => norm_nonneg _) (fun k => (hsn k).le) hδt)
  have hs't : Tendsto s' atTop (𝓝 s0) :=
    tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun k => norm_nonneg _) (fun k => (hs'n k).le) hδt)
  have hat : Tendsto a atTop (𝓝 b) := by
    have h1 := (cb.continuousAt_symm hs0t).tendsto.comp hst
    rw [hbb] at h1
    exact h1.congr fun k => hsymm k
  have hβt : ∀ p : S, Tendsto (fun k => (Nc p).β (a k)) atTop (𝓝 0) := by
    intro p
    have h1 := ((Nc p).β.continuousAt (hβ0 p).1).tendsto.comp hat
    rwa [(hβ0 p).2] at h1
  have hτt : ∀ p : S, Tendsto (τ p) atTop (𝓝 0) := fun p => (hβt p).fst_nhds
  have homt : ∀ p : S, Tendsto (om p) atTop (𝓝 0) := fun p => (hβt p).snd_nhds
  have hcancel : ∀ (k : ℕ) (z : ℂ) (K : ℝ), ‖z‖ ≤ K * t k → ‖(t k)⁻¹ • z‖ ≤ K := by
    intro k z K hz
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (htpos k).le, inv_mul_le_iff₀ (htpos k), mul_comm]
    exact hz
  -- points of a neck
  have hpoint : ∀ (p : S) k (x y : ℂ), x * y = τ p k → ‖x‖ < r → ‖y‖ < r →
      (Nc p).a.symm (x, y, om p k) ∈ (Nc p).a.source ∧
      F.F.proj ((Nc p).a.symm (x, y, om p k)) = a k ∧
      (Nc p).a ((Nc p).a.symm (x, y, om p k)) = (x, y, om p k) ∧
      ‖(Nc p).a ((Nc p).a.symm (x, y, om p k))‖ < r := by
    intro p k x y hxy hx hy
    have h := (Nc p).fibre_point (haVn p k).1 (hr p).1 hr0 (haVn p k).2.2 (x := x) (y := y)
      hxy hx.le hy.le
    refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
    rw [h.2.2.1, norm_triple]
    exact max_lt hx (max_lt hy (haVn p k).2.2)
  have hann : ∀ (p : S) k (x : ℂ), x ∈ neckAnnulus r (τ p k) →
      x ≠ 0 ∧ ‖x‖ < r ∧ ‖τ p k / x‖ < r ∧ x * (τ p k / x) = τ p k := by
    intro p k x hx
    have hx0 : x ≠ 0 := by
      intro h
      have h1 := hx.1
      rw [h, norm_zero] at h1
      exact absurd h1 (not_lt.2 (div_nonneg (norm_nonneg _) hr0.le))
    refine ⟨hx0, hx.2, ?_, mul_div_cancel₀ _ hx0⟩
    rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hx0)]
    have h1 := hx.1
    rwa [div_lt_iff₀ hr0, mul_comm] at h1
  set u1 : ℕ → S → ℂ → ℂ := fun k p x =>
    (t k)⁻¹ • (((Nc p).a (f k ((Nc p).a.symm (x, τ p k / x, om p k)))).1 - x) with hu1
  set u2 : ℕ → S → ℂ → ℂ := fun k p y =>
    (t k)⁻¹ • (((Nc p).a (f k ((Nc p).a.symm (τ p k / y, y, om p k)))).2.1 - y) with hu2
  have hu1b : ∀ k p, ∀ x ∈ neckAnnulus r (τ p k), ‖u1 k p x‖ ≤ 64 * C / r * ‖x‖ := by
    intro k p x hx
    obtain ⟨hx0, hxr, hyr, hxy⟩ := hann p k x hx
    have hz := hpoint p k x (τ p k / x) hxy hxr hyr
    have hb := (hbounds k p _ hz.1 hz.2.1 hz.2.2.2).1
    rw [hz.2.2.1] at hb
    dsimp only at hb
    refine hcancel k _ _ (hb.trans (le_of_eq ?_))
    ring
  have hu2b : ∀ k p, ∀ y ∈ neckAnnulus r (τ p k), ‖u2 k p y‖ ≤ 64 * C / r * ‖y‖ := by
    intro k p y hy
    obtain ⟨hy0, hyr, hxr, hxy⟩ := hann p k y hy
    have hz := hpoint p k (τ p k / y) y (by rw [mul_comm]; exact hxy) hxr hyr
    have hb := (hbounds k p _ hz.1 hz.2.1 hz.2.2.2).2
    rw [hz.2.2.1] at hb
    dsimp only at hb
    refine hcancel k _ _ (hb.trans (le_of_eq ?_))
    ring
  have h64 : ∀ x : ℂ, ‖x‖ < r → 64 * C / r * ‖x‖ ≤ 64 * C := by
    intro x hx
    have h1 : 64 * C / r * ‖x‖ ≤ 64 * C / r * r :=
      mul_le_mul_of_nonneg_left hx.le (by positivity)
    rwa [div_mul_cancel₀ _ hr0.ne'] at h1
  have hu1d : ∀ k p, DifferentiableOn ℂ (u1 k p) (neckAnnulus r (τ p k)) := by
    intro k p
    have hG : ∀ z ∈ (Nc p).a.source,
        ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun z => ((Nc p).a z).1) z := fun z hz =>
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin (Nc p).m → ℂ))).contMDiff.contMDiffAt.comp z
        ((Nc p).holo.contMDiffAt ((Nc p).a.open_source.mem_nhds hz))
    have hd := differentiableOn_neck (Nc p) cb hcbω hcbsω (e k) (f k) (hfr k) (ha k).2.1
      (haVn p k).1 hr0 (hr p).1 (haVn p k).2.2 (hsrcN k p) (fun z => ((Nc p).a z).1) hG
    exact (hd.sub differentiableOn_id).const_smul ((t k)⁻¹)
  have hu2d : ∀ k p, DifferentiableOn ℂ (u2 k p) (neckAnnulus r (τ p k)) := by
    intro k p
    have hG : ∀ z ∈ (Nc p).swap.a.source,
        ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω (fun z => ((Nc p).swap.a z).1) z :=
      fun z hz =>
      (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin (Nc p).m → ℂ))).contMDiff.contMDiffAt.comp z
        ((Nc p).swap.holo.contMDiffAt ((Nc p).swap.a.open_source.mem_nhds hz))
    have htgts : closedBall (0 : ℂ × ℂ × (Fin (Nc p).m → ℂ)) (4 * r) ⊆ (Nc p).swap.a.target := by
      intro v hv
      rw [(Nc p).swap_target]
      refine (hr p).1 (mem_closedBall_zero_iff.2 ?_)
      rw [NodeChart.norm_swap]
      exact mem_closedBall_zero_iff.1 hv
    have hsrcs : ∀ z ∈ (Nc p).swap.a.source, F.F.proj z = a k → ‖(Nc p).swap.a z‖ ≤ 2 * r →
        f k z ∈ (Nc p).swap.a.source := by
      intro z hz hza hzr
      rw [(Nc p).swap_apply, NodeChart.norm_swap] at hzr
      exact hsrcN k p z hz hza hzr
    have hd := differentiableOn_neck (Nc p).swap cb hcbω hcbsω (e k) (f k) (hfr k) (ha k).2.1
      (haVn p k).1 hr0 htgts (haVn p k).2.2 hsrcs (fun z => ((Nc p).swap.a z).1) hG
    have hd' : DifferentiableOn ℂ
        (fun y => ((Nc p).a (f k ((Nc p).a.symm (τ p k / y, y, om p k)))).2.1)
        (neckAnnulus r (τ p k)) := hd
    exact (hd'.sub differentiableOn_id).const_smul ((t k)⁻¹)
  -- extraction of the limit
  set u : ℕ → BaseModel g n := fun k => (t k)⁻¹ • (s' k - s k) with hu
  have hule : ∀ k, u k ∈ closedBall (0 : BaseModel g n) 1 := fun k => by
    rw [mem_closedBall_zero_iff]
    show ‖(t k)⁻¹ • (s' k - s k)‖ ≤ 1
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (htpos k).le, inv_mul_le_iff₀ (htpos k), mul_one]
    exact le_add_of_nonneg_right (hM0 k)
  obtain ⟨v, -, φ1, hφ1, hv1⟩ := (isCompact_closedBall (0 : BaseModel g n) 1).tendsto_subseq hule
  set q : ℕ → Fin mm → ℂ → ℂ := fun k i w => (t k)⁻¹ • (h k i w - w) with hq
  have hqd : ∀ k i, DifferentiableOn ℂ (q k i) (ball 0 2) := fun k i =>
    (((hdiff k i).mono (ball_subset_ball (by norm_num))).sub differentiableOn_id).const_smul
      ((t k)⁻¹)
  have hqb : ∀ k i, ∀ w ∈ ball (0 : ℂ) 2, ‖q k i w‖ ≤ 1 := by
    intro k i w hw
    refine hcancel k _ _ ?_
    rw [one_mul]
    exact (hMle k i w (ball_subset_closedBall hw)).trans (le_add_of_nonneg_left (norm_nonneg _))
  obtain ⟨φ2, hφ2, A, hA⟩ := montel_finite (fun k => q (φ1 k)) (fun k i => hqd _ _)
    (fun k i => hqb _ _)
  obtain ⟨φ3, hφ3, α, hα⟩ := montel_annuli_finite r (64 * C) hr0 (fun k p => τ p (φ1 (φ2 k)))
    (fun p => (hτt p).comp (hφ1.comp hφ2).tendsto_atTop) (fun k p => u1 (φ1 (φ2 k)) p)
    (fun k p => hu1d _ _) (fun k p x hx => (hu1b _ _ x hx).trans (h64 x hx.2))
  obtain ⟨φ4, hφ4, β, hβ⟩ := montel_annuli_finite r (64 * C) hr0
    (fun k p => τ p (φ1 (φ2 (φ3 k))))
    (fun p => (hτt p).comp (hφ1.comp (hφ2.comp hφ3)).tendsto_atTop)
    (fun k p => u2 (φ1 (φ2 (φ3 k))) p)
    (fun k p => hu2d _ _) (fun k p x hx => (hu2b _ _ x hx).trans (h64 x hx.2))
  set φ : ℕ → ℕ := fun k => φ1 (φ2 (φ3 (φ4 k))) with hφdef
  have hφ : StrictMono φ := hφ1.comp (hφ2.comp (hφ3.comp hφ4))
  have hv : Tendsto (fun k => u (φ k)) atTop (𝓝 v) :=
    hv1.comp (hφ2.comp (hφ3.comp hφ4)).tendsto_atTop
  have hAu : ∀ i, TendstoUniformlyOn (fun k => q (φ k) i) (A i) atTop (closedBall 0 (7/4)) :=
    fun i U hU => (hφ3.comp hφ4).tendsto_atTop.eventually ((hA i).2 U hU)
  have hαu : ∀ p, TendstoLocallyUniformlyOn (fun k => u1 (φ k) p) (α p) atTop
      (ball 0 r \ {0}) := fun p => tendstoLocallyUniformlyOn_subseq (hα p).2 hφ4.tendsto_atTop
  have hβu : ∀ p, TendstoLocallyUniformlyOn (fun k => u2 (φ k) p) (β p) atTop
      (ball 0 r \ {0}) := fun p => (hβ p).2
  -- the limits vanish at the node
  have hzero : ∀ (w : ℕ → ℂ → ℂ) (B : ℂ → ℂ) (p : S), DifferentiableOn ℂ B (ball 0 r) →
      TendstoLocallyUniformlyOn (fun k => w (φ k)) B atTop (ball 0 r \ {0}) →
      (∀ k, ∀ x ∈ neckAnnulus r (τ p k), ‖w k x‖ ≤ 64 * C / r * ‖x‖) → B 0 = 0 := by
    intro w B p hBd hBu hb
    have h1 : ∀ x ∈ ball (0 : ℂ) r \ {0}, ‖B x‖ ≤ 64 * C / r * ‖x‖ := by
      intro x hx
      refine le_of_tendsto (hBu.tendsto_at hx).norm ?_
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx.2
      have h2 : ∀ᶠ k in atTop, ‖τ p (φ k)‖ / r < ‖x‖ := by
        have h3 := (((hτt p).comp hφ.tendsto_atTop).norm).div_const r
        rw [norm_zero, zero_div] at h3
        exact h3.eventually_lt_const hx0
      filter_upwards [h2] with k hk
      exact hb _ x ⟨hk, mem_ball_zero_iff.1 hx.1⟩
    have hc : ContinuousAt B 0 :=
      hBd.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr0))
    have h2 : Tendsto B (𝓝[≠] 0) (𝓝 (B 0)) := hc.tendsto.mono_left nhdsWithin_le_nhds
    have h3 : Tendsto B (𝓝[≠] 0) (𝓝 0) := by
      have h4 : Tendsto (fun x : ℂ => 64 * C / r * ‖x‖) (𝓝[≠] 0) (𝓝 0) := by
        have h5 := (tendsto_norm_zero (E := ℂ)).const_mul (64 * C / r)
        rw [mul_zero] at h5
        exact h5.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ h4
      have h6 : ∀ᶠ x in 𝓝[≠] (0:ℂ), x ∈ ball (0 : ℂ) r :=
        mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr0)
      filter_upwards [h6, self_mem_nhdsWithin] with x hx hx0
      exact h1 x ⟨hx, hx0⟩
    exact tendsto_nhds_unique h2 h3
  have hα0 : ∀ p, α p 0 = 0 := fun p =>
    hzero (fun k => u1 k p) (α p) p (hα p).1 (hαu p) (fun k => hu1b k p)
  have hβ00 : ∀ p, β p 0 = 0 := fun p =>
    hzero (fun k => u2 k p) (β p) p (hβ p).1 (hβu p) (fun k => hu2b k p)
  -- the base derivative in the node coordinates
  set gp : (p : S) → BaseModel g n → ℂ × (Fin (Nc p).m → ℂ) := fun p y =>
    (Nc p).β (cb.symm y) with hgp
  have hgpω : ∀ p, ContDiffAt ℂ ω (gp p) s0 := by
    intro p
    have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm s0 :=
      hcbsω.contMDiffAt (cb.open_target.mem_nhds hs0t)
    have h3 : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin (Nc p).m → ℂ)) ω (Nc p).β
        (cb.symm s0) := by
      rw [hbb]
      exact (Nc p).holoβ.contMDiffAt ((Nc p).β.open_source.mem_nhds (hβ0 p).1)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp s0 h1)
  have hgpa : ∀ p k, gp p (s k) = (Nc p).β (a k) := fun p k => by
    simp only [hgp, hsymm]
  have hgpc : ∀ p k, gp p (s' k) = (Nc p).β (c k) := fun p k => by
    simp only [hgp, hs'symm]
  have hgq : ∀ p, Tendsto (fun k => (t (φ k))⁻¹ • (gp p (s' (φ k)) - gp p (s (φ k)))) atTop
      (𝓝 (fderiv ℂ (gp p) s0 v)) := fun p =>
    tendsto_quotient ((hgpω p).hasStrictFDerivAt le_top) (Eventually.of_forall fun k => htpos _)
      (hst.comp hφ.tendsto_atTop) (hs't.comp hφ.tendsto_atTop) hv
  set Wd : (p : S) → (Fin (Nc p).m → ℂ) := fun p => (fderiv ℂ (gp p) s0 v).2 with hWd'
  set vec : (p : S) → F.T → ℂ × ℂ × (Fin (Nc p).m → ℂ) := fun p z =>
    (α p ((Nc p).a z).1, β p ((Nc p).a z).2.1, Wd p) with hvec
  -- the limit in the node charts
  have hlimN : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ (p : S) (z : ℕ → F.T) (z0 : F.T),
      (∀ n, F.F.proj (z n) = a (φ (ψ n))) → Tendsto z atTop (𝓝 z0) → z0 ∈ Core p →
      (∀ᶠ n in atTop, z n ∈ (Nc p).a.source ∧ f (φ (ψ n)) (z n) ∈ (Nc p).a.source) ∧
      Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        ((Nc p).a (f (φ (ψ n)) (z n)) - (Nc p).a (z n))) atTop (𝓝 (vec p z0)) := by
    intro ψ hψ p z z0 hza hz hz0
    have hev : ∀ᶠ n in atTop, z n ∈ Core p := hz.eventually ((hCoreo p).mem_nhds hz0)
    have hx : Tendsto (fun n => (Nc p).a (z n)) atTop (𝓝 ((Nc p).a z0)) :=
      ((Nc p).a.continuousAt hz0.1).tendsto.comp hz
    have hfs : ∀ᶠ n in atTop, z n ∈ (Nc p).a.source ∧ f (φ (ψ n)) (z n) ∈ (Nc p).a.source :=
      hev.mono fun n hn => ⟨hn.1, hsrcN _ p _ hn.1 (hza n) (by linarith [(hCoreN p _ hn).2])⟩
    refine ⟨hfs, ?_⟩
    have hz0n := (hCoreN p z0 hz0).2
    have hxs : ‖((Nc p).a z0).1‖ < r := (norm_fst_le ((Nc p).a z0)).trans_lt hz0n
    have hys : ‖((Nc p).a z0).2.1‖ < r :=
      ((norm_fst_le ((Nc p).a z0).2).trans (norm_snd_le ((Nc p).a z0))).trans_lt hz0n
    -- coordinates of the points of the sequence
    have hco : ∀ n, z n ∈ Core p →
        ((Nc p).a (z n)).1 * ((Nc p).a (z n)).2.1 = τ p (φ (ψ n)) ∧
        ((Nc p).a (z n)).2.2 = om p (φ (ψ n)) ∧
        ‖((Nc p).a (z n)).1‖ < r ∧ ‖((Nc p).a (z n)).2.1‖ < r := by
      intro n hn
      have h1 := (Nc p).eq (z n) hn.1
      rw [hza n] at h1
      have h2 := (hCoreN p _ hn).2
      exact ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.snd h1).symm,
        (norm_fst_le ((Nc p).a (z n))).trans_lt h2,
        ((norm_fst_le ((Nc p).a (z n)).2).trans (norm_snd_le ((Nc p).a (z n)))).trans_lt h2⟩
    have hann' : ∀ n (x y : ℂ), x * y = τ p (φ (ψ n)) → x ≠ 0 → ‖x‖ < r → ‖y‖ < r →
        x ∈ neckAnnulus r (τ p (φ (ψ n))) ∧ τ p (φ (ψ n)) / x = y := by
      intro n x y hxy hx0 hxr hyr
      refine ⟨⟨?_, hxr⟩, ?_⟩
      · rw [← hxy, norm_mul, div_lt_iff₀ hr0]
        exact mul_lt_mul_of_pos_left hyr (norm_pos_iff.2 hx0)
      · rw [← hxy, mul_div_cancel_left₀ _ hx0]
    have h1 : Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (((Nc p).a (f (φ (ψ n)) (z n))).1 - ((Nc p).a (z n)).1)) atTop
        (𝓝 (α p ((Nc p).a z0).1)) := by
      refine tendsto_branch (K := 64 * C / r)
        (tendstoLocallyUniformlyOn_subseq (hαu p) hψ) (hα p).1.continuousOn (hα0 p)
        hx.fst_nhds hxs (hev.mono fun n hn => ?_) (hev.mono fun n hn hx0 => ?_)
      · refine hcancel _ _ _ ?_
        have hb := (hbounds _ p _ hn.1 (hza n) (hCoreN p _ hn).2).1
        exact hb.trans (le_of_eq (by ring))
      · obtain ⟨hxy, hom', hxr, hyr⟩ := hco n hn
        have h := (hann' n _ _ hxy hx0 hxr hyr).2
        have hzz : (Nc p).a.symm (((Nc p).a (z n)).1, τ p (φ (ψ n)) / ((Nc p).a (z n)).1,
            om p (φ (ψ n))) = z n := by
          rw [h, ← hom']
          exact (Nc p).a.left_inv hn.1
        show _ = (t (φ (ψ n)))⁻¹ • (_ - _)
        rw [hzz]
    have h3 : Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (((Nc p).a (f (φ (ψ n)) (z n))).2.1 - ((Nc p).a (z n)).2.1)) atTop
        (𝓝 (β p ((Nc p).a z0).2.1)) := by
      refine tendsto_branch (K := 64 * C / r)
        (tendstoLocallyUniformlyOn_subseq (hβu p) hψ) (hβ p).1.continuousOn (hβ00 p)
        hx.snd_nhds.fst_nhds hys (hev.mono fun n hn => ?_) (hev.mono fun n hn hy0 => ?_)
      · refine hcancel _ _ _ ?_
        have hb := (hbounds _ p _ hn.1 (hza n) (hCoreN p _ hn).2).2
        exact hb.trans (le_of_eq (by ring))
      · obtain ⟨hxy, hom', hxr, hyr⟩ := hco n hn
        have h := (hann' n _ _ (by rw [mul_comm]; exact hxy) hy0 hyr hxr).2
        have hzz : (Nc p).a.symm (τ p (φ (ψ n)) / ((Nc p).a (z n)).2.1, ((Nc p).a (z n)).2.1,
            om p (φ (ψ n))) = z n := by
          rw [h, ← hom']
          exact (Nc p).a.left_inv hn.1
        show _ = (t (φ (ψ n)))⁻¹ • (_ - _)
        rw [hzz]
    have h4 : Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (((Nc p).a (f (φ (ψ n)) (z n))).2.2 - ((Nc p).a (z n)).2.2)) atTop (𝓝 (Wd p)) := by
      have h5 := ((hgq p).comp hψ).snd_nhds
      refine h5.congr' ?_
      filter_upwards [hfs] with n hn
      have h6 := (Nc p).eq _ hn.1
      have h7 := (Nc p).eq _ hn.2
      rw [hza n] at h6
      rw [hfproj _ _ (hza n)] at h7
      show (t (φ (ψ n)))⁻¹ • ((gp p (s' (φ (ψ n)))).2 - (gp p (s (φ (ψ n)))).2) = _
      rw [hgpa, hgpc, h6, h7]
    exact h1.prod_mk_nhds (h3.prod_mk_nhds h4)
  -- the base displacement does not smooth the nodes
  have hT0 : ∀ p : S, fderiv ℂ (gp p) s0 v = (0, Wd p) := by
    intro p
    set x1 : ℂ := ((r/2 : ℝ) : ℂ) with hx1
    have hx1n : ‖x1‖ = r/2 := by
      rw [hx1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hx10 : x1 ≠ 0 := by
      intro h
      rw [h, norm_zero] at hx1n
      linarith
    have hx1r : ‖x1‖ < r := by rw [hx1n]; linarith
    set v0 : ℂ × ℂ × (Fin (Nc p).m → ℂ) := (x1, 0, 0) with hv0
    have hv0n : ‖v0‖ < r := by
      rw [hv0, norm_triple, norm_zero, norm_zero]
      exact max_lt hx1r (max_lt hr0 hr0)
    have hv0t : v0 ∈ (Nc p).a.target := hcolT p v0 hv0n.le
    set q0 : F.T := (Nc p).a.symm v0 with hq0
    have haq0 : (Nc p).a q0 = v0 := (Nc p).a.right_inv hv0t
    have hq0c : q0 ∈ Core p :=
      ⟨(Nc p).a.map_target hv0t, by
        show (Nc p).a q0 ∈ ball 0 r
        rw [haq0]; exact mem_ball_zero_iff.2 hv0n⟩
    have hyr : ∀ k, ‖τ p k / x1‖ < r := by
      intro k
      rw [norm_div, hx1n, div_lt_iff₀ (by positivity)]
      have h1 := (haVn p k).2.1
      have h3 : r ^ 2 / 4 ≤ r * (r / 2) := by nlinarith
      linarith
    set z : ℕ → F.T := fun k => (Nc p).a.symm (x1, τ p (φ k) / x1, om p (φ k)) with hz
    have hzp := fun k => hpoint p (φ k) x1 (τ p (φ k) / x1) (mul_div_cancel₀ _ hx10) hx1r (hyr _)
    have hzt : Tendsto z atTop (𝓝 q0) := by
      have h1 : Tendsto (fun k => (x1, τ p (φ k) / x1, om p (φ k))) atTop (𝓝 v0) := by
        have h3 : Tendsto (fun k => τ p (φ k) / x1) atTop (𝓝 0) := by
          have h4 := ((hτt p).comp hφ.tendsto_atTop).div_const x1
          rwa [zero_div] at h4
        exact tendsto_const_nhds.prod_mk_nhds
          (h3.prod_mk_nhds ((homt p).comp hφ.tendsto_atTop))
      exact ((Nc p).a.continuousAt_symm hv0t).tendsto.comp h1
    obtain ⟨hfs, hlim⟩ := hlimN id tendsto_id p z q0 (fun k => (hzp k).2.1) hzt hq0c
    have hx : Tendsto (fun k => (Nc p).a (z k)) atTop (𝓝 v0) := by
      rw [← haq0]
      exact ((Nc p).a.continuousAt hq0c.1).tendsto.comp hzt
    have hy : Tendsto (fun k => (Nc p).a (f (φ k) (z k))) atTop (𝓝 v0) :=
      tendsto_of_quotient (t := fun k => t (φ k)) (fun k => htpos _)
        (htt.comp hφ.tendsto_atTop) hx hlim
    obtain ⟨DM, hDM, hDMa⟩ := hasStrictFDerivAt_nodeMap v0
    have h1 := tendsto_quotient hDM (t := fun k => t (φ k)) (Eventually.of_forall fun k => htpos _)
      hx hy hlim
    have h3 : Tendsto (fun k => (t (φ k))⁻¹ • (gp p (s' (φ k)) - gp p (s (φ k)))) atTop
        (𝓝 (DM (vec p q0))) := by
      refine h1.congr' ?_
      filter_upwards [hfs] with k hk
      have h6 := (Nc p).eq _ hk.1
      have h7 := (Nc p).eq _ hk.2
      rw [(hzp k).2.1] at h6
      simp only [id_eq] at h7
      rw [hfproj _ _ (hzp k).2.1] at h7
      rw [hgpa, hgpc, h6, h7]
    rw [tendsto_nhds_unique (hgq p) h3, hDMa]
    refine Prod.ext ?_ rfl
    show v0.1 * (vec p q0).2.1 + v0.2.1 * (vec p q0).1 = 0
    have h8 : (vec p q0).2.1 = 0 := by
      show β p ((Nc p).a q0).2.1 = 0
      rw [haq0]
      exact hβ00 p
    rw [h8, hv0]
    show x1 * 0 + 0 * (vec p q0).1 = 0
    rw [mul_zero, zero_mul, add_zero]
  -- the limit in the outer charts
  have hlimA : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ i (p : ℕ → F.T) (p0 : F.T),
      (∀ n, F.F.proj (p n) = a (φ (ψ n))) → Tendsto p atTop (𝓝 p0) → p0 ∈ (chart i).source →
      ‖(chart i p0).2‖ < 7/4 →
      (∀ᶠ n in atTop, p n ∈ (chart i).source ∧ p n ∈ KI i) ∧
      Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (chart i (f (φ (ψ n)) (p n)) - chart i (p n))) atTop
        (𝓝 (v, A i (chart i p0).2)) := by
    intro ψ hψ i p p0 hpa hp hp0 hw0
    have hΦ : Tendsto (fun n => chart i (p n)) atTop (𝓝 (chart i p0)) :=
      ((chart i).continuousAt hp0).tendsto.comp hp
    have hws : Tendsto (fun n => (chart i (p n)).2) atTop (𝓝 (chart i p0).2) := hΦ.snd_nhds
    have hev : ∀ᶠ n in atTop, p n ∈ (chart i).source ∧ ‖(chart i (p n)).2‖ < 7/4 :=
      (hp.eventually ((chart i).open_source.mem_nhds hp0)).and
        (hws.norm.eventually_lt_const hw0)
    have hid : ∀ n, p n ∈ (chart i).source → ‖(chart i (p n)).2‖ < 7/4 →
        (chart i (p n)).2 ∈ closedBall (0 : ℂ) (5/2) ∧
        (chart i).symm (s (φ (ψ n)), (chart i (p n)).2) = p n := by
      intro n hn hw
      refine ⟨by rw [mem_closedBall_zero_iff]; linarith, ?_⟩
      have h1 : chart i (p n) = (s (φ (ψ n)), (chart i (p n)).2) :=
        Prod.ext (by rw [(hbase0 i (p n) hn).2, hpa]) rfl
      rw [← h1, (chart i).left_inv hn]
    refine ⟨hev.mono fun n hn => ⟨hn.1, ?_⟩, ?_⟩
    · obtain ⟨h1, h3⟩ := hid n hn.1 hn.2
      exact ⟨(s (φ (ψ n)), (chart i (p n)).2), ⟨hsρ _, h1⟩, h3⟩
    have hqlim : Tendsto (fun n => q (φ (ψ n)) i (chart i (p n)).2) atTop
        (𝓝 (A i (chart i p0).2)) := by
      have hu' : TendstoUniformlyOn (fun n => q (φ (ψ n)) i) (A i) atTop (closedBall 0 (7/4)) :=
        fun U hU => hψ.eventually (hAu i U hU)
      refine hu'.tendsto_comp ((hA i).1.continuousOn.continuousAt
        (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (by linarith)))).continuousWithinAt
        (tendsto_nhdsWithin_iff.2 ⟨hws, hev.mono fun n hn => ?_⟩)
      exact mem_closedBall_zero_iff.2 hn.2.le
    refine ((hv.comp hψ).prod_mk_nhds hqlim).congr' ?_
    filter_upwards [hev] with n hn
    obtain ⟨h1, h3⟩ := hid n hn.1 hn.2
    obtain ⟨-, h5, -⟩ := hQ (φ (ψ n)) i _ h1
    rw [h3] at h5
    have h6 : chart i (p n) = (s (φ (ψ n)), (chart i (p n)).2) :=
      Prod.ext (by rw [(hbase0 i (p n) hn.1).2, hpa]) rfl
    have h7 : chart i (f (φ (ψ n)) (p n)) - chart i (p n) =
        (s' (φ (ψ n)) - s (φ (ψ n)),
          h (φ (ψ n)) i (chart i (p n)).2 - (chart i (p n)).2) := by
      rw [h5]
      exact congrArg (fun y => (s' (φ (ψ n)), h (φ (ψ n)) i (chart i (p n)).2) - y) h6
    rw [h7]
    rfl
  have htrans : ∀ i j (p : F.T), p ∈ (chart i).source → p ∈ (chart j).source →
      ContDiffAt ℂ ω (fun y => chart j ((chart i).symm y)) (chart i p) := by
    intro i j p hi hj
    have h1 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω (chart i).symm
        (chart i p) :=
      (hhs i).contMDiffAt ((chart i).open_target.mem_nhds ((chart i).map_source hi))
    have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (chart j)
        ((chart i).symm (chart i p)) := by
      rw [(chart i).left_inv hi]
      exact (hh j).contMDiffAt ((chart j).open_source.mem_nhds hj)
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp _ h1)
  have hlimB : ∀ (ψ : ℕ → ℕ), Tendsto ψ atTop atTop → ∀ i j (p : ℕ → F.T) (p0 : F.T)
      (X : BaseModel g n × ℂ), (∀ n, F.F.proj (p n) = a (φ (ψ n))) → Tendsto p atTop (𝓝 p0) →
      p0 ∈ (chart i).source → p0 ∈ (chart j).source → ‖(chart i p0).2‖ < 7/4 →
      Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (chart i (f (φ (ψ n)) (p n)) - chart i (p n))) atTop (𝓝 X) →
      Tendsto (fun n => (t (φ (ψ n)))⁻¹ •
        (chart j (f (φ (ψ n)) (p n)) - chart j (p n))) atTop
        (𝓝 (fderiv ℂ (fun y => chart j ((chart i).symm y)) (chart i p0) X)) := by
    intro ψ hψ i j p p0 X hpa hp hi hj hw hX
    have hKn := (hlimA ψ hψ i p p0 hpa hp hi hw).1
    have hx : Tendsto (fun n => chart i (p n)) atTop (𝓝 (chart i p0)) :=
      ((chart i).continuousAt hi).tendsto.comp hp
    have htn : Tendsto (fun n => t (φ (ψ n))) atTop (𝓝 0) :=
      htt.comp (hφ.tendsto_atTop.comp hψ)
    have hy : Tendsto (fun n => chart i (f (φ (ψ n)) (p n))) atTop (𝓝 (chart i p0)) :=
      tendsto_of_quotient (t := fun n => t (φ (ψ n))) (fun n => htpos _) htn hx hX
    have hfs : ∀ᶠ n in atTop, f (φ (ψ n)) (p n) ∈ (chart i).source :=
      hKn.mono fun n hn => (hnear _ i _ hn.2 (hpa n)).1
    have hfp : Tendsto (fun n => f (φ (ψ n)) (p n)) atTop (𝓝 p0) := by
      have h1 := ((chart i).continuousAt_symm ((chart i).map_source hi)).tendsto.comp hy
      rw [(chart i).left_inv hi] at h1
      exact h1.congr' (hfs.mono fun n hn => (chart i).left_inv hn)
    have hfsj : ∀ᶠ n in atTop, f (φ (ψ n)) (p n) ∈ (chart j).source :=
      hfp.eventually ((chart j).open_source.mem_nhds hj)
    have hpj : ∀ᶠ n in atTop, p n ∈ (chart j).source :=
      hp.eventually ((chart j).open_source.mem_nhds hj)
    refine (tendsto_quotient ((htrans i j p0 hi hj).hasStrictFDerivAt le_top)
      (Eventually.of_forall fun n => htpos _) hx hy hX).congr' ?_
    filter_upwards [hKn, hfs] with n hn hn'
    show (t (φ (ψ n)))⁻¹ • (chart j ((chart i).symm (chart i (f (φ (ψ n)) (p n)))) -
      chart j ((chart i).symm (chart i (p n)))) = _
    rw [(chart i).left_inv hn', (chart i).left_inv hn.1]
  have hseq : ∀ i (p0 : F.T), F.F.proj p0 = b → p0 ∈ (chart i).source →
      ‖(chart i p0).2‖ < 7/4 →
      ∃ p : ℕ → F.T, (∀ n, F.F.proj (p n) = a (φ n)) ∧ Tendsto p atTop (𝓝 p0) := by
    intro i p0 hb0 hp0 hw0
    have hΦ0 : chart i p0 = (s0, (chart i p0).2) :=
      Prod.ext (by rw [(hbase0 i p0 hp0).2, hb0]) rfl
    have hw5 : (chart i p0).2 ∈ closedBall (0 : ℂ) (5/2) := by
      rw [mem_closedBall_zero_iff]; linarith
    refine ⟨fun n => (chart i).symm (s (φ n), (chart i p0).2),
      fun n => (hP _ i _ hw5).2.2.1, ?_⟩
    have h1 := ((chart i).continuousAt_symm ((chart i).map_source hp0)).tendsto
    rw [(chart i).left_inv hp0] at h1
    have h3 : Tendsto (fun n => (s (φ n), (chart i p0).2)) atTop (𝓝 (chart i p0)) := by
      have h4 := (hst.comp hφ.tendsto_atTop).prod_mk_nhds
        (tendsto_const_nhds (x := (chart i p0).2) (f := atTop (α := ℕ)))
      rw [← hΦ0] at h4
      exact h4
    exact h1.comp h3
  set V' : Fin mm → F.T → BaseModel g n × ℂ := fun i p => (v, A i (chart i p).2) with hV'
  have hover : ∀ i j (p0 : F.T), F.F.proj p0 = b → p0 ∈ (chart i).source →
      ‖(chart i p0).2‖ < 7/4 → p0 ∈ (chart j).source → ‖(chart j p0).2‖ < 7/4 →
      V' j p0 = fderiv ℂ (fun y => chart j ((chart i).symm y)) (chart i p0) (V' i p0) := by
    intro i j p0 hb0 hi hwi hj hwj
    obtain ⟨p, hpa, hp⟩ := hseq i p0 hb0 hi hwi
    have h1 := (hlimA id tendsto_id i p p0 hpa hp hi hwi).2
    have h3 := hlimB id tendsto_id i j p p0 _ hpa hp hi hj hwi h1
    have h4 := (hlimA id tendsto_id j p p0 hpa hp hj hwj).2
    exact tendsto_nhds_unique h4 h3
  set dS : Fin mm → F.T → BaseModel g n × ℂ → TotalModel g n := fun i p X =>
    mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart i).symm (chart i p) X
    with hdSdef
  have hdS : ∀ i (p : F.T), p ∈ (chart i).source →
      HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart i).symm (chart i p)
        (mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart i).symm
          (chart i p)) := fun i p hp =>
    (((hhs i).contMDiffAt ((chart i).open_target.mem_nhds
      ((chart i).map_source hp))).mdifferentiableAt le_top).hasMFDerivAt
  have hind : ∀ i j (p : F.T), F.F.proj p = b → p ∈ (chart i).source →
      ‖(chart i p).2‖ < 7/4 → p ∈ (chart j).source → ‖(chart j p).2‖ < 7/4 →
      dS j p (V' j p) = dS i p (V' i p) := by
    intro i j p hb0 hi hwi hj hwj
    rw [hover i j p hb0 hi hwi hj hwj]
    set κ : BaseModel g n × ℂ → BaseModel g n × ℂ := fun y => chart j ((chart i).symm y)
      with hκ
    set x0 := chart i p with hx0
    have hκd : DifferentiableAt ℂ κ x0 := (htrans i j p hi hj).differentiableAt le_top
    have hκ0 : κ x0 = chart j p := by
      show chart j ((chart i).symm (chart i p)) = _
      rw [(chart i).left_inv hi]
    have hj' : HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart j).symm (κ x0)
        (mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart j).symm
          (chart j p)) := by
      rw [hκ0]; exact hdS j p hj
    have hcm := hj'.comp x0 hκd.hasFDerivAt.hasMFDerivAt
    have heq : ((chart j).symm ∘ κ) =ᶠ[𝓝 x0] (chart i).symm := by
      have h1 : ∀ᶠ y in 𝓝 x0, (chart i).symm y ∈ (chart j).source := by
        refine ((chart i).continuousAt_symm ((chart i).map_source hi)).preimage_mem_nhds
          ((chart j).open_source.mem_nhds ?_)
        rw [(chart i).left_inv hi]; exact hj
      filter_upwards [h1] with y hy
      exact (chart j).left_inv hy
    have huu := hasMFDerivAt_unique (hcm.congr_of_eventuallyEq heq.symm) (hdS i p hi)
    exact congrArg (fun L : BaseModel g n × ℂ →L[ℂ] TotalModel g n => L (V' i p)) huu
  -- the node formula for the vector field
  set ξn : (p : S) → F.T → TotalModel g n := fun p z =>
    mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) 𝓘(ℂ, TotalModel g n) (Nc p).a.symm ((Nc p).a z)
      (vec p z) with hξn
  have hdN : ∀ (p : S) (z : F.T), z ∈ (Nc p).a.source →
      HasMFDerivAt 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) 𝓘(ℂ, TotalModel g n) (Nc p).a.symm
        ((Nc p).a z)
        (mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) 𝓘(ℂ, TotalModel g n) (Nc p).a.symm
          ((Nc p).a z)) := fun p z hz =>
    ((((Nc p).holo_symm).contMDiffAt ((Nc p).a.open_target.mem_nhds
      ((Nc p).a.map_source hz))).mdifferentiableAt le_top).hasMFDerivAt
  have htransfer : ∀ i (p : S) (z0 : F.T), F.F.proj z0 = b → z0 ∈ Core p →
      z0 ∈ (chart i).source → ‖(chart i z0).2‖ < 7/4 → ξn p z0 = dS i z0 (V' i z0) := by
    intro i p z0 hb0 hzp hi hwi
    obtain ⟨z, hza, hz⟩ := hseq i z0 hb0 hi hwi
    have h1 := (hlimA id tendsto_id i z z0 hza hz hi hwi).2
    obtain ⟨hfs, h3⟩ := hlimN id tendsto_id p z z0 hza hz hzp
    set x0 := chart i z0 with hx0
    have hx0t : x0 ∈ (chart i).target := (chart i).map_source hi
    set Ψ : BaseModel g n × ℂ → ℂ × ℂ × (Fin (Nc p).m → ℂ) := fun y =>
      (Nc p).a ((chart i).symm y) with hΨ
    have hΨω : ContDiffAt ℂ ω Ψ x0 := by
      have h4 : ContMDiffAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) ω (chart i).symm x0 :=
        (hhs i).contMDiffAt ((chart i).open_target.mem_nhds hx0t)
      have h5 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) ω (Nc p).a
          ((chart i).symm x0) := by
        rw [hx0, (chart i).left_inv hi]
        exact (Nc p).holo.contMDiffAt ((Nc p).a.open_source.mem_nhds hzp.1)
      exact contMDiffAt_iff_contDiffAt.mp (h5.comp x0 h4)
    have hx : Tendsto (fun n => chart i (z n)) atTop (𝓝 x0) :=
      ((chart i).continuousAt hi).tendsto.comp hz
    have htn : Tendsto (fun n => t (φ n)) atTop (𝓝 0) := htt.comp hφ.tendsto_atTop
    have hy : Tendsto (fun n => chart i (f (φ n) (z n))) atTop (𝓝 x0) :=
      tendsto_of_quotient (t := fun n => t (φ n)) (fun n => htpos _) htn hx h1
    have h6 := tendsto_quotient (hΨω.hasStrictFDerivAt le_top) (t := fun n => t (φ n))
      (Eventually.of_forall fun n => htpos _) hx hy h1
    have hKn := (hlimA id tendsto_id i z z0 hza hz hi hwi).1
    have h7 : Tendsto (fun n => (t (φ n))⁻¹ • ((Nc p).a (f (φ n) (z n)) - (Nc p).a (z n))) atTop
        (𝓝 (fderiv ℂ Ψ x0 (V' i z0))) := by
      refine h6.congr' ?_
      filter_upwards [hKn] with n hn
      show (t (φ n))⁻¹ • ((Nc p).a ((chart i).symm (chart i (f (φ n) (z n)))) -
        (Nc p).a ((chart i).symm (chart i (z n)))) = _
      rw [(chart i).left_inv (hnear _ i _ hn.2 (hza n)).1, (chart i).left_inv hn.1]
    have h8 : fderiv ℂ Ψ x0 (V' i z0) = vec p z0 := tendsto_nhds_unique h7 h3
    have hΨ0 : Ψ x0 = (Nc p).a z0 := by
      show (Nc p).a ((chart i).symm (chart i z0)) = _
      rw [(chart i).left_inv hi]
    have hj' : HasMFDerivAt 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) 𝓘(ℂ, TotalModel g n) (Nc p).a.symm
        (Ψ x0) (mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) 𝓘(ℂ, TotalModel g n) (Nc p).a.symm
          ((Nc p).a z0)) := by
      rw [hΨ0]; exact hdN p z0 hzp.1
    have hcm := hj'.comp x0 (hΨω.differentiableAt le_top).hasFDerivAt.hasMFDerivAt
    have heq : ((Nc p).a.symm ∘ Ψ) =ᶠ[𝓝 x0] (chart i).symm := by
      have h9 : ∀ᶠ y in 𝓝 x0, (chart i).symm y ∈ (Nc p).a.source := by
        refine ((chart i).continuousAt_symm hx0t).preimage_mem_nhds
          ((Nc p).a.open_source.mem_nhds ?_)
        rw [hx0, (chart i).left_inv hi]; exact hzp.1
      filter_upwards [h9] with y hy
      exact (Nc p).a.left_inv hy
    have huu := hasMFDerivAt_unique (hcm.congr_of_eventuallyEq heq.symm) (hdS i z0 hi)
    have h10 := congrArg (fun L : BaseModel g n × ℂ →L[ℂ] TotalModel g n => L (V' i z0)) huu
    show mfderiv 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) 𝓘(ℂ, TotalModel g n) (Nc p).a.symm
      ((Nc p).a z0) (vec p z0) = _
    rw [← h8]
    exact h10
  have hcovF : ∀ z, F.F.proj z = b → (¬∃ p, z ∈ Core p) →
      ∃ i, z ∈ (chart i).source ∧ ‖(chart i z).2‖ < 1 := by
    intro z hz h
    refine hcovK z ⟨hz, fun h' => h ?_⟩
    obtain ⟨p, hp⟩ := mem_iUnion.1 h'
    exact ⟨p, hp.1, ball_subset_ball (by linarith) hp.2⟩
  choose ch hch using hcovF
  set Ξ : F.T → TotalModel g n := fun z =>
    if h : ∃ p, z ∈ Core p then ξn h.choose z
    else if hz : F.F.proj z = b then dS (ch z hz h) z (V' (ch z hz h) z) else 0 with hΞ
  have hXn : ∀ (p : S) z, z ∈ Core p → Ξ z = ξn p z := by
    intro p z hz
    have h : ∃ p, z ∈ Core p := ⟨p, hz⟩
    have h1 : h.choose = p := hdisj _ _ z h.choose_spec hz
    simp only [hΞ, dif_pos h]
    rw [h1]
  have hXt : ∀ j (z : F.T), F.F.proj z = b → z ∈ (chart j).source →
      ‖(chart j z).2‖ < 7/4 → Ξ z = dS j z (V' j z) := by
    intro j z hz hj hwj
    by_cases h : ∃ p, z ∈ Core p
    · obtain ⟨p, hp⟩ := h
      rw [hXn p z hp]
      exact htransfer j p z hz hp hj hwj
    · simp only [hΞ, dif_neg h, dif_pos hz]
      exact hind j (ch z hz h) z hz hj hwj (hch z hz h).1 (by linarith [(hch z hz h).2])
  set N : (F.geom.norm b).surface.carrier → F.T := fun z => ((F.geom.norm b).ν z).val with hN
  have hNb : ∀ z, F.F.proj (N z) = b := fun z => ((F.geom.norm b).ν z).2
  have hNω : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω N := F.holNorm b
  refine ⟨v, fun z => Ξ (N z), ?_, ?_, ?_, ?_, ?_⟩
  · intro z0
    by_cases hcore : ∃ p, N z0 ∈ Core p
    · obtain ⟨p, hp⟩ := hcore
      have hO : ∀ᶠ z in 𝓝 z0, N z ∈ Core p :=
        hNω.continuous.continuousAt.preimage_mem_nhds ((hCoreo p).mem_nhds hp)
      set G : (F.geom.norm b).surface.carrier → ℂ × ℂ × (Fin (Nc p).m → ℂ) :=
        fun z => (Nc p).a (N z) with hG
      have hGω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) ω G z0 :=
        ((Nc p).holo.contMDiffAt ((Nc p).a.open_source.mem_nhds hp.1)).comp z0 (hNω z0)
      have hxω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (G z).1) z0 :=
        (ContinuousLinearMap.fst ℂ ℂ (ℂ × (Fin (Nc p).m → ℂ))).contMDiff.contMDiffAt.comp z0 hGω
      have hyω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (G z).2.1) z0 :=
        ((ContinuousLinearMap.fst ℂ ℂ (Fin (Nc p).m → ℂ)).comp
          (ContinuousLinearMap.snd ℂ ℂ (ℂ × (Fin (Nc p).m → ℂ)))).contMDiff.contMDiffAt.comp
          z0 hGω
      have hpn := (hCoreN p _ hp).2
      have hxm : (G z0).1 ∈ ball (0 : ℂ) r :=
        mem_ball_zero_iff.2 ((norm_fst_le (G z0)).trans_lt hpn)
      have hym : (G z0).2.1 ∈ ball (0 : ℂ) r :=
        mem_ball_zero_iff.2 (((norm_fst_le (G z0).2).trans (norm_snd_le (G z0))).trans_lt hpn)
      have hαω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (α p) (G z0).1 :=
        (((hα p).1.analyticAt (isOpen_ball.mem_nhds hxm)).contDiffAt).contMDiffAt
      have hβω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (β p) (G z0).2.1 :=
        (((hβ p).1.analyticAt (isOpen_ball.mem_nhds hym)).contDiffAt).contMDiffAt
      have hXω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) ω
          (fun z => (α p (G z).1, β p (G z).2.1, Wd p)) z0 :=
        (hαω.comp z0 hxω).prod_mk_space ((hβω.comp z0 hyω).prod_mk_space contMDiffAt_const)
      have hTB : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ))).tangent ω
          (fun z => (⟨G z, (α p (G z).1, β p (G z).2.1, Wd p)⟩ :
            TangentBundle 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ))
              (ℂ × ℂ × (Fin (Nc p).m → ℂ)))) z0 := by
        rw [Bundle.contMDiffAt_totalSpace]
        refine ⟨hGω, ?_⟩
        simp only [trivializationAt_model_space_apply]
        exact hXω
      have hT := (Nc p).holo_symm.contMDiffOn_tangentMapWithin (m := ω) le_top
        (Nc p).a.open_target.uniqueMDiffOn
      have hmem : (⟨G z0, (α p (G z0).1, β p (G z0).2.1, Wd p)⟩ :
          TangentBundle 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) (ℂ × ℂ × (Fin (Nc p).m → ℂ))) ∈
          Bundle.TotalSpace.proj ⁻¹' (Nc p).a.target := (Nc p).a.map_source hp.1
      have hTat := hT.contMDiffAt
        (((Nc p).a.open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hmem)
      refine (hTat.comp z0 hTB).congr_of_eventuallyEq ?_
      filter_upwards [hO] with z hz
      show (⟨N z, Ξ (N z)⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T) =
        tangentMapWithin 𝓘(ℂ, ℂ × ℂ × (Fin (Nc p).m → ℂ)) 𝓘(ℂ, TotalModel g n) (Nc p).a.symm
          (Nc p).a.target ⟨G z, (α p (G z).1, β p (G z).2.1, Wd p)⟩
      unfold tangentMapWithin
      rw [mfderivWithin_of_isOpen (Nc p).a.open_target ((Nc p).a.map_source hz.1)]
      refine Bundle.TotalSpace.ext ((Nc p).a.left_inv hz.1).symm (heq_of_eq ?_)
      exact hXn p (N z) hz
    · obtain ⟨hi, hw⟩ := hch (N z0) (hNb z0) hcore
      set i := ch (N z0) (hNb z0) hcore with hi_def
      have hO : ∀ᶠ z in 𝓝 z0, N z ∈ (chart i).source ∧ ‖(chart i (N z)).2‖ < 1 := by
        have h1 : ∀ᶠ z in 𝓝 z0, N z ∈ (chart i).source :=
          hNω.continuous.continuousAt.preimage_mem_nhds ((chart i).open_source.mem_nhds hi)
        have hcn : ContinuousAt (fun z => (chart i (N z)).2) z0 :=
          (((chart i).continuousAt hi).comp hNω.continuous.continuousAt).snd
        exact h1.and (hcn.norm.eventually_lt_const hw)
      set G : (F.geom.norm b).surface.carrier → BaseModel g n × ℂ := fun z => chart i (N z) with hG
      have hGω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω G z0 :=
        ((hh i).contMDiffAt ((chart i).open_source.mem_nhds hi)).comp z0 (hNω z0)
      have hwω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun z => (G z).2) z0 :=
        ((contDiff_snd (𝕜 := ℂ) (E := BaseModel g n) (F := ℂ) (n := ω)).contMDiff.contMDiffAt).comp
          z0 hGω
      have hAω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (A i) (G z0).2 := by
        have hwm : (G z0).2 ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 (lt_trans hw (by norm_num))
        exact (((hA i).1.analyticAt (isOpen_ball.mem_nhds hwm)).contDiffAt).contMDiffAt
      have hXω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, BaseModel g n × ℂ) ω (fun z => (v, A i (G z).2)) z0 :=
        contMDiffAt_const.prod_mk_space (hAω.comp z0 hwω)
      have hTB : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, BaseModel g n × ℂ)).tangent ω
          (fun z => (⟨G z, (v, A i (G z).2)⟩ :
            TangentBundle 𝓘(ℂ, BaseModel g n × ℂ) (BaseModel g n × ℂ))) z0 := by
        rw [Bundle.contMDiffAt_totalSpace]
        refine ⟨hGω, ?_⟩
        simp only [trivializationAt_model_space_apply]
        exact hXω
      have hT := (hhs i).contMDiffOn_tangentMapWithin (m := ω) le_top
        (chart i).open_target.uniqueMDiffOn
      have hmem : (⟨G z0, (v, A i (G z0).2)⟩ :
          TangentBundle 𝓘(ℂ, BaseModel g n × ℂ) (BaseModel g n × ℂ)) ∈
          Bundle.TotalSpace.proj ⁻¹' (chart i).target := (chart i).map_source hi
      have hTat := hT.contMDiffAt
        (((chart i).open_target.preimage (FiberBundle.continuous_proj _ _)).mem_nhds hmem)
      refine (hTat.comp z0 hTB).congr_of_eventuallyEq ?_
      filter_upwards [hO] with z hz
      show (⟨N z, Ξ (N z)⟩ : TangentBundle 𝓘(ℂ, TotalModel g n) F.T) =
        tangentMapWithin 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart i).symm
          (chart i).target ⟨G z, (v, A i (G z).2)⟩
      unfold tangentMapWithin
      rw [mfderivWithin_of_isOpen (chart i).open_target ((chart i).map_source hz.1)]
      refine Bundle.TotalSpace.ext ((chart i).left_inv hz.1).symm (heq_of_eq ?_)
      exact hXt i (N z) (hNb z) hz.1 (lt_trans hz.2 (by norm_num))
  · intro z z' hz
    show Ξ (N z) = Ξ (N z')
    have : N z = N z' := congrArg Subtype.val hz
    rw [this]
  · intro z
    have hcs : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb.symm s0
        (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
      refine ⟨cb.continuousAt_symm hs0t, ?_⟩
      simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        range_id, hasFDerivWithinAt_univ, chartAt_self_eq, PartialHomeomorph.refl_partialEquiv,
        PartialEquiv.refl_source, PartialHomeomorph.singletonChartedSpace_chartAt_eq,
        PartialHomeomorph.refl_apply, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        CompTriple.comp_eq, Function.comp_id, id_eq, hbb]
      refine (hasFDerivAt_id s0).congr_of_eventuallyEq ?_
      filter_upwards [cb.open_target.mem_nhds hs0t] with y hy
      exact cb.right_inv hy
    set p := N z with hp
    have hpb : F.F.proj p = b := hNb z
    by_cases hcore : ∃ q, p ∈ Core q
    · obtain ⟨q, hq⟩ := hcore
      have hXip : Ξ p = ξn q p := hXn q p hq
      set x0 := (Nc q).a p with hx0
      have hx0t : x0 ∈ (Nc q).a.target := (Nc q).a.map_source hq.1
      set M2 : ℂ × ℂ × (Fin (Nc q).m → ℂ) → ℂ × (Fin (Nc q).m → ℂ) :=
        fun w => (w.1 * w.2.1, w.2.2) with hM2
      obtain ⟨DM, hDM, hDMa⟩ := hasStrictFDerivAt_nodeMap x0
      have hM20 : M2 x0 = gp q s0 := by
        show (x0.1 * x0.2.1, x0.2.2) = (Nc q).β (cb.symm s0)
        rw [hbb, ← hpb]
        exact ((Nc q).eq p hq.1).symm
      have hM2t : M2 x0 ∈ (Nc q).β.target := by
        have h1 := (Nc q).β.map_source (hβ0 q).1
        rw [hM20]
        show (Nc q).β (cb.symm s0) ∈ (Nc q).β.target
        rw [hbb]
        exact h1
      have hβs : HasMFDerivAt 𝓘(ℂ, ℂ × (Fin (Nc q).m → ℂ)) 𝓘(ℂ, BaseModel g n) (Nc q).β.symm
          (M2 x0) (mfderiv 𝓘(ℂ, ℂ × (Fin (Nc q).m → ℂ)) 𝓘(ℂ, BaseModel g n) (Nc q).β.symm
            (M2 x0)) :=
        ((((Nc q).holoβ_symm).contMDiffAt
          ((Nc q).β.open_target.mem_nhds hM2t)).mdifferentiableAt le_top).hasMFDerivAt
      have heq : (F.F.proj ∘ (Nc q).a.symm) =ᶠ[𝓝 x0] ((Nc q).β.symm ∘ M2) := by
        filter_upwards [(Nc q).a.open_target.mem_nhds hx0t] with y hy
        obtain ⟨h1, h3⟩ := (Nc q).proj_symm hy
        show F.F.proj ((Nc q).a.symm y) = (Nc q).β.symm (y.1 * y.2.1, y.2.2)
        rw [← h3, (Nc q).β.left_inv h1]
      have hdp : HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
          ((Nc q).a.symm x0)
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p) := by
        rw [(Nc q).a.left_inv hq.1]
        exact ((F.hol p).mdifferentiableAt le_top).hasMFDerivAt
      have h1 := hdp.comp x0 (hdN q p hq.1)
      have h3 := hβs.comp x0 hDM.hasFDerivAt.hasMFDerivAt
      have huu := hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm) h3
      have h5 := congrArg (fun L : ℂ × ℂ × (Fin (Nc q).m → ℂ) →L[ℂ] BaseModel g n => L (vec q p)) huu
      have hDMv : DM (vec q p) = fderiv ℂ (gp q) s0 v := by
        rw [hDMa, hT0 q]
        refine Prod.ext ?_ rfl
        show x0.1 * (vec q p).2.1 + x0.2.1 * (vec q p).1 = 0
        have hxy : x0.1 * x0.2.1 = 0 := by
          have h6 := congrArg Prod.fst ((Nc q).eq p hq.1)
          rw [hpb, (hβ0 q).2] at h6
          exact h6.symm
        have hv1' : (vec q p).1 = α q x0.1 := rfl
        have hv2' : (vec q p).2.1 = β q x0.2.1 := rfl
        rw [hv1', hv2']
        rcases mul_eq_zero.1 hxy with h | h
        · rw [h, hα0, zero_mul, mul_zero, add_zero]
        · rw [h, hβ00, mul_zero, zero_mul, add_zero]
      -- the composite with `β ∘ cb.symm` is `cb.symm`
      have hgd : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin (Nc q).m → ℂ)) (gp q) s0
          (fderiv ℂ (gp q) s0) :=
        ((hgpω q).differentiableAt le_top).hasFDerivAt.hasMFDerivAt
      have hβs' : HasMFDerivAt 𝓘(ℂ, ℂ × (Fin (Nc q).m → ℂ)) 𝓘(ℂ, BaseModel g n) (Nc q).β.symm
          (gp q s0) (mfderiv 𝓘(ℂ, ℂ × (Fin (Nc q).m → ℂ)) 𝓘(ℂ, BaseModel g n) (Nc q).β.symm
            (M2 x0)) := by
        rw [← hM20]; exact hβs
      have h7 := hβs'.comp s0 hgd
      have heq2 : ((Nc q).β.symm ∘ gp q) =ᶠ[𝓝 s0] cb.symm := by
        have h8 : ∀ᶠ y in 𝓝 s0, cb.symm y ∈ (Nc q).β.source := by
          refine (cb.continuousAt_symm hs0t).preimage_mem_nhds
            ((Nc q).β.open_source.mem_nhds ?_)
          rw [hbb]; exact (hβ0 q).1
        filter_upwards [h8] with y hy
        exact (Nc q).β.left_inv hy
      have huu2 := hasMFDerivAt_unique (h7.congr_of_eventuallyEq heq2.symm) hcs
      have h9 := congrArg (fun L : BaseModel g n →L[ℂ] BaseModel g n => L v) huu2
      show (show BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p (Ξ p)) = v
      rw [hXip]
      refine h5.trans ?_
      show mfderiv 𝓘(ℂ, ℂ × (Fin (Nc q).m → ℂ)) 𝓘(ℂ, BaseModel g n) (Nc q).β.symm (M2 x0)
        (DM (vec q p)) = v
      rw [hDMv]
      exact h9
    · obtain ⟨hi, hw⟩ := hch p hpb hcore
      set i := ch p hpb hcore with hi_def
      have hXip : Ξ p = dS i p (V' i p) := hXt i p hpb hi (lt_trans hw (by norm_num))
      set x0 := chart i p with hx0
      have hx0s : x0.1 = s0 := by rw [hx0, (hbase0 i p hi).2, hpb]
      have hx0t : x0 ∈ (chart i).target := (chart i).map_source hi
      have heq : (F.F.proj ∘ (chart i).symm) =ᶠ[𝓝 x0] (cb.symm ∘ Prod.fst) := by
        filter_upwards [(chart i).open_target.mem_nhds hx0t] with y hy
        have h1 := hbase0 i _ ((chart i).map_target hy)
        rw [(chart i).right_inv hy] at h1
        show F.F.proj ((chart i).symm y) = cb.symm y.1
        rw [h1.2, cb.left_inv h1.1]
      have hdp : HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
          ((chart i).symm x0)
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p) := by
        rw [(chart i).left_inv hi]
        exact ((F.hol p).mdifferentiableAt le_top).hasMFDerivAt
      have h1 := hdp.comp x0 (hdS i p hi)
      have h3 : HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, BaseModel g n) (cb.symm ∘ Prod.fst) x0
          ((ContinuousLinearMap.id ℂ (BaseModel g n)).comp
            (ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ)) := by
        have h4 : HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, BaseModel g n) Prod.fst x0
            (ContinuousLinearMap.fst ℂ (BaseModel g n) ℂ) :=
          (hasFDerivAt_fst (𝕜 := ℂ) (p := x0)).hasMFDerivAt
        refine HasMFDerivAt.comp x0 ?_ h4
        rw [hx0s]; exact hcs
      have huu := hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm) h3
      have h5 := congrArg (fun L : BaseModel g n × ℂ →L[ℂ] BaseModel g n => L (V' i p)) huu
      show (show BaseModel g n from
        mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj p (Ξ p)) = v
      rw [hXip]
      exact h5
  · intro m z hz
    set p := N z with hp
    have hpb : F.F.proj p = b := hNb z
    have hpm : p = F.F.mark m b := hz
    have hcore : ¬∃ q, p ∈ Core q := by
      rintro ⟨q, hq⟩
      have h1 := (hr q).2.2 m (hpm ▸ hq.1)
      rw [← hpm] at h1
      have h3 := (hCoreN q p hq).2
      linarith
    obtain ⟨hi, hw⟩ := hch p hpb hcore
    set i := ch p hpb hcore with hi_def
    have hw' : ‖(chart i p).2‖ < 7/4 := lt_trans hw (by norm_num)
    have hXip : Ξ p = dS i p (V' i p) := hXt i p hpb hi hw'
    set ρm : BaseModel g n → BaseModel g n × ℂ := fun y => chart i (F.F.mark m (cb.symm y))
      with hρm
    have hmarkb : F.F.mark m (cb.symm s0) = p := by rw [hbb, hpm]
    have hcsω : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω cb.symm s0 :=
      contMDiffOn_chart_symm.contMDiffAt (cb.open_target.mem_nhds hs0t)
    have hmω : ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) ω
        (fun y => F.F.mark m (cb.symm y)) s0 :=
      ((F.sections m) (cb.symm s0)).comp s0 hcsω
    have hρω : ContDiffAt ℂ ω ρm s0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (chart i)
          (F.F.mark m (cb.symm s0)) := by
        rw [hmarkb]
        exact (hh i).contMDiffAt ((chart i).open_source.mem_nhds hi)
      exact contMDiffAt_iff_contDiffAt.mp (h1.comp s0 hmω)
    have hρ0 : ρm s0 = chart i p := by
      show chart i (F.F.mark m (cb.symm s0)) = _
      rw [hmarkb]
    -- the limit along the marks
    have hmk : ∀ n, F.F.proj (F.F.mark m (a (φ n))) = a (φ n) := fun n => F.F.mark_section _ _
    have hmp : Tendsto (fun n => F.F.mark m (a (φ n))) atTop (𝓝 p) := by
      have h1 := hmω.continuousAt.tendsto.comp (hst.comp hφ.tendsto_atTop)
      rw [hmarkb] at h1
      refine h1.congr fun n => ?_
      show F.F.mark m (cb.symm (s (φ n))) = _
      rw [hsymm]
    have h1 := (hlimA id tendsto_id i _ p hmk hmp hi hw').2
    have h3 : Tendsto (fun n => (t (φ n))⁻¹ • (ρm (s' (φ n)) - ρm (s (φ n)))) atTop
        (𝓝 (fderiv ℂ ρm s0 v)) :=
      tendsto_quotient (hρω.hasStrictFDerivAt le_top) (Eventually.of_forall fun n => htpos _)
        (hst.comp hφ.tendsto_atTop) (hs't.comp hφ.tendsto_atTop) hv
    have h4 : V' i p = fderiv ℂ ρm s0 v := by
      refine tendsto_nhds_unique (h1.congr fun n => ?_) h3
      show (t (φ n))⁻¹ • (chart i (f (φ n) (F.F.mark m (a (φ n)))) -
        chart i (F.F.mark m (a (φ n)))) = _
      rw [hfmark]
      simp only [hρm, hs'symm, hsymm]
    have hρd : DifferentiableAt ℂ ρm s0 := hρω.differentiableAt le_top
    have hcomp : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n)
        ((chart i).symm ∘ ρm) s0
        ((mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart i).symm
          (chart i p)).comp (fderiv ℂ ρm s0)) := by
      have h5 : HasMFDerivAt 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart i).symm
          (ρm s0) (mfderiv 𝓘(ℂ, BaseModel g n × ℂ) 𝓘(ℂ, TotalModel g n) (chart i).symm
            (chart i p)) := by
        rw [hρ0]; exact hdS i p hi
      exact h5.comp s0 hρd.hasFDerivAt.hasMFDerivAt
    have hcs : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) cb.symm s0
        (ContinuousLinearMap.id ℂ (BaseModel g n)) := by
      refine ⟨cb.continuousAt_symm hs0t, ?_⟩
      simp only [writtenInExtChartAt, extChartAt, PartialHomeomorph.extend,
        modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl, modelWithCornersSelf_coe,
        range_id, hasFDerivWithinAt_univ, chartAt_self_eq, PartialHomeomorph.refl_partialEquiv,
        PartialEquiv.refl_source, PartialHomeomorph.singletonChartedSpace_chartAt_eq,
        PartialHomeomorph.refl_apply, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        CompTriple.comp_eq, Function.comp_id, id_eq, hbb]
      refine (hasFDerivAt_id s0).congr_of_eventuallyEq ?_
      filter_upwards [cb.open_target.mem_nhds hs0t] with y hy
      exact cb.right_inv hy
    have hmd : HasMFDerivAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark m) (cb.symm s0)
        (mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark m) b) := by
      rw [hbb]
      exact ((F.sections m b).mdifferentiableAt le_top).hasMFDerivAt
    have hcomp' := hmd.comp s0 hcs
    have heq : ((chart i).symm ∘ ρm) =ᶠ[𝓝 s0] (F.F.mark m ∘ cb.symm) := by
      have h5 : ∀ᶠ y in 𝓝 s0, F.F.mark m (cb.symm y) ∈ (chart i).source := by
        refine hmω.continuousAt.preimage_mem_nhds ((chart i).open_source.mem_nhds ?_)
        rw [hmarkb]; exact hi
      filter_upwards [h5] with y hy
      exact (chart i).left_inv hy
    have huu := hasMFDerivAt_unique (hcomp.congr_of_eventuallyEq heq.symm) hcomp'
    have h6 := congrArg (fun L : BaseModel g n →L[ℂ] TotalModel g n => L v) huu
    show Ξ p = _
    rw [hXip, h4]
    exact h6
  · by_contra hcon
    push_neg at hcon
    obtain ⟨hv0, hξ0⟩ := hcon
    have hΞ0 : ∀ z, F.F.proj z = b → Ξ z = 0 := by
      intro z hz
      obtain ⟨y, hy⟩ := (F.geom.norm b).onto ⟨z, hz⟩
      have hNy : N y = z := congrArg Subtype.val hy
      rw [← hNy]
      exact hξ0 y
    have hV0 : ∀ i (p : F.T), F.F.proj p = b → p ∈ (chart i).source →
        ‖(chart i p).2‖ < 7/4 → V' i p = 0 := by
      intro i p hp hi hw
      have h0 : dS i p (V' i p) = 0 := by
        rw [← hXt i p hp hi hw]
        exact hΞ0 p hp
      have hsymm' := hdS i p hi
      have hΦd : HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (chart i)
          ((chart i).symm (chart i p))
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (chart i) p) := by
        rw [(chart i).left_inv hi]
        exact (((hh i).contMDiffAt ((chart i).open_source.mem_nhds hi)).mdifferentiableAt
          le_top).hasMFDerivAt
      have h1 := hΦd.comp (chart i p) hsymm'
      have heq : (chart i ∘ (chart i).symm) =ᶠ[𝓝 (chart i p)] id := by
        filter_upwards [(chart i).open_target.mem_nhds ((chart i).map_source hi)] with y hy
        exact (chart i).right_inv hy
      have huu := hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm)
        (hasMFDerivAt_id (I := 𝓘(ℂ, BaseModel g n × ℂ)) (chart i p))
      have h3 := congrArg (fun L : BaseModel g n × ℂ →L[ℂ] BaseModel g n × ℂ => L (V' i p)) huu
      have h4 : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (chart i) p
          (dS i p (V' i p)) = V' i p := h3
      rw [h0] at h4
      rw [← h4]
      exact map_zero (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) (chart i) p)
    have hvec0 : ∀ (q : S) (p : F.T), F.F.proj p = b → p ∈ Core q → vec q p = 0 := by
      intro q p hp hq
      have h0 : ξn q p = 0 := by
        rw [← hXn q p hq]
        exact hΞ0 p hp
      have hΦd : HasMFDerivAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin (Nc q).m → ℂ)) (Nc q).a
          ((Nc q).a.symm ((Nc q).a p))
          (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin (Nc q).m → ℂ)) (Nc q).a p) := by
        rw [(Nc q).a.left_inv hq.1]
        exact (((Nc q).holo.contMDiffAt ((Nc q).a.open_source.mem_nhds hq.1)).mdifferentiableAt
          le_top).hasMFDerivAt
      have h1 := hΦd.comp ((Nc q).a p) (hdN q p hq.1)
      have heq : ((Nc q).a ∘ (Nc q).a.symm) =ᶠ[𝓝 ((Nc q).a p)] id := by
        filter_upwards [(Nc q).a.open_target.mem_nhds ((Nc q).a.map_source hq.1)] with y hy
        exact (Nc q).a.right_inv hy
      have huu := hasMFDerivAt_unique (h1.congr_of_eventuallyEq heq.symm)
        (hasMFDerivAt_id (I := 𝓘(ℂ, ℂ × ℂ × (Fin (Nc q).m → ℂ))) ((Nc q).a p))
      have h3 := congrArg (fun L : ℂ × ℂ × (Fin (Nc q).m → ℂ) →L[ℂ]
        ℂ × ℂ × (Fin (Nc q).m → ℂ) => L (vec q p)) huu
      have h4 : mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin (Nc q).m → ℂ)) (Nc q).a p
          (ξn q p) = vec q p := h3
      rw [h0] at h4
      rw [← h4]
      exact map_zero (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin (Nc q).m → ℂ)) (Nc q).a p)
    -- the rescaled base displacement tends to zero, so the maps carry the whole size
    have hv00 : v = 0 := by
      by_contra h
      exact h hv0
    have hev : ∀ᶠ k in atTop, ∃ x : Fin mm × ℂ, x.2 ∈ closedBall (0 : ℂ) 2 ∧
        t (φ k) / 2 < ‖h (φ k) x.1 x.2 - x.2‖ := by
      have h1 : ∀ᶠ k in atTop, ‖u (φ k)‖ < 1 / 2 := by
        have h3 := hv.norm
        rw [hv00, norm_zero] at h3
        exact h3.eventually_lt_const (by norm_num)
      filter_upwards [h1] with k hk
      have h3 : ‖s' (φ k) - s (φ k)‖ < t (φ k) / 2 := by
        have h4 : ‖u (φ k)‖ = (t (φ k))⁻¹ * ‖s' (φ k) - s (φ k)‖ := by
          show ‖(t (φ k))⁻¹ • (s' (φ k) - s (φ k))‖ = _
          rw [norm_smul, norm_inv, Real.norm_of_nonneg (htpos _).le]
        rw [h4, inv_mul_lt_iff₀ (htpos _)] at hk
        linarith
      have h5 : t (φ k) / 2 < M (φ k) := by
        have h6 : t (φ k) = ‖s' (φ k) - s (φ k)‖ + M (φ k) := rfl
        linarith
      have h7 : (Sh (φ k)).Nonempty := by
        rcases (Sh (φ k)).eq_empty_or_nonempty with h8 | h8
        · have : M (φ k) = 0 := by simp only [hM, h8, Real.sSup_empty]
          rw [this] at h5
          exact absurd h5 (not_lt.2 (div_nonneg (htpos (φ k)).le zero_le_two))
        · exact h8
      obtain ⟨y, ⟨x, hx, rfl⟩, hy⟩ := exists_lt_of_lt_csSup h7 h5
      exact ⟨x, hx.2, hy⟩
    have hj : ∃ j : Fin mm, ∃ᶠ k in atTop, ∃ w ∈ closedBall (0 : ℂ) 2,
        t (φ k) / 2 < ‖h (φ k) j w - w‖ := by
      by_contra hcon
      have hcon' : ∀ j : Fin mm, ∀ᶠ k in atTop, ¬∃ w ∈ closedBall (0 : ℂ) 2,
          t (φ k) / 2 < ‖h (φ k) j w - w‖ := fun j =>
        not_frequently.1 fun hf => hcon ⟨j, hf⟩
      have hall : ∀ᶠ k in atTop, ∀ j : Fin mm, ∀ w ∈ closedBall (0 : ℂ) 2,
          ‖h (φ k) j w - w‖ ≤ t (φ k) / 2 := eventually_all.2 fun j =>
        (hcon' j).mono fun k hk w hw => le_of_not_lt fun hlt => hk ⟨w, hw, hlt⟩
      obtain ⟨k, hk, x, hx, hlt⟩ := (hall.and hev).exists
      exact absurd (hk x.1 x.2 hx) (not_le.2 hlt)
    obtain ⟨j, hj⟩ := hj
    obtain ⟨ψ, hψ, hψw⟩ := extraction_of_frequently_atTop hj
    choose w hw hwt using hψw
    obtain ⟨ws, hws, χ, hχ, hwlim⟩ := (isCompact_closedBall (0 : ℂ) 2).tendsto_subseq hw
    set κ : ℕ → ℕ := fun n => ψ (χ n) with hκ
    have hκt : Tendsto κ atTop atTop := hψ.tendsto_atTop.comp hχ.tendsto_atTop
    set p : ℕ → F.T := fun n => (chart j).symm (s (φ (κ n)), w (χ n)) with hp
    have hw5 : ∀ n, w (χ n) ∈ closedBall (0 : ℂ) (5/2) := fun n => h2 (hw _)
    have hws5 : ws ∈ closedBall (0 : ℂ) (5/2) := h2 hws
    have hws3 : ws ∈ ball (0 : ℂ) 3 := h52 hws5
    have hs0ρ : s0 ∈ closedBall s0 ρ := mem_closedBall_self hρ.le
    set ps : F.T := (chart j).symm (s0, ws) with hps
    have hpst := htgt j s0 hs0ρ ws hws3
    have hpsj : ps ∈ (chart j).source := (chart j).map_target hpst
    have hpsΦ : chart j ps = (s0, ws) := (chart j).right_inv hpst
    have hpsb : F.F.proj ps = b := hbase j ps hpsj b hbs (by rw [hpsΦ])
    have hpa : ∀ n, F.F.proj (p n) = a (φ (κ n)) := fun n => (hP _ j _ (hw5 n)).2.2.1
    have hpt : Tendsto p atTop (𝓝 ps) := by
      have h1 := ((chart j).continuousAt_symm hpst).tendsto
      exact h1.comp ((hst.comp (hφ.tendsto_atTop.comp hκt)).prod_mk_nhds hwlim)
    have hfin : Tendsto (fun n => (t (φ (κ n)))⁻¹ •
        (chart j (f (φ (κ n)) (p n)) - chart j (p n))) atTop (𝓝 0) := by
      by_cases hcore : ∃ q, ps ∈ Core q
      · obtain ⟨q, hq⟩ := hcore
        obtain ⟨hfs, h1⟩ := hlimN κ hκt q p ps hpa hpt hq
        rw [hvec0 q ps hpsb hq] at h1
        set y0 := (Nc q).a ps with hy0
        have hy0t : y0 ∈ (Nc q).a.target := (Nc q).a.map_source hq.1
        set Ψ : ℂ × ℂ × (Fin (Nc q).m → ℂ) → BaseModel g n × ℂ := fun y =>
          chart j ((Nc q).a.symm y) with hΨ
        have hΨω : ContDiffAt ℂ ω Ψ y0 := by
          have h4 : ContMDiffAt 𝓘(ℂ, ℂ × ℂ × (Fin (Nc q).m → ℂ)) 𝓘(ℂ, TotalModel g n) ω
              (Nc q).a.symm y0 :=
            (Nc q).holo_symm.contMDiffAt ((Nc q).a.open_target.mem_nhds hy0t)
          have h5 : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n × ℂ) ω (chart j)
              ((Nc q).a.symm y0) := by
            rw [hy0, (Nc q).a.left_inv hq.1]
            exact (hh j).contMDiffAt ((chart j).open_source.mem_nhds hpsj)
          exact contMDiffAt_iff_contDiffAt.mp (h5.comp y0 h4)
        have hx : Tendsto (fun n => (Nc q).a (p n)) atTop (𝓝 y0) :=
          ((Nc q).a.continuousAt hq.1).tendsto.comp hpt
        have htn : Tendsto (fun n => t (φ (κ n))) atTop (𝓝 0) :=
          htt.comp (hφ.tendsto_atTop.comp hκt)
        have hy : Tendsto (fun n => (Nc q).a (f (φ (κ n)) (p n))) atTop (𝓝 y0) :=
          tendsto_of_quotient (t := fun n => t (φ (κ n))) (fun n => htpos _) htn hx h1
        have h6 := tendsto_quotient (hΨω.hasStrictFDerivAt le_top) (t := fun n => t (φ (κ n)))
          (Eventually.of_forall fun n => htpos _) hx hy h1
        rw [map_zero] at h6
        refine h6.congr' ?_
        filter_upwards [hfs] with n hn
        show (t (φ (κ n)))⁻¹ • (chart j ((Nc q).a.symm ((Nc q).a (f (φ (κ n)) (p n)))) -
          chart j ((Nc q).a.symm ((Nc q).a (p n)))) = _
        rw [(Nc q).a.left_inv hn.2, (Nc q).a.left_inv hn.1]
      · obtain ⟨hi, hwi⟩ := hch ps hpsb hcore
        have hwi' : ‖(chart (ch ps hpsb hcore) ps).2‖ < 7/4 := lt_trans hwi (by norm_num)
        have h1 := (hlimA κ hκt _ p ps hpa hpt hi hwi').2
        rw [show (v, A (ch ps hpsb hcore) (chart (ch ps hpsb hcore) ps).2) =
          (0 : BaseModel g n × ℂ) from hV0 _ ps hpsb hi hwi'] at h1
        have h3 := hlimB κ hκt _ j p ps 0 hpa hpt hi hpsj hwi' h1
        rwa [map_zero] at h3
    have h4 := hfin.norm
    rw [norm_zero] at h4
    obtain ⟨n, hn⟩ := (h4.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)).exists
    obtain ⟨-, h5, -, -⟩ := hP (φ (κ n)) j _ (hw5 n)
    obtain ⟨-, h6, -⟩ := hQ (φ (κ n)) j _ (hw5 n)
    have h7 : chart j (f (φ (κ n)) (p n)) - chart j (p n) =
        (s' (φ (κ n)) - s (φ (κ n)), h (φ (κ n)) j (w (χ n)) - w (χ n)) := by
      show chart j (f (φ (κ n)) ((chart j).symm (s (φ (κ n)), w (χ n)))) -
        chart j ((chart j).symm (s (φ (κ n)), w (χ n))) = _
      rw [h5, h6, Prod.mk_sub_mk]
    rw [h7, norm_smul, norm_inv, Real.norm_of_nonneg (htpos _).le, inv_mul_lt_iff₀ (htpos _)] at hn
    have h8 := (norm_snd_le (s' (φ (κ n)) - s (φ (κ n)),
      h (φ (κ n)) j (w (χ n)) - w (χ n))).trans_lt hn
    have h9 := hwt (χ n)
    dsimp only at h8
    linarith

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomRigid.Limit.Basic
