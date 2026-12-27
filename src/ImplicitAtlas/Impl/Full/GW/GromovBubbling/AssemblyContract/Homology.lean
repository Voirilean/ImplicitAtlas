import ImplicitAtlas.Specs.Full.GW.GromovBubblingData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.ClassBiholo.Basic
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Neck.Energy

/-!
# Descent of holomorphic maps and fundamental classes under elementary contractions

Given an elementary contraction `ContractsOne A B p` collapsing a single unstable rational
component `K` on which `u ∘ A.curve.ν` is constant, `u` descends to a continuous map
`u' : B.curve.C → X` which is `J`-holomorphic on the normalization of `B` and pushes the
fundamental class of `B.curve.surface` to the same homology class `β`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.AN.SingHom

namespace ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract

private theorem isClopen_component {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (K : ConnectedComponents N) :
    IsClopen {x : N | ConnectedComponents.mk x = K} := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  have hEq : {y : N | ConnectedComponents.mk y = ConnectedComponents.mk x} =
      connectedComponent x := by
    ext y
    exact ConnectedComponents.coe_eq_coe'
  rw [hEq]
  refine ⟨isClosed_connectedComponent, ?_⟩
  rw [isOpen_iff_mem_nhds]
  intro y hy
  let he := chartAt ℂ y
  have hy_src : y ∈ he.source := mem_chart_source ℂ y
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 he.open_target (he y) (he.map_source hy_src)
  have hpre_open : IsOpen (he.source ∩ he ⁻¹' Metric.ball (he y) r) :=
    he.continuousOn_toFun.isOpen_inter_preimage he.open_source Metric.isOpen_ball
  have hpre_mem : y ∈ he.source ∩ he ⁻¹' Metric.ball (he y) r :=
    ⟨hy_src, Metric.mem_ball_self hr⟩
  have hpre_eq : he.symm '' Metric.ball (he y) r = he.source ∩ he ⁻¹' Metric.ball (he y) r := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨he.map_target (hball hw),
        show he (he.symm w) ∈ Metric.ball (he y) r by rwa [he.right_inv (hball hw)]⟩
    · rintro ⟨hz, hzb⟩
      exact ⟨he z, hzb, he.left_inv hz⟩
  have hconn : IsPreconnected (he.source ∩ he ⁻¹' Metric.ball (he y) r) := by
    rw [← hpre_eq]
    exact (convex_ball (he y) r).isPreconnected.image _
      (he.continuousOn_symm.mono hball)
  refine Filter.mem_of_superset (hpre_open.mem_nhds hpre_mem) ?_
  have hsub : he.source ∩ he ⁻¹' Metric.ball (he y) r ⊆ connectedComponent y :=
    hconn.subset_connectedComponent hpre_mem
  exact hsub.trans (connectedComponent_eq hy).symm.le

private theorem stdSimplex_nonempty (k : ℕ) : Nonempty (stdSimplex ℝ (Fin (k + 1))) :=
  ⟨⟨Pi.single 0 1, single_mem_stdSimplex ℝ 0⟩⟩

private theorem simplex_range_subset_or_compl {N : Type} [TopologicalSpace N]
    {E : Set N} (hE : IsClopen E) {k : ℕ} (σ : Simplex k N) :
    Set.range σ ⊆ E ∨ Set.range σ ⊆ Eᶜ := by
  haveI : ConnectedSpace (stdSimplex ℝ (Fin (k + 1))) :=
    Subtype.connectedSpace ⟨⟨_, single_mem_stdSimplex ℝ 0⟩,
      (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected⟩
  have hconn : IsPreconnected (Set.range σ) := isPreconnected_range σ.continuous
  obtain ⟨p0⟩ := stdSimplex_nonempty k
  set y := σ p0
  have hy : y ∈ Set.range σ := ⟨p0, rfl⟩
  by_cases hyE : y ∈ E
  · left
    exact hconn.subset_left_of_subset_union hE.isOpen hE.isClosed.isOpen_compl
      disjoint_compl_right (fun z _ => em (z ∈ E)) ⟨y, hy, hyE⟩
  · right
    exact hconn.subset_right_of_subset_union hE.isOpen hE.isClosed.isOpen_compl
      disjoint_compl_right (fun z _ => em (z ∈ E)) ⟨y, hy, hyE⟩

private theorem relChains_empty_eq_bot {Y : Type} [TopologicalSpace Y] (k : ℕ) :
    relChains (∅ : Set Y) k = ⊥ := by
  rw [eq_bot_iff]
  intro c hc
  rw [Submodule.mem_bot]
  ext σ
  by_contra hne
  have hmem : σ ∈ {τ : Simplex k Y | Set.range τ ⊆ (∅ : Set Y)} :=
    (Finsupp.mem_supported ℤ _).1 hc (Finsupp.mem_support_iff.2 hne)
  obtain ⟨p⟩ := stdSimplex_nonempty k
  exact hmem ⟨p, rfl⟩

private theorem boundary_eq_zero_of_mem_relCycles_empty {Y : Type} [TopologicalSpace Y]
    {k : ℕ} {c : Chain k Y} (hc : c ∈ relCycles (∅ : Set Y) k) :
    boundary k c = 0 := by
  have h : boundary k c ∈ relChains (∅ : Set Y) (k - 1) := hc
  rwa [relChains_empty_eq_bot, Submodule.mem_bot] at h

private theorem mem_relCycles_empty_of_boundary_eq_zero {Y : Type} [TopologicalSpace Y]
    {k : ℕ} {c : Chain k Y} (hc : boundary k c = 0) :
    c ∈ relCycles (∅ : Set Y) k := by
  show boundary k c ∈ relChains (∅ : Set Y) (k - 1)
  rw [hc]
  exact Submodule.zero_mem _

private theorem filter_single_pos {α : Type*} (p : α → Prop) [DecidablePred p]
    {a : α} (ha : p a) (m : ℤ) :
    (Finsupp.single a m).filter p = Finsupp.single a m := by
  ext x
  rw [Finsupp.filter_apply]
  by_cases h : x = a
  · subst h; simp [ha]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

private theorem filter_single_neg {α : Type*} (p : α → Prop) [DecidablePred p]
    {a : α} (ha : ¬ p a) (m : ℤ) :
    (Finsupp.single a m).filter p = 0 := by
  ext x
  rw [Finsupp.filter_apply, Finsupp.coe_zero, Pi.zero_apply]
  by_cases h : x = a
  · subst h; simp [ha]
  · simp [Finsupp.single_eq_of_ne (Ne.symm h)]

open Classical in
private theorem boundaryPos_filter_clopen {N : Type} [TopologicalSpace N]
    {E : Set N} (hE : IsClopen E) (n : ℕ) (c : Chain (n + 1) N) :
    boundaryPos n (c.filter (fun σ : Simplex (n + 1) N => Set.range σ ⊆ E)) =
      (boundaryPos n c).filter (fun τ : Simplex n N => Set.range τ ⊆ E) := by
  induction c using Finsupp.induction_linear with
  | h0 => simp [Finsupp.filter_zero]
  | hadd a b ha hb =>
    simp only [Finsupp.filter_add, map_add, ha, hb]
  | hsingle σ m =>
    by_cases hσ : Set.range σ ⊆ E
    · rw [filter_single_pos (fun τ : Simplex (n + 1) N => Set.range τ ⊆ E) hσ,
        boundaryPos_single, Finsupp.filter_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hface : Set.range (σ.comp (faceMap n i)) ⊆ E := by
        rintro _ ⟨p, rfl⟩
        exact hσ ⟨faceMap n i p, rfl⟩
      rw [filter_single_pos (fun τ : Simplex n N => Set.range τ ⊆ E) hface]
    · have hσc : Set.range σ ⊆ Eᶜ := (simplex_range_subset_or_compl hE σ).resolve_left hσ
      rw [filter_single_neg (fun τ : Simplex (n + 1) N => Set.range τ ⊆ E) hσ,
        map_zero, boundaryPos_single, Finsupp.filter_sum]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      have hface : ¬ Set.range (σ.comp (faceMap n i)) ⊆ E := by
        intro hsub
        obtain ⟨p⟩ := stdSimplex_nonempty n
        exact hσc ⟨faceMap n i p, rfl⟩ (hsub ⟨p, rfl⟩)
      rw [filter_single_neg (fun τ : Simplex n N => Set.range τ ⊆ E) hface]

private theorem pushChain_const_cycle_eq_zero {N X : Type} [TopologicalSpace N] [TopologicalSpace X]
    (f : C(N, X)) {E : Set N} (x₀ : X) (hconst : ∀ x ∈ E, f x = x₀)
    {c : Chain 2 N} (hc_supp : ∀ σ ∈ c.support, Set.range σ ⊆ E)
    (hc_cyc : boundary 2 c = 0) :
    pushChain f 2 c = 0 := by
  classical
  let σ₀ : Simplex 2 X := ContinuousMap.const _ x₀
  have hpush_eq : pushChain f 2 c = Finsupp.single σ₀ (c.sum fun _ m => m) := by
    have h1 : ∀ σ ∈ c.support, f.comp σ = σ₀ := by
      intro σ hσ
      ext p
      exact hconst (σ p) (hc_supp σ hσ ⟨p, rfl⟩)
    rw [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain]
    rw [Finsupp.sum_of_support_subset c Set.Subset.rfl _ (fun _ _ => by simp)]
    trans (∑ σ ∈ c.support, Finsupp.single σ₀ (c σ))
    · refine Finset.sum_congr rfl fun σ hσ => ?_
      rw [h1 σ hσ]
    · rw [← Finsupp.single_finset_sum]
      rfl
  set m : ℤ := c.sum fun _ m => m
  have hbd : boundaryPos 1 (Finsupp.single σ₀ m) = 0 := by
    rw [← hpush_eq]
    show boundary 2 (pushChain f 2 c) = 0
    rw [boundary_pushChain, hc_cyc, map_zero]
  rw [boundaryPos_single] at hbd
  let τ₀ : Simplex 1 X := ContinuousMap.const _ x₀
  have hface : ∀ i : Fin 3, σ₀.comp (faceMap 1 i) = τ₀ := fun i => by
    ext p; rfl
  simp_rw [hface] at hbd
  have heval := congrArg (fun g : Chain 1 X => g τ₀) hbd
  dsimp only at heval
  rw [Finsupp.finset_sum_apply, Fin.sum_univ_three] at heval
  simp only [Finsupp.single_eq_same, Finsupp.coe_zero, Pi.zero_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two] at heval
  norm_num at heval
  have hm : m = 0 := by linarith
  rw [hpush_eq, hm, Finsupp.single_zero]

private def clopenNormalizingSurface (S : AN.NormalizingSurface)
    {U : Set S.carrier} (hU : IsClopen U) (hne : Nonempty U) : AN.NormalizingSurface :=
  let O : TopologicalSpace.Opens S.carrier := ⟨U, hU.isOpen⟩
  { carrier := O
    top := inferInstance
    hausdorff := inferInstance
    compact := isCompact_iff_compactSpace.1 hU.isClosed.isCompact
    nonempty := hne
    charts := inferInstance
    analytic := inferInstance
    smooth := inferInstance }

/-- Single-step descent of a `J`-holomorphic map and its fundamental class pushforward under
an elementary contraction `ContractsOne A B p` collapsing a component on which `u ∘ A.curve.ν`
is constant. -/
theorem contractsOne_descent
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {M : ClosedSymplectic E X} (J : TameJ M) {β : H₂ X} {g n : ℕ}
    {A B : MarkedCurve g n} {p : A.curve.C → B.curve.C} (hp : ContractsOne A B p)
    {u : A.curve.C → X} (hu_cont : Continuous u)
    (hu_hol : IsHolomorphicOnNormalization J A.curve.surface A.curve.ν u)
    (hu_class : PushesCurveClass A.curve.surface A.curve.ν u β)
    (hconst : ∀ K : ConnectedComponents A.curve.N,
      (∀ x y : A.curve.C, p x = p y ↔ x = y ∨
        (x ∈ A.curve.ν '' {z | ConnectedComponents.mk z = K} ∧
         y ∈ A.curve.ν '' {z | ConnectedComponents.mk z = K})) →
      ∀ x y : A.curve.N, ConnectedComponents.mk x = K → ConnectedComponents.mk y = K →
        u (A.curve.ν x) = u (A.curve.ν y)) :
    ∃ u' : B.curve.C → X,
      (∀ z, u' (p z) = u z) ∧
      Continuous u' ∧
      IsHolomorphicOnNormalization J B.curve.surface B.curve.ν u' ∧
      PushesCurveClass B.curve.surface B.curve.ν u' β := by
  classical
  obtain ⟨hquot, _, K, _, hfib, f, j, hf, hj, hfj, hjf⟩ := hp
  set Ec : Set A.curve.N := {x : A.curve.N | ConnectedComponents.mk x = K}ᶜ with hEc_def
  have hE_clopen : IsClopen {x : A.curve.N | ConnectedComponents.mk x = K} :=
    isClopen_component K
  have hEc_clopen : IsClopen Ec := hE_clopen.compl
  let u' : B.curve.C → X := fun y => u (Function.surjInv hquot.surjective y)
  have hu'p : ∀ z, u' (p z) = u z := by
    intro z
    have hpeq : p (Function.surjInv hquot.surjective (p z)) = p z :=
      Function.surjInv_eq hquot.surjective (p z)
    show u (Function.surjInv hquot.surjective (p z)) = u z
    rcases (hfib _ _).1 hpeq with heq | ⟨⟨x, hx, hxv⟩, ⟨y, hy, hyv⟩⟩
    · exact congrArg u heq
    · rw [← hxv, ← hyv]
      exact hconst K hfib x y hx hy
  have hu'_cont : Continuous u' := by
    rw [hquot.continuous_iff]
    have : u' ∘ p = u := funext hu'p
    rwa [this]
  have hu'_ν : ∀ y : B.curve.N, u' (B.curve.ν y) = u (A.curve.ν (j y)) := by
    intro y
    have h1 := (hjf (j y) (hfj y).1).2
    rw [(hfj y).2] at h1
    rw [h1, hu'p]
  have hu'_hol : IsHolomorphicOnNormalization J B.curve.surface B.curve.ν u' := by
    have heq : u' ∘ B.curve.ν = (u ∘ A.curve.ν) ∘ j := funext hu'_ν
    have hj_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ j := by
      intro y
      have h := hj y
      rw [contMDiffAt_iff] at h ⊢
      exact ⟨h.1, (h.2.restrict_scalars ℝ).of_le le_top⟩
    refine ⟨heq ▸ hu_hol.1.comp hj_real, ?_⟩
    intro z c
    have hcr : Neck.CR J (u' ∘ B.curve.ν) z := by
      rw [heq]
      exact (Neck.comp_holomorphic J ((hj z).mdifferentiableAt (by decide))
        ((hu_hol.1 (j z)).mdifferentiableAt (by decide))
        (Neck.cr_of_normalization J A.curve.surface A.curve.ν u hu_hol (j z))).2
    unfold normalizedDbar curveDbar AN.antilinearPart
    change ℂ at c
    set D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u' ∘ B.curve.ν) z
    let Aop : E →L[ℝ] E := J.ac.endo (u' (B.curve.ν z))
    have hsq : ∀ v : E, Aop (Aop v) = -v := fun v => J.ac.sq (u' (B.curve.ν z)) v
    have h1 : D (Complex.I * c) = Aop (D c) := hcr c
    show (1 / 2 : ℝ) • (D c + Aop (D (Complex.I * c))) = 0
    rw [h1, hsq, add_neg_cancel, smul_zero]
  refine ⟨u', hu'p, hu'_cont, hu'_hol, ?_⟩
  -- Fundamental class pushforward
  obtain ⟨_, cA, hfundA, hpushA⟩ := hu_class
  obtain ⟨⟨zA, hzA⟩, rfl⟩ := Submodule.Quotient.mk_surjective
    ((relBoundaries (∅ : Set A.curve.N) 2).comap (relCycles (∅ : Set A.curve.N) 2).subtype) cA
  have hzA0 : boundary 2 zA = 0 := boundary_eq_zero_of_mem_relCycles_empty hzA
  set zE : Chain 2 A.curve.N := zA.filter (fun σ : Simplex 2 A.curve.N => Set.range σ ⊆ Ecᶜ) with hzE_def
  set zEc : Chain 2 A.curve.N := zA.filter (fun σ : Simplex 2 A.curve.N => Set.range σ ⊆ Ec) with hzEc_def
  have hzA_split : zE + zEc = zA := by
    ext σ
    simp only [Finsupp.add_apply, hzE_def, hzEc_def, Finsupp.filter_apply]
    rcases simplex_range_subset_or_compl hEc_clopen σ with h | h
    · have hn : ¬ Set.range σ ⊆ Ecᶜ := fun h' => by
        obtain ⟨p⟩ := stdSimplex_nonempty 2
        exact h' ⟨p, rfl⟩ (h ⟨p, rfl⟩)
      simp [h, hn]
    · have hn : ¬ Set.range σ ⊆ Ec := fun h' => by
        obtain ⟨p⟩ := stdSimplex_nonempty 2
        exact h ⟨p, rfl⟩ (h' ⟨p, rfl⟩)
      simp [h, hn]
  have hzE_cyc : boundary 2 zE = 0 := by
    show boundaryPos 1 zE = 0
    rw [hzE_def, boundaryPos_filter_clopen hEc_clopen.compl 1 zA]
    change (boundary 2 zA).filter _ = 0
    rw [hzA0, Finsupp.filter_zero]
  have hzEc_cyc : boundary 2 zEc = 0 := by
    show boundaryPos 1 zEc = 0
    rw [hzEc_def, boundaryPos_filter_clopen hEc_clopen 1 zA]
    change (boundary 2 zA).filter _ = 0
    rw [hzA0, Finsupp.filter_zero]
  have huν_cont : Continuous (u ∘ A.curve.ν) := hu_cont.comp A.curve.isQuotientMap.continuous
  have hpush_zE : pushChain ⟨u ∘ A.curve.ν, huν_cont⟩ 2 zE = 0 := by
    by_cases hEne : (Ecᶜ).Nonempty
    · obtain ⟨x₀, hx₀⟩ := hEne
      refine pushChain_const_cycle_eq_zero (E := Ecᶜ) ⟨u ∘ A.curve.ν, huν_cont⟩
        (u (A.curve.ν x₀)) ?_ ?_ hzE_cyc
      · intro x hx
        exact hconst K hfib x x₀ (by simpa [hEc_def] using hx) (by simpa [hEc_def] using hx₀)
      · intro σ hσ
        exact (Finsupp.mem_support_iff.1 hσ |> fun h => by
          by_contra hnot
          exact h (Finsupp.filter_apply_neg _ _ hnot))
    · rw [Set.not_nonempty_iff_eq_empty] at hEne
      have hzE0 : zE = 0 := by
        ext σ
        rw [hzE_def, Finsupp.filter_apply_neg]
        · rfl
        · intro hsub
          obtain ⟨p⟩ := stdSimplex_nonempty 2
          have : σ p ∈ (∅ : Set A.curve.N) := hEne ▸ hsub ⟨p, rfl⟩
          exact this
      rw [hzE0, map_zero]
  -- Build the normalizing surface on Ec and lift zEc to Ec
  have hEc_ne : Nonempty Ec := by
    obtain ⟨y0⟩ := B.curve.surface.nonempty
    exact ⟨⟨j y0, (hfj y0).1⟩⟩
  let O_Ec : TopologicalSpace.Opens A.curve.N := ⟨Ec, hEc_clopen.isOpen⟩
  let S_Ec : AN.NormalizingSurface := clopenNormalizingSurface A.curve.surface hEc_clopen hEc_ne
  let ι : C(S_Ec.carrier, A.curve.N) := ⟨Subtype.val, continuous_subtype_val⟩
  let liftChain : ∀ k, (c : Chain k A.curve.N) → (∀ σ ∈ c.support, Set.range σ ⊆ Ec) →
      Chain k S_Ec.carrier := fun k c hc =>
    c.sum fun σ m =>
      if hσ : Set.range σ ⊆ Ec then
        Finsupp.single ⟨fun p => ⟨σ p, hσ ⟨p, rfl⟩⟩, σ.continuous.subtype_mk _⟩ m
      else 0
  have hpush_lift : ∀ k (c : Chain k A.curve.N) (hc : ∀ σ ∈ c.support, Set.range σ ⊆ Ec),
      pushChain ι k (liftChain k c hc) = c := by
    intro k c hc
    unfold liftChain
    rw [Finsupp.sum, map_sum]
    conv_rhs => rw [← Finsupp.sum_single c, Finsupp.sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [dif_pos (hc σ hσ), pushChain_single]
    congr 1
  have hinj_push_ι : ∀ k (c₁ c₂ : Chain k S_Ec.carrier),
      pushChain ι k c₁ = pushChain ι k c₂ → c₁ = c₂ := by
    intro k c₁ c₂ h
    have hinj : Function.Injective (fun σ : Simplex k S_Ec.carrier => ι.comp σ) := by
      intro σ₁ σ₂ heq
      ext p
      exact Subtype.ext (congrArg (fun τ : Simplex k A.curve.N => τ p) heq)
    exact Finsupp.mapDomain_injective hinj h
  have hzEc_supp : ∀ σ ∈ zEc.support, Set.range σ ⊆ Ec := fun σ hσ => by
    by_contra hnot
    exact (Finsupp.mem_support_iff.1 hσ) (Finsupp.filter_apply_neg _ _ hnot)
  let zEc_sub : Chain 2 S_Ec.carrier := liftChain 2 zEc hzEc_supp
  have hzEc_sub_cyc : zEc_sub ∈ relCycles (∅ : Set S_Ec.carrier) 2 := by
    refine mem_relCycles_empty_of_boundary_eq_zero ?_
    apply hinj_push_ι 1
    change pushChain ι (2 - 1) (boundary 2 zEc_sub) = pushChain ι 1 0
    rw [← boundary_pushChain, hpush_lift 2 zEc hzEc_supp, hzEc_cyc, map_zero]
  let cEc : Homology 2 S_Ec.carrier := relClass zEc_sub hzEc_sub_cyc
  have hfundEc : AN.IsFundamentalClass S_Ec cEc := by
    intro z
    have hloc := hfundA z.1
    obtain ⟨σ, a, b, c', hσ_cyc, hpos, hint, htar, hσ_eq, hγ⟩ := hloc
    have hσ_sub : Set.range σ ⊆ Ec := by
      rcases simplex_range_subset_or_compl hEc_clopen σ with h | h
      · exact h
      · exfalso
        have hz_in : z.1 ∈ Set.range σ := by
          obtain ⟨p, hp⟩ := ClassBiholo.convexHull_subset_range a b c' (interior_subset hint)
          refine ⟨p, ?_⟩
          rw [hσ_eq p, hp, (chartAt ℂ z.1).left_inv (mem_chart_source ℂ z.1)]
        exact h hz_in z.2
    have hrel_eq : absToRel ({z.1}ᶜ : Set A.curve.N) 2 (relClass zA hzA) =
        relClass zEc (by
          show boundary 2 zEc ∈ relChains ({z.1}ᶜ : Set A.curve.N) 1
          rw [hzEc_cyc]; exact Submodule.zero_mem _) := by
      rw [absToRel_class ({z.1}ᶜ : Set A.curve.N) 2 hzA (by
        show boundary 2 zA ∈ relChains ({z.1}ᶜ : Set A.curve.N) 1
        rw [hzA0]; exact Submodule.zero_mem _)]
      rw [relClass, relClass, Submodule.Quotient.eq]
      show zA - zEc ∈ relBoundaries ({z.1}ᶜ : Set A.curve.N) 2
      have hsub_eq : zA - zEc = zE := by
        rw [← hzA_split]; abel
      rw [hsub_eq]
      refine Submodule.mem_sup_right ?_
      rw [relChains, Finsupp.mem_supported]
      intro τ hτ
      have hτEc : Set.range τ ⊆ Ecᶜ := by
        by_contra hnot
        exact (Finsupp.mem_support_iff.1 hτ) (Finsupp.filter_apply_neg _ _ hnot)
      intro y hy hyz
      rw [Set.mem_singleton_iff] at hyz
      subst hyz
      exact hτEc hy z.2
    change absToRel ({z.1}ᶜ : Set A.curve.N) 2 (relClass zA hzA) = _ at hγ
    rw [hrel_eq] at hγ
    rw [relClass, relClass, Submodule.Quotient.eq] at hγ
    obtain ⟨bd, ⟨d, rfl⟩, r, hr, hdr⟩ := Submodule.mem_sup.1 hγ
    have hdr' : zEc - (Finsupp.single (α := Simplex 2 A.curve.N) σ (1 : ℤ) : Chain 2 A.curve.N) =
        boundary 3 d + r := hdr.symm
    -- Filter `zEc - single σ 1 = boundary 3 d + r` to `Ec`
    set dEc : Chain 3 A.curve.N := d.filter (fun τ : Simplex 3 A.curve.N => Set.range τ ⊆ Ec)
    set rEc : Chain 2 A.curve.N := r.filter (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec)
    have hfilt_eq : zEc - (Finsupp.single (α := Simplex 2 A.curve.N) σ (1 : ℤ) : Chain 2 A.curve.N) =
        boundary 3 dEc + rEc := by
      have h1 := congrArg (fun w : Chain 2 A.curve.N =>
        w.filter (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec)) hdr'
      simp only [Finsupp.filter_sub, Finsupp.filter_add] at h1
      have hzEc_f : zEc.filter (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec) = zEc := by
        ext τ
        by_cases h : Set.range τ ⊆ Ec
        · rw [Finsupp.filter_apply_pos (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec) zEc h]
        · rw [Finsupp.filter_apply_neg (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec) zEc h,
            hzEc_def,
            Finsupp.filter_apply_neg (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec) zA h]
      have hσ_f : (Finsupp.single (α := Simplex 2 A.curve.N) σ (1 : ℤ) : Chain 2 A.curve.N).filter
          (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec) =
          (Finsupp.single (α := Simplex 2 A.curve.N) σ (1 : ℤ) : Chain 2 A.curve.N) :=
        filter_single_pos (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec) hσ_sub 1
      rw [hzEc_f, hσ_f] at h1
      have hbd_f : (boundary 3 d).filter (fun τ : Simplex 2 A.curve.N => Set.range τ ⊆ Ec) =
          boundary 3 dEc := (boundaryPos_filter_clopen hEc_clopen 2 d).symm
      rw [hbd_f] at h1
      exact h1
    let σ_sub : Simplex 2 S_Ec.carrier := ⟨fun p => ⟨σ p, hσ_sub ⟨p, rfl⟩⟩, σ.continuous.subtype_mk _⟩
    have hσ_sub_cyc : Finsupp.single σ_sub (1 : ℤ) ∈ relCycles ({z}ᶜ : Set S_Ec.carrier) 2 := by
      show boundary 2 (Finsupp.single σ_sub (1 : ℤ)) ∈ relChains ({z}ᶜ : Set S_Ec.carrier) 1
      rw [relChains, Finsupp.mem_supported]
      intro τ hτ
      have hιτ : ι.comp τ ∈ (boundary 2 (Finsupp.single σ (1 : ℤ))).support := by
        have heq : pushChain ι 1 (boundary 2 (Finsupp.single σ_sub (1 : ℤ))) =
            boundary 2 (Finsupp.single σ (1 : ℤ)) := by
          change pushChain ι (2 - 1) (boundary 2 (Finsupp.single σ_sub (1 : ℤ))) = _
          rw [← boundary_pushChain, pushChain_single]
          rfl
        rw [← heq]
        have hinj : Function.Injective (fun s : Simplex 1 S_Ec.carrier => ι.comp s) := fun s₁ s₂ h => by
          ext p; exact Subtype.ext (congrArg (fun t : Simplex 1 A.curve.N => t p) h)
        rw [pushChain, Finsupp.lmapDomain_apply, Finsupp.mem_support_iff,
          Finsupp.mapDomain_apply hinj]
        exact Finsupp.mem_support_iff.1 hτ
      have hsub : Set.range (ι.comp τ) ⊆ ({z.1}ᶜ : Set A.curve.N) :=
        (Finsupp.mem_supported ℤ _).1 hσ_cyc hιτ
      rintro _ ⟨p, rfl⟩ hpz
      exact hsub ⟨p, rfl⟩ (congrArg Subtype.val hpz)
    letI := S_Ec.charts
    refine ⟨σ_sub, a, b, c', hσ_sub_cyc, hpos, hint, ?_, ?_, ?_⟩
    · intro p
      refine ⟨htar p, ?_⟩
      change (chartAt ℂ z.1).symm (triangleMap a b c' p) ∈
        (O_Ec.partialHomeomorphSubtypeCoe ⟨z⟩).target
      rw [TopologicalSpace.Opens.partialHomeomorphSubtypeCoe_target]
      rw [← hσ_eq p]
      exact hσ_sub ⟨p, rfl⟩
    · intro p
      apply Subtype.ext
      have hsymm_mem : (chartAt ℂ z.1).symm (triangleMap a b c' p) ∈ Ec := by
        rw [← hσ_eq p]; exact hσ_sub ⟨p, rfl⟩
      have hsub_eq : (((chartAt ℂ z).symm (triangleMap a b c' p) : O_Ec).val : A.curve.N) =
          (chartAt ℂ z.1).symm (triangleMap a b c' p) := by
        show ((O_Ec.partialHomeomorphSubtypeCoe ⟨z⟩).symm
          ((chartAt ℂ z.1).symm (triangleMap a b c' p)) : O_Ec).val = _
        have hmem_t : (chartAt ℂ z.1).symm (triangleMap a b c' p) ∈
            (O_Ec.partialHomeomorphSubtypeCoe ⟨z⟩).target := by
          rwa [TopologicalSpace.Opens.partialHomeomorphSubtypeCoe_target]
        exact (O_Ec.partialHomeomorphSubtypeCoe ⟨z⟩).right_inv hmem_t
      rw [hsub_eq]
      exact hσ_eq p
    · rw [absToRel_class ({z}ᶜ : Set S_Ec.carrier) 2 hzEc_sub_cyc (by
        show boundary 2 zEc_sub ∈ relChains ({z}ᶜ : Set S_Ec.carrier) 1
        have h0 := boundary_eq_zero_of_mem_relCycles_empty hzEc_sub_cyc
        rw [h0]; exact Submodule.zero_mem _)]
      rw [relClass, relClass, Submodule.Quotient.eq]
      show zEc_sub - Finsupp.single σ_sub (1 : ℤ) ∈ relBoundaries ({z}ᶜ : Set S_Ec.carrier) 2
      have hdEc_supp : ∀ τ ∈ dEc.support, Set.range τ ⊆ Ec := fun τ hτ => by
        by_contra hnot
        exact (Finsupp.mem_support_iff.1 hτ) (Finsupp.filter_apply_neg _ _ hnot)
      have hrEc_supp : ∀ τ ∈ rEc.support, Set.range τ ⊆ Ec := fun τ hτ => by
        by_contra hnot
        exact (Finsupp.mem_support_iff.1 hτ) (Finsupp.filter_apply_neg _ _ hnot)
      let d_sub : Chain 3 S_Ec.carrier := liftChain 3 dEc hdEc_supp
      let r_sub : Chain 2 S_Ec.carrier := liftChain 2 rEc hrEc_supp
      have hsub_eq : zEc_sub - Finsupp.single σ_sub (1 : ℤ) = boundary 3 d_sub + r_sub := by
        apply hinj_push_ι 2
        rw [map_sub, map_add, pushChain_single, hpush_lift 2 zEc hzEc_supp,
          hpush_lift 2 rEc hrEc_supp]
        change zEc - Finsupp.single (ι.comp σ_sub) 1 =
          pushChain ι (3 - 1) (boundary 3 d_sub) + rEc
        rw [← boundary_pushChain, hpush_lift 3 dEc hdEc_supp]
        exact hfilt_eq
      rw [hsub_eq]
      refine Submodule.add_mem_sup ⟨d_sub, rfl⟩ ?_
      rw [relChains, Finsupp.mem_supported]
      intro τ hτ
      have hιτ : ι.comp τ ∈ rEc.support := by
        have heq := hpush_lift 2 rEc hrEc_supp
        rw [← heq]
        have hinj : Function.Injective (fun s : Simplex 2 S_Ec.carrier => ι.comp s) := fun s₁ s₂ h => by
          ext p; exact Subtype.ext (congrArg (fun t : Simplex 2 A.curve.N => t p) h)
        rw [pushChain, Finsupp.lmapDomain_apply, Finsupp.mem_support_iff,
          Finsupp.mapDomain_apply hinj]
        exact Finsupp.mem_support_iff.1 hτ
      have hιτ_r : ι.comp τ ∈ r.support := by
        rw [Finsupp.mem_support_iff] at hιτ ⊢
        intro h0
        apply hιτ
        simp [rEc, Finsupp.filter_apply, h0]
      have hsub : Set.range (ι.comp τ) ⊆ ({z.1}ᶜ : Set A.curve.N) :=
        (Finsupp.mem_supported ℤ _).1 hr hιτ_r
      rintro _ ⟨p, rfl⟩ hpz
      exact hsub ⟨p, rfl⟩ (congrArg Subtype.val hpz)
  -- Transport cEc to B.curve.surface via the biholomorphism φ : S_Ec ≃ₘ^ω B.curve.N
  letI := S_Ec.charts
  have hval_mdiff : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Subtype.val : O_Ec → A.curve.N) :=
    contMDiff_subtype_val
  let φ : S_Ec.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ B.curve.N :=
    { toFun := fun x => f x.1
      invFun := fun y => ⟨j y, (hfj y).1⟩
      left_inv := fun x => Subtype.ext (hjf x.1 x.2).1
      right_inv := fun y => (hfj y).2
      contMDiff_toFun := fun x =>
        ((hf x.1 x.2).contMDiffAt (hEc_clopen.isOpen.mem_nhds x.2)).comp x (hval_mdiff x)
      contMDiff_invFun := fun y => by
        rw [contMDiffAt_iff]
        have hjy := contMDiffAt_iff.1 (hj y)
        refine ⟨(hj.continuous.subtype_mk _).continuousAt, ?_⟩
        exact hjy.2 }
  let cB : Homology 2 B.curve.N := homologyMap ⟨φ, φ.continuous⟩ 2 cEc
  have hfundB : AN.IsFundamentalClass B.curve.surface cB :=
    ClassBiholo.Basic.proved S_Ec B.curve.surface φ hfundEc
  refine ⟨hu'_cont.comp B.curve.isQuotientMap.continuous, cB, hfundB, ?_⟩
  -- Show pushforward of cB along (u' ∘ B.curve.ν) equals pushforward of cA along (u ∘ A.curve.ν) = β
  rw [← hpushA]
  show homologyMap ⟨u' ∘ B.curve.ν, _⟩ 2 (homologyMap ⟨φ, φ.continuous⟩ 2 cEc) =
    homologyMap ⟨u ∘ A.curve.ν, huν_cont⟩ 2 (relClass zA hzA)
  simp only [cEc, homologyMap, relMap_relClass]
  apply congrArg (Submodule.Quotient.mk (p := (relBoundaries (∅ : Set X) 2).comap
    (relCycles (∅ : Set X) 2).subtype))
  apply Subtype.ext
  show pushChain ⟨u' ∘ B.curve.ν, _⟩ 2 (pushChain ⟨φ, φ.continuous⟩ 2 zEc_sub) =
    pushChain ⟨u ∘ A.curve.ν, huν_cont⟩ 2 zA
  have hcomp_eq : (⟨u' ∘ B.curve.ν, hu'_cont.comp B.curve.isQuotientMap.continuous⟩ :
      C(B.curve.N, X)).comp ⟨φ, φ.continuous⟩ =
      (⟨u ∘ A.curve.ν, huν_cont⟩ : C(A.curve.N, X)).comp ι := by
    ext x
    change u' (B.curve.ν (f x.1)) = u (A.curve.ν x.1)
    rw [(hjf x.1 x.2).2, hu'p]
  have hpush_comp : ∀ {Y₁ Y₂ Y₃ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂]
      [TopologicalSpace Y₃] (g₁ : C(Y₂, Y₃)) (g₂ : C(Y₁, Y₂)) (c : Chain 2 Y₁),
      pushChain g₁ 2 (pushChain g₂ 2 c) = pushChain (g₁.comp g₂) 2 c := by
    intro Y₁ Y₂ Y₃ _ _ _ g₁ g₂ c
    induction c using Finsupp.induction_linear with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hsingle σ m =>
      rw [pushChain_single, pushChain_single, pushChain_single, ContinuousMap.comp_assoc]
  rw [hpush_comp, hcomp_eq, ← hpush_comp, hpush_lift 2 zEc hzEc_supp,
    ← hzA_split, map_add, hpush_zE, zero_add]

end ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract
end
