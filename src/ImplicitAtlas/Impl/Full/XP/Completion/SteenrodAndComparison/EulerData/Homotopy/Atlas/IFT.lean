import ImplicitAtlas.Specs.ChartData
import ImplicitAtlas.Impl.PhaseOne.Sections.Transversality.ZeroSetChart.Main

/-!
# Implicit function theorem on a half space

`G` is smooth only on `U ∩ {t ≥ 0}` and its tangential derivative at `(v₀, 0)` (restricted to
`ker q`) is onto.  Then the zero set of `G` in `U ∩ {t ≥ 0}` is near `(v₀, 0)` homeomorphic to
`[0, ∞) × ℝ^m × Q`, the first coordinate being `t` and the last one `q`.

Instead of a reflection, `G` is extended across `t = 0` by
`G̃ (v, t) = G (v, max t 0) + L (0, min t 0)`, `L` the one-sided derivative at `(v₀, 0)`.  Only
strict differentiability of `G̃` at the single point `(v₀, 0)` is needed by the inverse function
theorem, and it follows from the mean value inequality on the convex half ball.
-/

open scoped Manifold ContDiff Topology
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.IFT

section Extension

variable {V R : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup R]
  [NormedSpace ℝ R]

/-- The retraction onto the half space `t ≥ 0`. -/
def retr (z : V × ℝ) : V × ℝ := (z.1, max z.2 0)

/-- The extension of `G` from the half space: affine in the normal direction for `t < 0`. -/
def extend (G : V × ℝ → R) (L : V × ℝ →L[ℝ] R) (z : V × ℝ) : R :=
  G (retr z) + L (0, min z.2 0)

theorem extend_of_nonneg (G : V × ℝ → R) (L : V × ℝ →L[ℝ] R) (z : V × ℝ) (hz : 0 ≤ z.2) :
    extend G L z = G z := by
  have h0 : ((0 : V), (0 : ℝ)) = 0 := rfl
  unfold extend retr
  rw [max_eq_left hz, min_eq_right hz, h0, map_zero, add_zero]

theorem retr_sub_le (x y : V × ℝ) : ‖retr x - retr y‖ ≤ ‖x - y‖ := by
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le_max le_rfl ?_
  show ‖max x.2 0 - max y.2 0‖ ≤ ‖x.2 - y.2‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact abs_max_sub_max_le_abs x.2 y.2 0

theorem apply_retr (L : V × ℝ →L[ℝ] R) (x : V × ℝ) :
    L x = L (retr x) + L (0, min x.2 0) := by
  rw [← map_add]
  congr 1
  refine Prod.ext ?_ ?_
  · show x.1 = x.1 + 0
    rw [add_zero]
  · show x.2 = max x.2 0 + min x.2 0
    rw [max_add_min, add_zero]

theorem hasStrictFDerivAt_extend {U : Set (V × ℝ)} (hU : IsOpen U) {G : V × ℝ → R}
    (hG : ContDiffOn ℝ ∞ G (U ∩ {z | 0 ≤ z.2})) (v₀ : V) (h0 : (v₀, (0 : ℝ)) ∈ U) :
    HasStrictFDerivAt (extend G (fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) (v₀, 0)))
      (fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) (v₀, 0)) (v₀, 0) := by
  have hH : {z : V × ℝ | 0 ≤ z.2} = Set.univ ×ˢ Set.Ici 0 := by
    ext z
    simp
  have hSd : UniqueDiffOn ℝ (U ∩ {z : V × ℝ | 0 ≤ z.2}) := by
    rw [Set.inter_comm, hH]
    exact (uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)).inter hU
  have hz₀ : (v₀, (0 : ℝ)) ∈ U ∩ {z : V × ℝ | 0 ≤ z.2} := ⟨h0, le_refl (0 : ℝ)⟩
  have hc := (hG.continuousOn_fderivWithin hSd (by simp)) _ hz₀
  set L : V × ℝ →L[ℝ] R := fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) (v₀, 0) with hL
  have key : (fun p : (V × ℝ) × (V × ℝ) => extend G L p.1 - extend G L p.2 - L (p.1 - p.2))
      =o[𝓝 (((v₀, (0 : ℝ)) : V × ℝ), ((v₀, (0 : ℝ)) : V × ℝ))] fun p => p.1 - p.2 := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc0
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.continuousWithinAt_iff.1 hc c hc0
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.isOpen_iff.1 hU _ h0
    have hW : Convex ℝ (Metric.ball ((v₀, (0 : ℝ)) : V × ℝ) (min δ₁ δ₂) ∩
        {z : V × ℝ | 0 ≤ z.2}) := by
      refine (convex_ball _ _).inter ?_
      rw [hH]
      exact convex_univ.prod (convex_Ici 0)
    have hWS : Metric.ball ((v₀, (0 : ℝ)) : V × ℝ) (min δ₁ δ₂) ∩ {z : V × ℝ | 0 ≤ z.2} ⊆
        U ∩ {z : V × ℝ | 0 ≤ z.2} := fun x hx =>
      ⟨h2 (Metric.ball_subset_ball (min_le_right _ _) hx.1), hx.2⟩
    have hbound : ∀ x ∈ Metric.ball ((v₀, (0 : ℝ)) : V × ℝ) (min δ₁ δ₂) ∩
          {z : V × ℝ | 0 ≤ z.2},
        ∀ y ∈ Metric.ball ((v₀, (0 : ℝ)) : V × ℝ) (min δ₁ δ₂) ∩ {z : V × ℝ | 0 ≤ z.2},
        ‖(G y - L y) - (G x - L x)‖ ≤ c * ‖y - x‖ := by
      intro x hx y hy
      refine hW.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
        (f := fun x => G x - L x)
        (f' := fun x => fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) x - L)
        (fun x hx => ?_) (fun x hx => ?_) hx hy
      · exact ((hG.differentiableOn (by simp) x (hWS hx)).hasFDerivWithinAt.mono hWS).sub
          L.hasFDerivWithinAt
      · have h := h1 (hWS hx) (lt_of_lt_of_le hx.1 (min_le_left _ _))
        rw [dist_eq_norm] at h
        exact h.le
    have hr : ∀ x ∈ Metric.ball ((v₀, (0 : ℝ)) : V × ℝ) (min δ₁ δ₂),
        retr x ∈ Metric.ball ((v₀, (0 : ℝ)) : V × ℝ) (min δ₁ δ₂) ∩
          {z : V × ℝ | 0 ≤ z.2} := by
      intro x hx
      refine ⟨?_, le_max_right x.2 0⟩
      have e : retr ((v₀, (0 : ℝ)) : V × ℝ) = (v₀, 0) := by
        unfold retr
        rw [max_self]
      rw [Metric.mem_ball, dist_eq_norm] at hx ⊢
      have h := retr_sub_le x ((v₀, (0 : ℝ)) : V × ℝ)
      rw [e] at h
      exact lt_of_le_of_lt h hx
    filter_upwards [Metric.ball_mem_nhds (((v₀, (0 : ℝ)) : V × ℝ), ((v₀, (0 : ℝ)) : V × ℝ))
      (lt_min hδ₁ hδ₂)] with p hp
    rw [Metric.mem_ball, Prod.dist_eq] at hp
    have hp1 : p.1 ∈ Metric.ball ((v₀, (0 : ℝ)) : V × ℝ) (min δ₁ δ₂) :=
      lt_of_le_of_lt (le_max_left _ _) hp
    have hp2 : p.2 ∈ Metric.ball ((v₀, (0 : ℝ)) : V × ℝ) (min δ₁ δ₂) :=
      lt_of_le_of_lt (le_max_right _ _) hp
    have e : extend G L p.1 - extend G L p.2 - L (p.1 - p.2) =
        (G (retr p.1) - L (retr p.1)) - (G (retr p.2) - L (retr p.2)) := by
      rw [map_sub, apply_retr L p.1, apply_retr L p.2]
      unfold extend
      abel
    rw [e]
    exact (hbound _ (hr _ hp2) _ (hr _ hp1)).trans
      (mul_le_mul_of_nonneg_left (retr_sub_le _ _) hc0.le)
  first
    | exact key
    | exact ⟨key⟩
    | exact .of_isLittleO key

end Extension

/-- A chart of the zero set of an extension of `G`, with last coordinate `(q v, t)`, restricts to
a chart of the zero set of `G` in the half space. -/
theorem restrict_halfSpace {V Q R P : Type} [TopologicalSpace V] [TopologicalSpace Q]
    [TopologicalSpace P] [Zero R] (U : Set (V × ℝ)) (hU : IsOpen U) (G Gt : V × ℝ → R)
    (hGt : ∀ z : V × ℝ, 0 ≤ z.2 → Gt z = G z) (q : V → Q)
    (e₀ : PartialHomeomorph {z : V × ℝ // Gt z = 0} (P × (Q × ℝ)))
    (he₀q : ∀ z ∈ e₀.source, (e₀ z).2 = (q z.val.1, z.val.2))
    (z₀ : {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0})
    (hz₀ : (⟨z₀.val, (hGt _ z₀.2.2.1).trans z₀.2.2.2⟩ : {z : V × ℝ // Gt z = 0}) ∈ e₀.source) :
    ∃ e : PartialHomeomorph {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0}
        ((Set.Ici (0 : ℝ) × P) × Q),
      z₀ ∈ e.source ∧ ∀ z ∈ e.source, (e z).2 = q z.val.1 ∧ (e z).1.1.val = z.val.2 := by
  classical
  let ι : {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0} → {z : V × ℝ // Gt z = 0} :=
    fun z => ⟨z.val, (hGt _ z.2.2.1).trans z.2.2.2⟩
  have hιc : Continuous ι := continuous_subtype_val.subtype_mk _
  let h : (Set.Ici (0 : ℝ) × P) × Q → P × (Q × ℝ) := fun g => (g.1.2, (g.2, g.1.1.val))
  have hhc : Continuous h := (continuous_snd.comp continuous_fst).prod_mk
    (continuous_snd.prod_mk (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)))
  let O : Set (P × (Q × ℝ)) := e₀.target ∩ e₀.symm ⁻¹' {w | w.val ∈ U}
  have hO : IsOpen O := e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target
    (hU.preimage continuous_subtype_val)
  let T : Set ((Set.Ici (0 : ℝ) × P) × Q) := h ⁻¹' O
  have hmem : ∀ g ∈ T, (e₀.symm (h g)).val ∈ U ∧ 0 ≤ (e₀.symm (h g)).val.2 ∧
      G (e₀.symm (h g)).val = 0 := by
    intro g hg
    have h1 : (e₀ (e₀.symm (h g))).2 =
        (q (e₀.symm (h g)).val.1, (e₀.symm (h g)).val.2) := he₀q _ (e₀.map_target hg.1)
    rw [e₀.right_inv hg.1] at h1
    have ht : (e₀.symm (h g)).val.2 = g.1.1.val := (congrArg Prod.snd h1).symm
    have hnn : 0 ≤ (e₀.symm (h g)).val.2 := by
      rw [ht]
      exact g.1.1.2
    exact ⟨hg.2, hnn, (hGt _ hnn).symm.trans (e₀.symm (h g)).2⟩
  let f : {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0} → (Set.Ici (0 : ℝ) × P) × Q :=
    fun z => ((⟨z.val.2, z.2.2.1⟩, (e₀ (ι z)).1), (e₀ (ι z)).2.1)
  have hhf : ∀ z, ι z ∈ e₀.source → h (f z) = e₀ (ι z) := by
    intro z hz
    have h1 := he₀q _ hz
    show ((e₀ (ι z)).1, ((e₀ (ι z)).2.1, z.val.2)) = e₀ (ι z)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    exact (congrArg Prod.snd h1).symm
  let invF : (Set.Ici (0 : ℝ) × P) × Q → {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0} :=
    fun g => if hg : g ∈ T then ⟨(e₀.symm (h g)).val, hmem g hg⟩ else z₀
  have hinvF : ∀ g ∈ T, (invF g).val = (e₀.symm (h g)).val := by
    intro g hg
    simp only [invF, dif_pos hg]
  have hιinv : ∀ g ∈ T, ι (invF g) = e₀.symm (h g) := fun g hg => Subtype.ext (hinvF g hg)
  have hfT : ∀ z, ι z ∈ e₀.source → f z ∈ T := by
    intro z hz
    show h (f z) ∈ O
    rw [hhf z hz]
    refine ⟨e₀.map_source hz, ?_⟩
    show (e₀.symm (e₀ (ι z))).val ∈ U
    rw [e₀.left_inv hz]
    exact z.2.1
  refine ⟨{ toFun := f
            invFun := invF
            source := ι ⁻¹' e₀.source
            target := T
            map_source' := fun z hz => hfT z hz
            map_target' := ?_
            left_inv' := ?_
            right_inv' := ?_
            open_source := e₀.open_source.preimage hιc
            open_target := hO.preimage hhc
            continuousOn_toFun := ?_
            continuousOn_invFun := ?_ }, hz₀, ?_⟩
  · intro g hg
    show ι (invF g) ∈ e₀.source
    rw [hιinv g hg]
    exact e₀.map_target hg.1
  · intro z hz
    apply Subtype.ext
    show (invF (f z)).val = z.val
    rw [hinvF _ (hfT z hz), hhf z hz, e₀.left_inv hz]
  · intro g hg
    have hs : ι (invF g) ∈ e₀.source := by
      rw [hιinv g hg]
      exact e₀.map_target hg.1
    have h1 : e₀ (ι (invF g)) = h g := by
      rw [hιinv g hg]
      exact e₀.right_inv hg.1
    have ht : (invF g).val.2 = g.1.1.val := by
      have h2 := hhf _ hs
      rw [h1] at h2
      exact congrArg (fun p => p.2.2) h2
    show ((⟨(invF g).val.2, (invF g).2.2.1⟩, (e₀ (ι (invF g))).1),
      (e₀ (ι (invF g))).2.1) = g
    refine Prod.ext (Prod.ext (Subtype.ext ht) ?_) ?_
    · show (e₀ (ι (invF g))).1 = g.1.2
      rw [h1]
    · show (e₀ (ι (invF g))).2.1 = g.2
      rw [h1]
  · have hc : ContinuousOn (fun z => e₀ (ι z)) (ι ⁻¹' e₀.source) :=
      e₀.continuousOn.comp hιc.continuousOn (fun _ hz => hz)
    refine ContinuousOn.prod (ContinuousOn.prod ?_ hc.fst) hc.snd.fst
    exact ((continuous_snd.comp continuous_subtype_val).subtype_mk _).continuousOn
  · rw [continuousOn_iff_continuous_restrict]
    apply continuous_induced_rng.2
    have e : (Subtype.val ∘ T.restrict invF) = fun g : T => (e₀.symm (h g.val)).val :=
      funext fun g => hinvF g.val g.2
    rw [e]
    exact continuous_subtype_val.comp (e₀.continuousOn_symm.comp_continuous
      (hhc.comp continuous_subtype_val) (fun g => g.2.1))
  · intro z hz
    exact ⟨congrArg Prod.fst (he₀q _ hz), rfl⟩

theorem proved :
    ∀ (V Q R : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
      [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
      [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]
      (U : Set (V × ℝ)), IsOpen U → ∀ (G : V × ℝ → R),
      ContDiffOn ℝ ∞ G (U ∩ {z | 0 ≤ z.2}) →
      ∀ (v₀ : V) (hU : (v₀, (0 : ℝ)) ∈ U) (h₀ : G (v₀, 0) = 0) (q : V →L[ℝ] Q),
      Function.Surjective q →
      (∀ w : R, ∃ v : V, q v = 0 ∧
        fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) (v₀, 0) (v, 0) = w) →
      ∀ (m : ℕ), (m : ℤ) = (Module.finrank ℝ V : ℤ) - Module.finrank ℝ R -
        Module.finrank ℝ Q →
      ∃ e : PartialHomeomorph {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0}
          ((Set.Ici (0 : ℝ) × VFC.Rn m) × Q),
        (⟨(v₀, 0), hU, le_refl _, h₀⟩ : {z : V × ℝ // z ∈ U ∧ 0 ≤ z.2 ∧ G z = 0}) ∈ e.source ∧
        ∀ z ∈ e.source, (e z).2 = q z.val.1 ∧ (e z).1.1.val = z.val.2 := by
  intro V Q R _ _ _ _ _ _ _ _ _ U hU G hG v₀ hUv h₀ q hq hsurj m hm
  classical
  have hext := hasStrictFDerivAt_extend hU hG v₀ hUv
  set L : V × ℝ →L[ℝ] R := fderivWithin ℝ G (U ∩ {z | 0 ≤ z.2}) (v₀, 0) with hL
  let q' : V × ℝ →L[ℝ] Q × ℝ :=
    (q.comp (ContinuousLinearMap.fst ℝ V ℝ)).prod (ContinuousLinearMap.snd ℝ V ℝ)
  let f : V × ℝ →ₗ[ℝ] R × (Q × ℝ) :=
    (L : V × ℝ →ₗ[ℝ] R).prod (q' : V × ℝ →ₗ[ℝ] Q × ℝ)
  have hfsurj : Function.Surjective f := by
    rintro ⟨w, p, s⟩
    obtain ⟨v₂, hv₂⟩ := hq p
    obtain ⟨v₁, hv₁q, hv₁⟩ := hsurj (w - L (v₂, s))
    refine ⟨(v₁ + v₂, s), ?_⟩
    have e1 : ((v₁ + v₂, s) : V × ℝ) = (v₁, 0) + (v₂, s) := by
      rw [Prod.mk_add_mk, zero_add]
    have e2 : L (v₁ + v₂, s) = w := by
      rw [e1, map_add, hv₁]
      abel
    show (L (v₁ + v₂, s), (q (v₁ + v₂), s)) = (w, (p, s))
    rw [e2, map_add, hv₁q, hv₂, zero_add]
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hrange : LinearMap.range f = ⊤ := LinearMap.range_eq_top.2 hfsurj
  rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
    Module.finrank_self] at hrank
  have hK : Module.finrank ℝ (LinearMap.ker f) = m := by omega
  obtain ⟨κ₀, hκ₀⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.ker f).subtype
    (Submodule.ker_subtype _)
  let κ : V × ℝ →L[ℝ] LinearMap.ker f := LinearMap.toContinuousLinearMap κ₀
  have hκ : ∀ x : LinearMap.ker f, κ (x : V × ℝ) = x := fun x => LinearMap.congr_fun hκ₀ x
  let Φ : V × ℝ → R × LinearMap.ker f × (Q × ℝ) := fun z => (extend G L z, κ z, q' z)
  let A : V × ℝ →L[ℝ] R × LinearMap.ker f × (Q × ℝ) := L.prod (κ.prod q')
  have hΦd : HasStrictFDerivAt Φ A (v₀, 0) :=
    hext.prod (κ.hasStrictFDerivAt.prod q'.hasStrictFDerivAt)
  have hAinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h1 : L v = 0 := congrArg Prod.fst hv
    have h2 : κ v = 0 := congrArg (fun p => p.2.1) hv
    have h3 : q' v = 0 := congrArg (fun p => p.2.2) hv
    have hvK : v ∈ LinearMap.ker f := LinearMap.mem_ker.2 (by
      show (L v, q' v) = 0
      rw [h1, h3]
      rfl)
    have h4 := hκ ⟨v, hvK⟩
    rw [h2] at h4
    exact congrArg Subtype.val h4.symm
  have hdim : Module.finrank ℝ (V × ℝ) =
      Module.finrank ℝ (R × LinearMap.ker f × (Q × ℝ)) := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self]
    omega
  have hAsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (A : V × ℝ →ₗ[ℝ] R × LinearMap.ker f × (Q × ℝ))) hdim).1 hAinj
  let Aeq : (V × ℝ) ≃L[ℝ] R × LinearMap.ker f × (Q × ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.ofBijective (A : V × ℝ →ₗ[ℝ] R × LinearMap.ker f × (Q × ℝ))
        ⟨hAinj, hAsurj⟩)
  have hΦs : HasStrictFDerivAt Φ (Aeq : (V × ℝ) →L[ℝ] R × LinearMap.ker f × (Q × ℝ))
      (v₀, 0) := hΦd
  let Ph := hΦs.toPartialHomeomorph Φ
  have hcoe : ∀ z, Ph z = (extend G L z, κ z, q' z) :=
    fun z => congrFun hΦs.toPartialHomeomorph_coe z
  have hsrc : ((v₀, 0) : V × ℝ) ∈ Ph.source := hΦs.mem_toPartialHomeomorph_source
  have hRn : Module.finrank ℝ (VFC.Rn m) = m := by simp [VFC.Rn]
  let ψ : LinearMap.ker f ≃L[ℝ] VFC.Rn m := ContinuousLinearEquiv.ofFinrankEq (hK.trans hRn.symm)
  have hG0 : extend G L (v₀, 0) = 0 := by
    rw [extend_of_nonneg _ _ _ (le_refl (0 : ℝ))]
    exact h₀
  obtain ⟨e₀, he₀, he₀q⟩ := ImplicitAtlas.PhaseOne.zero_set_chart_of_local_homeo Ph
    (extend G L) (fun z => κ z) (fun z => q' z) κ.continuous q'.continuous hcoe
    ψ.toHomeomorph hG0 hsrc
  exact restrict_halfSpace U hU G (extend G L) (extend_of_nonneg G L) (fun v => q v) e₀
    (fun z hz => he₀q z hz) ⟨(v₀, 0), hUv, le_refl _, h₀⟩ he₀

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.Atlas.IFT

end
