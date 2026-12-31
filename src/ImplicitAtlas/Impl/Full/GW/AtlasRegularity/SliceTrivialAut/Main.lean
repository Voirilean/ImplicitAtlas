import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Limit

/-!
# Trivial automorphisms persist near the centre of a slice (Pardon, Proposition 9.2.6)

If the central thickened map of a slice has no nontrivial automorphism, then neither has any
stable representative of a nearby solution.  With at least one thickening datum this is immediate,
since the framing is injective.  Without thickening data we argue along an ultrafilter: the
automorphisms of nearby solutions converge to an automorphism of the central map, hence to the
identity, so they eventually fix all the crossings with the incidence divisor.  Labelling those
crossings places the solutions in a versal family, where an automorphism which converges to the
identity is the identity.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Main

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- A solution of the slice carries a nontrivial automorphism of its domain which preserves the
original marks and the map. -/
def HasAut {a : ThickenedMap J β α} (S : Slice a) (t : S.Solutions) : Prop :=
  ∃ τ : MarkedCurve.Iso (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
      (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val),
    (∃ x : (S.P.obj t.val.base).val.curve.C,
      (show (S.P.obj t.val.base).val.curve.C ≃ (S.P.obj t.val.base).val.curve.C
        from τ.hom) x ≠ x) ∧
    ∀ x : (S.P.obj t.val.base).val.curve.C,
      t.val.map (S.P.realise t.val.base
        ((show (S.P.obj t.val.base).val.curve.C ≃ (S.P.obj t.val.base).val.curve.C
          from τ.hom) x)) = t.val.map (S.P.realise t.val.base x)

/-- A nontrivial automorphism of a stable representative gives one of the solution. -/
theorem hasAut_of_same {a : ThickenedMap J β α} (S : Slice a) (t : S.Solutions)
    (b : StableThickened J β α) (h : S.Same t b.classOf)
    (σ : Equiv.Perm b.val.domain.curve.C) (hσ : σ ∈ thickAut b.val) (hne : σ ≠ Equiv.refl _) :
    HasAut S t := by
  obtain ⟨r, hr, e, -, hu, -⟩ := h
  obtain ⟨f⟩ := Quotient.exact hr
  obtain ⟨⟨φ, hφ⟩, hmark, hmap, -⟩ := hσ
  let σI : MarkedCurve.Iso b.val.domain b.val.domain := ⟨φ, σ, hφ, hmark⟩
  let τ := e.symm.trans (f.hom.trans (σI.trans (f.hom.symm.trans e)))
  refine ⟨τ, ?_, fun x => ?_⟩
  · by_contra hc
    push_neg at hc
    refine hne (Equiv.ext fun y => ?_)
    have h1 : e.hom (f.hom.hom.symm (σ (f.hom.hom (e.hom.symm (e.hom (f.hom.hom.symm y)))))) =
        e.hom (f.hom.hom.symm y) := hc (e.hom (f.hom.hom.symm y))
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply] at h1
    exact f.hom.hom.symm.injective (e.hom.injective h1)
  · show t.val.map (S.P.realise t.val.base
        (e.hom (f.hom.hom.symm (σ (f.hom.hom (e.hom.symm x)))))) = _
    have h1 : r.val.u (f.hom.hom.symm (σ (f.hom.hom (e.hom.symm x)))) =
        r.val.u (e.hom.symm x) := by
      rw [f.u_eq, Equiv.apply_symm_apply, hmap, ← f.u_eq]
    rw [hu, h1, ← hu]
    exact congrArg (fun y => t.val.map (S.P.realise t.val.base y)) (e.hom.apply_symm_apply x)

/-- Along an ultrafilter of solutions tending to the centre, the solutions cannot all carry
nontrivial automorphisms if the central map has none. -/
theorem no_family [IsEmpty ι] {a : ThickenedMap J β α} (S : Slice a) (hol : atlas.Holomorphic)
    (hass : S.Assembled) (htriv : ∀ e ∈ thickAut a, e = Equiv.refl _)
    (hc : S.center.IsModuliPoint S.input) {K : Type} (U : Ultrafilter K) (t : K → S.Solutions)
    (ht : Tendsto t U (𝓝 ⟨S.center, hc⟩))
    (E : ∀ k, MarkedCurve.Iso (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t k).val.base).val)
      (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t k).val.base).val))
    (hE : ∀ k (x : (S.P.obj (t k).val.base).val.curve.C),
      (t k).val.map (S.P.realise (t k).val.base ((E k).hom x)) =
        (t k).val.map (S.P.realise (t k).val.base x))
    (hne : ∀ᶠ k in (U : Filter K), ∃ x : (S.P.obj (t k).val.base).val.curve.C,
      (show (S.P.obj (t k).val.base).val.curve.C ≃ (S.P.obj (t k).val.base).val.curve.C
        from (E k).hom) x ≠ x) : False := by
  haveI : T2Space X := M.hausdorff
  haveI := S.P.geom.total_hausdorff
  haveI := S.P.geom.base_hausdorff
  obtain ⟨σ, hσ, hlim⟩ := Limit.limit S hol hass hc U t t ht ht E hE
  have hσ1 : σ = Equiv.refl _ := htriv σ hσ
  obtain ⟨hfin, y, hy, hp⟩ := Persist.persist S hol hass hc U t ht
  haveI := hfin
  have hlimz : ∀ (z : a.domain.curve.C) (x : ∀ k, (S.P.obj (t k).val.base).val.curve.C),
      Tendsto (fun k => (S.P.realise (t k).val.base (x k)).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom z)).val) →
      Tendsto (fun k => (S.P.realise (t k).val.base ((E k).hom (x k))).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom z)).val) := by
    intro z x hx
    have h := hlim z x hx
    rw [hσ1] at h
    exact h
  -- eventually every crossing is fixed
  have hmatch : ∀ᶠ k in (U : Filter K),
      ∃ s : ↥(a.u ⁻¹' S.stab.D.carrier) → ↥(a.u ⁻¹' S.stab.D.carrier),
        ∀ z, (E k).hom (y z k) = y (s z) k := by
    filter_upwards [hp] with k h1
    have : ∀ z, ∃ z', (E k).hom (y z k) = y z' k := by
      intro z
      refine (h1.2.2.2 ((E k).hom (y z k))).1 ?_
      rw [hE]
      exact (h1.2.2.2 (y z k)).2 ⟨z, rfl⟩
    choose s hs using this
    exact ⟨s, hs⟩
  obtain ⟨s, hs⟩ := Limit.ultra_exists U hmatch
  have hs1 : ∀ z, s z = z := by
    intro z
    have h1 := hlimz z.val (fun k => y z k) (hy z)
    have h2 : Tendsto (fun k => (S.P.realise (t k).val.base ((E k).hom (y z k))).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom (s z).val)).val) :=
      (hy (s z)).congr' (hs.mono fun k hk => by
        show _ = (S.P.realise (t k).val.base ((E k).hom (y z k))).val
        rw [hk z])
    have h3 := tendsto_nhds_unique h2 h1
    have h4 : S.iso.hom (s z).val = S.iso.hom z.val :=
      (S.P.realise S.s).injective (Subtype.ext h3)
    exact Subtype.ext (S.iso.hom.injective h4)
  have hfix : ∀ᶠ k in (U : Filter K), ∀ z, (E k).hom (y z k) = y z k := by
    filter_upwards [hs] with k hk z
    rw [hk z, hs1 z]
  -- label all crossings and place the solutions in a versal family
  set r := Nat.card ↥(a.u ⁻¹' S.stab.D.carrier) with hr_def
  let e : Fin r ≃ ↥(a.u ⁻¹' S.stab.D.carrier) := (Finite.equivFin _).symm
  have hℓr : S.stab.ℓ ≤ r := by
    have h : Function.Injective (fun j : Fin S.stab.ℓ =>
        (⟨S.stab.y j, (S.stab.hits j).1⟩ : ↥(a.u ⁻¹' S.stab.D.carrier))) :=
      fun i j h => Limit.added_injective S (congrArg Subtype.val h)
    simpa [hr_def] using Nat.card_le_card_of_injective _ h
  have hr : stableRange g (n+r) := by
    have h := S.stab.range_ok
    unfold stableRange at h ⊢
    omega
  have hlegal : legalMarks (S.P.obj S.s).val.curve.ν
      (newLabels (n := n) (ℓ := S.stab.ℓ) (S.P.obj S.s).val (fun j => S.iso.hom (e j).val)) := by
    refine Chart.legal_new (S.P.obj S.s).val _ ?_ ?_ ?_
    · exact fun i j h => e.injective (Subtype.ext (S.iso.hom.injective h))
    · intro i j h
      rw [Limit.chart_mark S] at h
      exact (Limit.crossing_free S (e j).2).2 i (S.iso.hom.injective h)
    · exact fun j => Persist.iso_not_mem_nodes S (Limit.crossing_free S (e j).2).1
  have hstab : IsStable (markedRelation g (n+r))
      (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj S.s).val
        (fun j => S.iso.hom (e j).val) hlegal) := by
    refine Limit.stable_remark _ (S.P.obj S.s).property _ hlegal fun i => ?_
    obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    rcases i' with i' | j
    · refine ⟨finSumFinEquiv (Sum.inl i'), ?_⟩
      rw [remarkCurve_old, finSumFinEquiv_apply_left]
    · obtain ⟨m, hm⟩ := e.surjective ⟨S.stab.y j, (S.stab.hits j).1⟩
      refine ⟨finSumFinEquiv (Sum.inr m), ?_⟩
      rw [remarkCurve_new, Limit.chart_mark_new S, hm]
  have hbase : Tendsto (fun k => (t k).val.base) U (𝓝 S.s) :=
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp
      ((continuous_subtype_val.tendsto _).comp ht)
  have hP := Persist.holomorphicPatch S hol
  obtain ⟨Q, -, c₀, c, ev, ev₀, κ₀, hc₀, he₀, hev, hk⟩ :=
    Chart.labelled_chart (n := n) (ℓ := S.stab.ℓ) (r := r) (P := S.P) hP S.stab.range_ok hr
      (U : Filter K) (fun k => (t k).val.base) S.s hbase (fun k j => y (e j) k)
      (fun j => S.iso.hom (e j).val) hlegal (fun j => hy (e j)) hstab
  haveI := Q.geom.base_hausdorff
  haveI := Q.geom.total_hausdorff
  -- the automorphisms act on the versal family through its finite group
  have hγ : ∀ᶠ k in (U : Filter K), ∃ γ : Q.G, γ • c k = c k ∧
      ∀ v, γ • ev k (S.P.realise (t k).val.base v).val =
        ev k (S.P.realise (t k).val.base ((E k).hom v)).val := by
    filter_upwards [hfix, hk] with k hf h1
    obtain ⟨l1, κ, hκ⟩ := h1
    have hmark : ∀ i : Fin (n+r),
        (show (S.P.obj (t k).val.base).val.curve.C ≃ (S.P.obj (t k).val.base).val.curve.C
          from (E k).hom)
          ((remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj (t k).val.base).val
            (fun j => y (e j) k) l1).mark i) =
        (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj (t k).val.base).val
          (fun j => y (e j) k) l1).mark i := by
      intro i
      obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
      rcases i' with i' | j
      · rw [remarkCurve_old]
        exact (E k).hom_mark i'
      · rw [remarkCurve_new]
        exact hf (e j)
    let E' : MarkedCurve.Iso
        (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj (t k).val.base).val
          (fun j => y (e j) k) l1)
        (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj (t k).val.base).val
          (fun j => y (e j) k) l1) := ⟨(E k).lift, (E k).hom, (E k).hom_ν, hmark⟩
    obtain ⟨γ, ⟨hγ1, hγ2⟩, -⟩ := Q.full (c k) (c k) (κ.symm.trans (E'.trans κ))
    refine ⟨γ, hγ1, fun v => ?_⟩
    rw [hκ, hκ]
    refine (hγ2 (κ.hom v)).trans ?_
    show (Q.realise (c k) (κ.hom (E'.hom (κ.hom.symm (κ.hom v))))).val = _
    rw [Equiv.symm_apply_apply]
    rfl
  obtain ⟨γ, hγk⟩ := Limit.ultra_exists U hγ
  have hγc : γ • c₀ = c₀ := by
    have h2 : Tendsto (fun k => γ • c k) U (𝓝 (γ • c₀)) :=
      ((Q.actB γ).continuous.tendsto c₀).comp hc₀
    exact tendsto_nhds_unique (h2.congr' (hγk.mono fun k hk => hk.1)) hc₀
  have hγpt : ∀ w, γ • (Q.realise c₀ (κ₀.hom w)).val = (Q.realise c₀ (κ₀.hom w)).val := by
    intro w
    have hm : ∀ k, Continuous (t k).val.map := fun k =>
      Graph.continuous_map _ (t k).property.choose_spec.1
    have htv : Tendsto (fun k => (t k).val) U (𝓝 S.center) :=
      (continuous_subtype_val.tendsto _).comp ht
    obtain ⟨x, hx⟩ := Graph.exists_tendsto (I := S.input) U (fun k => (t k).val) S.center
      htv hm (S.P.realise S.s w)
    obtain ⟨v, hv⟩ : ∃ v : ∀ k, (S.P.obj (t k).val.base).val.curve.C,
        ∀ k, S.P.realise (t k).val.base (v k) = x k :=
      ⟨fun k => (S.P.realise (t k).val.base).symm (x k),
        fun k => Homeomorph.apply_symm_apply _ _⟩
    have hx' : Tendsto (fun k => (S.P.realise (t k).val.base (v k)).val) U
        (𝓝 (S.P.realise S.s w).val) := hx.congr fun k => by rw [hv k]
    have hw : S.iso.hom (S.iso.hom.symm w) = w := Equiv.apply_symm_apply _ _
    have hEx := hlimz (S.iso.hom.symm w) v (by rw [hw]; exact hx')
    rw [hw] at hEx
    have h1 := hev (fun k => (S.P.realise (t k).val.base (v k)).val) _
      (S.P.realise S.s w).property hx'
      (Eventually.of_forall fun k => (S.P.realise (t k).val.base (v k)).property)
    have h2 := hev (fun k => (S.P.realise (t k).val.base ((E k).hom (v k))).val) _
      (S.P.realise S.s w).property hEx
      (Eventually.of_forall fun k => (S.P.realise (t k).val.base ((E k).hom (v k))).property)
    rw [he₀] at h1 h2
    have h3 : Tendsto (fun k => γ • ev k (S.P.realise (t k).val.base (v k)).val) U
        (𝓝 (γ • (Q.realise c₀ (κ₀.hom w)).val)) :=
      ((Q.actT γ).continuous.tendsto _).comp h1
    exact tendsto_nhds_unique (h3.congr' (hγk.mono fun k hk => hk.2 (v k))) h2
  have hγ1 : γ = 1 := by
    obtain ⟨γ', -, huniq⟩ := Q.full c₀ c₀ (MarkedCurve.Iso.refl _)
    have a1 : γ = γ' := by
      refine huniq γ ⟨hγc, fun x => ?_⟩
      obtain ⟨w, rfl⟩ : ∃ w, κ₀.hom w = x := κ₀.hom.surjective x
      exact hγpt w
    have a2 : (1 : Q.G) = γ' :=
      huniq 1 ⟨one_smul _ _, fun x => one_smul _ _⟩
    exact a1.trans a2.symm
  obtain ⟨k, ⟨v, hv⟩, hγk', hk'⟩ := (hne.and (hγk.and hk)).exists
  obtain ⟨l2, κ, hκ⟩ := hk'
  have h := hγk'.2 v
  rw [hγ1, one_smul, hκ, hκ] at h
  exact hv (κ.hom.injective ((Q.realise (c k)).injective (Subtype.ext h))).symm

/-- Proposition 9.2.6: if the central map of a slice has no nontrivial automorphism, then neither
has any stable representative of a nearby solution. -/
theorem proved : ∀ {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
      {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
      {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
      (a : StableThickened J β α) (S : Slice a.val),
      atlas.Holomorphic → S.Assembled →
      (∀ e ∈ thickAut a.val, e = Equiv.refl _) →
      ∀ hc : S.center.IsModuliPoint S.input,
      ∀ᶠ t in 𝓝 (⟨S.center, hc⟩ : S.Solutions),
        ∀ b : StableThickened J β α, S.Same t b.classOf →
          ∀ e ∈ thickAut b.val, e = Equiv.refl _ := by
  intro g n V X _ _ _ _ M atlas J β ι _ α a S hol hass htriv hc
  cases isEmpty_or_nonempty ι with
  | inr _ => exact Eventually.of_forall fun t b _ => thickAut_trivial b
  | inl _ =>
    have key : ∀ᶠ t in 𝓝 (⟨S.center, hc⟩ : S.Solutions), ¬ HasAut S t := by
      by_contra h
      have h' : ∃ᶠ t in 𝓝 (⟨S.center, hc⟩ : S.Solutions), HasAut S t := h
      haveI := Filter.frequently_iff_neBot.1 h'
      let U : Ultrafilter S.Solutions :=
        Ultrafilter.of (𝓝 (⟨S.center, hc⟩ : S.Solutions) ⊓ 𝓟 {t | HasAut S t})
      have hU : (U : Filter S.Solutions) ≤
          𝓝 (⟨S.center, hc⟩ : S.Solutions) ⊓ 𝓟 {t | HasAut S t} := Ultrafilter.of_le _
      have hbad : ∀ᶠ t in (U : Filter S.Solutions), HasAut S t :=
        (hU.trans inf_le_right) (mem_principal_self _)
      classical
      let E : ∀ t : S.Solutions,
          MarkedCurve.Iso (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val)
            (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t.val.base).val) :=
        fun t => if h : HasAut S t then h.choose else MarkedCurve.Iso.refl _
      refine no_family S hol hass htriv hc U (fun t => t) (hU.trans inf_le_left) E ?_ ?_
      · intro t x
        by_cases h : HasAut S t
        · simp only [E, dif_pos h]
          exact h.choose_spec.2 x
        · simp only [E, dif_neg h]
          rfl
      · filter_upwards [hbad] with t h
        simp only [E, dif_pos h]
        exact h.choose_spec.1
    filter_upwards [key] with t ht b hb σ hσ
    by_contra hne
    exact ht (hasAut_of_same S t b hb σ hσ hne)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Main
