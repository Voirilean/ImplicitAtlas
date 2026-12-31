import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts.Readings

/-! Properness and moving intersections of a family with a fixed divisor.
A pointwise implicit function near each hit suffices for a finite, exhaustive
enumeration. No count of intersections is prescribed in advance. -/
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW.SmoothOrient
namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts

variable {m g k : ℕ} (P : CurvePatch g k) {x : Par m} {b : Par m → P.B}
  {O : Set (Par m)}

/-- Uniformize a neighbourhood condition on the entire nearby moving fibre,
without any global extension of the observations to the total space. -/
theorem fibre_tube (ho : O ∈ 𝓝 x) (hb : ContinuousOn b O)
    (D : Par m → P.T → Prop)
    (h : ∀ p, P.F.proj p = b x →
      ∀ᶠ q in 𝓝 (x,p), P.F.proj q.2 = b q.1 → D q.1 q.2) :
    ∀ᶠ v in 𝓝 x, ∀ p, P.F.proj p = b v → D v p := by
  letI := P.geom.base_hausdorff
  obtain ⟨r,hr,hro⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ho
  let K := Metric.closedBall x r
  have hc := P.proper _ ((isCompact_closedBall x r).image_of_continuousOn (hb.mono hro))
  let V := {q : Par m × P.T | P.F.proj q.2 = b q.1 → D q.1 q.2}
  have hsub : ({x} : Set (Par m)) ×ˢ (P.F.proj ⁻¹' (b '' K)) ⊆ interior V := by
    rintro ⟨v,t⟩ ⟨hv,_⟩
    change v = x at hv
    subst v
    apply mem_interior_iff_mem_nhds.mpr
    by_cases ht : P.F.proj t = b x
    · exact h t ht
    obtain ⟨S,T,hS,hT,hs,ht',hd⟩ := t2_separation ht
    have hπ : Tendsto (fun q : Par m × P.T => P.F.proj q.2) (𝓝 (x,t)) (𝓝 (P.F.proj t)) :=
      P.F.proj_continuous.continuousAt.comp continuousAt_snd
    have hb' : Tendsto (fun q : Par m × P.T => b q.1) (𝓝 (x,t)) (𝓝 (b x)) :=
      (hb.continuousAt ho).comp continuousAt_fst
    filter_upwards [hπ (hS.mem_nhds hs),hb' (hT.mem_nhds ht')] with q hq hq'
    intro he
    exact (disjoint_left.mp hd hq (show P.F.proj q.2 ∈ T from he.symm ▸ hq')).elim
  obtain ⟨U,W,hU,_,hx,hw,huv⟩ :=
    generalized_tube_lemma isCompact_singleton hc isOpen_interior hsub
  filter_upwards [hU.mem_nhds (hx (mem_singleton x)),Metric.closedBall_mem_nhds x hr]
    with v hv hv'
  intro p hp
  have hW : p ∈ W := hw (show P.F.proj p ∈ b '' K from ⟨v,hv',hp.symm⟩)
  exact (show (v,p) ∈ V from interior_subset (huv ⟨hv,hW⟩)) hp

/-- Finite central hits from isolation, including the possibility of no hits. -/
theorem central_finite (a : P.B) (Z : Set P.T)
    (hi : ∀ p, P.F.proj p = a → ∀ᶠ q in 𝓝 p, P.F.proj q = a → q ∈ Z → q = p) :
    {t | P.F.proj t = a ∧ t ∈ Z}.Finite := by
  classical
  let C := P.F.proj ⁻¹' ({a} : Set P.B)
  have hc : IsCompact C := P.proper _ isCompact_singleton
  let U (p : P.T) := interior {q : P.T | P.F.proj q = a → q ∈ Z → q = p}
  have hu : C ⊆ ⋃ p, U p := fun p hp =>
    mem_iUnion.mpr ⟨p,mem_interior_iff_mem_nhds.mpr (hi p hp)⟩
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover U (fun _ => isOpen_interior) hu
  refine s.finite_toSet.subset ?_
  rintro q ⟨hq,hz⟩
  obtain ⟨p,hp⟩ := mem_iUnion.mp (hs (show q ∈ C from hq))
  obtain ⟨hp',hqp⟩ := mem_iUnion.mp hp
  have he : q = p := (show P.F.proj q = a → q ∈ Z → q = p from interior_subset hqp) hq hz
  exact he.symm ▸ hp'

/-- A family of local implicit solutions exhausts every nearby intersection,
and distinct central solutions cannot collide. -/
theorem enumerate_hits (ho : O ∈ 𝓝 x) (hb : ContinuousOn b O) (Z : Par m → Set P.T)
    (hmiss : ∀ p, P.F.proj p = b x → p ∉ Z x →
      ∀ᶠ q in 𝓝 (x,p), P.F.proj q.2 = b q.1 → q.2 ∉ Z q.1)
    (hloc : ∀ p, P.F.proj p = b x → p ∈ Z x →
      ∃ t : Par m → P.T, t x = p ∧
        ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g k) 1 t x ∧
        (∀ᶠ v in 𝓝 x, P.F.proj (t v) = b v ∧ t v ∈ Z v) ∧
        ∀ᶠ q in 𝓝 (x,p), P.F.proj q.2 = b q.1 → q.2 ∈ Z q.1 → q.2 = t q.1) :
    ∃ (I : Type) (_ : Finite I) (t : I → Par m → P.T),
      (∀ i, ContMDiffAt 𝓘(ℝ, Par m) 𝓘(ℝ, TotalModel g k) 1 (t i) x) ∧
      ∀ᶠ v in 𝓝 x, Function.Injective (fun i => t i v) ∧
        ∀ p, P.F.proj p = b v ∧ p ∈ Z v ↔ ∃ i, t i v = p := by
  classical
  letI := P.geom.total_hausdorff
  let I := {p : P.T // P.F.proj p = b x ∧ p ∈ Z x}
  have hf : Finite I := by
    apply Set.finite_coe_iff.mpr
    refine central_finite P (b x) (Z x) ?_
    intro p hp
    have hq : Tendsto (fun q : P.T => (x,q)) (𝓝 p) (𝓝 (x,p)) :=
      tendsto_const_nhds.prod_mk_nhds tendsto_id
    by_cases hz : p ∈ Z x
    · obtain ⟨t,ht,_,_,hu⟩ := hloc p hp hz
      filter_upwards [hq.eventually hu] with q hh
      exact fun ha hd => (hh ha hd).trans ht
    · filter_upwards [hq.eventually (hmiss p hp hz)] with q hh
      exact fun ha hd => (hh ha hd).elim
  letI := hf
  choose t ht hs he hu using (fun i : I => hloc i.val i.property.1 i.property.2)
  have hcross : ∀ᶠ v in 𝓝 x, ∀ i j, t i v = t j v → i = j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ => h
    have hne : t i x ≠ t j x := by rw [ht,ht]; exact fun h' => h (Subtype.ext h')
    obtain ⟨S,T,hS,hT,hi,hj,hd⟩ := t2_separation hne
    filter_upwards [(hs i).continuousAt.eventually (hS.eventually_mem hi),
      (hs j).continuousAt.eventually (hT.eventually_mem hj)] with v hv hv'
    exact fun h' => (disjoint_left.mp hd hv (h'.symm ▸ hv')).elim
  have hex := fibre_tube P ho hb (fun v p => p ∈ Z v → ∃ i, t i v = p) (by
    intro p hp
    by_cases hz : p ∈ Z x
    · let i : I := ⟨p,hp,hz⟩
      filter_upwards [hu i] with q hh
      exact fun ha hd => ⟨i,(hh ha hd).symm⟩
    · filter_upwards [hmiss p hp hz] with q hh
      exact fun ha hd => (hh ha hd).elim)
  refine ⟨I,hf,t,hs,?_⟩
  filter_upwards [hcross,hex,eventually_all.mpr he] with v hv ha hd
  refine ⟨fun _ _ h => hv _ _ h,fun p => ⟨fun h => ha p h.1 h.2,?_⟩⟩
  rintro ⟨i,rfl⟩
  exact hd i

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientReadouts
