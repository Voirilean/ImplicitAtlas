import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg.Moving

/-! Lifts of vertical charts as relabellings of moved intersection points. Adapted from
`SliceComparison.Reg.slice_moving`, without the auxiliary stabilization data of a slice. -/

noncomputable section

open scoped Manifold ContDiff Topology
open Filter Set Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Reg

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.ModelLift

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- For a single thickening index `i`, track the `r` distinct intersection points near `0`. -/
theorem exists_moving_one {a : ThickenedMap J β α}
    (enum : ∀ i, ↥(a.u ⁻¹' (α i).D.carrier) ≃ Fin (α i).r)
    {k : ℕ} {p : ℝ} {M : Model a k p} (b : Chart M) [Nonempty a.domain.curve.C] (i : ι) :
    ∃ (U : Set M.U) (y : M.U → Fin (α i).r → a.domain.curve.C),
      IsOpen U ∧ (0 : M.U) ∈ U ∧ U ⊆ b.radius ∧
      (∀ j, y 0 j = ((enum i).symm j).val) ∧
      (∀ j, ContinuousOn (fun t => y t j) U) ∧
      ∀ t ∈ U,
        Set.range (y t) = (vary b.toCoordinates t) ⁻¹' (α i).D.carrier ∧
        Function.Injective (y t) := by
  classical
  haveI : CompactSpace a.domain.curve.C := a.domain.curve.compactSpace_C
  obtain ⟨z₀⟩ := ‹Nonempty a.domain.curve.C›
  have hm0 : movingIdentification (α i) a.domain a.u (a.φ i) := by
    have h0 := (b.extendsMap.2 i).2 0 b.zero_mem
    rwa [b.extendsMap.1, vary_zero] at h0
  obtain ⟨_, _, m₀, f₀, hf₀, _⟩ := hm0
  let x₀ : StableClasses g (n + (α i).r) := DMcoarsePoint _ ((α i).family.obj m₀)
  let Q : CurvePatch g (n + (α i).r) :=
    atlas.charts g (n + (α i).r) (markedRange_iff.mp (α i).range_ok) x₀
  obtain ⟨b₀, hb₀⟩ := atlas.covers g (n + (α i).r) (markedRange_iff.mp (α i).range_ok) x₀
  obtain ⟨e₀⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ _ _).mp hb₀.symm)
  let e₀_aux : AuxiliaryIso (n := n) ((α i).family.obj m₀) (Q.obj b₀) 1 :=
    { lift := e₀.lift
      hom := e₀.hom
      hom_ν := e₀.hom_ν
      hom_mark := fun idx => by
        have haux1 : auxIndex n (1 : Equiv.Perm (Fin (α i).r)) idx = idx := by
          induction idx using Fin.addCases with
          | left l => rw [← finSumFinEquiv_apply_left, auxIndex_apply]; rfl
          | right r => rw [← finSumFinEquiv_apply_right, auxIndex_apply]; rfl
        show e₀.hom (((α i).family.obj m₀).val.mark idx) =
          (Q.obj b₀).val.mark (auxIndex n 1 idx)
        rw [haux1]; exact e₀.hom_mark idx }
  obtain ⟨floc, uloc, hm0_src, _, huloc_src, _, _, _, _, _, _, hloc_all⟩ :=
    ((α i).presentation x₀).1 m₀ b₀ 1 e₀_aux
  let mOf : M.U → (α i).M := fun t => (α i).family.F.proj (b.φ t i z₀)
  have hmOf_cont : ContinuousOn mOf b.radius :=
    (α i).family.geom.projection.continuous.comp_continuousOn
      ((b.extendsMap.2 i).1.comp (continuous_const.prod_mk continuous_id).continuousOn
        (fun _ ht => ⟨mem_univ _, ht⟩))
  have hmOf_eq : ∀ t ∈ b.radius, ∀ (m : (α i).M)
      (f : MarkedCurve.Iso a.domain (dropAux (n := n) (r := (α i).r) ((α i).family.obj m).val)),
      (∀ z, b.φ t i z = ((α i).family.realise m (f.hom z)).val) → mOf t = m := by
    intro t _ m f hf
    change (α i).family.F.proj (b.φ t i z₀) = m
    rw [hf z₀]; exact ((α i).family.realise m (f.hom z₀)).property
  have hmOf0 : mOf 0 = m₀ :=
    hmOf_eq 0 b.zero_mem m₀ f₀ (fun z => by rw [b.extendsMap.1]; exact hf₀ z)
  let U : Set M.U := b.radius ∩ mOf ⁻¹' floc.source
  have hU_open : IsOpen U := hmOf_cont.isOpen_inter_preimage b.isOpen floc.open_source
  have hU_zero : (0 : M.U) ∈ U := ⟨b.zero_mem, by show mOf 0 ∈ floc.source; rw [hmOf0]; exact hm0_src⟩
  have hU_sub : U ⊆ b.radius := inter_subset_left
  have hfib : ∀ t ∈ U, ∃ e : a.domain.curve.C ≃ (Q.obj (floc (mOf t))).val.curve.C,
      (∀ z, uloc (b.φ t i z) = (Q.realise (floc (mOf t)) (e z)).val) ∧
      (∀ z, vary b.toCoordinates t z ∈ (α i).D.carrier ↔
        ∃ j : Fin (α i).r, uloc (b.φ t i z) = Q.F.mark (Fin.natAdd n j) (floc (mOf t))) := by
    intro t ht
    obtain ⟨_, _, mt, ft, hft, hcart⟩ := (b.extendsMap.2 i).2 t ht.1
    have hmt : mt = mOf t := (hmOf_eq t ht.1 mt ft hft).symm
    subst hmt
    obtain ⟨τ, i_aux, hi_aux⟩ := hloc_all (mOf t) ht.2
    refine ⟨ft.hom.trans i_aux.hom, fun z => by rw [hft z, hi_aux (ft.hom z)]; rfl, fun z => ?_⟩
    rw [hcart z]
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨τ⁻¹ j, ?_⟩
      rw [hft z, hi_aux (ft.hom z), hj]
      have hm := i_aux.hom_mark (Fin.natAdd n j)
      change i_aux.hom (((α i).family.obj (mOf t)).val.mark (Fin.natAdd n j)) =
        (Q.obj (floc (mOf t))).val.mark (auxIndex n τ (Fin.natAdd n j)) at hm
      have hn : auxIndex n τ (Fin.natAdd n j) = Fin.natAdd n (τ⁻¹ j) := by
        rw [← finSumFinEquiv_apply_right, auxIndex_apply]; rfl
      rw [hn] at hm; rw [hm, Q.mark]
    · rintro ⟨k, hk⟩
      refine ⟨τ k, ?_⟩
      rw [hft z, hi_aux (ft.hom z), ← Q.mark] at hk
      have heq := (Q.realise (floc (mOf t))).injective (Subtype.ext hk)
      have hm := i_aux.hom_mark (Fin.natAdd n (τ k))
      change i_aux.hom (((α i).family.obj (mOf t)).val.mark (Fin.natAdd n (τ k))) =
        (Q.obj (floc (mOf t))).val.mark (auxIndex n τ (Fin.natAdd n (τ k))) at hm
      have hn : auxIndex n τ (Fin.natAdd n (τ k)) = Fin.natAdd n k := by
        rw [← finSumFinEquiv_apply_right, auxIndex_apply]; simp
      rw [hn] at hm
      exact i_aux.hom.injective (heq.trans hm.symm)
  have hσ_ex : ∀ j : Fin (α i).r, ∃ k : Fin (α i).r,
      uloc (b.φ 0 i ((enum i).symm j).val) = Q.F.mark (Fin.natAdd n k) (floc (mOf 0)) := by
    intro j
    obtain ⟨_, _, hcar0⟩ := hfib 0 hU_zero
    exact (hcar0 _).1 (by rw [vary_zero]; exact ((enum i).symm j).property)
  choose σ hσ using hσ_ex
  have hσ_inj : Function.Injective σ := by
    intro j₁ j₂ h12
    obtain ⟨e, he, _⟩ := hfib 0 hU_zero
    have h1 := hσ j₁; rw [h12, ← hσ j₂, he, he] at h1
    exact (enum i).symm.injective
      (Subtype.ext (e.injective ((Q.realise (floc (mOf 0))).injective (Subtype.ext h1))))
  have hσ_bij : Function.Bijective σ := Finite.injective_iff_bijective.mp hσ_inj
  have hex_uniq : ∀ t ∈ U, ∀ j : Fin (α i).r,
      ∃! z : a.domain.curve.C,
        uloc (b.φ t i z) = Q.F.mark (Fin.natAdd n (σ j)) (floc (mOf t)) := by
    intro t ht j
    obtain ⟨e, he, _⟩ := hfib t ht
    refine ⟨e.symm ((Q.obj (floc (mOf t))).val.mark (Fin.natAdd n (σ j))), ?_, ?_⟩
    · dsimp only; rw [he, e.apply_symm_apply, Q.mark]
    · intro z hz
      rw [he, ← Q.mark] at hz
      have h1 := (Q.realise (floc (mOf t))).injective (Subtype.ext hz)
      exact e.injective (by rw [e.apply_symm_apply]; exact h1)
  let y : M.U → Fin (α i).r → a.domain.curve.C := fun t j =>
    if ht : t ∈ U then (hex_uniq t ht j).choose else ((enum i).symm j).val
  have hy_spec : ∀ t (ht : t ∈ U) j,
      uloc (b.φ t i (y t j)) = Q.F.mark (Fin.natAdd n (σ j)) (floc (mOf t)) := fun t ht j => by
    simp only [y, dif_pos ht]; exact (hex_uniq t ht j).choose_spec.1
  have hy0 : ∀ j, y 0 j = ((enum i).symm j).val := fun j => by
    simp only [y, dif_pos hU_zero]
    exact ((hex_uniq 0 hU_zero j).choose_spec.2 ((enum i).symm j).val (hσ j)).symm
  haveI : T2Space Q.T := Q.geom.total_hausdorff
  have hF_cont : ContinuousOn (fun q : a.domain.curve.C × M.U => uloc (b.φ q.2 i q.1))
      (Set.univ ×ˢ U) := by
    refine uloc.continuousOn.comp ((b.extendsMap.2 i).1.mono (prod_mono Subset.rfl hU_sub)) ?_
    rintro ⟨z, t⟩ ⟨_, ht⟩
    rw [huloc_src]
    obtain ⟨_, _, mt, ft, hft, _⟩ := (b.extendsMap.2 i).2 t ht.1
    have hmt : mt = mOf t := (hmOf_eq t ht.1 mt ft hft).symm
    change (α i).family.F.proj (b.φ t i z) ∈ floc.source
    rw [hft z, ((α i).family.realise mt (ft.hom z)).property, hmt]
    exact ht.2
  have hy_cont : ∀ j, ContinuousOn (fun t => y t j) U := fun j => by
    have hs_cont : ContinuousOn (fun t => Q.F.mark (Fin.natAdd n (σ j)) (floc (mOf t))) U :=
      (Q.sections (Fin.natAdd n (σ j))).continuous.comp_continuousOn
        (floc.continuousOn.comp (hmOf_cont.mono hU_sub) (fun _ ht => ht.2))
    refine continuousOn_of_unique_sol hU_open hF_cont hs_cont (fun t ht => hy_spec t ht j) ?_
    intro t ht z hz
    simp only [y, dif_pos ht]
    exact (hex_uniq t ht j).choose_spec.2 z hz
  refine ⟨U, y, hU_open, hU_zero, hU_sub, hy0, hy_cont, fun t ht => ⟨?_, ?_⟩⟩
  · obtain ⟨_, _, hcart⟩ := hfib t ht
    ext z; constructor
    · rintro ⟨j, rfl⟩; exact (hcart _).2 ⟨σ j, hy_spec t ht j⟩
    · intro hz
      obtain ⟨k, hk⟩ := (hcart z).1 hz
      obtain ⟨j, rfl⟩ := hσ_bij.2 k
      refine ⟨j, ?_⟩
      simp only [y, dif_pos ht]
      exact ((hex_uniq t ht j).choose_spec.2 z hk).symm
  · intro j₁ j₂ h12
    have h1 := hy_spec t ht j₁
    rw [h12, hy_spec t ht j₂, ← Q.mark, ← Q.mark] at h1
    have hmk := (Q.obj (floc (mOf t))).val.legal.1
      ((Q.realise (floc (mOf t))).injective (Subtype.ext h1))
    have hval := congrArg Fin.val hmk
    simp only [Fin.coe_natAdd] at hval
    exact hσ_inj (Fin.ext (by omega))

/-- The lifts of a vertical chart are the relabellings of the moved intersection points,
for any curve patch identified with the domain. -/
theorem lift_moving {a : ThickenedMap J β α} {ℓ : ℕ} (P : CurvePatch g (n+ℓ)) (s : P.B)
    (e : MarkedCurve.Iso a.domain (dropAux (n := n) (r := ℓ) (P.obj s).val))
    (enum : ∀ i, ↥(a.u ⁻¹' (α i).D.carrier) ≃ Fin (α i).r)
    (lift : ∀ i, Relabelling P (α i))
    (central : ∀ i, (s, listPoints P s (fun j => e.hom ((enum i).symm j).val)) ∈ (lift i).domain ∧
      ∀ c, (lift i).lift (listPoints P s (fun j => e.hom ((enum i).symm j).val))
        (P.realise s (e.hom c)).val = a.φ i c)
    {k : ℕ} {p : ℝ} {M : Model a k p} (b : Chart M) :
    ∃ y : M.U → ∀ i, Fin (α i).r → a.domain.curve.C,
      (∀ i j, y 0 i j = ((enum i).symm j).val) ∧
      (∀ i j, ContinuousAt (fun t => y t i j) 0) ∧
      ∀ᶠ t in 𝓝 (0 : M.U), ∀ i,
        Set.range (y t i) = (vary b.toCoordinates t) ⁻¹' (α i).D.carrier ∧
        Function.Injective (y t i) ∧
        (s, listPoints P s (fun j => e.hom (y t i j))) ∈ (lift i).domain ∧
        ∀ z, (lift i).lift (listPoints P s (fun j => e.hom (y t i j)))
          (P.realise s (e.hom z)).val = b.φ t i z := by
  classical
  by_cases hC : Nonempty a.domain.curve.C
  swap
  · haveI : IsEmpty a.domain.curve.C := not_nonempty_iff.mp hC
    refine ⟨fun _ i j => ((enum i).symm j).val, fun _ _ => rfl,
      fun _ _ => continuousAt_const, Eventually.of_forall fun t i => ?_⟩
    refine ⟨by ext z; exact isEmptyElim z,
      fun j => isEmptyElim ((enum i).symm j).val,
      (central i).1, fun z => isEmptyElim (α := a.domain.curve.C) z⟩
  haveI := hC
  choose U y₀ hU_open hU_zero hU_sub hy0 hy_cont hU_prop using
    fun i => exists_moving_one enum b i
  let y : M.U → ∀ i, Fin (α i).r → a.domain.curve.C := fun t i => y₀ i t
  have hiso_cont : Continuous e.hom := iso_hom_continuous e
  let pts : M.U → ∀ i, Fin (α i).r → P.T := fun t i =>
    listPoints P s (fun j => e.hom (y t i j))
  have hpts_cont : ∀ i, ContinuousOn (fun t => pts t i) (U i) := fun i =>
    continuousOn_pi.2 fun j =>
      continuous_subtype_val.comp_continuousOn
        ((P.realise s).continuous.comp_continuousOn
          (hiso_cont.comp_continuousOn (hy_cont i j)))
  let W_i : ι → Set M.U := fun i => U i ∩ {t | (s, pts t i) ∈ (lift i).domain}
  have hWi_open : ∀ i, IsOpen (W_i i) := fun i =>
    (continuousOn_const.prod (hpts_cont i)).isOpen_inter_preimage (hU_open i) (lift i).isOpen
  have hWi_zero : ∀ i, (0 : M.U) ∈ W_i i := fun i => by
    refine ⟨hU_zero i, ?_⟩
    change (s, pts 0 i) ∈ (lift i).domain
    have heq : pts 0 i = listPoints P s (fun j => e.hom ((enum i).symm j).val) := by
      funext j; simp only [pts, listPoints, y, hy0 i j]
    rw [heq]; exact (central i).1
  let W : Set M.U := ⋂ i, W_i i
  have hW_open : IsOpen W := isOpen_iInter_of_finite hWi_open
  have hW_zero : (0 : M.U) ∈ W := mem_iInter.2 hWi_zero
  let ψ : M.U → Lifts a := fun t i z =>
    (lift i).lift (pts t i) (P.realise s (e.hom z)).val
  have hψ0 : ψ 0 = a.φ := by
    funext i z
    have heq : pts 0 i = listPoints P s (fun j => e.hom ((enum i).symm j).val) := by
      funext j; simp only [pts, listPoints, y, hy0 i j]
    simp only [ψ, heq]; exact (central i).2 z
  have hψ_ext : ExtendsOn b.toCoordinates W ψ := by
    refine ⟨hψ0, fun i => ⟨?_, ?_⟩⟩
    · have hdom_sub : ∀ q ∈ (Set.univ : Set a.domain.curve.C) ×ˢ W,
          (pts q.2 i, (P.realise s (e.hom q.1)).val) ∈
            {r : (Fin (α i).r → P.T) × P.T |
              (P.F.proj r.2, r.1) ∈ (lift i).domain ∧
              ∀ j, P.F.proj (r.1 j) = P.F.proj r.2} := by
        rintro ⟨z, t⟩ ⟨_, ht⟩
        have hti : t ∈ W_i i := mem_iInter.1 ht i
        have hpz : P.F.proj (P.realise s (e.hom z)).val = s :=
          (P.realise s (e.hom z)).property
        exact ⟨by rw [hpz]; exact hti.2,
          fun j => by rw [hpz]; exact (P.realise s (e.hom (y t i j))).property⟩
      have hpair : ContinuousOn (fun q : a.domain.curve.C × M.U =>
          (pts q.2 i, (P.realise s (e.hom q.1)).val)) (Set.univ ×ˢ W) :=
        ((hpts_cont i).comp continuous_snd.continuousOn (fun _ hq => (mem_iInter.1 hq.2 i).1)).prod
          ((continuous_subtype_val.comp ((P.realise s).continuous.comp hiso_cont)).comp
            continuous_fst).continuousOn
      exact (lift i).smooth.continuousOn.comp hpair hdom_sub
    · intro t ht
      have hti : t ∈ W_i i := mem_iInter.1 ht i
      obtain ⟨hbdry, htrans, _⟩ := (b.extendsMap.2 i).2 t (hU_sub i hti.1)
      obtain ⟨_, m, σ', e', he⟩ := (lift i).classifies s (fun j => e.hom (y t i j)) hti.2
      let f_iso : MarkedCurve.Iso a.domain
          (dropAux (n := n) (r := (α i).r) ((α i).family.obj m).val) :=
        { lift := e.lift.trans e'.lift
          hom := e.hom.trans e'.hom
          hom_ν := fun z => by
            change e'.hom (e.hom (a.domain.curve.ν z)) = _
            rw [e.hom_ν z]; exact e'.hom_ν (e.lift z)
          hom_mark := fun l => by
            have h1 : e.hom (a.domain.mark l) = (P.obj s).val.mark (Fin.castAdd ℓ l) := e.hom_mark l
            have h2 := e'.hom_mark (finSumFinEquiv (Sum.inl l : Fin n ⊕ Fin (α i).r))
            rw [remarkCurve_old] at h2
            show e'.hom (e.hom (a.domain.mark l)) = ((α i).family.obj m).val.mark (Fin.castAdd (α i).r l)
            rw [h1, h2]
            show ((α i).family.obj m).val.mark (auxIndex n σ' (finSumFinEquiv (Sum.inl l))) = _
            rw [auxIndex_apply]; rfl }
      refine ⟨hbdry, htrans, m, f_iso, fun z => he (e.hom z), fun z => ?_⟩
      change z ∈ (vary b.toCoordinates t) ⁻¹' (α i).D.carrier ↔ _
      rw [← (hU_prop i t hti.1).1]
      constructor
      · rintro ⟨j, rfl⟩
        refine ⟨σ'⁻¹ j, ?_⟩
        have h2 := e'.hom_mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin (α i).r))
        rw [remarkCurve_new] at h2
        show e'.hom (e.hom (y t i j)) =
          ((α i).family.obj m).val.mark (Fin.natAdd n (σ'⁻¹ j))
        rw [h2]
        show ((α i).family.obj m).val.mark
            (auxIndex n σ' (finSumFinEquiv (Sum.inr j))) = _
        rw [auxIndex_apply]; rfl
      · rintro ⟨k, hk⟩
        refine ⟨σ' k, ?_⟩
        have h2 := e'.hom_mark (finSumFinEquiv (Sum.inr (σ' k) : Fin n ⊕ Fin (α i).r))
        rw [remarkCurve_new] at h2
        change e'.hom (e.hom (y t i (σ' k))) =
          ((α i).family.obj m).val.mark
            (auxIndex n σ' (finSumFinEquiv (Sum.inr (σ' k)))) at h2
        have haux : ((α i).family.obj m).val.mark
            (auxIndex n σ' (finSumFinEquiv (Sum.inr (σ' k)))) =
            ((α i).family.obj m).val.mark (Fin.natAdd n k) := by
          rw [auxIndex_apply]; simp
        rw [haux] at h2
        exact (e.hom.trans e'.hom).injective (h2.trans hk.symm)
  have heq_lifts : ψ =ᶠ[𝓝 (0 : M.U)] b.φ :=
    LiftUniqueness.extendsOn_eventuallyEq b.toCoordinates (hW_open.mem_nhds hW_zero)
      (b.isOpen.mem_nhds b.zero_mem) hψ_ext b.extendsMap
  refine ⟨y, hy0, fun i j => (hy_cont i j).continuousAt ((hU_open i).mem_nhds (hU_zero i)), ?_⟩
  filter_upwards [heq_lifts, hW_open.mem_nhds hW_zero] with t ht htw i
  have hti : t ∈ W_i i := mem_iInter.1 htw i
  exact ⟨(hU_prop i t hti.1).1, (hU_prop i t hti.1).2, hti.2,
    fun z => congrFun (congrFun ht i) z⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.Stabilization.ModelLift
