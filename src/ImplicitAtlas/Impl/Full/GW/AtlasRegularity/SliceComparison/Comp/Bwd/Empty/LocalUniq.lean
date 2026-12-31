import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Limit
import ImplicitAtlas.Impl.Full.GW.VerticalRegularity.Charts

/-!
# Local Left-Injectivity of `Slice.Same` for `IsEmpty ↥B`

Proves that for an assembled B.1 slice `S` around `a` with `IsEmpty ↥B` and trivial
`thickAut a.val` (derived from `forget hs a.classOf hx ∈ locus J β (FinFam data A)`), there is
an open neighborhood `W₀` of `⟨S.center, hc⟩` in `S.Solutions` on which `S.Same z₁ y` and
`S.Same z₂ y` imply `z₁ = z₂`.
-/

noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.LocalUniq

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}

/-- When `IsEmpty ↥B`, membership of `forget hs a.classOf hx` in `locus J β (FinFam data A)`
implies `thickAut a.val` is trivial. -/
theorem empty_thickAut_trivial {Idx : Type} [DecidableEq Idx]
    (data : Idx → ThickeningDatum g n atlas J) {A B : Finset Idx} (hAB : A ⊆ B)
    [IsEmpty ↥B] (hs : ForgetStable (data := data) β A B hAB)
    (a : StableThickened J β (FinFam data B))
    (hx : a.classOf ∈ zeroLocus data β A B)
    (hlocus : forget hs a.classOf hx ∈ locus J β (FinFam data A)) :
    ∀ e ∈ thickAut a.val, e = Equiv.refl _ := by
  haveI : IsEmpty ↥A := ⟨fun i => isEmptyElim (⟨i.1, hAB i.2⟩ : ↥B)⟩
  obtain ⟨a', ha'_eq, _, _, _, b, hb_reg⟩ := hlocus
  have htriv' : ∀ e ∈ thickAut a'.val, e = Equiv.refl _ := (b.criterion.mp hb_reg).2
  have hmk : forget hs a.classOf hx =
      StableThickened.classOf ⟨a.val.restrict hAB (fun k => isEmptyElim k),
        hs a.val (fun k => isEmptyElim k) a.2⟩ :=
    forget_mk hs a (fun k => isEmptyElim k) hx
  rw [hmk] at ha'_eq
  obtain ⟨e_iso⟩ := Quotient.exact (s := thickenedSetoid J β (FinFam data A)) ha'_eq
  intro τ hτ
  obtain ⟨⟨φ, hφ⟩, hmark, hmap, _⟩ := hτ
  let τ' : Equiv.Perm a'.val.domain.curve.C :=
    e_iso.hom.hom.trans (τ.trans e_iso.hom.hom.symm)
  have hτ'_mem : τ' ∈ thickAut a'.val := by
    refine ⟨⟨e_iso.hom.lift.trans (φ.trans e_iso.hom.lift.symm), fun z => ?_⟩,
      fun i => ?_, fun z => ?_, fun i => isEmptyElim i⟩
    · change e_iso.hom.hom.symm (τ (e_iso.hom.hom (a'.val.domain.curve.ν z))) =
        a'.val.domain.curve.ν (e_iso.hom.lift.symm (φ (e_iso.hom.lift z)))
      have h1 : e_iso.hom.hom (a'.val.domain.curve.ν z) =
          a.val.domain.curve.ν (e_iso.hom.lift z) := e_iso.hom.hom_ν z
      have h2 : τ (a.val.domain.curve.ν (e_iso.hom.lift z)) =
          a.val.domain.curve.ν (φ (e_iso.hom.lift z)) := hφ (e_iso.hom.lift z)
      have h3 : e_iso.hom.hom (a'.val.domain.curve.ν (e_iso.hom.lift.symm (φ (e_iso.hom.lift z)))) =
          a.val.domain.curve.ν (φ (e_iso.hom.lift z)) := by
        have h := e_iso.hom.hom_ν (e_iso.hom.lift.symm (φ (e_iso.hom.lift z)))
        simpa [Diffeomorph.apply_symm_apply] using h
      rw [h1, h2, ← h3, Equiv.symm_apply_apply]
    · change e_iso.hom.hom.symm (τ (e_iso.hom.hom (a'.val.domain.mark i))) = a'.val.domain.mark i
      have hm1 : e_iso.hom.hom (a'.val.domain.mark i) = a.val.domain.mark i := e_iso.hom.hom_mark i
      rw [hm1, hmark i, ← hm1, Equiv.symm_apply_apply]
    · change a'.val.u (e_iso.hom.hom.symm (τ (e_iso.hom.hom z))) = a'.val.u z
      have hu1 : a'.val.u (e_iso.hom.hom.symm (τ (e_iso.hom.hom z))) =
          a.val.u (τ (e_iso.hom.hom z)) := by
        have h := e_iso.u_eq (e_iso.hom.hom.symm (τ (e_iso.hom.hom z)))
        simpa only [ThickenedMap.restrict, Equiv.apply_symm_apply] using h
      have hu2 : a.val.u (e_iso.hom.hom z) = a'.val.u z := (e_iso.u_eq z).symm
      rw [hu1, hmap, hu2]
  have hτ'_eq : τ' = Equiv.refl _ := htriv' τ' hτ'_mem
  ext z
  have h1 : e_iso.hom.hom.symm (τ (e_iso.hom.hom (e_iso.hom.hom.symm z))) =
      e_iso.hom.hom.symm z :=
    congrArg (fun f : Equiv.Perm a'.val.domain.curve.C => f (e_iso.hom.hom.symm z)) hτ'_eq
  rw [Equiv.apply_symm_apply] at h1
  exact e_iso.hom.hom.symm.injective h1

/-- Two `S.Solutions` with `IsEmpty ι` are equal as soon as their bases and maps coincide. -/
private lemma solutions_eq_of_base_map {ι : Type} [Fintype ι] [IsEmpty ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α} (S : Slice a)
    {z₁ z₂ : S.Solutions} (hbase : z₁.val.base = z₂.val.base)
    (hmap : ∀ p : S.P.F.fibre z₁.val.base,
      z₁.val.map p = z₂.val.map ⟨p.1, p.2.trans hbase⟩) : z₁ = z₂ := by
  apply Subtype.ext
  rcases z₁ with ⟨⟨b₁, m₁, pts₁, par₁⟩, _⟩
  rcases z₂ with ⟨⟨b₂, m₂, pts₂, par₂⟩, _⟩
  dsimp only at hbase hmap
  subst hbase
  have hm : m₁ = m₂ := funext hmap
  have hpts : pts₁ = pts₂ := funext fun i => by
    have hzero : (∑ j : ι, (α j).r) = 0 := Finset.sum_of_isEmpty _
    exact (Nat.not_lt_zero i.val (hzero ▸ i.isLt)).elim
  have hpar : par₁ = par₂ := by
    apply S.coeff.injective
    funext i
    exact isEmptyElim i
  subst hm hpts hpar
  rfl

set_option maxHeartbeats 1600000 in
/-- Local left-injectivity of `S.Same` near `⟨S.center, hc⟩` when `IsEmpty ι`. -/
theorem local_left_injective {ι : Type} [Fintype ι] [IsEmpty ι]
    {α : ι → ThickeningDatum g n atlas J} {a : ThickenedMap J β α} (S : Slice a)
    (hol : atlas.Holomorphic) (hass : S.Assembled)
    (htriv : ∀ e ∈ thickAut a, e = Equiv.refl _)
    (hc : S.center.IsModuliPoint S.input) :
    ∃ W : Set S.Solutions, IsOpen W ∧ (⟨S.center, hc⟩ : S.Solutions) ∈ W ∧
      ∀ z₁ ∈ W, ∀ z₂ ∈ W, ∀ y : ThickenedMapSpace J β α,
        S.Same z₁ y → S.Same z₂ y → z₁ = z₂ := by
  haveI : T2Space X := M.hausdorff
  haveI : T2Space S.P.T := S.P.geom.total_hausdorff
  haveI : T2Space S.P.B := S.P.geom.base_hausdorff
  by_contra hno
  let t₀ : S.Solutions := ⟨S.center, hc⟩
  let Bad : Set (S.Solutions × S.Solutions) :=
    {p | p.1 ≠ p.2 ∧ ∃ y, S.Same p.1 y ∧ S.Same p.2 y}
  have hne : Filter.NeBot (Filter.comap (Subtype.val : Bad → S.Solutions × S.Solutions)
      (𝓝 (t₀, t₀))) := by
    rw [Filter.comap_neBot_iff]
    intro T hT
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hT
    obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := hT
    obtain ⟨W, hW_sub, hW_open, ht₀_W⟩ := mem_nhds_iff.mp (Filter.inter_mem hU₁ hU₂)
    push_neg at hno
    obtain ⟨z₁, hz₁, z₂, hz₂, y, hs₁, hs₂, hneq⟩ := hno W hW_open ht₀_W
    exact ⟨⟨(z₁, z₂), hneq, y, hs₁, hs₂⟩, hU_sub ⟨(hW_sub hz₁).1, (hW_sub hz₂).2⟩⟩
  let U : Ultrafilter Bad := Ultrafilter.of (Filter.comap Subtype.val (𝓝 (t₀, t₀)))
  have hU_le : (U : Filter Bad) ≤ Filter.comap Subtype.val (𝓝 (t₀, t₀)) := Ultrafilter.of_le _
  have hprod : Tendsto (Subtype.val : Bad → S.Solutions × S.Solutions) U (𝓝 (t₀, t₀)) :=
    Filter.tendsto_iff_comap.mpr hU_le
  let t₁ : Bad → S.Solutions := fun k => k.1.1
  let t₂ : Bad → S.Solutions := fun k => k.1.2
  have h₁ : Tendsto t₁ U (𝓝 t₀) := continuous_fst.continuousAt.tendsto.comp hprod
  have h₂ : Tendsto t₂ U (𝓝 t₀) := continuous_snd.continuousAt.tendsto.comp hprod
  have hbase₁ : Tendsto (fun k => (t₁ k).val.base) U (𝓝 S.s) :=
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp
      ((continuous_subtype_val.tendsto _).comp h₁)
  have hbase₂ : Tendsto (fun k => (t₂ k).val.base) U (𝓝 S.s) :=
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp
      ((continuous_subtype_val.tendsto _).comp h₂)
  -- For each `k : Bad`, build `E k` identifying the `dropAux` curves of `t₁ k` and `t₂ k`.
  have hE_ex : ∀ k : Bad,
      ∃ E : MarkedCurve.Iso
          (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t₁ k).val.base).val)
          (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t₂ k).val.base).val),
        ∀ x : (S.P.obj (t₁ k).val.base).val.curve.C,
          (t₂ k).val.map (S.P.realise (t₂ k).val.base (E.hom x)) =
            (t₁ k).val.map (S.P.realise (t₁ k).val.base x) := by
    intro k
    obtain ⟨y, ⟨r₁, hr₁, e₁, -, hu₁, -⟩, ⟨r₂, hr₂, e₂, -, hu₂, -⟩⟩ := k.2.2
    obtain ⟨f⟩ := Quotient.exact (s := thickenedSetoid J β α) (hr₁.trans hr₂.symm)
    refine ⟨e₁.symm.trans (f.hom.trans e₂), fun x => ?_⟩
    show (t₂ k).val.map (S.P.realise (t₂ k).val.base (e₂.hom (f.hom.hom (e₁.hom.symm x)))) = _
    rw [hu₂, ← f.u_eq, ← hu₁, Equiv.apply_symm_apply]
  choose E hE using hE_ex
  -- Apply `SliceTrivialAut.Limit.limit` and `htriv` to see `E k → id` along `U`.
  obtain ⟨σ, hσ, hlim⟩ := Limit.limit S hol hass hc U t₁ t₂ h₁ h₂ E hE
  have hσ1 : σ = Equiv.refl _ := htriv σ hσ
  have hlimz : ∀ (z : a.domain.curve.C) (x : ∀ k, (S.P.obj (t₁ k).val.base).val.curve.C),
      Tendsto (fun k => (S.P.realise (t₁ k).val.base (x k)).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom z)).val) →
      Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom z)).val) := by
    intro z x hx
    have h := hlim z x hx
    rw [hσ1] at h
    exact h
  -- Use `Persist.persist` on `t₂` to show `(E k).hom` eventually preserves all `S.stab.ℓ` auxiliary marks.
  obtain ⟨hfin, y₂, hy₂, hp₂⟩ := Persist.persist S hol hass hc U t₂ h₂
  haveI := hfin
  have hmark_aux : ∀ j : Fin S.stab.ℓ, ∀ᶠ k in (U : Filter Bad),
      (E k).hom ((S.P.obj (t₁ k).val.base).val.mark (Fin.natAdd n j)) =
        (S.P.obj (t₂ k).val.base).val.mark (Fin.natAdd n j) := by
    intro j
    let x₁ : ∀ k, (S.P.obj (t₁ k).val.base).val.curve.C :=
      fun k => (S.P.obj (t₁ k).val.base).val.mark (Fin.natAdd n j)
    let x₂ : ∀ k, (S.P.obj (t₂ k).val.base).val.curve.C :=
      fun k => (S.P.obj (t₂ k).val.base).val.mark (Fin.natAdd n j)
    have hcenter_j : S.P.F.mark (Fin.natAdd n j) S.s =
        (S.P.realise S.s (S.iso.hom (S.stab.y j))).val := by
      rw [← S.P.mark S.s (Fin.natAdd n j)]
      have h1 : (S.P.obj S.s).val.mark (Fin.natAdd n j) = S.iso.hom (S.stab.y j) := by
        simpa [finSumFinEquiv_apply_right] using Limit.chart_mark_new S j
      rw [h1]
    have hx₁_lim : Tendsto (fun k => (S.P.realise (t₁ k).val.base (x₁ k)).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom (S.stab.y j))).val) := by
      have h := ((S.P.sections (Fin.natAdd n j)).continuous.tendsto S.s).comp hbase₁
      rw [hcenter_j] at h
      exact h.congr fun k => (S.P.mark (t₁ k).val.base (Fin.natAdd n j)).symm
    have hx₂_lim : Tendsto (fun k => (S.P.realise (t₂ k).val.base (x₂ k)).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom (S.stab.y j))).val) := by
      have h := ((S.P.sections (Fin.natAdd n j)).continuous.tendsto S.s).comp hbase₂
      rw [hcenter_j] at h
      exact h.congr fun k => (S.P.mark (t₂ k).val.base (Fin.natAdd n j)).symm
    have hEx₁_lim := hlimz (S.stab.y j) x₁ hx₁_lim
    -- Both `(E k).hom (x₁ k)` and `x₂ k` land in `S.stab.D.carrier`, hence equal `y₂ z k` for some `z`.
    have hmem₁ : ∀ᶠ k in (U : Filter Bad),
        ∃ z : ↥(a.u ⁻¹' S.stab.D.carrier), (E k).hom (x₁ k) = y₂ z k := by
      filter_upwards [hp₂] with k h2
      refine (h2.2.2.2 ((E k).hom (x₁ k))).mp ?_
      rw [hE k (x₁ k)]
      have hhit : (t₁ k).val.map ⟨S.P.F.mark (Fin.natAdd n j) (t₁ k).val.base,
          S.P.F.mark_section _ _⟩ ∈ S.stab.D.interior :=
        (t₁ k).property.choose_spec.2.2.1 j
      have hmk : S.P.realise (t₁ k).val.base (x₁ k) =
          ⟨S.P.F.mark (Fin.natAdd n j) (t₁ k).val.base, S.P.F.mark_section _ _⟩ :=
        Subtype.ext (S.P.mark (t₁ k).val.base (Fin.natAdd n j))
      rw [hmk]
      exact hhit.1
    have hmem₂ : ∀ᶠ k in (U : Filter Bad),
        ∃ z : ↥(a.u ⁻¹' S.stab.D.carrier), x₂ k = y₂ z k := by
      filter_upwards [hp₂] with k h2
      refine (h2.2.2.2 (x₂ k)).mp ?_
      have hhit : (t₂ k).val.map ⟨S.P.F.mark (Fin.natAdd n j) (t₂ k).val.base,
          S.P.F.mark_section _ _⟩ ∈ S.stab.D.interior :=
        (t₂ k).property.choose_spec.2.2.1 j
      have hmk : S.P.realise (t₂ k).val.base (x₂ k) =
          ⟨S.P.F.mark (Fin.natAdd n j) (t₂ k).val.base, S.P.F.mark_section _ _⟩ :=
        Subtype.ext (S.P.mark (t₂ k).val.base (Fin.natAdd n j))
      rw [hmk]
      exact hhit.1
    obtain ⟨z₁, hz₁⟩ := Limit.ultra_exists U hmem₁
    obtain ⟨z₂, hz₂⟩ := Limit.ultra_exists U hmem₂
    have hz₁_eq : z₁.val = S.stab.y j := by
      have hlim1 : Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x₁ k))).val) U
          (𝓝 (S.P.realise S.s (S.iso.hom z₁.val)).val) :=
        (hy₂ z₁).congr' (hz₁.mono fun k hk => by dsimp only; rw [hk])
      exact S.iso.hom.injective ((S.P.realise S.s).injective
        (Subtype.ext (tendsto_nhds_unique hlim1 hEx₁_lim)))
    have hz₂_eq : z₂.val = S.stab.y j := by
      have hlim2 : Tendsto (fun k => (S.P.realise (t₂ k).val.base (x₂ k)).val) U
          (𝓝 (S.P.realise S.s (S.iso.hom z₂.val)).val) :=
        (hy₂ z₂).congr' (hz₂.mono fun k hk => by dsimp only; rw [hk])
      exact S.iso.hom.injective ((S.P.realise S.s).injective
        (Subtype.ext (tendsto_nhds_unique hlim2 hx₂_lim)))
    have hz_eq : z₁ = z₂ := Subtype.ext (hz₁_eq.trans hz₂_eq.symm)
    filter_upwards [hz₁, hz₂] with k h1 h2
    rw [h1, hz_eq, ← h2]
  have hall_aux : ∀ᶠ k in (U : Filter Bad), ∀ j : Fin S.stab.ℓ,
      (E k).hom ((S.P.obj (t₁ k).val.base).val.mark (Fin.natAdd n j)) =
        (S.P.obj (t₂ k).val.base).val.mark (Fin.natAdd n j) :=
    eventually_all.mpr hmark_aux
  -- By `S.P.full`, eventually `E k` is implemented by a group element `γ : S.P.G`.
  have hγ_ev : ∀ᶠ k in (U : Filter Bad), ∃ γ : S.P.G,
      γ • (t₁ k).val.base = (t₂ k).val.base ∧
      ∀ v : (S.P.obj (t₁ k).val.base).val.curve.C,
        γ • (S.P.realise (t₁ k).val.base v).val = (S.P.realise (t₂ k).val.base ((E k).hom v)).val := by
    filter_upwards [hall_aux] with k hk
    let Efull : MarkedCurve.Iso (S.P.obj (t₁ k).val.base).val (S.P.obj (t₂ k).val.base).val :=
      { lift := (E k).lift
        hom := (E k).hom
        hom_ν := (E k).hom_ν
        hom_mark := fun i => by
          obtain ⟨a', rfl⟩ := finSumFinEquiv.surjective i
          rcases a' with i' | j
          · simpa [finSumFinEquiv_apply_left, dropAux] using (E k).hom_mark i'
          · simpa [finSumFinEquiv_apply_right] using hk j }
    obtain ⟨γ, ⟨hγ1, hγ2⟩, -⟩ := S.P.full (t₁ k).val.base (t₂ k).val.base Efull
    exact ⟨γ, hγ1, hγ2⟩
  obtain ⟨γ, hγk⟩ := Limit.ultra_exists U hγ_ev
  -- Taking limits along `U` forces `γ = 1`.
  have hγs : γ • S.s = S.s := by
    have hlimγ : Tendsto (fun k => γ • (t₁ k).val.base) U (𝓝 (γ • S.s)) :=
      ((S.P.actB γ).continuous.tendsto S.s).comp hbase₁
    exact tendsto_nhds_unique (hlimγ.congr' (hγk.mono fun k hk => hk.1)) hbase₂
  have hγpt : ∀ w : (S.P.obj S.s).val.curve.C,
      γ • (S.P.realise S.s w).val = (S.P.realise S.s w).val := by
    intro w
    have hm : ∀ k, Continuous (t₁ k).val.map := fun k =>
      Graph.continuous_map _ (t₁ k).property.choose_spec.1
    have htv : Tendsto (fun k => (t₁ k).val) U (𝓝 S.center) :=
      (continuous_subtype_val.tendsto _).comp h₁
    obtain ⟨x, hx⟩ := Graph.exists_tendsto (I := S.input) U (fun k => (t₁ k).val) S.center
      htv hm (S.P.realise S.s w)
    let v : ∀ k, (S.P.obj (t₁ k).val.base).val.curve.C :=
      fun k => (S.P.realise (t₁ k).val.base).symm (x k)
    have hv : Tendsto (fun k => (S.P.realise (t₁ k).val.base (v k)).val) U
        (𝓝 (S.P.realise S.s w).val) :=
      hx.congr fun k => by simp only [v, Homeomorph.apply_symm_apply]
    have hEv : Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (v k))).val) U
        (𝓝 (S.P.realise S.s w).val) := by
      have hw : S.iso.hom (S.iso.hom.symm w) = w := Equiv.apply_symm_apply _ _
      have h := hlimz (S.iso.hom.symm w) v (by rwa [hw])
      rwa [hw] at h
    have hγv : Tendsto (fun k => γ • (S.P.realise (t₁ k).val.base (v k)).val) U
        (𝓝 (γ • (S.P.realise S.s w).val)) :=
      ((S.P.actT γ).continuous.tendsto _).comp hv
    exact tendsto_nhds_unique (hγv.congr' (hγk.mono fun k hk => hk.2 (v k))) hEv
  have hγ1 : γ = 1 := by
    obtain ⟨γ', -, huniq⟩ := S.P.full S.s S.s (MarkedCurve.Iso.refl _)
    exact (huniq γ ⟨hγs, hγpt⟩).trans (huniq 1 ⟨one_smul _ _, fun _ => one_smul _ _⟩).symm
  -- Pick a `k : Bad` satisfying `hγk` and deduce `t₁ k = t₂ k`, contradiction.
  obtain ⟨k, hk⟩ := hγk.exists
  have hb_eq : (t₁ k).val.base = (t₂ k).val.base := by
    simpa [hγ1, one_smul] using hk.1
  have hmap_eq : ∀ p : S.P.F.fibre (t₁ k).val.base,
      (t₁ k).val.map p = (t₂ k).val.map ⟨p.1, p.2.trans hb_eq⟩ := by
    intro p
    let v : (S.P.obj (t₁ k).val.base).val.curve.C := (S.P.realise (t₁ k).val.base).symm p
    have hp_eq : S.P.realise (t₁ k).val.base v = p := Homeomorph.apply_symm_apply _ _
    have hEv_eq : S.P.realise (t₂ k).val.base ((E k).hom v) = ⟨p.1, p.2.trans hb_eq⟩ := by
      apply Subtype.ext
      have h1 := hk.2 v
      rw [hγ1, one_smul] at h1
      rw [← h1, hp_eq]
    have h1 := hE k v
    rw [hp_eq, hEv_eq] at h1
    exact h1.symm
  exact k.2.1 (solutions_eq_of_base_map S hb_eq hmap_eq)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.LocalUniq
end
