import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Persist
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Chart
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separated

/-!
# Limits of isomorphisms between nearby solutions of a slice

Two families of solutions of a slice tend to the centre, and the domains of their members are
identified compatibly with the maps and the original marks.  Along an ultrafilter these
identifications converge to an automorphism of the central thickened map.  Both families are
labelled by all crossings with the incidence divisor, placed in versal families of a larger
marking type, and compared using the separatedness of the coarse moduli space.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Limit

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

/-- A finite choice that is possible along an ultrafilter can be made once. -/
theorem ultra_exists {K β : Type} [Finite β] (U : Ultrafilter K) {p : K → β → Prop}
    (h : ∀ᶠ k in (U : Filter K), ∃ b, p k b) : ∃ b, ∀ᶠ k in (U : Filter K), p k b := by
  by_contra hc
  have h1 : ∀ᶠ k in (U : Filter K), ∀ b, ¬ p k b :=
    eventually_all.2 fun b => Ultrafilter.eventually_not.2 fun hb => hc ⟨b, hb⟩
  obtain ⟨k, ⟨b, hb⟩, hk⟩ := (h.and h1).exists
  exact hk b hb

/-- A relabelling which keeps every old mark preserves stability. -/
theorem stable_remark {g n ℓ r : ℕ} (A : MarkedCurve g (n+ℓ))
    (hA : IsStable (markedRelation g (n+ℓ)) A) (Y : Fin r → A.curve.C)
    (hY : legalMarks A.curve.ν (newLabels (n := n) (ℓ := ℓ) A Y))
    (hcover : ∀ i : Fin (n+ℓ), ∃ j : Fin (n+r),
      (remarkCurve (n := n) (ℓ := ℓ) A Y hY).mark j = A.mark i) :
    IsStable (markedRelation g (n+r)) (remarkCurve (n := n) (ℓ := ℓ) A Y hY) := by
  have : Finite (automorphismGroup (markedRelation g (n+ℓ)) A) := hA
  have hmem : ∀ τ : automorphismGroup (markedRelation g (n+r))
        (remarkCurve (n := n) (ℓ := ℓ) A Y hY),
      (show Equiv.Perm A.curve.C from τ.1) ∈
        markedAutomorphismSubgroup (markedRelation g (n+ℓ)) A := by
    intro τ
    obtain ⟨⟨f, hf⟩, hfix⟩ := τ.2
    have hfix' : ∀ i, (show Equiv.Perm A.curve.C from τ.1) (A.mark i) = A.mark i := by
      intro i
      obtain ⟨j, hj⟩ := hcover i
      rw [← hj]
      exact hfix j
    have hfi : ∀ i, (show A.curve.C ≃ A.curve.C from f.hom) (A.mark i) = A.mark i := fun i => by
      rw [show (show A.curve.C ≃ A.curve.C from f.hom) = τ.1 from hf]
      exact hfix' i
    exact ⟨⟨⟨f.lift, f.hom, f.hom_ν, hfi⟩, hf⟩, hfix'⟩
  exact Finite.of_injective
    (fun τ => (⟨_, hmem τ⟩ : automorphismGroup (markedRelation g (n+ℓ)) A))
    (fun x y h => Subtype.ext (Subtype.mk.inj h))

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {M : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  {a : ThickenedMap J β α} (S : Slice a)

/-- A crossing of the central curve with the divisor is neither a node nor a mark. -/
theorem crossing_free {z : a.domain.curve.C} (hz : a.u z ∈ S.stab.D.carrier) :
    z ∉ a.domain.curve.nodes ∧ ∀ i : Fin n, a.domain.mark i ≠ z := by
  have htr := (S.stab.transverse.2.2 z hz).1
  exact ⟨fun h => htr (Or.inl h), fun i h => htr (Or.inr ⟨i, h⟩)⟩

theorem chart_mark (i : Fin n) :
    (S.P.obj S.s).val.mark (Fin.castAdd S.stab.ℓ i) = S.iso.hom (a.domain.mark i) := by
  have h3 := S.iso.hom_mark (finSumFinEquiv (Sum.inl i))
  rw [addMarks_old] at h3
  rw [finSumFinEquiv_apply_left] at h3
  exact h3.symm

theorem chart_mark_new (j : Fin S.stab.ℓ) :
    (S.P.obj S.s).val.mark (finSumFinEquiv (Sum.inr j)) = S.iso.hom (S.stab.y j) := by
  have h3 := S.iso.hom_mark (finSumFinEquiv (Sum.inr j))
  rw [addMarks_new] at h3
  exact h3.symm

theorem added_injective : Function.Injective S.stab.y := by
  intro i j h
  have h1 : (Sum.elim a.domain.mark S.stab.y ∘ finSumFinEquiv.symm) (finSumFinEquiv (Sum.inr i)) =
      (Sum.elim a.domain.mark S.stab.y ∘ finSumFinEquiv.symm) (finSumFinEquiv (Sum.inr j)) := by
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr, h]
  exact Sum.inr.inj (finSumFinEquiv.injective (S.stab.legal.1 h1))

set_option maxHeartbeats 1600000 in
/-- Identifications between the domains of two families tending to the centre converge to an
automorphism of the central thickened map. -/
theorem limit [IsEmpty ι] (hol : atlas.Holomorphic) (hass : S.Assembled)
    (hc : S.center.IsModuliPoint S.input) {K : Type} (U : Ultrafilter K) (t₁ t₂ : K → S.Solutions)
    (h₁ : Tendsto t₁ U (𝓝 ⟨S.center, hc⟩)) (h₂ : Tendsto t₂ U (𝓝 ⟨S.center, hc⟩))
    (E : ∀ k, MarkedCurve.Iso (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t₁ k).val.base).val)
      (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t₂ k).val.base).val))
    (hE : ∀ k (x : (S.P.obj (t₁ k).val.base).val.curve.C),
      (t₂ k).val.map (S.P.realise (t₂ k).val.base ((E k).hom x)) =
        (t₁ k).val.map (S.P.realise (t₁ k).val.base x)) :
    ∃ σ ∈ thickAut a, ∀ (z : a.domain.curve.C)
        (x : ∀ k, (S.P.obj (t₁ k).val.base).val.curve.C),
      Tendsto (fun k => (S.P.realise (t₁ k).val.base (x k)).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom z)).val) →
      Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom (σ z))).val) := by
  haveI : T2Space X := M.hausdorff
  haveI := S.P.geom.total_hausdorff
  haveI := S.P.geom.base_hausdorff
  obtain ⟨hfin, y₁, hy₁, hp₁⟩ := Persist.persist S hol hass hc U t₁ h₁
  obtain ⟨-, y₂, hy₂, hp₂⟩ := Persist.persist S hol hass hc U t₂ h₂
  haveI := hfin
  have hmatch : ∀ᶠ k in (U : Filter K),
      ∃ σ : ↥(a.u ⁻¹' S.stab.D.carrier) → ↥(a.u ⁻¹' S.stab.D.carrier),
        ∀ z, (E k).hom (y₁ z k) = y₂ (σ z) k := by
    filter_upwards [hp₁, hp₂] with k h1 h2
    have : ∀ z, ∃ z', (E k).hom (y₁ z k) = y₂ z' k := by
      intro z
      refine (h2.2.2.2 ((E k).hom (y₁ z k))).1 ?_
      rw [hE]
      exact (h1.2.2.2 (y₁ z k)).2 ⟨z, rfl⟩
    choose σ hσ using this
    exact ⟨σ, hσ⟩
  obtain ⟨σ, hσ⟩ := ultra_exists U hmatch
  have hσinj : Function.Injective σ := by
    intro z z' h
    obtain ⟨k, hk, h1⟩ := (hσ.and hp₁).exists
    have e : y₁ z k = y₁ z' k := (E k).hom.injective (by rw [hk z, hk z', h])
    exact h1.2.2.1 e
  set r := Nat.card ↥(a.u ⁻¹' S.stab.D.carrier) with hr_def
  let e : Fin r ≃ ↥(a.u ⁻¹' S.stab.D.carrier) := (Finite.equivFin _).symm
  have hℓr : S.stab.ℓ ≤ r := by
    have h : Function.Injective (fun j : Fin S.stab.ℓ =>
        (⟨S.stab.y j, (S.stab.hits j).1⟩ : ↥(a.u ⁻¹' S.stab.D.carrier))) :=
      fun i j h => added_injective S (congrArg Subtype.val h)
    simpa [hr_def] using Nat.card_le_card_of_injective _ h
  have hr : stableRange g (n+r) := by
    have h := S.stab.range_ok
    unfold stableRange at h ⊢
    omega
  have hlegal : ∀ f : Fin r → ↥(a.u ⁻¹' S.stab.D.carrier), Function.Injective f →
      legalMarks (S.P.obj S.s).val.curve.ν
        (newLabels (n := n) (ℓ := S.stab.ℓ) (S.P.obj S.s).val (fun j => S.iso.hom (f j).val)) := by
    intro f hf
    refine Chart.legal_new (S.P.obj S.s).val _ ?_ ?_ ?_
    · exact fun i j h => hf (Subtype.ext (S.iso.hom.injective h))
    · intro i j h
      rw [chart_mark S] at h
      exact (crossing_free S (f j).2).2 i (S.iso.hom.injective h)
    · exact fun j => Persist.iso_not_mem_nodes S (crossing_free S (f j).2).1
  have hstab : ∀ (f : Fin r → ↥(a.u ⁻¹' S.stab.D.carrier)) (_ : Function.Surjective f)
      (hY : legalMarks (S.P.obj S.s).val.curve.ν
        (newLabels (n := n) (ℓ := S.stab.ℓ) (S.P.obj S.s).val (fun j => S.iso.hom (f j).val))),
      IsStable (markedRelation g (n+r)) (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj S.s).val
        (fun j => S.iso.hom (f j).val) hY) := by
    intro f hf hY
    refine stable_remark _ (S.P.obj S.s).property _ hY fun i => ?_
    obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
    rcases i' with i' | j
    · refine ⟨finSumFinEquiv (Sum.inl i'), ?_⟩
      rw [remarkCurve_old, finSumFinEquiv_apply_left]
    · obtain ⟨m, hm⟩ := hf ⟨S.stab.y j, (S.stab.hits j).1⟩
      refine ⟨finSumFinEquiv (Sum.inr m), ?_⟩
      rw [remarkCurve_new, chart_mark_new S, hm]
  let f₂ : Fin r → ↥(a.u ⁻¹' S.stab.D.carrier) := fun j => σ (e j)
  have hf₂ : Function.Injective f₂ := hσinj.comp e.injective
  have hf₂s : Function.Surjective f₂ :=
    (Finite.injective_iff_bijective.1 hσinj).2.comp e.surjective
  have hbase : ∀ t : K → S.Solutions, Tendsto t U (𝓝 ⟨S.center, hc⟩) →
      Tendsto (fun k => (t k).val.base) U (𝓝 S.s) := fun t ht =>
    ((AN.GWTuple.continuous_base S.input).tendsto S.center).comp
      ((continuous_subtype_val.tendsto _).comp ht)
  have hP := Persist.holomorphicPatch S hol
  obtain ⟨Q₁, hQ₁, c₁, d₁, φ₁, ψ₁, κ₁, hd₁, he₁, hlim₁, hk₁⟩ :=
    Chart.labelled_chart (n := n) (ℓ := S.stab.ℓ) (r := r) (P := S.P) hP S.stab.range_ok hr
      (U : Filter K) (fun k => (t₁ k).val.base) S.s (hbase t₁ h₁) (fun k j => y₁ (e j) k)
      (fun j => S.iso.hom (e j).val) (hlegal e e.injective)
      (fun j => hy₁ (e j)) (hstab e e.surjective _)
  obtain ⟨Q₂, hQ₂, c₂, d₂, φ₂, ψ₂, κ₂, hd₂, he₂, hlim₂, hk₂⟩ :=
    Chart.labelled_chart (n := n) (ℓ := S.stab.ℓ) (r := r) (P := S.P) hP S.stab.range_ok hr
      (U : Filter K) (fun k => (t₂ k).val.base) S.s (hbase t₂ h₂) (fun k j => y₂ (f₂ j) k)
      (fun j => S.iso.hom (f₂ j).val) (hlegal f₂ hf₂)
      (fun j => hy₂ (f₂ j)) (hstab f₂ hf₂s _)
  haveI := Q₁.geom.base_hausdorff
  haveI := Q₂.geom.base_hausdorff
  haveI := Q₂.geom.total_hausdorff
  have hF : ∀ᶠ k in (U : Filter K),
      ∃ F : MarkedCurve.Iso (Q₁.obj (d₁ k)).val (Q₂.obj (d₂ k)).val,
      ∃ κ : (S.P.obj (t₁ k).val.base).val.curve.C ≃ (Q₁.obj (d₁ k)).val.curve.C,
        (∀ v, φ₁ k (S.P.realise (t₁ k).val.base v).val = (Q₁.realise (d₁ k) (κ v)).val) ∧
        ∀ v, φ₂ k (S.P.realise (t₂ k).val.base ((E k).hom v)).val =
          (Q₂.realise (d₂ k) (F.hom (κ v))).val := by
    filter_upwards [hσ, hk₁, hk₂] with k hm h1 h2
    obtain ⟨l1, κa, ha⟩ := h1
    obtain ⟨l2, κb, hb⟩ := h2
    have hmark : ∀ i : Fin (n+r),
        (show (S.P.obj (t₁ k).val.base).val.curve.C ≃ (S.P.obj (t₂ k).val.base).val.curve.C
          from (E k).hom)
          ((remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj (t₁ k).val.base).val
            (fun j => y₁ (e j) k) l1).mark i) =
        (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj (t₂ k).val.base).val
          (fun j => y₂ (f₂ j) k) l2).mark i := by
      intro i
      obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
      rcases i' with i' | j
      · rw [remarkCurve_old, remarkCurve_old]
        exact (E k).hom_mark i'
      · rw [remarkCurve_new, remarkCurve_new]
        exact hm (e j)
    let E' : MarkedCurve.Iso
        (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj (t₁ k).val.base).val
          (fun j => y₁ (e j) k) l1)
        (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj (t₂ k).val.base).val
          (fun j => y₂ (f₂ j) k) l2) := ⟨(E k).lift, (E k).hom, (E k).hom_ν, hmark⟩
    refine ⟨κa.symm.trans (E'.trans κb), κa.hom, ha, fun v => ?_⟩
    refine (hb ((E k).hom v)).trans ?_
    show _ = (Q₂.realise (d₂ k) (κb.hom (E'.hom (κa.hom.symm (κa.hom v))))).val
    rw [Equiv.symm_apply_apply]
    rfl
  have hbaseQ : Q₁.base c₁ = Q₂.base c₂ := by
    have hclosed := Separation.isom_closed hr Q₁ Q₂ hQ₁.1 hQ₂.1
    refine hclosed.mem_of_tendsto (hd₁.prod_mk_nhds hd₂) ?_
    filter_upwards [hF] with k hk
    obtain ⟨F, -⟩ := hk
    exact (DMcoarsePoint_eq _ _ _).2 ⟨F.hom, ⟨F, rfl⟩, F.hom_mark⟩
  obtain ⟨_, ⟨ψ, rfl⟩, -⟩ := (DMcoarsePoint_eq _ _ _).1 hbaseQ
  obtain ⟨f, u, hcf, hfc, hus, -, -, -, hu, -, hu0, huk⟩ := hQ₁.2 Q₂ hQ₂.1 c₁ c₂ ψ
  have hγ : ∀ᶠ k in (U : Filter K), ∃ γ : Q₂.G, γ • f (d₁ k) = d₂ k ∧
      ∀ v, γ • u (φ₁ k (S.P.realise (t₁ k).val.base v).val) =
        φ₂ k (S.P.realise (t₂ k).val.base ((E k).hom v)).val := by
    filter_upwards [hF, hd₁.eventually (f.open_source.mem_nhds hcf)] with k hk hks
    obtain ⟨F, κ, ha, hb⟩ := hk
    obtain ⟨i, hi⟩ := huk (d₁ k) hks
    obtain ⟨γ, ⟨hγ1, hγ2⟩, -⟩ := Q₂.full (f (d₁ k)) (d₂ k) (i.symm.trans F)
    refine ⟨γ, hγ1, fun v => ?_⟩
    rw [ha, hi, hb, hγ2]
    show (Q₂.realise (d₂ k) (F.hom (i.hom.symm (i.hom (κ v))))).val = _
    rw [Equiv.symm_apply_apply]
  obtain ⟨γ, hγk⟩ := ultra_exists U hγ
  have hγc : γ • c₂ = c₂ := by
    have h1 : Tendsto (fun k => f (d₁ k)) U (𝓝 c₂) := by
      have h := (f.continuousAt hcf).tendsto.comp hd₁
      rw [hfc] at h
      exact h
    have h2 : Tendsto (fun k => γ • f (d₁ k)) U (𝓝 (γ • c₂)) :=
      ((Q₂.actB γ).continuous.tendsto c₂).comp h1
    exact tendsto_nhds_unique (h2.congr' (hγk.mono fun k hk => hk.1)) hd₂
  have key : ∀ d, γ • c₂ = d → ∃ l : MarkedCurve.Iso (Q₂.obj c₂).val (Q₂.obj d).val,
      ∀ x, γ • (Q₂.realise c₂ x).val = (Q₂.realise d (l.hom x)).val := by
    rintro d rfl
    exact ⟨Q₂.lift γ c₂, Q₂.transport γ c₂⟩
  obtain ⟨l, hl⟩ := key c₂ hγc
  let Φ := κ₁.trans (ψ.trans (l.trans κ₂.symm))
  let Φh : (S.P.obj S.s).val.curve.C ≃ (S.P.obj S.s).val.curve.C := Φ.hom
  let σ₀ : a.domain.curve.C ≃ a.domain.curve.C :=
    (show a.domain.curve.C ≃ (S.P.obj S.s).val.curve.C from S.iso.hom).trans
      (Φh.trans (show a.domain.curve.C ≃ (S.P.obj S.s).val.curve.C from S.iso.hom).symm)
  have hlimit : ∀ (z : a.domain.curve.C) (x : ∀ k, (S.P.obj (t₁ k).val.base).val.curve.C),
      Tendsto (fun k => (S.P.realise (t₁ k).val.base (x k)).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom z)).val) →
      Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom (σ₀ z))).val) := by
    intro z x hx
    haveI := ChartedSpace.locallyCompactSpace (BaseModel g (n+S.stab.ℓ)) S.P.B
    obtain ⟨C, hC, hsC⟩ := exists_compact_mem_nhds S.s
    have hproj : ∀ k, S.P.F.proj (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val =
        (t₂ k).val.base := fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).property
    have hmem : ∀ᶠ k in (U : Filter K),
        (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val ∈ S.P.F.proj ⁻¹' C := by
      filter_upwards [(hbase t₂ h₂).eventually hsC] with k hk
      show S.P.F.proj _ ∈ C
      rw [hproj]
      exact hk
    obtain ⟨p, -, hp⟩ := (S.P.proper C hC).ultrafilter_le_nhds
      (U.map fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val)
      (le_principal_iff.2 hmem)
    have hptend : Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val) U
        (𝓝 p) := hp
    have hpproj : S.P.F.proj p = S.s :=
      tendsto_nhds_unique ((S.P.hol.continuous.tendsto p).comp hptend)
        ((hbase t₂ h₂).congr fun k => (hproj k).symm)
    obtain ⟨w, hpw⟩ : ∃ w, (S.P.realise S.s w).val = p :=
      ⟨(S.P.realise S.s).symm ⟨p, hpproj⟩, by rw [Homeomorph.apply_symm_apply]⟩
    have h1 := hlim₁ (fun k => (S.P.realise (t₁ k).val.base (x k)).val) _
      (S.P.realise S.s (S.iso.hom z)).property hx
      (Eventually.of_forall fun k => (S.P.realise (t₁ k).val.base (x k)).property)
    have h2 := hlim₂ (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val) p hpproj hptend
      (Eventually.of_forall hproj)
    rw [he₁] at h1
    rw [← hpw, he₂] at h2
    have hsrc : (Q₁.realise c₁ (κ₁.hom (S.iso.hom z))).val ∈ u.source := by
      rw [hus]
      show Q₁.F.proj _ ∈ f.source
      rw [(Q₁.realise c₁ (κ₁.hom (S.iso.hom z))).property]
      exact hcf
    have h3 : Tendsto (fun k => γ • u (φ₁ k (S.P.realise (t₁ k).val.base (x k)).val)) U
        (𝓝 (γ • u (Q₁.realise c₁ (κ₁.hom (S.iso.hom z))).val)) :=
      ((Q₂.actT γ).continuous.tendsto _).comp ((u.continuousAt hsrc).tendsto.comp h1)
    rw [hu0, hl] at h3
    have h4 := h3.congr' (hγk.mono fun k hk => hk.2 (x k))
    have h5 := tendsto_nhds_unique h4 h2
    have h6 : l.hom (ψ.hom (κ₁.hom (S.iso.hom z))) = κ₂.hom w :=
      (Q₂.realise c₂).injective (Subtype.ext h5)
    have h7 : S.iso.hom (σ₀ z) = w := by
      show S.iso.hom (S.iso.hom.symm (κ₂.hom.symm (l.hom (ψ.hom (κ₁.hom (S.iso.hom z)))))) = w
      rw [Equiv.apply_symm_apply, h6]
      exact Equiv.symm_apply_apply _ _
    rw [h7, hpw]
    exact hptend
  refine ⟨σ₀, ⟨?_, ?_, ?_, fun i => isEmptyElim i⟩, hlimit⟩
  · refine ⟨(S.iso.lift.trans Φ.lift).trans S.iso.lift.symm, fun z => ?_⟩
    show S.iso.hom.symm (Φh (S.iso.hom (a.domain.curve.ν z))) = _
    have e1 : S.iso.hom (a.domain.curve.ν z) = (S.P.obj S.s).val.curve.ν (S.iso.lift z) :=
      S.iso.hom_ν z
    have e2 : Φh ((S.P.obj S.s).val.curve.ν (S.iso.lift z)) =
        (S.P.obj S.s).val.curve.ν (Φ.lift (S.iso.lift z)) := Φ.hom_ν _
    rw [e1, e2]
    exact S.iso.symm.hom_ν _
  · intro i
    have m1 := Φ.hom_mark (finSumFinEquiv (Sum.inl i))
    rw [remarkCurve_old, remarkCurve_old, chart_mark S] at m1
    show S.iso.hom.symm (Φh (S.iso.hom (a.domain.mark i))) = a.domain.mark i
    have m2 : Φh (S.iso.hom (a.domain.mark i)) = S.iso.hom (a.domain.mark i) := m1
    rw [m2]
    exact Equiv.symm_apply_apply _ _
  · intro z
    have hcs : (S.P.geom.norm S.s).IsSmooth 𝓘(ℝ, V) S.center.map := hc.choose_spec.1
    have htk : ∀ (t : S.Solutions), (S.P.geom.norm t.val.base).IsSmooth 𝓘(ℝ, V) t.val.map :=
      fun t => t.property.choose_spec.1
    have htv : ∀ t : K → S.Solutions, Tendsto t U (𝓝 ⟨S.center, hc⟩) →
        Tendsto (fun k => (t k).val) U (𝓝 S.center) :=
      fun t ht => (continuous_subtype_val.tendsto _).comp ht
    obtain ⟨x, hx⟩ := Graph.exists_tendsto (I := S.input) U (fun k => (t₁ k).val) S.center
      (htv t₁ h₁) (fun k => Graph.continuous_map _ (htk (t₁ k))) (S.P.realise S.s (S.iso.hom z))
    obtain ⟨v, hv⟩ : ∃ v : ∀ k, (S.P.obj (t₁ k).val.base).val.curve.C,
        ∀ k, S.P.realise (t₁ k).val.base (v k) = x k :=
      ⟨fun k => (S.P.realise (t₁ k).val.base).symm (x k),
        fun k => Homeomorph.apply_symm_apply _ _⟩
    have hx' : Tendsto (fun k => (S.P.realise (t₁ k).val.base (v k)).val) U
        (𝓝 (S.P.realise S.s (S.iso.hom z)).val) := hx.congr fun k => by rw [hv k]
    have h2 := hlimit z v hx'
    obtain ⟨_, m1⟩ := Graph.tendsto_map (I := S.input) U (fun k => (t₁ k).val) S.center
      (Graph.continuous_map _ hcs) (htv t₁ h₁) (fun k => S.P.realise (t₁ k).val.base (v k)) hx'
    obtain ⟨_, m2⟩ := Graph.tendsto_map (I := S.input) U (fun k => (t₂ k).val) S.center
      (Graph.continuous_map _ hcs) (htv t₂ h₂)
      (fun k => S.P.realise (t₂ k).val.base ((E k).hom (v k))) h2
    have m1' : Tendsto (fun k => (t₁ k).val.map (S.P.realise (t₁ k).val.base (v k))) U
        (𝓝 (a.u z)) := by
      rw [← Persist.center_map S z]; exact m1
    have m2' : Tendsto (fun k => (t₂ k).val.map (S.P.realise (t₂ k).val.base ((E k).hom (v k)))) U
        (𝓝 (a.u (σ₀ z))) := by
      rw [← Persist.center_map S (σ₀ z)]; exact m2
    exact tendsto_nhds_unique (m2'.congr fun k => hE k (v k)) m1'

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Limit
