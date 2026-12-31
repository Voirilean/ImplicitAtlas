import ImplicitAtlas.Specs.Full.GW.SliceHomeoStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Persist
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Limit

/-!
# Local left injectivity and right uniqueness of the slice comparison (Pardon B.1.9)

`Slice.Same t y` compares a solution `t` of the local Gromov–Witten problem of a slice `S` with
a thickened map `y`.

* Right uniqueness: two thickened maps compared with the same solution are isomorphic.
* Local left injectivity: two solutions close to the slice centre and compared with the same
  thickened map are equal. The proof is by contradiction along an ultrafilter of bad pairs:
  the composite isomorphisms of the fibres converge to the identity on the central fibre, hence
  preserve the auxiliary marks, hence come from the finite group of the curve patch, and the
  group element is trivial. Then the incidence points and the maps agree.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Basic

set_option maxHeartbeats 1000000

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-! ### General facts -/

theorem t2_of_graphMetric {C Y : Type} [TopologicalSpace C] [TopologicalSpace Y] [Nonempty Y]
    (gm : AN.GraphMetric C Y) : T2Space C := by
  have h : T2Space (C × Y) := by
    letI := gm.metric
    have h2 : @T2Space (C × Y)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := inferInstance
    rw [gm.compatible] at h2
    exact h2
  obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact T2Space.of_injective_continuous (f := fun c : C => (c, y₀))
    (fun _ _ h => (Prod.ext_iff.1 h).1) (continuous_id.prod_mk continuous_const)

theorem finite_choice {K F : Type*} [Finite F] (l : Ultrafilter K) (P : F → K → Prop)
    (h : ∀ᶠ k in (l : Filter K), ∃ f, P f k) : ∃ f, ∀ᶠ k in (l : Filter K), P f k := by
  by_contra hc
  have : ∀ f, ∀ᶠ k in (l : Filter K), ¬ P f k :=
    fun f => Ultrafilter.eventually_not.2 (fun hf => hc ⟨f, hf⟩)
  obtain ⟨k, ⟨f, hf⟩, hn⟩ := (h.and (eventually_all.2 this)).exists
  exact hn f hf

theorem proj_realise {m : ℕ} (P : CurvePatch g m) (b : P.B) (x : (P.obj b).val.curve.C) :
    P.F.proj (P.realise b x).val = b := (P.realise b x).property

theorem exists_realise {m : ℕ} (P : CurvePatch g m) (b : P.B) (p : P.T) (h : P.F.proj p = b) :
    ∃ x : (P.obj b).val.curve.C, (P.realise b x).val = p :=
  ⟨(P.realise b).symm ⟨p, h⟩, by rw [Homeomorph.apply_symm_apply]⟩

variable {a : ThickenedMap J β α} (S : Slice a)

/-! ### Right uniqueness -/

theorem right_unique (z : S.Solutions) (y₁ y₂ : ThickenedMapSpace J β α)
    (h₁ : S.Same z y₁) (h₂ : S.Same z y₂) : y₁ = y₂ := by
  obtain ⟨r₁, rfl, e₁, hc₁, hm₁, -, hl₁⟩ := h₁
  obtain ⟨r₂, rfl, e₂, hc₂, hm₂, -, hl₂⟩ := h₂
  have key : ∀ x : r₁.val.domain.curve.C, e₂.hom ((e₁.trans e₂.symm).hom x) = e₁.hom x :=
    fun x => e₂.hom.apply_symm_apply (e₁.hom x)
  refine Quotient.sound (s := thickenedSetoid J β α) ⟨?_⟩
  refine { hom := e₁.trans e₂.symm, u_eq := ?_, φ_eq := ?_, param_eq := ?_ }
  · intro x
    refine (hm₁ x).symm.trans (Eq.trans ?_ (hm₂ _))
    rw [key x]
  · intro i x
    refine (hl₁ i x).symm.trans (Eq.trans ?_ (hl₂ i _))
    rw [key x]
  · intro i
    exact congrFun (hc₁.symm.trans hc₂) i

/-! ### The transition between two solutions compared with the same thickened map -/

theorem transition (t₁ t₂ : S.Solutions) (y : ThickenedMapSpace J β α)
    (h₁ : S.Same t₁ y) (h₂ : S.Same t₂ y) :
    ∃ E : MarkedCurve.Iso (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t₁.val.base).val)
        (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj t₂.val.base).val),
      (∀ x : (S.P.obj t₁.val.base).val.curve.C,
        t₂.val.map (S.P.realise t₂.val.base (E.hom x)) =
          t₁.val.map (S.P.realise t₁.val.base x)) ∧
      (∀ (i : ι) (x : (S.P.obj t₁.val.base).val.curve.C),
        S.lifting (fun j => (t₂.val.pts j).val) i (S.P.realise t₂.val.base (E.hom x)).val =
          S.lifting (fun j => (t₁.val.pts j).val) i (S.P.realise t₁.val.base x).val) ∧
      t₁.val.param = t₂.val.param ∧
      (∀ i, (t₁.val.base, fun j => (t₁.val.pts (S.index ⟨i,j⟩)).val) ∈ (S.lift i).domain) ∧
      (∀ i, (t₂.val.base, fun j => (t₂.val.pts (S.index ⟨i,j⟩)).val) ∈ (S.lift i).domain) := by
  obtain ⟨r₁, hr₁, e₁, hc₁, hm₁, hd₁, hl₁⟩ := h₁
  obtain ⟨r₂, hr₂, e₂, hc₂, hm₂, hd₂, hl₂⟩ := h₂
  obtain ⟨f⟩ : Nonempty (ThickenedMap.Iso r₁.1 r₂.1) := Quotient.exact (hr₁.trans hr₂.symm)
  have key : ∀ x : (S.P.obj t₁.val.base).val.curve.C, e₁.hom (e₁.symm.hom x) = x :=
    fun x => e₁.hom.apply_symm_apply x
  refine ⟨e₁.symm.trans (f.hom.trans e₂), fun x => ?_, fun i x => ?_, ?_, hd₁, hd₂⟩
  · refine (hm₂ _).trans ((f.u_eq _).symm.trans ((hm₁ _).symm.trans ?_))
    rw [key x]
  · refine (hl₂ i _).trans ((f.φ_eq i _).symm.trans ((hl₁ i _).symm.trans ?_))
    rw [key x]
  · exact S.coeff.injective (hc₁.trans ((funext f.param_eq).trans hc₂.symm))

/-! ### The two analytic inputs -/

variable (h : S.center.IsModuliPoint S.input)

/-- Near the slice centre, the fibre of a solution has at most one point near a point of the
central fibre lying on the stabilizing divisor. -/
def Persist : Prop :=
  ∀ (K : Type) (l : Ultrafilter K) (t : K → S.Solutions),
    Tendsto t l (𝓝 ⟨S.center, h⟩) →
    ∀ z : a.domain.curve.C, a.u z ∈ S.stab.D.carrier →
      ∃ N ∈ 𝓝 (S.P.realise S.s (S.iso.hom z)).val,
        ∀ᶠ k in (l : Filter K), ∀ w₁ w₂ : S.P.F.fibre (t k).val.base, w₁.val ∈ N → w₂.val ∈ N →
          (t k).val.map w₁ ∈ S.stab.D.carrier → (t k).val.map w₂ ∈ S.stab.D.carrier → w₁ = w₂

/-- Transitions between two solutions tending to the centre tend to the identity of the central
fibre. -/
def FibreLimit : Prop :=
  ∀ (K : Type) (l : Ultrafilter K) (t₁ t₂ : K → S.Solutions),
    Tendsto t₁ l (𝓝 ⟨S.center, h⟩) → Tendsto t₂ l (𝓝 ⟨S.center, h⟩) →
    ∀ E : ∀ k, MarkedCurve.Iso
        (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t₁ k).val.base).val)
        (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t₂ k).val.base).val),
      (∀ k (x : (S.P.obj (t₁ k).val.base).val.curve.C),
        (t₂ k).val.map (S.P.realise (t₂ k).val.base ((E k).hom x)) =
          (t₁ k).val.map (S.P.realise (t₁ k).val.base x)) →
      (∀ k (i : ι) (x : (S.P.obj (t₁ k).val.base).val.curve.C),
        S.lifting (fun j => ((t₂ k).val.pts j).val) i
            (S.P.realise (t₂ k).val.base ((E k).hom x)).val =
          S.lifting (fun j => ((t₁ k).val.pts j).val) i
            (S.P.realise (t₁ k).val.base x).val) →
      (∀ k i, ((t₁ k).val.base, fun j => ((t₁ k).val.pts (S.index ⟨i,j⟩)).val)
        ∈ (S.lift i).domain) →
      (∀ k i, ((t₂ k).val.base, fun j => ((t₂ k).val.pts (S.index ⟨i,j⟩)).val)
        ∈ (S.lift i).domain) →
      ∀ (z : a.domain.curve.C) (x : ∀ k, (S.P.obj (t₁ k).val.base).val.curve.C),
        Tendsto (fun k => (S.P.realise (t₁ k).val.base (x k)).val) l
          (𝓝 (S.P.realise S.s (S.iso.hom z)).val) →
        Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val) l
          (𝓝 (S.P.realise S.s (S.iso.hom z)).val)

/-- The form of the limit statement needed when there is no incidence datum: the limit of the
transitions is a symmetry of the central thickened map. -/
def Limit : Prop :=
  ∀ (K : Type) (l : Ultrafilter K) (t₁ t₂ : K → S.Solutions),
    Tendsto t₁ l (𝓝 ⟨S.center, h⟩) → Tendsto t₂ l (𝓝 ⟨S.center, h⟩) →
    ∀ E : ∀ k, MarkedCurve.Iso
        (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t₁ k).val.base).val)
        (dropAux (n := n) (r := S.stab.ℓ) (S.P.obj (t₂ k).val.base).val),
      (∀ k (x : (S.P.obj (t₁ k).val.base).val.curve.C),
        (t₂ k).val.map (S.P.realise (t₂ k).val.base ((E k).hom x)) =
          (t₁ k).val.map (S.P.realise (t₁ k).val.base x)) →
      ∃ σ ∈ thickAut a,
        ∀ (z : a.domain.curve.C) (x : ∀ k, (S.P.obj (t₁ k).val.base).val.curve.C),
          Tendsto (fun k => (S.P.realise (t₁ k).val.base (x k)).val) l
            (𝓝 (S.P.realise S.s (S.iso.hom z)).val) →
          Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val) l
            (𝓝 (S.P.realise S.s (S.iso.hom (σ z))).val)

theorem fibreLimit_of_limit (hL : Limit S h) (htriv : ∀ σ ∈ thickAut a, σ = Equiv.refl _) :
    FibreLimit S h := by
  intro K l t₁ t₂ h₁ h₂ E hmap _ _ _ z x hx
  obtain ⟨σ, hσ, hlim⟩ := hL K l t₁ t₂ h₁ h₂ E hmap
  have := hlim z x hx
  rw [htriv σ hσ] at this
  exact this

/-! ### Convergence of solutions -/

theorem tendsto_base {K : Type} {l : Filter K} {t : K → S.Solutions}
    (ht : Tendsto t l (𝓝 ⟨S.center, h⟩)) : Tendsto (fun k => (t k).val.base) l (𝓝 S.s) :=
  ((AN.GWTuple.continuous_base (I := S.input)).tendsto _).comp
    ((continuous_subtype_val.tendsto _).comp ht)

theorem center_pts (i : ι) (j : Fin (α i).r) :
    (S.center.pts (S.index ⟨i,j⟩)).val =
      (S.P.realise S.s (S.iso.hom ((S.enumerate i).symm j).val)).val := by
  have key : ∀ q : Labels α, q = ⟨i,j⟩ →
      (S.P.realise S.s (S.iso.hom ((S.enumerate q.1).symm q.2).val)).val =
        (S.P.realise S.s (S.iso.hom ((S.enumerate i).symm j).val)).val := by
    rintro q rfl; rfl
  exact key _ (S.index.symm_apply_apply _)

/-- The central incidence points, in the chosen enumeration. -/
abbrev centralPoints (i : ι) : Fin (α i).r → S.P.T :=
  listPoints S.P S.s (fun j => S.iso.hom ((S.enumerate i).symm j).val)

theorem tendsto_pts {K : Type} {l : Filter K} {t : K → S.Solutions}
    (ht : Tendsto t l (𝓝 ⟨S.center, h⟩)) (i : ι) :
    Tendsto (fun k j => ((t k).val.pts (S.index ⟨i,j⟩)).val) l (𝓝 (centralPoints S i)) := by
  have hp : Tendsto (fun k => fun j => ((t k).val.pts j).val) l
      (𝓝 (fun j => (S.center.pts j).val)) :=
    ((AN.GWTuple.continuous_pts (I := S.input)).tendsto _).comp
      ((continuous_subtype_val.tendsto _).comp ht)
  refine tendsto_pi_nhds.2 (fun j => ?_)
  have h1 := tendsto_pi_nhds.1 hp (S.index ⟨i,j⟩)
  rwa [center_pts S i j] at h1

/-- Every point of the central fibre is a limit of points of the nearby fibres. -/
theorem exists_fibre_near {K : Type} {l : Filter K} {t : K → S.Solutions}
    (ht : Tendsto t l (𝓝 ⟨S.center, h⟩)) (p : S.P.T) (hp : S.P.F.proj p = S.s)
    (N : Set S.P.T) (hN : N ∈ 𝓝 p) :
    ∀ᶠ k in l, ∃ x : S.P.F.fibre (t k).val.base, x.val ∈ N := by
  have hg : Tendsto (fun k => (t k).val.graph) l
      (@nhds _ S.input.graphMetric.hausdorffTopology S.center.graph) :=
    ((@Continuous.tendsto _ _ _ S.input.graphMetric.hausdorffTopology _
      (AN.GWTuple.continuous_graph (I := S.input)) S.center).comp
      (continuous_subtype_val.tendsto _)).comp ht
  let p₀ : S.P.T × X := (p, S.center.map ⟨p, hp⟩)
  have hmem : p₀ ∈ S.center.graph := ⟨⟨p, hp⟩, rfl⟩
  have hprod : N ×ˢ (Set.univ : Set X) ∈
      @nhds _ S.input.graphMetric.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        p₀ := by
    rw [S.input.graphMetric.compatible]
    exact prod_mem_nhds hN univ_mem
  letI := S.input.graphMetric.metric
  obtain ⟨ε, hε, hball⟩ : ∃ ε > (0 : ENNReal), ∀ q : S.P.T × X, edist p₀ q < ε →
      q ∈ N ×ˢ (Set.univ : Set X) := by
    obtain ⟨ε, hε, hsub⟩ := EMetric.mem_nhds_iff.1 hprod
    refine ⟨ε, hε, fun q hq => hsub ?_⟩
    rw [EMetric.mem_ball, edist_comm]
    exact hq
  have hb : {A | S.input.graphMetric.hausdorffEdist S.center.graph A < ε} ∈
      @nhds _ S.input.graphMetric.hausdorffTopology S.center.graph := by
    letI := S.input.graphMetric.setPseudoEMetric
    refine mem_of_superset (EMetric.ball_mem_nhds S.center.graph hε) (fun A hA => ?_)
    change edist S.center.graph A < ε
    rw [edist_comm]
    exact hA
  filter_upwards [hg.eventually hb] with k hk
  obtain ⟨q, ⟨x, rfl⟩, hq⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt hmem hk
  exact ⟨x, (hball _ hq).1⟩

theorem tendsto_lift (i : ι) {K : Type} {l : Filter K}
    {v : K → Fin (α i).r → S.P.T} {u : K → S.P.T} {v₀ : Fin (α i).r → S.P.T} {u₀ : S.P.T}
    (hv : Tendsto v l (𝓝 v₀)) (hu : Tendsto u l (𝓝 u₀))
    (hm : ∀ k, (S.P.F.proj (u k), v k) ∈ (S.lift i).domain ∧
      ∀ j, S.P.F.proj (v k j) = S.P.F.proj (u k))
    (h₀ : (S.P.F.proj u₀, v₀) ∈ (S.lift i).domain ∧ ∀ j, S.P.F.proj (v₀ j) = S.P.F.proj u₀) :
    Tendsto (fun k => (S.lift i).lift (v k) (u k)) l (𝓝 ((S.lift i).lift v₀ u₀)) :=
  ((S.lift i).smooth.continuousOn (v₀, u₀) h₀).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨hv.prod_mk_nhds hu, Eventually.of_forall hm⟩)

theorem lift_condition (i : ι) (b : S.P.B) (v : Fin (α i).r → S.P.T) (u : S.P.T)
    (hv : ∀ j, S.P.F.proj (v j) = b) (hu : S.P.F.proj u = b) (hd : (b, v) ∈ (S.lift i).domain) :
    (S.P.F.proj u, v) ∈ (S.lift i).domain ∧ ∀ j, S.P.F.proj (v j) = S.P.F.proj u := by
  rw [hu]
  exact ⟨hd, hv⟩

/-! ### The limit of the transitions when there is an incidence datum -/

theorem fibreLimit_of_nonempty [Nonempty ι] [T2Space S.P.T] [∀ i, T2Space (α i).C]
    (hinj : ∀ i, Function.Injective (a.φ i)) : FibreLimit S h := by
  intro K l t₁ t₂ h₁ h₂ E _ hlift hd₁ hd₂ z x hx
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hb₁ := tendsto_base S h h₁
  have hb₂ := tendsto_base S h h₂
  have : LocallyCompactSpace S.P.B :=
    ChartedSpace.locallyCompactSpace (BaseModel g (n+S.stab.ℓ)) S.P.B
  obtain ⟨K₀, hK₀, hsK₀, hK₀s⟩ := exists_compact_subset
    (chartAt (BaseModel g (n+S.stab.ℓ)) S.s).open_source (mem_chart_source _ S.s)
  have hy : ∀ᶠ k in (l : Filter K),
      (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val ∈ S.P.F.proj ⁻¹' K₀ := by
    filter_upwards [hb₂.eventually (mem_interior_iff_mem_nhds.1 hsK₀)] with k hk
    rw [Set.mem_preimage, proj_realise]
    exact hk
  obtain ⟨q, hq, hlq⟩ := (S.P.proper K₀ hK₀).ultrafilter_le_nhds
    (l.map (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val))
    (le_principal_iff.2 hy)
  have hyq : Tendsto (fun k => (S.P.realise (t₂ k).val.base ((E k).hom (x k))).val) l (𝓝 q) := hlq
  have hqs : S.P.F.proj q = S.s := by
    have h3 : Tendsto (fun k => (t₂ k).val.base) l (𝓝 (S.P.F.proj q)) :=
      ((S.P.F.proj_continuous.tendsto q).comp hyq).congr (fun k => proj_realise _ _ _)
    let e := chartAt (BaseModel g (n+S.stab.ℓ)) S.s
    have hq' : S.P.F.proj q ∈ e.source := hK₀s hq
    have h4 := (e.continuousAt hq').tendsto.comp h3
    have h5 := (e.continuousAt (mem_chart_source _ S.s)).tendsto.comp hb₂
    exact e.injOn hq' (mem_chart_source _ S.s) (tendsto_nhds_unique h4 h5)
  obtain ⟨w', hw'⟩ := exists_realise S.P S.s q hqs
  obtain ⟨w, rfl⟩ : ∃ w : a.domain.curve.C, S.iso.hom w = w' :=
    ⟨S.iso.hom.symm w', S.iso.hom.apply_symm_apply w'⟩
  have h₀ : ∀ u₀ : a.domain.curve.C,
      (S.P.F.proj (S.P.realise S.s (S.iso.hom u₀)).val, centralPoints S i) ∈ (S.lift i).domain ∧
        ∀ j, S.P.F.proj (centralPoints S i j) =
          S.P.F.proj (S.P.realise S.s (S.iso.hom u₀)).val :=
    fun u₀ => lift_condition S i S.s _ _ (fun _ => proj_realise _ _ _) (proj_realise _ _ _)
      (S.central i).1
  have lim₁ := tendsto_lift S i (tendsto_pts S h h₁ i) hx
    (fun k => lift_condition S i (t₁ k).val.base _ _
      (fun _ => ((t₁ k).val.pts _).property) (proj_realise _ _ _) (hd₁ k i)) (h₀ z)
  rw [← hw'] at hyq
  have lim₂ := tendsto_lift S i (tendsto_pts S h h₂ i) hyq
    (fun k => lift_condition S i (t₂ k).val.base _ _
      (fun _ => ((t₂ k).val.pts _).property) (proj_realise _ _ _) (hd₂ k i)) (h₀ w)
  have heq : (S.lift i).lift (centralPoints S i) (S.P.realise S.s (S.iso.hom w)).val =
      (S.lift i).lift (centralPoints S i) (S.P.realise S.s (S.iso.hom z)).val :=
    tendsto_nhds_unique (lim₂.congr (fun k => hlift k i (x k))) lim₁
  have hwz : w = z := hinj i
    (((S.central i).2 w).symm.trans (heq.trans ((S.central i).2 z)))
  rw [hwz] at hyq
  exact hyq

/-! ### Two relabellings agreeing on a fibre -/

theorem relabel_perm (i : ι) (b : S.P.B) (v₁ v₂ : Fin (α i).r → S.P.T)
    (hv₁ : ∀ j, S.P.F.proj (v₁ j) = b) (hv₂ : ∀ j, S.P.F.proj (v₂ j) = b)
    (h₁ : (b, v₁) ∈ (S.lift i).domain) (h₂ : (b, v₂) ∈ (S.lift i).domain)
    (heq : ∀ x : (S.P.obj b).val.curve.C,
      (S.lift i).lift v₁ (S.P.realise b x).val = (S.lift i).lift v₂ (S.P.realise b x).val) :
    ∃ τ : Equiv.Perm (Fin (α i).r), ∀ j, v₁ j = v₂ (τ j) := by
  choose y₁ hy₁ using fun j => exists_realise S.P b (v₁ j) (hv₁ j)
  choose y₂ hy₂ using fun j => exists_realise S.P b (v₂ j) (hv₂ j)
  have l₁ : listPoints S.P b y₁ = v₁ := funext hy₁
  have l₂ : listPoints S.P b y₂ = v₂ := funext hy₂
  obtain ⟨H₁, m₁, σ₁, e₁, he₁⟩ := (S.lift i).classifies b y₁ (by rw [l₁]; exact h₁)
  obtain ⟨H₂, m₂, σ₂, e₂, he₂⟩ := (S.lift i).classifies b y₂ (by rw [l₂]; exact h₂)
  rw [l₁] at he₁
  rw [l₂] at he₂
  obtain ⟨z₀⟩ : Nonempty (S.P.obj b).val.curve.C :=
    (S.P.obj b).val.curve.connected.toNonempty
  have hm : m₁ = m₂ := by
    have h3 := congrArg (α i).family.F.proj (((he₁ z₀).symm.trans (heq z₀)).trans (he₂ z₀))
    exact (((α i).family.realise m₁ _).property.symm.trans h3).trans
      ((α i).family.realise m₂ _).property
  subst hm
  have hz : ∀ z, e₁.hom z = e₂.hom z := fun z =>
    ((α i).family.realise m₁).injective
      (Subtype.ext (((he₁ z).symm.trans (heq z)).trans (he₂ z)))
  have hmark : ∀ (y : Fin (α i).r → (S.P.obj b).val.curve.C) H (σ : Equiv.Perm (Fin (α i).r))
      (e : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := S.stab.ℓ) (S.P.obj b).val y H)
        (reindex (n := n) ((α i).family.obj m₁).val σ)) (j : Fin (α i).r),
      e.hom (y j) = ((α i).family.obj m₁).val.mark
        (finSumFinEquiv (Sum.inr (σ.symm j) : Fin n ⊕ Fin (α i).r)) := by
    intro y H σ e j
    have h4 := e.hom_mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin (α i).r))
    rw [remarkCurve_new] at h4
    refine h4.trans ?_
    change ((α i).family.obj m₁).val.mark (auxIndex n σ (finSumFinEquiv (Sum.inr j))) = _
    rw [auxIndex_apply]
    rfl
  refine ⟨σ₁.symm.trans σ₂, fun j => ?_⟩
  have h5 : y₂ (σ₂ (σ₁.symm j)) = y₁ j := by
    refine e₂.hom.injective ?_
    refine (hmark y₂ H₂ σ₂ e₂ _).trans ?_
    rw [Equiv.symm_apply_apply]
    exact (hmark y₁ H₁ σ₁ e₁ j).symm.trans (hz _)
  rw [← hy₁ j, ← hy₂ ((σ₁.symm.trans σ₂) j), Equiv.trans_apply, h5]

/-! ### Local left injectivity -/

theorem tuple_ext (t₁ t₂ : AN.GWTuple S.input) (hb : t₁.base = t₂.base)
    (hm : ∀ (c₁ : S.P.F.fibre t₁.base) (c₂ : S.P.F.fibre t₂.base), c₁.val = c₂.val →
      t₁.map c₁ = t₂.map c₂)
    (hp : ∀ j, (t₁.pts j).val = (t₂.pts j).val) (he : t₁.param = t₂.param) : t₁ = t₂ := by
  obtain ⟨b₁, m₁, p₁, q₁⟩ := t₁
  obtain ⟨b₂, m₂, p₂, q₂⟩ := t₂
  dsimp only at hb hm hp he
  subst hb he
  have h1 : m₁ = m₂ := funext fun c => hm c c rfl
  have h2 : p₁ = p₂ := funext fun j => Subtype.ext (hp j)
  subst h1 h2
  rfl

theorem aux_mem (t : S.Solutions) (j : Fin S.stab.ℓ) :
    t.val.map (S.P.realise t.val.base
      ((S.P.obj t.val.base).val.mark (Fin.natAdd n j))) ∈ S.stab.D.carrier := by
  obtain ⟨_, _, _, hm, _⟩ := t.property
  have e : S.P.realise t.val.base ((S.P.obj t.val.base).val.mark (Fin.natAdd n j)) =
      ⟨S.P.F.mark (Fin.natAdd n j) t.val.base, S.P.F.mark_section _ _⟩ :=
    Subtype.ext (S.P.mark _ _)
  rw [e]
  exact (hm j).1

theorem eventually_eq [T2Space S.P.T] (hFL : FibreLimit S h) (hP : Persist S h)
    {K : Type} (l : Ultrafilter K) (t₁ t₂ : K → S.Solutions)
    (h₁ : Tendsto t₁ l (𝓝 ⟨S.center, h⟩)) (h₂ : Tendsto t₂ l (𝓝 ⟨S.center, h⟩))
    (y : K → ThickenedMapSpace J β α)
    (s₁ : ∀ k, S.Same (t₁ k) (y k)) (s₂ : ∀ k, S.Same (t₂ k) (y k)) :
    ∀ᶠ k in (l : Filter K), t₁ k = t₂ k := by
  choose E hmap hlift hparam hd₁ hd₂ using
    fun k => transition S (t₁ k) (t₂ k) (y k) (s₁ k) (s₂ k)
  have hFL' := hFL K l t₁ t₂ h₁ h₂ E hmap hlift hd₁ hd₂
  have hb₁ := tendsto_base S h h₁
  have hb₂ := tendsto_base S h h₂
  -- the auxiliary marks are preserved
  have haux : ∀ j : Fin S.stab.ℓ, ∀ᶠ k in (l : Filter K),
      (E k).hom ((S.P.obj (t₁ k).val.base).val.mark (Fin.natAdd n j)) =
        (S.P.obj (t₂ k).val.base).val.mark (Fin.natAdd n j) := by
    intro j
    have hz : (S.P.realise S.s (S.iso.hom (S.stab.y j))).val =
        S.P.F.mark (Fin.natAdd n j) S.s := by
      have h3 := S.iso.hom_mark (Fin.natAdd n j)
      have h4 : (addMarks a.domain S.stab.ℓ S.stab.y S.stab.legal).mark (Fin.natAdd n j) =
          S.stab.y j := by
        rw [← finSumFinEquiv_apply_right]
        exact addMarks_new _ _ _ _ j
      rw [h4] at h3
      rw [h3]
      exact S.P.mark _ _
    have hmk : ∀ t : K → S.Solutions, Tendsto (fun k => (t k).val.base) l (𝓝 S.s) →
        Tendsto (fun k => (S.P.realise (t k).val.base
          ((S.P.obj (t k).val.base).val.mark (Fin.natAdd n j))).val) l
          (𝓝 (S.P.realise S.s (S.iso.hom (S.stab.y j))).val) := by
      intro t ht
      rw [hz]
      exact (((S.P.F.mark_continuous (Fin.natAdd n j)).tendsto _).comp ht).congr
        (fun k => (S.P.mark _ _).symm)
    have hE := hFL' (S.stab.y j) _ (hmk t₁ hb₁)
    obtain ⟨N, hN, huniq⟩ := hP K l t₂ h₂ (S.stab.y j) (S.stab.hits j).1
    filter_upwards [huniq, hE.eventually hN, (hmk t₂ hb₂).eventually hN] with k hu k1 k2
    have hc : (t₂ k).val.map (S.P.realise (t₂ k).val.base
        ((E k).hom ((S.P.obj (t₁ k).val.base).val.mark (Fin.natAdd n j)))) ∈ S.stab.D.carrier := by
      rw [hmap k]
      exact aux_mem S (t₁ k) j
    exact (S.P.realise _).injective (hu _ _ k1 k2 hc (aux_mem S (t₂ k) j))
  -- the transitions come from the finite group of the patch
  have hgrp : ∀ᶠ k in (l : Filter K), ∃ γ : S.P.G,
      γ • (t₁ k).val.base = (t₂ k).val.base ∧
        ∀ x : (S.P.obj (t₁ k).val.base).val.curve.C,
          γ • (S.P.realise (t₁ k).val.base x).val =
            (S.P.realise (t₂ k).val.base ((E k).hom x)).val := by
    filter_upwards [eventually_all.2 haux] with k hk
    let E' : MarkedCurve.Iso (S.P.obj (t₁ k).val.base).val (S.P.obj (t₂ k).val.base).val :=
      ⟨(E k).lift, (E k).hom, (E k).hom_ν, fun i => by
        refine Fin.addCases (fun i' => ?_) (fun j => ?_) i
        · exact (E k).hom_mark i'
        · exact hk j⟩
    exact (S.P.full _ _ E').exists
  obtain ⟨γ, hγ⟩ := finite_choice l _ hgrp
  have hfix : ∀ p : S.P.T, S.P.F.proj p = S.s → γ • p = p := by
    intro p hp
    let Q := Σ k : K, (S.P.obj (t₁ k).val.base).val.curve.C
    let F : Filter Q := comap Sigma.fst (l : Filter K) ⊓
      comap (fun q : Q => (S.P.realise (t₁ q.1).val.base q.2).val) (𝓝 p)
    have hF : F.NeBot := by
      refine inf_neBot_iff.2 ?_
      rintro U ⟨U', hU', hUs⟩ T ⟨N, hN, hNT⟩
      have hU'' : ∀ᶠ k in (l : Filter K), k ∈ U' := hU'
      obtain ⟨k, hk, c, hc⟩ :=
        (hU''.and (exists_fibre_near S h h₁ p hp N hN)).exists
      obtain ⟨x, hx⟩ := exists_realise S.P (t₁ k).val.base c.val c.property
      refine ⟨⟨k, x⟩, hUs hk, hNT ?_⟩
      change (S.P.realise (t₁ k).val.base x).val ∈ N
      rw [hx]
      exact hc
    let m : Ultrafilter Q := Ultrafilter.of F
    have hm : (m : Filter Q) ≤ F := Ultrafilter.of_le F
    have hT : Tendsto Sigma.fst (m : Filter Q) (l : Filter K) :=
      map_le_iff_le_comap.2 (hm.trans inf_le_left)
    have hx : Tendsto (fun q : Q => (S.P.realise (t₁ q.1).val.base q.2).val) m (𝓝 p) :=
      tendsto_iff_comap.2 (hm.trans inf_le_right)
    obtain ⟨w', hw'⟩ := exists_realise S.P S.s p hp
    obtain ⟨w, rfl⟩ : ∃ w : a.domain.curve.C, S.iso.hom w = w' :=
      ⟨S.iso.hom.symm w', S.iso.hom.apply_symm_apply w'⟩
    have hE := hFL Q m (fun q => t₁ q.1) (fun q => t₂ q.1) (h₁.comp hT) (h₂.comp hT)
      (fun q => E q.1) (fun q => hmap q.1) (fun q => hlift q.1) (fun q => hd₁ q.1)
      (fun q => hd₂ q.1) w (fun q => q.2) (by rw [hw']; exact hx)
    rw [hw'] at hE
    have hγx : Tendsto (fun q : Q => γ • (S.P.realise (t₁ q.1).val.base q.2).val) m
        (𝓝 (γ • p)) := ((S.P.actT γ).continuous.tendsto p).comp hx
    refine tendsto_nhds_unique (hγx.congr' ?_) hE
    filter_upwards [hT.eventually hγ] with q hq
    exact hq.2 q.2
  have hγ1 : γ = 1 := by
    have hfib : ∀ x : (S.P.obj S.s).val.curve.C,
        γ • (S.P.realise S.s x).val = (S.P.realise S.s x).val :=
      fun x => hfix _ (proj_realise _ _ _)
    have hbase : γ • S.s = S.s := by
      obtain ⟨x⟩ : Nonempty (S.P.obj S.s).val.curve.C :=
        (S.P.obj S.s).val.curve.connected.toNonempty
      have h6 := congrArg S.P.F.proj (hfib x)
      rwa [S.P.equivariant, proj_realise] at h6
    exact (S.P.full S.s S.s (MarkedCurve.Iso.refl _)).unique ⟨hbase, hfib⟩
      ⟨one_smul _ _, fun _ => one_smul _ _⟩
  have hid : ∀ᶠ k in (l : Filter K), (t₁ k).val.base = (t₂ k).val.base ∧
      ∀ x : (S.P.obj (t₁ k).val.base).val.curve.C,
        (S.P.realise (t₂ k).val.base ((E k).hom x)).val =
          (S.P.realise (t₁ k).val.base x).val := by
    filter_upwards [hγ] with k hk
    rw [hγ1] at hk
    exact ⟨(one_smul S.P.G (t₁ k).val.base).symm.trans hk.1,
      fun x => (hk.2 x).symm.trans (one_smul _ _)⟩
  -- the incidence points agree
  have hpts : ∀ i : ι, ∀ᶠ k in (l : Filter K), ∀ j : Fin (α i).r,
      ((t₁ k).val.pts (S.index ⟨i,j⟩)).val = ((t₂ k).val.pts (S.index ⟨i,j⟩)).val := by
    intro i
    have hperm : ∀ᶠ k in (l : Filter K), ∃ τ : Equiv.Perm (Fin (α i).r), ∀ j,
        ((t₁ k).val.pts (S.index ⟨i,j⟩)).val = ((t₂ k).val.pts (S.index ⟨i,τ j⟩)).val := by
      filter_upwards [hid] with k hk
      refine relabel_perm S i (t₁ k).val.base _ _ (fun _ => ((t₁ k).val.pts _).property)
        (fun j => (((t₂ k).val.pts (S.index ⟨i,j⟩)).property).trans hk.1.symm)
        (hd₁ k i) (by rw [hk.1]; exact hd₂ k i) (fun x => ?_)
      have h7 := hlift k i x
      rw [hk.2 x] at h7
      exact h7.symm
    obtain ⟨τ, hτ⟩ := finite_choice l _ hperm
    have hlim : ∀ j, centralPoints S i j = centralPoints S i (τ j) := fun j =>
      tendsto_nhds_unique
        ((tendsto_pi_nhds.1 (tendsto_pts S h h₁ i) j).congr' (hτ.mono fun k hk => hk j))
        (tendsto_pi_nhds.1 (tendsto_pts S h h₂ i) (τ j))
    have hinj₀ : Function.Injective (centralPoints S i) := by
      intro j j' hjj
      have h8 := (S.P.realise S.s).injective (Subtype.ext hjj)
      exact (S.enumerate i).symm.injective (Subtype.ext (S.iso.hom.injective h8))
    have hτ1 : ∀ j, τ j = j := fun j => (hinj₀ (hlim j)).symm
    filter_upwards [hτ] with k hk j
    have h9 := hk j
    rwa [hτ1 j] at h9
  have hall : ∀ᶠ k in (l : Filter K), ∀ j,
      ((t₁ k).val.pts j).val = ((t₂ k).val.pts j).val := by
    filter_upwards [eventually_all.2 hpts] with k hk j
    have h10 := hk (S.index.symm j).1 (S.index.symm j).2
    rwa [Sigma.eta, S.index.apply_symm_apply] at h10
  filter_upwards [hid, hall] with k hk hp
  refine Subtype.ext (tuple_ext S _ _ hk.1 (fun c₁ c₂ hc => ?_) hp (hparam k))
  obtain ⟨x, hx⟩ := exists_realise S.P (t₁ k).val.base c₁.val c₁.property
  have e1 : S.P.realise (t₁ k).val.base x = c₁ := Subtype.ext hx
  have e2 : S.P.realise (t₂ k).val.base ((E k).hom x) = c₂ :=
    Subtype.ext ((hk.2 x).trans (hx.trans hc))
  rw [← e1, ← e2]
  exact (hmap k x).symm

theorem left_injective [T2Space S.P.T] (hFL : FibreLimit S h) (hP : Persist S h) :
    ∃ U : Set S.Solutions, IsOpen U ∧ (⟨S.center, h⟩ : S.Solutions) ∈ U ∧
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, ∀ y : ThickenedMapSpace J β α,
        S.Same z₁ y → S.Same z₂ y → z₁ = z₂ := by
  by_contra hno
  let c : S.Solutions := ⟨S.center, h⟩
  let K := {k : S.Solutions × S.Solutions //
    k.1 ≠ k.2 ∧ ∃ y : ThickenedMapSpace J β α, S.Same k.1 y ∧ S.Same k.2 y}
  have hne : (comap (Subtype.val : K → S.Solutions × S.Solutions) (𝓝 c ×ˢ 𝓝 c)).NeBot := by
    refine comap_neBot_iff.2 (fun s hs => ?_)
    obtain ⟨t, ht, hts⟩ := mem_prod_self_iff.1 hs
    obtain ⟨U, hUt, hU, hcU⟩ := mem_nhds_iff.1 ht
    by_contra hcon
    refine hno ⟨U, hU, hcU, fun z₁ hz₁ z₂ hz₂ y hy₁ hy₂ => ?_⟩
    by_contra hz
    exact hcon ⟨⟨(z₁, z₂), hz, y, hy₁, hy₂⟩, hts (Set.mk_mem_prod (hUt hz₁) (hUt hz₂))⟩
  let l : Ultrafilter K := Ultrafilter.of
    (comap (Subtype.val : K → S.Solutions × S.Solutions) (𝓝 c ×ˢ 𝓝 c))
  have hv : Tendsto (Subtype.val : K → S.Solutions × S.Solutions) l (𝓝 c ×ˢ 𝓝 c) :=
    tendsto_iff_comap.2 (Ultrafilter.of_le _)
  choose y hy using fun k : K => k.property.2
  have := eventually_eq S h hFL hP l (fun k => k.val.1) (fun k => k.val.2)
    (tendsto_fst.comp hv) (tendsto_snd.comp hv) y (fun k => (hy k).1) (fun k => (hy k).2)
  obtain ⟨k, hk⟩ := this.exists
  exact k.property.1 hk

/-! ### Symmetries of the centre -/

theorem aut_trivial_of_locus {Idx : Type} {data : Idx → ThickeningDatum g n atlas J}
    {A B : Finset Idx} {hAB : A ⊆ B} (hs : ForgetStable (data := data) β A B hAB)
    (a : StableThickened J β (FinFam data B)) (hx : a.classOf ∈ zeroLocus data β A B)
    (hl : forget hs a.classOf hx ∈ locus J β (FinFam data A)) :
    ∀ τ ∈ thickAut a.val, τ = Equiv.refl _ := by
  intro τ hτ
  have hz : ∀ k : ↥B, k.1 ∉ A → a.1.param k = 0 := hx
  rw [forget_mk hs a hz hx] at hl
  obtain ⟨b, hb, k, p, M, c, hc⟩ := hl
  have htriv := ((Chart.criterion c).mp hc).2
  obtain ⟨f⟩ : Nonempty (ThickenedMap.Iso b.1 (a.1.restrict hAB hz)) := Quotient.exact hb
  obtain ⟨φ, hφ⟩ := hτ.1
  let T : MarkedCurve.Iso a.1.domain a.1.domain := ⟨φ, τ, hφ, hτ.2.1⟩
  let σ : MarkedCurve.Iso b.1.domain b.1.domain := f.hom.trans (T.trans f.hom.symm)
  have hF : ∀ x, f.hom.hom (σ.hom x) = τ (f.hom.hom x) :=
    fun x => f.hom.hom.apply_symm_apply (τ (f.hom.hom x))
  have hσ : σ.hom ∈ thickAut b.1 := by
    refine ⟨⟨σ.lift, σ.hom_ν⟩, σ.hom_mark, fun x => ?_, fun i x => ?_⟩
    · refine (f.u_eq _).trans (Eq.trans ?_ (f.u_eq x).symm)
      rw [hF x]
      exact hτ.2.2.1 _
    · refine (f.φ_eq i _).trans (Eq.trans ?_ (f.φ_eq i x).symm)
      rw [hF x]
      exact hτ.2.2.2 _ _
  have h1 := htriv _ hσ
  refine Equiv.ext fun w => ?_
  obtain ⟨x, rfl⟩ : ∃ x, f.hom.hom x = w := ⟨f.hom.hom.symm w, f.hom.hom.apply_symm_apply w⟩
  have h2 := hF x
  rw [h1] at h2
  exact h2.symm

/-! ### Assembly for one slice -/

theorem inj_core {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}
    {A B : Finset Idx} {hAB : A ⊆ B} (hs : ForgetStable (data := data) β A B hAB)
    (D : GraphMetrics X) (τ : TopologicalSpace (ThickenedMapSpace J β (FinFam data B)))
    (hτ : TopologyFor D τ)
    (a : StableThickened J β (FinFam data B)) (hx : a.classOf ∈ zeroLocus data β A B)
    (hl : forget hs a.classOf hx ∈ locus J β (FinFam data A))
    (S : Slice a.val) (h : S.center.IsModuliPoint S.input)
    (hP : Persist S h) (hL : IsEmpty ↥B → Limit S h) :
    (∃ U : Set S.Solutions, IsOpen U ∧ (⟨S.center, h⟩ : S.Solutions) ∈ U ∧
      ∀ z₁ ∈ U, ∀ z₂ ∈ U, ∀ y : ThickenedMapSpace J β (FinFam data B),
        S.Same z₁ y → S.Same z₂ y → z₁ = z₂) ∧
    (∀ z : S.Solutions, ∀ y₁ y₂ : ThickenedMapSpace J β (FinFam data B),
      S.Same z y₁ → S.Same z y₂ → y₁ = y₂) := by
  obtain ⟨c⟩ : Nonempty a.val.domain.curve.C := a.val.domain.curve.connected.toNonempty
  have : Nonempty X := ⟨a.val.u c⟩
  have : T2Space S.P.T := t2_of_graphMetric S.metric
  have hFL : FibreLimit S h := by
    rcases isEmpty_or_nonempty ↥B with he | hne
    · exact fibreLimit_of_limit S h (hL he) (aut_trivial_of_locus hs a hx hl)
    · obtain ⟨gm, -⟩ := hτ.1 hne
      have hT : T2Space (∀ i, (FinFam data B i).C) := t2_of_graphMetric gm
      have : ∀ i, T2Space (FinFam data B i).C := fun i =>
        T2Space.of_injective_continuous
          (f := Function.update (fun j => a.val.φ j c) i)
          (Function.update_injective _ _) (continuous_const.update i continuous_id)
      exact fibreLimit_of_nonempty S h a.φ_injective
  exact ⟨left_injective S h hFL hP, right_unique S⟩

/-- Local left injectivity and right uniqueness of the slice comparison. -/
theorem proved : ImplicitAtlas.Full.GW.SliceHomeoStages.SliceHomeoInj := by
  intro E X _ _ _ _ M atlas J β D g n hDM hatlas Idx _ data hchart c hc τ hτ hT2 A B hAB hs a hx
    hloc S hA hR h
  refine inj_core hs D (τ B) (hτ B) a hx hloc S h
    (_root_.ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Persist.persist
      S hatlas h) (fun he => ?_)
  haveI := he
  intro K l t₁ t₂ h₁ h₂ e he'
  exact ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceTrivialAut.Limit.limit S hatlas hA h
    l t₁ t₂ h₁ h₂ e he'

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Inj.Basic
end
