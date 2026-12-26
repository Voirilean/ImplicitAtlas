import Mathlib
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Geometry
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.CellLike
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.ChartGerm

/-!
# Every closed stratum of a locally orientable stratified atlas is locally orientable
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Set
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

section CellLike
variable {M S : Type} [TopologicalSpace M] [PartialOrder S] [Finite S] (τ : Stratification M S)
  (n : ℤ)

/-- Strata of top dimension meet every neighbourhood of a point, above its stratum. -/
theorem top_dense (hτ : IsCellLike τ n) {s : S} {q : M} (hq : τ.level q = s) :
    ∃ z : M, s ≤ τ.level z ∧ τ.dim (τ.level z) = n := by
  classical
  let V : Set M := {x | s ≤ τ.level x}
  have hV : IsOpen V := τ.upper_open s
  have hqV : q ∈ V := le_of_eq hq.symm
  obtain ⟨u, hu, hmax⟩ := Set.Finite.exists_maximal_wrt id (τ.level '' V) (Set.toFinite _)
    ⟨_, q, hqV, rfl⟩
  obtain ⟨z₀, hz₀V, hz₀⟩ := hu
  let W : Set M := V ∩ {x | u ≤ τ.level x}
  have hW : IsOpen W := hV.inter (τ.upper_open u)
  have hWu : ∀ x ∈ W, τ.level x = u := fun x hx => (hmax _ ⟨x, hx.1, rfl⟩ hx.2).symm
  have hz₀W : z₀ ∈ W := ⟨hz₀V, le_of_eq hz₀.symm⟩
  have hint : ∃ z ∈ W, z ∉ boundarySet τ := by
    rcases hτ.1.2 z₀ with ⟨hz, _⟩ | ⟨hzB, m, -, e, hze, he⟩
    · exact ⟨z₀, hz₀W, hz⟩
    have h0 : (e z₀).1.val = 0 := (he z₀ hze).1 hzB
    have hT : IsOpen (e.target ∩ e.symm ⁻¹' W) := e.isOpen_inter_preimage_symm hW
    have hmem : e z₀ ∈ e.target ∩ e.symm ⁻¹' W := by
      refine ⟨e.map_source hze, ?_⟩
      show e.symm (e z₀) ∈ W
      rw [e.left_inv hze]
      exact hz₀W
    obtain ⟨r, hr, hrT⟩ := half_pos_mem hT _ hmem h0
    refine ⟨e.symm (⟨r, hr.le⟩, (e z₀).2), hrT.2, fun hbd => ?_⟩
    have := (he _ (e.map_target hrT.1)).1 hbd
    rw [e.right_inv hrT.1] at this
    exact hr.ne' this
  obtain ⟨z, hzW, hzB⟩ := hint
  have hzu : τ.level z = u := hWu z hzW
  obtain ⟨m, hm, κ, hzκ, -⟩ : ∃ m : ℕ, (m : ℤ) = n ∧ ∃ κ : PartialHomeomorph M (VFC.Rn m),
      z ∈ κ.source ∧ ∀ w ∈ κ.source, w ∉ boundarySet τ := by
    rcases hτ.1.2 z with ⟨-, h⟩ | ⟨h, _⟩
    · exact h
    · exact absurd h hzB
  obtain ⟨k, hk, N, hN, hzN, h, hc, hi⟩ := exists_embed (τ.restrictClosed u) (τ.dim u)
    (cellLike_restrictClosed τ n u hτ) ⟨z, le_of_eq hzu⟩
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hN
  let N' : Set M := W ∩ O ∩ κ.source
  have hN' : IsOpen N' := (hW.inter hO).inter κ.open_source
  have hzN' : z ∈ N' := ⟨⟨hzW, hzN⟩, hzκ⟩
  let h' : M → (Fin k → ℝ) := fun x =>
    if hx : τ.level x ≤ u then h ⟨x, hx⟩ else fun _ => 0
  have hle : ∀ x ∈ N', τ.level x ≤ u := fun x hx => le_of_eq (hWu x hx.1.1)
  have e' : ∀ x (hx : x ∈ N'), h' x = h ⟨x, hle x hx⟩ := fun x hx => dif_pos (hle x hx)
  have hc' : ContinuousOn h' N' := by
    rw [continuousOn_iff_continuous_restrict]
    have e1 : N'.restrict h' = fun x : N' => h ⟨x.1, hle x.1 x.2⟩ :=
      funext fun x => e' x.1 x.2
    rw [e1]
    exact hc.comp_continuous (continuous_subtype_val.subtype_mk _) fun x => x.2.1.2
  have hi' : InjOn h' N' := by
    intro a ha b hb hab
    rw [e' a ha, e' b hb] at hab
    exact congrArg Subtype.val (hi (show (⟨a, hle a ha⟩ : closedStratum τ u) ∈ _ from ha.1.2)
      (show (⟨b, hle b hb⟩ : closedStratum τ u) ∈ _ from hb.1.2) hab)
  have h1 : m ≤ k := chart_dim κ hzκ hN' hzN' h' hc' hi'
  have h2 : τ.dim u ≤ n := dim_le τ n hτ ⟨z, hzu⟩
  have hsz : s ≤ τ.level z := hzW.1
  refine ⟨z, hsz, ?_⟩
  rw [hzu]
  omega

end CellLike

/-- Above a stratum which is not of top dimension there is a stratum of one dimension more. -/
theorem exists_above (k : ℕ) : ∀ (M S : Type) [TopologicalSpace M] [PartialOrder S] [Finite S]
    (τ : Stratification M S) (n : ℤ), IsCellLike τ n → ∀ (s : S) (q : M), τ.level q = s →
    n = τ.dim s + k + 1 → ∃ t : S, s < t ∧ τ.dim t = τ.dim s + 1 := by
  induction k with
  | zero =>
    intro M S _ _ _ τ n hτ s q hq hn
    obtain ⟨z, hsz, hz⟩ := top_dense τ n hτ hq
    refine ⟨τ.level z, lt_of_le_of_ne hsz (fun e => ?_), by rw [hz, hn]; simp⟩
    rw [← e] at hz
    omega
  | succ k ih =>
    intro M S _ _ _ τ n hτ s q hq hn
    obtain ⟨z, hsz, hz⟩ := top_dense τ n hτ hq
    set u := τ.level z with hu
    have hsu : s < u := lt_of_le_of_ne hsz (fun e => by rw [← e] at hz; omega)
    let σ₁ := τ.restrictClosed u
    have h₁ : IsCellLike σ₁ (τ.dim u) := cellLike_restrictClosed τ n u hτ
    let σ₂ := σ₁.restrictBoundary
    have h₂ : IsCellLike σ₂ (τ.dim u - 1) := cellLike_restrictBoundary σ₁ (τ.dim u) h₁
    let s' : σ₁.boundary := ⟨⟨s, hsu.le⟩, show s < u from hsu⟩
    have hqu : τ.level q ≤ u := by rw [hq]; exact hsu.le
    let q1 : closedStratum τ u := ⟨q, hqu⟩
    have hq1 : q1 ∈ boundarySet σ₁ := show τ.level q < u by rw [hq]; exact hsu
    let q2 : boundarySet σ₁ := ⟨q1, hq1⟩
    have hq2 : σ₂.level q2 = s' := Subtype.ext (Subtype.ext hq)
    have hn2 : τ.dim u - 1 = σ₂.dim s' + k + 1 := by
      show τ.dim u - 1 = τ.dim s + k + 1
      rw [hz, hn]
      push_cast
      ring
    obtain ⟨t', ht', hd'⟩ := ih _ _ σ₂ (τ.dim u - 1) h₂ s' q2 hq2 hn2
    exact ⟨t'.val.val, ht', hd'⟩

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)

/-- The cell-like model of a chart at a regular point. -/
theorem chart_model (J : Finset ι) (p : SA.atlas.charts.space J) (hp : p ∈ SA.atlas.charts.reg J) :
    ∃ (M : Type) (_ : TopologicalSpace M) (τ : Stratification M S) (q : M),
      IsCellLike τ (d + (GA.dimE SA.atlas.lab J : ℤ)) ∧
      (∀ s, τ.dim s = SA.baseStrata.dim s + (GA.dimE SA.atlas.lab J : ℤ)) ∧
      τ.level q = SA.chartLevel J p := by
  have hf : GA.Foot SA.atlas.transitions J J p p := (SA.atlas.compatible.1 J p p).2 rfl
  rcases SA.stratified_lifts J J (Finset.Subset.refl J) p p hf hp with
    ⟨m, hm, e, hpe, -, τ, -, hτd, hτ, hu⟩ | ⟨m, hm, e, hpe, -, -, τ, -, hτd, hτ, hu⟩
  · rw [hm] at hτ
    exact ⟨_, inferInstance, τ, (e p).1, hτ, hτd, (hu p hpe).symm⟩
  · rw [hm] at hτ
    exact ⟨_, inferInstance, τ, (e p).1, hτ, hτd, (hu p hpe).symm⟩

theorem chart_dim_lt (J : Finset ι) (p : SA.atlas.charts.space J)
    (hp : p ∈ SA.atlas.charts.reg J) {s u : S} (hs : SA.chartLevel J p = s) (hsu : s < u) :
    SA.baseStrata.dim s < SA.baseStrata.dim u := by
  obtain ⟨M, _, τ, q, hτ, hd, hq⟩ := chart_model SA J p hp
  have := dim_lt τ _ hτ hsu ⟨q, show τ.level q = s by rw [hq, hs]⟩
  rw [hd, hd] at this
  omega

theorem chart_dim_le (J : Finset ι) (p : SA.atlas.charts.space J)
    (hp : p ∈ SA.atlas.charts.reg J) {s : S} (hs : SA.chartLevel J p = s) :
    SA.baseStrata.dim s ≤ d := by
  obtain ⟨M, _, τ, q, hτ, hd, hq⟩ := chart_model SA J p hp
  have := dim_le τ _ hτ (s := s) ⟨q, show τ.level q = s by rw [hq, hs]⟩
  rw [hd] at this
  omega

theorem chart_above (J : Finset ι) (p : SA.atlas.charts.space J)
    (hp : p ∈ SA.atlas.charts.reg J) {s : S} (hs : SA.chartLevel J p = s)
    (hd' : SA.baseStrata.dim s < d) :
    ∃ t : S, s < t ∧ SA.baseStrata.dim t = SA.baseStrata.dim s + 1 := by
  obtain ⟨M, _, τ, q, hτ, hd, hq⟩ := chart_model SA J p hp
  obtain ⟨t, hst, ht⟩ := exists_above (d - SA.baseStrata.dim s - 1).toNat M S τ _ hτ s q
    (by rw [hq, hs]) (by rw [hd]; omega)
  rw [hd, hd] at ht
  exact ⟨t, hst, by omega⟩

/-- Multiplication by a scalar. -/
def sc {R : Type} [CommRing R] (c : R) (M : ModuleCat.{0} R) : M ⟶ M := c • 𝟙 M

theorem sc_comm {R : Type} [CommRing R] (c : R) {M N : ModuleCat.{0} R} (f : M ⟶ N) :
    sc c M ≫ f = f ≫ sc c N := by
  unfold sc
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- The obstruction action is the scalar by which a stabilizer acts on the chart line. -/
theorem obs_scalar {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {d' : ℤ}
    (A : GA.Atlas Y ι d') (hA : GA.LocallyOrientable A) (I : Finset ι) (x : A.Regular I)
    (hx : x.val ∈ GA.extraZero A.charts ∅ I) (g : GA.Gamma A.lab I)
    (h : A.charts.act I g x.val = x.val) (c : ℤ)
    (hc : GA.chartLineAction (R := ℤ) A I x g h = sc c (GA.chartLine A I x ℤ)) :
    GA.obsLineAction (R := ℤ) A.lab I g = sc c (GA.ObsLine A.lab I ℤ) := by
  obtain ⟨e₁⟩ := (GA.Impl.LineRank.lineRanks ι Y d' A ℤ).1 I
  obtain ⟨e₂⟩ := (GA.Impl.LineRank.lineRanks ι Y d' A ℤ).2.1 I x
  let f : GA.ObsLine A.lab I ℤ ⟶ GA.chartLine A I x ℤ := (e₁.symm.trans e₂).toModuleIso.hom
  haveI : Mono f := inferInstance
  have key := hA I x hx g h f
  rw [hc, ← sc_comm c f] at key
  exact (cancel_mono f).1 key

/-- Local orientability follows from a codimension-zero comparison at every point. -/
theorem orientable_of_codim0 {Y Z : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    [TopologicalSpace Z] [CompactSpace Z] [T2Space Z] {d₁ d₂ : ℤ} (A : GA.Atlas Y ι d₁)
    (B : GA.Atlas Z ι d₂) (hA : GA.LocallyOrientable A) (I : Finset ι) (hlab : B.lab = A.lab)
    (x : B.Regular I) (g : GA.Gamma B.lab I) (h : B.charts.act I g x.val = x.val)
    (f : GA.ObsLine B.lab I ℤ ⟶ GA.chartLine B I x ℤ)
    (y : A.Regular I) (hy : y.val ∈ GA.extraZero A.charts ∅ I)
    (gA : GA.Gamma A.lab I) (hA' : A.charts.act I gA y.val = y.val)
    (hobs : (GA.obsLineAction (R := ℤ) B.lab I g ≫ f = f ≫ GA.chartLineAction B I x g h) ↔
      (∀ c : ℤ, GA.obsLineAction (R := ℤ) A.lab I gA = sc c (GA.ObsLine A.lab I ℤ) →
        GA.obsLineAction (R := ℤ) B.lab I g = sc c (GA.ObsLine B.lab I ℤ) →
        GA.obsLineAction (R := ℤ) B.lab I g ≫ f = f ≫ GA.chartLineAction B I x g h))
    (hchar : ∀ c : ℤ, GA.chartLineAction (R := ℤ) A I y gA hA' = sc c (GA.chartLine A I y ℤ) →
      GA.chartLineAction (R := ℤ) B I x g h = sc c (GA.chartLine B I x ℤ))
    (hobsAB : ∀ c : ℤ, GA.obsLineAction (R := ℤ) A.lab I gA = sc c (GA.ObsLine A.lab I ℤ) →
        GA.obsLineAction (R := ℤ) B.lab I g = sc c (GA.ObsLine B.lab I ℤ)) :
    GA.obsLineAction (R := ℤ) B.lab I g ≫ f = f ≫ GA.chartLineAction B I x g h := by
  obtain ⟨c, hc⟩ := exists_scalar A I ℤ y (GA.chartLineAction (R := ℤ) A I y gA hA')
  have h1 := obs_scalar A hA I y hy gA hA' c hc
  rw [hchar c hc, hobsAB c h1]
  exact sc_comm c f

variable (hv : ClosedStratumValid SA)

/-- The closed strata of a locally orientable stratified atlas are locally orientable. -/
theorem closed_orientable (hX : GA.LocallyOrientable SA.atlas) (t : S) :
    GA.LocallyOrientable (closedAtlas SA hv t) := by
  suffices key : ∀ (k : ℕ) (t : S), (d - SA.baseStrata.dim t).toNat = k →
      GA.LocallyOrientable (closedAtlas SA hv t) from key _ t rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro t hk I x hx g h f
    obtain ⟨y₀, -, hy₀⟩ := dense_interior (closedAtlas SA hv t) I x ⊤ trivial
    have hy₀l : SA.chartLevel I y₀.val.val = t := by
      have h1 : SA.chartLevel I y₀.val.val ≤ t := y₀.val.property
      exact h1.lt_or_eq.resolve_left hy₀
    have hy₀r : y₀.val.val ∈ SA.atlas.charts.reg I := y₀.property
    have hle : SA.baseStrata.dim t ≤ d := chart_dim_le SA I _ hy₀r hy₀l
    by_cases htop : SA.baseStrata.dim t = d
    · -- top strata: compare with the whole atlas
      let j : C((closedAtlas SA hv t).Regular I, SA.atlas.Regular I) :=
        ⟨fun y => ⟨y.val.val, y.property⟩,
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
      have hj : Function.Injective j := fun a b e =>
        Subtype.ext (Subtype.ext (congrArg (fun w : SA.atlas.Regular I => w.val) e))
      have hdim : GA.regDim (closedAtlas SA hv t) I = GA.regDim SA.atlas I := by
        show (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab I : ℤ)).toNat =
          (d + (GA.dimE SA.atlas.lab I : ℤ)).toNat
        rw [htop]
      -- a level `t` point has no higher strata nearby
      have hmax : ∀ p : SA.atlas.charts.space I, p ∈ SA.atlas.charts.reg I →
          SA.chartLevel I p = t → ∀ z : SA.atlas.charts.space I, z ∈ SA.atlas.charts.reg I →
          t ≤ SA.chartLevel I z → SA.chartLevel I z = t := by
        intro p hp hpt z hz htz
        by_contra hne
        have h1 := chart_dim_lt SA I p hp hpt (lt_of_le_of_ne htz (Ne.symm hne))
        have h2 := chart_dim_le SA I z hz (s := SA.chartLevel I z) rfl
        omega
      have hlev : ∀ y : (closedAtlas SA hv t).Regular I, y ∉ bdSet (closedAtlas SA hv t) I →
          SA.chartLevel I y.val.val = t := by
        intro y hy
        have h1 : SA.chartLevel I y.val.val ≤ t := y.val.property
        exact h1.lt_or_eq.resolve_left hy
      have hopenl : ∀ s : S, IsOpen {z : SA.atlas.Regular I | s ≤ SA.chartLevel I z.val} :=
        fun s => (SA.chart_lsc I s).preimage continuous_subtype_val
      have hjo : IsOpenEmbedding (fun y : ↥(bdSet (closedAtlas SA hv t) I)ᶜ => j y.val) := by
        refine ⟨⟨?_, fun a b e => Subtype.ext (hj e)⟩, ?_⟩
        · refine IsInducing.of_comp (j.continuous.comp continuous_subtype_val)
            continuous_subtype_val ?_
          have hi : IsInducing (fun y : ↥(bdSet (closedAtlas SA hv t) I)ᶜ => y.val.val.val) :=
            IsInducing.subtypeVal.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
          exact hi
        · refine isOpen_iff_mem_nhds.2 ?_
          rintro _ ⟨y, rfl⟩
          have hyl := hlev y.val y.property
          refine Filter.mem_of_superset ((hopenl t).mem_nhds (le_of_eq hyl.symm)) fun z hz => ?_
          have hzt : SA.chartLevel I z.val = t :=
            hmax _ y.val.property hyl z.val z.property hz
          exact ⟨⟨⟨⟨z.val, le_of_eq hzt⟩, z.property⟩, fun hlt => hlt.ne hzt⟩, rfl⟩
      have hjB : ∀ y, y ∉ bdSet (closedAtlas SA hv t) I → j y ∉ bdSet SA.atlas I := by
        intro y hy hbd
        have hyl := hlev y hy
        have htB : t ∈ SA.baseStrata.boundary := by
          have : y.val.val ∈ SA.chartLevel I ⁻¹' SA.baseStrata.boundary := by
            rw [SA.chart_bd]
            exact hbd
          rw [← hyl]
          exact this
        obtain ⟨z, hzU, hz⟩ := dense_interior SA.atlas I (j y) ⟨_, hopenl t⟩ (le_of_eq hyl.symm)
        have hzt : SA.chartLevel I z.val = t :=
          hmax _ y.property hyl z.val z.property hzU
        refine hz (show z.val ∈ SA.atlas.charts.bd I from ?_)
        rw [← SA.chart_bd]
        show SA.chartLevel I z.val ∈ SA.baseStrata.boundary
        rw [hzt]
        exact htB
      have hzero : (j x).val ∈ GA.extraZero SA.atlas.charts ∅ I := hx
      have hact : SA.atlas.charts.act I g (j x).val = (j x).val := congrArg Subtype.val h
      refine orientable_of_codim0 SA.atlas (closedAtlas SA hv t) hX I rfl x g h f (j x) hzero g
        hact ⟨fun e _ _ _ => e, fun e => ?_⟩ (fun c hc => ?_) (fun c hc => hc)
      · obtain ⟨c, hc⟩ := exists_scalar SA.atlas I ℤ (j x)
          (GA.chartLineAction (R := ℤ) SA.atlas I (j x) g hact)
        have h1 := obs_scalar SA.atlas hX I (j x) hzero g hact c hc
        exact e c h1 h1
      · exact char_codim0 SA.atlas I ℤ (closedAtlas SA hv t) hdim j hj hjo hjB g g
          (fun y => rfl) x h hact c hc
    · -- lower strata: compare with the boundary of a stratum of one dimension more
      obtain ⟨u, htu, hu⟩ := chart_above SA I _ hy₀r hy₀l (lt_of_le_of_ne hle htop)
      have huo : GA.LocallyOrientable (closedAtlas SA hv u) := by
        have hul : SA.baseStrata.dim u ≤ d := by
          obtain ⟨M, _, τ, q, hτ, hd, hq⟩ := chart_model SA I _ hy₀r
          obtain ⟨m, hm, c, hpc, hc⟩ := exists_faceChart τ _ hτ htu (p := q) (by rw [hq, hy₀l])
          obtain ⟨z, -, hz⟩ := near_level τ _ hτ htu (p := q) (by rw [hq, hy₀l]) isOpen_univ
            trivial
          have := dim_le τ _ hτ (s := u) ⟨z, hz⟩
          rw [hd] at this
          omega
        exact ih _ (by omega) u rfl
      let B0 := closedAtlas SA hv u
      let A := VA.PartialOrientation.Abs.BdStalk.dA B0
      have hAo : GA.LocallyOrientable A :=
        VA.PartialOrientation.Abs.BdStalk.dA_locallyOrientable B0 huo
      let j : C((closedAtlas SA hv t).Regular I, A.Regular I) :=
        ⟨fun y => ⟨⟨⟨y.val.val, le_trans y.val.property htu.le⟩,
            show SA.chartLevel I y.val.val < u from lt_of_le_of_lt y.val.property htu⟩,
            y.property⟩,
          (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk
            _).subtype_mk _⟩
      have hj : Function.Injective j := fun a b e =>
        Subtype.ext (Subtype.ext (congrArg (fun w : A.Regular I => w.val.val.val) e))
      have hdim : GA.regDim (closedAtlas SA hv t) I = GA.regDim A I := by
        show (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab I : ℤ)).toNat =
          (SA.baseStrata.dim u - 1 + (GA.dimE SA.atlas.lab I : ℤ)).toNat
        rw [hu]
        congr 1
        ring
      have hlev : ∀ y : (closedAtlas SA hv t).Regular I, y ∉ bdSet (closedAtlas SA hv t) I →
          SA.chartLevel I y.val.val = t := by
        intro y hy
        have h1 : SA.chartLevel I y.val.val ≤ t := y.val.property
        exact h1.lt_or_eq.resolve_left hy
      have hjo : IsOpenEmbedding (fun y : ↥(bdSet (closedAtlas SA hv t) I)ᶜ => j y.val) := by
        refine ⟨⟨?_, fun a b e => Subtype.ext (hj e)⟩, ?_⟩
        · have hval : Continuous (fun w : A.Regular I => w.val.val.val) :=
            continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
          refine IsInducing.of_comp (j.continuous.comp continuous_subtype_val) hval ?_
          have hi : IsInducing (fun y : ↥(bdSet (closedAtlas SA hv t) I)ᶜ => y.val.val.val) :=
            IsInducing.subtypeVal.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
          exact hi
        · refine isOpen_iff_mem_nhds.2 ?_
          rintro _ ⟨y, rfl⟩
          have hyl := hlev y.val y.property
          have hval : Continuous (fun w : A.Regular I => w.val.val.val) :=
            continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)
          refine Filter.mem_of_superset (((SA.chart_lsc I t).preimage hval).mem_nhds
            (le_of_eq hyl.symm)) fun z hz => ?_
          have hzu : SA.chartLevel I z.val.val.val < u := z.val.property
          have hzr : z.val.val.val ∈ SA.atlas.charts.reg I := z.property
          have hzt : SA.chartLevel I z.val.val.val = t := by
            by_contra hne
            have h1 := chart_dim_lt SA I _ y.val.property hyl
              (lt_of_le_of_ne (show t ≤ SA.chartLevel I z.val.val.val from hz) (Ne.symm hne))
            have h2 := chart_dim_lt SA I _ hzr rfl hzu
            omega
          exact ⟨⟨⟨⟨z.val.val.val, le_of_eq hzt⟩, hzr⟩, fun hlt => hlt.ne hzt⟩, rfl⟩
      have hjB : ∀ y, y ∉ bdSet (closedAtlas SA hv t) I → j y ∉ bdSet A I :=
        fun y _ hbd => hbd
      have hzero : (j x).val ∈ GA.extraZero A.charts ∅ I := hx
      have h' : ((closedAtlas SA hv t).charts.act I g x.val).val = x.val.val :=
        congrArg Subtype.val h
      have hact : A.charts.act I g (j x).val = (j x).val := by
        refine Subtype.ext (Subtype.ext ?_)
        exact h'
      refine orientable_of_codim0 A (closedAtlas SA hv t) hAo I rfl x g h f (j x) hzero g
        hact ⟨fun e _ _ _ => e, fun e => ?_⟩ (fun c hc => ?_) (fun c hc => hc)
      · obtain ⟨c, hc⟩ := exists_scalar A I ℤ (j x) (GA.chartLineAction (R := ℤ) A I (j x) g hact)
        have h1 := obs_scalar A hAo I (j x) hzero g hact c hc
        exact e c h1 h1
      · exact char_codim0 A I ℤ (closedAtlas SA hv t) hdim j hj hjo hjB g g
          (fun y => rfl) x h hact c hc

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
