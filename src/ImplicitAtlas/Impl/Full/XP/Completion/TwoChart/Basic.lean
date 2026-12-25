import ImplicitAtlas.Impl.Full.XP.Completion.TwoChart.Orientation
import ImplicitAtlas.Impl.Full.XP.Completion.TwoChart.Comparison
import ImplicitAtlas.Impl.Full.XP.Completion.PairSheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PairStalks.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PairVanish.Basic
import ImplicitAtlas.Impl.PhaseOne.Pair.Support.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.RelativeDuality.LocalModels.Proof

/-!
# The two-chart comparison theorem (Pardon §2.3.4–5)

The push formula and the supported cone are those of `pairModel`; purity is the homotopy
K-sheaf property together with the computation of the point stalks.  The orientation line is
obtained from a coordinate ball of one of the two charts: its relative homology maps to every
value of the presheaf near a point, and at each point it is an isomorphism.
-/

open CategoryTheory CategoryTheory.Limits Set Metric
open ImplicitAtlas ImplicitAtlas.PhaseOne ImplicitAtlas.Full ImplicitAtlas.Full.HA
open ImplicitAtlas.PhaseOne.PairModel
open ImplicitAtlas.Impl.Full.XP.Completion.PairStalks (CC QIso qiso_comp qiso_left qiso_right
  qiso_homeo qiso_sets excision relativeMap_eq regrade_map_bijective footPt footPt_zero foot_iff
  foot_mem compl_left compl_right)

noncomputable section

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.TwoChart

/-- Metric spaces are Hausdorff (stated by hand to keep instance search short). -/
theorem t2m (E : Type) [MetricSpace E] : T2Space E :=
  ⟨fun x y h => ⟨ball x (dist x y / 2), ball y (dist x y / 2), isOpen_ball, isOpen_ball,
    mem_ball_self (half_pos (dist_pos.2 h)), mem_ball_self (half_pos (dist_pos.2 h)),
    ball_disjoint_ball (by linarith)⟩⟩

/-! ## Excision for open embeddings -/

theorem qiso_emb {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (j : C(Y, Z)) (hj : Topology.IsOpenEmbedding j) (D : Set Z) (hD : IsClosed D)
    (hDj : D ⊆ range j) {A : Set Y} (hA : ∀ y, y ∈ A ↔ j y ∉ D) (h : MapsTo j A Dᶜ) :
    QIso (pairMap ℚ A Dᶜ j h) := by
  let κ : Y ≃ₜ range j := Homeomorph.ofIsEmbedding j hj.isEmbedding
  let A' : Set (range j) := {u | u.1 ∉ D}
  have h1 : MapsTo (⟨κ, κ.continuous⟩ : C(Y, range j)) A A' := fun y hy => (hA y).1 hy
  have h2 : MapsTo (Full.HA.Impl.LocalExcision.incl (range j)) A' Dᶜ := fun u hu => hu
  have q1 : QIso (pairMap ℚ A A' ⟨κ, κ.continuous⟩ h1) :=
    qiso_homeo κ A A' (fun y => hA y) _ (fun _ => rfl) h1
  have q2 : QIso (pairMap ℚ A' Dᶜ (Full.HA.Impl.LocalExcision.incl (range j)) h2) :=
    excision (range j) D hj.isOpen_range hD hDj A' (fun _ => Iff.rfl) h2
  have e : pairMap ℚ A Dᶜ j h = pairMap ℚ A A' ⟨κ, κ.continuous⟩ h1 ≫
      pairMap ℚ A' Dᶜ (Full.HA.Impl.LocalExcision.incl (range j)) h2 := by
    rw [pairMap_comp]
    rfl
  rw [e]
  exact qiso_comp q1 q2

/-! ## Coordinate balls -/

/-- Point homology of Euclidean space in the top degree, including dimension zero. -/
theorem point_rank (n : ℕ) (c : EuclideanSpace ℝ (Fin n)) :
    Nonempty ((singularPair ℚ ({c}ᶜ : Set (EuclideanSpace ℝ (Fin n)))).homology n ≃ₗ[ℚ] ℚ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : c = 0 :=
      @Subsingleton.elim _ ImplicitAtlas.Full.XP.LocalModels.subsingleton_euclidean_zero _ _
    subst this
    obtain ⟨i⟩ := ImplicitAtlas.Full.XP.LocalModels.zero_dim_iso ℚ
    exact ⟨i.toLinearEquiv⟩
  · haveI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨i⟩ := (((ImplicitAtlas.Full.XP.local_models_proved ℚ n).1 c)).1
    exact ⟨i.toLinearEquiv⟩

theorem ball_data {M : Type} [TopologicalSpace M] [T2Space M] {n : ℕ}
    (e : PartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hr : closedBall c r ⊆ e.target) (C : Set M) (hC : C = e.symm '' closedBall c r)
    (m : M) (hm : m ∈ C) :
    (∀ h : MapsTo (ContinuousMap.id M) Cᶜ {m}ᶜ,
      QIso (pairMap ℚ Cᶜ {m}ᶜ (ContinuousMap.id M) h)) ∧
    Nonempty ((singularPair ℚ ({m}ᶜ : Set M)).homology n ≃ₗ[ℚ] ℚ) := by
  have hCc : IsClosed C := by
    rw [hC]
    exact ((isCompact_closedBall c r).image_of_continuousOn
      (e.continuousOn_symm.mono hr)).isClosed
  rw [hC] at hm
  obtain ⟨b, hb, rfl⟩ := hm
  let T := e.target
  let j : C(T, M) := ⟨fun t => e.symm t.1, e.continuousOn_symm.restrict⟩
  have hj : Topology.IsOpenEmbedding j := by
    have : Topology.IsOpenEmbedding
        (fun t : e.target => ((e.toHomeomorphSourceTarget.symm t : e.source) : M)) :=
      e.open_source.isOpenEmbedding_subtypeVal.comp
        e.toHomeomorphSourceTarget.symm.isOpenEmbedding
    exact this
  let i : C(T, EuclideanSpace ℝ (Fin n)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hi : Topology.IsOpenEmbedding i := e.open_target.isOpenEmbedding_subtypeVal
  let t : T := ⟨b, hr hb⟩
  have jt : j t = e.symm b := rfl
  have it : i t = b := rfl
  let A : Set T := {u | u.1 ∉ closedBall c r}
  let A1 : Set T := {t}ᶜ
  have hmemC : ∀ u : T, j u ∈ C ↔ u.1 ∈ closedBall c r := by
    intro u
    rw [hC]
    constructor
    · rintro ⟨v, hv, h⟩
      have : v = u.1 := e.symm.injOn (hr hv) u.2 h
      rwa [← this]
    · intro h
      exact ⟨u.1, h, rfl⟩
  have hCj : C ⊆ range j := by
    rw [hC]
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨⟨v, hr hv⟩, rfl⟩
  have h1 : MapsTo j A Cᶜ := fun u hu h => hu ((hmemC u).1 h)
  have q1 : QIso (pairMap ℚ A Cᶜ j h1) :=
    qiso_emb j hj C hCc hCj (fun u => not_congr (hmemC u).symm) h1
  have h2 : MapsTo i A (closedBall c r)ᶜ := fun u hu => hu
  have q2 : QIso (pairMap ℚ A (closedBall c r)ᶜ i h2) :=
    qiso_emb i hi _ isClosed_ball (fun v hv => ⟨⟨v, hr hv⟩, rfl⟩) (fun _ => Iff.rfl) h2
  have h3 : MapsTo j A1 {e.symm b}ᶜ := fun u hu h =>
    hu (hj.injective (show j u = j t from h.trans jt.symm))
  have q3 : QIso (pairMap ℚ A1 {e.symm b}ᶜ j h3) :=
    qiso_emb j hj {e.symm b} ((@T2Space.t1Space M _ ‹T2Space M›).t1 _)
      (singleton_subset_iff.2 ⟨t, rfl⟩)
      (fun u => not_congr (show u = t ↔ j u = e.symm b from
        jt ▸ (hj.injective.eq_iff (a := u) (b := t)).symm)) h3
  have h4 : MapsTo i A1 {b}ᶜ := fun u hu h =>
    hu (hi.injective (show i u = i t from h.trans it.symm))
  have q4 : QIso (pairMap ℚ A1 {b}ᶜ i h4) :=
    qiso_emb i hi {b} (by rw [← Metric.closedBall_zero]; exact Metric.isClosed_ball)
      (singleton_subset_iff.2 ⟨t, rfl⟩)
      (fun u => not_congr (show u = t ↔ i u = b from
        it ▸ (hi.injective.eq_iff (a := u) (b := t)).symm)) h4
  have hw : MapsTo (ContinuousMap.id T) A A1 := fun u hu h => by
    have h' : u = t := h
    subst h'
    exact hu hb
  have hv : MapsTo (ContinuousMap.id (EuclideanSpace ℝ (Fin n))) (closedBall c r)ᶜ {b}ᶜ := by
    intro v hv h
    have h' : v = b := h
    subst h'
    exact hv hb
  have qv : QIso (pairMap ℚ (closedBall c r)ᶜ {b}ᶜ (ContinuousMap.id _) hv) := fun k =>
    PairVanish.proved.1 ℚ n (closedBall c r) (isCompact_closedBall _ _) (convex_closedBall _ _)
      b hb k
  have sq1 : pairMap ℚ A A1 (ContinuousMap.id T) hw ≫ pairMap ℚ A1 {b}ᶜ i h4 =
      pairMap ℚ A (closedBall c r)ᶜ i h2 ≫
        pairMap ℚ (closedBall c r)ᶜ {b}ᶜ (ContinuousMap.id _) hv := by
    rw [pairMap_comp, pairMap_comp]
    rfl
  have qw : QIso (pairMap ℚ A A1 (ContinuousMap.id T) hw) :=
    qiso_right q4 (by rw [sq1]; exact qiso_comp q2 qv)
  refine ⟨fun hu => ?_, ?_⟩
  · have sq2 : pairMap ℚ A Cᶜ j h1 ≫ pairMap ℚ Cᶜ {e.symm b}ᶜ (ContinuousMap.id M) hu =
        pairMap ℚ A A1 (ContinuousMap.id T) hw ≫ pairMap ℚ A1 {e.symm b}ᶜ j h3 := by
      rw [pairMap_comp, pairMap_comp]
      rfl
    exact qiso_left q1 (by rw [sq2]; exact qiso_comp qw q3)
  · obtain ⟨t0⟩ := point_rank n b
    exact ⟨(LinearEquiv.ofBijective (HomologicalComplex.homologyMap
        (pairMap ℚ A1 {e.symm b}ᶜ j h3) n).hom (q3 n)).symm ≪≫ₗ
      LinearEquiv.ofBijective (HomologicalComplex.homologyMap
        (pairMap ℚ A1 {b}ᶜ i h4) n).hom (q4 n) ≪≫ₗ t0⟩

/-! ## The orientation line from one chart -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem side (F : KPresheaf X) (hF : F.isPure) (x : X) (U₀ : Set X) (hU₀ : IsOpen U₀)
    (hx : x ∈ U₀) (M : Type) [TopologicalSpace M] [T2Space M] (m : ℤ) (n : ℕ) (hm : m = n)
    (p : U₀ → M) (hp : Continuous p)
    (S : KSet X → Set M) (hS : ∀ K L : KSet X, L.1 ⊆ K.1 → S K ⊆ S L)
    (hsupp : ∀ (K : KSet X), K.1 ⊆ U₀ → ∀ z, z ∉ S K → ∃ y : U₀, y.1 ∈ K.1 ∧ z = p y)
    (hpt : ∀ y : U₀, S (pt y.1) = {p y}ᶜ)
    (e : PartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (he : p ⟨x, hx⟩ ∈ e.source)
    (ι : ∀ K, (chainRegrade m).obj (relativeChains (S K)) ⟶ F.obj K)
    (hι : ∀ (K L : KSet X) (h : L.1 ⊆ K.1), ι K ≫ F.res K L h =
      (chainRegrade m).map (relativeMap (S K) (S L) (ContinuousMap.id M)
        (fun _ hz => hS K L h hz)) ≫ ι L)
    (hιpt : ∀ y : U₀, Function.Bijective (HomologicalComplex.homologyMap (ι (pt y.1)) 0)) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ e : ∀ (K : KSet X), K.val ⊆ V → (F.obj K).homology 0 ≃ₗ[ℚ] LocallyConstant ↥K.val ℚ,
        ∀ (K L : KSet X) (h : L.val ⊆ K.val) (g : K.val ⊆ V)
          (z : (F.obj K).homology 0) (y : ↥L.val),
          e L (h.trans g) (HomologicalComplex.homologyMap (F.res K L h) 0 z) y =
            e K g z ⟨y.val, h y.property⟩ := by
  subst hm
  obtain ⟨c, hc⟩ : ∃ c, c = e (p ⟨x, hx⟩) := ⟨_, rfl⟩
  have hct : c ∈ e.target := hc ▸ e.map_source he
  obtain ⟨r0, hr0, hb⟩ := Metric.isOpen_iff.1 e.open_target c hct
  have hr2 : (0 : ℝ) < r0 / 2 := half_pos hr0
  have hr : closedBall c (r0 / 2) ⊆ e.target :=
    (closedBall_subset_ball (half_lt_self hr0)).trans hb
  obtain ⟨C, hC⟩ : ∃ C : Set M, C = e.symm '' closedBall c (r0 / 2) := ⟨_, rfl⟩
  have key := fun z hz => ball_data e c (r0 / 2) hr C hC z hz
  let V : Set M := e.source ∩ e ⁻¹' ball c (r0 / 2)
  have hV : IsOpen V := e.isOpen_inter_preimage isOpen_ball
  have hVC : V ⊆ C := fun z hz => by
    rw [hC]
    exact ⟨e z, ball_subset_closedBall hz.2, e.left_inv hz.1⟩
  let U : Set X := Subtype.val '' (p ⁻¹' V)
  have hU : IsOpen U := hU₀.isOpenMap_subtype_val _ (hV.preimage hp)
  have hxU : x ∈ U := by
    refine ⟨⟨x, hx⟩, ⟨he, ?_⟩, rfl⟩
    show e (p ⟨x, hx⟩) ∈ ball c (r0 / 2)
    rw [← hc]
    exact mem_ball_self hr2
  have hUU : U ⊆ U₀ := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hcs : ∀ K : KSet X, K.1 ⊆ U → MapsTo (ContinuousMap.id M) Cᶜ (S K) := by
    intro K g z hz
    by_contra hz'
    obtain ⟨y, hy, hzy⟩ := hsupp K (g.trans hUU) z hz'
    obtain ⟨y', hy', e'⟩ := g hy
    have : y' = y := Subtype.ext e'
    subst this
    exact hz (hzy ▸ hVC hy')
  let f : ∀ K : KSet X, K.1 ⊆ U → ((chainRegrade (n : ℤ)).obj (relativeChains Cᶜ) ⟶ F.obj K) :=
    fun K g => (chainRegrade (n : ℤ)).map
      (relativeMap Cᶜ (S K) (ContinuousMap.id M) (hcs K g)) ≫ ι K
  have hf : ∀ (K L : KSet X) (h : L.1 ⊆ K.1) (g : K.1 ⊆ U),
      f K g ≫ F.res K L h = f L (h.trans g) := by
    intro K L h g
    have comp : relativeMap Cᶜ (S K) (ContinuousMap.id M) (hcs K g) ≫
        relativeMap (S K) (S L) (ContinuousMap.id M) (fun _ hz => hS K L h hz) =
        relativeMap Cᶜ (S L) (ContinuousMap.id M) (hcs L (h.trans g)) := by
      rw [relativeMap_eq, relativeMap_eq, relativeMap_eq]
      exact (pairMap_comp ℚ _ _ _ _ _ _ _).trans rfl
    show ((chainRegrade (n : ℤ)).map _ ≫ ι K) ≫ F.res K L h =
      (chainRegrade (n : ℤ)).map _ ≫ ι L
    rw [Category.assoc, hι K L h, ← Category.assoc, ← Functor.map_comp, comp]
  have hpt' : ∀ (y : X) (hy : y ∈ U), Function.Bijective
      (HomologicalComplex.homologyMap (f (pt y) (singleton_subset_iff.2 hy)) 0) := by
    intro y hy
    have hy0 : y ∈ U₀ := hUU hy
    have hpC : p ⟨y, hy0⟩ ∈ C := by
      obtain ⟨y', hy', e'⟩ := hy
      have : y' = ⟨y, hy0⟩ := Subtype.ext e'
      subst this
      exact hVC hy'
    have h1 : Function.Bijective (HomologicalComplex.homologyMap
        ((chainRegrade (n : ℤ)).map (relativeMap Cᶜ (S (pt y)) (ContinuousMap.id M)
          (hcs (pt y) (singleton_subset_iff.2 hy)))) 0) := by
      refine regrade_map_bijective _ _ 0 fun k hk => ?_
      have : k = n := by omega
      subst this
      have hq := (key _ hpC).1 (fun z hz h => hz (by
        have h' : z = p ⟨y, hy0⟩ := h
        rw [h']
        exact hpC))
      rw [relativeMap_eq]
      exact qiso_sets rfl (hpt ⟨y, hy0⟩) (ContinuousMap.id M) _ _ hq k
    show Function.Bijective (HomologicalComplex.homologyMap
      ((chainRegrade (n : ℤ)).map _ ≫ ι (pt y)) 0)
    rw [HomologicalComplex.homologyMap_comp]
    exact (hιpt ⟨y, hy0⟩).comp h1
  have hp0 : p ⟨x, hx⟩ ∈ C := by
    rw [hC]
    exact ⟨c, mem_closedBall_self hr2.le, by rw [hc]; exact e.left_inv he⟩
  obtain ⟨hq, ⟨t0⟩⟩ := key _ hp0
  have hsub : MapsTo (ContinuousMap.id M) Cᶜ {p ⟨x, hx⟩}ᶜ := fun z hz h => hz (by
    have h' : z = p ⟨x, hx⟩ := h
    rw [h']
    exact hp0)
  have h0 : (chainIndex (n : ℤ)).f n = 0 := by
    change (n : ℤ) - (n : ℤ) = 0
    omega
  have t : ((chainRegrade (n : ℤ)).obj (relativeChains Cᶜ)).homology 0 ≃ₗ[ℚ] ℚ :=
    ((singularPair ℚ Cᶜ).extendHomologyIso (chainIndex (n : ℤ)) h0).toLinearEquiv ≪≫ₗ
      LinearEquiv.ofBijective (HomologicalComplex.homologyMap
        (pairMap ℚ Cᶜ {p ⟨x, hx⟩}ᶜ (ContinuousMap.id M) hsub) n).hom (hq hsub n) ≪≫ₗ t0
  exact orient F hF x U hU hxU _ t f hf hpt'

/-! ## The two charts -/

variable {d : ℤ} (A : Atlas X Bool d)

theorem cover (h : Proto A) (x : X) :
    A.base x ∈ A.charts.footprint ∅ {false} ∨ A.base x ∈ A.charts.footprint ∅ {true} := by
  obtain ⟨I, y, hy, hF⟩ := A.valid.2.2.2 (A.base x)
  have hI : A.base x ∈ A.charts.footprint ∅ I := foot_mem A I _ y hF
  have hne : I.Nonempty := by
    rcases I.eq_empty_or_nonempty with rfl | hne
    · rw [h.1] at hy
      exact absurd hy (Set.not_mem_empty _)
    · exact hne
  obtain ⟨i, hi⟩ := hne
  have hsub : A.base x ∈ A.charts.footprint ∅ {i} := by
    have e := A.valid.1.2.2.2.2.1 ∅ {i} I (Finset.empty_subset _) (Finset.empty_subset _)
    have hu : ({i} : Finset Bool) ∪ I = I :=
      Finset.union_eq_right.2 (Finset.singleton_subset_iff.2 hi)
    rw [hu] at e
    rw [← e] at hI
    exact hI.1
  cases i
  · exact Or.inl hsub
  · exact Or.inr hsub

theorem open_foot (I : Finset Bool) :
    IsOpen {y : X | A.base y ∈ A.charts.footprint ∅ I} :=
  (A.charts.isOpen_footprint ∅ I (Finset.empty_subset _)).preimage A.base.continuous

theorem cont_footPt (I : Finset Bool) :
    Continuous (fun y : {y : X | A.base y ∈ A.charts.footprint ∅ I} =>
      footPt A I (A.base y.1) y.2) :=
  continuous_subtype_val.comp
    ((A.transitions.psi ∅ I (Finset.empty_subset I)).symm.continuous.comp
      ((A.base.continuous.comp continuous_subtype_val).subtype_mk (fun y => y.2)))

theorem chart_prod (h : Proto A) (i : Bool) (y : A.charts.space {i}) (k : ℕ) :
    ∃ (n : ℕ) (e : PartialHomeomorph (A.charts.space {i}) (EuclideanSpace ℝ (Fin n)))
      (_ : y ∈ e.source), (n : ℤ) = d + (A.charts.dim i : ℤ) := by
  obtain ⟨m, e, hm, he⟩ := PairSheaf.chart A h {i} (Finset.singleton_nonempty _) y
  have hfin : Module.finrank ℝ (VFC.Rn m × Obs A.charts.dim ({i} \ {i})) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) := by
    rw [Module.finrank_prod, PairSheaf.finrank_obs_self, finrank_euclideanSpace_fin, add_zero]
  haveI : T2Space (VFC.Rn m × Obs A.charts.dim ({i} \ {i})) := t2m _
  haveI : T2Space (EuclideanSpace ℝ (Fin m)) := t2m _
  let L := ContinuousLinearEquiv.ofFinrankEq hfin
  refine ⟨m, e.trans L.toHomeomorph.toPartialHomeomorph, ?_, ?_⟩
  · simp [he]
  · rw [Finset.sum_singleton] at hm
    exact hm

/-- The orientation line on the footprint of the chart `false`. -/
theorem line_left (h : Proto A) (hF : (pairModel A h).isPure) (x : X)
    (hx : A.base x ∈ A.charts.footprint ∅ {false}) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ e : ∀ (K : KSet X), K.val ⊆ V →
          ((pairModel A h).obj K).homology 0 ≃ₗ[ℚ] LocallyConstant ↥K.val ℚ,
        ∀ (K L : KSet X) (hL : L.val ⊆ K.val) (g : K.val ⊆ V)
          (z : ((pairModel A h).obj K).homology 0) (y : ↥L.val),
          e L (hL.trans g) (HomologicalComplex.homologyMap ((pairModel A h).res K L hL) 0 z) y =
            e K g z ⟨y.val, hL y.property⟩ := by
  obtain ⟨n1, e1, he1, hn1⟩ := chart_prod A h false (footPt A {false} (A.base x) hx) 0
  obtain ⟨n2, hn2⟩ : ∃ n2, n2 = A.charts.dim true := ⟨_, rfl⟩
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n1) × VFC.Rn (A.charts.dim true)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (n1 + A.charts.dim true))) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  haveI : T2Space (A.charts.space {false}) := A.charts.haus _
  haveI : T2Space (VFC.Rn (A.charts.dim true)) := t2m _
  haveI : T2Space (A.charts.space {false} × VFC.Rn (A.charts.dim true)) := Prod.t2Space
  haveI : T2Space (EuclideanSpace ℝ (Fin n1) × VFC.Rn (A.charts.dim true)) := t2m _
  haveI : T2Space (EuclideanSpace ℝ (Fin (n1 + A.charts.dim true))) := t2m _
  let L := ContinuousLinearEquiv.ofFinrankEq hfin
  let e := (e1.prod (PartialHomeomorph.refl (VFC.Rn (A.charts.dim true)))).trans
    L.toHomeomorph.toPartialHomeomorph
  refine side (pairModel A h) hF x {y : X | A.base y ∈ A.charts.footprint ∅ {false}}
    (open_foot A _) hx (A.charts.space {false} × VFC.Rn (A.charts.dim true)) (pairShift A)
    (n1 + A.charts.dim true) (by unfold pairShift; push_cast; omega)
    (fun y => (footPt A {false} (A.base y.1) y.2, 0))
    ((cont_footPt A _).prod_mk continuous_const) (setLeft A)
    (fun K L hL => setLeft_mono A hL) ?_ ?_ e ?_
    (fun K => (chainRegrade (pairShift A)).map
      (biprod.inl : relativeChains (setLeft A K) ⟶ tgtK A K) ≫
        CochainComplex.mappingCone.inr (arrowReg A K)) ?_ ?_
  · intro K hK z hz
    have hz' : ¬ (pairP A z ≠ 0 ∨ ¬ over A {false} K z.1) := hz
    rw [not_or, not_not, not_not] at hz'
    obtain ⟨h0, x', hx', hf⟩ := hz'
    have hm := foot_mem A {false} _ _ hf
    refine ⟨⟨x', hm⟩, hx', Prod.ext ?_ (by have e := congrArg Prod.snd h0; exact e)⟩
    exact (foot_iff A {false} _ hm _).1 hf
  · rintro ⟨y, hy⟩
    have e1' : (setLeft A (pt y))ᶜ = {(footPt A {false} (A.base y) hy, 0)} := by
      rw [show pt y = ⟨{y}, isCompact_singleton⟩ from rfl, compl_left A y]
      ext z
      constructor
      · rintro ⟨-, h2, hf⟩
        exact Prod.ext ((foot_iff A {false} _ hy _).1 hf) h2
      · rintro rfl
        exact ⟨footPt_zero A {false} _ hy ⟨false, Finset.mem_singleton_self _⟩, rfl,
          (foot_iff A {false} _ hy _).2 rfl⟩
    rw [← e1', compl_compl]
  · show (footPt A {false} (A.base x) hx, (0 : VFC.Rn (A.charts.dim true))) ∈ e.source
    simp [e, he1]
  · intro K L' hL
    show ((chainRegrade (pairShift A)).map _ ≫ CochainComplex.mappingCone.inr (arrowReg A K)) ≫
      resMap A hL = _
    have nat : (biprod.inl : relativeChains (setLeft A K) ⟶ tgtK A K) ≫ tgtRes A hL =
        relativeMap (setLeft A K) (setLeft A L') (ContinuousMap.id _)
          (fun _ hz => setLeft_mono A hL hz) ≫ biprod.inl := by
      unfold tgtRes
      rw [biprod.inl_map]
    have nat' := congrArg (chainRegrade (pairShift A)).map nat
    rw [Functor.map_comp, Functor.map_comp] at nat'
    have cone : CochainComplex.mappingCone.inr (arrowReg A K) ≫ resMap A hL =
        bReg A hL ≫ CochainComplex.mappingCone.inr (arrowReg A L') := by
      refine HomologicalComplex.hom_ext _ _ fun q => ?_
      exact inr_f_coneMap _ _ _ _ _ q
    rw [Category.assoc, cone, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ CochainComplex.mappingCone.inr (arrowReg A L')) nat'
  · rintro ⟨y, hy⟩
    exact (PairStalks.proved A h y).2.1 hy

/-- The orientation line on the footprint of the chart `true`. -/
theorem line_right (h : Proto A) (hF : (pairModel A h).isPure) (x : X)
    (hx : A.base x ∈ A.charts.footprint ∅ {true}) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∃ e : ∀ (K : KSet X), K.val ⊆ V →
          ((pairModel A h).obj K).homology 0 ≃ₗ[ℚ] LocallyConstant ↥K.val ℚ,
        ∀ (K L : KSet X) (hL : L.val ⊆ K.val) (g : K.val ⊆ V)
          (z : ((pairModel A h).obj K).homology 0) (y : ↥L.val),
          e L (hL.trans g) (HomologicalComplex.homologyMap ((pairModel A h).res K L hL) 0 z) y =
            e K g z ⟨y.val, hL y.property⟩ := by
  obtain ⟨n1, e1, he1, hn1⟩ := chart_prod A h true (footPt A {true} (A.base x) hx) 0
  have hfin : Module.finrank ℝ (VFC.Rn (A.charts.dim false) × EuclideanSpace ℝ (Fin n1)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin (A.charts.dim false + n1))) := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
  haveI : T2Space (A.charts.space {true}) := A.charts.haus _
  haveI : T2Space (VFC.Rn (A.charts.dim false)) := t2m _
  haveI : T2Space (VFC.Rn (A.charts.dim false) × A.charts.space {true}) := Prod.t2Space
  haveI : T2Space (VFC.Rn (A.charts.dim false) × EuclideanSpace ℝ (Fin n1)) := t2m _
  haveI : T2Space (EuclideanSpace ℝ (Fin (A.charts.dim false + n1))) := t2m _
  let L := ContinuousLinearEquiv.ofFinrankEq hfin
  let e := ((PartialHomeomorph.refl (VFC.Rn (A.charts.dim false))).prod e1).trans
    L.toHomeomorph.toPartialHomeomorph
  refine side (pairModel A h) hF x {y : X | A.base y ∈ A.charts.footprint ∅ {true}}
    (open_foot A _) hx (VFC.Rn (A.charts.dim false) × A.charts.space {true}) (pairShift A)
    (A.charts.dim false + n1) (by unfold pairShift; push_cast; omega)
    (fun y => (0, footPt A {true} (A.base y.1) y.2))
    (continuous_const.prod_mk (cont_footPt A _)) (setRight A)
    (fun K L hL => setRight_mono A hL) ?_ ?_ e ?_
    (fun K => (chainRegrade (pairShift A)).map
      ((biprod.inr : relativeChains (setRight A K) ⟶
          biprod (relativeChains (setMid A K)) (relativeChains (setRight A K))) ≫
        (biprod.inr : biprod (relativeChains (setMid A K)) (relativeChains (setRight A K)) ⟶
          tgtK A K)) ≫
        CochainComplex.mappingCone.inr (arrowReg A K)) ?_ ?_
  · intro K hK z hz
    have hz' : ¬ (pairQ A z ≠ 0 ∨ ¬ over A {true} K z.2) := hz
    rw [not_or, not_not, not_not] at hz'
    obtain ⟨h0, x', hx', hf⟩ := hz'
    have hm := foot_mem A {true} _ _ hf
    refine ⟨⟨x', hm⟩, hx', Prod.ext (by have e := congrArg Prod.fst h0; exact e) ?_⟩
    exact (foot_iff A {true} _ hm _).1 hf
  · rintro ⟨y, hy⟩
    have e1' : (setRight A (pt y))ᶜ = {(0, footPt A {true} (A.base y) hy)} := by
      rw [show pt y = ⟨{y}, isCompact_singleton⟩ from rfl, compl_right A y]
      ext z
      constructor
      · rintro ⟨h1, -, hf⟩
        exact Prod.ext h1 ((foot_iff A {true} _ hy _).1 hf)
      · rintro rfl
        exact ⟨rfl, footPt_zero A {true} _ hy ⟨true, Finset.mem_singleton_self _⟩,
          (foot_iff A {true} _ hy _).2 rfl⟩
    rw [← e1', compl_compl]
  · show ((0 : VFC.Rn (A.charts.dim false)), footPt A {true} (A.base x) hx) ∈ e.source
    simp [e, he1]
  · intro K L' hL
    show ((chainRegrade (pairShift A)).map _ ≫ CochainComplex.mappingCone.inr (arrowReg A K)) ≫
      resMap A hL = _
    have nat : ((biprod.inr : relativeChains (setRight A K) ⟶
            biprod (relativeChains (setMid A K)) (relativeChains (setRight A K))) ≫
          (biprod.inr : biprod (relativeChains (setMid A K)) (relativeChains (setRight A K)) ⟶
            tgtK A K)) ≫ tgtRes A hL =
        relativeMap (setRight A K) (setRight A L') (ContinuousMap.id _)
          (fun _ hz => setRight_mono A hL hz) ≫
          (biprod.inr : relativeChains (setRight A L') ⟶
              biprod (relativeChains (setMid A L')) (relativeChains (setRight A L'))) ≫
            (biprod.inr : biprod (relativeChains (setMid A L'))
              (relativeChains (setRight A L')) ⟶ tgtK A L') := by
      unfold tgtRes
      rw [Category.assoc, biprod.inr_map, ← Category.assoc, biprod.inr_map, Category.assoc]
    have nat' := congrArg (chainRegrade (pairShift A)).map nat
    rw [Functor.map_comp, Functor.map_comp _ (relativeMap _ _ _ _)] at nat'
    have cone : CochainComplex.mappingCone.inr (arrowReg A K) ≫ resMap A hL =
        bReg A hL ≫ CochainComplex.mappingCone.inr (arrowReg A L') := by
      refine HomologicalComplex.hom_ext _ _ fun q => ?_
      exact inr_f_coneMap _ _ _ _ _ q
    rw [Category.assoc, cone, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ CochainComplex.mappingCone.inr (arrowReg A L')) nat'
  · rintro ⟨y, hy⟩
    exact (PairStalks.proved A h y).2.2 hy

/-- Pardon §2.3.4–5. -/
theorem proved : ImplicitAtlas.PhaseOne.TwoChartTheorem := by
  intro X _ _ _ d A h
  obtain ⟨h1, h2⟩ := pairModel_spec A h
  have hpure : (pairModel A h).isPure :=
    ⟨(PairSheaf.proved A h).1, fun x i hi => (PairStalks.proved A h x).1 i hi,
      (PairSheaf.proved A h).2⟩
  refine ⟨h1, pairModel A h, pairModelIso A h, h2, hpure, ?_, Cmp.proved (pairModel A h) hpure⟩
  intro x
  rcases cover A h x with hx | hx
  · exact line_left A h hpure x hx
  · exact line_right A h hpure x hx

end ImplicitAtlas.Impl.Full.XP.Completion.TwoChart
end
