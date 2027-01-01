import ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom.Contract
import ImplicitAtlas.Specs.Full.GW.SmoothOrientGeometryLocalStages

/-!
# Geometrically Pinned Contracts for `XT3_GW_EQUIVARIANT_LOCAL_STAGE`

Defines the two decoupled, counterexample-free geometric interfaces:
1. `PinnedBanachFamily`: continuous Banach Fredholm trivialization over a `ThreeMarkChartFamily`
   that explicitly pins `E = Base g n × N₀.U × N₀.E × N₀.E`, `H = N₀.Y`, keeps the `Base g n`
   and `N₀.E` slots constant, and ties `P_U z : (N z).U ≃L[ℝ] N₀.U` pointwise to a continuous
   parallel-transport family `T_map z c₀ : V →L[ℝ] V` (eliminating `LocalBanachFamily`'s
   discontinuous `P z` counterexample).
2. `PinnedExactFamily` + `PinnedExactCompatible`: geometrically pinned complex/real exact
   sequences `(H0, H1, ι, ψ, q_map, r_base, π, θ)` with explicit `C⁰` readout continuity along
   `(tanReadout, coeffReadout)` and both same-point and `γ`-transport compatibility.
3. `actThreeMarkChartFamily`: constructive `γ`-transport of `ThreeMarkChartFamily e x`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Full.EL
open ImplicitAtlas.Impl.Full.GW.AtlasOrientGeom
open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.GaugeSign

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.EquivariantLocalStageSplit

section ActThreeMark

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]

/-- Constructive `γ`-transport of `ThreeMarkChartFamily e x` to
`e_γ := T.symm.toPartialHomeomorph.trans e` at `T x`, keeping `(Q, O_Q, a_Q, U_Q, W_T, π_N)`
unchanged while shifting representatives by `StableThickened.act γ` and `κ_Q` by `actCoeff γ`. -/
def actThreeMarkChartFamily
    {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x)
    (γ : ThickenedMap.Gamma α)
    (T : ↥(locus J β α) ≃ₜ ↥(locus J β α))
    (hT : ∀ y, (T y).val = γ • y.val) :
    ThreeMarkChartFamily (T.symm.toPartialHomeomorph.trans e) (T x) :=
  let eγ : ChartOf J β α m := T.symm.toPartialHomeomorph.trans e
  have hpt : e x = eγ (T x) := by
    change e x = e (T.symm (T x))
    rw [T.symm_apply_apply]
  have hU_eq : T '' tf.U = T.symm ⁻¹' tf.U := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      simpa using hu
    · intro hy
      exact ⟨T.symm y, hy, T.apply_symm_apply y⟩
  { U := T '' tf.U
    U_nhds := by
      rw [hU_eq]
      exact T.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using tf.U_nhds)
    U_path := tf.U_path.image T.continuous
    U_sub := by
      rintro _ ⟨y, hy, rfl⟩
      refine ⟨Set.mem_univ _, ?_⟩
      change T.symm (T y) ∈ e.source
      rw [T.symm_apply_apply]
      exact tf.U_sub hy
    Q := tf.Q
    hQ := tf.hQ
    O_Q := tf.O_Q
    isOpen_O_Q := tf.isOpen_O_Q
    mem_O_Q := by
      rw [← hpt]
      exact tf.mem_O_Q
    O_Q_sub := fun _ hv => ⟨tf.O_Q_sub hv, Set.mem_univ _⟩
    img_sub_O_Q := by
      rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      apply tf.img_sub_O_Q
      refine ⟨y, hy, ?_⟩
      change e y = e (T.symm (T y))
      rw [T.symm_apply_apply]
    a_Q := tf.a_Q
    κ_Q := fun v => ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ (tf.κ_Q v)
    U_Q := tf.U_Q
    contMDiffOn_a_Q := tf.contMDiffOn_a_Q
    contDiffOn_κ_Q := fun φ =>
      tf.contDiffOn_κ_Q
        (φ.comp (ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ).toLinearMap)
    rep_on := by
      intro v hv
      obtain ⟨r, h, hr_class, hr_nodes, hr_param, hr_u⟩ := tf.rep_on v hv
      refine ⟨StableThickened.act γ r, h, ?_, hr_nodes, ?_, hr_u⟩
      · change γ • r.classOf = (T (e.symm v)).val
        rw [hr_class, hT]
      · funext i
        change (α i).obstruction.act (γ i) (r.val.param i) =
          (α i).obstruction.act (γ i) (tf.κ_Q v i)
        rw [hr_param]
    extends_on := tf.extends_on
    r₀ := StableThickened.act γ tf.r₀
    r₀_class := by
      change γ • tf.r₀.classOf = (T x).val
      rw [tf.r₀_class, hT]
    r₀_smooth := tf.r₀_smooth
    iso₀ := hpt ▸ tf.iso₀
    r₀_param := by
      rw [← hpt]
      funext i
      change (α i).obstruction.act (γ i) (tf.r₀.val.param i) =
        (α i).obstruction.act (γ i) (tf.κ_Q (e x) i)
      rw [tf.r₀_param]
    r₀_u := by
      have h_u : ∀ (v : Par m) (hv : e x = v) (c : tf.r₀.val.domain.curve.C),
          tf.r₀.val.u c = tf.U_Q (v, (tf.Q.realise (tf.a_Q v) ((hv ▸ tf.iso₀).hom c)).val) := by
        rintro _ rfl c
        exact tf.r₀_u c
      exact h_u (eγ (T x)) hpt
    W_T := tf.W_T
    isOpen_W_T := tf.isOpen_W_T
    fibre_sub_W_T := tf.fibre_sub_W_T
    π_N := tf.π_N
    contMDiffOn_π_N := tf.contMDiffOn_π_N
    π_N_central := by
      have h_c : ∀ (v : Par m) (hv : e x = v) (c : tf.r₀.val.domain.curve.C),
          tf.r₀.val.domain.curve.ν
            (tf.π_N (tf.Q.realise (tf.a_Q v) ((hv ▸ tf.iso₀).hom c)).val) = c := by
        rintro _ rfl c
        exact tf.π_N_central c
      exact h_c (eγ (T x)) hpt
    π_N_bij := tf.π_N_bij }

end ActThreeMark

section PinnedStructures

variable {g n m : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [TopologicalSpace ↥(locus J β α)]

/-- Projection of a curve point `c : r.val.domain.curve.C` to the central curve `tf.r₀.val.domain.curve.C`
via `tf.π_N` and the fibre isomorphism `h_iso`. -/
def centralProj {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x) (z : ↥(locus J β α))
    {r : StableThickened J β α}
    (h_iso : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := 3) (tf.Q.obj (tf.a_Q (e z))).val))
    (c : r.val.domain.curve.C) : tf.r₀.val.domain.curve.C :=
  tf.r₀.val.domain.curve.ν (tf.π_N (tf.Q.realise (tf.a_Q (e z)) (h_iso.hom c)).val)

/-- A fixed-order regular vertical model at `z ∈ tf.U` tied to `tf.rep_on` and germ-compatible
with the continuous branch of `tf.U_Q` along every continuous curve family `(Q', a', s, h')`
through `r` (ruling out twisting `h_iso` by a curve automorphism on branched covers, constant
maps, or higher-genus hyperelliptic strata). -/
structure PointModel {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x) (z : ↥(locus J β α)) where
  r : StableThickened J β α
  h_iso : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := 3) (tf.Q.obj (tf.a_Q (e z))).val)
  hclass : r.classOf = z.val
  hnodes : r.val.domain.curve.nodes = ∅
  hparam : r.val.param = tf.κ_Q (e z)
  hu : ∀ c, r.val.u c = tf.U_Q (e z, (tf.Q.realise (tf.a_Q (e z)) (h_iso.hom c)).val)
  N : Vertical.Model r.val fixedOrder 2
  b : Vertical.Chart N
  hreg : b.regular
  hbranch : ∀ (r' : ℕ) (Q' : CurvePatch g (n + r')) (a' : ℝ → Q'.B)
      (s : ℝ → StableThickened J β α) (hloc : ∀ t, (s t).classOf ∈ locus J β α)
      (h' : ∀ t, MarkedCurve.Iso (s t).val.domain (dropAux (n := n) (r := r') (Q'.obj (a' t)).val))
      (hs0 : s 0 = r),
      ContinuousAt a' 0 →
      (∀ᶠ t in 𝓝 (0 : ℝ), (⟨(s t).classOf, hloc t⟩ : ↥(locus J β α)) ∈ tf.U) →
      ContinuousAt (fun t => (⟨(s t).classOf, hloc t⟩ : ↥(locus J β α))) 0 →
      (∀ (q : ℝ → Q'.T) (hq : ∀ t, Q'.F.proj (q t) = a' t), ContinuousAt q 0 →
        ContinuousAt (fun t =>
          (s t).val.u ((h' t).hom.symm ((Q'.realise (a' t)).symm ⟨q t, hq t⟩))) 0) →
      (∀ i (q : ℝ → Q'.T) (hq : ∀ t, Q'.F.proj (q t) = a' t), ContinuousAt q 0 →
        ContinuousAt (fun t =>
          (s t).val.φ i ((h' t).hom.symm ((Q'.realise (a' t)).symm ⟨q t, hq t⟩))) 0) →
      ∃ (W : Set ℝ) (h0 : (0 : ℝ) ∈ W), W ∈ 𝓝 (0 : ℝ) ∧
        ∃ h : ∀ t ∈ W, MarkedCurve.Iso (s t).val.domain
            (dropAux (n := n) (r := 3) (tf.Q.obj (tf.a_Q (e ⟨(s t).classOf, hloc t⟩))).val),
          (∀ c : r.val.domain.curve.C,
            (tf.Q.realise (tf.a_Q (e ⟨(s 0).classOf, hloc 0⟩))
              ((h 0 h0).hom (hs0.symm ▸ c))).val =
              (tf.Q.realise (tf.a_Q (e z)) (h_iso.hom c)).val) ∧
          (∀ (q : ℝ → Q'.T) (hq : ∀ t, Q'.F.proj (q t) = a' t), ContinuousAt q 0 →
            ContinuousAt (fun t : ↥W =>
              (tf.Q.realise (tf.a_Q (e ⟨(s t.1).classOf, hloc t.1⟩))
                ((h t.1 t.2).hom ((h' t.1).hom.symm ((Q'.realise (a' t.1)).symm ⟨q t.1, hq t.1⟩)))).val)
              ⟨0, h0⟩) ∧
          (∀ t (ht : t ∈ W), ∀ c,
            (s t).val.u c =
              tf.U_Q (e ⟨(s t).classOf, hloc t⟩,
                (tf.Q.realise (tf.a_Q (e ⟨(s t).classOf, hloc t⟩)) ((h t ht).hom c)).val))

/-- Geometrically pinned continuous Banach Fredholm trivialization over `tf : ThreeMarkChartFamily e x`.
Explicitly fixes `E = Base g n × N₀.U × N₀.E × N₀.E`, `H = N₀.Y`, pins the `Base g n` and `N₀.E`
slots of `P z` to constants, and ties `P_U z hz : (pm z hz).N.U ≃L[ℝ] N₀.U` pointwise to a
continuous parallel-transport family `T_map z c₀ : V →L[ℝ] V` along its own smooth fibre section
`sec z c₀` (never pulling back `W^{6,2}` sections along the merely `C¹` retraction `tf.π_N`). -/
structure PinnedBanachFamily {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x) where
  U : Set ↥(locus J β α)
  isOpen_U : IsOpen U
  mem_U : x ∈ U
  U_sub : U ⊆ tf.U
  N₀ : Vertical.Model tf.r₀.val fixedOrder 2
  b₀ : Vertical.Chart N₀
  b₀_reg : b₀.regular
  I : ContinuousComplexStruct (Base g n × N₀.U × N₀.E × N₀.E)
  K : ContinuousComplexStruct N₀.Y
  D_vert : ↥(locus J β α) → ((N₀.U × N₀.E) →L[ℝ] N₀.Y)
  C : ↥(locus J β α) → ((Base g n × N₀.U × N₀.E × N₀.E) →L[ℝ] N₀.Y)
  contD_vert : ContinuousOn D_vert U
  contC : ContinuousOn C U
  hD_vert : ∀ z ∈ U, fredholmCondition (D_vert z)
  onto_vert : ∀ z ∈ U, Function.Surjective (D_vert z)
  hC_fred : ∀ z ∈ U, fredholmCondition (C z)
  linear : ∀ z ∈ U, ∀ w, C z (I.J w) = K.J (C z w)
  compact : ∀ z ∈ U, IsCompactOperator (C z -
    (D_vert z).comp
      ((ContinuousLinearMap.fst ℝ N₀.U (N₀.E × N₀.E)).prod
        ((ContinuousLinearMap.fst ℝ N₀.E N₀.E).comp
          (ContinuousLinearMap.snd ℝ N₀.U (N₀.E × N₀.E))) |>.comp
        (ContinuousLinearMap.snd ℝ (Base g n) (N₀.U × N₀.E × N₀.E))))
  hC : ∀ z ∈ U, ∀ w,
    (2 : ℝ) • C z w = D_vert z (w.2.1, w.2.2.1) - K.J (D_vert z ((I.J w).2.1, (I.J w).2.2.1))
  pm : ∀ z ∈ U, PointModel tf z
  P_U : ∀ z (hz : z ∈ U), (pm z hz).N.U ≃L[ℝ] N₀.U
  R : ∀ z (hz : z ∈ U), (pm z hz).N.Y ≃L[ℝ] N₀.Y
  hD_at : ∀ z (hz : z ∈ U), ∀ v ev,
    D_vert z (P_U z hz v, ((pm z hz).N.coeff.trans N₀.coeff.symm) ev) =
      R z hz (fderiv ℝ (pm z hz).b.F (pm z hz).b.center (v, ev))
  hJ_at : ∀ z (hz : z ∈ U), ∀ u v ev t, ∃ v' : (pm z hz).N.U,
    I.J (u, P_U z hz v, ((pm z hz).N.coeff.trans N₀.coeff.symm) ev,
          ((pm z hz).N.coeff.trans N₀.coeff.symm) t) =
      (Complex.I • u, P_U z hz v', ((pm z hz).N.coeff.trans N₀.coeff.symm) (-t),
        ((pm z hz).N.coeff.trans N₀.coeff.symm) ev) ∧
    ∀ c, (pm z hz).N.ξ v' c = J.ac.endo ((pm z hz).r.val.u c) ((pm z hz).N.ξ v c)
  hK_at : ∀ z (hz : z ∈ U), ∀ y p w,
    (pm z hz).N.η ((R z hz).symm (K.J (R z hz y))) p w =
      J.ac.endo ((pm z hz).r.val.u ((pm z hz).r.val.domain.curve.ν p)) ((pm z hz).N.η y p w)
  eval_cont : ∀ c₀ : tf.r₀.val.domain.curve.C, Continuous (fun v : N₀.U => (N₀.ξ v c₀ : V))
  sec : ↥(locus J β α) → tf.r₀.val.domain.curve.C → tf.Q.T
  sec_cont : ∀ c₀, ContinuousOn (fun z => sec z c₀) U
  sec_proj : ∀ z ∈ U, ∀ c₀, tf.Q.F.proj (sec z c₀) = tf.a_Q (e z)
  sec_mem_chart : ∀ c₀, ∀ᶠ z in 𝓝 x,
    tf.U_Q (e z, sec z c₀) ∈ (chartAt V (tf.r₀.val.u c₀)).source
  T_map : ↥(locus J β α) → tf.r₀.val.domain.curve.C → (V →L[ℝ] V)
  T_cont : ∀ c₀, ContinuousOn (fun z => T_map z c₀)
    (U ∩ {z | tf.U_Q (e z, sec z c₀) ∈ (chartAt V (tf.r₀.val.u c₀)).source})
  P_U_eval : ∀ z (hz : z ∈ U), ∀ (v : (pm z hz).N.U) (c₀ : tf.r₀.val.domain.curve.C)
      (c : (pm z hz).r.val.domain.curve.C),
    (tf.Q.realise (tf.a_Q (e z)) ((pm z hz).h_iso.hom c)).val = sec z c₀ →
    tf.U_Q (e z, sec z c₀) ∈ (chartAt V (tf.r₀.val.u c₀)).source →
    (N₀.ξ (P_U z hz v) c₀ : V) =
      T_map z c₀ (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V (tf.r₀.val.u c₀))
        ((pm z hz).r.val.u c) ((pm z hz).N.ξ v c))

/-- Neighborhood membership `BF.U ∈ 𝓝 x`. -/
theorem PinnedBanachFamily.U_nhds {e : ChartOf J β α m} {x : ↥(locus J β α)}
    {tf : ThreeMarkChartFamily e x} (BF : PinnedBanachFamily tf) : BF.U ∈ 𝓝 x :=
  BF.isOpen_U.mem_nhds BF.mem_U

/-- Full Banach source space of a `PinnedBanachFamily`. -/
abbrev PinnedBanachFamily.E {e : ChartOf J β α m} {x : ↥(locus J β α)}
    {tf : ThreeMarkChartFamily e x} (BF : PinnedBanachFamily tf) : Type :=
  Base g n × BF.N₀.U × BF.N₀.E × BF.N₀.E

/-- Block-diagonal projection `(u, v, ev, t) ↦ (v, ev)` on `BF.E`. -/
def PinnedBanachFamily.projVert {e : ChartOf J β α m} {x : ↥(locus J β α)}
    {tf : ThreeMarkChartFamily e x} (BF : PinnedBanachFamily tf) :
    BF.E →L[ℝ] (BF.N₀.U × BF.N₀.E) :=
  ((ContinuousLinearMap.fst ℝ BF.N₀.U (BF.N₀.E × BF.N₀.E)).prod
    ((ContinuousLinearMap.fst ℝ BF.N₀.E BF.N₀.E).comp
      (ContinuousLinearMap.snd ℝ BF.N₀.U (BF.N₀.E × BF.N₀.E)))).comp
    (ContinuousLinearMap.snd ℝ (Base g n) (BF.N₀.U × BF.N₀.E × BF.N₀.E))

/-- Full linearized Fredholm operator `D z : BF.E →L[ℝ] BF.N₀.Y`. -/
def PinnedBanachFamily.D {e : ChartOf J β α m} {x : ↥(locus J β α)}
    {tf : ThreeMarkChartFamily e x} (BF : PinnedBanachFamily tf)
    (z : ↥(locus J β α)) : BF.E →L[ℝ] BF.N₀.Y :=
  (BF.D_vert z).comp BF.projVert

/-- Constant-on-`Base`-and-`N₀.E` continuous linear equivalence `P z hz`. -/
def PinnedBanachFamily.P {e : ChartOf J β α m} {x : ↥(locus J β α)}
    {tf : ThreeMarkChartFamily e x} (BF : PinnedBanachFamily tf)
    (z : ↥(locus J β α)) (hz : z ∈ BF.U) :
    (Base g n × (BF.pm z hz).N.U × (BF.pm z hz).N.E × (BF.pm z hz).N.E) ≃L[ℝ] BF.E :=
  let P_E : (BF.pm z hz).N.E ≃L[ℝ] BF.N₀.E :=
    ((BF.pm z hz).N.coeff.trans BF.N₀.coeff.symm).toContinuousLinearEquiv
  (ContinuousLinearEquiv.refl ℝ (Base g n)).prod ((BF.P_U z hz).prod (P_E.prod P_E))

/-- Geometrically pinned complex and real exact-sequence data over `tf : ThreeMarkChartFamily e x`,
completely decoupled from `PinnedBanachFamily` (takes any `PointModel tf z`). -/
structure PinnedExactFamily {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (tf : ThreeMarkChartFamily e x) where
  U : Set ↥(locus J β α)
  isOpen_U : IsOpen U
  mem_U : x ∈ U
  U_sub : U ⊆ tf.U
  H0 : ↥(locus J β α) → Type
  H1 : ↥(locus J β α) → Type
  [addH0 : ∀ z, AddCommGroup (H0 z)]
  [modH0 : ∀ z, Module ℂ (H0 z)]
  [addH1 : ∀ z, AddCommGroup (H1 z)]
  [modH1 : ∀ z, Module ℂ (H1 z)]
  ι : ∀ z, H0 z →ₗ[ℂ] Marks
  hι : ∀ z ∈ U, Function.Injective (ι z)
  ψ : ↥(locus J β α) → (Marks →ₗ[ℂ] Base g n)
  h_exM : ∀ z ∈ U, LinearMap.ker (ψ z) = LinearMap.range (ι z)
  q_map : ∀ z, Base g n →ₗ[ℂ] H1 z
  hq : ∀ z ∈ U, Function.Surjective (q_map z)
  h_exB : ∀ z ∈ U, LinearMap.ker (q_map z) = LinearMap.range (ψ z)
  r_base : ↥(locus J β α) → (Par m →ₗ[ℝ] Base g n)
  cont_r_base : ContinuousOn (fun z => (r_base z).toContinuousLinearMap) U
  cont_ψ : ContinuousOn (fun z => ((ψ z).restrictScalars ℝ).toContinuousLinearMap) U
  surj_M : ∀ z ∈ U, Function.Surjective (fun q : Par m × Marks => r_base z q.1 + ψ z q.2)
  π : ∀ z (pm : PointModel tf z),
    LinearMap.ker (fderiv ℝ pm.b.F pm.b.center).toLinearMap →ₗ[ℝ] Par m
  θ : ∀ z (pm : PointModel tf z),
    LinearMap.ker (fderiv ℝ pm.b.F pm.b.center).toLinearMap →ₗ[ℝ] Marks
  h_rel : ∀ z ∈ U, ∀ (pm : PointModel tf z) w,
    r_base z (π z pm w) + ψ z (θ z pm w) = 0
  h_inj : ∀ z ∈ U, ∀ (pm : PointModel tf z),
    Function.Injective (fun w => (π z pm w, θ z pm w))
  h_range : ∀ z ∈ U, ∀ (pm : PointModel tf z) (u : Par m) (p : Marks),
    r_base z u + ψ z p = 0 → ∃ w, π z pm w = u ∧ θ z pm w = p
  tanReadout : X → ↥(locus J β α) × tf.Q.T → ((Par m × Marks) →L[ℝ] V)
  tanReadout_cont : ∀ (x₀ : X) (z : ↥(locus J β α)) (q : tf.Q.T),
    z ∈ U → tf.Q.F.proj q = tf.a_Q (e z) → tf.U_Q (e z, q) ∈ (chartAt V x₀).source →
    ContinuousWithinAt (tanReadout x₀)
      {p : ↥(locus J β α) × tf.Q.T | p.1 ∈ U ∧ tf.Q.F.proj p.2 = tf.a_Q (e p.1)} (z, q)
  tanReadout_eq : ∀ z ∈ U, ∀ (pm : PointModel tf z) w (c : pm.r.val.domain.curve.C) (x₀ : X),
    pm.r.val.u c ∈ (chartAt V x₀).source →
    mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (chartAt V x₀) (pm.r.val.u c) (pm.N.ξ w.1.1 c) =
      tanReadout x₀ (z, (tf.Q.realise (tf.a_Q (e z)) (pm.h_iso.hom c)).val)
        (π z pm w, θ z pm w)
  coeffReadout : ↥(locus J β α) → (Par m →ₗ[ℝ] Coeff α)
  coeffReadout_cont : ∀ φ : Coeff α →ₗ[ℝ] ℝ, ∀ u : Par m,
    ContinuousOn (fun z => φ (coeffReadout z u)) U
  coeffReadout_eq : ∀ z ∈ U, ∀ (pm : PointModel tf z) w,
    pm.N.coeff w.1.2 = coeffReadout z (π z pm w)

attribute [instance] PinnedExactFamily.addH0 PinnedExactFamily.modH0
  PinnedExactFamily.addH1 PinnedExactFamily.modH1

/-- Neighborhood membership `EX.U ∈ 𝓝 x`. -/
theorem PinnedExactFamily.U_nhds {e : ChartOf J β α m} {x : ↥(locus J β α)}
    {tf : ThreeMarkChartFamily e x} (EX : PinnedExactFamily tf) : EX.U ∈ 𝓝 x :=
  EX.isOpen_U.mem_nhds EX.mem_U

/-- Same-point exact-sequence compatibility between two `PinnedExactFamily` instances. -/
def ExactCompatibleAt
    {e₁ e₂ : ChartOf J β α m} {x₁ x₂ : ↥(locus J β α)}
    {tf₁ : ThreeMarkChartFamily e₁ x₁} {tf₂ : ThreeMarkChartFamily e₂ x₂}
    (ex₂ : PinnedExactFamily tf₂) (ex₁ : PinnedExactFamily tf₁)
    (z : ↥(locus J β α))
    (pm₂ : PointModel tf₂ z) (pm₁ : PointModel tf₁ z)
    (L : Par m ≃ₗ[ℝ] Par m) : Prop :=
  ∃ (e0 : ex₁.H0 z ≃ₗ[ℂ] ex₂.H0 z) (e1 : ex₂.H1 z ≃ₗ[ℂ] ex₁.H1 z)
    (iso : ThickenedMap.Iso pm₂.r.val pm₁.r.val),
    (∀ u : Par m, e1 (ex₂.q_map z (ex₂.r_base z (L u))) = ex₁.q_map z (ex₁.r_base z u)) ∧
    ∀ (w₂ : LinearMap.ker (fderiv ℝ pm₂.b.F pm₂.b.center).toLinearMap)
      (w₁ : LinearMap.ker (fderiv ℝ pm₁.b.F pm₁.b.center).toLinearMap),
      (∀ c, pm₁.N.ξ w₁.1.1 (iso.hom.hom c) = pm₂.N.ξ w₂.1.1 c) →
      pm₁.N.coeff w₁.1.2 = pm₂.N.coeff w₂.1.2 →
      ex₂.π z pm₂ w₂ = L (ex₁.π z pm₁ w₁) ∧
        (ex₁.π z pm₁ w₁ = 0 → ∃ h : ex₁.H0 z,
          ex₂.θ z pm₂ w₂ = ex₂.ι z (e0 h) ∧ ex₁.θ z pm₁ w₁ = ex₁.ι z h)

/-- `γ`-transported exact-sequence compatibility between `ex₂` at `T z` and `actAnchor`-transported
`ex₁` at `z`. -/
def ExactCompatibleActAt
    {e₁ e₂ : ChartOf J β α m} {x₁ x₂ : ↥(locus J β α)}
    {tf₁ : ThreeMarkChartFamily e₁ x₁} {tf₂ : ThreeMarkChartFamily e₂ x₂}
    (ex₂ : PinnedExactFamily tf₂) (ex₁ : PinnedExactFamily tf₁)
    (γ : ThickenedMap.Gamma α)
    (T : ↥(locus J β α) ≃ₜ ↥(locus J β α))
    (z : ↥(locus J β α))
    (pm₂ : PointModel tf₂ (T z)) (pm₁ : PointModel tf₁ z)
    (L' : Par m ≃ₗ[ℝ] Par m) : Prop :=
  ∃ (e0 : ex₁.H0 z ≃ₗ[ℂ] ex₂.H0 (T z)) (e1 : ex₂.H1 (T z) ≃ₗ[ℂ] ex₁.H1 z)
    (iso : ThickenedMap.Iso pm₂.r.val (pm₁.r.val.act γ)),
    (∀ u : Par m, e1 (ex₂.q_map (T z) (ex₂.r_base (T z) (L' u))) = ex₁.q_map z (ex₁.r_base z u)) ∧
    ∀ (w₂ : LinearMap.ker (fderiv ℝ pm₂.b.F pm₂.b.center).toLinearMap)
      (w₁ : LinearMap.ker (fderiv ℝ pm₁.b.F pm₁.b.center).toLinearMap),
      (∀ c, pm₁.N.ξ w₁.1.1 (iso.hom.hom c) = pm₂.N.ξ w₂.1.1 c) →
      ImplicitAtlas.Impl.Full.GW.ChartEquivariance.actCoeff γ (pm₁.N.coeff w₁.1.2) =
        pm₂.N.coeff w₂.1.2 →
      ex₂.π (T z) pm₂ w₂ = L' (ex₁.π z pm₁ w₁) ∧
        (ex₁.π z pm₁ w₁ = 0 → ∃ h : ex₁.H0 z,
          ex₂.θ (T z) pm₂ w₂ = ex₂.ι (T z) (e0 h) ∧ ex₁.θ z pm₁ w₁ = ex₁.ι z h)

end PinnedStructures

/-- Child-1 stage: existence of a `P_z`-continuous `PinnedBanachFamily` on any `ThreeMarkChartFamily`. -/
def PinnedBanachStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
        SmoothAt e x → ∀ tf : ThreeMarkChartFamily e x, Nonempty (PinnedBanachFamily tf)))

/-- Child-2 stage: existence of a geometrically pinned exact-sequence family `ex` on every
`ThreeMarkChartFamily` together with same-point and `γ`-transport compatibility for `ex`. -/
def PinnedExactStage : Prop :=
  Statement (fun data β D =>
    AtRegular data β D (fun A m τR => letI := τR
      (∀ (e f : ChartOf _ β (FinFam data A) m) z, SmoothAt e z → SmoothAt f z →
        TransitionPoint e f z) →
      ∃ ex : ∀ (e : ChartOf _ β (FinFam data A) m) (x : ↥(locus _ β (FinFam data A))),
          SmoothAt e x → ∀ tf : ThreeMarkChartFamily e x, PinnedExactFamily tf,
        (∀ (e₁ e₂ : ChartOf _ β (FinFam data A) m)
            (x₁ x₂ : ↥(locus _ β (FinFam data A)))
            (hx₁ : SmoothAt e₁ x₁) (hx₂ : SmoothAt e₂ x₂)
            (tf₁ : ThreeMarkChartFamily e₁ x₁) (tf₂ : ThreeMarkChartFamily e₂ x₂)
            (z : ↥(locus _ β (FinFam data A))) (L : Par m ≃ₗ[ℝ] Par m)
            (pm₁ : PointModel tf₁ z) (pm₂ : PointModel tf₂ z),
            z ∈ (ex e₁ x₁ hx₁ tf₁).U → z ∈ (ex e₂ x₂ hx₂ tf₂).U →
            SmoothAt e₁ z → SmoothAt e₂ z → Between e₁ e₂ z L →
            ExactCompatibleAt (ex e₂ x₂ hx₂ tf₂) (ex e₁ x₁ hx₁ tf₁) z pm₂ pm₁ L) ∧
        (∀ (e₁ e₂ : ChartOf _ β (FinFam data A) m)
            (x₁ x₂ : ↥(locus _ β (FinFam data A)))
            (hx₁ : SmoothAt e₁ x₁) (hx₂ : SmoothAt e₂ x₂)
            (tf₁ : ThreeMarkChartFamily e₁ x₁) (tf₂ : ThreeMarkChartFamily e₂ x₂)
            (γ : ThickenedMap.Gamma (FinFam data A))
            (T : ↥(locus _ β (FinFam data A)) ≃ₜ ↥(locus _ β (FinFam data A)))
            (_ : ∀ y, (T y).val = γ • y.val)
            (z : ↥(locus _ β (FinFam data A))) (L' : Par m ≃ₗ[ℝ] Par m)
            (pm₁ : PointModel tf₁ z) (pm₂ : PointModel tf₂ (T z)),
            z ∈ (ex e₁ x₁ hx₁ tf₁).U → T z ∈ (ex e₂ x₂ hx₂ tf₂).U →
            SmoothAt e₁ z → SmoothAt (T.symm.toPartialHomeomorph.trans e₁) (T z) →
            SmoothAt e₂ (T z) →
            Between (T.symm.toPartialHomeomorph.trans e₁) e₂ (T z) L' →
            ExactCompatibleActAt (ex e₂ x₂ hx₂ tf₂) (ex e₁ x₁ hx₁ tf₁) γ T z pm₂ pm₁ L')))

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.EquivariantLocalStageSplit
end
