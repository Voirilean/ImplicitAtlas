import ImplicitAtlas.Specs.Full.WT.RepresentedPush

/-!
# WT03 · Pardon Lemma 9.3.2 & §§5.2, 9.3: Parameterized Implicit Atlas and Full GW Acceptance

Pardon, *Implicit atlases and virtual fundamental cycles* (arXiv:1309.2370v6),
§§5.2 (pp. 41–43, Lemmas 5.2.1–5.2.5, Remark 5.2.7), §9.2–9.3 (pp. 94–100, Def. 9.3.1,
Lemma 9.3.2, footnote 33), and Appendix B.1, B.13 (pp. 137–139, 163–164).

This module constructs the concrete geometric objects over a path of `ω`-tame almost complex
structures and states the closed Gromov–Witten acceptance proposition `GWFull` (while also
retaining the full §9 atlas acceptance obligations in `SectionNineStatement`):

* `Interval`, `lo`, `hi`: the parameter interval `[0, 1] ⊆ ℝ` and its endpoints `t = 0`, `t = 1`.
* `IsClass P J c`: existence of compact Hausdorff Gromov topology instances on `maps P J` under
  which `c : Output P` is represented via both pushforward equations (`represented P J c`).
* `smoothPath X γ`: joint `C^∞` smoothness on `[0, 1] × TX` (up to both endpoints) of a path of
  `ω`-tame almost complex structures `γ : Interval → Tame X` (converting to `GW.TamePath`, with
  zero cobordism or homology assumptions).
* `FamilyMapSpace`, `familyForgottenBall`, `familyGromovBasis`, `familyGromovTopology`,
  `FamilyGromovTests`, `PresentsFamilyGromov`, `FamilyTautologicalStatement`, `HasFamilyGromov`,
  `family`, `familyTime`, `familyStEval`, `familyFiberFun`:
  the parameterized stable map moduli space `M̄^β_{g,n}(X, {J_t}_{t ∈ [0,1]})`, its actual
  parameterized Gromov topology (Def. 9.1.3 & Lemma 9.3.2), the extended stabilization-evaluation
  map to `M̄_{g,n} × Xⁿ`, and the fiber inclusions at `t ∈ [0, 1]` (in particular `lo` and `hi`).
* `IsSmoothFamilyPerturbation`, `FamilyThickeningDatum`, `MatchesFamilyThickeningDatum`,
  `familyLabels`, `familyLabelEmb`, `FamilyGWSpace`, `FamilyChartLaws`, `FamilyFootLaws`,
  `FamilyAtlasLaws`, `familyGWCharts`, `familyGWFootprints`, `familyGWAtlas`,
  `MatchesFamilyGWData`, `EndpointBoundaryMatchesGW`,
  `familyRealization`:
  parameterized Gromov–Witten thickening data over `[0, 1] × M_α` (smoothly `t`-dependent `(0, 1)`
  perturbations supported uniformly away from nodes and marks), the small index set `familyLabels`,
  chart-by-chart equivariant realization of `A : GA.Atlas (family P γ) (familyLabels P γ) (d + 1)`
  with boundary `{t = 0} ⊔ {t = 1}`, restriction of `GA.boundaryAtlas A hb` on the two clopen
  boundary components to the endpoint GW07 atlases at `t = 0` and `t = 1`, and boundary orientation
  normalization with sign `+1` at `t = 1` (`hi`) and `-1` at `t = 0` (`lo`) compatible with
  GA07's `ReliefCycle` / `boundaryRestrictionEven` convention (`∂ chain = -ι_* bdChain`, interior
  frame `(-∂/∂t, f_B, f_inc)`).
  No cobordism existence, endpoint class equality, or VFC compatibility is assumed in `smoothPath`
  or `familyRealization`.
* `orientedFamily`, `cobordism`, `GWFull`, `SectionNineStatement`: the oriented parameterized
  family predicate, geometric cobordism relation between tame structures, the full closed GW
  proposition `GWFull`, and the §9 atlas acceptance package.
-/

noncomputable section
open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace ImplicitAtlas.Full.WT

set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 1200000

/-! ### Parameter interval `[0, 1]` and represented GW classes -/

/-- The parameter interval `[0, 1] ⊆ ℝ` of Lemma 9.3.2 (p. 100). -/
abbrev Interval : Type := Set.Icc (0 : ℝ) 1

/-- Initial endpoint `0 ∈ [0, 1]`. -/
def lo : Interval := ⟨0, by simp⟩

/-- Terminal endpoint `1 ∈ [0, 1]`. -/
def hi : Interval := ⟨1, by simp⟩

theorem lo_val : (lo : ℝ) = 0 := rfl

theorem hi_val : (hi : ℝ) = 1 := rfl

theorem lo_ne_hi : lo ≠ hi := by
  intro h
  have hv : (lo : ℝ) = (hi : ℝ) := congrArg Subtype.val h
  norm_num [lo_val, hi_val] at hv

/-- `c ∈ H_d(M̄_{g,n} × Xⁿ; ℚ)` is a represented Gromov–Witten class for `(P, J)` (Def. 9.3.1):
`maps P J` is compact Hausdorff and `c` satisfies `represented P J c` (both Čech dual and
Steenrod pushforward equations on a boundaryless GW07 implicit atlas with Prop. 9.2.6 canonical
complex orientation). -/
def IsClass (P : Input) (J : Tame P.X) (c : Output P) : Prop :=
  ∃ (k : CompactSpace (maps P J)) (t : T2Space (maps P J)),
    @represented P J k t c

/-! ### Smooth paths of `ω`-tame almost complex structures on `[0, 1]` -/

/-- A path `γ : [0, 1] → 𝒥_ω(X)` of smooth `ω`-tame almost complex structures is smooth when
its action `(t, (x, v)) ↦ (x, J_t(x) v)` extends to a `C^∞` bundle map on `[0, 1] × TX` up to
both endpoints `t = 0` and `t = 1` (matching `GW.TamePath.smooth`, §9.1 & Lemma 9.3.2, p. 100).
No cobordism, moduli compactness, or homology assertion is part of this definition. -/
def smoothPath (X : ClosedTarget) (γ : Interval → Tame X) : Prop :=
  letI := X.smoothClosed.manifold
  let E := EuclideanSpace ℝ (Fin X.dim)
  ∃ F : ℝ × TangentBundle 𝓘(ℝ, E) X.space → TangentBundle 𝓘(ℝ, E) X.space,
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞ F
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∧
    ∀ (t : Interval) (x : X.space) (v : TangentSpace 𝓘(ℝ, E) x),
      F (t.val, ⟨x, v⟩) = ⟨x, (γ t).toTameJ.ac.endo x v⟩

/-- Convert a smooth `WT` path `(γ, hγ)` into a `GW.TamePath X.toClosed`. -/
def toTamePath {X : ClosedTarget} (γ : Interval → Tame X) (hγ : smoothPath X γ) :
    GW.TamePath X.toClosed where
  value t := (γ t).toTameJ
  smooth := hγ

@[simp]
theorem toTamePath_lo {X : ClosedTarget} (γ : Interval → Tame X) (hγ : smoothPath X γ) :
    (toTamePath γ hγ).value GW.jPathTimeZero = (γ lo).toTameJ := rfl

@[simp]
theorem toTamePath_hi {X : ClosedTarget} (γ : Interval → Tame X) (hγ : smoothPath X γ) :
    (toTamePath γ hγ).value GW.jPathTimeOne = (γ hi).toTameJ := rfl

/-- Every constant path `t ↦ J` is a smooth tame path. -/
theorem smoothPath_const (X : ClosedTarget) (J : Tame X) :
    smoothPath X (fun _ => J) := by
  letI := X.smoothClosed.manifold
  let E := EuclideanSpace ℝ (Fin X.dim)
  refine ⟨fun p => ⟨p.2.1, J.toTameJ.ac.endo p.2.1 p.2.2⟩, ?_, fun _ _ _ => rfl⟩
  exact (J.toTameJ.smooth.comp contMDiff_snd).contMDiffOn

/-! ### Parameterized moduli space and actual parameterized Gromov topology (Lemma 9.3.2) -/

/-- The unshrunk parameterized moduli space `M̄^β_{g,n}(X, {J_t}_{t ∈ [0,1]})`: pairs `(t, [C, u])`
where `t ∈ [0, 1]` and `[C, u] ∈ M̄^β_{g,n}(X, J_t)` (Lemma 9.3.2, p. 100). -/
abbrev FamilyMapSpace (P : Input) (γ : Interval → Tame P.X) : Type 1 :=
  Σ t : Interval, GW.StableMapSpace (γ t).toTameJ P.homologyClass P.g P.n

/-- `FamilyMapSpace P γ` is unconditionally `Small.{0}`, since `Interval : Type` is small and
each fiber `GW.StableMapSpace (γ t).toTameJ ...` is `Small.{0}` by `small_stableMapSpace`. -/
instance small_familyMapSpace (P : Input) (γ : Interval → Tame P.X) :
    Small.{0} (FamilyMapSpace P γ) := by
  classical
  let Code : Type := Interval × Σ c : CurveCode P.g P.n, c.T → P.X.space
  let encode : FamilyMapSpace P γ → Code := fun q =>
    let a := Quotient.out q.2
    let hc := exists_code a.domain
    let e := hc.choose_spec.some
    (q.1, ⟨hc.choose, fun y => a.u (e.hom.symm y)⟩)
  have h_iso : ∀ {t : Interval}
      {a b : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n}
      {ca cb : CurveCode P.g P.n} (ea : GW.MarkedCurve.Iso a.domain ca.curve)
      (eb : GW.MarkedCurve.Iso b.domain cb.curve),
      (⟨ca, fun z => a.u (ea.hom.symm z)⟩ : Σ c : CurveCode P.g P.n, c.T → P.X.space) =
        ⟨cb, fun z => b.u (eb.hom.symm z)⟩ →
      a.Isomorphic b := by
    intro t a b ca cb ea eb h
    rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hu⟩
    have hu' : (fun z => a.u (ea.hom.symm z)) = (fun z => b.u (eb.hom.symm z)) := eq_of_heq hu
    refine ⟨ea.trans eb.symm, fun z => ?_⟩
    have hz := congrFun hu' (ea.hom z)
    change a.u z = b.u (eb.hom.symm (ea.hom z))
    rw [← hz, Equiv.symm_apply_apply]
  refine small_of_injective (f := encode) fun q₁ q₂ hq => ?_
  rcases q₁ with ⟨t₁, x₁⟩
  rcases q₂ with ⟨t₂, x₂⟩
  rcases Prod.mk.inj_iff.mp hq with ⟨ht, hcode⟩
  dsimp only at ht
  subst ht
  have hiso : (Quotient.out x₁).Isomorphic (Quotient.out x₂) :=
    h_iso _ _ hcode
  refine Sigma.ext rfl (heq_of_eq ?_)
  calc x₁ = Quotient.mk _ (Quotient.out x₁) := (Quotient.out_eq x₁).symm
    _ = Quotient.mk _ (Quotient.out x₂) := Quotient.sound hiso
    _ = x₂ := Quotient.out_eq x₂

/-- Parameterized Gromov neighborhood ball around a rigidified `(γ t)`-holomorphic stable map
`(t, a, ρ)` of radius `ε` (Def. 9.1.3 & Lemma 9.3.2, pp. 95, 100): pairs `(s, [C', u'])` with
`|s - t| < ε` and a `(γ s)`-holomorphic representative `b` carrying `ρ.ℓ` auxiliary markings `L`
whose graph in the `t`-independent ambient product `X × PointedClasses g (n + ρ.ℓ)` is `ε`-close
in Hausdorff distance (`GW.graphClose`) to the rigidified center graph of `(a, ρ)`. -/
def familyForgottenBall (P : Input) (γ : Interval → Tame P.X) (D : GW.GraphMetrics P.X.space)
    (t : Interval) (a : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n)
    (ρ : DM.Rigidification a.domain) (ε : ℝ) : Set (FamilyMapSpace P γ) :=
  letI := D.product P.g (P.n + ρ.ℓ)
  {q : FamilyMapSpace P γ | dist q.1 t < ε ∧
    ∃ b : GW.StableMap (γ q.1).toTameJ P.homologyClass P.g P.n, b.classOf = q.2 ∧
      ∃ L : GW.ExtraMarks b ρ.ℓ,
        GW.graphClose L.image (GW.rigidCentre a ρ).image ε}

theorem familyForgottenBall_centre (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space) (t : Interval)
    (a : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n)
    (ρ : DM.Rigidification a.domain) {ε : ℝ} (hε : 0 < ε) :
    (⟨t, a.classOf⟩ : FamilyMapSpace P γ) ∈ familyForgottenBall P γ D t a ρ ε := by
  letI := D.product P.g (P.n + ρ.ℓ)
  refine ⟨by simpa using hε, a, rfl, GW.rigidCentre a ρ,
    fun x hx => ⟨x, hx, by simpa using hε⟩,
    fun x hx => ⟨x, hx, by simpa using hε⟩⟩

theorem familyForgottenBall_mono (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space) (t : Interval)
    (a : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n)
    (ρ : DM.Rigidification a.domain) {ε δ : ℝ} (h : ε ≤ δ) :
    familyForgottenBall P γ D t a ρ ε ⊆ familyForgottenBall P γ D t a ρ δ := by
  rintro q ⟨hdist, b, hb, L, hl, hr⟩
  refine ⟨lt_of_lt_of_le hdist h, b, hb, L, fun x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨y, hy, hxy⟩ := hl x hx
    exact ⟨y, hy, lt_of_lt_of_le hxy h⟩
  · obtain ⟨x, hx, hyx⟩ := hr y hy
    exact ⟨x, hx, lt_of_lt_of_le hyx h⟩

/-- On any fixed fiber `q.1 = t` (for `ε > 0`), `familyForgottenBall` restricts identically to
the fixed-`J` Gromov neighborhood `GW.forgottenBall D a ρ ε` of Def. 9.1.3. -/
theorem familyForgottenBall_fiber (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space) (t : Interval)
    (a : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n)
    (ρ : DM.Rigidification a.domain) {ε : ℝ} (hε : 0 < ε)
    (x : GW.StableMapSpace (γ t).toTameJ P.homologyClass P.g P.n) :
    (⟨t, x⟩ : FamilyMapSpace P γ) ∈ familyForgottenBall P γ D t a ρ ε ↔
      x ∈ GW.forgottenBall D a ρ ε := by
  constructor
  · rintro ⟨_, b, hb, L, hclose⟩
    exact ⟨b, hb, L, hclose⟩
  · rintro ⟨b, hb, L, hclose⟩
    exact ⟨by simpa using hε, b, hb, L, hclose⟩

/-- The Gromov neighborhood basis on the parameterized moduli space `FamilyMapSpace P γ`. -/
def familyGromovBasis (P : Input) (γ : Interval → Tame P.X) (D : GW.GraphMetrics P.X.space)
    (q : FamilyMapSpace P γ) : Set (Set (FamilyMapSpace P γ)) :=
  {U | ∃ a : GW.StableMap (γ q.1).toTameJ P.homologyClass P.g P.n, a.classOf = q.2 ∧
    ∃ ρ : DM.Rigidification a.domain,
      ∃ ε : ℝ, 0 < ε ∧ U = familyForgottenBall P γ D q.1 a ρ ε}

/-- Independence of the parameterized Gromov neighborhoods from the choice of representative and
rigidification at each fiber point `(t, [C, u])`. -/
def FamilyChoiceIndependent (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space) : Prop :=
  ∀ (t : Interval) (a b : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n),
    a.classOf = b.classOf →
    ∀ (ρ : DM.Rigidification a.domain) (σ : DM.Rigidification b.domain) (ε : ℝ), 0 < ε →
      ∃ δ : ℝ, 0 < δ ∧
        familyForgottenBall P γ D t b σ δ ⊆ familyForgottenBall P γ D t a ρ ε

theorem familyGromovBasis_laws (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space)
    (hr : ∀ (t : Interval) (a : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n),
      Nonempty (DM.Rigidification a.domain))
    (hi : FamilyChoiceIndependent P γ D)
    (hn : DM.nearRefines (familyGromovBasis P γ D)) :
    DM.BasisLaws (familyGromovBasis P γ D) := by
  refine ⟨?_, ?_, ?_, hn⟩
  · intro q
    obtain ⟨a, ha⟩ := Quotient.exists_rep q.2
    obtain ⟨ρ⟩ := hr q.1 a
    exact ⟨_, a, ha, ρ, 1, one_pos, rfl⟩
  · rintro ⟨t, x⟩ U ⟨a, ha, ρ, ε, hε, rfl⟩
    dsimp only at a ha ⊢
    rw [← ha]
    exact familyForgottenBall_centre P γ D t a ρ hε
  · rintro ⟨t, x⟩ U ⟨a, ha, ρ, ε, hε, rfl⟩ V ⟨b, hb, σ, δ, hδ, rfl⟩
    dsimp only at a ha b hb ⊢
    obtain ⟨η, hη, hsub⟩ := hi t b a (hb.trans ha.symm) σ ρ δ hδ
    exact ⟨_, ⟨a, ha, ρ, min ε η, lt_min hε hη, rfl⟩,
      Set.subset_inter
        (familyForgottenBall_mono P γ D t a ρ (min_le_left _ _))
        ((familyForgottenBall_mono P γ D t a ρ (min_le_right _ _)).trans hsub)⟩

/-- The parameterized Gromov topology on `FamilyMapSpace P γ` determined by graph metrics `D`
and basis laws `h`. -/
def familyGromovTopology (P : Input) (γ : Interval → Tame P.X) (D : GW.GraphMetrics P.X.space)
    (h : DM.BasisLaws (familyGromovBasis P γ D)) :
    TopologicalSpace (FamilyMapSpace P γ) :=
  DM.basisTopology (familyGromovBasis P γ D) h

/-- The projection `(t, [C, u]) ↦ t` is continuous for `familyGromovTopology P γ D h`. -/
theorem continuous_familySigmaFst (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space) (h : DM.BasisLaws (familyGromovBasis P γ D)) :
    @Continuous (FamilyMapSpace P γ) Interval (familyGromovTopology P γ D h) _ Sigma.fst := by
  letI : TopologicalSpace (FamilyMapSpace P γ) := familyGromovTopology P γ D h
  have hp : DM.presentsBasis (familyGromovBasis P γ D) :=
    DM.basisTopology_presents h
  rw [continuous_def]
  intro U hU
  rw [hp.open_iff]
  intro q hq
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU q.1 hq
  obtain ⟨W, ⟨a, ha, ρ, δ, hδ, rfl⟩⟩ := h.nonempty q
  refine ⟨familyForgottenBall P γ D q.1 a ρ (min ε δ),
    ⟨a, ha, ρ, min ε δ, lt_min hε hδ, rfl⟩, ?_⟩
  intro r hr
  exact hball (lt_of_lt_of_le hr.1 (min_le_left _ _))

/-- Every fiber inclusion `x ↦ (t, x)` is continuous from `GW.gromovTopology` into
`familyGromovTopology`, since `familyForgottenBall` restricts on fiber `t` to `GW.forgottenBall`. -/
theorem continuous_fiberIntoFamily (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space)
    (h : DM.BasisLaws (familyGromovBasis P γ D)) (t : Interval)
    (h_t : DM.BasisLaws (GW.gromovBasis (J := (γ t).toTameJ) (β := P.homologyClass)
      (g := P.g) (n := P.n) D)) :
    @Continuous (GW.StableMapSpace (γ t).toTameJ P.homologyClass P.g P.n) (FamilyMapSpace P γ)
      (GW.gromovTopology D (γ t).toTameJ P.homologyClass P.g P.n h_t)
      (familyGromovTopology P γ D h)
      (fun x => (⟨t, x⟩ : FamilyMapSpace P γ)) := by
  letI : TopologicalSpace (GW.StableMapSpace (γ t).toTameJ P.homologyClass P.g P.n) :=
    GW.gromovTopology D (γ t).toTameJ P.homologyClass P.g P.n h_t
  letI : TopologicalSpace (FamilyMapSpace P γ) := familyGromovTopology P γ D h
  have hp_fam : DM.presentsBasis (familyGromovBasis P γ D) :=
    DM.basisTopology_presents h
  have hp_fib : DM.presentsBasis (GW.gromovBasis (J := (γ t).toTameJ) (β := P.homologyClass)
      (g := P.g) (n := P.n) D) :=
    DM.basisTopology_presents h_t
  rw [continuous_def]
  intro U hU
  rw [hp_fam.open_iff] at hU
  rw [hp_fib.open_iff]
  intro x hx
  obtain ⟨V, ⟨a, ha, ρ, ε, hε, rfl⟩, hVU⟩ := hU ⟨t, x⟩ hx
  refine ⟨GW.forgottenBall D a ρ ε, ⟨a, ha, ρ, ε, hε, rfl⟩, ?_⟩
  intro y hy
  exact hVU ((familyForgottenBall_fiber P γ D t a ρ hε y).mpr hy)

/-- The geometric basis, compactness, and Hausdorff separation tests for the parameterized
Gromov topology over `γ`, together with the fiberwise Gromov tests at every `t ∈ [0, 1]`. -/
def FamilyGromovTests (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space) : Prop :=
  let N := familyGromovBasis P γ D
  (∀ (t : Interval) (a : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n),
    Nonempty (DM.Rigidification a.domain)) ∧
  FamilyChoiceIndependent P γ D ∧
  DM.nearRefines N ∧
  DM.basisCompact N ∧
  DM.basisSeparated N ∧
  ∀ t : Interval,
    ∃ h_t : DM.BasisLaws (GW.gromovBasis (J := (γ t).toTameJ) (β := P.homologyClass)
        (g := P.g) (n := P.n) D),
      GW.GromovTests D (γ t).toTameJ P.homologyClass P.g P.n ∧
      TautologicalStatement P (γ t) D h_t

/-- A topology `τ` on `FamilyMapSpace P γ` presents the parameterized Gromov topology for `D`. -/
def PresentsFamilyGromov (P : Input) (γ : Interval → Tame P.X) (D : GW.GraphMetrics P.X.space)
    (τ : TopologicalSpace (FamilyMapSpace P γ)) : Prop :=
  letI := τ
  ∀ (t : Interval) (a : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n)
    (ρ : DM.Rigidification a.domain) (U : Set (FamilyMapSpace P γ)),
    (⟨t, a.classOf⟩ : FamilyMapSpace P γ) ∈ interior U ↔
      ∃ ε : ℝ, 0 < ε ∧ familyForgottenBall P γ D t a ρ ε ⊆ U

theorem FamilyGromovTests.realise {P : Input} {γ : Interval → Tame P.X}
    {D : GW.GraphMetrics P.X.space} (h : FamilyGromovTests P γ D) :
    ∃ τ : TopologicalSpace (FamilyMapSpace P γ),
      PresentsFamilyGromov P γ D τ ∧ @CompactSpace _ τ ∧ @T2Space _ τ ∧
      ∀ τ', PresentsFamilyGromov P γ D τ' → τ' = τ := by
  obtain ⟨hr, hi, hn, hc, hs, _⟩ := h
  obtain ⟨τ, hp, hu⟩ := DM.basis_existsUnique.mp (familyGromovBasis_laws P γ D hr hi hn)
  letI := τ
  refine ⟨τ, ?_, hp.compact_iff.mpr hc, hp.t2_iff.mpr hs, ?_⟩
  · intro t a ρ U
    rw [hp]
    constructor
    · rintro ⟨V, ⟨b, hb, σ, δ, hδ, rfl⟩, hsu⟩
      obtain ⟨ε, hε, he⟩ := hi t b a hb σ ρ δ hδ
      exact ⟨ε, hε, he.trans hsu⟩
    · rintro ⟨ε, hε, he⟩
      exact ⟨_, ⟨a, rfl, ρ, ε, hε, rfl⟩, he⟩
  · intro τ' h'
    refine hu τ' fun q U => ?_
    letI := τ'
    rcases q with ⟨t, x⟩
    obtain ⟨a, ha⟩ := Quotient.exists_rep x
    have hclass : a.classOf = x := ha
    obtain ⟨ρ⟩ := hr t a
    rw [← hclass, h' t a ρ U]
    constructor
    · rintro ⟨ε, hε, he⟩
      exact ⟨_, ⟨a, rfl, ρ, ε, hε, rfl⟩, he⟩
    · rintro ⟨V, ⟨b, hb, σ, δ, hδ, rfl⟩, hsu⟩
      dsimp only at b hb
      obtain ⟨ε, hε, he⟩ := hi t b a hb σ ρ δ hδ
      exact ⟨ε, hε, he.trans hsu⟩

/-! ### Extended stabilization-evaluation map and parameterized space `family P γ` -/

/-- The parameterized tautological stabilization-evaluation map on `FamilyMapSpace P γ`:
sends `(t, [C, u])` to `(coarse (t, [C, u]), (u(l₀), …, u(l_{n-1}))) ∈ M̄_{g,n} × Xⁿ`
(Def. 9.3.1 & Lemma 9.3.2, pp. 98–100). -/
def familyTautologicalMap {P : Input} {γ : Interval → Tame P.X}
    (coarse : FamilyMapSpace P γ → DMspace P.g P.n) (q : FamilyMapSpace P γ) :
    ↥(DMspace P.g P.n) × (Fin P.n → P.X.space) :=
  (coarse q, fun i => GW.stableEvaluation i q.2)

/-- Continuity and domain-stabilization specification for the extended stabilization-evaluation
map on `FamilyMapSpace P γ` equipped with `familyGromovTopology P γ D h`. -/
def FamilyTautologicalStatement (P : Input) (γ : Interval → Tame P.X)
    (D : GW.GraphMetrics P.X.space) (h : DM.BasisLaws (familyGromovBasis P γ D)) : Prop :=
  ∃ coarse : FamilyMapSpace P γ → DMspace P.g P.n,
    (∀ (t : Interval) (a : GW.StableMap (γ t).toTameJ P.homologyClass P.g P.n),
      ∃ s : DM.Stabilization (g := P.g) (n := P.n) (r := 0) a.domain,
        coarse ⟨t, a.classOf⟩ = dmPoint s.target) ∧
    @Continuous _ _ (familyGromovTopology P γ D h) _ (familyTautologicalMap coarse)

/-- Existence of a parameterized Gromov-topology presentation carrying the continuous extended
tautological stabilization-evaluation map (the exact condition governing `WT.family`). -/
def HasFamilyGromov (P : Input) (γ : Interval → Tame P.X) : Prop :=
  ∃ (D : GW.GraphMetrics P.X.space)
    (h : DM.BasisLaws (familyGromovBasis P γ D)),
    FamilyGromovTests P γ D ∧ FamilyTautologicalStatement P γ D h

/-- The parameterized moduli space `M̄^β_{g,n}(X, {J_t}_{t ∈ [0,1]})` with the parameterized Gromov
topology determined by given graph metrics `D` and basis laws `h`. -/
def familyWith (P : Input) (γ : Interval → Tame P.X) (D : GW.GraphMetrics P.X.space)
    (h : DM.BasisLaws (familyGromovBasis P γ D)) : TopCat :=
  @TopCat.of (FamilyMapSpace P γ) (familyGromovTopology P γ D h)

open Classical in
/-- The parameterized moduli space `M̄^β_{g,n}(X, {J_t}_{t ∈ [0,1]})` with its actual parameterized
Gromov topology (Lemma 9.3.2), as a space in `TopCat.{0}` via `Shrink.{0}` (matching `WT.maps`).
It picks a graph-metrics family satisfying the parameterized basis laws, Gromov tests, and
extended tautological-map statement when one exists, and the indiscrete topology `⊤` otherwise. -/
def family (P : Input) (γ : Interval → Tame P.X) : TopCat.{0} :=
  letI : TopologicalSpace (Shrink.{0} (FamilyMapSpace P γ)) :=
    if hex : HasFamilyGromov P γ then
      TopologicalSpace.coinduced (equivShrink (FamilyMapSpace P γ))
        (familyGromovTopology P γ hex.choose hex.choose_spec.choose)
    else
      ⊤
  TopCat.of (Shrink.{0} (FamilyMapSpace P γ))

/-- Equivalence between the small `TopCat.{0}` carrier `family P γ` and `FamilyMapSpace P γ`. -/
def familyPt (P : Input) (γ : Interval → Tame P.X) :
    ↥(family P γ) ≃ FamilyMapSpace P γ :=
  (equivShrink (FamilyMapSpace P γ)).symm

/-- The parameter-time projection `family P γ → [0, 1]`. -/
def familyTime (P : Input) (γ : Interval → Tame P.X) (y : family P γ) : Interval :=
  (familyPt P γ y).1

/-- When `HasFamilyGromov P γ` holds, `familyTime P γ : family P γ → Interval` is continuous. -/
theorem continuous_familyTime (P : Input) (γ : Interval → Tame P.X)
    (hex : HasFamilyGromov P γ) : Continuous (familyTime P γ) := by
  classical
  have htop : (family P γ).str =
      TopologicalSpace.coinduced (equivShrink (FamilyMapSpace P γ))
        (familyGromovTopology P γ hex.choose hex.choose_spec.choose) := by
    unfold family
    exact dif_pos hex
  rw [continuous_iff_le_induced]
  change (family P γ).str ≤ _
  rw [htop]
  rintro s ⟨u, hu, rfl⟩
  change (familyGromovTopology P γ hex.choose hex.choose_spec.choose).IsOpen
    ((equivShrink (FamilyMapSpace P γ)) ⁻¹' (familyTime P γ ⁻¹' u))
  have hpre :
      (equivShrink (FamilyMapSpace P γ)) ⁻¹' (familyTime P γ ⁻¹' u) =
        (Sigma.fst : FamilyMapSpace P γ → Interval) ⁻¹' u := by
    ext q
    change ((equivShrink (FamilyMapSpace P γ)).symm (equivShrink (FamilyMapSpace P γ) q)).1 ∈ u ↔
      q.1 ∈ u
    rw [Equiv.symm_apply_apply]
  rw [hpre]
  letI : TopologicalSpace (FamilyMapSpace P γ) :=
    familyGromovTopology P γ hex.choose hex.choose_spec.choose
  exact (continuous_familySigmaFst P γ hex.choose hex.choose_spec.choose).isOpen_preimage u hu

/-- Inclusion of the fiber `maps P (γ t)` at time `t ∈ [0, 1]` into `family P γ`. -/
def familyFiberFun (P : Input) (γ : Interval → Tame P.X) (t : Interval)
    (x : maps P (γ t)) : family P γ :=
  equivShrink (FamilyMapSpace P γ)
    ⟨t, (equivShrink (GW.StableMapSpace (γ t).toTameJ P.homologyClass P.g P.n)).symm x⟩

theorem familyTime_fiberFun (P : Input) (γ : Interval → Tame P.X) (t : Interval)
    (x : maps P (γ t)) :
    familyTime P γ (familyFiberFun P γ t x) = t := by
  unfold familyTime familyPt familyFiberFun
  exact congrArg Sigma.fst (Equiv.symm_apply_apply (equivShrink (FamilyMapSpace P γ)) _)

theorem familyFiberFun_injective (P : Input) (γ : Interval → Tame P.X) (t : Interval) :
    Function.Injective (familyFiberFun P γ t) := by
  intro x y hxy
  have h1 := (equivShrink (FamilyMapSpace P γ)).injective hxy
  have h2 : (equivShrink (GW.StableMapSpace (γ t).toTameJ P.homologyClass P.g P.n)).symm x =
      (equivShrink (GW.StableMapSpace (γ t).toTameJ P.homologyClass P.g P.n)).symm y :=
    eq_of_heq (Sigma.mk.inj_iff.mp h1).2
  exact (equivShrink (GW.StableMapSpace (γ t).toTameJ P.homologyClass P.g P.n)).symm.injective h2

theorem range_familyFiberFun (P : Input) (γ : Interval → Tame P.X) (t : Interval) :
    Set.range (familyFiberFun P γ t) = {y : family P γ | familyTime P γ y = t} := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact familyTime_fiberFun P γ t x
  · intro hy
    set q := familyPt P γ y with hq
    have hqt : q.1 = t := hy
    rcases q with ⟨s, w⟩
    dsimp only at hqt
    subst hqt
    refine ⟨equivShrink _ w, ?_⟩
    unfold familyFiberFun
    rw [Equiv.symm_apply_apply, hq]
    exact Equiv.apply_symm_apply _ y

theorem disjoint_familyFiberFun_lo_hi (P : Input) (γ : Interval → Tame P.X) :
    Disjoint (Set.range (familyFiberFun P γ lo)) (Set.range (familyFiberFun P γ hi)) := by
  rw [Set.disjoint_iff]
  rintro y ⟨⟨x₀, rfl⟩, ⟨x₁, hx₁⟩⟩
  have h0 := familyTime_fiberFun P γ lo x₀
  have h1 := familyTime_fiberFun P γ hi x₁
  rw [hx₁] at h1
  exact lo_ne_hi (h0.symm.trans h1)

open Classical in
/-- The extended continuous stabilization-evaluation map
`familyStEval P γ : M̄^β_{g,n}(X, {J_t}_{t ∈ [0,1]}) → M̄_{g,n} × Xⁿ` (Def. 9.3.1 & Lemma 9.3.2).
When `HasFamilyGromov P γ` holds and `DMspace P.g P.n` is nonempty, this is the actual continuous
map `familyTautologicalMap coarse` transported along `equivShrink`. -/
def familyStEval (P : Input) (γ : Interval → Tame P.X) : C(family P γ, destination P) :=
  if hdm : Nonempty (DMspace P.g P.n) then
    let eDest : TopCat.of (↥(DMspace P.g P.n) × (Fin P.n → P.X.space)) ⟶ destination P :=
      (eqToIso (destination_eq P hdm).symm).hom
    if hex : HasFamilyGromov P γ then
      let coarse : FamilyMapSpace P γ → DMspace P.g P.n :=
        hex.choose_spec.choose_spec.2.choose
      have hcont_gromov : @Continuous _ _
          (familyGromovTopology P γ hex.choose hex.choose_spec.choose) _
          (familyTautologicalMap coarse) :=
        hex.choose_spec.choose_spec.2.choose_spec.2
      have hcont_fam : Continuous (fun y : family P γ =>
          familyTautologicalMap coarse (familyPt P γ y)) := by
        have htop : (family P γ).str =
            TopologicalSpace.coinduced (equivShrink (FamilyMapSpace P γ))
              (familyGromovTopology P γ hex.choose hex.choose_spec.choose) := by
          unfold family
          exact dif_pos hex
        rw [continuous_iff_le_induced]
        change (family P γ).str ≤ _
        rw [htop]
        rintro s ⟨u, hu, rfl⟩
        change (familyGromovTopology P γ hex.choose hex.choose_spec.choose).IsOpen
          ((equivShrink (FamilyMapSpace P γ)) ⁻¹'
            ((fun y => familyTautologicalMap coarse (familyPt P γ y)) ⁻¹' u))
        have hpre :
            (equivShrink (FamilyMapSpace P γ)) ⁻¹'
              ((fun y => familyTautologicalMap coarse (familyPt P γ y)) ⁻¹' u) =
              familyTautologicalMap coarse ⁻¹' u := by
          ext q
          change familyTautologicalMap coarse
            ((equivShrink (FamilyMapSpace P γ)).symm (equivShrink (FamilyMapSpace P γ) q)) ∈ u ↔
            familyTautologicalMap coarse q ∈ u
          rw [Equiv.symm_apply_apply]
        rw [hpre]
        letI : TopologicalSpace (FamilyMapSpace P γ) :=
          familyGromovTopology P γ hex.choose hex.choose_spec.choose
        exact hcont_gromov.isOpen_preimage u hu
      ⟨fun y => eDest (familyTautologicalMap coarse (familyPt P γ y)),
        eDest.continuous.comp hcont_fam⟩
    else if hne : Nonempty (family P γ) then
      let q := familyPt P γ hne.some
      let a : GW.StableMap (γ q.1).toTameJ P.homologyClass P.g P.n := Quotient.out q.2
      ContinuousMap.const _ (eDest (hdm.some, fun i => a.u (a.domain.mark i)))
    else
      ⟨fun y => (hne ⟨y⟩).elim,
        continuous_iff_isClosed.mpr fun s _ => by
          have hpre : (fun y : family P γ => ((hne ⟨y⟩).elim : destination P)) ⁻¹' s = ∅ :=
            Set.eq_empty_iff_forall_not_mem.mpr fun y _ => hne ⟨y⟩
          rw [hpre]
          exact isClosed_empty⟩
  else
    let eUnit : TopCat.of PUnit ⟶ destination P :=
      (eqToIso (by unfold destination; rw [if_neg hdm])).hom
    ContinuousMap.const _ (eUnit PUnit.unit)

/-! ### Parameterized Gromov–Witten thickening data and `familyLabels P γ` (Lemma 9.3.2) -/

/-- Joint smoothness on `[0, 1] × T(C_α) × X` (up to both endpoints `t = 0` and `t = 1`) of a
`t`-indexed family of vertical `(0, 1)`-forms `t ↦ (pert t).form.value e` in Lemma 9.3.2. -/
def IsSmoothFamilyPerturbation {X : ClosedTarget} {g n r : ℕ}
    (γ : Interval → Tame X) (F : GW.ThickeningFamily g n r)
    (B : GW.ObstructionModule F.Γ)
    (pert : ∀ t : Interval, GW.EquivariantPerturbation F (γ t).toTameJ B) : Prop :=
  letI := F.geom.total
  letI := X.smoothClosed.manifold
  let IC := 𝓘(ℝ, DM.TotalModel g (n + r))
  let IX := 𝓘(ℝ, EuclideanSpace ℝ (Fin X.dim))
  ∀ e : B.E,
    ∃ g_ext : ℝ × (Fin 0 → F.C) × TangentBundle IC F.C × X.space →
        TangentBundle IX X.space,
      ContMDiffOn
        (𝓘(ℝ, ℝ).prod ((ModelWithCorners.pi (fun _ : Fin 0 => IC)).prod (IC.tangent.prod IX)))
        IX.tangent ∞ g_ext
        {q | q.1 ∈ Set.Icc (0 : ℝ) 1 ∧
          F.F.InFibreProduct 𝓘(ℝ, DM.BaseModel g (n + r)) IC q.2.1 q.2.2.1.proj ∧
          q.2.2.1.snd ∈ F.F.vertical 𝓘(ℝ, DM.BaseModel g (n + r)) IC q.2.2.1.proj} ∧
      ∀ (t : Interval) (pts : Fin 0 → F.C) (c : F.C)
        (hc : F.F.InFibreProduct 𝓘(ℝ, DM.BaseModel g (n + r)) IC pts c)
        (x : X.space) (v : F.F.vertical 𝓘(ℝ, DM.BaseModel g (n + r)) IC c),
        g_ext (t.val, pts, ⟨c, v.val⟩, x) =
          ⟨x, (pert t).form.value e ⟨(pts, c), hc⟩ x v⟩

/-- **Lemma 9.3.2 (parameterized thickening datum)**: a `t`-independent incidence divisor `D`,
auxiliary marking count `r`, equivariant nodal family `C_α → M_α` with group `Γ_α` and obstruction
representation `E_α`, together with a `Γ_α`-equivariant `(0, 1)`-perturbation family
`perturbation t` (antilinear with respect to `(j_{C_α}, J_t)` for each `t ∈ [0, 1]`) that is
jointly smooth on `[0, 1]` up to both endpoints and supported uniformly away from the nodal and
marked loci of `C_α`. -/
structure FamilyThickeningDatum (P : Input) (γ : Interval → Tame P.X)
    (atlas : GW.ThickeningAtlas) where
  D : GW.IncidenceDivisor (EuclideanSpace ℝ (Fin P.X.dim)) P.X.space
  r : ℕ
  range_ok : GW.markedRange P.g P.n r
  family : GW.ThickeningFamily P.g P.n r
  presentation :
    family.openPresentation (atlas.charts P.g (P.n + r) (GW.markedRange_iff.mp range_ok))
  obstruction : GW.ObstructionModule family.Γ
  perturbation : ∀ t : Interval, GW.EquivariantPerturbation family (γ t).toTameJ obstruction
  uniform_away :
    ∃ U : Set family.C, IsOpen U ∧ family.regularᶜ ∪ family.markedLocus ⊆ U ∧
      ∀ (t : Interval) (e : obstruction.E) (z : family.C) (hz : z ∈ family.regular),
        z ∈ U → ∀ x, (perturbation t).form.value e (family.atRegular z hz) x = 0
  smooth_in_time : IsSmoothFamilyPerturbation γ family obstruction perturbation

/-- Restricting a parameterized thickening datum `β` to time `t ∈ [0, 1]` produces an ordinary
GW04 `ThickeningDatum` for `J_t = γ t` with the identical group `Γ_α`, family `C_α → M_α`,
divisor `D_α`, and obstruction representation `E_α`. -/
def FamilyThickeningDatum.atTime {P : Input} {γ : Interval → Tame P.X}
    {atlas : GW.ThickeningAtlas} (β : FamilyThickeningDatum P γ atlas) (t : Interval) :
    GW.ThickeningDatum P.g P.n atlas (γ t).toTameJ where
  D := β.D
  r := β.r
  range_ok := β.range_ok
  family := β.family
  presentation := β.presentation
  obstruction := β.obstruction
  perturbation := β.perturbation t

/-- Fixed-size rigidified code for a parameterized thickening datum in `Type 0` (Pardon
Remark 2.2.1 & footnote 33, pp. 96, 100). -/
structure SmallFamilyThickeningData (P : Input) : Type where
  r : ℕ
  range_ok : GW.markedRange P.g P.n r
  cardΓ : ℕ
  grpΓ : Group (Fin cardΓ)
  dimE : ℕ
  repE : @MonoidHom (Fin cardΓ)
    (EuclideanSpace ℝ (Fin dimE) →L[ℝ] EuclideanSpace ℝ (Fin dimE))
    grpΓ.toMulOneClass _
  divisorCarrier : Set P.X.space
  divisorBdry : Set P.X.space
  baseSubset : Set (ℕ × DM.BaseModel P.g (P.n + r))
  totalSubset : Set (ℕ × DM.TotalModel P.g (P.n + r))
  rigidCode : ↥baseSubset → CurveCode P.g (P.n + r)
  tag : ℕ

/-- Convert a `SmallFamilyThickeningData P` to a `SmallThickeningData P J` at any fixed `J`. -/
def SmallFamilyThickeningData.toFixed (P : Input) (J : Tame P.X)
    (α : SmallFamilyThickeningData P) : SmallThickeningData P J where
  r := α.r
  range_ok := α.range_ok
  cardΓ := α.cardΓ
  grpΓ := α.grpΓ
  dimE := α.dimE
  repE := α.repE
  divisorCarrier := α.divisorCarrier
  divisorBdry := α.divisorBdry
  baseSubset := α.baseSubset
  totalSubset := α.totalSubset
  rigidCode := α.rigidCode
  tag := α.tag

/-- `SmallFamilyThickeningData.toFixed` is injective. -/
theorem SmallFamilyThickeningData.toFixed_injective (P : Input) (J : Tame P.X) :
    Function.Injective (SmallFamilyThickeningData.toFixed P J) := by
  intro a b h
  cases a
  cases b
  cases h
  rfl

/-- Matching relation between a small rigidified code `α` and an actual parameterized thickening
datum `β : FamilyThickeningDatum P γ atlas`. -/
def MatchesFamilyThickeningDatum (P : Input) (γ : Interval → Tame P.X)
    {atlas : GW.ThickeningAtlas} (α : SmallFamilyThickeningData P)
    (β : FamilyThickeningDatum P γ atlas) : Prop :=
  letI : Group (Fin α.cardΓ) := α.grpΓ
  ∃ (hr : β.r = α.r),
    β.D.carrier = α.divisorCarrier ∧
    β.D.bdry = α.divisorBdry ∧
    ∃ (eΓ : β.family.Γ ≃* Fin α.cardΓ)
      (eE : β.obstruction.E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin α.dimE))
      (eM : β.family.M ≃ ↥α.baseSubset)
      (_eC : β.family.C ≃ ↥α.totalSubset),
      (∀ g v, eE (β.obstruction.act g v) = α.repE (eΓ g) (eE v)) ∧
      (∀ m, Nonempty (GW.MarkedCurve.Iso (hr ▸ (β.family.obj m).val) (α.rigidCode (eM m)).curve))

theorem MatchesFamilyThickeningDatum.atTime {P : Input} {γ : Interval → Tame P.X}
    {atlas : GW.ThickeningAtlas} {α : SmallFamilyThickeningData P}
    {β : FamilyThickeningDatum P γ atlas}
    (h : MatchesFamilyThickeningDatum P γ α β) (t : Interval) :
    MatchesThickeningDatum P (γ t) (α.toFixed P (γ t)) (β.atTime t) :=
  h

/-- **Remark 2.2.1, footnote 33 & Lemma 9.3.2**: the small (`Type`) index set of rigidified
parameterized Gromov–Witten thickening data over the path `γ : Interval → Tame P.X`. -/
def familyLabels (P : Input) (γ : Interval → Tame P.X) : Type :=
  {α : SmallFamilyThickeningData P //
    ∃ (atlas : GW.ThickeningAtlas) (β : FamilyThickeningDatum P γ atlas),
      MatchesFamilyThickeningDatum P γ α β}

/-- Canonical injective embedding of parameterized indices `familyLabels P γ` into the fixed-time
index set `indexSet P (γ t)` at any `t ∈ [0, 1]` (in particular at `t = lo` and `t = hi`). -/
def familyLabelEmb (P : Input) (γ : Interval → Tame P.X) (t : Interval) :
    familyLabels P γ ↪ indexSet P (γ t) where
  toFun α :=
    ⟨α.val.toFixed P (γ t),
      let ⟨atlas, β, hβ⟩ := α.property
      ⟨atlas, β.atTime t, hβ.atTime t⟩⟩
  inj' a b h := by
    apply Subtype.ext
    exact SmallFamilyThickeningData.toFixed_injective P (γ t) (congrArg Subtype.val h)

/-! ### Concrete parameterized thickened chart system with boundary `{t = 0} ⊔ {t = 1}` -/

section FamilyAtlasConstruction

variable {P : Input} {γ : Interval → Tame P.X} {atlas : GW.ThickeningAtlas}
  {Idx : Type} [DecidableEq Idx] (data : Idx → FamilyThickeningDatum P γ atlas)

/-- Fiberwise GW04 thickening family at fixed time `t ∈ [0, 1]`. -/
abbrev dataAt (t : Interval) : Idx → GW.ThickeningDatum P.g P.n atlas (γ t).toTameJ :=
  fun a => (data a).atTime t

/-- Parameterized `I`-thickened moduli space `M^β_{g,n}(X, {J_t})_I`: pairs `(t, y)` where
`t ∈ [0, 1]` and `y ∈ M^β_{g,n}(X, J_t)_I` satisfies the `I`-thickened Cauchy–Riemann equation
`∂̄_{J_t} u + ∑_{α ∈ I} (φ_α, u)^* λ_{α, t}(e_α) = 0` (Def. 9.2.3–9.2.4 & Lemma 9.3.2). -/
abbrev FamilyGWSpace (I : Finset Idx) : Type 1 :=
  Σ t : Interval, GW.GWSpace (dataAt data t) P.homologyClass I

/-- The `t`-independent GA label system `(Γ_α, E_α, ρ_α)` of a parameterized thickening family. -/
def familyGWLabels : GA.Labels.{0, 0} Idx where
  Γ a := (data a).family.Γ
  group a := (data a).family.grp
  finiteGroup _ := Fintype.ofFinite _
  E a := EuclideanSpace ℝ (Fin (Module.finrank ℝ (data a).obstruction.E))
  ρ a := (data a).obstruction.rho

omit [DecidableEq Idx] in
/-- Notice `familyGWLabels data` is judgmentally equal to `GW.gwLabels (dataAt data t)` at every
time `t ∈ [0, 1]`. -/
theorem familyGWLabels_eq_atTime (t : Interval) :
    familyGWLabels data = GW.gwLabels (dataAt data t) := rfl

section SmallCharts

variable (hs : ∀ I : Finset Idx, Small.{0} (FamilyGWSpace data I))

/-- Small (`Type 0`) model of the parameterized `I`-thickened space `FamilyGWSpace data I`. -/
def FamilyChartSpace (I : Finset Idx) : Type :=
  letI := hs I
  Shrink.{0} (FamilyGWSpace data I)

/-- Canonical bijection between `FamilyChartSpace` and `FamilyGWSpace`. -/
def familyChartPt (I : Finset Idx) : FamilyChartSpace data hs I ≃ FamilyGWSpace data I :=
  letI := hs I
  (equivShrink (FamilyGWSpace data I)).symm

/-- For `I = ∅`, `FamilyGWSpace data ∅` identifies canonically with `FamilyMapSpace P γ` via
`GW.emptyEquiv` on every fiber `t ∈ [0, 1]`. -/
def familyChartToMap (x : FamilyChartSpace data hs ∅) : FamilyMapSpace P γ :=
  let q := familyChartPt data hs ∅ x
  ⟨q.1, GW.emptyEquiv q.2⟩

variable (τ : ∀ I : Finset Idx, TopologicalSpace (FamilyGWSpace data I))

def familyChartTop (I : Finset Idx) : TopologicalSpace (FamilyChartSpace data hs I) :=
  TopologicalSpace.induced (familyChartPt data hs I) (τ I)

/-- Fiberwise `Γ_I`-action on `FamilyChartSpace`: acts trivially on `t ∈ [0, 1]` and by the
GW05 action `{g_α} · (u, {φ_α}, {e_α})` on the fiber `M^β_{g,n}(X, J_t)_I`. -/
def familyChartAct (I : Finset Idx) (g : GA.Gamma (familyGWLabels data) I)
    (y : FamilyChartSpace data hs I) : FamilyChartSpace data hs I :=
  let q := familyChartPt data hs I y
  (familyChartPt data hs I).symm
    ⟨q.1,
      @HSMul.hSMul (GW.ThickenedMap.Gamma (GW.FinFam (dataAt data q.1) I))
        (GW.GWSpace (dataAt data q.1) P.homologyClass I)
        (GW.GWSpace (dataAt data q.1) P.homologyClass I)
        _ g q.2⟩

/-- Kuranishi obstruction coordinate `s_α` on `FamilyChartSpace`. -/
def familyChartCoord (I : Finset Idx) (a : ↥I) (y : FamilyChartSpace data hs I) :
    (familyGWLabels data).E a.val :=
  let q := familyChartPt data hs I y
  (data a.val).obstruction.coords
    (GW.sParam (α := GW.FinFam (dataAt data q.1) I) a q.2)

/-- Parameterized footprint `U_{IK} = {(t, y) | y ∈ U_{IK}(J_t)}`. -/
def familyChartFoot (I K : Finset Idx) : Set (FamilyChartSpace data hs I) :=
  {y | (familyChartPt data hs I y).2 ∈
    GW.footprint (dataAt data (familyChartPt data hs I y).1) P.homologyClass I K}

/-- Parameterized vertical regular locus `M^reg_I`: in Lemma 9.3.2 (p. 100), the `[0, 1]` factor
is absorbed into the parameter space `[0, 1] × M_α` of the nodal curve family (with boundary
`{0, 1} × M_α`), while vertical regularity (Def. 9.2.5) tests surjectivity of the vertical
linearized `∂̄_{J_t}` operator along the fixed curve fiber `(C, u)` at time `t`.  In particular,
`familyChartReg ∩ ∂ = {(0, y) | y ∈ M_I(J_0)^reg} ⊔ {(1, y) | y ∈ M_I(J_1)^reg}` restricts on
the nose to the GW06 regular loci at both endpoints. -/
def familyChartReg (I : Finset Idx) : Set (FamilyChartSpace data hs I) :=
  {y | (familyChartPt data hs I y).2 ∈
    GW.Vertical.locus (γ (familyChartPt data hs I y).1).toTameJ P.homologyClass
      (GW.FinFam (dataAt data (familyChartPt data hs I y).1) I)}

/-- Chart boundary `∂M_I = {(t, y) ∈ M_I | t = 0 ∨ t = 1}` (Lemma 9.3.2, p. 100). -/
def familyChartBd (I : Finset Idx) : Set (FamilyChartSpace data hs I) :=
  {y | (familyChartPt data hs I y).1 = lo ∨ (familyChartPt data hs I y).1 = hi}

/-- Topological and equivariance chart laws for the parameterized thickened spaces. -/
structure FamilyChartLaws : Prop where
  t2 : ∀ I : Finset Idx, @T2Space _ (familyChartTop data hs τ I)
  time_continuous : ∀ I : Finset Idx,
    @Continuous _ _ (familyChartTop data hs τ I) _
      (fun y : FamilyChartSpace data hs I => (familyChartPt data hs I y).1)
  act_continuous : ∀ (I : Finset Idx) (g : GA.Gamma (familyGWLabels data) I),
    @Continuous _ _ (familyChartTop data hs τ I) (familyChartTop data hs τ I)
      (familyChartAct data hs I g)
  coord_continuous : ∀ (I : Finset Idx) (a : ↥I),
    @Continuous _ _ (familyChartTop data hs τ I)
      (inferInstanceAs (TopologicalSpace
        (EuclideanSpace ℝ (Fin (Module.finrank ℝ (data a.val).obstruction.E)))))
      (familyChartCoord data hs I a)
  foot_open : ∀ I K : Finset Idx, I ⊆ K →
    @IsOpen _ (familyChartTop data hs τ I) (familyChartFoot data hs I K)
  reg_act : ∀ (I : Finset Idx) (g : GA.Gamma (familyGWLabels data) I)
    (y : FamilyChartSpace data hs I),
    y ∈ familyChartReg data hs I → familyChartAct data hs I g y ∈ familyChartReg data hs I

variable {τ}

/-- The `GA.Charts` system with boundary `{t = 0} ⊔ {t = 1}` assembled from parameterized
Gromov–Witten thickening data `data`. -/
def familyGWCharts (h : FamilyChartLaws data hs τ) :
    GA.Charts.{0, 0, 0} (familyGWLabels data) where
  space := FamilyChartSpace data hs
  topology := familyChartTop data hs τ
  hausdorff := h.t2
  act := familyChartAct data hs
  act_continuous := h.act_continuous
  act_one I y := by
    unfold familyChartAct
    dsimp only
    have h1 : @HSMul.hSMul
        (GW.ThickenedMap.Gamma (GW.FinFam (dataAt data (familyChartPt data hs I y).1) I))
        (GW.GWSpace (dataAt data (familyChartPt data hs I y).1) P.homologyClass I)
        (GW.GWSpace (dataAt data (familyChartPt data hs I y).1) P.homologyClass I)
        _ 1 (familyChartPt data hs I y).2 = (familyChartPt data hs I y).2 :=
      one_smul _ _
    rw [h1, Sigma.eta, Equiv.symm_apply_apply]
  act_mul I g₁ g₂ y := by
    unfold familyChartAct
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    congr 1
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact mul_smul (α := GW.ThickenedMap.Gamma
      (GW.FinFam (dataAt data (familyChartPt data hs I y).1) I))
      g₁ g₂ (familyChartPt data hs I y).2
  coord := familyChartCoord data hs
  continuous_coord := h.coord_continuous
  coord_act I a g y := by
    unfold familyChartCoord familyChartAct
    dsimp only
    rw [Equiv.apply_symm_apply]
    dsimp only
    have hp := GW.sParam_smul
      (α := GW.FinFam (dataAt data (familyChartPt data hs I y).1) I)
      g a (familyChartPt data hs I y).2
    refine (congrArg (data a.val).obstruction.coords hp).trans ?_
    exact ((data a.val).obstruction.rho_coords _ _).symm
  foot := familyChartFoot data hs
  foot_open := h.foot_open
  foot_act I K _ g y hy := by
    change (familyChartPt data hs I (familyChartAct data hs I g y)).2 ∈
      GW.footprint (dataAt data (familyChartPt data hs I (familyChartAct data hs I g y)).1)
        P.homologyClass I K
    unfold familyChartAct
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact GW.footprint_smul (dataAt data (familyChartPt data hs I y).1) P.homologyClass I K g hy
  reg := familyChartReg data hs
  reg_act := h.reg_act
  bd := familyChartBd data hs
  bd_closed I := by
    letI : TopologicalSpace (FamilyChartSpace data hs I) := familyChartTop data hs τ I
    have hlo : IsClosed {y : FamilyChartSpace data hs I | (familyChartPt data hs I y).1 = lo} :=
      isClosed_eq (h.time_continuous I) continuous_const
    have hhi : IsClosed {y : FamilyChartSpace data hs I | (familyChartPt data hs I y).1 = hi} :=
      isClosed_eq (h.time_continuous I) continuous_const
    exact hlo.union hhi
  bd_act I g y hy := by
    change (familyChartPt data hs I (familyChartAct data hs I g y)).1 = lo ∨
      (familyChartPt data hs I (familyChartAct data hs I g y)).1 = hi
    unfold familyChartAct
    dsimp only
    rw [Equiv.apply_symm_apply]
    exact hy

omit [DecidableEq Idx] in
theorem mem_extraZero_familyGW (h : FamilyChartLaws data hs τ) (I K : Finset Idx)
    (y : FamilyChartSpace data hs K) :
    y ∈ GA.extraZero (familyGWCharts data hs h) I K ↔
      (familyChartPt data hs K y).2 ∈
        GW.zeroLocus (dataAt data (familyChartPt data hs K y).1) P.homologyClass I K := by
  constructor
  · intro hy k hk
    exact (data k.val).obstruction.coords.map_eq_zero_iff.1 (hy k hk)
  · intro hy k hk
    change (data k.val).obstruction.coords
      (GW.sParam (α := GW.FinFam (dataAt data (familyChartPt data hs K y).1) K) k
        (familyChartPt data hs K y).2) = 0
    rw [hy k hk, map_zero]

/-- Fiberwise stability of forgetful maps at every `t ∈ [0, 1]`. -/
def FamilyForgetStable : Prop :=
  ∀ t : Interval, GW.ForgetStableStatement (dataAt data t) P.homologyClass

/-- Fiberwise bijection properties of `ψ_{IK}` at every `t ∈ [0, 1]`. -/
def FamilyForgetBijection (hst : FamilyForgetStable data) : Prop :=
  ∀ t : Interval, GW.ForgetBijection (hst t)

/-- The parameterized forgetful transition map `ψ_{IK}` preserving parameter time `t ∈ [0, 1]`. -/
def familyChartPsi (h : FamilyChartLaws data hs τ) (hst : FamilyForgetStable data)
    (hb : FamilyForgetBijection data hst) (I K : Finset Idx) (hIK : I ⊆ K)
    (y : ↥(GA.extraZero (familyGWCharts data hs h) I K)) :
    ↥((familyGWCharts data hs h).foot I K) :=
  let q := familyChartPt data hs K y.val
  let hz : q.2 ∈ GW.zeroLocus (dataAt data q.1) P.homologyClass I K :=
    (mem_extraZero_familyGW data hs h I K y.val).1 y.property
  ⟨(familyChartPt data hs I).symm ⟨q.1, GW.forget (hst q.1 I K hIK) q.2 hz⟩, by
    change (familyChartPt data hs I ((familyChartPt data hs I).symm _)).2 ∈
      GW.footprint (dataAt data (familyChartPt data hs I ((familyChartPt data hs I).symm _)).1)
        P.homologyClass I K
    rw [Equiv.apply_symm_apply]
    exact (hb q.1 I K hIK).2.1 q.2 hz⟩

omit [DecidableEq Idx] in
theorem familyChartPt_psi (h : FamilyChartLaws data hs τ) (hst : FamilyForgetStable data)
    (hb : FamilyForgetBijection data hst) (I K : Finset Idx) (hIK : I ⊆ K)
    (y : ↥(GA.extraZero (familyGWCharts data hs h) I K)) :
    familyChartPt data hs I (familyChartPsi data hs h hst hb I K hIK y).val =
      ⟨(familyChartPt data hs K y.val).1,
        GW.forget (hst (familyChartPt data hs K y.val).1 I K hIK)
          (familyChartPt data hs K y.val).2
          ((mem_extraZero_familyGW data hs h I K y.val).1 y.property)⟩ := by
  unfold familyChartPsi
  exact Equiv.apply_symm_apply (familyChartPt data hs I) _

/-- Continuity and openness of the parameterized footprint maps `ψ_{IK}`. -/
def FamilyFootLaws (h : FamilyChartLaws data hs τ) (hst : FamilyForgetStable data)
    (hb : FamilyForgetBijection data hst) : Prop :=
  ∀ (I K : Finset Idx) (hIK : I ⊆ K),
    Continuous (familyChartPsi data hs h hst hb I K hIK) ∧
      IsOpenMap (familyChartPsi data hs h hst hb I K hIK)

/-- The `GA.Footprints` transition system for `familyGWCharts`. -/
def familyGWFootprints (h : FamilyChartLaws data hs τ) (hst : FamilyForgetStable data)
    (hb : FamilyForgetBijection data hst) (hf : FamilyFootLaws data hs h hst hb) :
    GA.Footprints (familyGWCharts data hs h) where
  psi := familyChartPsi data hs h hst hb
  cont I K hIK := (hf I K hIK).1
  opn I K hIK := (hf I K hIK).2
  surj I K hIK := by
    rintro ⟨x, hx⟩
    set qx := familyChartPt data hs I x with hqx
    obtain ⟨z, hz, he⟩ := (hb qx.1 I K hIK).2.2.2 qx.2 hx
    set yk : FamilyChartSpace data hs K :=
      (familyChartPt data hs K).symm ⟨qx.1, z⟩
    have hyk : familyChartPt data hs K yk = ⟨qx.1, z⟩ :=
      Equiv.apply_symm_apply _ _
    have hz' : (familyChartPt data hs K yk).2 ∈
        GW.zeroLocus (dataAt data (familyChartPt data hs K yk).1) P.homologyClass I K := by
      rw [hyk]
      exact hz
    let y : ↥(GA.extraZero (familyGWCharts data hs h) I K) :=
      ⟨yk, (mem_extraZero_familyGW data hs h I K yk).2 hz'⟩
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply (familyChartPt data hs I).injective
    change familyChartPt data hs I (familyChartPsi data hs h hst hb I K hIK y).val =
      familyChartPt data hs I x
    rw [familyChartPt_psi data hs h hst hb I K hIK y, ← hqx]
    have hq_val : familyChartPt data hs K y.val = ⟨qx.1, z⟩ := hyk
    generalize (mem_extraZero_familyGW data hs h I K y.val).1 y.property = hzy
    generalize familyChartPt data hs K y.val = qk at hq_val hzy
    rcases qx with ⟨tx, wx⟩
    rcases qk with ⟨tk, wk⟩
    rcases Sigma.mk.inj_iff.mp hq_val with ⟨rfl, hwk⟩
    cases eq_of_heq hwk
    exact Sigma.ext rfl (heq_of_eq he)
  orbit I K hIK y z := by
    constructor
    · intro he
      have he' : familyChartPt data hs I (familyChartPsi data hs h hst hb I K hIK y).val =
          familyChartPt data hs I (familyChartPsi data hs h hst hb I K hIK z).val :=
        congrArg (fun u => familyChartPt data hs I u.val) he
      rw [familyChartPt_psi, familyChartPt_psi] at he'
      have hhelper :
          ∀ (qy qz : FamilyGWSpace data K),
            familyChartPt data hs K y.val = qy →
            familyChartPt data hs K z.val = qz →
            ∀ (hy : qy.2 ∈ GW.zeroLocus (dataAt data qy.1) P.homologyClass I K)
              (hz : qz.2 ∈ GW.zeroLocus (dataAt data qz.1) P.homologyClass I K),
              (⟨qy.1, GW.forget (hst qy.1 I K hIK) qy.2 hy⟩ : FamilyGWSpace data I) =
              (⟨qz.1, GW.forget (hst qz.1 I K hIK) qz.2 hz⟩ : FamilyGWSpace data I) →
              ∃ g : GA.Gamma (familyGWLabels data) K,
                GA.gammaRes (familyGWLabels data) hIK g = GA.gammaOne (familyGWLabels data) I ∧
                (familyGWCharts data hs h).act K g y.val = z.val := by
        rintro ⟨ty, wy⟩ ⟨tz, wz⟩ hqy hqz hy hz hEq
        rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hfw⟩
        have hfw' : GW.forget (hst ty I K hIK) wy hy = GW.forget (hst ty I K hIK) wz hz :=
          eq_of_heq hfw
        obtain ⟨g, hg, hmove⟩ := ((hb ty I K hIK).2.2.1 wy hy wz hz).1 hfw'
        refine ⟨g, funext fun a => hg ⟨a.val, hIK a.property⟩ a.property, ?_⟩
        apply (familyChartPt data hs K).injective
        change familyChartPt data hs K (familyChartAct data hs K g y.val) =
          familyChartPt data hs K z.val
        unfold familyChartAct
        rw [hqy, hqz, Equiv.apply_symm_apply]
        exact Sigma.ext rfl (heq_of_eq hmove)
      exact hhelper _ _ rfl rfl
        ((mem_extraZero_familyGW data hs h I K y.val).1 y.property)
        ((mem_extraZero_familyGW data hs h I K z.val).1 z.property) he'
    · rintro ⟨g, hg, hmove⟩
      apply Subtype.ext
      apply (familyChartPt data hs I).injective
      rw [familyChartPt_psi, familyChartPt_psi]
      have hact := congrArg (familyChartPt data hs K) hmove
      change familyChartPt data hs K (familyChartAct data hs K g y.val) =
        familyChartPt data hs K z.val at hact
      unfold familyChartAct at hact
      rw [Equiv.apply_symm_apply] at hact
      have hhelper :
          ∀ (qy qz : FamilyGWSpace data K)
            (hy : qy.2 ∈ GW.zeroLocus (dataAt data qy.1) P.homologyClass I K)
            (hz : qz.2 ∈ GW.zeroLocus (dataAt data qz.1) P.homologyClass I K),
            (⟨qy.1,
              @HSMul.hSMul (GW.ThickenedMap.Gamma (GW.FinFam (dataAt data qy.1) K))
                (GW.GWSpace (dataAt data qy.1) P.homologyClass K)
                (GW.GWSpace (dataAt data qy.1) P.homologyClass K) _ g qy.2⟩ :
              FamilyGWSpace data K) = qz →
            (⟨qy.1, GW.forget (hst qy.1 I K hIK) qy.2 hy⟩ : FamilyGWSpace data I) =
            (⟨qz.1, GW.forget (hst qz.1 I K hIK) qz.2 hz⟩ : FamilyGWSpace data I) := by
        rintro ⟨ty, wy⟩ ⟨tz, wz⟩ hy hz hEq
        rcases Sigma.mk.inj_iff.mp hEq with ⟨rfl, hgw⟩
        have hgw' : @HSMul.hSMul (GW.ThickenedMap.Gamma (GW.FinFam (dataAt data ty) K))
            (GW.GWSpace (dataAt data ty) P.homologyClass K)
            (GW.GWSpace (dataAt data ty) P.homologyClass K) _ g wy = wz := eq_of_heq hgw
        have hfeq : GW.forget (hst ty I K hIK) wy hy = GW.forget (hst ty I K hIK) wz hz :=
          ((hb ty I K hIK).2.2.1 wy hy wz hz).2
            ⟨g, fun k hk => congrFun hg ⟨k.val, hk⟩, hgw'⟩
        exact Sigma.ext rfl (heq_of_eq hfeq)
      exact hhelper _ _
        ((mem_extraZero_familyGW data hs h I K y.val).1 y.property)
        ((mem_extraZero_familyGW data hs h I K z.val).1 z.property) hact
  equivariant I K hIK g y := by
    apply (familyChartPt data hs I).injective
    let gy : ↥(GA.extraZero (familyGWCharts data hs h) I K) :=
      ⟨(familyGWCharts data hs h).act K g y.val,
        GA.act_mem_extraZero (familyGWCharts data hs h) g y.property⟩
    change familyChartPt data hs I (familyChartPsi data hs h hst hb I K hIK gy).val =
      familyChartPt data hs I
        (familyChartAct data hs I (GA.gammaRes (familyGWLabels data) hIK g)
          (familyChartPsi data hs h hst hb I K hIK y).val)
    rw [familyChartPt_psi]
    unfold familyChartAct
    rw [Equiv.apply_symm_apply, familyChartPt_psi]
    have hgy_pt : familyChartPt data hs K gy.val =
        ⟨(familyChartPt data hs K y.val).1,
          @HSMul.hSMul
            (GW.ThickenedMap.Gamma (GW.FinFam (dataAt data (familyChartPt data hs K y.val).1) K))
            (GW.GWSpace (dataAt data (familyChartPt data hs K y.val).1) P.homologyClass K)
            (GW.GWSpace (dataAt data (familyChartPt data hs K y.val).1) P.homologyClass K)
            _ g (familyChartPt data hs K y.val).2⟩ := by
      change familyChartPt data hs K (familyChartAct data hs K g y.val) = _
      unfold familyChartAct
      exact Equiv.apply_symm_apply _ _
    have hhelper :
        ∀ (qy qgy : FamilyGWSpace data K)
          (hy : qy.2 ∈ GW.zeroLocus (dataAt data qy.1) P.homologyClass I K)
          (hgy : qgy.2 ∈ GW.zeroLocus (dataAt data qgy.1) P.homologyClass I K),
          qgy = ⟨qy.1,
            @HSMul.hSMul
              (GW.ThickenedMap.Gamma (GW.FinFam (dataAt data qy.1) K))
              (GW.GWSpace (dataAt data qy.1) P.homologyClass K)
              (GW.GWSpace (dataAt data qy.1) P.homologyClass K)
              _ g qy.2⟩ →
          (⟨qgy.1, GW.forget (hst qgy.1 I K hIK) qgy.2 hgy⟩ : FamilyGWSpace data I) =
          (⟨qy.1,
            @HSMul.hSMul
              (GW.ThickenedMap.Gamma (GW.FinFam (dataAt data qy.1) I))
              (GW.GWSpace (dataAt data qy.1) P.homologyClass I)
              (GW.GWSpace (dataAt data qy.1) P.homologyClass I)
              _ (GA.gammaRes (familyGWLabels data) hIK g)
              (GW.forget (hst qy.1 I K hIK) qy.2 hy)⟩ : FamilyGWSpace data I) := by
      rintro ⟨ty, wy⟩ ⟨tgy, wgy⟩ hy hgy hEq
      rcases Sigma.mk.inj_iff.mp hEq with ⟨h_t, hwgy⟩
      cases h_t
      cases eq_of_heq hwgy
      exact Sigma.ext rfl (heq_of_eq (GW.forget_smul (hst _ I K hIK) g wy hy))
    exact hhelper _ _
      ((mem_extraZero_familyGW data hs h I K y.val).1 y.property)
      ((mem_extraZero_familyGW data hs h I K gy.val).1 gy.property) hgy_pt

/-- Compatibility and half-space/interior projection axioms for `familyGWCharts` of virtual
dimension `d_fam` (`= degree P + 1`). -/
structure FamilyAtlasLaws (h : FamilyChartLaws data hs τ)
    (Fp : GA.Footprints (familyGWCharts data hs h)) (d_fam : ℤ) : Prop where
  compatible : GA.Compatible Fp
  reg_open : ∀ I, IsOpen ((familyGWCharts data hs h).reg I)
  lifts : ∀ (I K : Finset Idx) (hIK : I ⊆ K) y x, GA.Foot Fp I K y x →
    x ∈ (familyGWCharts data hs h).reg I →
    y ∈ (familyGWCharts data hs h).reg K ∧
      GA.LocalProjection (familyGWCharts data hs h) d_fam I K y ∧
      ∀ g : GA.Gamma (familyGWLabels data) K,
        GA.gammaRes (familyGWLabels data) hIK g = GA.gammaOne (familyGWLabels data) I →
          (familyGWCharts data hs h).act K g y = y → g = GA.gammaOne (familyGWLabels data) K

/-- Covering of `FamilyGWSpace data ∅` by regular zeros of finite thickenings at every `t ∈ [0, 1]`. -/
def FamilyCovering (hst : FamilyForgetStable data) : Prop :=
  ∀ t : Interval, GW.Covering (dataAt data t) P.homologyClass (hst t)

omit [DecidableEq Idx] in
theorem familyCovering_of (h : FamilyChartLaws data hs τ) (hst : FamilyForgetStable data)
    (hb : FamilyForgetBijection data hst) (hf : FamilyFootLaws data hs h hst hb)
    (hcov : FamilyCovering data hst) (x : FamilyChartSpace data hs ∅) :
    ∃ (I : Finset Idx) (y : (familyGWCharts data hs h).space I),
      y ∈ (familyGWCharts data hs h).reg I ∧
        GA.Foot (familyGWFootprints data hs h hst hb hf) ∅ I y x := by
  set qx := familyChartPt data hs ∅ x with hqx
  have hx : qx.2 ∈ (Set.univ : Set (GW.GWSpace (dataAt data qx.1) P.homologyClass ∅)) :=
    Set.mem_univ _
  rw [← hcov qx.1] at hx
  unfold GW.regularImage at hx
  obtain ⟨I, hI⟩ := Set.mem_iUnion.1 hx
  obtain ⟨z, hz, he⟩ := hI
  set y : FamilyChartSpace data hs I := (familyChartPt data hs I).symm ⟨qx.1, z.val⟩
  have hy_pt : familyChartPt data hs I y = ⟨qx.1, z.val⟩ := Equiv.apply_symm_apply _ _
  have hz' : (familyChartPt data hs I y).2 ∈
      GW.zeroLocus (dataAt data (familyChartPt data hs I y).1) P.homologyClass ∅ I := by
    rw [hy_pt]
    exact z.property
  let yz : ↥(GA.extraZero (familyGWCharts data hs h) ∅ I) :=
    ⟨y, (mem_extraZero_familyGW data hs h ∅ I y).2 hz'⟩
  refine ⟨I, y, ?_, Finset.empty_subset I, yz.property, ?_⟩
  · change (familyChartPt data hs I y).2 ∈
      GW.Vertical.locus (γ (familyChartPt data hs I y).1).toTameJ P.homologyClass
        (GW.FinFam (dataAt data (familyChartPt data hs I y).1) I)
    rw [hy_pt]
    exact hz
  · apply (familyChartPt data hs ∅).injective
    change familyChartPt data hs ∅
      (familyChartPsi data hs h hst hb ∅ I (Finset.empty_subset I) yz).val =
      familyChartPt data hs ∅ x
    rw [familyChartPt_psi, ← hqx]
    have hyz_pt : familyChartPt data hs I yz.val = ⟨qx.1, z.val⟩ := hy_pt
    have hhelper :
        ∀ (q0 : FamilyGWSpace data ∅)
          (qy : FamilyGWSpace data I)
          (w : GW.GWSpace (dataAt data q0.1) P.homologyClass I)
          (hzy : qy.2 ∈ GW.zeroLocus (dataAt data qy.1) P.homologyClass ∅ I),
          qy = ⟨q0.1, w⟩ →
          (∀ hzw : w ∈ GW.zeroLocus (dataAt data q0.1) P.homologyClass ∅ I,
            GW.forget (hst q0.1 ∅ I (Finset.empty_subset I)) w hzw = q0.2) →
          (⟨qy.1, GW.forget (hst qy.1 ∅ I (Finset.empty_subset I)) qy.2 hzy⟩ :
            FamilyGWSpace data ∅) = q0 := by
      rintro ⟨tx, wx⟩ ⟨ty, wy⟩ w hzy hEq hw
      rcases Sigma.mk.inj_iff.mp hEq with ⟨h_t, hwy⟩
      cases h_t
      cases eq_of_heq hwy
      exact Sigma.ext rfl (heq_of_eq (hw hzy))
    exact hhelper qx (familyChartPt data hs I yz.val) z.val
      ((mem_extraZero_familyGW data hs h ∅ I yz.val).1 yz.property)
      hyz_pt (fun _ => he)

/-- The assembled `GA.Atlas` with boundary `{t = 0} ⊔ {t = 1}` of virtual dimension `d_fam`
(`= degree P + 1`) on `FamilyChartSpace data hs ∅`. -/
def familyGWAtlas (h : FamilyChartLaws data hs τ) (hst : FamilyForgetStable data)
    (hb : FamilyForgetBijection data hst) (hf : FamilyFootLaws data hs h hst hb) (d_fam : ℤ)
    (hA : FamilyAtlasLaws data hs h (familyGWFootprints data hs h hst hb hf) d_fam)
    (hcov : FamilyCovering data hst)
    (hcompact : @CompactSpace _ (familyChartTop data hs τ ∅)) :
    @GA.Atlas (FamilyChartSpace data hs ∅) (familyChartTop data hs τ ∅) hcompact (h.t2 ∅)
      Idx _ d_fam :=
  letI := familyChartTop data hs τ ∅
  haveI := hcompact
  haveI := h.t2 ∅
  { lab := familyGWLabels data
    charts := familyGWCharts data hs h
    transitions := familyGWFootprints data hs h hst hb hf
    base := Homeomorph.refl _
    compatible := hA.compatible
    reg_open := hA.reg_open
    lifts := hA.lifts
    covering := fun x => familyCovering_of data hs h hst hb hf hcov x }

omit [DecidableEq Idx] in
/-- Parameterized Gromov×parameter topology predicate on `FamilyGWSpace data I`:
for `I ≠ ∅`, `τ I` is induced by `(t, imageOf y, sAll y)` in `[0, 1] × Hausdorff(C_I × X) × E_I`;
for `I = ∅`, `τ ∅` presents `PresentsFamilyGromov P γ D`. -/
def FamilyTopologyFor (D : GW.GraphMetrics P.X.space) (I : Finset Idx)
    (τI : TopologicalSpace (FamilyGWSpace data I)) : Prop :=
  (Nonempty ↥I →
    ∃ gm : AN.GraphMetric (∀ i : ↥I, (data i.val).family.C) P.X.space,
      τI =
        TopologicalSpace.induced (fun q : FamilyGWSpace data I => q.1) inferInstance ⊓
        TopologicalSpace.induced
          (fun q : FamilyGWSpace data I =>
            (GW.imageOf (J := (γ q.1).toTameJ) (β := P.homologyClass)
              (α := GW.FinFam (dataAt data q.1) I) q.2 :
              Set ((∀ i : ↥I, (data i.val).family.C) × P.X.space)))
          gm.hausdorffTopology ⊓
        TopologicalSpace.induced
          (fun q : FamilyGWSpace data I =>
            (GW.sAll (J := (γ q.1).toTameJ) (β := P.homologyClass)
              (α := GW.FinFam (dataAt data q.1) I) q.2 :
              ∀ i : ↥I, (data i.val).obstruction.E))
          (@Pi.topologicalSpace ↥I (fun i => (data i.val).obstruction.E)
            (fun i => moduleTopology ℝ (data i.val).obstruction.E))) ∧
  (∀ h_emp : IsEmpty ↥I,
    letI := h_emp
    PresentsFamilyGromov P γ D
      (TopologicalSpace.coinduced
        (fun q : FamilyGWSpace data I => (⟨q.1, GW.emptyEquiv q.2⟩ : FamilyMapSpace P γ)) τI))

end SmallCharts
end FamilyAtlasConstruction

/-! ### Equivariant chart-by-chart matching, endpoint restrictions, and boundary orientations -/

/-- Equivariant chart-by-chart matching data `(eΓ, eE, φ)` identifying
`A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1)` on a covering subatlas
`S ⊆ familyLabels P γ` with the concrete parameterized implicit atlas `familyGWAtlas`, including
spaces, `Γ_I`-actions, Kuranishi coordinates, footprints, regular loci, boundaries
`∂M_I = {t = 0} ⊔ {t = 1}`, and forgetful transition maps `ψ_{IK}`. -/
def MatchesFamilyGWData (P : Input) (γ : Interval → Tame P.X)
    [DecidableEq (familyLabels P γ)]
    [CompactSpace (family P γ)] [T2Space (family P γ)]
    (A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1))
    (atlas : GW.ThickeningAtlas) (S : Set (familyLabels P γ))
    (data : ↥S → FamilyThickeningDatum P γ atlas)
    (τ : ∀ I : Finset ↥S, TopologicalSpace (FamilyGWSpace data I))
    (hs : ∀ I : Finset ↥S, Small.{0} (FamilyGWSpace data I))
    (h : FamilyChartLaws data hs τ)
    (hst : FamilyForgetStable data)
    (hb : FamilyForgetBijection data hst)
    (hf : FamilyFootLaws data hs h hst hb)
    (hA : FamilyAtlasLaws data hs h (familyGWFootprints data hs h hst hb hf) (degree P + 1))
    (hcompact : @CompactSpace _ (familyChartTop data hs τ ∅))
    (hcov : FamilyCovering data hst)
    (eΓ : ∀ α : ↥S, A.lab.Γ α.val ≃* (familyGWLabels data).Γ α)
    (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] (familyGWLabels data).E α)
    (φ : ∀ I : Finset ↥S,
      letI := familyChartTop data hs τ ∅
      haveI := hcompact
      haveI := h.t2 ∅
      let FGWA := familyGWAtlas data hs h hst hb hf (degree P + 1) hA hcov hcompact
      A.charts.space (I.map ⟨Subtype.val, Subtype.val_injective⟩) ≃ₜ FGWA.charts.space I) :
    Prop :=
  letI := familyChartTop data hs τ ∅
  haveI := hcompact
  haveI := h.t2 ∅
  let FGWA := familyGWAtlas data hs h hst hb hf (degree P + 1) hA hcov hcompact
  let emb : ↥S ↪ familyLabels P γ := ⟨Subtype.val, Subtype.val_injective⟩
  (∀ (α : ↥S) (g : A.lab.Γ α.val) (v : A.lab.E α.val),
    eE α (A.lab.ρ α.val g v) = FGWA.lab.ρ α (eΓ α g) (eE α v)) ∧
  (∀ y : family P γ,
    familyChartToMap data hs (FGWA.base.symm (φ ∅ (A.base y))) = familyPt P γ y) ∧
  (∀ (I : Finset ↥S) (g : GA.Gamma A.lab (I.map emb)) (y : A.charts.space (I.map emb)),
    φ I (A.charts.act (I.map emb) g y) =
      FGWA.charts.act I
        (fun a : ↥I => eΓ a.val (g ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩))
        (φ I y)) ∧
  (∀ (I : Finset ↥S) (a : ↥I) (y : A.charts.space (I.map emb)),
    eE a.val (A.charts.coord (I.map emb)
        ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩ y) =
      FGWA.charts.coord I a (φ I y)) ∧
  (∀ (I K : Finset ↥S), I ⊆ K →
    φ I '' A.charts.foot (I.map emb) (K.map emb) = FGWA.charts.foot I K) ∧
  (∀ (I : Finset ↥S), φ I '' A.charts.reg (I.map emb) = FGWA.charts.reg I) ∧
  (∀ (I : Finset ↥S), φ I '' A.charts.bd (I.map emb) = FGWA.charts.bd I) ∧
  (∀ (I K : Finset ↥S) (hIK : I ⊆ K)
    (y : ↥(GA.extraZero A.charts (I.map emb) (K.map emb)))
    (y' : ↥(GA.extraZero FGWA.charts I K)),
    φ K y.val = y'.val →
      φ I (A.transitions.psi (I.map emb) (K.map emb) (Finset.map_subset_map.mpr hIK) y).val =
        (FGWA.transitions.psi I K hIK y').val)

private def castFamilyLabE {ι : Type} (L : GA.Labels.{0, 0} ι) {a b : ι} (h : a = b) :
    L.E a ≃ₗ[ℝ] L.E b := by
  subst h
  exact LinearEquiv.refl ℝ _

/-- Linear equivalence transporting `M.E` of a vertical regularity model `M` at time `t` to the
obstruction space `GA.E A.lab (I.map emb)` of the parameterized atlas `A`. -/
def familyModelObsEquiv {P : Input} {γ : Interval → Tame P.X}
    [DecidableEq (familyLabels P γ)]
    [CompactSpace (family P γ)] [T2Space (family P γ)]
    {A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1)}
    {atlas : GW.ThickeningAtlas} {S : Set (familyLabels P γ)}
    {data : ↥S → FamilyThickeningDatum P γ atlas}
    (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] (familyGWLabels data).E α)
    (t : Interval) (I : Finset ↥S)
    {a : GW.ThickenedMap (γ t).toTameJ P.homologyClass (GW.FinFam (dataAt data t) I)}
    {k : ℕ} {p : ℝ} (M : GW.Vertical.Model a k p) :
    M.E ≃ₗ[ℝ] GA.E A.lab (I.map ⟨Subtype.val, Subtype.val_injective⟩) :=
  let emb : ↥S ↪ familyLabels P γ := ⟨Subtype.val, Subtype.val_injective⟩
  M.coeff.trans
    { toFun := fun c x =>
        let hx := Finset.mem_map.mp x.property
        castFamilyLabE A.lab hx.choose_spec.2
          ((eE hx.choose).symm
            ((data hx.choose).obstruction.coords (c ⟨hx.choose, hx.choose_spec.1⟩)))
      invFun := fun v a =>
        (data a.val).obstruction.coords.symm
          (eE a.val (v ⟨emb a.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩))
      left_inv := fun c => by
        funext a
        rcases a with ⟨a, ha⟩
        dsimp only
        set hmem := Finset.mem_map.mp (Finset.mem_map.mpr ⟨a, ha, rfl⟩ :
          emb a ∈ I.map emb)
        have hch : hmem.choose = a := Subtype.ext hmem.choose_spec.2
        have hval : castFamilyLabE A.lab hmem.choose_spec.2
            ((eE hmem.choose).symm ((data hmem.choose).obstruction.coords
              (c ⟨hmem.choose, hmem.choose_spec.1⟩))) =
          (eE a).symm ((data a).obstruction.coords (c ⟨a, ha⟩)) := by
          generalize hmem.choose_spec.1 = h1
          generalize hmem.choose_spec.2 = h2
          generalize hmem.choose = b at h1 h2 hch ⊢
          subst hch
          rfl
        rw [hval]
        simp
      right_inv := fun v => by
        funext x
        rcases x with ⟨x, hxmem⟩
        dsimp only
        set hmem := Finset.mem_map.mp hxmem
        have hstep : (data hmem.choose).obstruction.coords
            ((data hmem.choose).obstruction.coords.symm
              (eE hmem.choose (v ⟨emb hmem.choose,
                Finset.mem_map.mpr ⟨hmem.choose, hmem.choose_spec.1, rfl⟩⟩))) =
            eE hmem.choose (v ⟨emb hmem.choose,
              Finset.mem_map.mpr ⟨hmem.choose, hmem.choose_spec.1, rfl⟩⟩) := by
          simp
        rw [hstep, LinearEquiv.symm_apply_apply]
        generalize hmem.choose_spec.2 = h2
        generalize (Finset.mem_map.mpr ⟨hmem.choose, hmem.choose_spec.1, rfl⟩) = hm
        generalize emb hmem.choose = y at h2 hm ⊢
        subst h2
        rfl
      map_add' := fun _ _ => by
        funext x
        dsimp only
        simp [map_add]
      map_smul' := fun _ _ => by
        funext x
        dsimp only
        simp [map_smul] }

/-- **Endpoint restriction and signed boundary orientation** (Pardon Def. 3.2.3, Lemma 5.2.3,
Remark 4.4.1, and Lemma 9.3.2, pp. 33, 42–43, 100) at a boundary endpoint `t_end ∈ {lo, hi}` with
boundary orientation sign `sign ∈ {+1, -1}` (`sign = -1` at `t_end = lo`, `sign = +1` at
`t_end = hi`):
1. The clopen `t_end`-component `{y ∈ A.charts.bd (I.map emb) | time(φ I y) = t_end}` of the
   boundary charts `(GA.boundaryCharts A).space (I.map emb)` is homeomorphic via `φ_end I` to the
   fixed-time GW07 chart space `(GW.gwAtlas (dataAt data t_end) ...).charts.space I`, matching
   `Γ_I`-actions, Kuranishi coordinates, footprints, regular loci, forgetful transitions `ψ_{IK}`,
   and base map `(ι_end : maps P (γ t_end) → family P γ)`, where `(dataAt data t_end)` satisfies
   the full GW07 `ChartLaws`, `FootLaws`, `AtlasLaws`, `Covering`, and `Vertical.RegularityPackage`
   at virtual dimension `degree P` (`= (degree P + 1) - 1`).
2. At every smooth regular boundary point `y' ∈ (GA.boundaryAtlas A hbd).Regular (I.map emb)` lying
   over `x_end : maps P (γ t_end)` with `x_bd = ⟨ι_end x_end, ...⟩ ∈ A.boundary`, the boundary
   chart identification `eb` applied to the induced boundary germ
   `GA.boundaryFiber A hbd O Obd e he eb heb x_bd (orientationUnitGerm O θ x_bd.val)` equals
   `(sign * ε : ℚ) • ψ_* c_T` (where `ε ∈ {+1, -1}` is Prop. 9.2.6(iii)'s canonical complex
   orientation sign of the fiber `(C, u)` at `J_{t_end}`).
   In particular, `sign = +1` at `t = 1` (`hi`) gives the positive complex orientation on the
   `t = 1` boundary component, and `sign = -1` at `t = 0` (`lo`) gives the negative (reversed)
   complex orientation on the `t = 0` boundary component! -/
def EndpointBoundaryMatchesGW (sign : ℤ) (P : Input) (γ : Interval → Tame P.X)
    [DecidableEq (familyLabels P γ)]
    [CompactSpace (family P γ)] [T2Space (family P γ)]
    (A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1))
    (hbd : GA.BoundaryRestrictionValid A)
    (O : GA.OrientationSystem (family P γ) ℚ)
    (Obd : GA.OrientationSystem ↥A.boundary ℚ)
    (e : GA.ChartIdentification A ℚ O) (he : GA.CompatibleIdentification A ℚ O e)
    (eb : GA.ChartIdentification (GA.boundaryAtlas A hbd) ℚ Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hbd) ℚ Obd eb)
    (θ : (HA.constantOpen (X := family P γ) (ModuleCat.of ℚ ℚ)).diagram ≅
      O.openModule.diagram)
    (D : GW.GraphMetrics P.X.space)
    (atlas : GW.ThickeningAtlas) (S : Set (familyLabels P γ))
    (data : ↥S → FamilyThickeningDatum P γ atlas)
    (τ_fam : ∀ I : Finset ↥S, TopologicalSpace (FamilyGWSpace data I))
    (hs_fam : ∀ I : Finset ↥S, Small.{0} (FamilyGWSpace data I))
    (h_fam : FamilyChartLaws data hs_fam τ_fam)
    (hst_fam : FamilyForgetStable data)
    (hb_fam : FamilyForgetBijection data hst_fam)
    (hf_fam : FamilyFootLaws data hs_fam h_fam hst_fam hb_fam)
    (hA_fam : FamilyAtlasLaws data hs_fam h_fam
      (familyGWFootprints data hs_fam h_fam hst_fam hb_fam hf_fam) (degree P + 1))
    (hcompact_fam : @CompactSpace _ (familyChartTop data hs_fam τ_fam ∅))
    (hcov_fam : FamilyCovering data hst_fam)
    (eΓ : ∀ α : ↥S, A.lab.Γ α.val ≃* (familyGWLabels data).Γ α)
    (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] (familyGWLabels data).E α)
    (φ_fam : ∀ I : Finset ↥S,
      letI := familyChartTop data hs_fam τ_fam ∅
      haveI := hcompact_fam
      haveI := h_fam.t2 ∅
      let FGWA := familyGWAtlas data hs_fam h_fam hst_fam hb_fam hf_fam (degree P + 1)
        hA_fam hcov_fam hcompact_fam
      A.charts.space (I.map ⟨Subtype.val, Subtype.val_injective⟩) ≃ₜ FGWA.charts.space I)
    (t_end : Interval)
    (ι_end : C(maps P (γ t_end), family P γ)) : Prop :=
  let emb : ↥S ↪ familyLabels P γ := ⟨Subtype.val, Subtype.val_injective⟩
  let d_end := dataAt data t_end
  let AB := GA.boundaryAtlas A hbd
  (sign = 1 ∨ sign = -1) ∧
  CompactSpace (maps P (γ t_end)) ∧
  T2Space (maps P (γ t_end)) ∧
  GW.FirstChernNumber (γ t_end).toTameJ P.homologyClass (cOnePair P) ∧
  (∀ x : maps P (γ t_end), ι_end x ∈ A.boundary) ∧
  IsClopen {x : ↥A.boundary | x.val ∈ Set.range ι_end} ∧
  ∃ (τ_end : ∀ I : Finset ↥S, TopologicalSpace (GW.GWSpace d_end P.homologyClass I))
    (hs_end : ∀ I : Finset ↥S, Small.{0} (GW.GWSpace d_end P.homologyClass I))
    (h_end : GW.ChartLaws d_end P.homologyClass hs_end τ_end)
    (hf_end : GW.FootLaws d_end P.homologyClass hs_end h_end (hst_fam t_end) (hb_fam t_end))
    (hA_end : GW.AtlasLaws d_end P.homologyClass hs_end h_end
      (GW.gwFootprints d_end P.homologyClass hs_end h_end (hst_fam t_end) (hb_fam t_end) hf_end)
      (degree P))
    (hcompact_end : @CompactSpace _ (GW.chartTop d_end P.homologyClass hs_end τ_end ∅)),
    letI := GW.chartTop d_end P.homologyClass hs_end τ_end ∅
    haveI := hcompact_end
    haveI := h_end.t2 ∅
    let GWA := GW.gwAtlas d_end P.homologyClass hs_end h_end (hst_fam t_end) (hb_fam t_end)
      hf_end (degree P) hA_end (hcov_fam t_end) hcompact_end
    (∀ I, GW.Vertical.TopologyFor D (τ_end I)) ∧
    GW.Vertical.RegularityPackage d_end P.homologyClass D ∧
    (∀ I : Finset ↥S, GW.Vertical.OpenOriented (τ_end I) (cOnePair P)) ∧
    ∃ (φ_end : ∀ I : Finset ↥S,
        {y : AB.charts.space (I.map emb) //
          (familyChartPt data hs_fam I (φ_fam I y.val)).1 = t_end} ≃ₜ GWA.charts.space I),
      (∀ (I : Finset ↥S),
        IsClopen {y : AB.charts.space (I.map emb) |
          (familyChartPt data hs_fam I (φ_fam I y.val)).1 = t_end}) ∧
      (∀ (I : Finset ↥S)
        (y : {y : AB.charts.space (I.map emb) //
          (familyChartPt data hs_fam I (φ_fam I y.val)).1 = t_end}),
        (⟨t_end, GW.chartPt d_end P.homologyClass hs_end I (φ_end I y)⟩ :
          FamilyGWSpace data I) =
          familyChartPt data hs_fam I (φ_fam I y.val.val)) ∧
      (∀ x : maps P (γ t_end),
        ∃ hx_bd : ι_end x ∈ A.boundary,
          ∃ h_time : (familyChartPt data hs_fam ∅
              (φ_fam ∅ (AB.base ⟨ι_end x, hx_bd⟩).val)).1 = t_end,
            GW.chartToStableMap d_end hs_end
              (GWA.base.symm (φ_end ∅ ⟨AB.base ⟨ι_end x, hx_bd⟩, h_time⟩)) =
              (equivShrink (GW.StableMapSpace (γ t_end).toTameJ P.homologyClass P.g P.n)).symm x) ∧
      (∀ (I : Finset ↥S) (g : GA.Gamma AB.lab (I.map emb))
        (y : {y : AB.charts.space (I.map emb) //
          (familyChartPt data hs_fam I (φ_fam I y.val)).1 = t_end})
        (hy_act : (familyChartPt data hs_fam I
          (φ_fam I (AB.charts.act (I.map emb) g y.val).val)).1 = t_end),
        φ_end I ⟨AB.charts.act (I.map emb) g y.val, hy_act⟩ =
          GWA.charts.act I
            (fun a : ↥I => eΓ a.val (g ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩))
            (φ_end I y)) ∧
      (∀ (I : Finset ↥S) (a : ↥I)
        (y : {y : AB.charts.space (I.map emb) //
          (familyChartPt data hs_fam I (φ_fam I y.val)).1 = t_end}),
        eE a.val (AB.charts.coord (I.map emb)
            ⟨a.val.val, Finset.mem_map.mpr ⟨a.val, a.property, rfl⟩⟩ y.val) =
          GWA.charts.coord I a (φ_end I y)) ∧
      (∀ (I K : Finset ↥S), I ⊆ K →
        (φ_end I) '' {y | y.val ∈ AB.charts.foot (I.map emb) (K.map emb)} =
          GWA.charts.foot I K) ∧
      (∀ (I : Finset ↥S),
        (φ_end I) '' {y | y.val ∈ AB.charts.reg (I.map emb)} = GWA.charts.reg I) ∧
      -- Signed boundary orientation normalization on `(GA.boundaryAtlas A hbd, Obd, eb)`
      -- induced from `(A, O, e, θ)` via `GA.boundaryFiber`:
      (∀ (I : Finset ↥S) (x_end : maps P (γ t_end)) (hx_bd : ι_end x_end ∈ A.boundary)
        (y' : AB.Regular (I.map emb))
        (hfoot : GA.Foot AB.transitions ∅ (I.map emb) y'.val (AB.base ⟨ι_end x_end, hx_bd⟩))
        (hy_time : (familyChartPt data hs_fam I (φ_fam I y'.val.val)).1 = t_end),
        let y_gw : GW.GWSpace d_end P.homologyClass I :=
          GW.chartPt d_end P.homologyClass hs_end I (φ_end I ⟨y'.val, hy_time⟩)
        let hnotbd_ab : y'.val ∉ AB.charts.bd (I.map emb) := fun h => h
        ∀ (a : GW.StableThickened (γ t_end).toTameJ P.homologyClass (GW.FinFam d_end I)),
          a.classOf = y_gw → a.val.domain.curve.nodes = ∅ →
          ∃ (Sl : GW.Vertical.Slice a.val) (k : ℕ) (p : ℝ)
            (M : GW.Vertical.Model a.val k p) (b : GW.Vertical.Chart M),
            Sl.Assembled ∧ Sl.Moving b ∧
            let D_v : M.U →L[ℝ] M.Y :=
              (fderiv ℝ b.F b.center).comp (ContinuousLinearMap.inl ℝ M.U M.E)
            let Λ_E : M.E →ₗ[ℝ] M.Y :=
              (fderiv ℝ b.F b.center).toLinearMap.comp (LinearMap.inr ℝ M.U M.E)
            ∃ (J_U : M.U →L[ℝ] M.U) (J_Y : M.Y →L[ℝ] M.Y),
              (∀ v z, M.ξ (J_U v) z = (γ t_end).toTameJ.ac.endo (a.val.u z) (M.ξ v z)) ∧
              (∀ w z u, M.η (J_Y w) z u =
                (γ t_end).toTameJ.ac.endo (a.val.u (a.val.domain.curve.ν z)) (M.η w z u)) ∧
              let D_vC : M.U →L[ℝ] M.Y := (1 / 2 : ℝ) • (D_v - J_Y.comp (D_v.comp J_U))
              ∃ (hDv : EL.fredholmCondition D_v) (hDvC : EL.fredholmCondition D_vC)
                (hsurj : Function.Surjective (EL.stabilizedValue D_v Λ_E))
                (γ_path : Path (⟨D_vC, hDvC⟩ : EL.FamilyDet.Locus M.U M.Y) ⟨D_v, hDv⟩)
                (o_C : EL.fredholmOrientation D_vC) (o_vert : EL.fredholmOrientation D_v),
                (∀ s, (γ_path s).val = EL.FamilyDet.straight D_vC D_v s) ∧
                EL.FamilyDet.Lifted γ_path o_C o_vert ∧
                (letI : FiniteDimensional ℝ (EL.operatorKernel D_vC) := hDvC.2.1
                 letI : FiniteDimensional ℝ (EL.operatorCokernel D_vC) := hDvC.2.2
                 ∃ (J_ker : EL.operatorKernel D_vC →ₗ[ℝ] EL.operatorKernel D_vC)
                   (J_coker : EL.operatorCokernel D_vC →ₗ[ℝ] EL.operatorCokernel D_vC),
                   (∀ v, (J_ker v).val = J_U v.val) ∧
                   (∀ w, J_coker ((LinearMap.range D_vC.toLinearMap).mkQ w) =
                     (LinearMap.range D_vC.toLinearMap).mkQ (J_Y w)) ∧
                   ∀ (f_ker : EL.DetFrame.Frame (EL.operatorKernel D_vC))
                     (f_coker : EL.DetFrame.Frame (EL.operatorCokernel D_vC)),
                     IsComplexFrame J_ker f_ker → IsComplexFrame J_coker f_coker →
                     o_C.val ((EL.DetFrame.coord f_ker f_coker).symm 1) = 1) ∧
                letI : FiniteDimensional ℝ (EL.stabilizedKernel D_v Λ_E) :=
                  EL.stabilized_finite D_v Λ_E hDv
                let m := GA.regDim AB (I.map emb)
                let dB := Module.finrank ℝ (DM.BaseModel P.g (P.n + Sl.stab.ℓ))
                let K_inc : Submodule ℝ (EL.stabilizedKernel D_v Λ_E) :=
                  { carrier := {w | ∀ i, M.ξ w.val.2 (Sl.stab.y i) ∈
                      Sl.stab.D.tangent (a.val.u (Sl.stab.y i))}
                    zero_mem' := fun i => by simp
                    add_mem' := fun {w₁ w₂} h₁ h₂ i => by
                      simpa using (Sl.stab.D.tangent (a.val.u (Sl.stab.y i))).add_mem (h₁ i) (h₂ i)
                    smul_mem' := fun r {w} hw i => by
                      simpa using (Sl.stab.D.tangent (a.val.u (Sl.stab.y i))).smul_mem r (hw i) }
                ∃ (hdim : dB + Module.finrank ℝ K_inc = m)
                  (f_B : EL.DetFrame.Frame (DM.BaseModel P.g (P.n + Sl.stab.ℓ)))
                  (f_inc : EL.DetFrame.Frame K_inc)
                  (f_K : EL.DetFrame.Frame (EL.stabilizedKernel D_v Λ_E))
                  (f_E : EL.DetFrame.Frame M.E),
                  IsComplexFrame
                    ({ toFun := fun v => (Complex.I : ℂ) • v
                       map_add' := fun _ _ => smul_add _ _ _
                       map_smul' := fun r v => by
                         change (Complex.I : ℂ) • (r • v) = r • ((Complex.I : ℂ) • v)
                         rw [smul_comm] } :
                      DM.BaseModel P.g (P.n + Sl.stab.ℓ) →ₗ[ℝ]
                        DM.BaseModel P.g (P.n + Sl.stab.ℓ))
                    f_B ∧
                  (∀ j : Fin (Module.finrank ℝ K_inc),
                    f_K ⟨j.val, by
                      have hle : Module.finrank ℝ K_inc ≤
                          Module.finrank ℝ (EL.stabilizedKernel D_v Λ_E) :=
                        Submodule.finrank_le K_inc
                      omega⟩ = (f_inc j).val) ∧
                  (∃ (rN : ℕ)
                    (hrN : Module.finrank ℝ (EL.stabilizedKernel D_v Λ_E) =
                      Module.finrank ℝ K_inc + 2 * rN),
                    ∀ kN : Fin rN, ∀ i : Fin Sl.stab.ℓ,
                      M.ξ (f_K ⟨Module.finrank ℝ K_inc + 2 * kN.val + 1, by omega⟩).val.2
                          (Sl.stab.y i) -
                        (γ t_end).toTameJ.ac.endo (a.val.u (Sl.stab.y i))
                          (M.ξ (f_K ⟨Module.finrank ℝ K_inc + 2 * kN.val, by omega⟩).val.2
                            (Sl.stab.y i)) ∈
                        Sl.stab.D.tangent (a.val.u (Sl.stab.y i))) ∧
                  ∃ (hcmp : Sl.center.IsModuliPoint Sl.input)
                    (U_sl : Set Sl.Solutions) (V_sl : Set (GW.GWSpace d_end P.homologyClass I))
                    (_hUo : IsOpen U_sl) (_hVo : @IsOpen _ (τ_end I) V_sl)
                    (hc_sl : (⟨Sl.center, hcmp⟩ : Sl.Solutions) ∈ U_sl)
                    (f_cmp : letI := τ_end I; ↥U_sl ≃ₜ ↥V_sl),
                    (f_cmp ⟨⟨Sl.center, hcmp⟩, hc_sl⟩).val = y_gw ∧
                    (∀ z : ↥U_sl, Sl.Same z.val (f_cmp z).val) ∧
                    ∃ (ψ : C(EuclideanSpace ℝ (Fin m), AB.Regular (I.map emb)))
                      (_hψ0 : ψ 0 = y')
                      (hψ_maps : Set.MapsTo ψ ({0}ᶜ) ({y'}ᶜ))
                      (hψ_time : ∀ v,
                        (familyChartPt data hs_fam I (φ_fam I (ψ v).val.val)).1 = t_end)
                      (κ_B : EuclideanSpace ℝ (Fin m) → DM.BaseModel P.g (P.n + Sl.stab.ℓ))
                      (κ_U : EuclideanSpace ℝ (Fin (Module.finrank ℝ K_inc)) → M.U)
                      (κ_E : EuclideanSpace ℝ (Fin (Module.finrank ℝ K_inc)) → M.E),
                      DifferentiableAt ℝ κ_B 0 ∧
                      DifferentiableAt ℝ κ_U 0 ∧
                      DifferentiableAt ℝ κ_E 0 ∧
                      (∀ j : Fin dB,
                        fderiv ℝ κ_B 0 (EuclideanSpace.basisFun (Fin m) ℝ ⟨j.val, by omega⟩) =
                          f_B j) ∧
                      (∀ j : Fin (Module.finrank ℝ K_inc),
                        fderiv ℝ κ_B 0 (EuclideanSpace.basisFun (Fin m) ℝ ⟨dB + j.val, by omega⟩) =
                          0) ∧
                      (∀ j : Fin (Module.finrank ℝ K_inc),
                        (fderiv ℝ κ_E 0 (EuclideanSpace.basisFun (Fin (Module.finrank ℝ K_inc)) ℝ j),
                         fderiv ℝ κ_U 0 (EuclideanSpace.basisFun (Fin (Module.finrank ℝ K_inc)) ℝ j)) =
                          (f_inc j).val.val) ∧
                      (∀ᶠ v in nhds (0 : EuclideanSpace ℝ (Fin m)),
                        ∃ hv : GW.chartPt d_end P.homologyClass hs_end I
                            (φ_end I ⟨(ψ v).val, hψ_time v⟩) ∈ V_sl,
                          chartAt (DM.BaseModel P.g (P.n + Sl.stab.ℓ)) Sl.s
                            (f_cmp.symm ⟨GW.chartPt d_end P.homologyClass hs_end I
                              (φ_end I ⟨(ψ v).val, hψ_time v⟩), hv⟩).val.val.base = κ_B v) ∧
                      (∀ᶠ w in nhds (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ K_inc))),
                        let v : EuclideanSpace ℝ (Fin m) :=
                          (WithLp.equiv 2 (Fin m → ℝ)).symm fun idx =>
                            if hidx : dB ≤ idx.val then w ⟨idx.val - dB, by omega⟩ else 0
                        ∃ hv : GW.chartPt d_end P.homologyClass hs_end I
                            (φ_end I ⟨(ψ v).val, hψ_time v⟩) ∈ V_sl,
                          let t_sl := (f_cmp.symm
                            ⟨GW.chartPt d_end P.homologyClass hs_end I
                              (φ_end I ⟨(ψ v).val, hψ_time v⟩), hv⟩).val.val
                          ∃ htb : t_sl.base = Sl.s,
                            Sl.coeff t_sl.param = M.coeff (κ_E w) ∧
                            ∀ z, t_sl.map (htb.symm ▸ Sl.P.realise Sl.s (Sl.iso.hom z)) =
                              b.toCoordinates.exp (a.val.u z) (M.ξ (κ_U w) z)) ∧
                      let ε : ℤ :=
                        o_vert.val ((EL.stabilizationChart D_v Λ_E hDv hsurj).symm
                          ((EL.DetFrame.coord f_K f_E).symm 1))
                      let germ_bd : ↥(Obd.fiber ⟨ι_end x_end, hx_bd⟩) :=
                        GA.boundaryFiber A hbd O Obd e he eb heb ⟨ι_end x_end, hx_bd⟩
                          (orientationUnitGerm O θ (ι_end x_end))
                      ∃ (c_E : GA.ObsLine AB.lab (I.map emb) ℚ)
                        (c_T : (HA.singularPair ℚ
                          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m)))).homology m),
                        IsBasisLocalClass (EuclideanSpace.basisFun (Fin m) ℝ).toBasis c_T ∧
                        (∃ (hdimE : Module.finrank ℝ M.E = GA.dimE A.lab (I.map emb)),
                          IsBasisLocalClass
                            ((f_E.map (familyModelObsEquiv (A := A) eE t_end I M)).reindex
                              (finCongr hdimE)) c_E) ∧
                        (eqToHom (GA.chartLine_of_not_bd AB (I.map emb) y' hnotbd_ab ℚ)).hom
                          (eb (I.map emb) ⟨ι_end x_end, hx_bd⟩ y' hfoot germ_bd c_E) =
                          ((sign * ε : ℤ) : ℚ) •
                            (HomologicalComplex.homologyMap
                              (HA.pairMap ℚ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin m)))
                                ({y'}ᶜ : Set (AB.Regular (I.map emb))) ψ hψ_maps) m).hom c_T)

/-- **Full geometric realization of the parameterized implicit atlas with boundary**
(`familyRealization`, Pardon Lemma 9.3.2 & §§5.2, 9.3, pp. 42–43, 100):
Given `P : Input`, `γ : Interval → Tame P.X`, a compact Hausdorff space `family P γ`,
an implicit atlas `A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1)`, endpoint maps
`i : C(maps P (γ lo), family P γ)` and `j : C(maps P (γ hi), family P γ)`, and an extended
stabilization-evaluation map `f : C(family P γ, destination P)`:

1. **Smoothness & Actual Gromov Topology**: `smoothPath P.X γ` holds, `HasFamilyGromov P γ` holds
   (so `family P γ` carries its actual parameterized Gromov topology), `DMspace P.g P.n` is
   nonempty, `i` and `j` are closed embeddings equal pointwise to `familyFiberFun P γ lo` and
   `familyFiberFun P γ hi`, and `f = familyStEval P γ` is the actual extended stabilization-
   evaluation map `(t, [C, u]) ↦ ([st C], (u(l₀), …, u(l_{n-1})))`.
2. **Dimension `degree P + 1`, Boundary Validity & Parameterized GW Charts**:
   `A` has valid boundary restriction `hbd : GA.BoundaryRestrictionValid A` (yielding the
   `degree P`-dimensional boundaryless atlas `GA.boundaryAtlas A hbd` since
   `(degree P + 1) - 1 = degree P`), and on a covering subatlas `S ⊆ familyLabels P γ` (`CoversBy`),
   `A` matches (`MatchesFamilyGWData`) the concrete parameterized GW implicit atlas `familyGWAtlas`
   assembled from a smooth family `data : ↥S → FamilyThickeningDatum P γ atlas` with boundary
   `∂M_I = {t = 0} ⊔ {t = 1}` and `FamilyTopologyFor`.
3. **Endpoint Restrictions & Signed Boundary Orientation (`t = 1` positive `+1`, `t = 0` negative `-1`)**:
   `A` and `GA.boundaryAtlas A hbd` carry a compatible rational orientation system `(O, e)` with
   `GA.IsOrientation A ℚ O`, global trivialization isomorphism `θ : ℚ_{family P γ} ≅ O.openModule`
   nowhere vanishing on stalks, and compatible boundary orientation `(Obd, eb)` such that:
   - at **`t = hi` (`t = 1`)**, `EndpointBoundaryMatchesGW (+1)` holds along `j` (positive
     canonical complex orientation on the `t = 1` boundary component);
   - at **`t = lo` (`t = 0`)**, `EndpointBoundaryMatchesGW (-1)` holds along `i` (negative
     canonical complex orientation on the `t = 0` boundary component).

No cobordism statement (`VA.CobordismStatement`), virtual fundamental class existence, or endpoint
GW class equality is included in this definition. -/
def familyRealization (P : Input) (γ : Interval → Tame P.X)
    [DecidableEq (familyLabels P γ)]
    [CompactSpace (family P γ)] [T2Space (family P γ)]
    (A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1))
    (i : C(maps P (γ lo), family P γ))
    (j : C(maps P (γ hi), family P γ))
    (f : C(family P γ, destination P)) : Prop :=
  smoothPath P.X γ ∧
  HasFamilyGromov P γ ∧
  Nonempty (DMspace P.g P.n) ∧
  (∀ x : maps P (γ lo), i x = familyFiberFun P γ lo x) ∧
  (∀ x : maps P (γ hi), j x = familyFiberFun P γ hi x) ∧
  Topology.IsClosedEmbedding i ∧
  Topology.IsClosedEmbedding j ∧
  f = familyStEval P γ ∧
  ∃ (hbd : GA.BoundaryRestrictionValid A)
    (O : GA.OrientationSystem (family P γ) ℚ)
    (Obd : GA.OrientationSystem ↥A.boundary ℚ)
    (e : GA.ChartIdentification A ℚ O)
    (he : GA.CompatibleIdentification A ℚ O e)
    (eb : GA.ChartIdentification (GA.boundaryAtlas A hbd) ℚ Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hbd) ℚ Obd eb)
    (θ : (HA.constantOpen (X := family P γ) (ModuleCat.of ℚ ℚ)).diagram ≅
      O.openModule.diagram),
    GA.IsOrientation A ℚ O ∧
    GA.IsOrientation (GA.boundaryAtlas A hbd) ℚ Obd ∧
    (∀ (y : family P γ) (U : Opens (family P γ)) (hy : y ∈ U),
      θ.hom.app (op U) ≫ HA.openGerm O.openModule U y hy ≠ 0) ∧
    ∃ (D : GW.GraphMetrics P.X.space)
      (hD : DM.BasisLaws (familyGromovBasis P γ D)),
      FamilyGromovTests P γ D ∧
      FamilyTautologicalStatement P γ D hD ∧
      ∃ (atlas : GW.ThickeningAtlas) (S : Set (familyLabels P γ))
        (data : ↥S → FamilyThickeningDatum P γ atlas)
        (τ : ∀ I : Finset ↥S, TopologicalSpace (FamilyGWSpace data I))
        (hs : ∀ I : Finset ↥S, Small.{0} (FamilyGWSpace data I))
        (h : FamilyChartLaws data hs τ)
        (hst : FamilyForgetStable data)
        (hb : FamilyForgetBijection data hst)
        (hf : FamilyFootLaws data hs h hst hb)
        (hA : FamilyAtlasLaws data hs h (familyGWFootprints data hs h hst hb hf) (degree P + 1))
        (hcompact : @CompactSpace _ (familyChartTop data hs τ ∅))
        (hcov : FamilyCovering data hst),
        letI := familyChartTop data hs τ ∅
        haveI := hcompact
        haveI := h.t2 ∅
        let FGWA := familyGWAtlas data hs h hst hb hf (degree P + 1) hA hcov hcompact
        let emb : ↥S ↪ familyLabels P γ := ⟨Subtype.val, Subtype.val_injective⟩
        GA.CoversBy A S ∧
        (∀ α : ↥S, MatchesFamilyThickeningDatum P γ α.val.val (data α)) ∧
        (∀ I : Finset ↥S, FamilyTopologyFor data D I (τ I)) ∧
        ∃ (eΓ : ∀ α : ↥S, A.lab.Γ α.val ≃* FGWA.lab.Γ α)
          (eE : ∀ α : ↥S, A.lab.E α.val ≃ₗ[ℝ] FGWA.lab.E α)
          (φ : ∀ I : Finset ↥S, A.charts.space (I.map emb) ≃ₜ FGWA.charts.space I),
          MatchesFamilyGWData P γ A atlas S data τ hs h hst hb hf hA hcompact hcov eΓ eE φ ∧
          EndpointBoundaryMatchesGW (-1) P γ A hbd O Obd e he eb heb θ D atlas S data
            τ hs h hst hb hf hA hcompact hcov eΓ eE φ lo i ∧
          EndpointBoundaryMatchesGW 1 P γ A hbd O Obd e he eb heb θ D atlas S data
            τ hs h hst hb hf hA hcompact hcov eΓ eE φ hi j

/-! ### Oriented parameterized families, geometric cobordism, and `GWFull` (locked by `WT03`) -/

open scoped Classical in
/-- **Lemma 9.3.2 (oriented parameterized family over `γ`)**: `family P γ` carries an implicit
atlas with boundary `A` of virtual dimension `degree P + 1`, endpoint inclusions `i` (at `lo`) and
`j` (at `hi`), and an extended stabilization-evaluation map `f` realizing `familyRealization`,
whose boundary is the disjoint union `Set.range i ∪ Set.range j` and whose restriction to the two
ends recovers `stEval P (γ lo)` and `stEval P (γ hi)`. -/
def orientedFamily (P : Input) (γ : Interval → Tame P.X)
    [CompactSpace (family P γ)] [T2Space (family P γ)] : Prop :=
  ∃ (A : GA.Atlas (family P γ) (familyLabels P γ) (degree P + 1))
    (i : C(maps P (γ lo), family P γ)) (j : C(maps P (γ hi), family P γ))
    (f : C(family P γ, destination P)),
    familyRealization P γ A i j f ∧ A.boundary = Set.range i ∪ Set.range j ∧
    Disjoint (Set.range i) (Set.range j) ∧ f.comp i = stEval P (γ lo) ∧ f.comp j = stEval P (γ hi)

/-- **Lemma 9.3.2 (geometric cobordism between tame structures `J` and `K`)**: there exists a
smooth path `γ : [0, 1] → 𝒥_ω(X)` from `J` (`t = 0`) to `K` (`t = 1`) whose parameterized stable
map moduli space `family P γ` is compact Hausdorff and carries an oriented parameterized implicit
atlas (`orientedFamily P γ`). -/
def cobordism (P : Input) (J K : Tame P.X) : Prop :=
  ∃ γ : Interval → Tame P.X, smoothPath P.X γ ∧ γ lo = J ∧ γ hi = K ∧
    ∃ (k : CompactSpace (family P γ)) (t : T2Space (family P γ)), @orientedFamily P γ k t

/-- **Pardon §9.3 (Def. 9.3.1 & Lemma 9.3.2): Full Gromov–Witten Acceptance Proposition `GWFull`**.
For every Gromov–Witten input `P = (g, n, 2g + n > 2, X, β)`:
1. For every smooth `ω`-tame almost complex structure `J` on `X`, there exists a unique rational
   homology class `c ∈ H_d(M̄_{g,n} × Xⁿ; ℚ)` (`Output P`, `d = degree P`) represented
   simultaneously by the Čech dual pushforward and the Steenrod pushforward of the virtual
   fundamental class of the §9.2 implicit atlas (`IsClass P J c`);
2. For every pair of smooth `ω`-tame almost complex structures `J, K` on `X`, there exists a
   geometric parameterized implicit-atlas cobordism `cobordism P J K` over `[0, 1]`, and any
   classes `a, b ∈ Output P` represented at `J` and `K` coincide (`a = b`). -/
def GWFull : Prop :=
  ∀ P : Input, (∀ J : Tame P.X, ∃! c : Output P, IsClass P J c) ∧
    ∀ J K : Tame P.X, cobordism P J K ∧
      ∀ a b : Output P, IsClass P J a → IsClass P K b → a = b

/-! ### Complete §9 Atlas and Parameterized Family Acceptance Package -/

/-- Full §9 acceptance package retaining all §9 implicit-atlas obligations alongside `GWFull`:
1. `GW.GromovWitten` (§9.1–9.3: path connectedness of `𝒥_ω(X)`, `c₁`-pairing, Gromov compactness
   and Hausdorffness, curve families, domain stabilization, covering, vertical regularity, gluing
   orientation, Theorem 9.2.10, Def. 9.3.1, and Lemma 9.3.2);
2. `∀ P : Input, StableInputStatement P` (`WT01`: Deligne–Mumford coarse space properties,
   nonemptiness of `Tame P.X`, `FirstChernStatement`, and fixed-`J` Gromov topology + tautological
   map existence);
3. `RepresentedPushStatement` (`WT02`: existence, uniqueness, and Čech/Steenrod pushforward
   compatibility on finite-CW `destination P`);
4. Path-connectedness of `Tame X` via `smoothPath` and existence of compact Hausdorff
   `orientedFamily P γ` over every `smoothPath P.X γ`;
5. `GWFull` (closed Gromov–Witten existence, uniqueness, geometric cobordism, and
   `J`-independence). -/
def SectionNineStatement : Prop :=
  GW.GromovWitten ∧
  (∀ P : Input, StableInputStatement P) ∧
  RepresentedPushStatement ∧
  (∀ (X : ClosedTarget) (J K : Tame X),
    ∃ γ : Interval → Tame X, smoothPath X γ ∧ γ lo = J ∧ γ hi = K) ∧
  (∀ (P : Input) (γ : Interval → Tame P.X),
    smoothPath P.X γ →
      HasFamilyGromov P γ ∧
      ∃ (k : CompactSpace (family P γ)) (t : T2Space (family P γ)),
        @orientedFamily P γ k t) ∧
  GWFull

end ImplicitAtlas.Full.WT
end
