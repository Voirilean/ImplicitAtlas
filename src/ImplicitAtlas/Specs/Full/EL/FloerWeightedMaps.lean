import ImplicitAtlas.Specs.Full.EL.FloerEnds
import ImplicitAtlas.Specs.Full.EL.SobolevBundle

/-! Pardon C.1.6, C.4 and C.13.2. The cylinder uses turns, not radians.
Only the auxiliary log coordinates are smooth. Membership imposes no equation. -/
noncomputable section
namespace ImplicitAtlas.Full.EL
open ImplicitAtlas.Full.AN MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology

variable {T : FloerTarget} {p q : FloerEnd T} {k : ℕ} {δ : ℝ}

/-- A smooth local addition in a moving periodic frame. In a metric chart
`exp t v` means the exponential of `frame t v` at the orbit point. We allow
other smooth additions with the same first order normalization. All domains
are open on the periodic lift and contain the entire compact zero section. -/
structure FloerTube (p : FloerEnd T) where
  n : ℕ
  frame : ∀ t : FloerTime, (Fin n → ℝ) ≃L[ℝ] TangentSpace T.I (p.loop t)
  smoothFrame : letI := T.σ.manifold
                ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I.tangent ∞
                  (fun z : ℝ × (Fin n → ℝ) =>
                    (⟨p.loop (z.1 : FloerTime), frame (z.1 : FloerTime) z.2⟩ :
                      TangentBundle T.I T.M))
  dom : FloerTime → Set (Fin n → ℝ)
  image : FloerTime → Set T.M
  exp : FloerTime → (Fin n → ℝ) → T.M
  log : FloerTime → T.M → Fin n → ℝ
  openDom : IsOpen {z : ℝ × (Fin n → ℝ) | z.2 ∈ dom (z.1 : FloerTime)}
  openImage : IsOpen {z : ℝ × T.M | z.2 ∈ image (z.1 : FloerTime)}
  zero : ∀ t, 0 ∈ dom t
  center : ∀ t, exp t 0 = p.loop t
  exp_log : ∀ t x, x ∈ image t → log t x ∈ dom t ∧ exp t (log t x) = x
  log_exp : ∀ t v, v ∈ dom t → exp t v ∈ image t ∧ log t (exp t v) = v
  smoothExp : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin n → ℝ)) T.I ∞
    (fun z : ℝ × (Fin n → ℝ) => exp (z.1 : FloerTime) z.2)
    {z | z.2 ∈ dom (z.1 : FloerTime)}
  smoothLog : ContMDiffOn (𝓘(ℝ, ℝ).prod T.I) 𝓘(ℝ, Fin n → ℝ) ∞
    (fun z : ℝ × T.M => log (z.1 : FloerTime) z.2)
    {z | z.2 ∈ image (z.1 : FloerTime)}
  derivative : ∀ t v,
    mfderiv T.I 𝓘(ℝ, Fin n → ℝ) (log t) (p.loop t) (frame t v) = v

@[simp] theorem FloerTube.log_center (A : FloerTube p) (t : FloerTime) :
    A.log t (p.loop t) = 0 := by
  simpa only [A.center] using (A.log_exp t 0 (A.zero t)).2

/-- All derivative tests are on the *open lifted cylinder*, across every
seam. Only their squared norms are integrated on one period. -/
def FloerTailBound {n : ℕ} (k : ℕ) (δ N : ℝ) (f : PlaneCoord → Fin n → ℝ)
    (bound : ℝ≥0∞) : Prop :=
  ∃ G : Fin n → ℕ × ℕ → PlaneCoord → ℝ,
    (∀ i, ∀ ab ∈ chartMultiIndices k,
      chartWeakDerivMulti (endStrip N) ab (fun y => f y i) (G i ab) ∧
      Function.Periodic (G i ab) (planeDir 0) ∧
      AEStronglyMeasurable (G i ab) (volume.restrict (endStrip N))) ∧
    (∑ i, ∑ ab ∈ chartMultiIndices k, ∫⁻ y in endPeriod N,
      ENNReal.ofReal ((G i ab y)^2 * Real.exp (2 * δ * y 1))) < bound

/-- Bool.true is the positive end. On both sides the outward variable is
r = |s|. The negative end is reflected before differentiating. -/
def floerOrbitAt (p q : FloerEnd T) (b : Bool) : FloerEnd T := if b then p else q

def FloerCylinderMap.outward (u : FloerCylinderMap T p q) (b : Bool)
    (y : PlaneCoord) : T.M :=
  u.u ((y 0 : FloerTime), if b then y 1 else -(y 1))

def FloerCylinderMap.inTube (u : FloerCylinderMap T p q) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (N : ℝ) : Prop :=
  ∀ y : PlaneCoord, N ≤ y 1 → u.outward b y ∈ A.image (y 0 : FloerTime)

def FloerCylinderMap.logAt (u : FloerCylinderMap T p q) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (y : PlaneCoord) : Fin A.n → ℝ :=
  A.log (y 0 : FloerTime) (u.outward b y)

theorem FloerCylinderMap.exp_logAt (u : FloerCylinderMap T p q) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) {N : ℝ} (h : u.inTube b A N)
    (y : PlaneCoord) (hy : N ≤ y 1) :
    A.exp (y 0 : FloerTime) (u.logAt b A y) = u.outward b y :=
  (A.exp_log _ _ (h y hy)).2

def FloerCylinderMap.onEnd (u : FloerCylinderMap T p q) (b : Bool)
    (A : FloerTube (floerOrbitAt p q b)) (k : ℕ) (δ N : ℝ) : Prop :=
  u.inTube b A N ∧ FloerTailBound k δ N (u.logAt b A) ⊤

def FloerCylinderMap.inPatch (u : FloerCylinderMap T p q)
    (x : T.M) (V : Set PlaneCoord) : Prop :=
  Set.MapsTo (u.outward true) (closure V) (extChartAt T.I x).source

def FloerCylinderMap.coord (u : FloerCylinderMap T p q)
    (x : T.M) {n : ℕ} (e : T.E ≃L[ℝ] (Fin n → ℝ)) (y : PlaneCoord) :=
  e (extChartAt T.I x (u.outward true y))

/-- Compact cores in arbitrary target patches cover the lifted cylinder.
No condition across an artificial boundary of a fundamental domain. -/
def FloerCylinderMap.localW (u : FloerCylinderMap T p q) (k : ℕ) : Prop :=
  ∀ (x : T.M) (V : Set PlaneCoord), IsOpen V → IsCompact (closure V) →
    u.inPatch x V → ∀ (n : ℕ) (e : T.E ≃L[ℝ] (Fin n → ℝ)),
      IsChartSobolevVec V k 2 (u.coord x e)

def FloerCylinderMap.weighted (u : FloerCylinderMap T p q) (k : ℕ) (δ : ℝ) : Prop :=
  u.localW k ∧ ∀ b, ∃ (A : FloerTube (floerOrbitAt p q b)) (N : ℝ),
    0 ≤ N ∧ u.onEnd b A k δ N

def IsFloerWeightedMap (X : FloerCylinderInput) : Prop := X.map.weighted X.k X.δ

structure FloerOperatorDatum : Type 1 where
  raw : FloerCylinderInput
  weighted : IsFloerWeightedMap raw

abbrev FloerParameterFiber (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) :=
  {x : FloerOperatorDatum // x.raw.target = T ∧ HEq x.raw.p p ∧ HEq x.raw.q q ∧
    x.raw.k = k ∧ x.raw.δ = δ}

/-- Paths constant outside [-R,R], without fixing the values of J at infinity. -/
structure FloerStage (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) (R : ℕ) where
  path : FloerCylinderPath T p q
  small : path.admissible k δ
  map : FloerCylinderMap T p q
  weighted : map.weighted k δ
  left : ∀ s : ℝ, s ≤ -(R : ℝ) → path.H s = q.H ∧ path.J s = path.minus
  right : ∀ s : ℝ, (R : ℝ) ≤ s → path.H s = p.H ∧ path.J s = path.plus

variable {R : ℕ}

def FloerStage.includeData (X : FloerStage T p q k δ R) : FloerParameterFiber T p q k δ :=
  ⟨⟨⟨T, p, q, X.path, X.map, k, δ, X.small⟩, X.weighted⟩, rfl, HEq.rfl, HEq.rfl, rfl, rfl⟩

/-- Chart expressions on their extended chart target. -/
def FloerCylinderPath.hCoord (P : FloerCylinderPath T p q)
    (x : T.M) (z : (ℝ × ℝ) × T.E) : ℝ :=
  P.H z.1.2 ((extChartAt T.I x).symm z.2) (z.1.1 : FloerTime)

def FloerCylinderPath.jCoord (P : FloerCylinderPath T p q)
    (x : T.M) (v : T.E) (z : ℝ × T.E) : T.E :=
  let c := extChartAt T.I x
  let y := c.symm z.2
  mfderiv T.I 𝓘(ℝ, T.E) c y
    ((P.J z.1).endo y (mfderiv 𝓘(ℝ, T.E) T.I c.symm z.2 v))

/-- Before imposing path cutoffs we can use identical chart tests at all stages. -/
abbrev FloerPair (T : FloerTarget) (p q : FloerEnd T) :=
  FloerCylinderPath T p q × FloerCylinderMap T p q

/-- Compact-open derivative tests, bounded Sobolev patch tests, and one
weighted test on either end. The reference map is compared in the same
periodic log coordinates, never by subtracting points of M. -/
inductive FloerBasic (k : ℕ) (δ : ℝ)
    (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ) :
    Set (FloerPair T p q) → Prop
  | h (a : FloerCylinderPath T p q) (x : T.M) (j : ℕ)
      (K : Set ((ℝ × ℝ) × T.E)) (hc : IsCompact K)
      (hv : ∀ z ∈ K, z.2 ∈ (extChartAt T.I x).target) (ε : ℝ) (he : 0 < ε) :
      FloerBasic k δ tubes cut {z | ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (z.1.hCoord x) y - iteratedFDeriv ℝ j (a.hCoord x) y‖ < ε}
  | j (a : FloerCylinderPath T p q) (x : T.M) (v : T.E) (j : ℕ)
      (K : Set (ℝ × T.E)) (hc : IsCompact K)
      (hv : ∀ z ∈ K, z.2 ∈ (extChartAt T.I x).target) (ε : ℝ) (he : 0 < ε) :
      FloerBasic k δ tubes cut {z | ∀ y ∈ K,
        ‖iteratedFDeriv ℝ j (z.1.jCoord x v) y - iteratedFDeriv ℝ j (a.jCoord x v) y‖ < ε}
  | core (a : FloerCylinderMap T p q) (ha : a.weighted k δ) (x : T.M)
      (V : Set PlaneCoord) (ho : IsOpen V) (hc : IsCompact (closure V)) (h : a.inPatch x V)
      (n : ℕ) (e : T.E ≃L[ℝ] (Fin n → ℝ)) (ε : ℝ) (he : 0 < ε) :
      FloerBasic k δ tubes cut {z | z.2.inPatch x V ∧
        ∀ i, chartSobolevENorm V k 2 (fun y => z.2.coord x e y i - a.coord x e y i) <
          ENNReal.ofReal ε}
  | tail (a : FloerCylinderMap T p q) (ha : a.weighted k δ) (b : Bool)
      (A : FloerTube (floerOrbitAt p q b)) (hA : A ∈ tubes b)
      (N : ℝ) (hn : cut ≤ N) (h : a.onEnd b A k δ N) (ε : ℝ) (he : 0 < ε) :
      FloerBasic k δ tubes cut {z | z.2.inTube b A N ∧
        FloerTailBound k δ N (fun y => z.2.logAt b A y - a.logAt b A y)
          (ENNReal.ofReal (ε ^ 2))}

def FloerStage.view (a : FloerStage T p q k δ R) : FloerPair T p q :=
  (a.path, a.map)

def FloerStage.topology (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (R : ℕ) (tubes : ∀ b, Set (FloerTube (floerOrbitAt p q b))) (cut : ℝ) :
    TopologicalSpace (FloerStage T p q k δ R) :=
  TopologicalSpace.induced FloerStage.view
    (TopologicalSpace.generateFrom {s | FloerBasic k δ tubes cut s})

def FloerStage.standard (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ)
    (R : ℕ) : TopologicalSpace (FloerStage T p q k δ R) :=
  topology T p q k δ R (fun _ => Set.univ) 0

/-- Final topology over the support exhaustion. No cutoff is attached to
an element of the parameter fiber. -/
def FloerOperatorTopology (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ) :
    TopologicalSpace (FloerParameterFiber T p q k δ) :=
  ⨆ R : ℕ, TopologicalSpace.coinduced FloerStage.includeData (FloerStage.standard T p q k δ R)

theorem FloerStage.covers (x : FloerParameterFiber T p q k δ) :
    ∃ (R : ℕ) (a : FloerStage T p q k δ R), a.includeData = x := by
  rcases x with ⟨⟨⟨T', p', q', P, u, l, ε, hs⟩, hw⟩, ht, hp, hq, hk, hd⟩
  change T' = T at ht
  subst T'
  change HEq p' p at hp
  change HEq q' q at hq
  have ep := eq_of_heq hp
  have eq' := eq_of_heq hq
  subst p'
  subst q'
  change l = k at hk
  change ε = δ at hd
  subst l
  subst ε
  obtain ⟨a, ha⟩ := eventually_atBot.1 P.atMinus
  obtain ⟨b, hb⟩ := eventually_atTop.1 P.atPlus
  obtain ⟨R, hR⟩ := exists_nat_ge (max (-a) b)
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hR
  exact ⟨R, ⟨P, hs, u, hw, fun s h => ha s (by linarith), fun s h => hb s (h₂.trans h)⟩, rfl⟩

def FloerStage.enlarge {S : ℕ} (h : R ≤ S) (x : FloerStage T p q k δ R) :
    FloerStage T p q k δ S :=
  ⟨x.path, x.small, x.map, x.weighted,
    fun s hs => x.left s (hs.trans (neg_le_neg (Nat.cast_le.mpr h))),
    fun s hs => x.right s ((Nat.cast_le.mpr h).trans hs)⟩

theorem FloerStage.continuous_enlarge {S : ℕ} (h : R ≤ S) :
    @Continuous _ _ (standard T p q k δ R) (standard T p q k δ S) (enlarge h) := by
  apply continuous_iff_le_induced.mpr
  unfold standard topology
  rintro s ⟨_, ⟨U, ho, rfl⟩, rfl⟩
  exact ⟨U, ho, rfl⟩

theorem FloerStage.continuous_includeData :
    @Continuous _ _ (standard T p q k δ R) (FloerOperatorTopology T p q k δ) includeData :=
  continuous_iff_coinduced_le.mpr (le_iSup
    (fun S : ℕ => TopologicalSpace.coinduced includeData (standard T p q k δ S)) R)

/-- One may begin the exhaustion at any later cutoff. -/
theorem FloerStage.open_iff_late (s : Set (FloerParameterFiber T p q k δ)) (N : ℕ) :
    @IsOpen _ (FloerOperatorTopology T p q k δ) s ↔
    ∀ R : ℕ, N ≤ R → @IsOpen _ (standard T p q k δ R) (includeData ⁻¹' s) := by
  unfold FloerOperatorTopology
  rw [isOpen_iSup_iff]
  constructor
  · exact fun h R _ => h R
  · intro h R
    letI := standard T p q k δ R
    letI := standard T p q k δ (max R N)
    exact (h (max R N) (le_max_right R N)).preimage (continuous_enlarge (le_max_left R N))

/-- Analytic obligations: existence of smooth tube coordinates and their
independence for the actual weighted tails. A cutoff may be moved back
only within the domain of the chosen coordinates. -/
def FloerTubeAnalysis : Prop :=
  (∀ (T : FloerTarget) (p : FloerEnd T), Nonempty (FloerTube p)) ∧
  ∀ (X : FloerCylinderInput), X.map.localW X.k →
    ∀ (b : Bool) (A B : FloerTube (floerOrbitAt X.p X.q b)) (N M : ℝ),
      0 ≤ N → 0 ≤ M → X.map.inTube b A N → X.map.inTube b B M →
        (X.map.onEnd b A X.k X.δ N ↔ X.map.onEnd b B X.k X.δ M)

/-- No comparison between different weights or orders. One smooth fixed
tube per orbit and arbitrarily late tests must recover the same topology. -/
def FloerTopologyAnalysis : Prop :=
  ∀ (T : FloerTarget) (p q : FloerEnd T) (k : ℕ) (δ : ℝ),
    (@T2Space _ (FloerOperatorTopology T p q k δ)) ∧
    ∀ (R : ℕ) (A : ∀ b, FloerTube (floerOrbitAt p q b)) (cut : ℝ), 0 ≤ cut →
      FloerStage.topology T p q k δ R (fun b => {A b}) cut = FloerStage.standard T p q k δ R

/-- A fixed smooth connection on the orbit bundle in this periodic
frame. The axial component of its pullback is zero. -/
structure FloerOrbitConnection {p : FloerEnd T} (A : FloerTube p) where
  coeff : FloerTime → Matrix (Fin A.n) (Fin A.n) ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (fun t : ℝ => coeff (t : FloerTime) i j)

/-- Ordered words matter for connections. The next component minus
the connection term is the ordinary distributional derivative. -/
def FloerOrbitConnection.finiteJet {p : FloerEnd T} {A : FloerTube p}
    (Γ : FloerOrbitConnection A) (k : ℕ) (δ N : ℝ)
    (f : PlaneCoord → Fin A.n → ℝ) : Prop :=
  ∃ F : List (Fin 2) → PlaneCoord → Fin A.n → ℝ, F [] = f ∧
    (∀ w : List (Fin 2), w.length ≤ k → ∀ i,
      Function.Periodic (fun y => F w y i) (planeDir 0) ∧
      AEStronglyMeasurable (fun y => F w y i) (volume.restrict (endStrip N)) ∧
      (∫⁻ y in endPeriod N, ENNReal.ofReal ((F w y i)^2 * Real.exp (2 * δ * y 1))) < ⊤) ∧
    ∀ w : List (Fin 2), w.length < k → ∀ d : Fin 2, ∀ i,
      chartWeakDeriv (endStrip N) (planeDir d) (fun y => F w y i)
        (fun y => F (d :: w) y i -
          if d = 0 then (Γ.coeff (y 0 : FloerTime)).mulVec (F w y) i else 0)

/-- Eventual tube containment, and agreement with smooth orbit connections
as in C.4.1. The comparison is never made for arbitrary unbounded s-dependent
matrices, or for a map outside the domain of the prescribed logarithm. -/
def FloerCoordinateAnalysis : Prop :=
  ∀ (X : FloerCylinderInput) (b : Bool) (A : FloerTube (floerOrbitAt X.p X.q b)),
    (∀ᶠ N : ℝ in atTop, X.map.inTube b A N) ∧
    (∀ N : ℝ, 0 ≤ N → X.map.inTube b A N →
      ∀ Γ : FloerOrbitConnection A,
        X.map.onEnd b A X.k X.δ N ↔ Γ.finiteJet X.k X.δ N (X.map.logAt b A))

def FloerMapAnalysis : Prop :=
  FloerTubeAnalysis ∧ FloerTopologyAnalysis ∧ FloerCoordinateAnalysis

/-- A fixed system of tube coordinates, on any sufficiently late pair
of tails, tests membership. This is a consequence of the named analysis
obligations, not an extra field of the operator datum. -/
theorem FloerCylinderInput.weighted_iff (X : FloerCylinderInput)
    (h : FloerMapAnalysis) (A : ∀ b, FloerTube (floerOrbitAt X.p X.q b)) :
    IsFloerWeightedMap X ↔ X.map.localW X.k ∧
      ∀ b, ∀ᶠ N : ℝ in atTop, X.map.onEnd b (A b) X.k X.δ N := by
  constructor
  · intro hw
    refine ⟨hw.1, fun b => ?_⟩
    obtain ⟨B, M, hm, hB⟩ := hw.2 b
    filter_upwards [(h.2.2 X b (A b)).1, eventually_ge_atTop (0 : ℝ)] with N ha hn
    exact (h.1.2 X hw.1 b B (A b) M N hm hn hB.1 ha).mp hB
  · rintro ⟨hl, hend⟩
    refine ⟨hl, fun b => ?_⟩
    obtain ⟨N, hN, ha⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hend b)).exists
    exact ⟨A b, N, hN, ha⟩

end ImplicitAtlas.Full.EL
end
