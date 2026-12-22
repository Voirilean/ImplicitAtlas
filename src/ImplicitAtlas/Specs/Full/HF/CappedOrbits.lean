import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Specs.Full.FA.FlowIndex

/-! Pardon, Definitions 10.1.1–2, 10.2.1 and 10.2.3(i–iii).
The homology cover is taken before evaluating either of its two periods. -/
noncomputable section
open scoped Manifold ContDiff
open ImplicitAtlas.Full.AN.SingHom
namespace ImplicitAtlas.Full.HF

abbrev LoopCircle := {z : ℂ // ‖z‖ = 1}
abbrev CappingDisk := {z : ℂ // ‖z‖ ≤ 1}

def boundaryPoint (z : LoopCircle) : CappingDisk := ⟨z.val, le_of_eq z.property⟩

def circleModel : Circle ≃ₜ LoopCircle where
  toFun z := ⟨z.val, by simp⟩
  invFun z := ⟨z.val, by change dist z.val 0 = 1; rw [dist_zero_right]; exact z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; exact continuous_subtype_val
  continuous_invFun := by apply Continuous.subtype_mk; exact continuous_subtype_val

def turn : AN.FloerTime ≃ₜ LoopCircle :=
  (AddCircle.homeomorphCircle (one_ne_zero : (1 : ℝ) ≠ 0)).trans circleModel

theorem turn_real (t : ℝ) : turn (t : AN.FloerTime) = circleModel (Circle.exp (2 * Real.pi * t)) := by
  rw [turn, Homeomorph.trans_apply, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]

def spherePeriod {G : Type} (c₁ : G → ℤ) (area : G → ℝ) (a : G) : ℤ × ℝ :=
  (2 * c₁ a, area a)

variable {X : Type} [TopologicalSpace X]

def contractibleFixed (φ : X → X) (γ : X → LoopCircle → X) : Set X :=
  {x | φ x = x ∧ ∃ u : C(CappingDisk, X), ∀ z : LoopCircle,
    u (boundaryPoint z) = γ x z}

abbrev Cap (γ : LoopCircle → X) :=
  {u : C(CappingDisk, X) // ∀ z, u (boundaryPoint z) = γ z}

/-- The positively oriented edge starts and ends at 1. -/
def rim : Simplex 1 CappingDisk where
  toFun p := boundaryPoint (circleModel (Circle.exp (2 * Real.pi * p.val 1)))
  continuous_toFun := by
    have h : Continuous boundaryPoint := by apply Continuous.subtype_mk; exact continuous_subtype_val
    exact h.comp (circleModel.continuous.comp (Circle.exp.continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))))

/-- Any integral relative fundamental chain normalized by its exact boundary. -/
structure DiskChain where
  chain : Chain 2 CappingDisk
  oriented : boundary 2 chain = Finsupp.single rim 1

variable (D : DiskChain) {γ : LoopCircle → X}

def diskChain (u : Cap γ) : Chain 2 X := pushChain u.val 2 D.chain

theorem gluedCycle (u v : Cap γ) :
    diskChain D u - diskChain D v ∈ relCycles (∅ : Set X) 2 := by
  have he : u.val.comp rim = v.val.comp rim := by
    ext p
    exact (u.property _).trans (v.property _).symm
  change boundary 2 _ ∈ relChains (∅ : Set X) (2 - 1)
  rw [map_sub, diskChain, diskChain, boundary_pushChain, boundary_pushChain, D.oriented,
    pushChain_single, pushChain_single, he, sub_self]
  exact Submodule.zero_mem _

/-- The fundamental cycle of the glued sphere has the second hemisphere reversed. -/
def gluedClass (u v : Cap γ) : GW.H₂ X := relClass _ (gluedCycle D u v)

def capSetoid (γ : LoopCircle → X) : Setoid (Cap γ) :=
  Setoid.ker (fun u => Submodule.Quotient.mk (p := relBoundaries (∅ : Set X) 2) (diskChain D u))

abbrev CapClass (γ : LoopCircle → X) := Quotient (capSetoid D γ)

def capClass (u : Cap γ) : CapClass D γ := Quotient.mk _ u

theorem sameCap_iff (u v : Cap γ) : capClass D u = capClass D v ↔ gluedClass D u v = 0 := by
  rw [capClass, capClass, Quotient.eq]
  change Submodule.Quotient.mk (p := relBoundaries (∅ : Set X) 2) (diskChain D u) =
    Submodule.Quotient.mk (diskChain D v) ↔ _
  rw [Submodule.Quotient.eq, gluedClass, relClass, Submodule.Quotient.mk_eq_zero]
  rfl

/-- Based spheres as maps (disk,boundary) → (X,x), with homotopies rel boundary. -/
abbrev BasedDisk (x : X) := Cap (fun _ => x)

def constantCap (x : X) : BasedDisk x := ⟨ContinuousMap.const _ x, fun _ => rfl⟩

def piTwo (x : X) := Quot (fun u v : BasedDisk x =>
  ContinuousMap.HomotopicRel u.val v.val (Set.range boundaryPoint))

def hurewiczGraph (x : X) (s : piTwo x) (a : GW.H₂ X) : Prop :=
  ∃ u : BasedDisk x, Quot.mk _ u = s ∧ gluedClass D u (constantCap x) = a

/-- The quotient-image set, before using that it is closed under addition. -/
def spherical (x : X) : Set (GW.H₂ X) := {a | ∃ s, hurewiczGraph D x s a}

/-- An additive carrier; the exact image statement below rules out any enlargement. -/
def sphereGroup (x : X) := AddSubgroup.closure (spherical D x)

def SphereImageStatement (X : Type) [TopologicalSpace X] : Prop :=
  Nonempty DiskChain ∧ ∀ (D : DiskChain) (x : X),
    (∀ s, ∃! a, hurewiczGraph D x s a) ∧ (sphereGroup D x : Set (GW.H₂ X)) = spherical D x ∧
    ∀ (D' : DiskChain) (γ : LoopCircle → X) (u v : Cap γ),
      gluedClass D u v = gluedClass D' u v

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X}

structure Hamiltonian (M : GW.ClosedSymplectic E X) where
  value : X → AN.FloerTime → ℝ
  smooth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
    (fun p : X × ℝ => value p.1 (p.2 : AN.FloerTime))

variable (H : Hamiltonian M)

def vectorField (t : AN.FloerTime) (x : X) :=
  AN.hamiltonianField M.symp (fun y => H.value y t) x

theorem vectorField_spec (t : AN.FloerTime) (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    M.symp.omega x (vectorField H t x) v =
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y => H.value y t) x v : ℝ) :=
  AN.hamiltonianField_spec M.symp _ x v

/-- No regularity restriction on the fixed points at this stage. -/
structure Flow where
  evolution : ℝ → X → X
  initial : ∀ x, evolution 0 x = x
  smooth : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
    (fun p : ℝ × X => evolution p.1 p.2) (Set.Icc 0 1 ×ˢ Set.univ)
  solves : ∀ x t, t ∈ Set.Icc (0 : ℝ) 1 →
    AN.IsFloerSolutionAt M.symp H.value (fun s => evolution s x) t
  slice : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (evolution t)

variable {H}

def timeOne (F : Flow H) := F.evolution 1

def Regular (F : Flow H) : Prop :=
  ∀ x (e : timeOne F x = x) (v : TangentSpace 𝓘(ℝ, E) x),
    (e ▸ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (timeOne F) x v : TangentSpace 𝓘(ℝ, E) x) = v → v = 0

def toVertexFlow (F : Flow H) (h : Regular F) : AN.FloerVertexFlow M.symp H.value :=
  ⟨F.evolution, F.initial, F.smooth, F.solves, F.slice 1 (by simp), h⟩

def flowLoop (F : Flow H) (x : X) (z : LoopCircle) : X :=
  F.evolution (AddCircle.equivIco (1 : ℝ) 0 (turn.symm z)).val x

/-- Counts starting points, never lifts and never recappings. -/
def fixedSet (F : Flow H) := contractibleFixed (timeOne F) (flowLoop F)

def orbitODE (H : Hamiltonian M) (γ : LoopCircle → X) : Prop :=
  ∀ t, AN.IsFloerSolutionAt M.symp H.value (fun s : ℝ => γ (turn (s : AN.FloerTime))) t

/-- Work componentwise, without requiring the closed target to be connected. -/
structure NullLoop (M : GW.ClosedSymplectic E X) (x : X) where
  loop : LoopCircle → X
  smooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun s : ℝ => loop (turn (s : AN.FloerTime)))
  bounds : Nonempty (Cap loop)
  component : Joined x (loop (turn 0))

variable {x : X}

/-- Smooth curve (plot) topology, testing joint smoothness of the adjoint. -/
def LoopPlot (M : GW.ClosedSymplectic E X) (x : X) :=
  {p : ℝ → NullLoop M x // ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
    (fun q : ℝ × ℝ => (p q.1).loop (turn (q.2 : AN.FloerTime)))}

instance nullLoopTopology : TopologicalSpace (NullLoop M x) :=
  ⨆ p : LoopPlot M x, TopologicalSpace.coinduced p.val inferInstance

structure CappedLoop (D : DiskChain) (M : GW.ClosedSymplectic E X) (x : X) where
  base : NullLoop M x
  cap : CapClass D base.loop

abbrev Filled (M : GW.ClosedSymplectic E X) (x : X) :=
  {p : NullLoop M x × C(CappingDisk, X) //
    ∀ z, p.2 (boundaryPoint z) = p.1.loop z}

def forgetRepresentative (p : Filled M x) : CappedLoop D M x :=
  ⟨p.val.1, capClass D (γ := p.val.1.loop) ⟨p.val.2, p.property⟩⟩

instance cappedTopology : TopologicalSpace (CappedLoop D M x) :=
  TopologicalSpace.coinduced (forgetRepresentative D (M := M) (x := x)) inferInstance

abbrev Periodic (H : Hamiltonian M) (x : X) :=
  {p : NullLoop M x // orbitODE H p.loop}

/-- Definition 10.2.1, used over regular Hamiltonians. -/
abbrev P_H (D : DiskChain) (H : Hamiltonian M) (x : X) :=
  {p : CappedLoop D M x // orbitODE H p.base.loop}

/-- Comparison with the triangular parameter of Appendix C. The edge
conditions determine the orientation and the speeds, including at the cut. -/
structure TriangleChart where
  param : AN.FloerSimplex 2 ≃ₜ CappingDisk
  first : ∀ p, p.val 0 = 0 → param p =
    boundaryPoint (turn ((p.val 1 / 3 : ℝ) : AN.FloerTime))
  second : ∀ p, p.val 1 = 1 → param p =
    boundaryPoint (turn (((1 + p.val 0) / 3 : ℝ) : AN.FloerTime))
  third : ∀ p, p.val 0 = p.val 1 → param p =
    boundaryPoint (turn ((1 - p.val 0 / 3 : ℝ) : AN.FloerTime))

def triangleCap (T : TriangleChart) (u : Cap γ) : AN.FloerCap (fun t => γ (turn t)) where
  disk := u.val.comp ⟨T.param, T.param.continuous⟩
  edge01 p h := (congrArg u.val (T.first p h)).trans (u.property _)
  edge12 p h := (congrArg u.val (T.second p h)).trans (u.property _)
  edge20 p h := (congrArg u.val (T.third p h)).trans (u.property _)

def TriangleStatement (X : Type) [TopologicalSpace X] : Prop :=
  Nonempty TriangleChart ∧ ∀ (D : DiskChain) (γ : LoopCircle → X) (u v : Cap γ)
    (T U : TriangleChart), (triangleCap T u).toClass = (triangleCap U v).toClass ↔
      gluedClass D u v = 0

def toANOrbit (T : TriangleChart) (h : TriangleStatement X) (p : P_H D H x) :
    AN.FloerCappedOrbit M.symp H.value where
  loop t := p.val.base.loop (turn t)
  smooth := p.val.base.smooth
  ode := p.property
  cap := Quotient.lift (fun u : Cap p.val.base.loop => (triangleCap T u).toClass)
    (fun u v huv => (h.2 D _ u v T T).mpr ((sameCap_iff D u v).mp (Quotient.sound huv)))
    p.val.cap

theorem projection_onto : Function.Surjective
    (CappedLoop.base (D := D) (M := M) (x := x)) := by
  intro l
  obtain ⟨u⟩ := l.bounds
  exact ⟨⟨l, capClass D u⟩, rfl⟩

def FlowStatement (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ H : Hamiltonian M, Nonempty (Flow H) ∧
    (∀ F G : Flow H, ∀ t ∈ Set.Icc (0 : ℝ) 1, F.evolution t = G.evolution t) ∧
    ∀ (F : Flow H) (x : X),
      (∀ p : Periodic H x, p.val.loop = flowLoop F (p.val.loop (turn 0))) ∧
      ∀ y, y ∈ fixedSet F ∧ Joined x y ↔ ∃! p : Periodic H x, p.val.loop (turn 0) = y

/-- A change of cap is specified by the actual glued sphere. -/
def Recaps (a : sphereGroup D x) (p q : CappedLoop D M x) : Prop :=
  ∃ (l : NullLoop M x) (u v : Cap l.loop),
    p = ⟨l, capClass D u⟩ ∧ q = ⟨l, capClass D v⟩ ∧ gluedClass D v u = a.val

def CoverStatement (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (D : DiskChain) (x : X),
    IsCoveringMap (CappedLoop.base (D := D) (M := M) (x := x)) ∧
    Function.Surjective (CappedLoop.base (D := D) (M := M) (x := x)) ∧
    ∃ T : sphereGroup D x → CappedLoop D M x → CappedLoop D M x,
      (∀ a p q, T a p = q ↔ Recaps D a p q) ∧
      (∀ a, Continuous (T a)) ∧ (∀ p, T 0 p = p) ∧
      (∀ a b p, T (a + b) p = T a (T b p)) ∧
      (∀ a p, T a p = p → a = 0) ∧
      (∀ p q, p.base = q.base ↔ ∃! a, T a p = q) ∧
      (∀ (H : Hamiltonian M) a p, orbitODE H (T a p).base.loop ↔ orbitODE H p.base.loop)

/-! Symplectic action. Only smooth extensions are used for integrating a
representative. All continuous disks are still allowed in the topological quotient. -/
open MeasureTheory

def SmoothDisk (_M : GW.ClosedSymplectic E X) (u : Cap γ) (f : ℂ → X) : Prop :=
  (∀ z : CappingDisk, f z.val = u.val z) ∧
  ∀ z : CappingDisk, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ f z.val

def diskArea (M : GW.ClosedSymplectic E X) (f : ℂ → X) : ℝ :=
  ∫ z in {z : ℂ | ‖z‖ ≤ 1},
    M.symp.omega (f z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f z Complex.I)

def AreaPeriod (M : GW.ClosedSymplectic E X) (period : sphereGroup D x →+ ℝ) : Prop :=
  ∀ (l : NullLoop M x) (u v : Cap l.loop) f g, SmoothDisk M u f → SmoothDisk M v g →
    ∀ a : sphereGroup D x, gluedClass D v u = a.val → period a = diskArea M g - diskArea M f

def actionValue (p : P_H D H x) (r : ℝ) : Prop :=
  ∃ (u : Cap p.val.base.loop) (f : ℂ → X), capClass D u = p.val.cap ∧ SmoothDisk M u f ∧
    r = diskArea M f + ∫ t in (0 : ℝ)..1,
      H.value (p.val.base.loop (turn (t : AN.FloerTime))) (t : AN.FloerTime)

/-! A crossing-form definition of the Conley–Zehnder grading, normalized
as in §10.5. Use a symplectic frame extending over a representative of the cap.
Regularization is by a homotopy of symplectic paths rel both endpoints. -/
namespace CZ

abbrev V (n : ℕ) := Fin n → ℂ
abbrev Mat (n : ℕ) := V n →ₗ[ℝ] V n
variable {n : ℕ}

def std (v w : V n) : ℝ := ∑ i, ((v i).re * (w i).im - (v i).im * (w i).re)

def symplectic (B : Mat n) : Prop := ∀ v w, std (B v) (B w) = std v w

def crossing (A : ℝ → Mat n) (t : ℝ) : Prop :=
  ∃ v, v ≠ 0 ∧ A t v = v

/-- Positive and negative definite subspaces spanning the fixed subspace.
The derivative taken in this definition is that of the path applied to v. -/
def signature (A : ℝ → Mat n) (t : ℝ) (k : ℤ) : Prop :=
  ∃ U W : Submodule ℝ (V n),
    U ⊔ W = LinearMap.ker (A t - LinearMap.id) ∧
    (∀ v ∈ U, v ≠ 0 → 0 < std v (deriv (fun s => A s v) t)) ∧
    (∀ v ∈ W, v ≠ 0 → std v (deriv (fun s => A s v) t) < 0) ∧
    k = (Module.finrank ℝ U : ℤ) - Module.finrank ℝ W

def regularIndex (A : ℝ → Mat n) (k : ℤ) : Prop :=
  (∀ v, ContDiff ℝ 1 (fun s => A s v)) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, symplectic (A t)) ∧
  A 0 = LinearMap.id ∧ ¬ crossing A 1 ∧
  ∃ (S : Finset ℝ) (σ : ℝ → ℤ), (∀ t, t ∈ S ↔ t ∈ Set.Ioo 0 1 ∧ crossing A t) ∧
    signature A 0 (σ 0) ∧ (∀ t ∈ S, signature A t (σ t)) ∧
    2 * (k - (n : ℤ)) = σ 0 + 2 * ∑ t ∈ S, σ t

def index (A : ℝ → Mat n) (k : ℤ) : Prop :=
  ∃ B : ℝ → ℝ → Mat n,
    (∀ v, ContinuousOn (fun p : ℝ × ℝ => B p.1 p.2 v) (Set.Icc 0 1 ×ˢ Set.Icc 0 1)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, symplectic (B s t)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1, B s 0 = A 0 ∧ B s 1 = A 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, B 0 t = A t) ∧ regularIndex (B 1) k

def linearization (F : Flow H) (u : Cap γ) (A : ℝ → Mat n) : Prop :=
  letI := M.symp.manifold
  ∃ e : ∀ z : CappingDisk, V n ≃ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (u.val z),
    (∀ z v w, M.symp.omega (u.val z) (e z v) (e z w) = std v w) ∧
    (∀ v, Continuous (fun z => (⟨u.val z, e z v⟩ : TangentBundle 𝓘(ℝ, E) X))) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v,
      let a := boundaryPoint (turn 0)
      let b := boundaryPoint (turn (t : AN.FloerTime))
      (⟨u.val b, e b (A t v)⟩ : TangentBundle 𝓘(ℝ, E) X) =
      ⟨F.evolution t (u.val a),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (F.evolution t) (u.val a) (e a v)⟩

end CZ

def conleyZehnder (F : Flow H) (p : P_H D H x) (k : ℤ) : Prop :=
  ∃ (u : Cap p.val.base.loop) (n : ℕ) (A : ℝ → CZ.Mat n),
    capClass D u = p.val.cap ∧ CZ.linearization F u A ∧ CZ.index A k

def ChernPeriod (M : GW.ClosedSymplectic E X) (c : sphereGroup D x →+ ℤ) : Prop :=
  ∃ (J : GW.TameJ M) (φ : GW.H₂ X →ₗ[ℤ] ℤ), GW.IsFirstChernPairing J φ ∧
    ∀ a, c a = φ a.val

/-- Existence and independence of all representatives are assertions, not
fields of the cover, or of the Hamiltonian. -/
def PeriodStatement (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (D : DiskChain) (x : X),
    (∃! c : sphereGroup D x →+ ℤ, ChernPeriod D M c) ∧
    (∃! r : sphereGroup D x →+ ℝ, AreaPeriod D M r) ∧
    ∀ (H : Hamiltonian M) (F : Flow H), Regular F → ∀ p : P_H D H x,
      (∃! k, conleyZehnder D F p k) ∧ (∃! a, actionValue D p a)

def RecappingStatement (M : GW.ClosedSymplectic E X) : Prop :=
  ∀ (D : DiskChain) (x : X) (c : sphereGroup D x →+ ℤ) (r : sphereGroup D x →+ ℝ),
    ChernPeriod D M c → AreaPeriod D M r →
    ∀ (H : Hamiltonian M) (F : Flow H), Regular F →
    ∀ (a : sphereGroup D x) (p q : P_H D H x), Recaps D a p.val q.val →
    ∀ i j s t, conleyZehnder D F p i → conleyZehnder D F q j →
      actionValue D p s → actionValue D q t →
        (j - i, t - s) = spherePeriod c r a

/-- Read off the two functions from their geometric graphs over every vertex
of a semisimplicial base. No equivariance conclusion is needed to construct this. -/
def generators (D : DiskChain) {Z : FA.SemiBase} (x : X) (H : Z.cell 0 → Hamiltonian M)
    (F : ∀ z, Flow (H z)) (reg : ∀ z, Regular (F z)) (h : PeriodStatement M) :
    FA.Generators Z where
  gen z := P_H D (H z) x
  grade z p := Classical.choose (((h D x).2.2 (H z) (F z) (reg z) p).1.exists)
  action z p := Classical.choose (((h D x).2.2 (H z) (F z) (reg z) p).2.exists)

end ImplicitAtlas.Full.HF
end
