import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.CoreData.Compat
import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.Atlas.Equivariant
import ImplicitAtlas.Specs.Full.FA.CoherentOrientation

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes* (arXiv:1309.2370v6),
Definitions 7.2.1, 7.2.4, 7.2.6 and Remark 7.5.4: the canonical (literal) pullback `f*ω` of the
unpinned coherent orientation data. The data at `(σ,p,q)` are those at `(fσ,p,q)`: orientation
sheaves are inverse images along the identification of the closed strata, and the boundary,
product and face isomorphisms and the sections `ω` are conjugated by the stalk identifications.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.ResolutionPullback.CoreData

open CategoryTheory MonoidalCategory FlowFactors
open scoped TensorProduct
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA ImplicitAtlas.Full.FA.CornerAtlas
open ImplicitAtlas.Full.FA.ResolutionPullback ImplicitAtlas.Full.FA.ResolutionPullback.Diagram

/-! ### Generic transport facts -/

section Generic

variable {Z' : SemiBase.{0}} {Q : Generators.{0, 0} Z'}

theorem eqToHom_apply_heq {U V : TopCat.{0}} (e : U = V) (x : U) : HEq (eqToHom e x) x := by
  subst e
  rfl

theorem top_heq (W : FModule TopCat.{0} Q) {t₁ t₂ : FlowTriple Q} (e : t₁ = t₂) (h₁ : W.Supp t₁)
    (h₂ : W.Supp t₂) : HEq (FModule.Strata.top W t₁ h₁) (FModule.Strata.top W t₂ h₂) := by
  subst e
  rfl

theorem sameData_top {t₁ t₂ : FlowTriple Q} (e : t₁ = t₂) :
    SameData (FlowFactors.top t₁) (FlowFactors.top t₂) := by
  subst e
  exact sameData_refl _

variable {D : FlowCategoryDiagram Z' Q} {A : CornerAtlas D} (c : CoherentOrientationCore A)

/-- `ω(σ,p,q)` on a stratum closure presented as `s = s_top`. -/
def omegaAt (t : FlowTriple Q) (h : D.X.Supp t) (s : D.X.Strata t)
    (hs : s = FModule.Strata.top D.X t h) : ∀ x : CornerSpace D t s, ↥((c.O t s).fiber x) := by
  subst hs
  exact c.ω t h

theorem omegaAt_section (t : FlowTriple Q) (h : D.X.Supp t) (s : D.X.Strata t)
    (hs : s = FModule.Strata.top D.X t h) :
    GA.IsSection (c.O t s) Set.univ (fun x => omegaAt c t h s hs x.val) := by
  subst hs
  exact c.ω_section t h

theorem omegaAt_heq {t₁ t₂ : FlowTriple Q} (e : t₁ = t₂) (h₁ : D.X.Supp t₁) (h₂ : D.X.Supp t₂)
    (s : D.X.Strata t₁) (hs : s = FModule.Strata.top D.X t₁ h₁) (x : CornerSpace D t₁ s)
    (y : CornerSpace D t₂ (FModule.Strata.top D.X t₂ h₂)) (hxy : HEq x.val y.val) :
    HEq (omegaAt c t₁ h₁ s hs x) (c.ω t₂ h₂ y) := by
  subst e
  subst hs
  obtain rfl : x = y := Subtype.ext (eq_of_heq hxy)
  exact HEq.rfl

theorem d_congr (t : FlowTriple Q) {s S : D.X.Strata t} (es : s = S)
    (ν : ∀ x : CornerSpace D t s, ↥((c.O t s).fiber x))
    (N : ∀ x : CornerSpace D t S, ↥((c.O t S).fiber x))
    (hν : ∀ x y, x.val = y.val → HEq (ν x) (N y)) {s' S' : D.X.Strata t} (es' : s' = S')
    (hs : s' ≤ s) (hS : S' ≤ S) (p q : D.X.obj t) (ep : p = q)
    (hp : (D.stratification t).level p ≤ s') (hq : (D.stratification t).level q ≤ S') :
    HEq (c.d t s ν s' hs p hp) (c.d t S N S' hS q hq) := by
  subst es es' ep
  obtain rfl : ν = N := funext fun x => eq_of_heq (hν x x rfl)
  rfl

end Generic

/-! ### The normal-coordinate line data under transport -/

/-- The clauses of `CornerAtlas.OrientationDataStatement` for one stratified atlas, with the
operations `G s₀` applicable to `s₀` and their results abstracted. -/
def HasNormalData {X S ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [PartialOrder S] [Fintype S] [DecidableEq ι] {d : ℤ} (SA : VA.StratifiedAtlas X S ι d)
    {W : Type} [Preorder W] (G : S → Type) (val : ∀ s₀, G s₀ → W) (emb : S → W) : Prop :=
  ∃ b : ∀ (s₀ : S) (n : ℕ), (Fin n ≃ G s₀) → (SA.orientData.line s₀).carrier,
    (∀ (s₀ : S) (n : ℕ) (ord : Fin n ≃ G s₀) (π : Equiv.Perm (Fin n)),
      b s₀ n (π.trans ord) = (Equiv.Perm.sign π : ℤ) • b s₀ n ord) ∧
    (∀ (s₀ : S) (n : ℕ) (ord : Fin n ≃ G s₀),
      ∃ ε : (SA.orientData.line s₀).carrier ≃ₗ[ℤ] ℤ, ε (b s₀ n ord) = 1) ∧
    (∀ (s₀ : S) (n : ℕ), (Fin n ≃ G s₀) → (SA.orientData.line s₀).parity = (n : ZMod 2)) ∧
    ∀ (s₀ s₁ : S) (h : s₀ ≤ s₁)
      (hd : SA.baseStrata.dim s₁ = SA.baseStrata.dim s₀ + 1)
      (n : ℕ) (ord : Fin (n + 1) ≃ G s₀) (ord' : Fin n ≃ G s₁),
      val s₀ (ord 0) = emb s₁ → (∀ i : Fin n, val s₀ (ord i.succ) ≤ val s₁ (ord' i)) →
        SA.orientData.coboundary h hd (b s₀ (n + 1) ord) = b s₁ n ord'

theorem normalData_transport {X X' S S' ι κ : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] [PartialOrder S] [Fintype S]
    [PartialOrder S'] [Fintype S'] [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
    (SA : VA.StratifiedAtlas X' S' ι d') (g : X ≃ₜ X') (φ : S ≃o S') (r : κ ≃ ι)
    (J : Finset κ → Finset ι) (hJ : J = fun I => I.image r) (hd : d = d')
    {W W₂ : Type} [Preorder W] [Preorder W₂] (G : S' → Type) (val : ∀ s₀, G s₀ → W)
    (emb : S' → W) (G₂ : S → Type) (val₂ : ∀ s₀, G₂ s₀ → W₂) (emb₂ : S → W₂)
    (ψ : ∀ s₀, G₂ s₀ ≃ G (φ s₀))
    (hv : ∀ s₀ s₁ x, val₂ s₀ x = emb₂ s₁ → val (φ s₀) (ψ s₀ x) = emb (φ s₁))
    (hle : ∀ s₀ s₁ x y, val₂ s₀ x ≤ val₂ s₁ y → val (φ s₀) (ψ s₀ x) ≤ val (φ s₁) (ψ s₁ y))
    (h : HasNormalData SA G val emb) :
    HasNormalData (ResolutionPullback.transportAtlas SA g φ r J hJ hd) G₂ val₂ emb₂ := by
  subst hd
  obtain ⟨b, h1, h2, h3, h4⟩ := h
  exact ⟨fun s₀ n ord => b (φ s₀) n (ord.trans (ψ s₀)),
    fun s₀ n ord π => h1 (φ s₀) n (ord.trans (ψ s₀)) π,
    fun s₀ n ord => h2 (φ s₀) n (ord.trans (ψ s₀)),
    fun s₀ n ord => h3 (φ s₀) n (ord.trans (ψ s₀)),
    fun s₀ s₁ hs hd n ord ord' h0 hs' =>
      h4 (φ s₀) (φ s₁) (φ.monotone hs) hd n (ord.trans (ψ s₀)) (ord'.trans (ψ s₁))
        (hv _ _ _ h0) (fun i => hle _ _ _ _ (hs' i))⟩

/-! ### The pulled back data -/

section Pull

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}
variable (c : CoherentOrientationCore A.toCornerAtlas) {Y : SemiBase.{0}} (f : SemiBase.Hom Y Z)

/-- `o_{f*X(σ,p,q)_{≤s}}` is the inverse image of `o_{X(fσ,p,q)_{≤κs}}`. -/
def pO (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    GA.OrientationSystem (CornerSpace (diagram E f).toFlowCategoryDiagram t s) ℤ :=
  TransportOrient.pullbackOrientation (Atlas.cornerHomeo E f t s)
    (c.O (t.along f) (kappa E f t s))

/-- The stalk identification of the pulled back orientation sheaf. -/
def pfib (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t s) :
    ↥((pO c f t s).fiber x) ≃ₗ[ℤ]
      ↥((c.O (t.along f) (kappa E f t s)).fiber (Atlas.cornerHomeo E f t s x)) :=
  let e := TransportOrient.pullbackFiber (Atlas.cornerHomeo E f t s)
    (c.O (t.along f) (kappa E f t s)) x
  AddEquiv.toIntLinearEquiv
    { toFun := fun v => e v
      invFun := fun w => e.symm w
      left_inv := fun v => e.symm_apply_apply v
      right_inv := fun w => e.apply_symm_apply w
      map_add' := fun v w => map_add e v w }

def pIdent (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    GA.OrientationIdentification (Atlas.chartAtlas A f t s).atlas ℤ (pO c f t s) :=
  TransportOrient.pullbackIdentification (Atlas.chartSpace_isRestriction A f t s)
    (Atlas.cornerDim_eq E f t s) (c.O (t.along f) (kappa E f t s))
    (c.isOrientation (t.along f) (kappa E f t s))

theorem pCompatible (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    GA.CompatibleIdentification (Atlas.chartAtlas A f t s).atlas ℤ (pO c f t s)
      (pIdent c f t s) :=
  compatible_pullback (Atlas.chartSpace_isRestriction A f t s) (Atlas.cornerDim_eq E f t s)
    (c.O (t.along f) (kappa E f t s)) (c.isOrientation (t.along f) (kappa E f t s))
    (c.orientationCompatible (t.along f) (kappa E f t s))

include c in
theorem pLocallyOrientable (t : FlowTriple (Generators.pullback f P))
    (s : (diagram E f).X.Strata t) : GA.LocallyOrientable (Atlas.chartAtlas A f t s).atlas :=
  (GA.locallyOrientableOver_int_iff _).1
    (locallyOrientable_pullback (Atlas.chartSpace_isRestriction A f t s)
      (Atlas.cornerDim_eq E f t s)
      ((GA.locallyOrientableOver_int_iff _).2
        (c.locallyOrientable (t.along f) (kappa E f t s))))

theorem level_le_iff (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (x : (diagram E f).X.obj t) :
    ((diagram E f).stratification t).level x ≤ s ↔
      (E.stratification (t.along f)).level x ≤ kappa E f t s :=
  (kappa E f t).symm_apply_le

theorem elementary_iff {t : FlowTriple (Generators.pullback f P)}
    (u v : (diagram E f).X.Strata t) :
    IsElementaryStep (diagram E f).toFlowCategoryDiagram u v ↔
      IsElementaryStep E.toFlowCategoryDiagram (kappa E f t u) (kappa E f t v) := by
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨alongC f d, hd⟩
  · rintro ⟨d, hd⟩
    have key : ∀ (a b : FlowFactors t), a = u.1 → b = v.1 → ∀ d : FlowFactors.Coarsens a b,
        d.IsProd ∨ d.IsFace →
        ∃ d : FlowFactors.Coarsens u.1 v.1, d.IsProd ∨ d.IsFace := by
      intro a b ha hb d hd
      subst ha hb
      exact ⟨d, hd⟩
    exact key _ _ (backF_alongF f u.1) (backF_alongF f v.1) (backC f d) hd

theorem faceIncidence_along {t : FlowTriple (Generators.pullback f P)}
    {s s' : (diagram E f).X.Strata t}
    (h : FaceIncidence (D := (diagram E f).toFlowCategoryDiagram) t s' s) :
    FaceIncidence (D := E.toFlowCategoryDiagram) (t.along f) (kappa E f t s')
      (kappa E f t s) :=
  ⟨(kappa E f t).monotone h.1, (elementary_iff f _ _).1 h.2.1, h.2.2⟩

/-! ### Boundary operators -/

/-- A section on `f*X(σ,p,q)_{≤s}` read on `X(fσ,p,q)_{≤κs}`. -/
def pnu (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (ν : ∀ x : CornerSpace (diagram E f).toFlowCategoryDiagram t s, ↥((pO c f t s).fiber x))
    (y : CornerSpace E.toFlowCategoryDiagram (t.along f) (kappa E f t s)) :
    ↥((c.O (t.along f) (kappa E f t s)).fiber y) :=
  pfib c f t s ((Atlas.cornerHomeo E f t s).symm y)
    (ν ((Atlas.cornerHomeo E f t s).symm y))

def pd (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (ν : ∀ x : CornerSpace (diagram E f).toFlowCategoryDiagram t s, ↥((pO c f t s).fiber x))
    (s' : (diagram E f).X.Strata t) (hs : s' ≤ s) (x : (diagram E f).X.obj t)
    (hx : ((diagram E f).stratification t).level x ≤ s') :
    ↥((pO c f t s').fiber ⟨x, hx⟩) :=
  (pfib c f t s' ⟨x, hx⟩).symm
    (c.d (t.along f) (kappa E f t s) (pnu c f t s ν) (kappa E f t s')
      ((kappa E f t).monotone hs) x ((level_le_iff f t s' x).1 hx))

def pbiso (t : FlowTriple (Generators.pullback f P)) (s s' : (diagram E f).X.Strata t)
    (h : FaceIncidence (D := (diagram E f).toFlowCategoryDiagram) t s' s)
    (x : (diagram E f).X.obj t) (hx : ((diagram E f).stratification t).level x ≤ s') :
    ↥((pO c f t s).fiber ⟨x, hx.trans h.1⟩) ≃ₗ[ℤ] ↥((pO c f t s').fiber ⟨x, hx⟩) :=
  (pfib c f t s ⟨x, hx.trans h.1⟩).trans
    ((c.boundaryIso (t.along f) (kappa E f t s) (kappa E f t s') (faceIncidence_along f h) x
      ((level_le_iff f t s' x).1 hx)).trans (pfib c f t s' ⟨x, hx⟩).symm)

theorem pboundaryReadout (t : FlowTriple (Generators.pullback f P))
    (s s' : (diagram E f).X.Strata t)
    (h : FaceIncidence (D := (diagram E f).toFlowCategoryDiagram) t s' s)
    (ν : ∀ x : CornerSpace (diagram E f).toFlowCategoryDiagram t s, ↥((pO c f t s).fiber x))
    (x : (diagram E f).X.obj t) (hx : ((diagram E f).stratification t).level x ≤ s') :
    pd c f t s ν s' h.1 x hx = pbiso c f t s s' h x hx (ν ⟨x, hx.trans h.1⟩) := by
  refine congrArg (pfib c f t s' ⟨x, hx⟩).symm ?_
  exact c.boundaryReadout (t.along f) (kappa E f t s) (kappa E f t s') (faceIncidence_along f h)
    (pnu c f t s ν) x ((level_le_iff f t s' x).1 hx)

theorem univ_image (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t) :
    (Set.univ : Set (CornerSpace E.toFlowCategoryDiagram (t.along f) (kappa E f t s))) =
      Atlas.cornerHomeo E f t s '' Set.univ :=
  (Set.image_univ_of_surjective (Atlas.cornerHomeo E f t s).surjective).symm

theorem pboundarySection (t : FlowTriple (Generators.pullback f P))
    (s s' : (diagram E f).X.Strata t)
    (h : FaceIncidence (D := (diagram E f).toFlowCategoryDiagram) t s' s)
    (ν : ∀ x : CornerSpace (diagram E f).toFlowCategoryDiagram t s, ↥((pO c f t s).fiber x))
    (hν : GA.IsSection (pO c f t s) Set.univ (fun x => ν x.val)) :
    GA.IsSection (pO c f t s') Set.univ (fun x => pd c f t s ν s' h.1 x.val.val x.val.property) := by
  have h1 : GA.IsSection (c.O (t.along f) (kappa E f t s)) Set.univ
      (fun y => pnu c f t s ν y.val) := by
    refine (TransportOrient.isSection_pullback_iff (Atlas.cornerHomeo E f t s)
      (c.O (t.along f) (kappa E f t s)) Set.univ (fun x => ν x.val) Set.univ
      (fun y => pnu c f t s ν y.val) (univ_image f t s) (fun x y hy => ?_)).1 hν
    obtain ⟨y, hy'⟩ := y
    dsimp only at hy ⊢
    subst hy
    exact HEq.rfl
  have h2 := c.boundarySection (t.along f) (kappa E f t s) (kappa E f t s')
    (faceIncidence_along f h) (pnu c f t s ν) h1
  refine (TransportOrient.isSection_pullback_iff (Atlas.cornerHomeo E f t s')
    (c.O (t.along f) (kappa E f t s')) Set.univ
    (fun x => pd c f t s ν s' h.1 x.val.val x.val.property) Set.univ
    (fun y => c.d (t.along f) (kappa E f t s) (pnu c f t s ν) (kappa E f t s')
      (faceIncidence_along f h).1 y.val.val y.val.property)
    (univ_image f t s') (fun x y hy => ?_)).2 h2
  obtain ⟨y, hy'⟩ := y
  dsimp only at hy ⊢
  subst hy
  exact heq_of_eq ((pfib c f t s' x.val).apply_symm_apply _).symm

theorem pdoubleFace (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    (ν : ∀ x : CornerSpace (diagram E f).toFlowCategoryDiagram t s, ↥((pO c f t s).fiber x))
    (s₁ s₁' s₂ : (diagram E f).X.Strata t) (h₁ : s₁ ≤ s) (h₁' : s₁' ≤ s) (h₂ : s₂ ≤ s₁)
    (h₂' : s₂ ≤ s₁')
    (diamond : BoundaryDiamond (D := (diagram E f).toFlowCategoryDiagram) t s s₁ s₁' s₂)
    (x' : (diagram E f).X.obj t) (hx' : ((diagram E f).stratification t).level x' ≤ s₂) :
    pd c f t s₁ (fun x => pd c f t s ν s₁ h₁ x.val x.property) s₂ h₂ x' hx' =
      -(pd c f t s₁' (fun x => pd c f t s ν s₁' h₁' x.val x.property) s₂ h₂' x' hx') := by
  have e : ∀ (u : (diagram E f).X.Strata t) (hu : u ≤ s),
      pnu c f t u (fun x => pd c f t s ν u hu x.val x.property) =
        fun y : CornerSpace E.toFlowCategoryDiagram (t.along f) (kappa E f t u) =>
          c.d (t.along f) (kappa E f t s) (pnu c f t s ν) (kappa E f t u)
            ((kappa E f t).monotone hu) y.val y.property :=
    fun u hu => funext fun y => (pfib c f t u _).apply_symm_apply _
  change (pfib c f t s₂ ⟨x', hx'⟩).symm (c.d (t.along f) (kappa E f t s₁)
      (pnu c f t s₁ (fun x => pd c f t s ν s₁ h₁ x.val x.property)) (kappa E f t s₂)
      ((kappa E f t).monotone h₂) x' ((level_le_iff f t s₂ x').1 hx')) =
    -((pfib c f t s₂ ⟨x', hx'⟩).symm (c.d (t.along f) (kappa E f t s₁')
      (pnu c f t s₁' (fun x => pd c f t s ν s₁' h₁' x.val x.property)) (kappa E f t s₂)
      ((kappa E f t).monotone h₂') x' ((level_le_iff f t s₂ x').1 hx')))
  rw [e s₁ h₁, e s₁' h₁', ← map_neg]
  refine congrArg _ ?_
  exact c.doubleFace (t.along f) (kappa E f t s) (pnu c f t s ν) (kappa E f t s₁)
    (kappa E f t s₁') (kappa E f t s₂) ((kappa E f t).monotone h₁)
    ((kappa E f t).monotone h₁') ((kappa E f t).monotone h₂) ((kappa E f t).monotone h₂')
    ⟨faceIncidence_along f diamond.1, faceIncidence_along f diamond.2.1,
      faceIncidence_along f diamond.2.2.1, faceIncidence_along f diamond.2.2.2.1,
      fun h => diamond.2.2.2.2 ((kappa E f t).injective h)⟩
    x' ((level_le_iff f t s₂ x').1 hx')

theorem pnormalData (hA : A.toCornerAtlas.OrientationDataStatement) :
    (Atlas.cornerAtlas A f).OrientationDataStatement := by
  intro t s
  exact normalData_transport (A.atlas (t.along f) (kappa E f t s)) (Atlas.cornerHomeo E f t s)
    (Atlas.strataEquiv E f t s) (Atlas.idxEquiv A f t s) _ rfl (Atlas.cornerDim_eq E f t s)
    (fun s₀ => cornerOps E.toFlowCategoryDiagram s₀.val (kappa E f t s)) (fun _ g => g.val)
    (fun s₁ => s₁.val) (fun s₀ => cornerOps (diagram E f).toFlowCategoryDiagram s₀.val s)
    (fun _ g => g.val) (fun s₁ => s₁.val)
    (fun s₀ => Equiv.subtypeEquiv (kappa E f t).toEquiv
      (fun u => and_congr (elementary_iff f _ _) (kappa E f t).le_iff_le.symm))
    (fun _ _ _ h => congrArg (kappa E f t) h) (fun _ _ _ _ h => (kappa E f t).monotone h)
    (hA (t.along f) (kappa E f t s))

/-! ### Transport of stalks to a presentation of the image stratum -/

/-- The stalk of `f*o` at `z` is the stalk of `o` at `w`, for any presentation `(T, S, w)` of the
image triple, stratum and point. -/
def theta (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    {T : FlowTriple P} (hT : t.along f = T) {S : E.X.Strata T} (hS : HEq (kappa E f t s) S)
    (z : CornerSpace (diagram E f).toFlowCategoryDiagram t s)
    (w : CornerSpace E.toFlowCategoryDiagram T S) (e : HEq z.val w.val) :
    ↥((pO c f t s).fiber z) ≃ₗ[ℤ] ↥((c.O T S).fiber w) := by
  subst hT
  obtain rfl := eq_of_heq hS
  obtain rfl : Atlas.cornerHomeo E f t s z = w := Subtype.ext (eq_of_heq e)
  exact pfib c f t s z

theorem theta_heq (t : FlowTriple (Generators.pullback f P)) (s : (diagram E f).X.Strata t)
    {T : FlowTriple P} (hT : t.along f = T) {S : E.X.Strata T} (hS : HEq (kappa E f t s) S)
    (z : CornerSpace (diagram E f).toFlowCategoryDiagram t s)
    (w : CornerSpace E.toFlowCategoryDiagram T S) (e : HEq z.val w.val)
    (v : ↥((pO c f t s).fiber z)) :
    HEq (theta c f t s hT hS z w e v) (pfib c f t s z v) := by
  subst hT
  obtain rfl := eq_of_heq hS
  obtain rfl : Atlas.cornerHomeo E f t s z = w := Subtype.ext (eq_of_heq e)
  rfl

/-! ### The sections `f*ω` -/

theorem suppAlong (t : FlowTriple (Generators.pullback f P)) (h : (diagram E f).X.Supp t) :
    E.X.Supp (t.along f) :=
  (supp_along f E.X t).1 h

theorem kappa_top (t : FlowTriple (Generators.pullback f P)) (h : (diagram E f).X.Supp t) :
    kappa E f t (FModule.Strata.top (diagram E f).X t h) =
      FModule.Strata.top E.X (t.along f) (suppAlong f t h) :=
  Subtype.ext (alongF_top f)

def pomega (t : FlowTriple (Generators.pullback f P)) (h : (diagram E f).X.Supp t)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram E f).X t h)) :
    ↥((pO c f t (FModule.Strata.top (diagram E f).X t h)).fiber x) :=
  (pfib c f t _ x).symm (omegaAt c (t.along f) (suppAlong f t h) _ (kappa_top f t h)
    (Atlas.cornerHomeo E f t _ x))

theorem pfib_pomega (t : FlowTriple (Generators.pullback f P)) (h : (diagram E f).X.Supp t)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram E f).X t h)) :
    pfib c f t _ x (pomega c f t h x) = omegaAt c (t.along f) (suppAlong f t h) _
      (kappa_top f t h) (Atlas.cornerHomeo E f t _ x) :=
  (pfib c f t _ x).apply_symm_apply _

theorem pomega_section (t : FlowTriple (Generators.pullback f P))
    (h : (diagram E f).X.Supp t) :
    GA.IsSection (pO c f t (FModule.Strata.top (diagram E f).X t h)) Set.univ
      (fun x => pomega c f t h x.val) := by
  refine (TransportOrient.isSection_pullback_iff (Atlas.cornerHomeo E f t _)
    (c.O (t.along f) (kappa E f t (FModule.Strata.top (diagram E f).X t h))) Set.univ
    (fun x => pomega c f t h x.val) Set.univ
    (fun y => omegaAt c (t.along f) (suppAlong f t h) _ (kappa_top f t h) y.val)
    (univ_image f t _) (fun x y hy => ?_)).2
    (omegaAt_section c (t.along f) (suppAlong f t h) _ (kappa_top f t h))
  obtain ⟨y, hy'⟩ := y
  dsimp only at hy ⊢
  subst hy
  exact heq_of_eq (pfib_pomega c f t h x.val).symm

theorem theta_pomega (t : FlowTriple (Generators.pullback f P)) (h : (diagram E f).X.Supp t)
    {T : FlowTriple P} (hT : t.along f = T) (h' : E.X.Supp T)
    (hS : HEq (kappa E f t (FModule.Strata.top (diagram E f).X t h))
      (FModule.Strata.top E.X T h'))
    (z : CornerSpace (diagram E f).toFlowCategoryDiagram t
      (FModule.Strata.top (diagram E f).X t h))
    (w : CornerSpace E.toFlowCategoryDiagram T (FModule.Strata.top E.X T h'))
    (e : HEq z.val w.val) :
    theta c f t _ hT hS z w e (pomega c f t h z) = c.ω T h' w :=
  eq_of_heq ((theta_heq c f t _ hT hS z w e _).trans
    ((heq_of_eq (pfib_pomega c f t h z)).trans
      (omegaAt_heq c hT (suppAlong f t h) h' _ (kappa_top f t h) _ w e)))

/-- The inner law: `d(f*ω)` on a face is `dω` on the image face. -/
theorem pfib_pd_pomega (t : FlowTriple (Generators.pullback f P))
    (h : (diagram E f).X.Supp t) (s' : (diagram E f).X.Strata t)
    (hs : s' ≤ FModule.Strata.top (diagram E f).X t h)
    (z : CornerSpace (diagram E f).toFlowCategoryDiagram t s')
    (S' : E.X.Strata (t.along f)) (hS' : kappa E f t s' = S')
    (hS : S' ≤ FModule.Strata.top E.X (t.along f) (suppAlong f t h))
    (q : E.X.obj (t.along f)) (hq : z.val = q)
    (hq' : (E.stratification (t.along f)).level q ≤ S') :
    HEq (pfib c f t s' z (pd c f t _ (pomega c f t h) s' hs z.val z.property))
      (c.d (t.along f) (FModule.Strata.top E.X (t.along f) (suppAlong f t h))
        (c.ω (t.along f) (suppAlong f t h)) S' hS q hq') := by
  have hν : pnu c f t (FModule.Strata.top (diagram E f).X t h) (pomega c f t h) =
      fun y => omegaAt c (t.along f) (suppAlong f t h) _ (kappa_top f t h) y :=
    funext fun y => (pfib c f t _ _).apply_symm_apply _
  have hd : pfib c f t s' z (pd c f t _ (pomega c f t h) s' hs z.val z.property) =
      c.d (t.along f) (kappa E f t (FModule.Strata.top (diagram E f).X t h))
        (pnu c f t _ (pomega c f t h)) (kappa E f t s') ((kappa E f t).monotone hs) z.val
        ((level_le_iff f t s' z.val).1 z.property) :=
    (pfib c f t s' z).apply_symm_apply _
  rw [hd, hν]
  exact d_congr c (t.along f) (kappa_top f t h) _ _
    (fun x y hxy => omegaAt_heq c rfl _ _ _ (kappa_top f t h) x y (heq_of_eq hxy)) hS' _ hS _ q
    hq _ hq'

/-! ### Product isomorphisms -/

section Prod

variable (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
  (q : (Generators.pullback f P).gen (Y.vertexAt t.σ k))
  (hl : 0 < k.val ∨ (Generators.pullback f P).action _ t.p <
    (Generators.pullback f P).action _ q)
  (hr : k.val < t.n ∨ (Generators.pullback f P).action _ q <
    (Generators.pullback f P).action _ t.q)
  (h₁ : (diagram E f).X.Supp (t.left k q hl)) (h₂ : (diagram E f).X.Supp (t.right k q hr))

include h₁ in
theorem suppLeft : E.X.Supp ((t.along f).left k (castVertexAt f t.σ k q)
    (left_cond_along f t k q hl)) :=
  FlowTriple.along_left f t k q hl ▸ suppAlong f _ h₁

include h₂ in
theorem suppRight : E.X.Supp ((t.along f).right k (castVertexAt f t.σ k q)
    (right_cond_along f t k q hr)) :=
  FlowTriple.along_right f t k q hr ▸ suppAlong f _ h₂

theorem kappa_left :
    HEq (kappa E f _ (FModule.Strata.top (diagram E f).X _ h₁))
      (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁)) :=
  (heq_of_eq (kappa_top f _ h₁)).trans
    (top_heq E.X (FlowTriple.along_left f t k q hl) _ _)

theorem kappa_right :
    HEq (kappa E f _ (FModule.Strata.top (diagram E f).X _ h₂))
      (FModule.Strata.top E.X _ (suppRight f t k q hr h₂)) :=
  (heq_of_eq (kappa_top f _ h₂)).trans
    (top_heq E.X (FlowTriple.along_right f t k q hr) _ _)

theorem kappa_productFace :
    kappa E f t (productFace (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂) =
      productFace (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl) (right_cond_along f t k q hr) (suppLeft f t k q hl h₁)
        (suppRight f t k q hr h₂) := by
  refine Subtype.ext ?_
  refine along_concat f t k q hl hr _ _ _ _ ?_ ?_
  · show SameData (alongF f (FlowFactors.top (t.left k q hl))) (FlowFactors.top _)
    rw [alongF_top]
    exact sameData_top (FlowTriple.along_left f t k q hl)
  · show SameData (alongF f (FlowFactors.top (t.right k q hr))) (FlowFactors.top _)
    rw [alongF_top]
    exact sameData_top (FlowTriple.along_right f t k q hr)

theorem prodPoint_along (a : (diagram E f).X.obj (t.left k q hl))
    (b : (diagram E f).X.obj (t.right k q hr)) :
    prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr a b =
      prodPoint (D := E.toFlowCategoryDiagram) (t.along f) k (castVertexAt f t.σ k q)
        (left_cond_along f t k q hl) (right_cond_along f t k q hr)
        (eqToHom (congrArg E.X.obj (FlowTriple.along_left f t k q hl)) a)
        (eqToHom (congrArg E.X.obj (FlowTriple.along_right f t k q hr)) b) :=
  congrArg (fun z => E.X.prod (t.along f) k (castVertexAt f t.σ k q)
    (left_cond_along f t k q hl) (right_cond_along f t k q hr) z)
    (tensorHom_eqToHom_apply (congrArg E.X.obj (FlowTriple.along_left f t k q hl))
      (congrArg E.X.obj (FlowTriple.along_right f t k q hr)) a b)

/-- The image of a point of the left factor. -/
def ptLeft (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.left k q hl)
    (FModule.Strata.top (diagram E f).X _ h₁)) :
    CornerSpace E.toFlowCategoryDiagram ((t.along f).left k (castVertexAt f t.σ k q)
      (left_cond_along f t k q hl)) (FModule.Strata.top E.X _ (suppLeft f t k q hl h₁)) :=
  ⟨eqToHom (congrArg E.X.obj (FlowTriple.along_left f t k q hl)) x.val,
    FModule.Strata.le_top E.X _ _ _⟩

def ptRight (y : CornerSpace (diagram E f).toFlowCategoryDiagram (t.right k q hr)
    (FModule.Strata.top (diagram E f).X _ h₂)) :
    CornerSpace E.toFlowCategoryDiagram ((t.along f).right k (castVertexAt f t.σ k q)
      (right_cond_along f t k q hr)) (FModule.Strata.top E.X _ (suppRight f t k q hr h₂)) :=
  ⟨eqToHom (congrArg E.X.obj (FlowTriple.along_right f t k q hr)) y.val,
    FModule.Strata.le_top E.X _ _ _⟩

theorem ptLeft_heq (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.left k q hl)
    (FModule.Strata.top (diagram E f).X _ h₁)) :
    HEq x.val (ptLeft f t k q hl h₁ x).val :=
  (eqToHom_apply_heq (congrArg E.X.obj (FlowTriple.along_left f t k q hl)) x.val).symm

theorem ptRight_heq (y : CornerSpace (diagram E f).toFlowCategoryDiagram (t.right k q hr)
    (FModule.Strata.top (diagram E f).X _ h₂)) :
    HEq y.val (ptRight f t k q hr h₂ y).val :=
  (eqToHom_apply_heq (congrArg E.X.obj (FlowTriple.along_right f t k q hr)) y.val).symm

def pprodIso (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁))
    (y : CornerSpace (diagram E f).toFlowCategoryDiagram (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂)) :
    (↥((pO c f (t.left k q hl) (FModule.Strata.top (diagram E f).X _ h₁)).fiber x) ⊗[ℤ]
      ↥((pO c f (t.right k q hr) (FModule.Strata.top (diagram E f).X _ h₂)).fiber y)) ≃ₗ[ℤ]
      ↥((pO c f t (productFace (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)).fiber
        ⟨prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val y.val,
          productFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂ x y⟩) :=
  (TensorProduct.congr
    (theta c f _ _ (FlowTriple.along_left f t k q hl) (kappa_left f t k q hl h₁) x
      (ptLeft f t k q hl h₁ x) (ptLeft_heq f t k q hl h₁ x))
    (theta c f _ _ (FlowTriple.along_right f t k q hr) (kappa_right f t k q hr h₂) y
      (ptRight f t k q hr h₂ y) (ptRight_heq f t k q hr h₂ y))).trans
    ((c.prodIso (t.along f) k (castVertexAt f t.σ k q) (left_cond_along f t k q hl)
      (right_cond_along f t k q hr) (suppLeft f t k q hl h₁) (suppRight f t k q hr h₂)
      (ptLeft f t k q hl h₁ x) (ptRight f t k q hr h₂ y)).trans
      (theta c f t _ rfl (heq_of_eq (kappa_productFace f t k q hl hr h₁ h₂)) _ _
        (heq_of_eq (prodPoint_along f t k q hl hr x.val y.val))).symm)

theorem pprod_law (h : (diagram E f).X.Supp t)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.left k q hl)
      (FModule.Strata.top (diagram E f).X _ h₁))
    (y : CornerSpace (diagram E f).toFlowCategoryDiagram (t.right k q hr)
      (FModule.Strata.top (diagram E f).X _ h₂)) :
    pprodIso c f t k q hl hr h₁ h₂ x y
        (pomega c f (t.left k q hl) h₁ x ⊗ₜ pomega c f (t.right k q hr) h₂ y) =
      paritySign (((k : ℕ) : ℤ) + (Generators.pullback f P).grade (Y.vertex t.σ) t.p) •
        pd c f t (FModule.Strata.top (diagram E f).X t h) (pomega c f t h)
          (productFace (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂)
          (productFace_incidence (D := (diagram E f).toFlowCategoryDiagram)
            t h k q hl hr h₁ h₂).1
          (prodPoint (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr x.val y.val)
          (productFace_point_le (D := (diagram E f).toFlowCategoryDiagram)
            t k q hl hr h₁ h₂ x y) := by
  have hp : P.grade (Z.vertex (t.along f).σ) (t.along f).p =
      (Generators.pullback f P).grade (Y.vertex t.σ) t.p :=
    congrArg (fun x : P.total => P.grade x.1 x.2) (FlowTriple.along_p_total f t)
  simp only [pprodIso, LinearEquiv.trans_apply, TensorProduct.congr_tmul]
  rw [theta_pomega c f (t.left k q hl) h₁, theta_pomega c f (t.right k q hr) h₂,
    c.prod_law (t.along f) (suppAlong f t h), hp, LinearEquiv.symm_apply_eq, map_smul]
  refine congrArg _ (eq_of_heq ?_)
  refine HEq.trans ?_ (theta_heq c f t _ rfl
    (heq_of_eq (kappa_productFace f t k q hl hr h₁ h₂)) _ _
    (heq_of_eq (prodPoint_along f t k q hl hr x.val y.val)) _).symm
  exact (pfib_pd_pomega c f t h _ _ ⟨_, productFace_point_le
    (D := (diagram E f).toFlowCategoryDiagram) t k q hl hr h₁ h₂ x y⟩ _
    (kappa_productFace f t k q hl hr h₁ h₂) _ _
    (prodPoint_along f t k q hl hr x.val y.val) _).symm

end Prod

/-! ### Face isomorphisms -/

section Face

variable (t : FlowTriple (Generators.pullback f P)) (k : Fin (t.n + 1))
  (h0 : 0 < k.val) (hn : k.val < t.n) (h' : (diagram E f).X.Supp (t.omit k h0 hn))

include h' in
theorem suppOmit : E.X.Supp ((t.along f).omit k h0 hn) :=
  FlowTriple.along_omit f t k h0 hn ▸ suppAlong f _ h'

theorem kappa_omit :
    HEq (kappa E f _ (FModule.Strata.top (diagram E f).X _ h'))
      (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h')) :=
  (heq_of_eq (kappa_top f _ h')).trans
    (top_heq E.X (FlowTriple.along_omit f t k h0 hn) _ _)

theorem kappa_omittedFace :
    kappa E f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h') =
      omittedFace (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
        (suppOmit f t k h0 hn h') := by
  refine Subtype.ext ?_
  refine along_insertVertex f t k h0 hn _ _ ?_
  show SameData (alongF f (FlowFactors.top (t.omit k h0 hn))) (FlowFactors.top _)
  rw [alongF_top]
  exact sameData_top (FlowTriple.along_omit f t k h0 hn)

theorem facePoint_along (a : (diagram E f).X.obj (t.omit k h0 hn)) :
    facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn a =
      facePoint (D := E.toFlowCategoryDiagram) (t.along f) k h0 hn
        (eqToHom (congrArg E.X.obj (FlowTriple.along_omit f t k h0 hn)) a) :=
  rfl

def ptOmit (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.omit k h0 hn)
    (FModule.Strata.top (diagram E f).X _ h')) :
    CornerSpace E.toFlowCategoryDiagram ((t.along f).omit k h0 hn)
      (FModule.Strata.top E.X _ (suppOmit f t k h0 hn h')) :=
  ⟨eqToHom (congrArg E.X.obj (FlowTriple.along_omit f t k h0 hn)) x.val,
    FModule.Strata.le_top E.X _ _ _⟩

theorem ptOmit_heq (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.omit k h0 hn)
    (FModule.Strata.top (diagram E f).X _ h')) :
    HEq x.val (ptOmit f t k h0 hn h' x).val :=
  (eqToHom_apply_heq (congrArg E.X.obj (FlowTriple.along_omit f t k h0 hn)) x.val).symm

def pfaceIso (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.omit k h0 hn)
    (FModule.Strata.top (diagram E f).X _ h')) :
    ↥((pO c f (t.omit k h0 hn) (FModule.Strata.top (diagram E f).X _ h')).fiber x) ≃ₗ[ℤ]
      ↥((pO c f t (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')).fiber
        ⟨facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val,
          omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x⟩) :=
  (theta c f _ _ (FlowTriple.along_omit f t k h0 hn) (kappa_omit f t k h0 hn h') x
    (ptOmit f t k h0 hn h' x) (ptOmit_heq f t k h0 hn h' x)).trans
    ((c.faceIso (t.along f) k h0 hn (suppOmit f t k h0 hn h') (ptOmit f t k h0 hn h' x)).trans
      (theta c f t _ rfl (heq_of_eq (kappa_omittedFace f t k h0 hn h')) _ _
        (heq_of_eq (facePoint_along f t k h0 hn x.val))).symm)

theorem pface_law (h : (diagram E f).X.Supp t)
    (x : CornerSpace (diagram E f).toFlowCategoryDiagram (t.omit k h0 hn)
      (FModule.Strata.top (diagram E f).X _ h')) :
    -(pfaceIso c f t k h0 hn h' x (pomega c f (t.omit k h0 hn) h' x)) =
      paritySign (((k : ℕ) : ℤ) + (Generators.pullback f P).grade (Y.vertex t.σ) t.p) •
        pd c f t (FModule.Strata.top (diagram E f).X t h) (pomega c f t h)
          (omittedFace (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h')
          (omittedFace_incidence (D := (diagram E f).toFlowCategoryDiagram) t h k h0 hn h').1
          (facePoint (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn x.val)
          (omittedFace_point_le (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x) := by
  have hp : P.grade (Z.vertex (t.along f).σ) (t.along f).p =
      (Generators.pullback f P).grade (Y.vertex t.σ) t.p :=
    congrArg (fun x : P.total => P.grade x.1 x.2) (FlowTriple.along_p_total f t)
  simp only [pfaceIso, LinearEquiv.trans_apply]
  rw [theta_pomega c f (t.omit k h0 hn) h', ← map_neg,
    c.face_law (t.along f) (suppAlong f t h), hp, LinearEquiv.symm_apply_eq, map_smul]
  refine congrArg _ (eq_of_heq ?_)
  refine HEq.trans ?_ (theta_heq c f t _ rfl
    (heq_of_eq (kappa_omittedFace f t k h0 hn h')) _ _
    (heq_of_eq (facePoint_along f t k h0 hn x.val)) _).symm
  exact (pfib_pd_pomega c f t h _ _ ⟨_, omittedFace_point_le
    (D := (diagram E f).toFlowCategoryDiagram) t k h0 hn h' x⟩ _
    (kappa_omittedFace f t k h0 hn h') _ _
    (facePoint_along f t k h0 hn x.val) _).symm

end Face

end Pull

end ImplicitAtlas.Full.FA.ResolutionPullback.CoreData

namespace ImplicitAtlas.Full.FA.ResolutionPullback

open ImplicitAtlas.Full.FA.CornerAtlas CoreData

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
variable {E : EquivariantFlowCategoryDiagram Z P H} {A : EquivariantCornerAtlas E}

/-- Definition 7.2.6 and Remark 7.5.4: the canonical pullback `f*ω` of the (unpinned) coherent
orientation data, along the canonical pullback atlas `f*A`. -/
def orientationCore (c : CoherentOrientationCore A.toCornerAtlas) {Y : SemiBase.{0}}
    (f : SemiBase.Hom Y Z) : CoherentOrientationCore (ResolutionPullback.atlas A f).toCornerAtlas where
  O := pO c f
  isOrientation := pIdent c f
  orientationCompatible := pCompatible c f
  locallyOrientable := pLocallyOrientable c f
  d := pd c f
  boundaryIso := pbiso c f
  boundaryReadout := pboundaryReadout c f
  boundarySection := pboundarySection c f
  normalData := pnormalData f c.normalData
  ω := pomega c f
  ω_section := pomega_section c f
  prodIso := pprodIso c f
  faceIso := pfaceIso c f
  prod_law t h k q hl hr h₁ h₂ x y := pprod_law c f t k q hl hr h₁ h₂ h x y
  face_law t h k h0 hn h' x := pface_law c f t k h0 hn h' h x
  doubleFace := pdoubleFace c f

end ImplicitAtlas.Full.FA.ResolutionPullback

end
