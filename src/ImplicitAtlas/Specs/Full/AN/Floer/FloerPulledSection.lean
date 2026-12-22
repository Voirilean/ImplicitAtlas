import ImplicitAtlas.Specs.Full.AN.Floer.FloerFibreMap
import ImplicitAtlas.Specs.Full.AN.Floer.FloerVerticalPerturbation

/-!
# One pulled-back vertical perturbation over the glued curves

Pardon, Appendix C.1.4, pp. 168–169, (C.1.5)–(C.1.6): for **one** summand `β` the real linear map
`λ_β : E_β → C^∞(C_{0,2+r_β} × M, Ω^{0,1} ⊗_ℝ TM)` (`FloerVerticalPerturbation`) is pulled back
along the actual fibre identification `φ_β : ((C_α)_β)^{st} → C_{0,2+r_β}` (`FloerFibreMap`, which
already includes the contraction of unstable components), extended by zero outside `(C_α)_β`, and
lifted to `C₀ × M`.  The sum over `β ∈ I` and the smoothness of the total `λ` are *not* part of this
module; they are assembled in the parent card through `FloerObstruction.assemble`.

Design (Lean coordinates):

* a point of `C₀` is `q : T.Preimage = (branch, point of the sphere)`; the point of `M` is `m`;
  the parameters are `z : S.LambdaCoordinates D = (bubble, main, cylinder deformation, marks)`;
  the gluing parameter of `C_α` is `α(z)` and the complex structure is `j_y`,
  `y = z.2.2.1`, given by `D.complexFamily y`;
* `pulledForm` is the real one-form `v ↦ λ_β(e)(φ_β(q), m)(dφ_β v) ∈ T_m M`, composed with the actual
  vertical differential of the partial composite `C₀ → C_α → (C_α)_β → ((C_α)_β)^st → C_{0,2+r_β}`
  and defined to be zero away from the smooth, retained part of the subcurve;
* `FloerPulledSection` records the *choice* of the shrunken parameter neighbourhood and the
  vanishing of the pulled-back form over the bubble ends, the main ends and the necks (this is the
  condition "the ends of `C₀` were chosen small enough"); nothing else, in particular no smoothness;
* `lift` is the real linear map `E_β → Hom(T_qC₀, T_mM × T_mM)` given by the pair `(η, η ∘ j_y)`
  (the real model of `Ω^{0,1}_{C₀,j_y} ⊗_ℝ TM` before the projection to the `J`-antilinear part,
  which is left to the later card);
* `IsSmooth` is the joint smoothness of `lift` on the parameters, the source point and `M`, defined
  through evaluation on tangent vectors; `SmoothFromLocal` is the statement that it follows from
  the joint smoothness of the fibre map (the smoothness of `λ_β` is a field of the perturbation).
-/

noncomputable section
open scoped Manifold ContDiff Classical Topology
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

/-! ## The regions of `C₀` over which the pulled-back form must vanish -/

section Regions
variable {n k : ℕ} {T : FloerCylinderTree k} {p : FloerMorsePath n k}

/-- The (fixed) disks of the bubble ends of the normalization, including the nodes. -/
def FloerCylinderDeformation.bubbleEndRegion (D : FloerCylinderDeformation T p) : Set T.Preimage :=
  {q | ∃ e : Fin T.nBubble × Fin 2, q ∈ bubbleDisk T D.bubbleEnd e}

/-- The main ends of the normalization: the punctures `q_i` and the points with `|s| ≥ N`. -/
def FloerCylinderDeformation.mainEndRegion (D : FloerCylinderDeformation T p) : Set T.Preimage :=
  {q | ∃ i, q.1 = T.main i ∧ q.2 ∈ mainEnd T D.N i}

/-- The points of `C₀` identified with a different point of `C₀` in the glued curve `C_α`:
the necks. -/
def FloerCylinderDeformation.neckRegion (D : FloerCylinderDeformation T p)
    (α : GluingParams T.nBubble k) : Set T.Preimage :=
  {q | ∃ q', q' ≠ q ∧ D.Partner α q q'}

end Regions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
  {u : FloerSmoothBuilding σ T p γminus γplus} {Dm : FloerMorseDeformation σ.Orbit p u.orbit st}
  {ι : Type} [Fintype ι]
  {S : FloerSlices u Dm ι} {D : FloerCylinderDeformation T p}
  {Bm Cm : Type} [TopologicalSpace Bm] [TopologicalSpace Cm]
  {EBm : Type} [NormedAddCommGroup EBm] [NormedSpace ℝ EBm] {HBm : Type} [TopologicalSpace HBm]
  {ECm : Type} [NormedAddCommGroup ECm] [NormedSpace ℝ ECm] {HCm : Type} [TopologicalSpace HCm]
  {IBm : ModelWithCorners ℝ EBm HBm} {ICm : ModelWithCorners ℝ ECm HCm}
  [ChartedSpace HBm Bm] [ChartedSpace HCm Cm]
  {Csub : FloerMarkedSubcurve S D} {β : ι}
  {U : FloerUniversalCurve (S.obstructionRanks β) Bm Cm IBm ICm}
  {V : FloerObstruction (S.obstructionRanks β)}
  (L : FloerVerticalPerturbation U V I M) (F : FloerFibreMap Csub β U)

/-- The complex structure `j_y` of the glued curve at the point `q` of `C₀`
(`y` is the deformation coordinate of `z`), as a real linear endomorphism of `T_q C₀`. -/
def sourceJ (z : S.LambdaCoordinates D) (q : T.Preimage) :
    TangentSpace 𝓘(ℝ, ℂ) q.2 →ₗ[ℝ] TangentSpace 𝓘(ℝ, ℂ) q.2 :=
  (D.complexFamily z.2.2.1 q.1 q.2 : ℂ →L[ℝ] ℂ).toLinearMap

theorem sourceJ_sq (z : S.LambdaCoordinates D) (hz : z ∈ S.lambdaDomain D) (q : T.Preimage)
    (v : TangentSpace 𝓘(ℝ, ℂ) q.2) : sourceJ z q (sourceJ z q v) = -v :=
  D.square z.2.2.1 hz.2 q.1 q.2 v

/-- The condition under which the one-term pullback is evaluated: the representative of `q` is a
retained point of the block `β` in a whole neighbourhood, and its image under `φ_β` is a smooth
point of the fibre. -/
def PullbackDomain (z : S.LambdaCoordinates D) (h : z ∈ F.domain) (q : T.Preimage) : Prop :=
  {w | (q.1, w) ∈ FloerFibreMap.retained Csub β z (F.subset h)} ∈ 𝓝 q.2 ∧
    F.spatial z h q.1 q.2 ∈ U.family.family.smoothLocus IBm ICm

/-- **The single-term pullback form** (C.1.4): for `e ∈ E_β`, the real one-form
`T_q C₀ → T_m M`, `v ↦ λ_β(e)(φ_β(q), m)(dφ_β v)`, where `dφ_β` is the actual real vertical
differential of the partial composite `C₀ → C_α → (C_α)_β → ((C_α)_β)^st → C_{0,2+r_β}` (the contraction
is part of `F`), evaluated with the perturbation `L` at the same point `m` of `M`.  It is zero at
points of `C₀` outside the retained block, at non-smooth points of the fibre and wherever the
partial composite is not defined; no smoothness is asserted. -/
def pulledForm (z : S.LambdaCoordinates D) (h : z ∈ F.domain) (q : T.Preimage) (m : M) :
    V.carrier →ₗ[ℝ] (TangentSpace 𝓘(ℝ, ℂ) q.2 →ₗ[ℝ] TangentSpace I m) :=
  if hq : PullbackDomain F z h q then
    L.pull (F.spatial z h q.1 q.2) hq.2 m (F.verticalDerivative z h q.1 q.2 hq.1 hq.2)
  else 0

theorem pulledForm_of_domain (z : S.LambdaCoordinates D) (h : z ∈ F.domain) (q : T.Preimage)
    (m : M) (hq : PullbackDomain F z h q) :
    pulledForm L F z h q m =
      L.pull (F.spatial z h q.1 q.2) hq.2 m (F.verticalDerivative z h q.1 q.2 hq.1 hq.2) :=
  dif_pos hq

theorem pulledForm_of_not_domain (z : S.LambdaCoordinates D) (h : z ∈ F.domain) (q : T.Preimage)
    (m : M) (hq : ¬ PullbackDomain F z h q) : pulledForm L F z h q m = 0 :=
  dif_neg hq

/-- Extension by zero outside the retained block `(C_α)_β`. -/
theorem pulledForm_of_not_retained (z : S.LambdaCoordinates D) (h : z ∈ F.domain)
    (q : T.Preimage) (m : M) (hq : q ∉ FloerFibreMap.retained Csub β z (F.subset h)) :
    pulledForm L F z h q m = 0 :=
  pulledForm_of_not_domain L F z h q m fun hd => by
    have hmem := mem_of_mem_nhds hd.1
    exact hq hmem

/-- The extension by zero outside the marked subcurve: a retained point outside the block of `β`
is not on `(C_α)_β`. -/
theorem pulledForm_of_not_block (z : S.LambdaCoordinates D) (h : z ∈ F.domain)
    (q : T.Preimage) (m : M) (hq : q ∉ Dm.fit.subcurve T (S.block β)) :
    pulledForm L F z h q m = 0 :=
  pulledForm_of_not_retained L F z h q m fun hr => hq hr.2

/-- Over a contracted component the partial composite is constant (the contraction map comes
first), so its differential, hence the pullback, is zero. -/
theorem pulledForm_of_contracted (z : S.LambdaCoordinates D) (h : z ∈ F.domain) (q : T.Preimage)
    (m : M) (hc : Csub.contracts z (F.subset h) β q.1) : pulledForm L F z h q m = 0 := by
  by_cases hq : PullbackDomain F z h q
  · rw [pulledForm_of_domain L F z h q m hq]
    have hd : F.verticalDerivative z h q.1 q.2 hq.1 hq.2 = 0 := by
      apply LinearMap.ext
      intro v
      apply Subtype.ext
      have := F.contracted_derivative_zero z h q.1 hc q.2 hq.1
      exact DFunLike.congr_fun this v
    rw [hd]
    apply LinearMap.ext
    intro e
    apply LinearMap.ext
    intro v
    simp [FloerVerticalPerturbation.pull]
  · exact pulledForm_of_not_domain L F z h q m hq

/-- Support condition: the perturbation vanishes on the open neighbourhood `W` of the special
locus `U.special × M` (nodes, ends and marks of the fibre); the pullback vanishes at every
`(q, m)` whose image `(φ_β(q), m)` lies in `W`. -/
theorem pulledForm_of_special (z : S.LambdaCoordinates D) (h : z ∈ F.domain) (q : T.Preimage)
    (m : M) (W : Set (Cm × M))
    (hW : ∀ e c (hc : c ∈ U.family.family.smoothLocus IBm ICm) x, (c, x) ∈ W →
      L.value e ⟨c, hc⟩ x = 0)
    (hm : (F.spatial z h q.1 q.2, m) ∈ W) : pulledForm L F z h q m = 0 := by
  by_cases hq : PullbackDomain F z h q
  · rw [pulledForm_of_domain L F z h q m hq]
    apply LinearMap.ext
    intro e
    apply LinearMap.ext
    intro v
    change (L.value e ⟨F.spatial z h q.1 q.2, hq.2⟩ m)
      ((F.verticalDerivative z h q.1 q.2 hq.1 hq.2) v) = 0
    rw [hW e _ hq.2 m hm]
    rfl
  · exact pulledForm_of_not_domain L F z h q m hq

/-- Compatibility of the spatial value with the gluing of necks: two retained representatives that
are identified in `C_α` have the same image under the partial composite
`C₀ → C_α → (C_α)_β → ((C_α)_β)^st → C_{0,2+r_β}`. -/
theorem composite_of_identification (z : S.LambdaCoordinates D) (h : z ∈ F.domain)
    (q r : FloerFibreMap.retained Csub β z (F.subset h))
    (hqr : D.Identification (Csub.alpha z (F.subset h)) q.val r.val) :
    F.composite z h q = F.composite z h r := by
  have e : FloerFibreMap.glue Csub β z (F.subset h) q = FloerFibreMap.glue Csub β z (F.subset h) r :=
    Subtype.ext (Quotient.sound (Relation.EqvGen.rel _ _ hqr))
  unfold FloerFibreMap.composite FloerFibreMap.descend
  rw [e]

/-- The same for partners in either order. -/
theorem composite_of_partner (z : S.LambdaCoordinates D) (h : z ∈ F.domain)
    (q r : FloerFibreMap.retained Csub β z (F.subset h))
    (hqr : D.Partner (Csub.alpha z (F.subset h)) q.val r.val) :
    F.composite z h q = F.composite z h r := by
  rcases hqr with hqr | hqr
  · exact composite_of_identification F z h q r hqr
  · exact (composite_of_identification F z h r q hqr).symm


/-! ## The pulled section: parameter neighbourhood, vanishing over ends/necks, the lift to `C₀` -/

/-- **One pulled-back summand of (C.1.6).**  The data of the choice "ends and parameter neighbourhood
small enough" (Pardon C.1.4: *we may assume the ends of `C₀` were chosen small enough so that this
section vanishes over the ends/necks of `C_α`*): a relative neighbourhood `domain` of the origin of
`LambdaCoordinates` inside the domain of the fibre map, and the vanishing of the pulled-back form

* over the bubble ends (`bubbleEndRegion`, including the nodes),
* over the main ends (`mainEndRegion`, `|s| ≥ N` and the two punctures), and
* over the necks of the glued curve (the points identified with a different point of `C₀`).

No smoothness, no existence for given ends and no compatibility between different `β` is part of
the data. -/
structure FloerPulledSection where
  domain : Set (S.LambdaCoordinates D)
  near : domain ∈ 𝓝[S.lambdaDomain D] (S.lambdaOrigin D)
  origin : S.lambdaOrigin D ∈ domain
  subset : domain ⊆ F.domain
  vanish_bubble : ∀ z (hz : z ∈ domain), ∀ q ∈ D.bubbleEndRegion, ∀ m : M,
    pulledForm L F z (subset hz) q m = 0
  vanish_main : ∀ z (hz : z ∈ domain), ∀ q ∈ D.mainEndRegion, ∀ m : M,
    pulledForm L F z (subset hz) q m = 0
  vanish_neck : ∀ z (hz : z ∈ domain),
    ∀ q ∈ D.neckRegion (Csub.alpha z (F.subset (subset hz))), ∀ m : M,
      pulledForm L F z (subset hz) q m = 0

namespace FloerPulledSection
variable {L F} (P : FloerPulledSection L F)
  (z : S.LambdaCoordinates D) (q : T.Preimage) (m : M)

/-- The one-term pullback form `v ↦ λ_β(e)(φ_β(q), m)(dφ_β v)` of the pulled section, for
every parameter: zero outside the shrunken parameter neighbourhood. -/
def pullback : V.carrier →ₗ[ℝ] (TangentSpace 𝓘(ℝ, ℂ) q.2 →ₗ[ℝ] TangentSpace I m) :=
  if hz : z ∈ P.domain then pulledForm L F z (P.subset hz) q m else 0

theorem pullback_of_mem (hz : z ∈ P.domain) :
    P.pullback z q m = pulledForm L F z (P.subset hz) q m := dif_pos hz

theorem pullback_of_not_mem (hz : z ∉ P.domain) : P.pullback z q m = 0 := dif_neg hz

/-- **The lift to `C₀ × M`**: for `e ∈ E_β`, a real cotangent tensor `T_q C₀ → T_m M × T_m M`,
the pair `(η, η ∘ j_y)` representing `η^{0,1}` with respect to the complex structure `j_y` of the
glued curve in the real model of the complexification of `T_m M` (as `FloerVerticalPerturbation.tensorValue`).
The later `J`-projection is not applied.  It is real linear in `e` and uses the common parameters `z`,
the source point `q ∈ C₀` and the point `m ∈ M`; the truncated part of `C₀` carries the zero tensor. -/
def lift : V.carrier →ₗ[ℝ]
    (TangentSpace 𝓘(ℝ, ℂ) q.2 →ₗ[ℝ] (TangentSpace I m × TangentSpace I m)) where
  toFun e := (P.pullback z q m e).prod ((P.pullback z q m e).comp (sourceJ z q))
  map_add' a b := by
    apply LinearMap.ext
    intro v
    simp [LinearMap.prod_apply]
  map_smul' t a := by
    apply LinearMap.ext
    intro v
    simp [LinearMap.prod_apply]

theorem lift_apply (e : V.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    P.lift z q m e v = (P.pullback z q m e v, P.pullback z q m e (sourceJ z q v)) := rfl

theorem lift_of_not_mem (hz : z ∉ P.domain) : P.lift z q m = 0 := by
  apply LinearMap.ext
  intro e
  apply LinearMap.ext
  intro v
  rw [lift_apply, P.pullback_of_not_mem z q m hz]
  simp

/-- **Single-term pullback formula**: inside the shrunken neighbourhood and over a smooth retained
point, the lift is the real tensor `(L(e)∘dφ_β, L(e)∘dφ_β∘j_y)` with `dφ_β` the actual vertical
differential of the partial composite. -/
theorem lift_of_domain (hz : z ∈ P.domain) (hq : PullbackDomain F z (P.subset hz) q)
    (e : V.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    P.lift z q m e v =
      (L.pull (F.spatial z (P.subset hz) q.1 q.2) hq.2 m
          (F.verticalDerivative z (P.subset hz) q.1 q.2 hq.1 hq.2) e v,
        L.pull (F.spatial z (P.subset hz) q.1 q.2) hq.2 m
          (F.verticalDerivative z (P.subset hz) q.1 q.2 hq.1 hq.2) e (sourceJ z q v)) := by
  rw [lift_apply, P.pullback_of_mem z q m hz, pulledForm_of_domain L F z (P.subset hz) q m hq]

/-- The fibre map is holomorphic at `q` when its vertical differential intertwines the complex
structure `j_y` of the glued curve with the vertical complex structure of the universal curve. -/
def HolomorphicAt (hz : z ∈ P.domain) (hq : PullbackDomain F z (P.subset hz) q) : Prop :=
  ∀ v : TangentSpace 𝓘(ℝ, ℂ) q.2,
    F.verticalDerivative z (P.subset hz) q.1 q.2 hq.1 hq.2 (sourceJ z q v) =
      U.geometry.j (F.spatial z (P.subset hz) q.1 q.2) hq.2
        (F.verticalDerivative z (P.subset hz) q.1 q.2 hq.1 hq.2 v)

/-- The real cotangent tensor of the lift is the tensor `(A, A ∘ j)` of the perturbation evaluated on
the differential of `φ_β`, as soon as the fibre map is holomorphic at `q`. -/
theorem lift_eq_tensorValue (hz : z ∈ P.domain) (hq : PullbackDomain F z (P.subset hz) q)
    (hhol : P.HolomorphicAt z q hz hq) (e : V.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    P.lift z q m e v =
      L.tensorValue e (F.spatial z (P.subset hz) q.1 q.2) hq.2 m
        (F.verticalDerivative z (P.subset hz) q.1 q.2 hq.1 hq.2 v) := by
  rw [P.lift_of_domain z q m hz hq]
  exact (L.pull_tensor e (F.spatial z (P.subset hz) q.1 q.2) hq.2 m
    (F.verticalDerivative z (P.subset hz) q.1 q.2 hq.1 hq.2) (sourceJ z q) hhol v).symm

/-- Antilinearity of the lift with respect to `j_y`, in the real model: `λ(j v) = (λ(v)₂, -λ(v)₁)`. -/
theorem lift_antilinear (hz : z ∈ P.domain) (e : V.carrier) (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    P.lift z q m e (sourceJ z q v) =
      ((P.lift z q m e v).2, -(P.lift z q m e v).1) := by
  rw [lift_apply, lift_apply]
  refine Prod.ext rfl ?_
  show P.pullback z q m e (sourceJ z q (sourceJ z q v)) = -(P.pullback z q m e v)
  rw [sourceJ_sq z (Csub.domain_mem z (F.subset (P.subset hz))) q v, map_neg]

/-- Zero padding: a vanishing pulled-back form gives the zero tensor. -/
theorem lift_eq_zero_of_form (hz : z ∈ P.domain)
    (h0 : pulledForm L F z (P.subset hz) q m = 0) : P.lift z q m = 0 := by
  apply LinearMap.ext
  intro e
  apply LinearMap.ext
  intro v
  rw [lift_apply, P.pullback_of_mem z q m hz, h0]
  simp

/-- **Vanishing on the ends**: over the bubble ends, the main ends and the necks of `C_α` the lift is
the zero tensor, for every parameter of the shrunken neighbourhood and every point of `M`. -/
def vanishesOnEnds : Prop :=
  ∀ (z : S.LambdaCoordinates D) (hz : z ∈ P.domain) (q : T.Preimage) (m : M),
    (q ∈ D.bubbleEndRegion ∨ q ∈ D.mainEndRegion ∨
      q ∈ D.neckRegion (Csub.alpha z (F.subset (P.subset hz)))) → P.lift z q m = 0

theorem vanishesOnEnds_holds : P.vanishesOnEnds := by
  intro z hz q m hq
  rcases hq with hq | hq | hq
  · exact P.lift_eq_zero_of_form z q m hz (P.vanish_bubble z hz q hq m)
  · exact P.lift_eq_zero_of_form z q m hz (P.vanish_main z hz q hq m)
  · exact P.lift_eq_zero_of_form z q m hz (P.vanish_neck z hz q hq m)

/-- The lift vanishes over the truncated part of `C₀` and outside the block: the points of `C₀` that
are not retained in `C_α`, or not on `(C_α)_β`, carry the zero tensor. -/
theorem lift_of_not_retained (hz : z ∈ P.domain)
    (hq : q ∉ FloerFibreMap.retained Csub β z (F.subset (P.subset hz))) : P.lift z q m = 0 :=
  P.lift_eq_zero_of_form z q m hz (pulledForm_of_not_retained L F z (P.subset hz) q m hq)

/-- Over a contracted branch the lift is zero. -/
theorem lift_of_contracted (hz : z ∈ P.domain)
    (hc : Csub.contracts z (F.subset (P.subset hz)) β q.1) : P.lift z q m = 0 :=
  P.lift_eq_zero_of_form z q m hz (pulledForm_of_contracted L F z (P.subset hz) q m hc)

/-- **Joint smoothness** of the lift (C.1.6) in the parameters (ambient real coordinates, as in
`FloerFibreMap.JointlySmooth`), the tangent vector at the source point of `C₀` and the point of
`M`, tested by evaluation on vectors: both components of the tensor `(η, η ∘ j_y)` are smooth maps
into the tangent bundle of `M`. -/
def IsSmooth : Prop :=
  letI := L.manifold
  ∀ (c : T.Branch) (e : V.carrier),
    ∃ g₁ g₂ : (FloerFibreMap.Coordinates S D × TangentBundle 𝓘(ℝ, ℂ) RiemannSphere) × M →
        TangentBundle I M,
      ContMDiffOn (((𝓘(ℝ, FloerFibreMap.Coordinates S D)).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))).prod I)
        I.tangent ∞ g₁ (((FloerFibreMap.coords S D '' P.domain) ×ˢ Set.univ) ×ˢ Set.univ) ∧
      ContMDiffOn (((𝓘(ℝ, FloerFibreMap.Coordinates S D)).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))).prod I)
        I.tangent ∞ g₂ (((FloerFibreMap.coords S D '' P.domain) ×ˢ Set.univ) ×ˢ Set.univ) ∧
      ∀ z ∈ P.domain, ∀ (w : RiemannSphere) (v : TangentSpace 𝓘(ℝ, ℂ) w) (m : M),
        g₁ ((FloerFibreMap.coords S D z, ⟨w, v⟩), m) = ⟨m, (P.lift z (c, w) m e v).1⟩ ∧
        g₂ ((FloerFibreMap.coords S D z, ⟨w, v⟩), m) = ⟨m, (P.lift z (c, w) m e v).2⟩

/-- The statement to be proved: the joint smoothness of the lift follows from the joint smoothness of
the fibre map `F` (smooth dependence of `φ_β` on the parameters, the points of `C₀` and the moving
marks), the smoothness of the perturbation `L` (a field of `L`), the smooth dependence of `j_y` on
`y` (a field of `D`) and the vanishing over the ends and necks.  It is *not* assumed anywhere. -/
def SmoothFromLocal : Prop := F.JointlySmooth → P.IsSmooth

end FloerPulledSection

end ImplicitAtlas.Full.AN
end
