import ImplicitAtlas.Specs.Full.AN.Floer.FloerPulledSection

/-!
# The linear map `λ : E → C^∞(…)` of the obstruction bundle (Pardon C.1.4)

Pardon, arXiv:1309.2370v6, Definition 10.3.1 (iii)–(iv), Definition 10.3.2 (v), Proposition 10.3.3,
Definition 10.6.1, Proposition 10.6.2 and Appendix C.1.4 (Linear map `λ`), pp. 103–104, 108–109,
168–169, equations (C.1.5), (C.1.6).

This module assembles the finitely many pieces of one thickening into the single object
`FloerPerturbation` and defines the linear map `λ` of (C.1.6).

## What is given

For every `β ∈ I` (the finite index set `ι` of the thickening data of `S : FloerSlices u Dm ι`):

* a finite dimensional real representation `E_β = V β` of the permutation group `S_{r_β}`
  (`FloerObstruction`), and the finite direct sum `E = ⊕_β E_β` (`FloerObstruction.Total V`, the
  product over the finite index set);
* the universal marked genus-zero curve `C_{0,2+r_β} → M_{0,2+r_β}` (`U β`,
  `FloerUniversalCurve (r_β)`; the base `Bm β`, the total space `Cm β` and their models with corners
  may depend on `β`);
* the real linear map `λ_β : E_β → C^∞(C_{0,2+r_β} × M, Ω^{0,1}_{C/M} ⊗_ℝ TM)` of (C.1.5)
  (`vertical β : FloerVerticalPerturbation`): `S_{r_β}`-equivariant, smooth in the sense of
  evaluation on vertical tangent vectors, vanishing in an open neighbourhood of
  `special × M` (nodes, ends and marks of the fibre);
* the identification `φ_β` of the (stabilized) marked subcurve with a fibre of `C_{0,2+r_β}`, together
  with the central identification `φ₀^β` (`fibreMap β : FloerFibreMap Csub β (U β)`, which is a family
  of marked isomorphisms *onto fibres* depending on `α, y, x¹,…,xʳ`, with the two ends and the `r_β`
  extra marks sent to the corresponding sections);
* the one-term pullbacks `λ_β(proj_{E_β} e) ∘ dφ_β`, extended by zero outside `(C_α)_β` and lifted to
  `C₀ × M` after shrinking the ends (`pulled β : FloerPulledSection`, defined in the card AN01ELP);
* the base vector `e₀ ∈ E` of the base point `(0, 0, 0, u₀, e₀, {x₀ⁱ})` of `𝓜(M)` (C.1.5).

## What is defined

* `FloerPerturbation.commonDomain`: the (shrunken) parameter neighbourhood on which *all* the
  summands are defined and satisfy the vanishing conditions;
* `FloerPerturbation.perturbation`: `λ(e)(α, y, x¹, …, xʳ, q, m)`, the sum over `β ∈ I` of the lifts
  `(P β).lift z q m (e β)`, i.e. the *real* cotangent tensor `T_q C₀ → T_m M × T_m M`, `v ↦ (η v, η (j_y v))`
  representing a section of `Ω^{0,1}_{C₀, j_y} ⊗_ℝ TM ⊆ Ω¹_{C₀} ⊗_ℝ TM` (the `J`-projection of (C.1.7) is
  *not* applied here);
* `FloerPerturbation.IsSmooth`: joint smoothness of `λ(e)` in the parameters, the point of `C₀` and the
  point of `M`, in the same evaluation-on-vectors model as `FloerPulledSection.IsSmooth`.

## Proved here (all elementary)

* `perturbation_apply` : `λ(e) = ∑_β (lift_β)(e_β)`, `perturbation_single` and `perturbation_baseVector`;
* `perturbation_antilinear` : `λ(j_y v) = (λ(v)₂, −λ(v)₁)` (type `(0,1)` for `j_y`);
* `perturbation_eq_zero_of_ends` : vanishing over the bubble ends, main ends and necks of `C_α`;
* `perturbation_eq_sum_tensorValue` : when the fibre maps are holomorphic, `λ` is the sum of the
  tensors `λ_β(e_β) ∘ dφ_β`;
* the central identification and the unstabilized identification of Proposition 10.3.3, the
  characterization of the contracted branches of Proposition 10.6.2.

## Statements (not proved here, not assumed anywhere)

* `SumSmoothStatement` : joint smoothness of each summand implies joint smoothness of the sum;
* `SmoothFromLocalStatement` : joint smoothness of the fibre maps implies joint smoothness of `λ`
  (this is the sentence "`λ` is of class `C^∞` since the partially defined composition
  `C₀ → C_α → (C_α)_β → C_{0,2+r_β}` depends smoothly on `α, y, x¹, …, xʳ`");
* `UniversalCurves` : the curves `U β` are universal (separate predicate of `FloerUniversalCurve`).

## Not claimed

No compactness, regularity or Fredholm property of any moduli space, nothing about the equation
(C.1.1)/(C.1.7), and no property of the base vector `e₀` (in particular not that `(u₀, e₀)` solves the
equation, which is the base-point theorem of the card AN01F).  No existence statement for the
neighbourhoods and no assertion that the ends of `C₀` can be chosen small enough.
-/

noncomputable section
open scoped Manifold ContDiff Classical Topology
namespace ImplicitAtlas.Full.AN
open FloerMorse GluingParams CylinderVariation

section Perturbation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : SymplecticStructure I M} {n k : ℕ} {σ : FloerHamiltonianSimplex symp n}
  {T : FloerCylinderTree k} {p : FloerMorsePath n k} {γminus : σ.Orbit 0}
  {γplus : σ.Orbit (Fin.last n)} {st : FloerStratum n σ.Orbit}
  {u : FloerSmoothBuilding σ T p γminus γplus} {Dm : FloerMorseDeformation σ.Orbit p u.orbit st}
  {ι : Type} [Fintype ι]
  (S : FloerSlices u Dm ι) (D : FloerCylinderDeformation T p)
  {Bm Cm : ι → Type} [∀ β, TopologicalSpace (Bm β)] [∀ β, TopologicalSpace (Cm β)]
  {EBm : ι → Type} [∀ β, NormedAddCommGroup (EBm β)] [∀ β, NormedSpace ℝ (EBm β)]
  {HBm : ι → Type} [∀ β, TopologicalSpace (HBm β)]
  {ECm : ι → Type} [∀ β, NormedAddCommGroup (ECm β)] [∀ β, NormedSpace ℝ (ECm β)]
  {HCm : ι → Type} [∀ β, TopologicalSpace (HCm β)]
  {IBm : ∀ β, ModelWithCorners ℝ (EBm β) (HBm β)} {ICm : ∀ β, ModelWithCorners ℝ (ECm β) (HCm β)}
  [∀ β, ChartedSpace (HBm β) (Bm β)] [∀ β, ChartedSpace (HCm β) (Cm β)]
  (Csub : FloerMarkedSubcurve S D)
  (U : ∀ β, FloerUniversalCurve (S.obstructionRanks β) (Bm β) (Cm β) (IBm β) (ICm β))
  (V : S.Obstructions)

/-- **The linear map `λ` of Pardon C.1.4** (the datum behind (C.1.5)–(C.1.6)): the base vector
`e₀ ∈ E = ⊕_β E_β` of the base point of `𝓜(M)`, the real linear maps `λ_β : E_β → C^∞(C_{0,2+r_β} × M,
Ω^{0,1} ⊗_ℝ TM)` (`vertical`), the marked identifications `φ₀^β`, `φ^β` of the (stabilized) marked
subcurves with fibres of the universal curves (`fibreMap`) and the one-term pullbacks to `C₀ × M`
(`pulled`).  The sum over `β` is `perturbation`.  Nothing here asserts a solution of any equation. -/
structure FloerPerturbation where
  /-- The `E`-component `e₀` of the base point `(0, 0, 0, u₀, e₀, {x₀ⁱ})` of `𝓜(M)`. -/
  baseVector : FloerObstruction.Total V
  /-- `λ_β : E_β → C^∞(C_{0,2+r_β} × M, Ω^{0,1} ⊗_ℝ TM)` of (C.1.5). -/
  vertical : ∀ β, FloerVerticalPerturbation (U β) (V β) I M
  /-- `φ₀^β` and the nearby `φ^β` (Prop. 10.3.3, Prop. 10.6.2), for `α, y, x¹, …, xʳ` near the base
  point. -/
  fibreMap : ∀ β, FloerFibreMap Csub β (U β)
  /-- The one-term pullbacks, extended by zero outside `(C_α)_β` and lifted to `C₀ × M`; the ends of
  `C₀` and the parameter neighbourhood are chosen small enough (C.1.4). -/
  pulled : ∀ β, FloerPulledSection (vertical β) (fibreMap β)

variable {S D Csub U V}

namespace FloerPerturbation
variable (P : FloerPerturbation S D Csub U V)

/-! ### The common neighbourhood -/

/-- The parameters at which the marked subcurves are defined and every summand `β` is defined, i.e.
satisfies the vanishing conditions over the ends and necks.  The paper defines `λ` only in a small
neighbourhood of `{0} × {0} × {x₀¹} × ⋯ × {x₀ʳ} × C₀ × M`. -/
def commonDomain : Set (S.LambdaCoordinates D) :=
  {z | z ∈ Csub.domain ∧ ∀ β, z ∈ (P.pulled β).domain}

theorem mem_commonDomain {z : S.LambdaCoordinates D} :
    z ∈ P.commonDomain ↔ z ∈ Csub.domain ∧ ∀ β, z ∈ (P.pulled β).domain := Iff.rfl

theorem commonDomain_subset_marked : P.commonDomain ⊆ Csub.domain := fun _ h => h.1

theorem commonDomain_subset (β : ι) : P.commonDomain ⊆ (P.pulled β).domain := fun _ h => h.2 β

theorem origin_mem_commonDomain : S.lambdaOrigin D ∈ P.commonDomain :=
  ⟨Csub.origin_mem, fun β => (P.pulled β).origin⟩

/-- The common domain is a relative neighbourhood of the origin (a finite intersection of
neighbourhoods) as soon as there is at least one thickening datum. -/
theorem commonDomain_mem_nhds [Nonempty ι] :
    P.commonDomain ∈ 𝓝[S.lambdaDomain D] (S.lambdaOrigin D) := by
  obtain ⟨β₀⟩ := ‹Nonempty ι›
  have h1 : Csub.domain ∈ 𝓝[S.lambdaDomain D] (S.lambdaOrigin D) :=
    Filter.mem_of_superset (P.pulled β₀).near
      ((P.pulled β₀).subset.trans (P.fibreMap β₀).subset)
  have h2 : (⋂ β, (P.pulled β).domain) ∈ 𝓝[S.lambdaDomain D] (S.lambdaOrigin D) :=
    Filter.iInter_mem.2 fun β => (P.pulled β).near
  refine Filter.mem_of_superset (Filter.inter_mem h1 h2) ?_
  intro z hz
  exact ⟨hz.1, fun β => Set.mem_iInter.1 hz.2 β⟩

/-! ### The sum (C.1.6) -/

/-- **The linear map `λ`** (C.1.6): for `e ∈ E = ⊕_β E_β`, the sum over `β ∈ I` of the lifted one-term
pullbacks `(pulled β).lift z q m (e_β)`: the real cotangent tensor `T_q C₀ → T_m M × T_m M`,
`v ↦ (η v, η (j_y v))`, representing a section `C₀ × M → Ω^{0,1}_{C₀, j_y} ⊗_ℝ TM ⊆ Ω¹_{C₀} ⊗_ℝ TM`
at the parameter `z = (α, y, x¹, …, xʳ)`, the point `q` of `C₀` and the point `m` of `M`.  It is real
linear in `e`; the `J`-projection of (C.1.7) is not applied, and the value outside `commonDomain` is
not asserted to mean anything. -/
def perturbation (z : S.LambdaCoordinates D) (q : T.Preimage) (m : M) :
    FloerObstruction.Total V →ₗ[ℝ]
      (TangentSpace 𝓘(ℝ, ℂ) q.2 →ₗ[ℝ] (TangentSpace I m × TangentSpace I m)) :=
  FloerObstruction.assemble V fun β => (P.pulled β).lift z q m

variable (z : S.LambdaCoordinates D) (q : T.Preimage) (m : M)

/-- **The sum formula**: `λ(e) = ∑_β λ_β(e_β) ∘ dφ_β`, lifted to `C₀`. -/
theorem perturbation_apply (e : FloerObstruction.Total V) :
    P.perturbation z q m e = ∑ β, (P.pulled β).lift z q m (e β) :=
  FloerObstruction.assemble_apply V _ e

/-- The perturbation of a vector supported on the single summand `β`. -/
theorem perturbation_single (β : ι) (a : (V β).carrier) :
    P.perturbation z q m (Pi.single β a) = (P.pulled β).lift z q m a := by
  rw [perturbation_apply, Finset.sum_eq_single β]
  · rw [Pi.single_eq_same]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, map_zero]
  · intro h
    exact (h (Finset.mem_univ β)).elim

/-- The perturbation evaluated at the base vector `e₀`. -/
theorem perturbation_baseVector :
    P.perturbation z q m P.baseVector = ∑ β, (P.pulled β).lift z q m (P.baseVector β) :=
  P.perturbation_apply z q m P.baseVector

/-- Linearity: `λ(0) = 0`. -/
theorem perturbation_zero : P.perturbation z q m 0 = 0 := map_zero _

/-! ### Type `(0,1)` with respect to `j_y` -/

/-- The real tensor `λ(e)` is of type `(0,1)` with respect to the complex structure `j_y` of the
glued curve, in the real model of the complexification: `λ(j_y v) = (λ(v)₂, −λ(v)₁)`. -/
theorem perturbation_antilinear (hz : z ∈ P.commonDomain) (e : FloerObstruction.Total V)
    (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    P.perturbation z q m e (sourceJ z q v) =
      ((P.perturbation z q m e v).2, -(P.perturbation z q m e v).1) := by
  have hsum : ∀ w, P.perturbation z q m e w = ∑ β, (P.pulled β).lift z q m (e β) w := fun w => by
    rw [perturbation_apply, LinearMap.sum_apply]
  have h : ∀ β, (P.pulled β).lift z q m (e β) (sourceJ z q v) =
      (((P.pulled β).lift z q m (e β) v).2, -((P.pulled β).lift z q m (e β) v).1) := fun β =>
    (P.pulled β).lift_antilinear z q m (P.commonDomain_subset β hz) (e β) v
  rw [hsum, hsum, Finset.sum_congr rfl fun β _ => h β]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sum, Prod.snd_sum]
  · simp only [Prod.fst_sum, Prod.snd_sum, Finset.sum_neg_distrib]

/-! ### Vanishing over the ends and the necks -/

/-- **Vanishing over the ends and necks of `C_α`** (C.1.4: "we may assume the ends of `C₀` were chosen
small enough so that this section vanishes over the ends/necks of `C_α`"): at every parameter of the
common neighbourhood, `λ(e)` is the zero tensor over the bubble ends, the main ends and the necks, for
every point of `M`. -/
theorem perturbation_eq_zero_of_ends (hz : z ∈ P.commonDomain)
    (hq : q ∈ D.bubbleEndRegion ∨ q ∈ D.mainEndRegion ∨ q ∈ D.neckRegion (Csub.alpha z hz.1))
    (e : FloerObstruction.Total V) : P.perturbation z q m e = 0 := by
  rw [perturbation_apply]
  refine Finset.sum_eq_zero fun β _ => ?_
  have h0 := (P.pulled β).vanishesOnEnds_holds z (P.commonDomain_subset β hz) q m hq
  rw [h0]
  rfl

/-- Outside the retained part of `C₀` (the truncated part) the tensor of every summand is zero, and
so is the sum, at the parameters of the common neighbourhood. -/
theorem perturbation_eq_zero_of_not_retained (hz : z ∈ P.commonDomain)
    (hq : ∀ (β : ι) (h : z ∈ (P.fibreMap β).domain),
      q ∉ FloerFibreMap.retained Csub β z ((P.fibreMap β).subset h))
    (e : FloerObstruction.Total V) : P.perturbation z q m e = 0 := by
  rw [perturbation_apply]
  refine Finset.sum_eq_zero fun β _ => ?_
  rw [(P.pulled β).lift_of_not_retained z q m (hz.2 β) (hq β ((P.pulled β).subset (hz.2 β)))]
  rfl

/-! ### Holomorphic fibre maps: `λ` is the sum of the tensors `λ_β(e_β) ∘ dφ_β` -/

/-- If, for every `β`, the point `q` of `C₀` is a smooth retained point of the block of `β` at which
the partial composite is holomorphic for `j_y`, then `λ(e)` is the sum over `β` of the tensors
`(A_β, A_β ∘ j)` of `λ_β(e_β)` evaluated on the actual vertical differential `dφ_β`. -/
theorem perturbation_eq_sum_tensorValue (hz : z ∈ P.commonDomain)
    (hq : ∀ β, PullbackDomain (P.fibreMap β) z ((P.pulled β).subset (hz.2 β)) q)
    (hhol : ∀ β, (P.pulled β).HolomorphicAt z q (hz.2 β) (hq β))
    (e : FloerObstruction.Total V) (v : TangentSpace 𝓘(ℝ, ℂ) q.2) :
    P.perturbation z q m e v =
      ∑ β, (P.vertical β).tensorValue (e β)
        ((P.fibreMap β).spatial z ((P.pulled β).subset (hz.2 β)) q.1 q.2) (hq β).2 m
        ((P.fibreMap β).verticalDerivative z ((P.pulled β).subset (hz.2 β)) q.1 q.2
          (hq β).1 (hq β).2 v) := by
  have hs : P.perturbation z q m e v = ∑ β, (P.pulled β).lift z q m (e β) v := by
    rw [perturbation_apply, LinearMap.sum_apply]
  rw [hs]
  exact Finset.sum_congr rfl fun β _ =>
    (P.pulled β).lift_eq_tensorValue z q m (hz.2 β) (hq β) (hhol β) (e β) v

/-! ### Joint smoothness (C.1.6) -/

/-- **Joint smoothness of `λ`** (C.1.6, "which is indeed of class `C^∞`"): for every branch `c` of `C₀`
and every `e ∈ E`, the two components `(η, η ∘ j_y)` of the real tensor `λ(e)(α, y, x¹, …, xʳ, q, m)`
are smooth maps into the tangent bundle of `M`, jointly in the parameters (ambient real
coordinates, as in `FloerFibreMap.JointlySmooth`), the tangent vector at the source point `q` and the
point `m` of `M`, on the common neighbourhood.  Same evaluation-on-vectors model as
`FloerPulledSection.IsSmooth`; `hM` is the smoothness of the target manifold. -/
def IsSmooth (hM : IsManifold I ∞ M) : Prop :=
  letI := hM
  ∀ (c : T.Branch) (e : FloerObstruction.Total V),
    ∃ g₁ g₂ : (FloerFibreMap.Coordinates S D × TangentBundle 𝓘(ℝ, ℂ) RiemannSphere) × M →
        TangentBundle I M,
      ContMDiffOn (((𝓘(ℝ, FloerFibreMap.Coordinates S D)).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))).prod I)
        I.tangent ∞ g₁ (((FloerFibreMap.coords S D '' P.commonDomain) ×ˢ Set.univ) ×ˢ Set.univ) ∧
      ContMDiffOn (((𝓘(ℝ, FloerFibreMap.Coordinates S D)).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))).prod I)
        I.tangent ∞ g₂ (((FloerFibreMap.coords S D '' P.commonDomain) ×ˢ Set.univ) ×ˢ Set.univ) ∧
      ∀ z ∈ P.commonDomain, ∀ (w : RiemannSphere) (v : TangentSpace 𝓘(ℝ, ℂ) w) (m : M),
        g₁ ((FloerFibreMap.coords S D z, ⟨w, v⟩), m) =
            ⟨m, (P.perturbation z (c, w) m e v).1⟩ ∧
        g₂ ((FloerFibreMap.coords S D z, ⟨w, v⟩), m) =
            ⟨m, (P.perturbation z (c, w) m e v).2⟩

/-- **Statement** (not assumed): the sum is jointly smooth as soon as every one-term pullback is
(smooth sections of the bundle `TM` are closed under the finite sum over `β ∈ I`). -/
def SumSmoothStatement : Prop :=
  ∀ hM : IsManifold I ∞ M, (∀ β, (P.pulled β).IsSmooth) → P.IsSmooth hM

/-- **Statement** (not assumed): "`λ` is of class `C^∞` since the partially defined composition
`C₀ → C_α → (C_α)_β → C_{0,2+r_β}` depends smoothly on `α, y, x¹, …, xʳ`": joint smoothness of all the
fibre maps `φ^β` (`FloerFibreMap.JointlySmooth`) implies joint smoothness of `λ`. -/
def SmoothFromLocalStatement : Prop :=
  ∀ hM : IsManifold I ∞ M, (∀ β, (P.fibreMap β).JointlySmooth) → P.IsSmooth hM

/-- The universality of the curves `C_{0,2+r_β} → M_{0,2+r_β}` is a separate predicate of
`FloerUniversalCurve` (not a field of the data above); `λ_β` is meant for universal curves. -/
def UniversalCurves : Prop := ∀ β, (U β).IsUniversal

/-! ### Identifications `φ_β`: Proposition 10.3.3 versus Proposition 10.6.2 -/

section Identification
variable (β : ι) (z : S.LambdaCoordinates D) (h : z ∈ (P.fibreMap β).domain)

/-- **Proposition 10.3.3** (no component contracted over `β`): `φ_β` is a marked isomorphism of the
subcurve `(C_α)_β` itself onto a fibre of the universal curve (the contraction map is not used). -/
def unstabilizedMap (hc : ∀ c, ¬ Csub.contracts z ((P.fibreMap β).subset h) β c) :
    ↥(Csub.subcurve z ((P.fibreMap β).subset h) β) ≃
      (U β).family.family.fibre ((P.fibreMap β).baseMap z h) :=
  ((P.fibreMap β).atParam z h).unstabilized hc

theorem unstabilizedMap_apply (hc : ∀ c, ¬ Csub.contracts z ((P.fibreMap β).subset h) β c)
    (a : ↥(Csub.subcurve z ((P.fibreMap β).subset h) β)) :
    P.unstabilizedMap β z h hc a =
      (P.fibreMap β).fibreMap z h (Csub.quot z ((P.fibreMap β).subset h) β a) := rfl

/-- In the setting of Proposition 10.3.3 (no branch of `C₀` over `β` unstable at the base point)
nothing is contracted at any parameter. -/
theorem no_contraction (hu : ∀ (β : ι) (c : T.Branch), ¬ S.unstable β c)
    (hz : z ∈ Csub.domain) (c : T.Branch) : ¬ Csub.contracts z hz β c :=
  Csub.no_contraction hu z hz β c

/-- **Proposition 10.6.2**: `(C_α)_β → ((C_α)_β)^st` contracts exactly those components all of whose
constituent branches of `C₀` are unstable (contracted by `(C₀)_β → ((C₀)_β)^st`) at the base point. -/
theorem contracts_iff_constituents (hz : z ∈ Csub.domain) (c : T.Branch) :
    Csub.contracts z hz β c ↔
      ∀ c', Csub.branchRel z hz c c' → Csub.contracts (S.lambdaOrigin D) Csub.origin_mem β c' :=
  Csub.contracts_iff z hz β c

/-- At the base point the contracted branches are exactly the unstable ones. -/
theorem contracts_origin_iff (c : T.Branch) :
    Csub.contracts (S.lambdaOrigin D) Csub.origin_mem β c ↔ S.unstable β c :=
  Csub.contracts_origin β c

/-- The marks go to the marks: `φ_β` sends the `a`-th extra mark of the (stabilized) subcurve to the
`a`-th extra section of the universal curve. -/
theorem fibreMap_mark (a : Fin (S.obstructionRanks β))
    (hq : S.movingMark D z β a ∈ FloerFibreMap.retained Csub β z ((P.fibreMap β).subset h)) :
    (P.fibreMap β).composite z h ⟨S.movingMark D z β a, hq⟩ =
      (U β).family.extra a ((P.fibreMap β).baseMap z h) :=
  (P.fibreMap β).composite_mark z h a hq

/-- The two ends of the block go to the two end sections of the universal curve. -/
theorem fibreMap_end (s : Fin 2) :
    ((P.fibreMap β).fibreMap z h
        (Csub.quot z ((P.fibreMap β).subset h) β
          ⟨Csub.endMark z ((P.fibreMap β).subset h) β s,
            Csub.endMark_mem z ((P.fibreMap β).subset h) β s⟩)).val =
      if s = 0 then (U β).family.end0 ((P.fibreMap β).baseMap z h)
      else (U β).family.end1 ((P.fibreMap β).baseMap z h) := by
  fin_cases s
  · exact ((P.fibreMap β).atParam z h).minus
  · exact ((P.fibreMap β).atParam z h).plus

/-- At the base point `φ^β` is the central identification `φ₀^β`. -/
theorem fibreMap_origin :
    (P.fibreMap β).atParam (S.lambdaOrigin D) (P.fibreMap β).origin = (P.fibreMap β).central :=
  (P.fibreMap β).agree

end Identification


end FloerPerturbation
end Perturbation
end ImplicitAtlas.Full.AN
end
