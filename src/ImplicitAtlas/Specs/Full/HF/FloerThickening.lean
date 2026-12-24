import Mathlib
import ImplicitAtlas.Specs.Full.HF.StableTrajectories
import ImplicitAtlas.Specs.Full.AN.Floer.FloerSlices
import ImplicitAtlas.Specs.Full.AN.Floer.FloerVerticalPerturbation
import ImplicitAtlas.Specs.Full.AN.PointwiseEquations


/-!
# Pardon Def. 10.3.1–2, (10.3.1) · thickenings of Floer trajectories (card HF04)

Pardon, arXiv:1309.2370v6, Definition 10.3.1 (Hamiltonian Floer thickening datum `α = (D_α, r_α,
E_α, λ_α)` on `Δⁿ`), Definition 10.3.2 (`I`-thickened Floer trajectories, isomorphisms, stability),
the equation (10.3.1) (pp. 103–105), with the stable Floer trajectories of HF03 (Definition 10.2.2,
(10.2.1)), the flow-category index sets of Definition 7.2.1 (FA) and the local models of
Appendix C.1 (AN).

* **The general zero-extension formula** (`extendedTerm`, `floerThickEquation`): a term defined only
  on a subset `D ⊆ C` is extended by zero, and the equation `cr + ∑_{i ∈ I} (t_i extended by 0) = 0`
  is required at every point.  Specializations are `ThickenedData.Equation` below (the equation
  (10.3.1)), with `C` the tangent vectors of the normalization of the nodal curve.
* **The thickening datum** (`FloerThickeningDatum`): `D_α` a compact codimension-two submanifold with
  corners of `M × S¹ × Δᵐ` with the two local models of Def. 10.3.1 (i) and the essential boundary
  (`AN.FloerCornerSubmanifold`, the same object as in the local models `AN.FloerSlices`); `r_α ≥ 1`
  and `Γ_α = S_{r_α}` (`AN.FloerThickeningCore`); `E_α` a finite-dimensional real representation of
  `S_{r_α}` (`AN.FloerObstruction`, the same as a finitely generated `ℝ[S_{r_α}]`-module, since the
  group algebra is finite-dimensional); `λ_α : E_α → C^∞(C̄_{0,2+r_α} × M, Ω^{0,1} ⊗_ℝ TM)` linear,
  `S_{r_α}`-equivariant, smooth and zero near the nodes, ends and marked points of the fibres
  (`AN.FloerVerticalPerturbation`) for the universal curves `U r : C̄_{0,2+r} → M̄_{0,2+r}`
  (`AN.FloerUniversalCurve`; that they are universal is the separate predicate `IsUniversal`).
* **The index set** (`FloerThickeningIndex`): one factor `(σ|[i₀…i_m], p', q')` of a stratum with a
  datum of `A^{HF}(Δ^m)`, i.e. an element of the disjoint union (7.2.1) of Definition 10.3.2 (iii).
* **`I`-thickened trajectories** (`ThickenedData`, `ThickenedTrajectory`): the 5-tuple
  `(C, ℓ, u, {φ_α}, {e_α})` of Definition 10.3.2 (i)–(vii): `C_α` is the union of the irreducible
  components of the pieces of the factor of `α` (`blockBranches`, from `AN.FloerStratumFit`), the
  transversality, the exact number `r_α` of intersections, the avoidance of `∂^{ess} D_α`, the marked
  identification `φ_α` with a fibre of the universal curve (`FibreIdentification`), and the equation
  (10.3.1).
* **The equation** (`ThickenedData.Equation`): `∂̄u` is the operator of (10.2.1) (`FloerTrajectory.dbar`,
  `½ (du + J ∘ du ∘ j)` for the upper triangular `J` of HF03), and the term of `α` is `λ_α(e_α)`
  composed with the vertical derivative of `φ_α`, projected with `AN.antilinearPart` onto
  `Ω^{0,1} ⊗_ℂ TM_{J^σ(ℓ(s))}`, defined only over `C_α` at smooth points and extended by zero
  (`ThickenedData.termDomain`, `ThickenedData.term`).  The comparison with `AN.floerResidual`
  of (C.1.1) is `ResidualMatchesAN` (proved in `Impl/Full/HF/FloerThickening/Residual.lean`).
* **Isomorphisms, stability, the moduli set, its topology and the section** (`ThickenedTrajectory.Iso`,
  `IsStable`, `ThickenedModuli`, `thickenedModuliTopology`, `ThickenedModuli.coeffSection`).
* **The group action, forgetful map and open footprint images** are stated as propositions
  (`ThickenedActionStatement`, `RestrictionEquationStatement`, `thickenedFootprint`,
  `ThickenedForgetStatement`, `ThickenedFootprintOpenStatement`); nothing is assumed.

Not proved here and not assumed: compactness and Hausdorffness of the moduli spaces, the regularity
results (Prop. 10.3.3, Lemma 10.3.4), the existence of thickening data, the universality of the
curves `U r`.  The stability of the underlying curve and the order `𝔰 ≤ ⋯` of the strata of the
index set are conditions of the later atlas card (HF05); the datum only records the factor, its
face and the orbits `p', q'`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
namespace ImplicitAtlas.Full.HF

/-! ### The general zero-extension formula -/

open Classical in
/-- Zero extension of a term defined on a subset `D` of the domain `C`. -/
def extendedTerm {C V : Type*} [Zero V] (D : Set C) (t : ↥D → V) (x : C) : V :=
  if h : x ∈ D then t ⟨x, h⟩ else 0

/-- The general `I`-thickened equation. -/
def floerThickEquation {ι C V : Type*} [AddCommMonoid V] (I : Finset ι)
    (D : ι → Set C) (t : (i : ι) → ↥(D i) → V) (cr : C → V) : Prop :=
  ∀ x, cr x + ∑ i ∈ I, extendedTerm (D i) (t i) x = 0

section Datum
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  (U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r))

variable (I M) in
/-- **Definition 10.3.1**: a Hamiltonian Floer thickening datum on the face `Δ^m`. -/
structure FloerThickeningDatum (m : ℕ) where
  core : AN.FloerThickeningCore I M m
  obstruction : AN.FloerObstruction core.r
  lam : AN.FloerVerticalPerturbation (U core.r core.one_le_r) obstruction I M


/-! ### The index set `A(σ, p, q)^{≥𝔰}`: thickening data over the factors of a stratum -/

variable {symp : AN.SymplecticStructure I M} {n : ℕ}

/-- An element of the index set `A(σ, p, q)^{≥𝔰}` of (7.2.1) in the setting of Definition 10.3.2:
one factor `(σ|[i₀…i_m], p', q')` of a stratum (`stratum`, `block`; the endpoints of the factor are
`stratum.orbit block.castSucc` and `stratum.orbit block.succ`) together with a thickening datum
`α ∈ Ā(σ|[i₀…i_m], p', q') = A^{HF}(σ|[i₀…i_m])` over its face, with the first (resp. last) orbit of
the stratum equal to `p` (resp. `q`). -/
structure FloerThickeningIndex (σ : AN.FloerHamiltonianSimplex symp n) (γm : σ.Orbit 0)
    (γp : σ.Orbit (Fin.last n)) where
  stratum : AN.FloerStratum n σ.Orbit
  block : Fin stratum.blocks
  datum : FloerThickeningDatum I M U (stratum.blockDim block)
  starts : HEq (stratum.orbit 0) γm
  ends : HEq (stratum.orbit (Fin.last stratum.blocks)) γp

/-- The group `Γ_α = S_{r_α}` of a thickening datum. -/
abbrev FloerThickeningDatum.Γ {m : ℕ} (α : FloerThickeningDatum I M U m) : Type :=
  Equiv.Perm (Fin α.core.r)

end Datum

/-! ### Trajectories, blocks and the map `(id_{M×S¹} × ℓ) ∘ u` to a face -/

section Trajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : AN.SymplecticStructure I M} {n : ℕ}

open Classical in
/-- The coordinates in the face `Δ^m = Δ^{[i₀…i_m]} ↪ Δⁿ` of a point of `Δⁿ` lying in the face
(and `0` for a point outside, where no coordinate is meant). -/
def faceCoords {m : ℕ} (e : AN.FloerSimplex.Face m n) (y : AN.FloerSimplex n) : Fin m → ℝ :=
  if h : ∃ x : AN.FloerSimplex m, AN.FloerSimplex.faceInclusion e x = y then
    (Classical.choose h).val else 0

variable {σ : AN.FloerHamiltonianSimplex symp n} {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- The map `(id_{M×S¹} × ℓ) ∘ u : C → M × S¹ × Δ^{σ|[i₀…i_m]}` of Definition 10.3.2 (iv) on the
normalization of the Floer trajectory, `ℓ` read in the coordinates of the face `e`. -/
def FloerTrajectoryData.faceMap {k m : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (e : AN.FloerSimplex.Face m n) (q : a.tree.Preimage) : AN.FloerAmbient M m :=
  (a.building.value q,
    AddCircle.toCircle (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).1,
    faceCoords e (a.line.line (a.tree.pieceOf q.1) (a.tree.cylinder (a.tree.pieceOf q.1) q.1 q.2).2))

/-- **The `∂̄`-operator of (10.2.1)**: `∂̄u = ½ (du + J ∘ du ∘ j_C)` for the almost complex structure
`J = [[J^σ(ℓ(s)), A], [0, j]]` on `M × S¹ × ∐ ℝ` of (10.2.1), at the tangent vector `x.2` at the
point `x.1` of the normalization.  It takes values in `T_{u}M × (ℝ × ℝ)`, written in the model
`E × (ℝ × ℝ)`.  `∂̄u = 0` is `FloerEquation` of HF03. -/
def FloerTrajectoryData.dbar {k : ℕ} (a : FloerTrajectoryData σ γm γp k)
    (x : a.tree.Preimage × ℂ) : E × (ℝ × ℝ) :=
  AN.antilinearPart (fun w : ℂ => Complex.I * w)
    (floerJ σ (a.line.line (a.tree.pieceOf x.1.1) (a.tree.cylinder (a.tree.pieceOf x.1.1) x.1.1 x.1.2).2)
      (AN.unitCircleToAngle.symm (a.tree.cylinder (a.tree.pieceOf x.1.1) x.1.1 x.1.2).1)
      (a.building.map (a.tree.pieceOf x.1.1) x.1.1 x.1.2))
    (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) I (a.building.map (a.tree.pieceOf x.1.1) x.1.1) x.1.2 w,
      cylinderDifferential a.tree (a.tree.pieceOf x.1.1) x.1.1 x.1.2 w)) x.2


/-- The original solved-trajectory interfaces delegate to the same raw geometry. -/
def FloerTrajectory.faceMap {k m : ℕ} (a : FloerTrajectory σ γm γp k)
    (e : AN.FloerSimplex.Face m n) (q : a.tree.Preimage) : AN.FloerAmbient M m :=
  a.toData.faceMap e q

def FloerTrajectory.dbar {k : ℕ} (a : FloerTrajectory σ γm γp k)
    (x : a.tree.Preimage × ℂ) : E × (ℝ × ℝ) :=
  a.toData.dbar x

/-- The pointwise algebra: vanishing antilinear part implies the
holomorphic equation. No solution hypothesis is imposed on du. -/
private theorem holomorphic_of_antilinear_zero {A V : Type}
    [AddCommGroup V] [Module ℝ V] (j : A → A) (J : V → V) (du : A → V)
    (hj : ∀ p, J (J p) = -p) (hn : ∀ p, J (-p) = -(J p))
    (v : A) (h : AN.antilinearPart j J du v = 0) : J (du v) = du (j v) := by
  unfold AN.antilinearPart at h
  have hs : du v + J (du (j v)) = 0 :=
    (smul_eq_zero.mp h).resolve_left (by norm_num)
  have he : du v = -(J (du (j v))) := by
    calc
      du v = (du v + J (du (j v))) - J (du (j v)) := by abel
      _ = -(J (du (j v))) := by rw [hs, zero_sub]
  rw [he, hn, hj, neg_neg]

/-- If the actual residual of an off-shell building vanishes, one may
recover the unperturbed Floer equation on every cylinder domain. -/
theorem FloerTrajectoryData.equation_of_dbar_zero {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k)
    (h : ∀ x : a.tree.Preimage × ℂ, a.dbar x = 0) :
    FloerEquation σ a.tree a.line a.building := by
  intro i c hc x hx v
  subst i
  let i := a.tree.pieceOf c
  let j := floerJ σ (a.line.line i (a.tree.cylinder i c x).2)
    (AN.unitCircleToAngle.symm (a.tree.cylinder i c x).1) (a.building.map i c x)
  let d := fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) I (a.building.map i c) x w,
    cylinderDifferential a.tree i c x w)
  change j (d v) = d (Complex.I * v)
  apply holomorphic_of_antilinear_zero (fun w : ℂ => Complex.I * w) j d
  · intro p
    exact floerJ_sq σ _ _ _ p
  · intro p
    change floerJ σ _ _ _ (-p) = -(floerJ σ _ _ _ p)
    unfold floerJ cylinderJ cylinderA cylinderTangentJ
    ext <;> simp [map_neg, neg_smul, smul_neg] <;> module
  · simpa [FloerTrajectoryData.dbar, i, j, d] using h ((c,x),v)


/-- Conversely any solved underlying trajectory has zero unperturbed
residual on its cylinder domain. This exposes the old modelling defect:
using a solved trajectory in ThickenedData excluded nonzero off-shell
residual on those points before the perturbation was added. -/
theorem FloerTrajectoryData.dbar_zero_of_equation {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k)
    (h : FloerEquation σ a.tree a.line a.building) (x : a.tree.Preimage × ℂ)
    (hx : x.1.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf x.1.1) x.1.1) : a.dbar x = 0 := by
  have he := h (a.tree.pieceOf x.1.1) x.1.1 rfl x.1.2 hx x.2
  simp only [FloerTrajectoryData.dbar, AN.antilinearPart]
  rw [← he, floerJ_sq]
  simp

/-- Nonzero unperturbed residual is incompatible with an already solved
trajectory, but is not excluded by the raw data type. -/
theorem FloerTrajectoryData.not_equation_of_nonzero_dbar {k : ℕ}
    (a : FloerTrajectoryData σ γm γp k) (x : a.tree.Preimage × ℂ)
    (hx : x.1.2 ∈ AN.cylinderDomain a.tree.main a.tree.negEnd a.tree.posEnd
      (a.tree.pieceOf x.1.1) x.1.1) (hn : a.dbar x ≠ 0) :
    ¬ FloerEquation σ a.tree a.line a.building := by
  intro h
  exact hn (a.dbar_zero_of_equation h x hx)

section Block

variable {k : ℕ} {Orbit : Fin (n + 1) → Type} {st : AN.FloerStratum n Orbit}
  {p : AN.FloerMorsePath n k} {γ : ∀ i : Fin (k + 1), Orbit (p.vertex i)}
  (F : AN.FloerStratumFit st p γ) (r : Fin st.blocks)

/-- The first piece of the factor `r` (a factor has at least one piece). -/
def blockFirst : Fin k :=
  ⟨(F.cut r.castSucc).val, by
    have h : (F.cut r.castSucc).val < (F.cut r.succ).val := F.cut_strictMono (Fin.castSucc_lt_succ r)
    have h2 := (F.cut r.succ).isLt
    omega⟩

/-- The last piece of the factor `r`. -/
def blockLast : Fin k :=
  ⟨(F.cut r.succ).val - 1, by
    have h : (F.cut r.castSucc).val < (F.cut r.succ).val := F.cut_strictMono (Fin.castSucc_lt_succ r)
    have h2 := (F.cut r.succ).isLt
    omega⟩

/-- The irreducible components of the pieces of the factor `r`, i.e. of `C_α` of Definition 10.3.2 (iii). -/
def blockBranches (T : AN.FloerCylinderTree k) : Set T.Branch :=
  {c | F.InBlock r (T.pieceOf c)}

/-- The marked point `x⁻` of `C_α`: the negative end of the first piece of the factor. -/
def blockMinus (T : AN.FloerCylinderTree k) : T.Preimage :=
  (T.main (blockFirst F r), T.negEnd (blockFirst F r))

/-- The marked point `x⁺` of `C_α`: the positive end of the last piece of the factor. -/
def blockPlus (T : AN.FloerCylinderTree k) : T.Preimage :=
  (T.main (blockLast F r), T.posEnd (blockLast F r))

end Block

/-! ### The identification `φ_α` of `C_α` with a fibre of the universal curve (Def. 10.3.2 (v)) -/

section Fibre

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {EX : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX] {HX : Type} [TopologicalSpace HX]
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] {HY : Type} [TopologicalSpace HY]
  {IX : ModelWithCorners ℝ EX HX} {IY : ModelWithCorners ℝ EY HY}
  [ChartedSpace HX X] [ChartedSpace HY Y]


/-- The nodal equivalence on the normalization of the selected block.
The elementary GlueRel pairs in AN are directed, not an equivalence
relation; quotienting the block means taking their generated equivalence.
Restrict to the block before generating the closure, as in the
stabilized marked-block construction of HF06-B. -/
abbrev FibreGlueRel {k : ℕ} (T : AN.FloerCylinderTree k) (S : Set T.Branch) :
    {q : T.Preimage // q.1 ∈ S} → {q : T.Preimage // q.1 ∈ S} → Prop :=
  Relation.EqvGen (fun a b : {q : T.Preimage // q.1 ∈ S} => T.GlueRel a.val b.val)

theorem fibreGlueRel_equivalence {k : ℕ} (T : AN.FloerCylinderTree k) (S : Set T.Branch) :
    Equivalence (FibreGlueRel T S) :=
  ⟨Relation.EqvGen.refl, fun h => Relation.EqvGen.symm _ _ h,
    fun h h' => Relation.EqvGen.trans _ _ _ h h'⟩

/-- Every actual node pair is retained in the block quotient. -/
theorem fibreGlueRel_of_pair {k : ℕ} {T : AN.FloerCylinderTree k} {S : Set T.Branch}
    {a b : {q : T.Preimage // q.1 ∈ S}} (h : T.GlueRel a.val b.val) :
    FibreGlueRel T S a b := Relation.EqvGen.rel _ _ h

/-- The selected-block relation only identifies points also identified
by the global nodal quotient. It never turns arbitrary pairs into
equivalent points. -/
theorem fibreGlueRel_to_ambient {k : ℕ} {T : AN.FloerCylinderTree k} {S : Set T.Branch}
    {a b : {q : T.Preimage // q.1 ∈ S}} (h : FibreGlueRel T S a b) :
    Relation.EqvGen T.GlueRel a.val b.val := by
  induction h with
  | rel x y h => exact Relation.EqvGen.rel _ _ h
  | refl x => exact Relation.EqvGen.refl _
  | symm x y h ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z h h' ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

/-- If the block has no actual node pair, its quotient identifies
only equal points, not all points. -/
theorem fibreGlueRel_of_no_pairs {k : ℕ} {T : AN.FloerCylinderTree k} {S : Set T.Branch}
    (hno : ∀ a b : {q : T.Preimage // q.1 ∈ S}, ¬ T.GlueRel a.val b.val)
    (a b : {q : T.Preimage // q.1 ∈ S}) : FibreGlueRel T S a b ↔ a = b := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact (hno x y h).elim
    | refl x => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z h h' ih ih' => exact ih.trans ih'
  · rintro rfl
    exact Relation.EqvGen.refl _

/-- **Definition 10.3.2 (v)**: `φ_α : C_α → C̄_{0,2+r_α}` is an isomorphism of the nodal curve `C_α`
(the union `S` of the irreducible components of its pieces; two marked points `x⁻, x⁺` and the `r_α`
marked points `pts`, the intersections with `D_α`) with a *fibre* of the universal curve `Uc`: over a
point `base`, a bijection `lift` of the normalizations (`C_α` is its own normalization on the
sphere of every branch) which is holomorphic on every branch, matches the gluing of `C` with the
nodes of the fibre, and sends `x⁻, x⁺, pts` to the sections `end0, end1, extra`. -/
structure FibreIdentification {k : ℕ} (T : AN.FloerCylinderTree k) (S : Set T.Branch)
    (xm xp : T.Preimage) {r : ℕ} (Uc : AN.FloerUniversalCurve r X Y IX IY)
    (pts : Fin r → T.Preimage) where
  base : X
  lift : {q : T.Preimage // q.1 ∈ S} ≃ (Uc.geometry.norm base).surface.carrier
  holomorphic : ∀ (c : T.Branch) (hc : c ∈ S),
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (fun x : AN.RiemannSphere => lift ⟨(c, x), hc⟩)
  glue_iff : ∀ a b : {q : T.Preimage // q.1 ∈ S}, FibreGlueRel T S a b ↔
    (Uc.geometry.norm base).ν (lift a) = (Uc.geometry.norm base).ν (lift b)
  minus_mem : xm.1 ∈ S
  plus_mem : xp.1 ∈ S
  marks_mem : ∀ i, (pts i).1 ∈ S
  minus : ((Uc.geometry.norm base).ν (lift ⟨xm, minus_mem⟩)).val = Uc.family.end0 base
  plus : ((Uc.geometry.norm base).ν (lift ⟨xp, plus_mem⟩)).val = Uc.family.end1 base
  marks : ∀ i, ((Uc.geometry.norm base).ν (lift ⟨pts i, marks_mem i⟩)).val =
    Uc.family.extra i base

namespace FibreIdentification
variable {k : ℕ} {T : AN.FloerCylinderTree k} {S : Set T.Branch} {xm xp : T.Preimage} {r : ℕ}
  {Uc : AN.FloerUniversalCurve r X Y IX IY} {pts : Fin r → T.Preimage}
  (φ : FibreIdentification T S xm xp Uc pts)

/-- The point `φ(q)` of the fibre over `φ.base`. -/
def point (q : {q : T.Preimage // q.1 ∈ S}) : Y :=
  ((Uc.geometry.norm φ.base).ν (φ.lift q)).val


/-- Equality of actual fibre points is equivalently equality in the
generated nodal block quotient. This includes equal normalized points,
both directions of each node pairing, and all forced identifications. -/
theorem point_eq_iff (a b : {q : T.Preimage // q.1 ∈ S}) :
    φ.point a = φ.point b ↔ FibreGlueRel T S a b :=
  ⟨fun h => (φ.glue_iff a b).mpr (Subtype.ext h),
    fun h => congrArg Subtype.val ((φ.glue_iff a b).mp h)⟩

/-- Distinct normalized points over the same fibre point are precisely
distinct points identified by the nodal quotient. -/
theorem node_iff (a b : {q : T.Preimage // q.1 ∈ S}) :
    (φ.point a = φ.point b ∧ φ.lift a ≠ φ.lift b) ↔ FibreGlueRel T S a b ∧ a ≠ b := by
  rw [φ.point_eq_iff]
  constructor
  · rintro ⟨h,hn⟩
    exact ⟨h, fun he => hn (congrArg φ.lift he)⟩
  · rintro ⟨h,hn⟩
    exact ⟨h, fun he => hn (φ.lift.injective he)⟩

/-- The vertical derivative `dφ_q (w) ∈ T^{vert}_{φ(q)} C̄_{0,2+r}` of `φ` at the point `q` of a
branch, applied to the tangent vector `w` of the sphere. -/
def verticalDerivative (q : {q : T.Preimage // q.1 ∈ S}) (w : ℂ) :
    Uc.family.family.vertical IX IY (φ.point q) :=
  (Uc.geometry.norm φ.base).dν (φ.lift q)
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun y : AN.RiemannSphere => φ.lift ⟨(q.1.1, y), q.2⟩) q.1.2 w)

end FibreIdentification

/-! Concrete regression: the one-cylinder standard tree has no node
pair. Reflexivity is still required, and distinct points stay distinct. -/

example (q : {q : AN.standardCylinderTree.Preimage //
    q.1 ∈ (Set.univ : Set AN.standardCylinderTree.Branch)}) :
    FibreGlueRel AN.standardCylinderTree Set.univ q q :=
  (fibreGlueRel_equivalence _ _).refl q

example (a b : {q : AN.standardCylinderTree.Preimage //
    q.1 ∈ (Set.univ : Set AN.standardCylinderTree.Branch)}) :
    FibreGlueRel AN.standardCylinderTree Set.univ a b ↔ a = b := by
  apply fibreGlueRel_of_no_pairs
  intro x y h
  rcases h with ⟨j,_,_⟩ | ⟨i,hi,_,_⟩
  · exact j.elim0
  · omega

/-- An actual pair of distinct normalization sides of a bubble node
remains glued; the generated relation does not separate the node. -/
example {k : ℕ} (T : AN.FloerCylinderTree k) (S : Set T.Branch)
    (j : Fin T.nBubble) (h₀ : (T.bubbleNode j 0).1 ∈ S)
    (h₁ : (T.bubbleNode j 1).1 ∈ S) :
    FibreGlueRel T S ⟨T.bubbleNode j 0,h₀⟩ ⟨T.bubbleNode j 1,h₁⟩ :=
  fibreGlueRel_of_pair (Or.inl ⟨j,rfl,rfl⟩)

/-- Likewise the actual adjacent main-end identification is retained. -/
example {k : ℕ} (T : AN.FloerCylinderTree k) (S : Set T.Branch)
    (i : Fin k) (hi : i.val + 1 < k)
    (h₀ : (T.posPoint i).1 ∈ S) (h₁ : (T.negPoint ⟨i.val+1,hi⟩).1 ∈ S) :
    FibreGlueRel T S ⟨T.posPoint i,h₀⟩ ⟨T.negPoint ⟨i.val+1,hi⟩,h₁⟩ :=
  fibreGlueRel_of_pair (Or.inr ⟨i,hi,rfl,rfl⟩)


end Fibre

end Trajectory


/-! ### `I`-thickened Floer trajectories (Definition 10.3.2) -/

section Thickened

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {Bm Cm : ℕ → Type} [∀ r, TopologicalSpace (Bm r)] [∀ r, TopologicalSpace (Cm r)]
  {EBm : ℕ → Type} [∀ r, NormedAddCommGroup (EBm r)] [∀ r, NormedSpace ℝ (EBm r)]
  {HBm : ℕ → Type} [∀ r, TopologicalSpace (HBm r)]
  {ECm : ℕ → Type} [∀ r, NormedAddCommGroup (ECm r)] [∀ r, NormedSpace ℝ (ECm r)]
  {HCm : ℕ → Type} [∀ r, TopologicalSpace (HCm r)]
  {IBm : ∀ r, ModelWithCorners ℝ (EBm r) (HBm r)} {ICm : ∀ r, ModelWithCorners ℝ (ECm r) (HCm r)}
  [∀ r, ChartedSpace (HBm r) (Bm r)] [∀ r, ChartedSpace (HCm r) (Cm r)]
  {U : ∀ r, 1 ≤ r → AN.FloerUniversalCurve r (Bm r) (Cm r) (IBm r) (ICm r)}
  {symp : AN.SymplecticStructure I M} {n : ℕ} {σ : AN.FloerHamiltonianSimplex symp n}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- **Definition 10.3.2 (i)–(vi), (viii)**: the data of an `I`-thickened Floer trajectory
`(C, ℓ, u, {φ_α}, {e_α})`, without the equation (10.3.1): a raw smooth building `(C, ℓ, u)` (i)–(iii),
for each `α ∈ I` the factor `C_α` of the stratum of `α` fitting the combinatorial type of `u`
(`fit`), `r_α` distinct intersection points `pts` of `u|_{C_α}` with `D_α` (exactly `r_α`: `card_eq`,
`marks_range`, `marks_injective`; at smooth points where the map is transverse to `D_α`:
`smoothPoint`, `transverse`; `C̄_α ∩ ∂^{ess} D_α = ∅`: `avoidsEss`), the identification `φ_α` of
the marked curve `C_α` with a fibre of `C̄_{0,2+r_α}` (`ident`) and `e_α ∈ E_α` (`coeff`). -/
structure ThickenedData (J : Finset (FloerThickeningIndex U σ γm γp)) (k : ℕ) where
  traj : FloerTrajectoryData σ γm γp k
  fit : ∀ α : J, AN.FloerStratumFit α.1.stratum traj.line traj.building.orbit
  pts : ∀ α : J, Fin α.1.datum.core.r → traj.tree.Preimage
  ident : ∀ α : J, FibreIdentification traj.tree (blockBranches (fit α) α.1.block traj.tree)
    (blockMinus (fit α) α.1.block traj.tree) (blockPlus (fit α) α.1.block traj.tree)
    (U α.1.datum.core.r α.1.datum.core.one_le_r) (pts α)
  coeff : ∀ α : J, α.1.datum.obstruction.carrier
  card_eq : ∀ α : J, Nat.card {q : traj.tree.Preimage //
      q.1 ∈ blockBranches (fit α) α.1.block traj.tree ∧
      traj.faceMap (α.1.stratum.blockFace α.1.block) q ∈ α.1.datum.core.D.carrier} =
    α.1.datum.core.r
  marks_range : ∀ α : J, Set.range (pts α) = {q : traj.tree.Preimage |
      q.1 ∈ blockBranches (fit α) α.1.block traj.tree ∧
      traj.faceMap (α.1.stratum.blockFace α.1.block) q ∈ α.1.datum.core.D.carrier}
  marks_injective : ∀ α : J, Function.Injective (pts α)
  smoothPoint : ∀ (α : J) (q : traj.tree.Preimage),
    q.1 ∈ blockBranches (fit α) α.1.block traj.tree →
    traj.faceMap (α.1.stratum.blockFace α.1.block) q ∈ α.1.datum.core.D.carrier →
    traj.tree.IsSmoothPoint q
  transverse : ∀ (α : J) (q : traj.tree.Preimage),
    q.1 ∈ blockBranches (fit α) α.1.block traj.tree →
    traj.faceMap (α.1.stratum.blockFace α.1.block) q ∈ α.1.datum.core.D.carrier →
    LinearMap.range (mfderiv 𝓘(ℝ, ℂ) (AN.floerAmbientModel I (α.1.stratum.blockDim α.1.block))
        (fun y : AN.RiemannSphere =>
          traj.faceMap (α.1.stratum.blockFace α.1.block) (q.1, y)) q.2).toLinearMap ⊔
      α.1.datum.core.D.tangent (traj.faceMap (α.1.stratum.blockFace α.1.block) q) = ⊤
  avoidsEss : ∀ α : J,
    closure (traj.faceMap (α.1.stratum.blockFace α.1.block) ''
      {q : traj.tree.Preimage | q.1 ∈ blockBranches (fit α) α.1.block traj.tree}) ∩
      α.1.datum.core.D.essBoundary = ∅

namespace ThickenedData
variable {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ} (d : ThickenedData J k)

/-- The domain of the `α`-th term of (10.3.1): the tangent vectors at the points of `C_α` mapped by
`φ_α` to a smooth point of the fibre (the form `λ_α` vanishes near the nodes and marked points, and
the term is zero, i.e. extended by zero, on the rest of `C`). -/
def termDomain (α : J) : Set (d.traj.tree.Preimage × ℂ) :=
  {x | ∃ h : x.1.1 ∈ blockBranches (d.fit α) α.1.block d.traj.tree,
    (d.ident α).point ⟨x.1, h⟩ ∈
      (U α.1.datum.core.r α.1.datum.core.one_le_r).family.family.smoothLocus
        (IBm α.1.datum.core.r) (ICm α.1.datum.core.r)}

/-- **The term `λ_α(e_α)(φ_α, u)` of (10.3.1)**: the real tensor
`w ↦ λ_α(e_α)_{φ_α(q), u(q)}(dφ_α w)` on `T_qC` projected onto the `J^σ(ℓ(s))`-complex antilinear part
`Ω^{0,1} ⊗_ℂ TM_{J^σ(ℓ(s))}` (`AN.antilinearPart`, the same projection as in (C.1.1)); it takes
values in `TM ⊆ T(M × S¹ × ∐ ℝ)` (the other components are zero). -/
def term (α : J) (x : ↥(d.termDomain α)) : E × (ℝ × ℝ) :=
  ((AN.antilinearPart (fun w : ℂ => Complex.I * w)
    ((σ.almostComplex (d.traj.line.line (d.traj.tree.pieceOf x.1.1.1)
      (d.traj.tree.cylinder (d.traj.tree.pieceOf x.1.1.1) x.1.1.1 x.1.1.2).2)).endo
        (d.traj.building.value x.1.1))
    (fun w : ℂ => α.1.datum.lam.value (d.coeff α)
      ⟨(d.ident α).point ⟨x.1.1, Classical.choose x.2⟩, Classical.choose_spec x.2⟩
      (d.traj.building.value x.1.1)
      ((d.ident α).verticalDerivative ⟨x.1.1, Classical.choose x.2⟩ w)) x.1.2 : E), (0, 0))

/-- **The `I`-thickened `∂̄`-equation (10.3.1)**: `∂̄u + ∑_{α ∈ I} λ_α(e_α)(φ_α, u) = 0`, at every
tangent vector of the normalization of `C`; the specialization of the general zero-extension
formula `floerThickEquation`. -/
def Equation : Prop :=
  floerThickEquation (Finset.univ : Finset J) d.termDomain d.term d.traj.dbar

end ThickenedData

/-- **An `I`-thickened Floer trajectory** (Definition 10.3.2): the data of `ThickenedData` and the
`I`-thickened `∂̄`-equation (10.3.1). -/
structure ThickenedTrajectory (J : Finset (FloerThickeningIndex U σ γm γp)) (k : ℕ) extends
    ThickenedData J k where
  equation : toThickenedData.Equation


/-- At the empty index, the thickened equation is precisely vanishing of
the raw residual; it in particular implies the unperturbed equation.
No unperturbed-equation proof is stored in ThickenedData. -/
theorem ThickenedTrajectory.empty_dbar_zero {k : ℕ}
    (a : ThickenedTrajectory (∅ : Finset (FloerThickeningIndex U σ γm γp)) k) :
    ∀ x : a.traj.tree.Preimage × ℂ, a.traj.dbar x = 0 := by
  intro x
  have h := a.equation
  unfold ThickenedData.Equation floerThickEquation at h
  simpa using h x

/-- The underlying solved Floer trajectory for an empty thickening,
constructed from the actual equation, not assumed as input. -/
def ThickenedTrajectory.emptyUnthickened {k : ℕ}
    (a : ThickenedTrajectory (∅ : Finset (FloerThickeningIndex U σ γm γp)) k) :
    FloerTrajectory σ γm γp k :=
  a.traj.solve (a.traj.equation_of_dbar_zero a.empty_dbar_zero)

@[simp] theorem ThickenedTrajectory.emptyUnthickened_data {k : ℕ}
    (a : ThickenedTrajectory (∅ : Finset (FloerThickeningIndex U σ γm γp)) k) :
    a.emptyUnthickened.toData = a.traj := FloerTrajectoryData.solve_toData _ _

/-- **An isomorphism of `I`-thickened Floer trajectories** (Definition 10.3.2, end): an isomorphism
`(ι₁, ι₂)` of the Floer trajectories with `φ_α = φ'_α ∘ ι₁` (same base point of `M̄_{0,2+r_α}` and
same image of every point in the universal curve) and `e_α = e'_α`. -/
structure ThickenedTrajectory.Iso {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (a b : ThickenedTrajectory J k) where
  curve : FloerTrajectoryData.Iso a.traj b.traj
  /-- The actual domain of each partial fibre map is carried onto its
  counterpart, as required by the equality of marked maps in Def. 10.3.2. -/
  block_iff : ∀ (α : J) (c : a.traj.tree.Branch),
    c ∈ blockBranches (a.fit α) α.1.block a.traj.tree ↔
      curve.branch c ∈ blockBranches (b.fit α) α.1.block b.traj.tree
  base_eq : ∀ α : J, (a.ident α).base = (b.ident α).base
  point_eq : ∀ (α : J) (q : a.traj.tree.Preimage)
    (hq : q.1 ∈ blockBranches (a.fit α) α.1.block a.traj.tree)
    (hq' : (preimageMap curve.branch curve.mob q).1 ∈
      blockBranches (b.fit α) α.1.block b.traj.tree),
    (b.ident α).point ⟨preimageMap curve.branch curve.mob q, hq'⟩ = (a.ident α).point ⟨q, hq⟩
  coeff_eq : ∀ α : J, a.coeff α = b.coeff α

/-- An `I`-thickened Floer trajectory is **stable** iff its automorphism group is finite. -/
def ThickenedTrajectory.IsStable {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (a : ThickenedTrajectory J k) : Prop :=
  Finite (ThickenedTrajectory.Iso a a)

variable (J : Finset (FloerThickeningIndex U σ γm γp))

/-- `I`-thickened Floer trajectories with any number of pieces. -/
abbrev AnyThickened : Type 1 := Σ k : ℕ, ThickenedTrajectory J k

/-- The stable `I`-thickened Floer trajectories of type `(σ, p, q)^{≤𝔰}`. -/
abbrev StableThickened : Type 1 := {a : AnyThickened J // a.2.IsStable}

/-- Isomorphism of `I`-thickened Floer trajectories of possibly different declared length. -/
def ThickenedIso (a b : AnyThickened J) : Prop :=
  ∃ h : a.1 = b.1, Nonempty (ThickenedTrajectory.Iso a.2 (h ▸ b.2))

/-- **The set `M̄(σ, p, q)^{≤𝔰}_I`** of isomorphism classes of stable `I`-thickened Floer trajectories. -/
def ThickenedModuli : Type 1 :=
  Quot fun a b : StableThickened J => ThickenedIso J a.1 b.1

/-- `ThickenedIso` is an equivalence relation (statement). -/
def ThickenedIsoEquivalence : Prop := Equivalence (ThickenedIso J)

/-- **The section `s_I = (e_α)_{α ∈ I}`** of the thickened moduli space: the coefficients. -/
def ThickenedModuli.coeffSection (x : ThickenedModuli J) : ∀ α : J, α.1.datum.obstruction.carrier :=
  Quot.lift (fun a : StableThickened J => a.1.2.coeff) (by
    intro a b h
    obtain ⟨⟨k, a⟩, ha⟩ := a
    obtain ⟨⟨k', b⟩, hb⟩ := b
    obtain ⟨hk, ⟨iso⟩⟩ := h
    dsimp only at hk
    subst hk
    funext α
    exact iso.coeff_eq α) x

/-! ### Topology -/


/-- The actual joint graph on the block C_α, with its marked fibre
coordinate φ_α, not merely the base of that fibre. -/
def ThickenedData.markedGraph {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (d : ThickenedData J k) (α : J) :
    Set (GraphSpace M n × Cm α.1.datum.core.r) :=
  closure {y | ∃ q : {q : d.traj.tree.Preimage //
      q.1 ∈ blockBranches (d.fit α) α.1.block d.traj.tree},
    q.val.2 ∈ AN.cylinderDomain d.traj.tree.main d.traj.tree.negEnd d.traj.tree.posEnd
      (d.traj.tree.pieceOf q.val.1) q.val.1 ∧
    y = ((d.traj.building.value q.val,
      (d.traj.tree.cylinder (d.traj.tree.pieceOf q.val.1) q.val.1 q.val.2).1,
      d.traj.line.line (d.traj.tree.pieceOf q.val.1)
        (d.traj.tree.cylinder (d.traj.tree.pieceOf q.val.1) q.val.1 q.val.2).2),
      (d.ident α).point q)}

/-- A finite label set lives in Type 1 because obstruction data are
themselves types. A finite enumeration into Type 0 permits using the
existing Type-0 ambient GraphMetric without changing upstream types. -/
noncomputable def jointLabel (J : Finset (FloerThickeningIndex U σ γm γp))
    (i : Fin (Fintype.card (↥J))) : ↥J :=
  (Fintype.equivFin (↥J)).symm i

abbrev JointMarkedSpace (J : Finset (FloerThickeningIndex U σ γm γp)) :=
  GraphSpace M n × (∀ i : Fin (Fintype.card (↥J)), Unit ⊕ Cm (jointLabel J i).1.datum.core.r)

open Classical in
/-- Pointwise simultaneous readout on the normalization. Every actual
label is evaluated at the same point, with absence outside its block. -/
def ThickenedData.jointReadout {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (d : ThickenedData J k) (q : d.traj.tree.Preimage) : JointMarkedSpace J :=
  ((d.traj.building.value q,
      (d.traj.tree.cylinder (d.traj.tree.pieceOf q.1) q.1 q.2).1,
      d.traj.line.line (d.traj.tree.pieceOf q.1)
        (d.traj.tree.cylinder (d.traj.tree.pieceOf q.1) q.1 q.2).2),
      fun i => let α := jointLabel J i
        if h : q.1 ∈ blockBranches (d.fit α) α.1.block d.traj.tree then
        Sum.inr ((d.ident α).point ⟨q,h⟩) else Sum.inl ())

/-- The simultaneous marked graph, as a pointwise observation. -/
def ThickenedData.jointMarkedGraph {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (d : ThickenedData J k) : Set (JointMarkedSpace J) :=
  closure {y | ∃ q : d.traj.tree.Preimage,
    q.2 ∈ AN.cylinderDomain d.traj.tree.main d.traj.tree.negEnd d.traj.tree.posEnd
      (d.traj.tree.pieceOf q.1) q.1 ∧ y = d.jointReadout q}

/-- Compatible metrics on the actual raw graph, individual marked graphs,
and the full simultaneous graph, together with the fibre-base distances
and real obstruction norms.  All joint graph metrics are also used by B. -/
structure ThickenedMetricData where
  graph : GraphMetric (GraphSpace M n)
  joint : ∀ α : J, GraphMetric (GraphSpace M n × Cm α.1.datum.core.r)
  jointAll : GraphMetric (JointMarkedSpace J)
  baseDist : ∀ r, Bm r → Bm r → ℝ
  coeffNorm : ∀ α : J, α.1.datum.obstruction.carrier → ℝ

variable {J}

/-- The ε-ball compares raw, marked and simultaneous joint graphs in their actual ambient spaces,
plus the fibre bases and the obstruction coefficients. -/
def thickenedBall (md : ThickenedMetricData J) (a : StableThickened J) (ε : ℝ) :
    Set (StableThickened J) :=
  {b | GraphClose md.graph a.1.2.traj.graph b.1.2.traj.graph ε ∧
    GraphClose md.jointAll (a.1.2.toThickenedData.jointMarkedGraph)
      (b.1.2.toThickenedData.jointMarkedGraph) ε ∧ ∀ α : J,
    GraphClose (md.joint α) (a.1.2.toThickenedData.markedGraph α)
      (b.1.2.toThickenedData.markedGraph α) ε ∧
    md.baseDist α.1.datum.core.r ((a.1.2.ident α).base) ((b.1.2.ident α).base) < ε ∧
    md.coeffNorm α (a.1.2.coeff α - b.1.2.coeff α) < ε}

/-- Joint graph on the entire actual auxiliary marked domain. The same
universal-curve coordinate is used together with every existing marked
fibre readout and the raw graph, preserving all correlations. -/
def ThickenedData.wholeJointGraph {k r : ℕ} (md : ThickenedMetricData J)
    (d : ThickenedData J k) (L : FloerAuxMarks d.traj.tree r) :
    Set (JointMarkedSpace J × DM.PointedClasses 0 (2+r)) :=
  L.graph md.jointAll.metric md.graph.curves d.jointReadout
    (fun q => q.2 ∈ AN.cylinderDomain d.traj.tree.main d.traj.tree.negEnd d.traj.tree.posEnd
      (d.traj.tree.pieceOf q.1) q.1)

/-- The forgotten whole-curve neighbourhood on representatives. The raw
whole graph is tested even at the empty index; at nonempty index exactly
the same auxiliary marks test the simultaneous graph and the original
base/coefficient observations. Neither branch count nor fixed auxiliary
marks on a nearby object are imposed. -/
def thickenedAuxBall (md : ThickenedMetricData J) (a : StableThickened J)
    {r : ℕ} (L : FloerAuxMarks a.1.2.traj.tree r) (ε : ℝ) : Set (StableThickened J) :=
  {b | ∃ K : FloerAuxMarks b.1.2.traj.tree r,
    metricGraphClose (FloerAuxMarks.productMetric md.graph.metric md.graph.curves r)
      (b.1.2.traj.wholeGraph md.graph K) (a.1.2.traj.wholeGraph md.graph L) ε ∧
    (J.Nonempty → b ∈ thickenedBall md a ε ∧
      metricGraphClose (FloerAuxMarks.productMetric md.jointAll.metric md.graph.curves r)
        (b.1.2.toThickenedData.wholeJointGraph md K) (a.1.2.toThickenedData.wholeJointGraph md L) ε)}

/-- The locally refined sets, using every rigidification of the centre of
an auxiliary neighbourhood (not an arbitrary union of forgotten balls). -/
def ThickenedGromovOpen (md : ThickenedMetricData J) (V : Set (StableThickened J)) : Prop :=
  ∀ a ∈ V, ∀ (r : ℕ) (L : FloerAuxMarks a.1.2.traj.tree r), L.Rigid →
    ∃ ε : ℝ, 0 < ε ∧ thickenedAuxBall md a L ε ⊆ V

/-- Topology on stable thickened representatives. The actual old graph
readouts remain continuous observations (as tested by their open balls).
The extra local sets retain the full curve and joint marked geometry. -/
def thickenedTopology (md : ThickenedMetricData J) : TopologicalSpace (StableThickened J) :=
  TopologicalSpace.generateFrom {S | (∃ (a : StableThickened J) (ε : ℝ), 0 < ε ∧
    S = thickenedBall md a ε) ∨ ThickenedGromovOpen md S}

/-- **The topology of `M̄(σ, p, q)^{≤𝔰}_I`**: the quotient topology of `thickenedTopology`. -/
def thickenedModuliTopology (md : ThickenedMetricData J) : TopologicalSpace (ThickenedModuli J) :=
  @TopologicalSpace.coinduced _ _ (Quot.mk _) (thickenedTopology md)

/-- Realization of the local auxiliary marked basis at every quotient
class; a condition on the actual geometry, not on an abstract Hausdorff
space. It implies that the additional old observation tests do not change
the specified local filters. -/
def ThickenedBallsPresentGromov (md : ThickenedMetricData J) : Prop :=
  letI := thickenedModuliTopology md
  md.graph.HasUniversalTopology ∧
  (∀ a : StableThickened J, ∃ (r : ℕ) (L : FloerAuxMarks a.1.2.traj.tree r), L.Rigid) ∧
  ∀ (a : StableThickened J) (r : ℕ) (L : FloerAuxMarks a.1.2.traj.tree r), L.Rigid →
    ∀ V : Set (ThickenedModuli J), Quot.mk _ a ∈ interior V ↔
      ∃ ε : ℝ, 0 < ε ∧ (Quot.mk _) '' thickenedAuxBall md a L ε ⊆ V

/-! ### The group action `Γ_I = ∏_{α ∈ I} S_{r_α}` -/

/-- A relabeling isomorphism by `g = (g_α) ∈ Γ_I = ∏_{α ∈ I} S_{r_α}`: an isomorphism of the Floer
trajectories under which the `r_α` marked points are permuted by `g_α` (`marks_eq`), the base point
of the fibre and the point `φ_α(q)` are moved by the action `relabel` of `S_{r_α}` on the universal
curve (`base_eq`, `point_eq`), and the coefficient is moved by the representation `E_α`
(`coeff_eq`).  For `g = 1` this is an isomorphism in the sense of `ThickenedTrajectory.Iso`. -/
structure ThickenedTrajectory.Twisted {J : Finset (FloerThickeningIndex U σ γm γp)} {k : ℕ}
    (g : ∀ α : J, α.1.datum.Γ) (a b : ThickenedTrajectory J k) where
  curve : FloerTrajectoryData.Iso a.traj b.traj
  /-- The actual domain of each partial fibre map is carried onto its
  counterpart, as required by the equality of marked maps in Def. 10.3.2. -/
  block_iff : ∀ (α : J) (c : a.traj.tree.Branch),
    c ∈ blockBranches (a.fit α) α.1.block a.traj.tree ↔
      curve.branch c ∈ blockBranches (b.fit α) α.1.block b.traj.tree
  base_eq : ∀ α : J, (b.ident α).base =
    (U α.1.datum.core.r α.1.datum.core.one_le_r).relabel.base (g α) (a.ident α).base
  point_eq : ∀ (α : J) (q : a.traj.tree.Preimage)
    (hq : q.1 ∈ blockBranches (a.fit α) α.1.block a.traj.tree)
    (hq' : (preimageMap curve.branch curve.mob q).1 ∈
      blockBranches (b.fit α) α.1.block b.traj.tree),
    (b.ident α).point ⟨preimageMap curve.branch curve.mob q, hq'⟩ =
      (U α.1.datum.core.r α.1.datum.core.one_le_r).relabel.total (g α)
        ((a.ident α).point ⟨q, hq⟩)
  coeff_eq : ∀ α : J, b.coeff α = α.1.datum.obstruction.action (g α) (a.coeff α)
  marks_eq : ∀ (α : J) (i : Fin α.1.datum.core.r),
    b.pts α (g α i) = preimageMap curve.branch curve.mob (a.pts α i)

/-- **The action of `Γ_I` on the thickened trajectories** (statement; Definition 9.2.4 as invoked in
Definition 10.3.2): every element of `Γ_I` carries every `I`-thickened trajectory to one of its
relabelings. -/
def ThickenedActionStatement (J : Finset (FloerThickeningIndex U σ γm γp)) : Prop :=
  ∀ (g : ∀ α : J, α.1.datum.Γ) {k : ℕ} (a : ThickenedTrajectory J k),
    ∃ b : ThickenedTrajectory J k, Nonempty (ThickenedTrajectory.Twisted g a b)

/-- The section `s_I` is `Γ_I`-equivariant: relabelings move the coefficients by the representation
(statement). -/
def CoeffSectionEquivariantStatement (J : Finset (FloerThickeningIndex U σ γm γp)) : Prop :=
  ∀ (g : ∀ α : J, α.1.datum.Γ) {k : ℕ} (a b : ThickenedTrajectory J k),
    Nonempty (ThickenedTrajectory.Twisted g a b) →
    ∀ α : J, b.coeff α = α.1.datum.obstruction.action (g α) (a.coeff α)

/-! ### Forgetting thickening data and the open footprint images `U_{IJ}` -/

/-- `a` is the `I`-thickened data obtained from the `J`-thickened data `b` (`I ⊆ J`) by forgetting
`(φ_α, e_α)` for `α ∈ J \ I`: the same trajectory and the same data for `α ∈ I`. -/
def ThickenedData.IsRestriction {J J' : Finset (FloerThickeningIndex U σ γm γp)} (h : J ⊆ J')
    {k : ℕ} (b : ThickenedData J' k) (a : ThickenedData J k) : Prop :=
  a.traj = b.traj ∧ ∀ α : J, HEq (a.fit α) (b.fit ⟨α.1, h α.2⟩) ∧
    HEq (a.pts α) (b.pts ⟨α.1, h α.2⟩) ∧ HEq (a.ident α) (b.ident ⟨α.1, h α.2⟩) ∧
    a.coeff α = b.coeff ⟨α.1, h α.2⟩

/-- **Compatibility of the equation with forgetting** (statement): if the extra coefficients
`e_α`, `α ∈ J' \ J`, vanish, the restriction of a `J'`-thickened trajectory satisfies the
`J`-thickened equation (10.3.1) (the extra terms are zero by linearity of `λ_α`). -/
def RestrictionEquationStatement {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') : Prop :=
  ∀ {k : ℕ} (b : ThickenedTrajectory J' k) (a : ThickenedData J k),
    (∀ α : J', α.1 ∉ J → b.coeff α = 0) → ThickenedData.IsRestriction h b.toThickenedData a → a.Equation


/-- The domain of the forgetful map (Definition 3.1.1(vi), Definition
9.2.4 as invoked by Definition 10.3.2): classes in the larger thickening
with zero newly introduced coefficients and a stable restriction to J.
This is the existing zero-coefficient restriction domain, NOT the open
footprint U_IJ in the smaller thickening. The historical identifier is
retained for compatibility with HF05. -/
def thickenedFootprint {J J' : Finset (FloerThickeningIndex U σ γm γp)} (h : J ⊆ J') :
    Set (ThickenedModuli J') :=
  {x | ∃ (b : StableThickened J') (a : ThickenedTrajectory J b.1.1),
    Quot.mk _ b = x ∧ (∀ α : J', α.1 ∉ J → b.1.2.coeff α = 0) ∧ a.IsStable ∧
      ThickenedData.IsRestriction h b.1.2.toThickenedData a.toThickenedData}

/-- A map is the actual forgetful map if its values are the stable
restrictions on representative trajectories, keeping all old data.
This condition identifies the map, independently of any openness claim. -/
def IsThickenedForgetMap {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') (ψ : ↥(thickenedFootprint h) → ThickenedModuli J) : Prop :=
  ∀ (b : StableThickened J') (a : ThickenedTrajectory J b.1.1)
      (hx : Quot.mk _ b ∈ thickenedFootprint h),
    a.IsStable → ThickenedData.IsRestriction h b.1.2.toThickenedData a.toThickenedData →
    ∃ (a' : StableThickened J), ψ ⟨Quot.mk _ b, hx⟩ = Quot.mk _ a' ∧ a'.1.1 = b.1.1 ∧
      HEq a'.1.2 a

/-- Existence of the geometric forgetful map on the zero-coefficient
restriction domain. -/
def ThickenedForgetStatement {J J' : Finset (FloerThickeningIndex U σ γm γp)} (h : J ⊆ J') : Prop :=
  ∃ ψ : ↥(thickenedFootprint h) → ThickenedModuli J, IsThickenedForgetMap h ψ

/-- The true footprint U_IJ is the image in the SMALLER thickening.
The proof that this is the geometric open footprint is an obligation;
the definition does not assume openness of either subset. -/
def thickenedFootprintImage {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') (ψ : ↥(thickenedFootprint h) → ThickenedModuli J) :
    Set (ThickenedModuli J) := Set.range ψ

/-- Each actual stable restriction of a representative is represented in
the footprint image. In particular the openness condition is not attached
to an arbitrarily chosen image unrelated to forgetting. -/
theorem IsThickenedForgetMap.restriction_mem_image
    {J J' : Finset (FloerThickeningIndex U σ γm γp)} {h : J ⊆ J'}
    {ψ : ↥(thickenedFootprint h) → ThickenedModuli J}
    (H : IsThickenedForgetMap h ψ) (b : StableThickened J')
    (a : ThickenedTrajectory J b.1.1) (hx : Quot.mk _ b ∈ thickenedFootprint h)
    (ha : a.IsStable) (hr : ThickenedData.IsRestriction h b.1.2.toThickenedData a.toThickenedData) :
    ∃ a' : StableThickened J, Quot.mk _ a' ∈ thickenedFootprintImage h ψ ∧
      a'.1.1 = b.1.1 ∧ HEq a'.1.2 a := by
  obtain ⟨a', he, hk, hh⟩ := H b a hx ha hr
  exact ⟨a', ⟨⟨Quot.mk _ b, hx⟩, he⟩, hk, hh⟩

/-- The representative condition determines at most one forgetful map.
Thus a different open-image map cannot be substituted for the actual
forgetful map. -/
theorem IsThickenedForgetMap.unique
    {J J' : Finset (FloerThickeningIndex U σ γm γp)} {h : J ⊆ J'}
    {ψ ψ' : ↥(thickenedFootprint h) → ThickenedModuli J}
    (H : IsThickenedForgetMap h ψ) (H' : IsThickenedForgetMap h ψ') : ψ = ψ' := by
  funext x
  obtain ⟨b,a,hb,hz,ha,hr⟩ := x.property
  have hx : Quot.mk _ b ∈ thickenedFootprint h := by rw [hb]; exact x.property
  obtain ⟨a₁,he₁,hk₁,hh₁⟩ := H b a hx ha hr
  obtain ⟨a₂,he₂,hk₂,hh₂⟩ := H' b a hx ha hr
  have hs₁ : a₁.1 = (⟨b.1.1,a⟩ : AnyThickened J) := Sigma.ext hk₁ hh₁
  have hs₂ : a₂.1 = (⟨b.1.1,a⟩ : AnyThickened J) := Sigma.ext hk₂ hh₂
  have hs : a₁ = a₂ := Subtype.ext (hs₁.trans hs₂.symm)
  have hx' : (⟨Quot.mk _ b,hx⟩ : ↥(thickenedFootprint h)) = x := Subtype.ext hb
  rw [← hx', he₁, he₂, hs]

/-- Definition 3.1.1(v)-(vi) and Definition 9.2.4: the image of the
actual forgetful map is open in the topology of the SMALLER thickening.
Existence and actual representative compatibility of that same map are
part of the statement, so there is no vacuous claim about empty images
or a free map. No openness is claimed for its domain in the larger space. -/
def ThickenedFootprintOpenStatement {J J' : Finset (FloerThickeningIndex U σ γm γp)}
    (h : J ⊆ J') (md : ThickenedMetricData J) : Prop :=
  ThickenedBallsPresentGromov md ∧
  ∃ ψ : ↥(thickenedFootprint h) → ThickenedModuli J,
    IsThickenedForgetMap h ψ ∧
      @IsOpen _ (thickenedModuliTopology md) (thickenedFootprintImage h ψ)


/-- A consumer which has constructed a genuine forgetful map may use the
open-image statement for that very map, by uniqueness. -/
theorem ThickenedFootprintOpenStatement.open_image
    {J J' : Finset (FloerThickeningIndex U σ γm γp)} {h : J ⊆ J'}
    {md : ThickenedMetricData J}
    (H : ThickenedFootprintOpenStatement h md)
    {ψ : ↥(thickenedFootprint h) → ThickenedModuli J}
    (Hψ : IsThickenedForgetMap h ψ) :
    @IsOpen _ (thickenedModuliTopology md) (thickenedFootprintImage h ψ) := by
  obtain ⟨_, ψ', Hψ', hop⟩ := H
  rw [Hψ.unique Hψ']
  exact hop

/-- The simplest nonzero complementary-obstruction projection has an open
forgetful image and a non-open zero fibre. This regression distinguishes the
two topological spaces in the footprint axiom. -/
example :
    let D : Set (ℝ × ℝ) := {x | x.2 = 0}
    let ψ : ↥D → ℝ := fun x => x.val.1
    IsOpen (Set.range ψ) ∧ ¬ IsOpen D := by
  dsimp only
  let D : Set (ℝ × ℝ) := {x | x.2 = 0}
  let ψ : ↥D → ℝ := fun x => x.val.1
  change IsOpen (Set.range ψ) ∧ ¬ IsOpen D
  have hsurj : Function.Surjective ψ := fun x => ⟨⟨(x,0), rfl⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [Set.range_eq_univ.mpr hsurj]
    exact isOpen_univ
  · intro h
    have hp := h.preimage (continuous_const.prod_mk continuous_id :
      Continuous (fun y : ℝ => ((0 : ℝ), y)))
    have he : (fun y : ℝ => ((0 : ℝ), y)) ⁻¹' D = ({0} : Set ℝ) := by ext y; rfl
    rw [he] at hp
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hp 0 (by simp)
    have hmem : r / 2 ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hz : r / 2 = 0 := hball hmem
    linarith

/-! ### Comparison with the local equation (C.1.1) -/

/-- **Comparison of (10.3.1) with `AN.floerResidual` of (C.1.1)** (statement; proved in
`Impl/Full/HF/FloerThickening/Residual.lean`): at a point where the coordinate `A₀ⁱ` of the piece is
holomorphic (`cylinderDifferential` commutes with `j`: `(dt, ds)∘j = (ds, -dt)`), the `M`-component
of `∂̄u` of (10.2.1) is `AN.floerResidual` with `L = 0`, the Hamiltonian vector field
`X = X_{H^σ(ℓ(s), ·, ·)}` and `dt_{C.1.1} = -(1/4π) dt` (the factor `2` of `floerResidual_apply'` and
the unit `2π` of `cylinderA`). -/
def RawResidualMatchesAN {k : ℕ} (a : FloerTrajectoryData σ γm γp k) : Prop :=
  ∀ x : a.tree.Preimage × ℂ,
    (∀ w : ℂ, cylinderDifferential a.tree (a.tree.pieceOf x.1.1) x.1.1 x.1.2 (Complex.I * w) =
      ((cylinderDifferential a.tree (a.tree.pieceOf x.1.1) x.1.1 x.1.2 w).2,
        -(cylinderDifferential a.tree (a.tree.pieceOf x.1.1) x.1.1 x.1.2 w).1)) →
    (a.dbar x).1 =
      AN.floerResidual (fun w : ℂ => Complex.I * w)
        ((σ.almostComplex (a.line.line (a.tree.pieceOf x.1.1)
          (a.tree.cylinder (a.tree.pieceOf x.1.1) x.1.1 x.1.2).2)).endo (a.building.value x.1))
        (fun w : ℂ => mfderiv 𝓘(ℝ, ℂ) I (a.building.map (a.tree.pieceOf x.1.1) x.1.1) x.1.2 w)
        (fun _ => 0)
        (fun w : ℂ => -(1 / (4 * Real.pi)) *
          (cylinderDifferential a.tree (a.tree.pieceOf x.1.1) x.1.1 x.1.2 w).1)
        (AN.hamiltonianField symp (fun y => σ.hamiltonian
          (a.line.line (a.tree.pieceOf x.1.1) (a.tree.cylinder (a.tree.pieceOf x.1.1) x.1.1 x.1.2).2)
          y (AN.unitCircleToAngle.symm (a.tree.cylinder (a.tree.pieceOf x.1.1) x.1.1 x.1.2).1))
          (a.building.value x.1))
        x.2

/-- The old solved specialization retains its original interface. -/
def ResidualMatchesAN {k : ℕ} (a : FloerTrajectory σ γm γp k) : Prop :=
  RawResidualMatchesAN a.toData

end Thickened

end ImplicitAtlas.Full.HF
end

