import Mathlib
import ImplicitAtlas.Specs.Full.MC.BrokenMorseLines
import ImplicitAtlas.Specs.Full.MC.MorseOrientationSign

/-!
# MC03-B · Signed counts, the free ℤ Morse complex, `d² = 0`, and the dual descending complex

Pardon, arXiv:1309.2370v6: (7.8.1)–(7.8.2) p.73; Prop 10.6.2 (iii) p.109; §C.13.2 p.193.
-/

namespace ImplicitAtlas.Full.MC

open scoped TensorProduct Classical

noncomputable section

/-! ### Rigid (zero-dimensional) trajectory spaces are finite -/

/-- A rigid trajectory space is compact and discrete (Pardon Prop 10.6.2 (iii)), hence finite. -/
instance {T : Type} [TopologicalSpace T] [CompactSpace T] [DiscreteTopology T] : Fintype T := by
  haveI : Finite T := finite_of_compact_of_discrete
  exact Fintype.ofFinite T

/-! ### The signed count (7.8.1) and the matrix coefficients -/

/-- (7.8.1): the signed count `⟨ω, [M]⟩ = n⁺ − n⁻` of a finite rigid trajectory space with a
nowhere vanishing orientation `ω` (`positive t` iff `ω(t)` is the positive generator). -/
def orientedCount {T : Type} [Fintype T] (positive : T → Bool) : ℤ :=
  ∑ t : T, if positive t then (1 : ℤ) else -1

/-- (7.8.1): the matrix coefficient `⟨f_σ(p), q⟩` of the differential of the Morse complex in
the paper's degree `+1` convention: the signed count `c p q` of rigid trajectories from `p` to `q`
when `ind q − ind p = 1`, and `0` otherwise. -/
def morseEntry {P : Type} (ind : P → ℤ) (c : P → P → ℤ) (p q : P) : ℤ :=
  if ind q - ind p = 1 then c p q else 0

/-- `(d²)_{p,r} = Σ_q d_{p,q} · d_{q,r}` for an integer matrix `d`. -/
def morseSquare {P : Type} [Fintype P] (d : P → P → ℤ) (p r : P) : ℤ := ∑ q : P, d p q * d q r

/-- The matrix of the differential of the usual descending Morse complex: the `(q,p)` entry
`n_{q,p}` (signed count of descending flow lines from `q` to `p`) when `ind q − ind p = 1`. -/
def descendingEntry {P : Type} (ind : P → ℤ) (n : P → P → ℤ) (q p : P) : ℤ :=
  if ind q - ind p = 1 then n q p else 0

/-! ### Signed rigid trajectory data -/

/-- The data cut out on the rigid trajectory spaces by a coherent orientation system (Pardon
(7.8.1)): the finite rigid trajectory space `M(pt,p,q)` for every pair of critical points with
`ind q − ind p = 1`, and the sign `sign σ ∈ {+1, −1}` of each rigid trajectory. -/
structure RigidTrajectoryData (P : Type) (ind : P → ℤ) where
  /-- The rigid trajectory space from `p` to `q` (`ind q − ind p = 1`). -/
  space : ∀ p q : P, ind q - ind p = 1 → Type
  [instTop : ∀ p q (h : ind q - ind p = 1), TopologicalSpace (space p q h)]
  [instCompact : ∀ p q (h : ind q - ind p = 1), CompactSpace (space p q h)]
  [instDiscrete : ∀ p q (h : ind q - ind p = 1), DiscreteTopology (space p q h)]
  /-- The sign `sign σ` of a rigid trajectory (7.8.1), relative to the orientation system. -/
  sign : ∀ p q (h : ind q - ind p = 1), space p q h → ℤ
  sign_generator : ∀ p q (h : ind q - ind p = 1) (x : space p q h),
    sign p q h x = 1 ∨ sign p q h x = -1

attribute [instance] RigidTrajectoryData.instTop RigidTrajectoryData.instCompact RigidTrajectoryData.instDiscrete

variable {P : Type} {ind : P → ℤ} (D : RigidTrajectoryData P ind)

/-- (7.8.1): the matrix coefficient `c_{p,q} = ⟨ω_{p,q}, [M(p,q)]⟩ = Σ_σ sign σ`, the signed count
of the finite rigid trajectory space. -/
def signedCount (p q : P) (h : ind q - ind p = 1) : ℤ := ∑ x : D.space p q h, D.sign p q h x

theorem signedCount_eq_orientedCount (p q : P) (h : ind q - ind p = 1) :
    signedCount D p q h = orientedCount (fun x => decide (D.sign p q h x = 1)) := by
  unfold signedCount orientedCount
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases hx : D.sign p q h x = 1
  · rw [if_pos (by simpa using hx), hx]
  · rw [if_neg (by simpa using hx), (D.sign_generator p q h x).resolve_left hx]

/-- The matrix of the differential of the data `D`: `c_{p,q} = ⟨ω_{p,q}, [M(p,q)]⟩` for
`ind q − ind p = 1` and `0` otherwise. -/
def morseCoefficient (p q : P) : ℤ :=
  if h : ind q - ind p = 1 then signedCount D p q h else 0

theorem morseEntry_signedCount (p q : P) :
    morseEntry ind (fun p q => if h : ind q - ind p = 1 then signedCount D p q h else 0) p q =
      morseCoefficient D p q := by
  by_cases h : ind q - ind p = 1
  · simp [morseEntry, morseCoefficient, h]
  · simp [morseEntry, morseCoefficient, h]

/-! ### Cancellation of signed broken pairs and `d² = 0` (Prop 10.6.2 (iii)) -/

/-- The one-dimensional boundary sign cancellation, in its algebraic form: for critical points
`p`, `r` with `ind r − ind p = 2` the space `M(pt,p,r)` is a compact one-dimensional orbifold
whose boundary is parametrized (7.2.2) by the broken rigid pairs `(u : p → q, v : q → r)`; by
(7.2.4) the boundary value of `ω(pt,p,r)` at `u ⋅ v` is `(−1)^{gr p} sign(u) · sign(v)`, so the
vanishing of the signed count of the boundary of the compact one-dimensional manifold is the
vanishing of the signed count of broken pairs. -/
def CancellationStatement [Fintype P] (D : RigidTrajectoryData P ind) : Prop :=
  ∀ (p r : P) (hpr : ind r - ind p = 2),
    (∑ q : P, (if hq : ind q - ind p = 1 then
        ∑ u : D.space p q hq, ∑ v : D.space q r (by omega), D.sign p q hq u * D.sign q r (by omega) v
      else 0)) = 0

/-- `d² = 0`: the cancellation of signed broken pairs between `p` and `r` gives
`(d²)_{p,r} = Σ_q c_{p,q} c_{q,r} = 0`. -/
theorem morseSquare_eq_zero_of_cancellation [Fintype P] (p r : P) (hpr : ind r - ind p = 2)
    (hcancel : (∑ q : P, (if hq : ind q - ind p = 1 then
        ∑ u : D.space p q hq, ∑ v : D.space q r (by omega), D.sign p q hq u * D.sign q r (by omega) v
      else 0)) = 0) :
    morseSquare (fun p q => morseEntry ind (morseCoefficient D) p q) p r = 0 := by
  have key : ∀ q : P,
      morseEntry ind (morseCoefficient D) p q * morseEntry ind (morseCoefficient D) q r =
        (if hq : ind q - ind p = 1 then
          ∑ u : D.space p q hq, ∑ v : D.space q r (by omega),
            D.sign p q hq u * D.sign q r (by omega) v
        else 0) := by
    intro q
    by_cases hq : ind q - ind p = 1
    · have hrq : ind r - ind q = 1 := by omega
      simp only [morseEntry, morseCoefficient, signedCount, dif_pos hq, dif_pos hrq, if_pos hq,
        if_pos hrq, Finset.sum_mul_sum]
    · simp only [morseEntry, if_neg hq, zero_mul]
      rw [dif_neg hq]
  simp only [morseSquare]
  exact (Finset.sum_congr rfl (fun q _ => key q)).trans hcancel

/-- `d² = 0` for the matrix of the differential of `D`, from the cancellation statement. -/
theorem morseSquare_eq_zero [Fintype P] (hcancel : CancellationStatement D) (p r : P) :
    morseSquare (fun p q => morseEntry ind (morseCoefficient D) p q) p r = 0 := by
  by_cases h : ind r - ind p = 2
  · exact morseSquare_eq_zero_of_cancellation D p r h (hcancel p r h)
  · simp only [morseSquare, morseEntry]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    by_cases h1 : ind q - ind p = 1
    · by_cases h2 : ind r - ind q = 1
      · omega
      · rw [if_neg h2, mul_zero]
    · rw [if_neg h1, zero_mul]

/-! ### The free ℤ Morse complex in the degree `+1` convention -/

/-- The free abelian group on the critical points of index `i`: `M^morse_i = ℤ⟨crit_i⟩`. -/
abbrev morseGroup (D : RigidTrajectoryData P ind) (i : ℤ) : Type := {p : P // ind p = i} →₀ ℤ

instance (_D : RigidTrajectoryData P ind) (i : ℤ) : Module.Free ℤ (morseGroup _D i) :=
  Module.Free.of_basis (Finsupp.basisSingleOne (R := ℤ) (ι := {p : P // ind p = i}))

/-- The coordinate of `Σ_q c_q · q` at `q₀` is `c_{q₀}`. -/
theorem finsupp_sum_single_apply {ι : Type} [Fintype ι] (c : ι → ℤ) (q₀ : ι) :
    ((∑ q : ι, c q • Finsupp.single q (1 : ℤ) : ι →₀ ℤ)) q₀ = c q₀ := by
  have h0 : ((∑ q : ι, c q • Finsupp.single q (1 : ℤ) : ι →₀ ℤ)) q₀ =
      Finsupp.lapply (R := ℤ) q₀ (∑ q : ι, c q • Finsupp.single q (1 : ℤ) : ι →₀ ℤ) := rfl
  have h : Finsupp.lapply (R := ℤ) q₀ (∑ q : ι, c q • Finsupp.single q (1 : ℤ) : ι →₀ ℤ) =
      ∑ q : ι, Finsupp.lapply (R := ℤ) q₀ (c q • Finsupp.single q (1 : ℤ) : ι →₀ ℤ) :=
    map_sum _ _ _
  rw [h0, h]
  simp only [Finsupp.lapply_apply, map_smul, Finsupp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single_of_mem q₀ (Finset.mem_univ q₀)
    (fun b _ hb => by rw [if_neg hb, mul_zero])]
  simp

/-- The differential `M^morse_i → M^morse_{i+1}` (degree `+1`): on a generator `p`,
`d p = Σ_q c_{p,q} · q` over the critical points `q` of index `i + 1`. -/
def morseDifferential [Fintype P] (D : RigidTrajectoryData P ind) (i : ℤ) :
    morseGroup D i →ₗ[ℤ] morseGroup D (i + 1) :=
  Finsupp.linearCombination ℤ (fun p : {p : P // ind p = i} =>
    ∑ q : {q : P // ind q = i + 1},
      morseEntry ind (morseCoefficient D) (p : P) (q : P) • Finsupp.single q (1 : ℤ))

/-- The differential of the usual descending (index-lowering) Morse complex `C_{i+1} → C_i`,
on a generator `q` of index `i + 1`: `∂ q = Σ_p n_{q,p} · p` over the critical points `p` of
index `i`. -/
def descendingDifferential [Fintype P] (D : RigidTrajectoryData P ind) (n : P → P → ℤ) (i : ℤ) :
    morseGroup D (i + 1) →ₗ[ℤ] morseGroup D i :=
  Finsupp.linearCombination ℤ (fun q : {q : P // ind q = i + 1} =>
    ∑ p : {p : P // ind p = i},
      descendingEntry ind n (q : P) (p : P) • Finsupp.single p (1 : ℤ))

/-- The matrix of the differential on generators. -/
theorem morseDifferential_single [Fintype P] (D : RigidTrajectoryData P ind) (i : ℤ)
    (p : {p : P // ind p = i}) (q : {q : P // ind q = i + 1}) :
    morseDifferential D i (Finsupp.single p (1 : ℤ)) q =
      morseEntry ind (morseCoefficient D) (p : P) (q : P) := by
  simp only [morseDifferential, Finsupp.linearCombination_single, one_smul]
  exact finsupp_sum_single_apply _ q

theorem descendingDifferential_single [Fintype P] (D : RigidTrajectoryData P ind) (n : P → P → ℤ)
    (i : ℤ) (q : {q : P // ind q = i + 1}) (p : {p : P // ind p = i}) :
    descendingDifferential D n i (Finsupp.single q (1 : ℤ)) p =
      descendingEntry ind n (q : P) (p : P) := by
  simp only [descendingDifferential, Finsupp.linearCombination_single, one_smul]
  exact finsupp_sum_single_apply _ p

/-- The free integral Morse complex `M^morse` in the paper's degree `+1` convention (Pardon
(7.2.4), Prop. 10.6.2 (iii)): the graded free abelian groups `M^morse_i = ℤ⟨crit_i⟩` with the
signed differential family `d = (d_i)`, `d_i : M^morse_i → M^morse_{i+1}`, satisfying `d² = 0`
(the differential is the component of a cochain complex of free ℤ-modules). -/
def morseComplex [Fintype P] (D : RigidTrajectoryData P ind)
    (hd : ∀ (i : ℤ) (x : morseGroup D i), morseDifferential D (i + 1) (morseDifferential D i x) = 0) :
    { d : ∀ i : ℤ, morseGroup D i →ₗ[ℤ] morseGroup D (i + 1) //
      ∀ (i : ℤ) (x : morseGroup D i), d (i + 1) (d i x) = 0 } :=
  ⟨morseDifferential D, hd⟩

/-- `d² = 0` at the level of the complex, from `d² = 0` at the level of the matrix. -/
def MorseDifferentialSquareStatement [Fintype P] (D : RigidTrajectoryData P ind) : Prop :=
  (∀ p r : P, morseSquare (fun p q => morseEntry ind (morseCoefficient D) p q) p r = 0) →
    ∀ (i : ℤ) (x : morseGroup D i), morseDifferential D (i + 1) (morseDifferential D i x) = 0

/-- Pardon (7.8.2): the Morse complex (degree `+1`) is the linear dual of the usual descending
complex: under the identification `M^morse_i ≅ Hom(C_i, ℤ)` by the dual basis, `d_i = ∂_{i+1}^*`,
i.e. the matrix `c_{p,q}` is the transpose `n_{q,p}` of the descending matrix. -/
def MorseDualStatement [Fintype P] (D : RigidTrajectoryData P ind) (n : P → P → ℤ) : Prop :=
  ∀ i : ℤ, ∀ (p : {p : P // ind p = i}) (q : {q : P // ind q = i + 1}),
    morseDifferential D i (Finsupp.single p (1 : ℤ)) q =
      descendingDifferential D n i (Finsupp.single q (1 : ℤ)) p

/-- The duality statement follows from the transposition of the matrix coefficients. -/
theorem morseDualStatement_of_transpose [Fintype P] (D : RigidTrajectoryData P ind) (n : P → P → ℤ)
    (h : ∀ p q : P, ind q - ind p = 1 → n q p = morseEntry ind (morseCoefficient D) p q) :
    MorseDualStatement D n := by
  intro i p q
  have hp := p.2
  have hq := q.2
  have hpq : ind (q : P) - ind (p : P) = 1 := by omega
  rw [morseDifferential_single, descendingDifferential_single]
  simp only [descendingEntry, if_pos hpq]
  exact (h p q hpq).symm

/-- The square of the descending matrix is the transpose of the square of its transpose (the
Morse matrix): `(∂²)_{q,r} = ((∂ᵗ)²)_{r,q}` term by term. -/
theorem descendingSquare_transpose [Fintype P] (ind : P → ℤ) (n : P → P → ℤ) (q r : P) :
    (∑ p : P, descendingEntry ind n q p * descendingEntry ind n p r) =
      morseSquare (fun a b => descendingEntry ind n b a) r q := by
  unfold descendingEntry morseSquare
  exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)

/-! ### The rigid trajectory data of a coherent orientation system (Def 7.2.6, Prop C.13.2) -/

section Coherent

open MorseOrientation

variable {P : Type} {S : SimplexOrientationSystem} {F : FloerOrientationLines P}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : GW.ClosedSymplectic E X} {J : CompatibleJ M} {f : X → ℝ} {Λ : Type}
  {obj : P → X × Λ} {B : MorseBoundaryMaps J f obj} {τ : CoherentTrivialization F}

/-- The rigid trajectory data cut out by a coherent orientation system `O` (Def 7.2.6 in the
identifications of Prop C.13.2, MC03-A) together with a family of point evaluations
`ev_{p,q} : totalLine S F 0 p q ≃ₗ ℤ` of the total orientation lines: the rigid spaces
`M(pt, obj p, obj q)`, compact and discrete by Prop 10.6.2 (iii), with the sign (7.8.1) of a
rigid trajectory `u` given by `O.sign p q u (ev p q) = ev_{p,q} (ω(u))`, which is `+1` or `−1`
since `ω(u)` is an orientation generator (`O.primitive`). -/
def RigidTrajectoryData.ofCoherent (O : CoherentMorseOrientation S F J f obj B τ)
    (ev : ∀ p q : P, totalLine S F 0 p q ≃ₗ[ℤ] ℤ)
    [∀ p q : P, CompactSpace (MorseSpace J f 0 Λ (obj p) (obj q))]
    [∀ p q : P, DiscreteTopology (MorseSpace J f 0 Λ (obj p) (obj q))] :
    RigidTrajectoryData P O.gr where
  space p q _ := MorseSpace J f 0 Λ (obj p) (obj q)
  instTop p q _ := inferInstanceAs (TopologicalSpace (MorseSpace J f 0 Λ (obj p) (obj q)))
  instCompact p q _ := inferInstanceAs (CompactSpace (MorseSpace J f 0 Λ (obj p) (obj q)))
  instDiscrete p q _ := inferInstanceAs (DiscreteTopology (MorseSpace J f 0 Λ (obj p) (obj q)))
  sign p q _ u := O.sign p q u (ev p q)
  sign_generator p q _ u := O.sign_generator p q u (ev p q)

theorem ofCoherent_space (O : CoherentMorseOrientation S F J f obj B τ)
    (ev : ∀ p q : P, totalLine S F 0 p q ≃ₗ[ℤ] ℤ)
    [∀ p q : P, CompactSpace (MorseSpace J f 0 Λ (obj p) (obj q))]
    [∀ p q : P, DiscreteTopology (MorseSpace J f 0 Λ (obj p) (obj q))]
    (p q : P) (h : O.gr q - O.gr p = 1) :
    (RigidTrajectoryData.ofCoherent O ev).space p q h = MorseSpace J f 0 Λ (obj p) (obj q) := rfl

theorem ofCoherent_sign (O : CoherentMorseOrientation S F J f obj B τ)
    (ev : ∀ p q : P, totalLine S F 0 p q ≃ₗ[ℤ] ℤ)
    [∀ p q : P, CompactSpace (MorseSpace J f 0 Λ (obj p) (obj q))]
    [∀ p q : P, DiscreteTopology (MorseSpace J f 0 Λ (obj p) (obj q))]
    (p q : P) (h : O.gr q - O.gr p = 1) (u : MorseSpace J f 0 Λ (obj p) (obj q)) :
    (RigidTrajectoryData.ofCoherent O ev).sign p q h u = O.sign p q u (ev p q) := rfl

/-- Prop 10.6.2 (iii), the geometric input for `d² = 0`: for critical points `p`, `r` with
`gr r − gr p = 2` the rigid trajectory space `M(pt, obj p, obj r)` is a compact one-dimensional
orbifold whose boundary is parametrized (7.2.2) by the broken rigid pairs `(u, v)`,
`u : obj p → obj q`, `v : obj q → obj r`, through critical points `q` of index `gr p + 1`, glued
by `B.concat 0 0 le_rfl p q r u v`; the boundary orientation is (7.2.4) the product
`paritySign (gr p) · sign(u) · sign(v)` of the point evaluations, i.e. `O.boundarySign`. A compact
one-dimensional orbifold has as many positively as negatively oriented boundary points, so the
signed count of the boundary stratum vanishes. -/
def BoundaryCancellationStatement (O : CoherentMorseOrientation S F J f obj B τ)
    (ev : ∀ p q : P, totalLine S F 0 p q ≃ₗ[ℤ] ℤ)
    [∀ p q : P, CompactSpace (MorseSpace J f 0 Λ (obj p) (obj q))]
    [∀ p q : P, DiscreteTopology (MorseSpace J f 0 Λ (obj p) (obj q))] [Fintype P] : Prop :=
  ∀ p r : P, O.gr r - O.gr p = 2 →
    (∑ q : P, if O.gr q - O.gr p = 1 then
      ∑ u : MorseSpace J f 0 Λ (obj p) (obj q), ∑ v : MorseSpace J f 0 Λ (obj q) (obj r),
        O.boundarySign p q r (B.concat 0 0 le_rfl p q r u v) (ev p q) (ev q r)
    else 0) = 0

theorem paritySign_ne_zero (z : ℤ) : MorseOrientation.paritySign z ≠ 0 := by
  intro h
  have hs := MorseOrientation.paritySign_sq z
  rw [h, zero_mul] at hs
  exact zero_ne_one hs

/-- Prop 10.6.2 (iii): the vanishing of the signed count of the boundary of the compact
one-dimensional trajectory spaces gives the cancellation of signed broken rigid pairs: by the
product rule (7.2.4) (`O.product_sign`) the boundary sign of the broken pair `(u, v)` is
`paritySign (gr p) · sign(u) · sign(v)`, and `paritySign (gr p) = ±1 ≠ 0`. -/
theorem cancellationStatement_of_boundary (O : CoherentMorseOrientation S F J f obj B τ)
    (ev : ∀ p q : P, totalLine S F 0 p q ≃ₗ[ℤ] ℤ)
    [∀ p q : P, CompactSpace (MorseSpace J f 0 Λ (obj p) (obj q))]
    [∀ p q : P, DiscreteTopology (MorseSpace J f 0 Λ (obj p) (obj q))] [Fintype P]
    (hbc : BoundaryCancellationStatement O ev) :
    CancellationStatement (RigidTrajectoryData.ofCoherent O ev) := by
  intro p r hpr
  show (∑ q : P, (if hq : O.gr q - O.gr p = 1 then
      ∑ u : MorseSpace J f 0 Λ (obj p) (obj q), ∑ v : MorseSpace J f 0 Λ (obj q) (obj r),
        O.sign p q u (ev p q) * O.sign q r v (ev q r)
    else 0)) = 0
  have key : ∀ q : P,
      (if O.gr q - O.gr p = 1 then
        ∑ u : MorseSpace J f 0 Λ (obj p) (obj q), ∑ v : MorseSpace J f 0 Λ (obj q) (obj r),
          O.boundarySign p q r (B.concat 0 0 le_rfl p q r u v) (ev p q) (ev q r)
      else 0) =
      MorseOrientation.paritySign (O.gr p) *
        (if hq : O.gr q - O.gr p = 1 then
          ∑ u : MorseSpace J f 0 Λ (obj p) (obj q), ∑ v : MorseSpace J f 0 Λ (obj q) (obj r),
            O.sign p q u (ev p q) * O.sign q r v (ev q r)
        else 0) := by
    intro q
    by_cases hq : O.gr q - O.gr p = 1
    · simp only [dif_pos hq, if_pos hq, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← mul_assoc]
      exact (O.product_sign p q r u v (ev p q) (ev q r)).symm
    · rw [dif_neg hq, if_neg hq, mul_zero]
  refine (mul_eq_zero.mp ?_).resolve_left (paritySign_ne_zero (O.gr p))
  rw [Finset.mul_sum]
  exact Eq.trans (Finset.sum_congr rfl (fun q _ => (key q).symm)) (hbc p r hpr)

/-- `d² = 0` for the matrix of the Morse differential of a coherent orientation system, from the
one-dimensional boundary sign cancellation (Prop 10.6.2 (iii)). -/
theorem morseSquare_eq_zero_of_boundary (O : CoherentMorseOrientation S F J f obj B τ)
    (ev : ∀ p q : P, totalLine S F 0 p q ≃ₗ[ℤ] ℤ)
    [∀ p q : P, CompactSpace (MorseSpace J f 0 Λ (obj p) (obj q))]
    [∀ p q : P, DiscreteTopology (MorseSpace J f 0 Λ (obj p) (obj q))] [Fintype P]
    (hbc : BoundaryCancellationStatement O ev) (p r : P) :
    morseSquare (fun p q => morseEntry O.gr (morseCoefficient (RigidTrajectoryData.ofCoherent O ev)) p q)
      p r = 0 :=
  morseSquare_eq_zero _ (cancellationStatement_of_boundary O ev hbc) p r

/-- Prop 10.6.2 (iii): there exist a coherent trivialization `τ` of the Floer orientation lines
and a coherent orientation system `O` (Def 7.2.6 in the identifications of Prop C.13.2) together
with point evaluations of the total lines, whose compact rigid trajectory spaces satisfy the
one-dimensional boundary sign cancellation `BoundaryCancellationStatement O ev` (hence, by
`cancellationStatement_of_boundary` and `morseSquare_eq_zero`, the Morse complex satisfies
`d² = 0`). Continuity of `ω`, the `π`-invariance and the coincidence with the usual orientations
of Morse theory are proven in the Morse–Floer comparison cards. -/
def MorseOrientationExistenceStatement (S : SimplexOrientationSystem)
    (F : FloerOrientationLines P) (J : CompatibleJ M) (f : X → ℝ) (obj : P → X × Λ)
    (B : MorseBoundaryMaps J f obj)
    [∀ p q : P, CompactSpace (MorseSpace J f 0 Λ (obj p) (obj q))]
    [∀ p q : P, DiscreteTopology (MorseSpace J f 0 Λ (obj p) (obj q))] [Fintype P] : Prop :=
  ∃ τ : CoherentTrivialization F, ∃ O : CoherentMorseOrientation S F J f obj B τ,
    ∃ ev : ∀ p q : P, totalLine S F 0 p q ≃ₗ[ℤ] ℤ,
      BoundaryCancellationStatement O ev

end Coherent

end

end ImplicitAtlas.Full.MC
