import ImplicitAtlas.Specs.Full.AN.Floer.MorseSimplex

/-! Pardon, Appendix C.1.3 (pp. 166–168): stratified break parameters, transverse
slices and the glued Morse trajectories `ℓ_{α,w}`.

The data live on the simplex side only; no target manifold appears.  Everything is
local: nothing here asks for compactness, regularity or surjectivity of a linearised
operator, and existence/uniqueness of `ℓ_{α,w}` is a proposition
(`FloerMorseDeformation.HasLocalTrajectories`), never a structure field. -/

noncomputable section
open Filter Topology
open scoped ContDiff
namespace ImplicitAtlas.Full.AN

/-! ### Strata (data (7.1.3)–(7.1.5) of Definition 7.1.7) -/

/-- A combinatorial stratum of `M(σ,p,q)`, in the form of (7.1.3)–(7.1.5): a face
`0 = j₀ < ⋯ < j_dim = n` of `Δⁿ`, break positions `0 = a₀ ≤ ⋯ ≤ a_blocks = dim` among the
face vertices, and generators `p_r` over the vertex `j_{a_r}`.  The `r`-th factor is
`(σ|[j_{a_{r-1}} … j_{a_r}], p_{r-1}, p_r)`.  `Orbit v` is the set of generators over the
vertex `v` (Definition 7.1.2); the support condition of Definition 7.1.7 is not imposed. -/
structure FloerStratum (n : ℕ) (Orbit : Fin (n + 1) → Type) where
  dim : ℕ
  blocks : ℕ
  blocks_pos : 0 < blocks
  vertex : FloerSimplex.Face dim n
  vertex_first : vertex 0 = 0
  vertex_last : vertex (Fin.last dim) = Fin.last n
  cut : Fin (blocks + 1) → Fin (dim + 1)
  cut_mono : Monotone cut
  cut_first : cut 0 = 0
  cut_last : cut (Fin.last blocks) = Fin.last dim
  orbit : ∀ r : Fin (blocks + 1), Orbit (vertex (cut r))

namespace FloerStratum
variable {n : ℕ} {Orbit : Fin (n + 1) → Type} (st : FloerStratum n Orbit)

/-- Dimension of the `r`-th factor face. -/
def blockDim (r : Fin st.blocks) : ℕ := (st.cut r.succ).val - (st.cut r.castSucc).val

/-- The face `[j_{a_{r-1}} … j_{a_r}]` of `Δⁿ` carrying the `r`-th factor. -/
def blockFace (r : Fin st.blocks) : FloerSimplex.Face (st.blockDim r) n :=
  OrderEmbedding.ofStrictMono
    (fun t : Fin (st.blockDim r + 1) =>
      st.vertex ⟨(st.cut r.castSucc).val + t.val, by
        have h1 := t.isLt
        have h2 := (st.cut r.succ).isLt
        have h3 : (st.cut r.castSucc).val ≤ (st.cut r.succ).val :=
          st.cut_mono (Fin.castSucc_le_succ r)
        unfold blockDim at h1
        omega⟩)
    (by
      intro a b hab
      apply st.vertex.strictMono
      exact Nat.add_lt_add_left hab _)

/-- The closed face `Δ^{[i₀…i_m]} ⊆ Δⁿ` of the `r`-th factor. -/
def blockSimplex (r : Fin st.blocks) : Set (FloerSimplex n) :=
  Set.range (FloerSimplex.faceInclusion (st.blockFace r))

end FloerStratum

/-- The base Floer trajectory data `(ℓ₀, (γᵢ))` lies in `M^{≤𝔰}`: the break sequence
`(j_{a_r}, p_r)` of `𝔰` is the subsequence `cut` of the vertex/orbit sequence
`(vᵢ, γᵢ)` of the broken path, and the segments between two consecutive `cut`s run
inside the face of the corresponding factor.  `γ i` is the orbit asymptotic at the `i`-th
break `q_i` (Definition 10.2.2(iii)). -/
structure FloerStratumFit {n k : ℕ} {Orbit : Fin (n + 1) → Type} (st : FloerStratum n Orbit)
    (p : FloerMorsePath n k) (γ : ∀ i : Fin (k + 1), Orbit (p.vertex i)) where
  cut : Fin (st.blocks + 1) → Fin (k + 1)
  cut_strictMono : StrictMono cut
  cut_first : cut 0 = 0
  cut_last : cut (Fin.last st.blocks) = Fin.last k
  vertex_cut : ∀ r, p.vertex (cut r) = st.vertex (st.cut r)
  orbit_cut : ∀ r, HEq (γ (cut r)) (st.orbit r)
  inside : ∀ (r : Fin st.blocks) (i : Fin k), (cut r.castSucc).val ≤ i.val →
    i.val < (cut r.succ).val → ∀ s, p.line i s ∈ st.blockSimplex r

namespace FloerStratumFit
variable {n k : ℕ} {Orbit : Fin (n + 1) → Type} {st : FloerStratum n Orbit}
  {p : FloerMorsePath n k} {γ : ∀ i : Fin (k + 1), Orbit (p.vertex i)}

/-- Every segment lies in exactly the factor of `𝔰` that contains it. -/
theorem exists_block (F : FloerStratumFit st p γ) (i : Fin k) :
    ∃ r : Fin st.blocks, (F.cut r.castSucc).val ≤ i.val ∧ i.val < (F.cut r.succ).val := by
  classical
  let P : ℕ → Prop := fun t => ∃ h : t < st.blocks + 1, (F.cut ⟨t, h⟩).val ≤ i.val
  have hP0 : P 0 := ⟨Nat.succ_pos _, by
    have h0 : F.cut ⟨0, Nat.succ_pos _⟩ = 0 := F.cut_first
    rw [h0]
    exact Nat.zero_le _⟩
  have hr0 : P (Nat.findGreatest P st.blocks) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  have hr0le : Nat.findGreatest P st.blocks ≤ st.blocks := Nat.findGreatest_le _
  have hlt : Nat.findGreatest P st.blocks < st.blocks := by
    by_contra hge
    have heq : Nat.findGreatest P st.blocks = st.blocks := le_antisymm hr0le (not_lt.mp hge)
    obtain ⟨h, hh⟩ := hr0
    have hl : (⟨Nat.findGreatest P st.blocks, h⟩ : Fin (st.blocks + 1)) = Fin.last st.blocks :=
      Fin.ext heq
    rw [hl, F.cut_last] at hh
    have := i.isLt
    simp only [Fin.val_last] at hh
    omega
  refine ⟨⟨Nat.findGreatest P st.blocks, hlt⟩, ?_, ?_⟩
  · obtain ⟨h, hh⟩ := hr0
    exact hh
  · by_contra hn
    have hP : P (Nat.findGreatest P st.blocks + 1) :=
      ⟨by omega, not_lt.mp hn⟩
    have := Nat.le_findGreatest (P := P) (n := st.blocks) (by omega) hP
    omega

end FloerStratumFit

/-! ### Glued real axes and glued flow lines (pp. 167–168) -/

namespace FloerMorse

/-- `6S` for a gluing parameter `α = e^{-6S}`. -/
def glueLength (a : ℝ) : ℝ := -Real.log a

variable {n k : ℕ}

/-- The copy of `ℝ` before the break `q_{j+1}`; breaks are indexed by `Fin (k-1)`. -/
def leftCopy (j : Fin (k - 1)) : Fin k := ⟨j.val, by have := j.isLt; omega⟩

/-- The copy of `ℝ` after the break `q_{j+1}`. -/
def rightCopy (j : Fin (k - 1)) : Fin k := ⟨j.val + 1, by have := j.isLt; omega⟩

/-- The `i`-th copy of `ℝ` of `(∐ ℝ)_α`: cut to `s ≤ 6S` if glued to the next copy and to
`s ≥ -6S` if glued to the previous copy; a vanishing parameter changes nothing. -/
def gluedAxis (α : Fin (k - 1) → ℝ) (i : Fin k) : Set ℝ :=
  {s | (∀ j : Fin (k - 1), leftCopy j = i → 0 < α j → s ≤ glueLength (α j)) ∧
       (∀ j : Fin (k - 1), rightCopy j = i → 0 < α j → -glueLength (α j) ≤ s)}

/-- The `i`-th copy is glued to the previous one. -/
def HasGluedPrev (α : Fin (k - 1) → ℝ) (i : Fin k) : Prop :=
  ∃ j : Fin (k - 1), rightCopy j = i ∧ 0 < α j

/-- The `i`-th copy is glued to the next one. -/
def HasGluedNext (α : Fin (k - 1) → ℝ) (i : Fin k) : Prop :=
  ∃ j : Fin (k - 1), leftCopy j = i ∧ 0 < α j

/-- A flow line `ℓ : (∐ ℝ)_α → Δⁿ` of (10.1.2), given by its restrictions to the truncated
copies.  `[0,6S]` in copy `j` is identified with `[-6S,0]` in copy `j+1` through
`s' = s - 6S`; copies that are not glued at an end keep their asymptotic vertex of the
base path.  Parameters are small enough that `α ≤ 1`. Values outside the axes are
irrelevant. -/
structure IsGluedFlow (p : FloerMorsePath n k) (α : Fin (k - 1) → ℝ)
    (ℓ : Fin k → ℝ → FloerSimplex n) : Prop where
  admissible : ∀ j, 0 ≤ α j ∧ α j ≤ 1
  flow : ∀ i, ∀ s ∈ gluedAxis α i, ∀ c : Fin n,
    HasDerivWithinAt (fun t => (ℓ i t).val c) (FloerSimplex.velocity (ℓ i s).val c)
      (gluedAxis α i) s
  overlap : ∀ j, 0 < α j → ∀ s ∈ Set.Icc 0 (glueLength (α j)),
    ℓ (leftCopy j) s = ℓ (rightCopy j) (s - glueLength (α j))
  leftEnd : ∀ i, ¬ HasGluedPrev α i →
    Tendsto (ℓ i) atBot (𝓝 (FloerSimplex.vertex (p.vertex i.castSucc)))
  rightEnd : ∀ i, ¬ HasGluedNext α i →
    Tendsto (ℓ i) atTop (𝓝 (FloerSimplex.vertex (p.vertex i.succ)))

/-- The origin `0_i` of every truncated copy survives the truncation. -/
theorem zero_mem_gluedAxis {p : FloerMorsePath n k} {α : Fin (k - 1) → ℝ}
    {ℓ : Fin k → ℝ → FloerSimplex n} (h : IsGluedFlow p α ℓ) (i : Fin k) :
    (0 : ℝ) ∈ gluedAxis α i := by
  refine ⟨fun j _ hj => ?_, fun j _ hj => ?_⟩
  · unfold glueLength
    have := Real.log_nonpos hj.le (h.admissible j).2
    linarith
  · unfold glueLength
    have := Real.log_nonpos hj.le (h.admissible j).2
    linarith

/-- The product `Δ^{[v_{i-1}…v_i]} × [0,ε)^N` as a subset of `ℝ^d × ℝ^N`. -/
def collar (d N : ℕ) (ε : ℝ) : Set ((Fin d → ℝ) × (Fin N → ℝ)) :=
  {z | z.1 ∈ floerSimplex d ∧ ∀ a, z.2 a ∈ Set.Ico 0 ε}

end FloerMorse

open FloerMorse

/-! ### The transverse slice at one nonconstant segment -/

/-- A local hypersurface of the face `Δ^{[v_{i-1}…v_i]}` transverse to the flow (10.1.2):
the zero set, inside the face, of a smooth function `defining` on an open neighbourhood
`nbhd` on which the derivative of `defining` along the velocity field never vanishes. -/
structure FloerHypersurface {n k : ℕ} (p : FloerMorsePath n k) (i : Fin k) where
  nbhd : Set (Fin n → ℝ)
  nbhd_open : IsOpen nbhd
  defining : (Fin n → ℝ) → ℝ
  defining_smooth : ContDiff ℝ ∞ defining
  transverse : ∀ x ∈ nbhd, fderiv ℝ defining x (FloerSimplex.velocity x) ≠ 0

/-- The hypersurface `Hⁱ ⊆ Δ^{[v_{i-1}…v_i]}` as a set of simplex points. -/
def FloerHypersurface.set {n k : ℕ} {p : FloerMorsePath n k} {i : Fin k}
    (H : FloerHypersurface p i) : Set (FloerSimplex n) :=
  {y | y ∈ p.segmentSimplex i ∧ y.val ∈ H.nbhd ∧ H.defining y.val = 0}

/-- Pardon C.1.3, p. 168, for the `i`-th segment: a local hypersurface `Hⁱ` of the face
`Δ^{[v_{i-1}…v_i]}` through `ℓ₀ⁱ(0)` and transverse to the flow, and a smooth
parameterization `Δ^{[v_{i-1}…v_i]} × [0,ε)^{N} → Δⁿ` of a relative neighbourhood of that
face, with smooth inverse, which restricts to the face inclusion at `0`; `N` is the
codimension `n - (v_i - v_{i-1})` of the face, and the normal coordinates are indexed by the
`N` directions leaving it.  The thickening `H̄ⁱ` and the projection `H̄ⁱ → Hⁱ` are derived. -/
structure FloerSliceAt {n k : ℕ} (p : FloerMorsePath n k) (i : Fin k) where
  surface : FloerHypersurface p i
  base_mem : p.line i 0 ∈ surface.set
  ε : ℝ
  ε_pos : 0 < ε
  param : (Fin (p.faceDim i) → ℝ) × (Fin (n - p.faceDim i) → ℝ) → (Fin n → ℝ)
  invParam : (Fin n → ℝ) → (Fin (p.faceDim i) → ℝ) × (Fin (n - p.faceDim i) → ℝ)
  param_face : ∀ x : FloerSimplex (p.faceDim i),
    param (x.val, 0) = (FloerSimplex.faceInclusion (p.segmentFace i) x).val
  param_mem : ∀ z ∈ collar (p.faceDim i) (n - p.faceDim i) ε, param z ∈ floerSimplex n
  param_smooth : ContDiffOn ℝ ∞ param (collar (p.faceDim i) (n - p.faceDim i) ε)
  param_left_inv : ∀ z ∈ collar (p.faceDim i) (n - p.faceDim i) ε, invParam (param z) = z
  invParam_smooth : ContDiffOn ℝ ∞ invParam (param '' collar (p.faceDim i) (n - p.faceDim i) ε)
  param_nbhd : ∃ U : Set (Fin n → ℝ), IsOpen U ∧ (∀ y ∈ p.segmentSimplex i, y.val ∈ U) ∧
    U ∩ floerSimplex n = param '' collar (p.faceDim i) (n - p.faceDim i) ε

namespace FloerSliceAt
variable {n k : ℕ} {p : FloerMorsePath n k} {i : Fin k} (S : FloerSliceAt p i)

/-- The local hypersurface `Hⁱ ⊆ Δ^{[v_{i-1}…v_i]}`. -/
def hyper : Set (FloerSimplex n) := S.surface.set

/-- The thickening `H̄ⁱ = Hⁱ × [0,ε)^N`, as the image of `Hⁱ × [0,ε)^N` under `param`. -/
def thick : Set (FloerSimplex n) :=
  {y | ∃ z ∈ collar (p.faceDim i) (n - p.faceDim i) S.ε,
    ∃ x : FloerSimplex (p.faceDim i), x.val = z.1 ∧
      FloerSimplex.faceInclusion (p.segmentFace i) x ∈ S.hyper ∧ S.param z = y.val}

open Classical in
/-- The projection `H̄ⁱ → Hⁱ`: forget the normal coordinates. It is only meaningful on
`H̄ⁱ`; elsewhere it is the identity. -/
def proj (y : FloerSimplex n) : FloerSimplex n :=
  if h : (S.invParam y.val).1 ∈ floerSimplex (p.faceDim i) then
    FloerSimplex.faceInclusion (p.segmentFace i) ⟨_, h⟩
  else y

/-- The base point `ℓ₀ⁱ(0)` lies on `Hⁱ`. -/
theorem base_mem_hyper : p.line i 0 ∈ S.hyper := S.base_mem

/-- Points of `H̄ⁱ` project along `param`. -/
theorem proj_param {z : (Fin (p.faceDim i) → ℝ) × (Fin (n - p.faceDim i) → ℝ)}
    (hz : z ∈ collar (p.faceDim i) (n - p.faceDim i) S.ε) (y : FloerSimplex n)
    (hy : y.val = S.param z) :
    S.proj y = FloerSimplex.faceInclusion (p.segmentFace i) ⟨z.1, hz.1⟩ := by
  unfold proj
  have hinv : S.invParam y.val = z := by rw [hy]; exact S.param_left_inv z hz
  have h1 : (S.invParam y.val).1 ∈ floerSimplex (p.faceDim i) := by rw [hinv]; exact hz.1
  rw [dif_pos h1]
  have h2 : (⟨(S.invParam y.val).1, h1⟩ : FloerSimplex (p.faceDim i)) = ⟨z.1, hz.1⟩ :=
    Subtype.ext (congrArg Prod.fst hinv)
  rw [h2]

/-- The base point lies on `H̄ⁱ` and projects to itself. -/
theorem base_mem_thick : p.line i 0 ∈ S.thick ∧ S.proj (p.line i 0) = p.line i 0 := by
  obtain ⟨x, hx⟩ := S.base_mem.1
  have hz : ((x.val, (0 : Fin (n - p.faceDim i) → ℝ)) :
      (Fin (p.faceDim i) → ℝ) × (Fin (n - p.faceDim i) → ℝ)) ∈
      collar (p.faceDim i) (n - p.faceDim i) S.ε :=
    ⟨x.property, fun a => ⟨le_rfl, S.ε_pos⟩⟩
  have hpar : S.param (x.val, 0) = (p.line i 0).val := by
    rw [S.param_face x, hx]
  refine ⟨⟨_, hz, x, rfl, ?_, hpar⟩, ?_⟩
  · rw [hx]; exact S.base_mem_hyper
  · rw [S.proj_param hz (p.line i 0) hpar.symm, ← hx]

end FloerSliceAt

/-- The base value `0 := ∏ ℓ₀ⁱ(0)` of the slice parameters `w`. -/
def FloerMorsePath.origin {n k : ℕ} (p : FloerMorsePath n k) : p.Nonconstant → FloerSimplex n :=
  fun i => p.line i.1 0

/-! ### The deformation datum for one stratum -/

/-- Pardon C.1.3 for the stratum `st`: `fit` says that the base path `(ℓ₀, γ)` lies in
`M^{≤st}`; `slice` gives, for every nonconstant segment, the transverse slice `Hⁱ`, its
thickening and projection. -/
structure FloerMorseDeformation {n k : ℕ} (Orbit : Fin (n + 1) → Type) (p : FloerMorsePath n k)
    (γ : ∀ i : Fin (k + 1), Orbit (p.vertex i)) (st : FloerStratum n Orbit) where
  fit : FloerStratumFit st p γ
  slice : ∀ i : p.Nonconstant, FloerSliceAt p i.1

namespace FloerMorseDeformation
variable {n k : ℕ} {Orbit : Fin (n + 1) → Type} {p : FloerMorsePath n k}
  {γ : ∀ i : Fin (k + 1), Orbit (p.vertex i)} {st : FloerStratum n Orbit}
  (D : FloerMorseDeformation Orbit p γ st)

/-- The break `q_{j+1}` (between the `j`-th and `(j+1)`-st segment, counted from `0`) is
dictated by `𝔰`: it is a product separator `0 < r < blocks` of `𝔰`. -/
def forcedBreak (j : Fin (k - 1)) : Prop :=
  ∃ r : Fin (st.blocks + 1), r ≠ 0 ∧ r ≠ Fin.last st.blocks ∧ (D.fit.cut r).val = j.val + 1

/-- The main parameters `(ℝ^{k-1}_{≥0})^{≤𝔰}`: nonnegative, and zero at forced breaks.
The remaining parameters are unrestricted. -/
def breakParams : Set (Fin (k - 1) → ℝ) :=
  {α | (∀ j, 0 ≤ α j) ∧ ∀ j, D.forcedBreak j → α j = 0}

/-- `(Hⁱ)^{≤𝔰}`: `Hⁱ ∩ Δ^{[i₀…i_m]} ∩ Δ^{[v_{i-1}…v_i]}`, with `[i₀…i_m]` the face of the
factor of `𝔰` containing the `i`-th segment. -/
def sliceWithin (i : p.Nonconstant) : Set (FloerSimplex n) :=
  {y | y ∈ (D.slice i).hyper ∧ ∃ r : Fin st.blocks,
    (D.fit.cut r.castSucc).val ≤ i.1.val ∧ i.1.val < (D.fit.cut r.succ).val ∧
      y ∈ st.blockSimplex r ∩ p.segmentSimplex i.1}

/-- The glued trajectory `ℓ_{α,w}`: a flow line of (10.1.2) on `(∐ ℝ)_α` with the
asymptotics of the base path, whose value at each origin `0_i` of a nonconstant segment
lies in `H̄ⁱ` and projects to `wᵢ`.  This is the defining property; existence and
uniqueness are not assumed (see `HasLocalTrajectories`). -/
def trajectory (α : Fin (k - 1) → ℝ) (w : p.Nonconstant → FloerSimplex n)
    (ℓ : Fin k → ℝ → FloerSimplex n) : Prop :=
  IsGluedFlow p α ℓ ∧ ∀ i : p.Nonconstant,
    ℓ i.1 0 ∈ (D.slice i).thick ∧ (D.slice i).proj (ℓ i.1 0) = w i

/-- Local existence and uniqueness of `ℓ_{α,w}` near `(0, base)` on the parameters of
the stratum.  Uniqueness is modulo the values outside the truncated axes. A statement to
be proved, not a hypothesis. -/
def HasLocalTrajectories : Prop :=
  ∃ U ∈ 𝓝 (((0 : Fin (k - 1) → ℝ), p.origin) : (Fin (k - 1) → ℝ) × (p.Nonconstant → FloerSimplex n)),
    ∀ q ∈ U, q.1 ∈ D.breakParams → (∀ i, q.2 i ∈ D.sliceWithin i) →
      (∃ ℓ, D.trajectory q.1 q.2 ℓ) ∧
      ∀ ℓ ℓ', D.trajectory q.1 q.2 ℓ → D.trajectory q.1 q.2 ℓ' →
        ∀ i, Set.EqOn (ℓ i) (ℓ' i) (gluedAxis q.1 i)

/-- Recovery: at `α = 0` the base path is the trajectory with `w` the base value. -/
theorem trajectory_base : D.trajectory 0 p.origin p.line := by
  have hax : ∀ i : Fin k, gluedAxis (0 : Fin (k - 1) → ℝ) i = Set.univ := by
    intro i
    ext s
    simp [gluedAxis]
  refine ⟨⟨fun j => ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_, ?_⟩, fun i => ?_⟩
  · intro i s _ c
    rw [hax i]
    exact (p.flow i s c).hasDerivWithinAt
  · intro j hj
    exact absurd hj (by simp)
  · intro i _
    exact p.leftLimit i
  · intro i _
    exact p.rightLimit i
  · exact ⟨(D.slice i).base_mem_thick.1, (D.slice i).base_mem_thick.2⟩

/-- The base parameters are admissible for every stratum. -/
theorem zero_mem_breakParams : (0 : Fin (k - 1) → ℝ) ∈ D.breakParams :=
  ⟨fun _ => le_rfl, fun _ _ => rfl⟩

/-- The base value lies in the restricted slice parameters of every stratum fitting `ℓ₀`. -/
theorem origin_mem_sliceWithin (i : p.Nonconstant) : p.origin i ∈ D.sliceWithin i := by
  obtain ⟨r, h1, h2⟩ := D.fit.exists_block i.1
  exact ⟨(D.slice i).base_mem_hyper, r, h1, h2, D.fit.inside r i.1 h1 h2 0,
    (D.slice i).base_mem.1⟩

/-- Without a product separator, no break is forced. -/
theorem not_forcedBreak_of_blocks_eq_one (h : st.blocks = 1) (j : Fin (k - 1)) :
    ¬ D.forcedBreak j := by
  rintro ⟨r, h0, hl, -⟩
  have h1 : r.val ≠ 0 := fun e => h0 (Fin.ext e)
  have h2 : r.val ≠ st.blocks := fun e => hl (Fin.ext (by simpa using e))
  have := r.isLt
  omega

end FloerMorseDeformation

end ImplicitAtlas.Full.AN
end
