import Mathlib
import ImplicitAtlas.Specs.Full.GW.TameGeometry
import ImplicitAtlas.Specs.Full.FA.FlowIndex
import ImplicitAtlas.Specs.Full.AN.Floer.MorseSimplex
import ImplicitAtlas.Specs.Full.HF.CappedOrbits

/-!
Pardon, Definition 10.1.3 (p. 101) and (10.1.1): the simplicial families H•(M), J•(M) and
JH•(M) = J•(M) × H•(M) of Hamiltonians and of ω-tame almost complex structures parametrized
by the ordered simplex, with faces and degeneracies acting by precomposition.
The ordered simplex is `ImplicitAtlas.Full.AN.floerSimplex` (Definition 10.1.4), the
Hamiltonians are `Hamiltonian` (HF01) and the tame structures are `GW.TameJ`.
Every conclusion (closure under the structure maps, the affine laws, and the contractible
Kan extension property) is stated as a `Prop`; it is never a hypothesis of a definition.
-/

noncomputable section
open scoped Manifold ContDiff
namespace ImplicitAtlas.Full.HF

/-! ### The ordered simplex and its affine structure maps -/

section Simplex

variable {n m k : ℕ}

/-- Extended coordinates x̂₀ = 0, x̂_{j+1} = x_j, x̂_{n+1} = 1 of (10.1.1). -/
def simplexExt (x : Fin n → ℝ) : Fin (n + 2) → ℝ :=
  fun e => if h : e.val = 0 then 0
    else if h' : e.val = n + 1 then 1
    else x ⟨e.val - 1, by have := e.isLt; omega⟩

/-- Barycentric coordinate λ_r = x̂_{n+1−r} − x̂_{n−r}; it vanishes on the face opposite r. -/
def simplexBary (x : Fin n → ℝ) (r : Fin (n + 1)) : ℝ :=
  simplexExt x ⟨n + 1 - r.val, by omega⟩ - simplexExt x ⟨n - r.val, by omega⟩

/-- The affine map of the parameter space Δ^m → Δ^n sending the vertex r to the vertex f r
(faces and degeneracies); x ↦ Σ_r λ_r(x) vertex (f r), defined on all of ℝ^m. -/
def simplexMap (f : Fin (m + 1) → Fin (n + 1)) (x : Fin m → ℝ) : Fin n → ℝ :=
  fun j => ∑ r : Fin (m + 1), if n ≤ j.val + (f r).val then simplexBary x r else 0

/-- The vertex `i` as a parameter. -/
def vertexPt (i : Fin (n + 1)) : Fin n → ℝ := (AN.FloerSimplex.vertex i : Fin n → ℝ)

/-- Faces and degeneracies act on a family by precomposition with the affine simplex map. -/
def pullback {α : Type} (f : Fin (m + 1) → Fin (n + 1)) (F : (Fin n → ℝ) → α) : (Fin m → ℝ) → α :=
  fun x => F (simplexMap f x)

/-- Obligations on the affine simplex maps: the identity on ℝ^m, functorial, vertices to
vertices, the ordered simplex preserved, and the AN face maps on the simplex. -/
def SimplexMapLaws : Prop :=
  (∀ x : Fin m → ℝ, simplexMap (id : Fin (m + 1) → Fin (m + 1)) x = x) ∧
  (∀ (g : Fin (n + 1) → Fin (k + 1)) (f : Fin (m + 1) → Fin (n + 1)) (x : Fin m → ℝ),
      simplexMap g (simplexMap f x) = simplexMap (g ∘ f) x) ∧
  (∀ (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)),
      simplexMap f (vertexPt i) = vertexPt (f i)) ∧
  (∀ (f : Fin (m + 1) → Fin (n + 1)) (x : Fin m → ℝ),
      x ∈ AN.floerSimplex m → simplexMap f x ∈ AN.floerSimplex n) ∧
  (∀ (e : AN.FloerSimplex.Face m n) (x : AN.FloerSimplex m),
      simplexMap e x.val = (AN.FloerSimplex.faceMap e x : Fin n → ℝ))

end Simplex

/-! ### The families H•(M), J•(M), JH•(M) -/

section Families

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X}

/-- H_n(M): Hamiltonians depending on the parameter of the ordered simplex (10.1.3);
the value off the simplex is immaterial. -/
def HFamily (M : GW.ClosedSymplectic E X) (n : ℕ) : Type := (Fin n → ℝ) → Hamiltonian M

/-- J_n(M): ω-tame almost complex structures depending on the parameter (10.1.3). -/
def JFamily (M : GW.ClosedSymplectic E X) (n : ℕ) : Type := (Fin n → ℝ) → GW.TameJ M

/-- Smooth jointly in the parameter, the point and the loop time. -/
def HFamilySmooth (H : HFamily M n) : Prop :=
  ContMDiff (𝓘(ℝ, Fin n → ℝ).prod (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
    (fun q : (Fin n → ℝ) × X × ℝ => (H q.1).value q.2.1 (q.2.2 : AN.FloerTime))

/-- Smooth jointly in the parameter and the tangent vector. -/
def JFamilySmooth (J : JFamily M n) : Prop :=
  letI := M.symp.manifold
  ContMDiff ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, E).tangent ∞
    (fun q : (Fin n → ℝ) × TangentBundle 𝓘(ℝ, E) X =>
      (⟨q.2.1, (J q.1).ac.endo q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X))

/-- Constant near each vertex: on the ordered simplex the family is constant on a ball
around every vertex (10.1.3). -/
def ConstantNearVertices {n : ℕ} {α : Type} (F : (Fin n → ℝ) → α) : Prop :=
  ∀ i : Fin (n + 1), ∃ ε > 0, ∀ x ∈ AN.floerSimplex n, ∀ y ∈ AN.floerSimplex n,
    ‖x - vertexPt i‖ < ε → ‖y - vertexPt i‖ < ε → F x = F y

/-- The vertices are regular Hamiltonians (10.1.3). -/
def RegularAtVertices (M : GW.ClosedSymplectic E X) (H : HFamily M n) : Prop :=
  ∀ i : Fin (n + 1), ∀ F : Flow (H (vertexPt i)), Regular F

/-- The vertices are ω-compatible (10.1.3). -/
def CompatibleAtVertices (M : GW.ClosedSymplectic E X) (J : JFamily M n) : Prop :=
  ∀ i : Fin (n + 1), M.symp.IsCompatibleWith (J (vertexPt i)).ac

/-- The cells of H•(M): smooth, constant near the vertices, regular at the vertices. -/
def IsHFamily (M : GW.ClosedSymplectic E X) (H : HFamily M n) : Prop :=
  HFamilySmooth H ∧ ConstantNearVertices H ∧ RegularAtVertices M H

/-- The cells of J•(M): smooth, constant near the vertices, ω-compatible at the vertices. -/
def IsJFamily (M : GW.ClosedSymplectic E X) (J : JFamily M n) : Prop :=
  JFamilySmooth J ∧ ConstantNearVertices J ∧ CompatibleAtVertices M J

/-- The cells of H•(M) in degree n. -/
def HCell (M : GW.ClosedSymplectic E X) (n : ℕ) : Type := {H : HFamily M n // IsHFamily M H}

/-- The cells of J•(M) in degree n. -/
def JCell (M : GW.ClosedSymplectic E X) (n : ℕ) : Type := {J : JFamily M n // IsJFamily M J}

/-- JH•(M) = J•(M) × H•(M). -/
def JHCell (M : GW.ClosedSymplectic E X) (n : ℕ) : Type := JCell M n × HCell M n

/-- Obligation: faces and degeneracies preserve the cells. -/
def FamiliesClosed (M : GW.ClosedSymplectic E X) : Prop :=
  (∀ {n m : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (hf : Monotone f) (H : HFamily M n),
      IsHFamily M H → IsHFamily M (pullback f H)) ∧
  (∀ {n m : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (hf : Monotone f) (J : JFamily M n),
      IsJFamily M J → IsJFamily M (pullback f J))

end Families

/-! ### Spheres and contractible Kan complexes -/

section Kan

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {M : GW.ClosedSymplectic E X}

/-- The coface map Δ^{N} → Δ^{N+1} skipping the vertex i. -/
def skip {N : ℕ} (i : Fin (N + 1)) : Fin N → Fin (N + 1) :=
  fun j => if j.val < i.val then j.castSucc else j.succ

theorem skip_strictMono {N : ℕ} (i : Fin (N + 1)) : StrictMono (skip (N := N) i) := by
  intro a b h
  have ha := a.isLt
  have hb := b.isLt
  have h' : a.val < b.val := h
  show (skip i a).val < (skip i b).val
  simp only [skip]
  split_ifs
  · show a.val < b.val; exact h'
  · show a.val < b.val + 1; omega
  · show a.val + 1 < b.val; omega
  · show a.val + 1 < b.val + 1; omega

/-- Spheres: the boundary ∂Δ^{n+2} as a compatible family of (n+1)-faces. -/
structure Sphere (Z : FA.SemiBase) (n : ℕ) where
  face : Fin (n + 3) → Z.cell (n + 1)
  compat : ∀ (i j : Fin (n + 3)) (h : i < j),
    Z.face (face i) (skip (N := n + 1) (j.pred (Fin.ne_zero_of_lt h)))
        (skip_strictMono (N := n + 1) (j.pred (Fin.ne_zero_of_lt h))) =
      Z.face (face j) (skip (N := n + 1) (i.castPred (Fin.ne_last_of_lt h)))
        (skip_strictMono (N := n + 1) (i.castPred (Fin.ne_last_of_lt h)))

/-- A semisimplicial set is a contractible Kan complex when there is a point, an edge
joins any two points, and every sphere ∂Δⁿ → Z• (n ≥ 0) has a filler. -/
def ContractibleKan (Z : FA.SemiBase) : Prop :=
  Nonempty (Z.cell 0) ∧
    (∀ σ₀ σ₁ : Z.cell 0, ∃ τ : Z.cell 1,
      Z.face τ (skip (0 : Fin 2)) (skip_strictMono (0 : Fin 2)) = σ₀ ∧
        Z.face τ (skip (1 : Fin 2)) (skip_strictMono (1 : Fin 2)) = σ₁) ∧
    ∀ n : ℕ, ∀ s : Sphere Z n, ∃ τ : Z.cell (n + 2),
      ∀ i : Fin (n + 3), Z.face τ (skip (N := n + 2) i) (skip_strictMono (N := n + 2) i) = s.face i

/-- The simplicial base `S` consists of the cells `C` with structure maps the
precompositions `act`, read through the underlying families `val`. -/
def BulletStructure (S : FA.SimpBase) (C F : ℕ → Type)
    (val : ∀ {n : ℕ}, C n → F n) (act : ∀ {n m : ℕ}, (Fin (n + 1) → Fin (m + 1)) → F m → F n) :
    Prop :=
  ∃ hcell : ∀ n, S.cell n = C n,
    ∀ {n m : ℕ} (c : C m) (f : Fin (n + 1) → Fin (m + 1)) (hf : Monotone f),
      val (cast (hcell n) (S.map (cast (hcell m).symm c) f hf)) = act f (val c)

/-- Definition 10.1.3: H•(M), J•(M) and JH•(M) are contractible Kan complexes. -/
def FamiliesAreContractibleKan (M : GW.ClosedSymplectic E X) : Prop :=
  (∃ S : FA.SimpBase, BulletStructure S (HCell M) (HFamily M) Subtype.val pullback ∧
      ContractibleKan S.toSemiBase) ∧
  (∃ S : FA.SimpBase, BulletStructure S (JCell M) (JFamily M) Subtype.val pullback ∧
      ContractibleKan S.toSemiBase) ∧
  (∃ S : FA.SimpBase, BulletStructure S (JHCell M) (fun n => JFamily M n × HFamily M n)
      (fun p => (p.1.val, p.2.val)) (fun {n m} f p => (pullback f p.1, pullback f p.2)) ∧
      ContractibleKan S.toSemiBase)

end Kan

end ImplicitAtlas.Full.HF
end
