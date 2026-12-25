import ImplicitAtlas.Specs.PhaseOne
import ImplicitAtlas.Specs.VirtualDiagram
import ImplicitAtlas.Specs.VirtualCochains
import ImplicitAtlas.Specs.PartialVirtual

/-!
# The parts of `PhaseOne.PureComparisonTheorem`

Pardon, arXiv:1309.2370, Proposition A.5.4, Lemmas A.8.1–A.8.2 and Lemmas 4.3.1–4.3.2,
for atlases without boundary and with trivial covering groups.
-/

open CategoryTheory CategoryTheory.Limits
noncomputable section
namespace ImplicitAtlas.Full.XP.PureComparisonParts

/-! ## A homotopy diagram of K-presheaves over the finite subsets of an index set -/

/-- A homotopy diagram (Def. A.7.1) over `Finset ι`, functorial in the compact set. -/
structure KDiagram (X : Type) [TopologicalSpace X] (ι : Type) [DecidableEq ι] [Fintype ι] where
  diag : KSet X → HomDiagram (Finset ι)
  res : ∀ (K L : KSet X), L.1 ⊆ K.1 → HomDiagramMap (diag K) (diag L)
  res_id : ∀ K, res K K (Set.Subset.refl _) = HomDiagramMap.id _
  res_comp : ∀ (K L M : KSet X) (h : L.1 ⊆ K.1) (g : M.1 ⊆ L.1),
    (res K L h).comp (res L M g) = res K M (g.trans h)

namespace KDiagram

variable {X : Type} [TopologicalSpace X] {ι : Type} [DecidableEq ι] [Fintype ι]
  (D : KDiagram X ι)

/-- The K-presheaf sitting at the interval `[I, J]`. -/
def vertex (I J : Finset ι) (h : I ≤ J) : KPresheaf X where
  obj K := (D.diag K).obj I J h
  res K L l := (D.res K L l).app I J h
  res_id K := by
    dsimp only
    rw [D.res_id]
    rfl
  res_comp K L M l g := by
    dsimp only
    rw [← D.res_comp K L M l g]
    rfl

/-- The homotopy colimit (Def. A.7.2), objectwise. -/
def total : KPresheaf X where
  obj K := barTotal (D.diag K)
  res K L h := barTotalMap (D.res K L h)
  res_id K := by
    dsimp only
    rw [D.res_id]
    exact barTotalMap_id _
  res_comp K L M h g := by
    dsimp only
    rw [← barTotalMap_comp, D.res_comp]

end KDiagram

/-! ## Proposition A.5.4 -/

/-- Proposition A.5.4 for a single pure complex of K-presheaves (the first conjunct of
`PhaseOne.PureComparisonTheorem`). -/
def AbstractStatement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : KPresheaf X), F.isPure → PhaseOne.Comparison F

/-! ## Lemmas A.8.1 and A.8.2 -/

/-- Lemmas A.8.1–A.8.2. A diagram of pure homotopy K-sheaves whose degree zero stalks are
supported on a gluing cover, with all structure maps bijective where both ends are supported,
has a pure homotopy colimit; the inclusion of the vertex `[I, I]` is an isomorphism on `H⁰`
over compact subsets of `U I`. -/
def GluingStatement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] (D : KDiagram X ι) (U : Finset ι → Set X),
    (∀ I, IsOpen (U I)) →
    (∀ I J K : Finset ι, I ⊆ J → J ⊆ K → U I ∩ U K ⊆ U J) →
    (∀ I J : Finset ι, U I ∩ U J ⊆ U (I ∪ J)) →
    (∀ (I J : Finset ι) (h : I ≤ J), (D.vertex I J h).isPure) →
    (∀ (x : X) (I J : Finset ι) (h : I ≤ J), x ∉ U I ∩ U J →
      (D.vertex I J h).vanishes ⟨{x}, isCompact_singleton⟩ 0) →
    (∀ (x : X) (a b c d : Finset ι) (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b),
      x ∈ U a ∩ U b → x ∈ U c ∩ U d →
      Function.Bijective (HomologicalComplex.homologyMap
        ((D.diag ⟨{x}, isCompact_singleton⟩).map h i l r) 0)) →
    D.total.isPure ∧
      ∀ (σ : BarFlag (Finset ι) 0) (K : KSet X),
        ∃ j : barTerm (D.diag K) σ ⟶ D.total.obj K,
          (∀ (q : ℤ) (x : (barTerm (D.diag K) σ).X q),
            j.f q x = barTotalIn (D.diag K) 0 q
              (cast (congrArg (BarColumn (D.diag K) 0)
                (show q = q + ((0 : ℕ) : ℤ) by simp))
                (barIn (D.diag K) 0 q σ x))) ∧
          (K.val ⊆ U (σ 0) → Function.Bijective (HomologicalComplex.homologyMap j 0))

/-! ## Lemmas 4.3.1 and 4.3.2 -/

/-- Lemma 4.3.1, first assertion: the partial virtual cochains are homotopy K-sheaves. -/
def PartialSheafStatement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d) (I J : Finset ι),
    I ⊆ J → (partialVirtual A I J).isHomotopyKSheaf

/-- Lemma 4.3.1 and the hypotheses of Proposition 4.3.3: the regular footprints form a gluing
cover, the partial virtual cochains are pure, their degree zero stalks vanish outside
`V_I ∩ V_J`, and the structure maps are bijective on the stalks where both ends are
supported. -/
def PartialPurityStatement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d),
    (∀ I, IsOpen (PhaseOne.regularFoot A I)) ∧
    (∀ x : X, ∃ I, x ∈ PhaseOne.regularFoot A I) ∧
    (∀ I J K : Finset ι, I ⊆ J → J ⊆ K →
      PhaseOne.regularFoot A I ∩ PhaseOne.regularFoot A K ⊆ PhaseOne.regularFoot A J) ∧
    (∀ I J : Finset ι,
      PhaseOne.regularFoot A I ∩ PhaseOne.regularFoot A J ⊆ PhaseOne.regularFoot A (I ∪ J)) ∧
    (∀ (I J : Finset ι), I ⊆ J → (partialVirtual A I J).isPure) ∧
    (∀ (x : X) (I J : Finset ι), I ⊆ J →
      x ∉ PhaseOne.regularFoot A I ∩ PhaseOne.regularFoot A J →
      (partialVirtual A I J).vanishes ⟨{x}, isCompact_singleton⟩ 0) ∧
    (∀ (x : X) (a b c d' : Finset ι) (l : a ⊆ c) (i : c ⊆ d') (r : d' ⊆ b),
      x ∈ PhaseOne.regularFoot A a ∩ PhaseOne.regularFoot A b →
      x ∈ PhaseOne.regularFoot A c ∩ PhaseOne.regularFoot A d' →
      Function.Bijective (HomologicalComplex.homologyMap
        (partialTransition A l i r ⟨{x}, isCompact_singleton⟩) 0))

/-- The orientation line of `F` over the open set `V` (the local form of
`PhaseOne.OrientationLine`). -/
def OrientationLineOn {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : KPresheaf X) (V : Set X) : Prop :=
  ∀ x ∈ V, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧
    ∃ e : ∀ (K : KSet X), K.val ⊆ U →
          (F.obj K).homology 0 ≃ₗ[ℚ] LocallyConstant ↥K.val ℚ,
      ∀ (K L : KSet X) (h : L.val ⊆ K.val) (g : K.val ⊆ U)
        (z : (F.obj K).homology 0) (y : ↥L.val),
        e L (h.trans g) (HomologicalComplex.homologyMap (F.res K L h) 0 z) y =
          e K g z ⟨y.val, h y.property⟩

/-- Lemma 4.3.2: the slice inclusion is a quasi-isomorphism over every compact set, and
`H⁰` of the diagonal term is a locally constant rational line over `V_I`. -/
def ChartStatement : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d) (I : Finset ι),
    (∀ (K : KSet X) (q : ℤ),
      Function.Bijective (HomologicalComplex.homologyMap (PhaseOne.sliceMap A I K) q)) ∧
    OrientationLineOn (partialVirtual A I I) (PhaseOne.regularFoot A I)

end ImplicitAtlas.Full.XP.PureComparisonParts
end
