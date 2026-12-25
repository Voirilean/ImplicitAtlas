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

namespace ImplicitAtlas.Full.XP.PureComparisonParts

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}

noncomputable def virtualKDiagram (A : Atlas X ι d) : KDiagram X ι where
  diag := virtualDiagram A
  res := virtualRes A
  res_id K := HomDiagramMap.ext' fun I J _ => (partialVirtual A I J).res_id K
  res_comp K L M h g := HomDiagramMap.ext' fun I J _ => (partialVirtual A I J).res_comp K L M h g

theorem virtual_total (A : Atlas X ι d) : (virtualKDiagram A).total = virtualCochains A := rfl

theorem virtual_vertex (A : Atlas X ι d) (I J : Finset ι) (h : I ≤ J) :
    (virtualKDiagram A).vertex I J h = partialVirtual A I J := rfl

end ImplicitAtlas.Full.XP.PureComparisonParts

namespace ImplicitAtlas.Full.XP.PureComparisonParts

theorem barColumnMap_cast {S : Type} [PartialOrder S] [Fintype S] {F G : HomDiagram S}
    (φ : HomDiagramMap F G) (p : ℕ) {a b : ℤ} (e : a = b) (y : BarColumn F p a) :
    barColumnMap φ p b (cast (congrArg (BarColumn F p) e) y) =
      cast (congrArg (BarColumn G p) e) (barColumnMap φ p a y) := by
  subst e
  rfl

theorem assemble (hA : AbstractStatement) (hG : GluingStatement)
    (hP : PartialPurityStatement) (hC : ChartStatement) :
    PhaseOne.PureComparisonTheorem := by
  intro X _ _ _
  refine ⟨fun F hF => hA F hF, ?_⟩
  intro ι _ _ d A
  obtain ⟨hopen, hcover, hconv, hunion, hpure, hoff, htrans⟩ := hP A
  have hglue := hG (virtualKDiagram A) (PhaseOne.regularFoot A) hopen hconv hunion
    (fun I J h => hpure I J h) (fun x I J h hx => hoff x I J h hx)
    (fun x a b c d h i l r hab hcd => htrans x a b c d l i r hab hcd)
  have hV : (virtualCochains A).isPure := hglue.1
  have hj := hglue.2
  refine ⟨hV, ?_, ?_, hA _ hV⟩
  · intro x
    obtain ⟨I, hx⟩ := hcover x
    obtain ⟨U, hU, hxU, hUV, e, he⟩ := (hC A I).2 x hx
    let σ : BarFlag (Finset ι) 0 :=
      OrderEmbedding.ofStrictMono (fun _ => I) (fun a b h => by
        have := a.isLt
        have := b.isLt
        have := Fin.lt_def.mp h
        omega)
    have hσ : σ 0 = I := rfl
    have key : ∀ K : KSet X, K.val ⊆ U →
        ∃ j : (partialVirtual A I I).obj K ⟶ (virtualCochains A).obj K,
          (∀ (q : ℤ) (x : ((partialVirtual A I I).obj K).X q),
            j.f q x = barTotalIn (virtualDiagram A K) 0 q
              (cast (congrArg (BarColumn (virtualDiagram A K) 0)
                (show q = q + ((0 : ℕ) : ℤ) by simp))
                (barIn (virtualDiagram A K) 0 q σ x))) ∧
          Function.Bijective (HomologicalComplex.homologyMap j 0) := by
      intro K hK
      obtain ⟨j, hf, hb⟩ := hj σ K
      exact ⟨j, hf, hb (hK.trans hUV)⟩
    choose j hf hb using key
    have nat : ∀ (K L : KSet X) (h : L.val ⊆ K.val) (g : K.val ⊆ U),
        (partialVirtual A I I).res K L h ≫ j L (h.trans g) =
          j K g ≫ (virtualCochains A).res K L h := by
      intro K L h g
      refine HomologicalComplex.hom_ext _ _ fun q => ?_
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro y
      show (j L (h.trans g)).f q (((partialVirtual A I I).res K L h).f q y) =
        ((virtualCochains A).res K L h).f q ((j K g).f q y)
      rw [hf, hf]
      change _ = barGradedMap (virtualRes A K L h) q _
      rw [barGradedMap_in, barColumnMap_cast _ _ (show q = q + ((0 : ℕ) : ℤ) by simp),
        barColumnMap_in]
      rfl
    let iso : ∀ (K : KSet X) (g : K.val ⊆ U),
        ((partialVirtual A I I).obj K).homology 0 ≃ₗ[ℚ]
          ((virtualCochains A).obj K).homology 0 := fun K g =>
      LinearEquiv.ofBijective (HomologicalComplex.homologyMap (j K g) 0).hom (hb K g)
    refine ⟨U, hU, hxU, fun K g => (iso K g).symm.trans (e K g), ?_⟩
    intro K L h g z y
    obtain ⟨w, rfl⟩ := (iso K g).surjective z
    have hw : HomologicalComplex.homologyMap ((virtualCochains A).res K L h) 0 (iso K g w) =
        iso L (h.trans g) (HomologicalComplex.homologyMap ((partialVirtual A I I).res K L h) 0 w) := by
      show HomologicalComplex.homologyMap ((virtualCochains A).res K L h) 0
          (HomologicalComplex.homologyMap (j K g) 0 w) =
        HomologicalComplex.homologyMap (j L (h.trans g)) 0
          (HomologicalComplex.homologyMap ((partialVirtual A I I).res K L h) 0 w)
      rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply,
        ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp, nat]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    rw [hw, LinearEquiv.symm_apply_apply]
    exact he K L h g w y
  · intro σ K
    refine ⟨(hC A (σ 0)).1 K, ?_⟩
    obtain ⟨j, hf, hb⟩ := hj σ K
    exact ⟨j, hf, hb⟩

end ImplicitAtlas.Full.XP.PureComparisonParts
