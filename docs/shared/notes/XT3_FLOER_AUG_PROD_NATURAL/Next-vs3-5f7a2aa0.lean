import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.VertexChains
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)
variable (pin : ProductInput data d) {a b c e : D.X.Strata X} {a' b' c' e' : D.X.Strata Y}
  (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b)
  (h' : a' ≤ b') (i' : c' ≤ e') (l' : a' ≤ c') (r' : e' ≤ b')
  {I J : Finset (cornerIndex D A.index X b)} {K L : Finset (cornerIndex D A.index Y b')}
  (e₁ : I ⊆ J) (e₂ : K ⊆ L)

theorem vertex_square (m k : ℤ) (p q : ℕ)
    (n n' : ℤ) (en : m-a.codim+p+(k-a'.codim+q)=n) (en' : m-c.codim+p+(k-c'.codim+q)=n')
    (et : n'=n+(((prodStratum D.X d a a').codim:ℤ)-(prodStratum D.X d c c').codim))
    (x : (partialCx R (closedA data X h) I J).X (m-a.codim+p))
    (y : (partialCx R (closedA data Y h') K L).X (k-a'.codim+q)) :
    HEq (coeff R X.vdim c.codim c'.codim m k q •
      vertex data d pin i i' (down_mono data X (l.trans i) r e₁)
        (down_mono data Y (l'.trans i') r' e₂) _ _ n' en'
        (step data X i l r I J e₁ (m-a.codim+p) (m-c.codim+p) (by omega) x)
        (step data Y i' l' r' K L e₂ (k-a'.codim+q) (k-c'.codim+q) (by omega) y))
      (coeff R X.vdim a.codim a'.codim m k q •
        step data T (prodStratum_mono D.X d i i') (prodStratum_mono D.X d l l')
          (prodStratum_mono D.X d r r') _ _ (joint_mono data d pin h h' e₁ e₂) n n' et
          (vertex data d pin h h' e₁ e₂ _ _ n en x y)) := by
  let s := prodStratum_mono D.X d i i'
  have hI := joint_comm data d pin h h' i l r i' l' r' I K
  have hJ := joint_comm data d pin h h' i l r i' l' r' J L
  by_cases hx : (A.atlas X b).baseStrata.dim ⟨a,h⟩ + (rank (A.atlas X b).atlas.lab:ℤ) < m-a.codim+p
  · rw [pcv_zero R (closedA data X h) I J _ hx x,step_zero]
    simp only [vertex,pp_zero_left,enlMap_zero,step_zero,smul_zero]
    exact heq_zero R (closedA data T s) _ _ hI hJ n'
  by_cases hy : (A.atlas Y b').baseStrata.dim ⟨a',h'⟩ + (rank (A.atlas Y b').atlas.lab:ℤ) < k-a'.codim+q
  · rw [pcv_zero R (closedA data Y h') K L _ hy y,step_zero]
    simp only [vertex,pp_zero_right,enlMap_zero,step_zero,smul_zero]
    exact heq_zero R (closedA data T s) _ _ hI hJ n'
  obtain ⟨P₁,hp⟩ : ∃ P₁ : ℕ, (A.atlas X b).baseStrata.dim ⟨a,h⟩ +
      (rank (A.atlas X b).atlas.lab:ℤ)-P₁=m-a.codim+p :=
    ⟨((A.atlas X b).baseStrata.dim ⟨a,h⟩ + (rank (A.atlas X b).atlas.lab:ℤ)-(m-a.codim+p)).toNat,
      by omega⟩
  obtain ⟨P₂,hq⟩ : ∃ P₂ : ℕ, (A.atlas Y b').baseStrata.dim ⟨a',h'⟩ +
      (rank (A.atlas Y b').atlas.lab:ℤ)-P₂=k-a'.codim+q :=
    ⟨((A.atlas Y b').baseStrata.dim ⟨a',h'⟩ + (rank (A.atlas Y b').atlas.lab:ℤ)-(k-a'.codim+q)).toNat,
      by omega⟩
  exact vertex_square_chains data d pin h i l r h' i' l' r' e₁ e₂ m k p q n n' en en' et P₁ P₂ hp hq x y
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
