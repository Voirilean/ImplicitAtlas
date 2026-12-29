import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.VertexEval
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)

theorem dim_at (A : CornerAtlas D) (t : FlowTriple P) {a b : D.X.Strata t} (h : a ≤ b) :
    (A.atlas t b).baseStrata.dim ⟨a,h⟩ = t.vdim - (a.codim : ℤ) := by
  rw [A.baseStrata_eq]
  exact D.stratification_dim t a

theorem dim_product (A : CornerAtlas D) {a b : D.X.Strata X} {a' b' : D.X.Strata Y}
    (h : a ≤ b) (h' : a' ≤ b') :
    (A.atlas T (prodStratum D.X d b b')).baseStrata.dim
        ⟨prodStratum D.X d a a', prodStratum_mono D.X d h h'⟩ =
      (A.atlas X b).baseStrata.dim ⟨a,h⟩ + (A.atlas Y b').baseStrata.dim ⟨a',h'⟩ := by
  rw [dim_at,dim_at,dim_at,vdim_prod d,codim_prodStratum]
  push_cast
  ring

theorem sign_flow (R : Type) [CommRing R] {a b c e : D.X.Strata X} {a' b' c' e' : D.X.Strata Y}
    (h : a ≤ b) (i : c ≤ e) (r : e ≤ b) (h' : a' ≤ b') (i' : c' ≤ e')
    (m k : ℤ) (q z : ℕ)
    (hr : rank (A.atlas X b).atlas.lab + added (A.atlas X e).atlas.lab (restrIdx A.index r) =
      rank (A.atlas X e).atlas.lab)
    (hz : (A.atlas Y b').baseStrata.dim ⟨a',h'⟩ + (rank (A.atlas Y b').atlas.lab:ℤ) - z =
      k-a'.codim+q) :
    coeff R X.vdim c.codim c'.codim m k q *
      HA.shiftSign R (((A.atlas X e).baseStrata.dim ⟨c,i⟩ + (rank (A.atlas X e).atlas.lab:ℤ)) *
        (k-c'.codim+q)+(rank (A.atlas X e).atlas.lab:ℤ)*(A.atlas Y e').baseStrata.dim ⟨c',i'⟩) *
      (-1 : R) ^ (z*added (A.atlas X e).atlas.lab (restrIdx A.index r)+
        rank (A.atlas Y b').atlas.lab*added (A.atlas X e).atlas.lab (restrIdx A.index r)) =
    coeff R X.vdim a.codim a'.codim m k q *
      HA.shiftSign R (((A.atlas X b).baseStrata.dim ⟨a,h⟩ + (rank (A.atlas X b).atlas.lab:ℤ)) *
        (k-a'.codim+q)+(rank (A.atlas X b).atlas.lab:ℤ)*(A.atlas Y b').baseStrata.dim ⟨a',h'⟩) := by
  rw [dim_at] at hz
  simp only [dim_at]
  exact full_sign R _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr hz
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
