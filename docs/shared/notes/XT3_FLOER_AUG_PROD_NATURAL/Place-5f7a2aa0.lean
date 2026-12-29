import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Natural.Flag
open CategoryTheory
open scoped TensorProduct DirectSum Classical
noncomputable section
namespace ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.VA
open ImplicitAtlas.Full.VA.ExteriorDual ImplicitAtlas.Full.FA.CycleProduct
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence Enlarge FaceObs

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 1000000
variable (R : Type) [CommRing R]
variable {R}
variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)]
  (data : AugmentationData A R) {T X Y : FlowTriple P} (d : ProdDatum T X Y)

section
variable {U : Type} [TopologicalSpace U] [CompactSpace U] [T2Space U]
  {α : Type} [DecidableEq α] [Fintype α] {k : ℤ}
  (B : GA.Atlas U α k) (hb : GA.UnitsAt B.lab R)
  {p : ℕ} (σ : HA.BarFlag (Finset α) p) {I J : Finset α}
  (hi : σ 0 = I) (hj : σ (Fin.last p) = J) (n : ℤ)

def place (σ : HA.BarFlag (Finset α) p) {I J : Finset α}
    (hi : σ 0 = I) (hj : σ (Fin.last p) = J) (n : ℤ) (x : (partialCx R B I J).X (n+p)) : ((virtualRel B R hb).obj (fullSupport U)).X n := by
  subst I J
  exact HA.flagSumIn (relDiagram B R hb (fullSupport U)) p n (HA.flagIn _ _ _ σ x)

theorem place_smul (s : R) (x : (partialCx R B I J).X (n+p)) :
    s • place B hb σ hi hj n x = place B hb σ hi hj n (s • x) := by
  subst I J
  unfold place
  simp only [map_smul]

theorem place_congr (τ : HA.BarFlag (Finset α) p) {K L : Finset α} (hk : τ 0 = K)
    (hl : τ (Fin.last p) = L) (eq : σ = τ)
    (x : (partialCx R B I J).X (n+p)) (y : (partialCx R B K L).X (n+p)) (hxy : HEq x y) :
    place B hb σ hi hj n x = place B hb τ hk hl n y := by
  subst I J K L τ
  rw [eq_of_heq hxy]

theorem place_degree (n' : ℤ) (e : n=n') (x : (partialCx R B I J).X (n+p)) :
    (((virtualRel B R hb).obj (fullSupport U)).XIsoOfEq e).hom.hom (place B hb σ hi hj n x) =
      place B hb σ hi hj n' (HA.castX (partialCx R B I J) (by omega) x) := by
  subst n'
  rfl
end

theorem rel_place (t : FlowTriple P) {a b c e : D.X.Strata t}
    (h : a ≤ b) (i : c ≤ e) (l : a ≤ c) (r : e ≤ b) {p : ℕ}
    (σ : HA.BarFlag (Finset (cornerIndex D A.index t b)) p)
    {I J : Finset (cornerIndex D A.index t b)} (hi : σ 0 = I) (hj : σ (Fin.last p) = J)
    (hij : I ⊆ J) (n : ℤ) (x : (partialCx R (closedA data t h) I J).X (n-a.codim+p)) :
    ((relMap data t h i l r).f n).hom
      (place (closedA data t h) (data.units t b) σ hi hj (n-a.codim) x) =
    place (closedA data t i) (data.units t e) (enlFlag (restrMap data t (l.trans i) r) σ)
      (congrArg (down data t (l.trans i) r) hi) (congrArg (down data t (l.trans i) r) hj)
      (n-c.codim) (step data t i l r I J hij _ _ (by omega) x) := by
  subst I J
  exact rel_on_flag data t h i l r σ n x
end ImplicitAtlas.Full.FA.AugmentedCoherence.ProdNatural
end
