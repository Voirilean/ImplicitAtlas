import ImplicitAtlas.Impl.Full.FA.SystemLift.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Main

noncomputable section
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 4000

namespace ImplicitAtlas.Full.FA.ResolutionExistence
open ResolutionPullback SystemLift
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0,0} Z} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z P H} (A : EquivariantCornerAtlas E)

open CategoryTheory MonoidalCategory FreeResolution Resolution
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels

variable {R : Type} [CommRing R] {W M : FModule (SuperComplex R) P}

private theorem sum_map {I U V : Type} [AddCommGroup U] [AddCommGroup V]
    [Module R U] [Module R V] (p : I →₀ U) (f : U →ₗ[R] V) :
    f (p.sum fun _ x => x) = (p.mapRange f (map_zero f)).sum fun _ x => x := by
  unfold Finsupp.sum
  rw [map_sum]
  symm
  refine (Finset.sum_subset Finsupp.support_mapRange ?_).trans ?_
  · intro i _ hi
    exact not_ne_iff.mp (fun h => hi (Finsupp.mem_support_iff.mpr h))
  · simp only [Finsupp.mapRange_apply]

/-- Functoriality of the signed boundary identity, including possible shrinkage of support. -/
def push (f : FModule.Hom W M) (c : ChainSystemData W cochainDegree) :
    ChainSystemData M cochainDegree where
  chain t := ((f.app t).f (cochainDegree t)).hom (c.chain t)
  products t k := (c.products t k).mapRange ((f.app t).f (cochainDegree t + 1)).hom (map_zero _)
  products_mem t k q hq := c.products_mem t k q (Finsupp.support_mapRange hq)
  faces t k := ((f.app t).f (cochainDegree t + 1)).hom (c.faces t k)
  faces_mem t k h := by simp only [c.faces_mem t k h, map_zero]
  boundary t := by
    have he := congrArg (fun φ => φ.hom (c.chain t)) ((f.app t).comm (cochainDegree t) (cochainDegree t+1))
    simp only [ModuleCat.comp_apply] at he
    dsimp only
    rw [he, c.boundary]
    unfold systemBoundaryR
    simp only [map_sub, map_sum, map_zsmul, sum_map]
  products_eq hd t k q hl hr := by
    rw [Finsupp.mapRange_apply, c.products_eq hd t k q hl hr]
    have hc := congrArg (fun φ => (φ.f (cochainDegree t + 1)).hom
      (tensorElem _ _ _ _ _ (hd.prod t k q hl hr) (c.chain _) (c.chain _))) (f.comm_prod t k q hl hr)
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply, TwistedRelations.tensorElem_map] at hc
    exact hc.symm
  faces_eq hd t k h0 hn := by
    simp only [c.faces_eq hd t k h0 hn]
    have hc := congrArg (fun φ => (φ.f (cochainDegree t + 1)).hom
      (cst (W.obj (t.omit k h0 hn)) (hd.face t k h0 hn) (c.chain _))) (f.comm_face t k h0 hn)
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at hc
    rw [hom_cst (f.app (t.omit k h0 hn))] at hc
    exact hc.symm

private theorem map_heq {K L : SuperComplex R} (f : K ⟶ L) {i j : ℤ} (e : i = j)
    {x : K.X i} {y : K.X j} (h : HEq x y) : HEq ((f.f i).hom x) ((f.f j).hom y) := by
  subst e
  rw [eq_of_heq h]

theorem push_inv (ρ : GeneratorAction Z P H) (f : FModule.Hom W M)
    (c : ChainSystemData W cochainDegree)
    (a : ∀ g t, W.obj t ⟶ W.obj (ρ.triple g t))
    (b : ∀ g t, M.obj t ⟶ M.obj (ρ.triple g t))
    (hs : ∀ g t, f.app t ≫ b g t = a g t ≫ f.app (ρ.triple g t))
    (hi : ∀ g t, HEq (((a g t).f (cochainDegree t)).hom (c.chain t)) (c.chain (ρ.triple g t)))
    (g : H) (t : FlowTriple P) :
    HEq (((b g t).f (cochainDegree t)).hom ((push f c).chain t)) ((push f c).chain (ρ.triple g t)) := by
  have he := congrArg (fun φ => (φ.f (cochainDegree t)).hom (c.chain t)) (hs g t)
  simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply] at he
  exact (heq_of_eq he).trans (map_heq (f.app _) (deg_triple ρ g t).symm (hi g t))

theorem parity (ω : CornerAtlas.EquivariantCoherentOrientation E A)
    (f : FModule.Hom W M) (c : ChainSystemData W cochainDegree)
    (hsupp : ∀ t, W.Supp t → E.X.Supp t)
    (hvan : ∀ t (h : E.X.Supp t), (∀ x, ω.ω t h x = 0) → c.chain t = 0) :
    ((∀ g : H, Even (E.gen.gr g)) ∨
      ((∀ (T U V : FlowTriple P), ProdDatum T U V → (push f c).chain U = 0 ∨ (push f c).chain V = 0) ∧
        (∀ (T X : FlowTriple P), FaceDatum T X → (push f c).chain X = 0))) := by
  by_cases he : ∀ g : H, Even (E.gen.gr g)
  · exact .inl he
  push_neg at he
  obtain ⟨g,hg⟩ := he
  obtain ⟨po,fo⟩ := AugmentedCoherence.odd_omega E A ω ⟨g, Int.not_even_iff_odd.mp hg⟩
  have hz (t) (h : c.chain t = 0) : (push f c).chain t = 0 := by
    simp only [push, h, map_zero]
  have ho (t) (h : ¬ E.X.Supp t) := hz t (eq_zero_of_not_supp W (fun hw => h (hsupp t hw)) _)
  right
  constructor
  · rintro t _ _ ⟨k,q,hl,hr,rfl,rfl⟩
    by_cases hl' : E.X.Supp (t.left k q hl)
    swap
    · exact .inl (ho _ hl')
    by_cases hr' : E.X.Supp (t.right k q hr)
    swap
    · exact .inr (ho _ hr')
    exact (po t (FModule.Supp.prod _ _ _ hl hr hl' hr') k q hl hr hl' hr').imp
      (fun h => hz _ (hvan _ hl' h)) (fun h => hz _ (hvan _ hr' h))
  · rintro t _ ⟨k,h0,hn,rfl⟩
    by_cases h : E.X.Supp (t.omit k h0 hn)
    · exact hz _ (hvan _ h (fo t (FModule.Supp.face _ _ _ _ h) k h0 hn h))
    · exact ho _ h

end ImplicitAtlas.Full.FA.ResolutionExistence
end
