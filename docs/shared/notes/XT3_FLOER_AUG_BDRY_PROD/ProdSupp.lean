/-
The support of the product map `prodMap`.  (XT3_FLOER_AUG_BDRY_PROD)
-/
import ImplicitAtlas.Impl.Full.FA.AugBoundaryProd.Supp
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA.StratumTotal (flagShift)

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

section Maps

variable {S : Type} [PartialOrder S] [Fintype S]

theorem flagSumMap_supp {F G : Diagram R S} (u : DiagramHom F G) (U : S → Prop) (q : ℤ)
    {x : flagSum F q} (hx : x ∈ Supp F U q) : flagSumMap u q x ∈ Supp G U q := by
  have key : Supp F U q ≤ Submodule.comap (flagSumMap u q) (Supp G U q) := by
    refine supp_le F fun p σ hσ a => ?_
    rw [Submodule.mem_comap, flagSumMap_in, flagColumnMap_in]
    exact mem_supp G U q p σ hσ _
  exact key hx

theorem reindexSum_supp {T : Type} [PartialOrder T] [Fintype T] (φ : S → T) (hφ : StrictMono φ)
    (G : Diagram R T) (U : S → Prop) (V : T → Prop) (hUV : ∀ a, U a → V (φ a)) (q : ℤ)
    {x : flagSum (comapDiagram φ hφ G) q} (hx : x ∈ Supp (comapDiagram φ hφ G) U q) :
    reindexSum φ hφ G q x ∈ Supp G V q := by
  have key : Supp (comapDiagram φ hφ G) U q ≤
      Submodule.comap (reindexSum φ hφ G q) (Supp G V q) := by
    refine supp_le _ fun p σ hσ a => ?_
    rw [Submodule.mem_comap, reindexSum_in, reindexColumn_in]
    exact mem_supp G V q p (pushFlag φ hφ σ) (fun i => hUV _ (hσ i)) _
  exact key hx

theorem flagShift_supp {F G : Diagram R S} (k : ℤ)
    (f : ∀ (a b : S) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (q q' : ℤ) (hq : q' = q + k) (U : S → Prop) {x : flagSum F q} (hx : x ∈ Supp F U q) :
    flagShift F G k f q q' hq x ∈ Supp G U q' := by
  have key : Supp F U q ≤ Submodule.comap (flagShift F G k f q q' hq) (Supp G U q') := by
    refine supp_le F fun p σ hσ a => ?_
    rw [Submodule.mem_comap]
    have e : flagShift F G k f q q' hq (flagSumIn F p q (flagIn F p (q + (p : ℤ)) σ a)) =
        flagSumIn G p q' (flagIn G p (q' + (p : ℤ)) σ
          (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (q + (p : ℤ)) (q' + (p : ℤ))
            (by omega) a)) := by
      simp only [flagShift, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
      rfl
    rw [e]
    exact mem_supp G U q' p σ hσ _
  exact key hx

end Maps

/-- The chain map property into a shifted complex, with the degrees of the shift exposed. -/
theorem shift_comm {C B : ComplexOf R} (k : ℤ) (f : C ⟶ shiftCx k B) (i j : ℤ) (x : C.X i) :
    (B.d (i - k) (j - k)).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) :=
  ConcreteCategory.congr_hom (f.comm i j) x

/-- For a chain map out of a tensor product into a shifted complex: the differential of the image
of `x ⊗ y` lies in `M` if the images of `dx ⊗ y` and `x ⊗ dy` do. -/
theorem tensor_shift_d_mem {K1 K2 B : ComplexOf R} (k : ℤ) (f : tensorCx K1 K2 ⟶ shiftCx k B)
    (M : Submodule R (B.X (1 - k))) (x : K1.X 0) (y : K2.X 0)
    (h1 : (f.f 1).hom (tensorIn K1 K2 1 1 0 (by omega) ((K1.d 0 1).hom x ⊗ₜ[R] y)) ∈ M)
    (h2 : (f.f 1).hom (tensorIn K1 K2 1 0 1 (by omega) (x ⊗ₜ[R] (K2.d 0 1).hom y)) ∈ M) :
    (B.d (0 - k) (1 - k)).hom ((f.f 0).hom
      (tensorIn K1 K2 0 0 0 (add_zero 0) (x ⊗ₜ[R] y))) ∈ M := by
  have comm := shift_comm k f 0 1 (tensorIn K1 K2 0 0 0 (add_zero 0) (x ⊗ₜ[R] y))
  have dt := tensorCx_d_tmul K1 K2 0 0 0 (add_zero 0) x y
  rw [comm]
  have dt' : ((tensorCx K1 K2).d 0 1).hom (tensorIn K1 K2 0 0 0 (add_zero 0) (x ⊗ₜ[R] y)) =
      tensorIn K1 K2 1 1 0 (by omega) ((K1.d 0 1).hom x ⊗ₜ[R] y) +
        shiftSign R 0 • tensorIn K1 K2 1 0 1 (by omega) (x ⊗ₜ[R] (K2.d 0 1).hom y) := dt
  rw [dt', map_add, map_smul]
  exact Submodule.add_mem _ h1 (Submodule.smul_mem _ _ h2)

section Prod

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : FA.CornerAtlas D} [∀ t, Finite (A.index t)] {data : AugmentationData A R}
  {T X Y : FlowTriple P} {d : ProdDatum T X Y} {pin : ProductInput data d}
  (hp : ProductCoherent pin) (cohX : Coherent data X) (cohY : Coherent data Y)
  (cohT : Coherent data T) (hez : EZCommutes (relDiag cohX) (relDiag cohY))

set_option maxHeartbeats 6000000 in
/-- `prodMap` sends a pair of cochains supported on `U`, `V` to a cochain supported on the
products of the strata in `U` and `V`. -/
theorem prodMap_supp (U : D.X.Strata X → Prop) (V : D.X.Strata Y → Prop) (n i j : ℤ)
    (hij : i + j = n) {x : (augRel cohX).X i} {y : (augRel cohY).X j}
    (hx : (x : flagSum (relDiag cohX) i) ∈ Supp (relDiag cohX) U i)
    (hy : (y : flagSum (relDiag cohY) j) ∈ Supp (relDiag cohY) V j) :
    ((((prodMap hp cohX cohY cohT hez).f n).hom
        (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y))) :
        flagSum (bdDiag cohT) (n - -1)) ∈
      Supp (bdDiag cohT) (fun c => ∃ a b, U a ∧ V b ∧ c = prodStratum D.X d a b) (n - -1) := by
  have h2 := ezBilin_supp (relDiag cohX) (relDiag cohY) U V n i j hij hx hy
  have h3 := flagSumMap_supp (prodHom hp cohX cohY cohT) _ n h2
  have h4 := reindexSum_supp (R := R)
    (fun p : D.X.Strata X × D.X.Strata Y => prodStratum D.X d p.1 p.2)
    (prodStratum_strictMono d) (shiftDiagram (-1) (bdDiag cohT)) (fun c => U c.1 ∧ V c.2)
    (fun c => ∃ a b, U a ∧ V b ∧ c = prodStratum D.X d a b)
    (fun a ha => ⟨a.1, a.2, ha.1, ha.2, rfl⟩) n h3
  have h5 := flagShift_supp (R := R) (F := shiftDiagram (-1) (bdDiag cohT)) (G := bdDiag cohT)
    (- -1) (fun a b h m m' e => castX ((bdDiag cohT).obj a b h) (show m - -1 = m' by omega))
    n (n - -1) (by omega) _ h4
  have e : ((prodMap hp cohX cohY cohT hez).f n).hom
      (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y)) =
      ((totalShift (-1) (bdDiag cohT)).f n).hom
        (((reindexTotal _ (prodStratum_strictMono d) (shiftDiagram (-1) (bdDiag cohT))).f n).hom
          (((totalMap (prodHom hp cohX cohY cohT)).f n).hom
            (((ezArrow hez).f n).hom
              (tensorIn (augRel cohX) (augRel cohY) n i j hij (x ⊗ₜ[R] y))))) := by
    unfold prodMap
    simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [e, ezArrow_tensorIn]
  exact h5

set_option maxHeartbeats 6000000 in
/-- The differential of a product of augmented cochains, whose differentials are supported on
`U'`, `V'`, is supported on the products in which one factor lies in `U'` resp. `V'`. -/
theorem prodMap_d_supp (U U' : D.X.Strata X → Prop) (V V' : D.X.Strata Y → Prop)
    {x : (augRel cohX).X 0} {y : (augRel cohY).X 0}
    (hx : (x : flagSum (relDiag cohX) 0) ∈ Supp (relDiag cohX) U 0)
    (hy : (y : flagSum (relDiag cohY) 0) ∈ Supp (relDiag cohY) V 0)
    (hdx : ((((augRel cohX).d 0 1).hom x) : flagSum (relDiag cohX) 1) ∈ Supp (relDiag cohX) U' 1)
    (hdy : ((((augRel cohY).d 0 1).hom y) : flagSum (relDiag cohY) 1) ∈ Supp (relDiag cohY) V' 1) :
    ((((augBd cohT).d (0 - -1) (1 - -1)).hom (((prodMap hp cohX cohY cohT hez).f 0).hom
        (tensorIn (augRel cohX) (augRel cohY) 0 0 0 (add_zero 0) (x ⊗ₜ[R] y)))) :
        flagSum (bdDiag cohT) (1 - -1)) ∈
      Supp (bdDiag cohT) (fun c => ∃ a b, (U' a ∧ V b ∨ U a ∧ V' b) ∧
        c = prodStratum D.X d a b) (1 - -1) := by
  refine tensor_shift_d_mem (B := augBd cohT) (-1) (prodMap hp cohX cohY cohT hez)
    (Supp (bdDiag cohT) (fun c => ∃ a b, (U' a ∧ V b ∨ U a ∧ V' b) ∧ c = prodStratum D.X d a b)
      (1 - -1)) x y ?_ ?_
  · have h := prodMap_supp hp cohX cohY cohT hez U' V 1 1 0 (by omega) (x :=
      ((augRel cohX).d 0 1).hom x) (y := y) hdx hy
    exact supp_mono _ (fun c ⟨a, b, ha, hb, e⟩ => ⟨a, b, Or.inl ⟨ha, hb⟩, e⟩) _ h
  · have h := prodMap_supp hp cohX cohY cohT hez U V' 1 0 1 (by omega) (x := x)
      (y := ((augRel cohY).d 0 1).hom y) hx hdy
    exact supp_mono _ (fun c ⟨a, b, ha, hb, e⟩ => ⟨a, b, Or.inr ⟨ha, hb⟩, e⟩) _ h

end Prod

end ImplicitAtlas.Full.FA.AugBoundaryProd
end
