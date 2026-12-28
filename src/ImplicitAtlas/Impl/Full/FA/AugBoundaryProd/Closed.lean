import ImplicitAtlas.Specs.Full.FA.AugBoundaryProdSplit
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Faces
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Basic
import ImplicitAtlas.Impl.Full.FA.AugBoundaryStratum.Detect
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.Prod.Input.Order

set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 1000000

/-
Flags of a homotopy colimit supported on a set of strata, and the support of the
Eilenberg–Zilber arrow.  (XT3_FLOER_AUG_BDRY_PROD)
-/

open CategoryTheory
open scoped DirectSum Classical TensorProduct

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full.HA

set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R]

section Supp

variable {S : Type} [PartialOrder S] [Fintype S] (G : Diagram R S)

/-- The span of the flags all of whose vertices satisfy `U`. -/
noncomputable def Supp (U : S → Prop) (q : ℤ) : Submodule R (flagSum G q) :=
  ⨆ (p : ℕ) (σ : BarFlag S p) (_ : ∀ i, U (σ i)),
    LinearMap.range ((flagSumIn G p q) ∘ₗ (flagIn G p (q + (p : ℤ)) σ))

theorem mem_supp (U : S → Prop) (q : ℤ) (p : ℕ) (σ : BarFlag S p) (h : ∀ i, U (σ i))
    (x : (flagValue G σ).X (q + (p : ℤ))) :
    flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) ∈ Supp G U q :=
  Submodule.mem_iSup_of_mem p (Submodule.mem_iSup_of_mem σ
    (Submodule.mem_iSup_of_mem h ⟨x, rfl⟩))

theorem supp_le {U : S → Prop} {q : ℤ} {N : Submodule R (flagSum G q)}
    (h : ∀ (p : ℕ) (σ : BarFlag S p), (∀ i, U (σ i)) → ∀ x : (flagValue G σ).X (q + (p : ℤ)),
      flagSumIn G p q (flagIn G p (q + (p : ℤ)) σ x) ∈ N) : Supp G U q ≤ N := by
  refine iSup_le fun p => iSup_le fun σ => iSup_le fun hσ => ?_
  rintro _ ⟨x, rfl⟩
  exact h p σ hσ x

theorem supp_mono {U V : S → Prop} (h : ∀ a, U a → V a) (q : ℤ) : Supp G U q ≤ Supp G V q :=
  supp_le G fun p σ hσ x => mem_supp G V q p σ (fun i => h _ (hσ i)) x

end Supp

/-! ## Support of the Eilenberg–Zilber arrow -/

section EZ

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]
  (F : Diagram R S) (G : Diagram R T)

theorem biDirectSum_lof {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {M : ι → Type}
    {N : ι' → Type} {P : Type} [∀ i, AddCommMonoid (M i)] [∀ j, AddCommMonoid (N j)]
    [AddCommMonoid P] [∀ i, Module R (M i)] [∀ j, Module R (N j)] [Module R P]
    (φ : ∀ i j, M i →ₗ[R] N j →ₗ[R] P) (i : ι) (j : ι') (x : M i) (y : N j) :
    biDirectSum φ (DirectSum.lof R ι M i x) (DirectSum.lof R ι' N j y) = φ i j x y := by
  simp only [biDirectSum, DirectSum.toModule_lof, LinearMap.flip_apply]

theorem ezBilin_gen (n i j : ℤ) (h : i + j = n) (p q : ℕ) (σ : BarFlag S p) (τ : BarFlag T q)
    (a : (flagValue F σ).X (i + (p : ℤ))) (b : (flagValue G τ).X (j + (q : ℤ))) :
    ezBilin F G n i j h (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ a))
        (flagSumIn G q j (flagIn G q (j + (q : ℤ)) τ b)) =
      flagSumIn (F.tensor G) (p + q) n (ezTerm F G n i j h σ τ (a ⊗ₜ[R] b)) := by
  simp only [ezBilin, flagSumIn, flagIn, biDirectSum_lof, LinearMap.compr₂_apply,
    ezColumn, TensorProduct.curry_apply]

theorem ezTerm_supp (U : S → Prop) (V : T → Prop) (n i j : ℤ) (h : i + j = n) {p q : ℕ}
    (σ : BarFlag S p) (τ : BarFlag T q) (hσ : ∀ a, U (σ a)) (hτ : ∀ b, V (τ b))
    (z : TensorProduct R ↥((flagValue F σ).X (i + (p : ℤ)))
      ↥((flagValue G τ).X (j + (q : ℤ)))) :
    flagSumIn (F.tensor G) (p + q) n (ezTerm F G n i j h σ τ z) ∈
      Supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n := by
  unfold ezTerm
  rw [LinearMap.sum_apply, map_sum]
  refine Submodule.sum_mem _ fun π _ => ?_
  rw [LinearMap.smul_apply, map_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [LinearMap.comp_apply]
  exact mem_supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n (p + q) (π.flag σ τ)
    (fun k => ⟨hσ _, hτ _⟩) _

theorem ezBilin_supp (U : S → Prop) (V : T → Prop) (n i j : ℤ) (h : i + j = n)
    {x : flagSum F i} {y : flagSum G j} (hx : x ∈ Supp F U i) (hy : y ∈ Supp G V j) :
    ezBilin F G n i j h x y ∈ Supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n := by
  have key : Supp F U i ≤ Submodule.comap ((ezBilin F G n i j h).flip y)
      (Supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n) := by
    refine supp_le F fun p σ hσ a => ?_
    rw [Submodule.mem_comap, LinearMap.flip_apply]
    have key2 : Supp G V j ≤ Submodule.comap
        (ezBilin F G n i j h (flagSumIn F p i (flagIn F p (i + (p : ℤ)) σ a)))
        (Supp (F.tensor G) (fun c => U c.1 ∧ V c.2) n) := by
      refine supp_le G fun q τ hτ b => ?_
      rw [Submodule.mem_comap, ezBilin_gen]
      exact ezTerm_supp F G U V n i j h σ τ hσ hτ _
    exact key2 hy
  have := key hx
  rwa [Submodule.mem_comap, LinearMap.flip_apply] at this

theorem ezArrow_tensorIn (h : EZCommutes F G) (n i j : ℤ) (hij : i + j = n)
    (x : flagSum F i) (y : flagSum G j) :
    ((ezArrow h).f n).hom (tensorIn (totalDiagram F) (totalDiagram G) n i j hij (x ⊗ₜ[R] y)) =
      ezBilin F G n i j hij x y := by
  change ezMap F G n _ = _
  unfold ezMap tensorIn
  rw [DirectSum.toModule_lof, TensorProduct.lift.tmul]
  rfl

theorem tensorCx_d_tmul (A B : ComplexOf R) (n i j : ℤ) (h : i + j = n) (a : A.X i) (b : B.X j) :
    ((tensorCx A B).d n (n + 1)).hom (tensorIn A B n i j h (a ⊗ₜ[R] b)) =
      tensorIn A B (n + 1) (i + 1) j (by omega) (A.d i (i + 1) a ⊗ₜ[R] b) +
        shiftSign R i • tensorIn A B (n + 1) i (j + 1) (by omega) (a ⊗ₜ[R] B.d j (j + 1) b) := by
  rw [tensorCx_d]
  exact tensorD_in A B n i j h a b

end EZ

end ImplicitAtlas.Full.FA.AugBoundaryProd
end

/-
The support of the product map `prodMap`.  (XT3_FLOER_AUG_BDRY_PROD)
-/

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

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd


/-! ## Helpers for support, residue and inclusion -/

section Helpers

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum

noncomputable local instance barFlagFintypeAux {S : Type} [PartialOrder S] [Fintype S] (p : ℕ) :
    Fintype (BarFlag S p) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun σ : BarFlag S p => (σ : Fin (p + 1) → S))
    DFunLike.coe_injective)

variable {R : Type} [CommRing R] {V T : Type} [PartialOrder V] [Fintype V]
  [PartialOrder T] [Fintype T]

private theorem inclSum_gen_raw (F : Diagram R V) (e : T ↪o V) (q : ℤ) (p : ℕ)
    (σ : BarFlag T p) (x : (flagValue (restrictDiagram F e) σ).X (q + (p : ℤ))) :
    inclSum F e q (flagSumIn (restrictDiagram F e) p q
        (flagIn (restrictDiagram F e) p (q + (p : ℤ)) σ x)) =
      flagSumIn F p q (flagIn F p (q + (p : ℤ)) (σ.trans e) x) := by
  simp only [inclSum, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  rfl

/-- `inclSum` is a chain map. -/
theorem inclSum_flagD (F : Diagram R V) (e : T ↪o V) (q : ℤ)
    (x : flagSum (restrictDiagram F e) q) :
    flagD F q (inclSum F e q x) =
      inclSum F e (q + 1) (flagD (restrictDiagram F e) q x) := by
  have key : (flagD F q).comp (inclSum F e q) =
      (inclSum F e (q + 1)).comp (flagD (restrictDiagram F e) q) := by
    refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
      LinearMap.ext fun y => ?_
    show flagD F q (inclSum F e q (flagGen (restrictDiagram F e) q σ y)) =
      inclSum F e (q + 1) (flagD (restrictDiagram F e) q (flagGen (restrictDiagram F e) q σ y))
    cases p with
    | zero =>
      rw [inclSum_gen_raw F e q 0 σ y, flagD_zero_in, flagD_zero_in, flagInternal_in,
        flagInternal_in, inclSum_gen_raw F e (q + 1) 0 σ]
      rfl
    | succ p =>
      rw [inclSum_gen_raw F e q (p + 1) σ y, flagD_succ_in, flagD_succ_in, map_add, map_smul,
        flagInternal_in, flagInternal_in, inclSum_gen_raw F e (q + 1) (p + 1) σ,
        flagHStep_in F p (flag_succ_eq q p),
        flagHStep_in (restrictDiagram F e) p (flag_succ_eq q p),
        map_sum, map_sum, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, map_smul, map_smul, inclSum_gen_raw F e (q + 1) p (flagFace σ i)]
      rfl
  exact LinearMap.congr_fun key x

/-- `resInr` is a left inverse to `inclSum` along the inclusion of a down-closed set. -/
theorem resInr_inclSum (F : Diagram R V) (P : V → Prop)
    (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a) (q : ℤ)
    (m : flagSum (restrictDiagram F (inP P)) q) :
    resInr F P hP q (inclSum F (inP P) q m) = m := by
  induction m using AugBoundaryStratum.flagSum_gen_induction (restrictDiagram F (inP P)) with
  | zero => simp only [map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | gen p σ x =>
      rw [inclSum_gen F (inP P) q σ x, resInr_gen_in F P hP q σ x]

/-- The inclusion of a stratified subset has support contained in its range. -/
theorem inclSum_mem_supp_range (F : Diagram R V) (e : T ↪o V) (q : ℤ)
    (x : flagSum (restrictDiagram F e) q) :
    inclSum F e q x ∈ Supp F (fun v => ∃ t : T, e t = v) q := by
  induction x using AugBoundaryStratum.flagSum_gen_induction (restrictDiagram F e) with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | gen p σ x =>
      rw [inclSum_gen F e q σ x]
      exact mem_supp F (fun v => ∃ t : T, e t = v) q p (σ.trans e) (fun i => ⟨σ i, rfl⟩) x

/-- Every cochain is supported on the whole poset. -/
theorem mem_supp_true (F : Diagram R V) (q : ℤ) (x : flagSum F q) :
    x ∈ Supp F (fun _ => True) q := by
  induction x using AugBoundaryStratum.flagSum_gen_induction F with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | gen p σ x => exact mem_supp F (fun _ => True) q p σ (fun _ => trivial) x

/-- A linear equivalence of complexes transports coefficients coherently with `flagGen`. -/
private theorem flagGen_congr_local {S : Type} [PartialOrder S] [Fintype S]
    (F : Diagram R S) (q : ℤ) {p : ℕ} {σ σ' : BarFlag S p}
    (h : σ = σ') (x : (flagValue F σ).X (q + (p : ℤ)))
    (x' : (flagValue F σ').X (q + (p : ℤ))) (hx : HEq x x') :
    flagGen F q σ x = flagGen F q σ' x' := by
  subst h
  rw [eq_of_heq hx]

private theorem cast_heq_aux {α β : Sort _} (h : α = β) (a : α) :
    HEq (cast h a) a := by
  cases h
  rfl

/-- `resInr` maps a supported cochain to a cochain supported on the corresponding subset. -/
theorem resInr_mem_supp_of_mem_supp (F : Diagram R V) (P : V → Prop)
    (hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a) (U : V → Prop) (hUP : ∀ a, U a → P a)
    (q : ℤ) {z : flagSum F q} (hz : z ∈ Supp F U q) :
    resInr F P hP q z ∈
      Supp (restrictDiagram F (inP P)) (fun a : {a // P a} => U a.1) q := by
  let N : Submodule R (flagSum (restrictDiagram F (inP P)) q) :=
    Supp (restrictDiagram F (inP P)) (fun a : {a // P a} => U a.1) q
  have key : Supp F U q ≤ N.comap (resInr F P hP q) := by
    refine supp_le F ?_
    intro p σ hσ x
    let σ' : BarFlag {a // P a} p :=
      OrderEmbedding.ofStrictMono (fun i => (⟨σ i, hUP _ (hσ i)⟩ : {a // P a}))
        (fun _ _ hij => σ.strictMono hij)
    have hmem : flagGen (restrictDiagram F (inP P)) q σ' x ∈ N :=
      mem_supp (restrictDiagram F (inP P)) (fun a : {a // P a} => U a.1)
        q p σ' (fun i => hσ i) x
    have hres := resInr_gen_in F P hP q σ' x
    have hgoal : resInr F P hP q (flagGen F q σ x) ∈ N := by
      have hgen : flagGen F q σ x = flagGen F q (σ'.trans (inP P)) x := rfl
      rw [hgen, hres]
      exact hmem
    exact Submodule.mem_comap.mpr hgoal
  exact (Submodule.mem_comap.mp (key hz))

/-- A cochain supported on a subset contained in the range of an order embedding lies in the range
of `inclSum`. -/
theorem mem_range_inclSum_of_supp (F : Diagram R V) (e : T ↪o V) (U : V → Prop)
    (hU : ∀ v, U v → ∃ t : T, e t = v) (q : ℤ) {z : flagSum F q}
    (hz : z ∈ Supp F U q) :
    ∃ w : flagSum (restrictDiagram F e) q, inclSum F e q w = z := by
  let N : Submodule R (flagSum F q) := LinearMap.range (inclSum F e q)
  have key : Supp F U q ≤ N := by
    refine supp_le F ?_
    intro p σ hσ x
    choose f hf using fun i : Fin (p + 1) => hU (σ i) (hσ i)
    have hstrict : StrictMono f := fun i j hij => e.lt_iff_lt.mp (by
      rw [hf i, hf j]
      exact σ.strictMono hij)
    let τ : BarFlag T p := OrderEmbedding.ofStrictMono f hstrict
    have hτ : τ.trans e = σ := DFunLike.ext _ _ fun i => hf i
    let hval : flagValue (restrictDiagram F e) τ = flagValue F σ := congrArg (flagValue F) hτ
    let x' : (flagValue (restrictDiagram F e) τ).X (q + (p : ℤ)) :=
      cast (congrArg (fun C : ComplexOf R => ↥(C.X (q + (p : ℤ)))) hval.symm) x
    have hxc : HEq x' x := cast_heq_aux _ x
    have heq : flagGen F q (τ.trans e) x' = flagGen F q σ x :=
      flagGen_congr_local F q hτ x' x hxc
    refine ⟨flagGen (restrictDiagram F e) q τ x', ?_⟩
    rw [inclSum_gen F e q τ x', heq]
  exact key hz

end Helpers

end ImplicitAtlas.Full.FA.AugBoundaryProd

end

/-! ## The closedness statement E-D0 -/

noncomputable section

namespace ImplicitAtlas.Full.FA.AugBoundaryProd

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugBoundaryStratum
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.VA.StratumTotal

/-- The support of `augArrow μ` for `μ` lying below the top stratum is contained in the proper
strata. -/
theorem augArrow_incl_mem_supp (c : GeomContext) {X : FlowTriple c.P}
    (hX : c.F.X.Supp X) (ν : flagSum (c.below X hX) (0 + 1)) :
    ((augArrow (c.coh X)).f 1).hom (c.incl X hX (0 + 1) ν) ∈
      Supp (relDiag (c.coh X)) (fun a : c.F.X.Strata X => a ≠ c.top X hX) 1 := by
  have hrange : (fun v : c.F.X.Strata X =>
      ∃ t : {a : c.F.X.Strata X // a ≠ c.top X hX}, belowTop (c.top X hX) t = v) =
      (fun v : c.F.X.Strata X => v ≠ c.top X hX) := by
    funext v
    apply propext
    constructor
    · rintro ⟨t, rfl⟩
      exact t.2
    · intro hv
      exact ⟨⟨v, hv⟩, rfl⟩
  have h := inclSum_mem_supp_range (R := c.R) (bdDiag (c.coh X))
    (belowTop (c.top X hX)) 1 ν
  have hμ : c.incl X hX (0 + 1) ν ∈
      Supp (bdDiag (c.coh X)) (fun a : c.F.X.Strata X => a ≠ c.top X hX) 1 := by
    rw [hrange] at h
    exact h
  have hmap := flagSumMap_supp (R := c.R) (F := bdDiag (c.coh X))
    (G := relDiag (c.coh X)) (bdArrow (c.coh X))
    (fun a : c.F.X.Strata X => a ≠ c.top X hX) 1 hμ
  simpa [AugmentedFlow.augArrow] using hmap

set_option maxHeartbeats 8000000 in
/-- E-D0: closedness of the product representative modulo the strata below the product stratum. -/
theorem closed_proved : ProdClosedStatement := by
  intro c T A B d hT hA hB μ₀ x₀ h₀ μA xA h₁ μB xB h₂ νA hνA νB hνB κ₀ hκ w hw f hf hs
  dsimp only
  let V := {a : c.F.X.Strata T // a ≠ c.top T hT}
  let s : V := ⟨prodStratum c.F.X d (c.top A hA) (c.top B hB), hs⟩
  let P : V → Prop := fun x => x ≤ s
  have hP : ∀ ⦃a b : V⦄, a ≤ b → P b → P a := fun _ _ h h' => h.trans h'
  -- Support of the differentials of the two factor classes.
  have hdx : ((((augRel (c.coh A)).d 0 1).hom xA) : flagSum (relDiag (c.coh A)) 1) ∈
      Supp (relDiag (c.coh A)) (fun a : c.F.X.Strata A => a ≠ c.top A hA) 1 := by
    rw [h₁.2.1, ← hνA]
    exact augArrow_incl_mem_supp c hA νA
  have hdy : ((((augRel (c.coh B)).d 0 1).hom xB) : flagSum (relDiag (c.coh B)) 1) ∈
      Supp (relDiag (c.coh B)) (fun b : c.F.X.Strata B => b ≠ c.top B hB) 1 := by
    rw [h₂.2.1, ← hνB]
    exact augArrow_incl_mem_supp c hB νB
  have hxU : ((xA : flagSum (relDiag (c.coh A)) 0)) ∈
      Supp (relDiag (c.coh A)) (fun _ : c.F.X.Strata A => True) 0 :=
    mem_supp_true _ 0 _
  have hyU : ((xB : flagSum (relDiag (c.coh B)) 0)) ∈
      Supp (relDiag (c.coh B)) (fun _ : c.F.X.Strata B => True) 0 :=
    mem_supp_true _ 0 _
  -- The support of the differential of the product representative.
  have hWbig := prodMap_d_supp (R := c.R) (D := c.F.toFlowCategoryDiagram)
    (A := c.subB) (data := c.data) (d := d) (pin := (c.prods d).input)
    (hp := (c.prods d).prod) (cohX := c.coh A) (cohY := c.coh B) (cohT := c.coh T)
    (hez := (c.prods d).ez)
    (fun _ : c.F.X.Strata A => True) (fun a : c.F.X.Strata A => a ≠ c.top A hA)
    (fun _ : c.F.X.Strata B => True) (fun b : c.F.X.Strata B => b ≠ c.top B hB)
    hxU hyU hdx hdy
  let W : c.F.X.Strata T → Prop :=
    fun x => ∃ a b, (a ≠ c.top A hA ∨ b ≠ c.top B hB) ∧ x = prodStratum c.F.X d a b
  set_option maxHeartbeats 4000000 in
  have hWmem : (((augBd (c.coh T)).d 1 2).hom
      (((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T) (c.prods d).ez).f 0).hom
        (tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
          (xA ⊗ₜ[c.R] xB)))) ∈ Supp (bdDiag (c.coh T)) W 2 := by
    refine supp_mono (bdDiag (c.coh T)) ?_ 2 hWbig
    rintro x ⟨a, b, hne, rfl⟩
    exact ⟨a, b, by
      rcases hne with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ha
      · exact Or.inr hb, rfl⟩
  -- The support of `flagD f`.
  have hzbig : c.incl T hT 2 (flagD (c.below T hT) 1 f) ∈
      Supp (bdDiag (c.coh T)) W 2 := by
    have heq : c.incl T hT 2 (flagD (c.below T hT) 1 f) =
        flagD (bdDiag (c.coh T)) 1 (c.incl T hT 1 f) := by
      rw [inclSum_flagD (bdDiag (c.coh T)) (belowTop (c.top T hT)) 1 f]
      rfl
    have hf1 : c.incl T hT 1 f =
        ((prodMap (c.prods d).prod (c.coh A) (c.coh B) (c.coh T) (c.prods d).ez).f 0).hom
          (tensorIn (augRel (c.coh A)) (augRel (c.coh B)) 0 0 0 (add_zero 0)
            (xA ⊗ₜ[c.R] xB)) := by
      simpa using hf
    rw [heq, hf1]
    simpa [totalDiagram_d] using hWmem
  have hWP : ∀ a : c.F.X.Strata T, W a → a ≠ c.top T hT := by
    rintro x ⟨a, b, -, rfl⟩ hx
    have hc := AugmentedFlow.codim_prodStratum (D := c.F.toFlowCategoryDiagram) d a b
    rw [hx, c.codim_top T hT] at hc
    omega
  have hP0 : ∀ ⦃a b : c.F.X.Strata T⦄, a ≤ b → b ≠ c.top T hT → a ≠ c.top T hT := by
    intro a b hab hb ha
    exact hb (le_antisymm (FModule.Strata.le_top c.F.X T hT b) (ha.symm ▸ hab))
  -- Reflecting the support below the top stratum.
  have hz : flagD (c.below T hT) 1 f ∈
      Supp (c.below T hT) (fun a : V => W a.1) 2 := by
    have h := resInr_mem_supp_of_mem_supp (R := c.R) (F := bdDiag (c.coh T))
      (fun a : c.F.X.Strata T => a ≠ c.top T hT) hP0 W hWP 2 hzbig
    have hrew : resInr (bdDiag (c.coh T)) (fun a : c.F.X.Strata T => a ≠ c.top T hT) hP0 2
        (c.incl T hT 2 (flagD (c.below T hT) 1 f)) = flagD (c.below T hT) 1 f := by
      simpa [GeomContext.incl, GeomContext.below, inP, belowTop] using
        resInr_inclSum (R := c.R) (F := bdDiag (c.coh T))
          (fun a : c.F.X.Strata T => a ≠ c.top T hT) hP0 2 (flagD (c.below T hT) 1 f)
    rw [hrew] at h
    exact h
  -- Each stratum in `W` is a frontier stratum for `P`.
  have hWfront : ∀ x : V, W x.1 → Frontier P x := by
    rintro x ⟨a, b, hne, hprod⟩
    have hle : P x := by
      show x.1 ≤ s.1
      rw [hprod]
      exact prodStratum_mono (W := c.F.X) d
        (FModule.Strata.le_top c.F.X A hA a) (FModule.Strata.le_top c.F.X B hB b)
    have hxs : x ≠ s := by
      intro hx
      have h1 : prodStratum c.F.X d a b =
          prodStratum c.F.X d (c.top A hA) (c.top B hB) :=
        hprod.symm.trans (congrArg Subtype.val hx)
      have h2 := AugmentedCoherence.ProdInput.le_of_prodStratum_le (W := c.F.X) d (le_of_eq h1)
      have h3 := AugmentedCoherence.ProdInput.le_of_prodStratum_le (W := c.F.X) d (le_of_eq h1.symm)
      have e1 : a = c.top A hA := le_antisymm h2.1 h3.1
      have e2 : b = c.top B hB := le_antisymm h2.2 h3.2
      rcases hne with ha | hb
      · exact ha e1
      · exact hb e2
    obtain ⟨v, hv, hlt⟩ := frontier_of_ne (h := hT) s x hle hxs
    exact ⟨hle, v, hv, hlt⟩
  have hWP' : ∀ x : V, W x.1 → P x := fun x hx => (hWfront x hx).1
  -- Residue on the closed stratum below `s`.
  have hy : resInr (c.below T hT) P hP 2 (flagD (c.below T hT) 1 f) ∈
      Supp (restrictDiagram (c.below T hT) (inP P))
        (fun a : {a : V // P a} => W a.1.1) 2 :=
    resInr_mem_supp_of_mem_supp (R := c.R) (F := c.below T hT) P hP
      (fun a : V => W a.1) hWP' 2 hz
  have hUfront : ∀ a : {a : V // P a}, (fun a : {a : V // P a} => W a.1.1) a →
      ∃ t : {a : V // Frontier P a}, frontierInP P t = a := by
    intro a ha
    have hfr : Frontier P a.1 := hWfront a.1 ha
    exact ⟨⟨a.1, hfr⟩, rfl⟩
  obtain ⟨e', he'⟩ := mem_range_inclSum_of_supp (R := c.R)
    (F := restrictDiagram (c.below T hT) (inP P)) (frontierInP P)
    (fun a : {a : V // P a} => W a.1.1) hUfront 2 hy
  -- Linear combination of the representative `κ₀ - eps • f`.
  refine ⟨(-(SystemLift.eps T d.k.val)) • e', ?_⟩
  have hκ1 : flagD (c.below T hT) 1 κ₀ = 0 := by simpa using hκ
  have hflag : flagD (c.below T hT) 1 (κ₀ - SystemLift.eps T d.k.val • f) =
      (-(SystemLift.eps T d.k.val)) • flagD (c.below T hT) 1 f := by
    rw [map_sub, map_zsmul, hκ1, zero_sub]
    exact (neg_zsmul _ _).symm
  change resInr (c.below T hT) P hP 2 (flagD (c.below T hT) 1
      (κ₀ - SystemLift.eps T d.k.val • f)) =
    inclSum (restrictDiagram (c.below T hT) (inP P)) (frontierInP P) 2
      ((-(SystemLift.eps T d.k.val)) • e')
  rw [hflag, map_zsmul, map_zsmul, he']

end ImplicitAtlas.Full.FA.AugBoundaryProd

end
