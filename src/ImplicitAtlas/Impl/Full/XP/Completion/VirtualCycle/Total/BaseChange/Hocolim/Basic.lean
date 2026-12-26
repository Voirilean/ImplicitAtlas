import ImplicitAtlas.Specs.Full.VA.VirtualBaseChangeParts

/-!
Pardon, arXiv:1309.2370v6, end of Definition 4.2.7: the comparisons of the homotopy
colimits `virtualRel` and `virtualAbs` with their versions over `T`, built from the
comparisons of the partial complexes. Scalar extension commutes with the flag sums of
`HA.totalDiagram`, so everything is formal.
-/
open CategoryTheory
open scoped TensorProduct DirectSum
noncomputable section
namespace ImplicitAtlas.Full.VA.XPBaseChangeHocolim
open scoped Classical
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Base change of a homotopy colimit -/

section General
variable {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra R T]
  {S : Type} [PartialOrder S] [Fintype S]
  {F : HA.Diagram R S} {G : HA.Diagram T S}
  (e : ∀ (a b : S) (h : a ≤ b), DR.extendComplex T (F.obj a b h) ≅ G.obj a b h)

/-- `x ↦ e (1 ⊗ x)` on one interval. -/
def cmp (a b : S) (h : a ≤ b) (n : ℤ) : (F.obj a b h).X n →+ (G.obj a b h).X n where
  toFun x := ((e a b h).hom.f n).hom ((1 : T) ⊗ₜ[R] x : T ⊗[R] ((F.obj a b h).X n))
  map_zero' := by
    change ((e a b h).hom.f n).hom ((1 : T) ⊗ₜ[R] (0 : (F.obj a b h).X n)
      : T ⊗[R] ((F.obj a b h).X n)) = 0
    rw [TensorProduct.tmul_zero]
    exact map_zero ((e a b h).hom.f n).hom
  map_add' x y := by
    change ((e a b h).hom.f n).hom ((1 : T) ⊗ₜ[R] (x + y) : T ⊗[R] ((F.obj a b h).X n))
      = ((e a b h).hom.f n).hom ((1 : T) ⊗ₜ[R] x : T ⊗[R] ((F.obj a b h).X n))
        + ((e a b h).hom.f n).hom ((1 : T) ⊗ₜ[R] y : T ⊗[R] ((F.obj a b h).X n))
    rw [TensorProduct.tmul_add]
    exact map_add ((e a b h).hom.f n).hom _ _

theorem cmp_apply (a b : S) (h : a ≤ b) (n : ℤ) (x : (F.obj a b h).X n) :
    cmp e a b h n x
      = ((e a b h).hom.f n).hom ((1 : T) ⊗ₜ[R] x : T ⊗[R] ((F.obj a b h).X n)) := rfl

theorem hom_tmul (a b : S) (h : a ≤ b) (n : ℤ) (t : T) (x : (F.obj a b h).X n) :
    ((e a b h).hom.f n).hom (t ⊗ₜ[R] x : T ⊗[R] ((F.obj a b h).X n))
      = t • cmp e a b h n x := by
  have ht : (t ⊗ₜ[R] x : T ⊗[R] ((F.obj a b h).X n)) = t • ((1 : T) ⊗ₜ[R] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [ht]
  exact map_smul ((e a b h).hom.f n).hom t ((1 : T) ⊗ₜ[R] x : T ⊗[R] ((F.obj a b h).X n))

theorem cmp_smul (a b : S) (h : a ≤ b) (n : ℤ) (r : R) (x : (F.obj a b h).X n) :
    cmp e a b h n (r • x) = algebraMap R T r • cmp e a b h n x := by
  have ht : ((1 : T) ⊗ₜ[R] (r • x) : T ⊗[R] ((F.obj a b h).X n))
      = (algebraMap R T r) ⊗ₜ[R] x := by
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  rw [cmp_apply, ht, hom_tmul]

theorem cmp_d (a b : S) (h : a ≤ b) (n m : ℤ) (x : (F.obj a b h).X n) :
    ((G.obj a b h).d n m).hom (cmp e a b h n x)
      = cmp e a b h m (((F.obj a b h).d n m).hom x) := by
  have k := congrArg (fun f => f.hom ((1 : T) ⊗ₜ[R] x : T ⊗[R] ((F.obj a b h).X n)))
    ((e a b h).hom.comm n m)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
  rw [cmp_apply, cmp_apply]
  refine k.trans (congrArg _ ?_)
  exact DR.extendComplex_d_tmul T (F.obj a b h) n m 1 x

/-- The comparison on one column. -/
def colMap (p : ℕ) (n : ℤ) : HA.flagColumn F p n →+ HA.flagColumn G p n :=
  DirectSum.toAddMonoid fun σ : HA.BarFlag S p =>
    (HA.flagIn G p n σ).toAddMonoidHom.comp
      (cmp e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) n)

theorem colMap_in (p : ℕ) (n : ℤ) (σ : HA.BarFlag S p) (x : (HA.flagValue F σ).X n) :
    colMap e p n (HA.flagIn F p n σ x)
      = HA.flagIn G p n σ (cmp e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) n x) := by
  unfold colMap HA.flagIn
  rw [DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]
  rfl

theorem colMap_smul (p : ℕ) (n : ℤ) (r : R) (y : HA.flagColumn F p n) :
    colMap e p n (r • y) = algebraMap R T r • colMap e p n y := by
  have key : ∀ (σ : HA.BarFlag S p) (x : (HA.flagValue F σ).X n),
      colMap e p n (r • HA.flagIn F p n σ x)
        = algebraMap R T r • colMap e p n (HA.flagIn F p n σ x) := by
    intro σ x
    rw [← map_smul, colMap_in, colMap_in, cmp_smul, map_smul]
  refine DirectSum.induction_on y ?_ (fun σ x => ?_) (fun y z hy hz => ?_)
  · rw [smul_zero, map_zero, smul_zero]
  · exact key σ x
  · rw [smul_add, map_add, map_add, hy, hz, smul_add]

theorem colMap_internal (p : ℕ) (a b : ℤ) (y : HA.flagColumn F p a) :
    HA.flagInternal G p a b (colMap e p a y) = colMap e p b (HA.flagInternal F p a b y) := by
  have key : ∀ (σ : HA.BarFlag S p) (x : (HA.flagValue F σ).X a),
      HA.flagInternal G p a b (colMap e p a (HA.flagIn F p a σ x))
        = colMap e p b (HA.flagInternal F p a b (HA.flagIn F p a σ x)) := by
    intro σ x
    rw [colMap_in, HA.flagInternal_in, HA.flagInternal_in, colMap_in]
    congr 1
    exact cmp_d e _ _ _ a b x
  refine DirectSum.induction_on y ?_ (fun σ x => ?_) (fun y z hy hz => ?_)
  · simp only [map_zero]
  · exact key σ x
  · simp only [map_add, hy, hz]

variable (hnat : ∀ (a b c d : S) (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) (n : ℤ)
  (x : (F.obj a b h).X n),
  cmp e c d i n (((F.map h i l r).f n).hom x) = ((G.map h i l r).f n).hom (cmp e a b h n x))

include hnat

theorem colMap_horizontal (p : ℕ) (n : ℤ) (y : HA.flagColumn F (p + 1) n) :
    HA.flagHorizontal G p n (colMap e (p + 1) n y)
      = colMap e p n (HA.flagHorizontal F p n y) := by
  have key : ∀ (σ : HA.BarFlag S (p + 1)) (x : (HA.flagValue F σ).X n),
      HA.flagHorizontal G p n (colMap e (p + 1) n (HA.flagIn F (p + 1) n σ x))
        = colMap e p n (HA.flagHorizontal F p n (HA.flagIn F (p + 1) n σ x)) := by
    intro σ x
    rw [colMap_in, HA.flagHorizontal_in, HA.flagHorizontal_in, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [colMap_smul, colMap_in, map_pow, map_neg, map_one]
    congr 2
    exact (hnat _ _ _ _ _ _ _ _ n x).symm
  refine DirectSum.induction_on y ?_ (fun σ x => ?_) (fun y z hy hz => ?_)
  · simp only [map_zero]
  · exact key σ x
  · simp only [map_add, hy, hz]

theorem colMap_hstep (p : ℕ) {a b : ℤ} (k : a = b) (y : HA.flagColumn F (p + 1) a) :
    HA.flagHStep G p k (colMap e (p + 1) a y) = colMap e p b (HA.flagHStep F p k y) := by
  subst k
  exact colMap_horizontal e hnat p a y

omit hnat

/-- The comparison in one total degree. -/
def tot (n : ℤ) : HA.flagSum F n →+ HA.flagSum G n :=
  DirectSum.toAddMonoid fun p : ℕ =>
    (HA.flagSumIn G p n).toAddMonoidHom.comp (colMap e p (n + (p : ℤ)))

theorem tot_in (n : ℤ) (p : ℕ) (y : HA.flagColumn F p (n + (p : ℤ))) :
    tot e n (HA.flagSumIn F p n y) = HA.flagSumIn G p n (colMap e p (n + (p : ℤ)) y) := by
  unfold tot HA.flagSumIn
  rw [DirectSum.lof_eq_of, DirectSum.toAddMonoid_of]
  rfl

theorem tot_in_in (n : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (x : (HA.flagValue F σ).X (n + (p : ℤ))) :
    tot e n (HA.flagSumIn F p n (HA.flagIn F p (n + (p : ℤ)) σ x))
      = HA.flagSumIn G p n (HA.flagIn G p (n + (p : ℤ)) σ
          (cmp e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (n + (p : ℤ)) x)) := by
  rw [tot_in, colMap_in]

@[elab_as_elim]
theorem flagSum_induction {n : ℤ} {P : HA.flagSum F n → Prop} (x : HA.flagSum F n)
    (h0 : P 0) (hadd : ∀ a b, P a → P b → P (a + b))
    (h : ∀ (p : ℕ) (σ : HA.BarFlag S p) (z : (HA.flagValue F σ).X (n + (p : ℤ))),
      P (HA.flagSumIn F p n (HA.flagIn F p (n + (p : ℤ)) σ z))) : P x := by
  refine DirectSum.induction_on x h0 (fun p y => ?_) hadd
  change P (HA.flagSumIn F p n y)
  refine DirectSum.induction_on y ?_ (fun σ z => ?_) (fun a b ha hb => ?_)
  · rw [map_zero]
    exact h0
  · exact h p σ z
  · rw [map_add]
    exact hadd _ _ ha hb

theorem tot_smul (n : ℤ) (r : R) (x : HA.flagSum F n) :
    tot e n (r • x) = algebraMap R T r • tot e n x := by
  refine flagSum_induction x ?_ (fun a b ha hb => ?_) (fun p σ z => ?_)
  · rw [smul_zero, map_zero, smul_zero]
  · rw [smul_add, map_add, map_add, ha, hb, smul_add]
  · rw [← map_smul, ← map_smul, tot_in_in, tot_in_in, cmp_smul, map_smul, map_smul]

include hnat

theorem tot_d (n : ℤ) (x : HA.flagSum F n) :
    HA.flagD G n (tot e n x) = tot e (n + 1) (HA.flagD F n x) := by
  have key : ∀ (p : ℕ) (y : HA.flagColumn F p (n + (p : ℤ))),
      HA.flagD G n (tot e n (HA.flagSumIn F p n y))
        = tot e (n + 1) (HA.flagD F n (HA.flagSumIn F p n y)) := by
    intro p y
    cases p with
    | zero =>
      rw [tot_in, HA.flagD_zero_in, HA.flagD_zero_in, tot_in, colMap_internal]
    | succ p =>
      rw [tot_in, HA.flagD_succ_in, HA.flagD_succ_in, map_add, tot_smul, tot_in, tot_in,
        colMap_hstep e hnat p (HA.flag_succ_eq n p), colMap_internal, map_pow, map_neg,
        map_one]
  refine DirectSum.induction_on x ?_ (fun p y => ?_) (fun a b ha hb => ?_)
  · simp only [map_zero]
  · exact key p y
  · simp only [map_add, ha, hb]

omit hnat

/-- `t ⊗ x ↦ t • tot x`. -/
def totHom (n : ℤ) : T ⊗[R] HA.flagSum F n →ₗ[T] HA.flagSum G n :=
  let f : T →+ HA.flagSum F n →+ HA.flagSum G n :=
    { toFun := fun t => (DistribMulAction.toAddMonoidHom (HA.flagSum G n) t).comp (tot e n)
      map_zero' := by
        refine AddMonoidHom.ext fun x => ?_
        exact zero_smul T (tot e n x)
      map_add' := fun s t => by
        refine AddMonoidHom.ext fun x => ?_
        exact add_smul s t (tot e n x) }
  let g : T ⊗[R] HA.flagSum F n →+ HA.flagSum G n :=
    TensorProduct.liftAddHom f (fun r t x => by
      show (r • t) • tot e n x = t • tot e n (r • x)
      rw [tot_smul, smul_smul, Algebra.smul_def, mul_comm])
  { toFun := g
    map_add' := fun a b => map_add g a b
    map_smul' := fun s z => by
      show g (s • z) = s • g z
      refine TensorProduct.induction_on z ?_ (fun t x => ?_) (fun a b ha hb => ?_)
      · rw [smul_zero, map_zero, smul_zero]
      · rw [TensorProduct.smul_tmul']
        show (s * t) • tot e n x = s • (t • tot e n x)
        exact mul_smul _ _ _
      · rw [smul_add, map_add, map_add, ha, hb, smul_add] }

theorem totHom_tmul (n : ℤ) (t : T) (x : HA.flagSum F n) :
    totHom e n (t ⊗ₜ[R] x) = t • tot e n x := rfl

/-- The inclusion of one summand. -/
def summand (n : ℤ) (p : ℕ) (σ : HA.BarFlag S p) :
    (HA.flagValue F σ).X (n + (p : ℤ)) →ₗ[R] HA.flagSum F n :=
  (HA.flagSumIn F p n).comp (HA.flagIn F p (n + (p : ℤ)) σ)

/-- The inverse comparison. -/
def totInv (n : ℤ) : HA.flagSum G n →ₗ[T] T ⊗[R] HA.flagSum F n :=
  DirectSum.toModule T ℕ (T ⊗[R] HA.flagSum F n) fun p =>
    DirectSum.toModule T (HA.BarFlag S p) (T ⊗[R] HA.flagSum F n) fun σ =>
      (LinearMap.baseChange T (summand (F := F) n p σ)).comp
        (((e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).inv.f (n + (p : ℤ))).hom :
          (HA.flagValue G σ).X (n + (p : ℤ)) →ₗ[T]
            T ⊗[R] ((HA.flagValue F σ).X (n + (p : ℤ))))

theorem totInv_in (n : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (y : (HA.flagValue G σ).X (n + (p : ℤ))) :
    totInv e n (HA.flagSumIn G p n (HA.flagIn G p (n + (p : ℤ)) σ y))
      = LinearMap.baseChange T (summand (F := F) n p σ)
          (((e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).inv.f (n + (p : ℤ))).hom y) := by
  unfold totInv HA.flagSumIn HA.flagIn
  rw [DirectSum.toModule_lof, DirectSum.toModule_lof]
  rfl

theorem totHom_baseChange (n : ℤ) (p : ℕ) (σ : HA.BarFlag S p)
    (z : T ⊗[R] ((HA.flagValue F σ).X (n + (p : ℤ)))) :
    totHom e n (LinearMap.baseChange T (summand (F := F) n p σ) z)
      = HA.flagSumIn G p n (HA.flagIn G p (n + (p : ℤ)) σ
          (((e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).hom.f (n + (p : ℤ))).hom z)) := by
  refine TensorProduct.induction_on z ?_ (fun t x => ?_) (fun a b ha hb => ?_)
  · simp only [map_zero]
  · rw [LinearMap.baseChange_tmul, totHom_tmul]
    show t • tot e n (HA.flagSumIn F p n (HA.flagIn F p (n + (p : ℤ)) σ x)) = _
    rw [tot_in_in]
    have k := hom_tmul e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) (n + (p : ℤ)) t x
    refine Eq.trans ?_ (congrArg (fun y => HA.flagSumIn G p n
      (HA.flagIn G p (n + (p : ℤ)) σ y)) k.symm)
    dsimp only
    rw [map_smul, map_smul]
  · rw [map_add, map_add]
    erw [map_add]
    rw [map_add, map_add, ha, hb]

theorem totHom_totInv (n : ℤ) : (totHom e n).comp (totInv e n) = LinearMap.id := by
  refine DirectSum.linearMap_ext T fun p => DirectSum.linearMap_ext T fun σ =>
    LinearMap.ext fun y => ?_
  show totHom e n (totInv e n (HA.flagSumIn G p n (HA.flagIn G p (n + (p : ℤ)) σ y)))
    = HA.flagSumIn G p n (HA.flagIn G p (n + (p : ℤ)) σ y)
  rw [totInv_in, totHom_baseChange]
  congr 2
  have k := congrArg (fun f => (f.f (n + (p : ℤ))).hom y)
    (e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).inv_hom_id
  exact k

theorem totInv_tot (n : ℤ) (x : HA.flagSum F n) :
    totInv e n (tot e n x) = (1 : T) ⊗ₜ[R] x := by
  refine flagSum_induction x ?_ (fun a b ha hb => ?_) (fun p σ z => ?_)
  · rw [map_zero, map_zero, TensorProduct.tmul_zero]
  · rw [map_add, map_add, ha, hb, TensorProduct.tmul_add]
  · rw [tot_in_in, totInv_in]
    have k := congrArg (fun f => (f.f (n + (p : ℤ))).hom
        ((1 : T) ⊗ₜ[R] z : T ⊗[R] ((HA.flagValue F σ).X (n + (p : ℤ)))))
      (e (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).hom_inv_id
    refine (congrArg (LinearMap.baseChange T (summand (F := F) n p σ)) k).trans ?_
    rfl

theorem totInv_totHom (n : ℤ) : (totInv e n).comp (totHom e n) = LinearMap.id := by
  refine LinearMap.ext fun z => ?_
  show totInv e n (totHom e n z) = z
  refine TensorProduct.induction_on z ?_ (fun t x => ?_) (fun a b ha hb => ?_)
  · simp only [map_zero]
  · rw [totHom_tmul, map_smul, totInv_tot, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · rw [map_add, map_add, ha, hb]

/-- The comparison in one degree, as an isomorphism. -/
def totEquiv (n : ℤ) : (T ⊗[R] HA.flagSum F n) ≃ₗ[T] HA.flagSum G n :=
  LinearEquiv.ofLinear (totHom e n) (totInv e n) (totHom_totInv e n) (totInv_totHom e n)

include hnat

/-- Scalar extension commutes with the homotopy colimit. -/
def totIso : DR.extendComplex T (HA.totalDiagram F) ≅ HA.totalDiagram G :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (totEquiv e n).toModuleIso)
    (by
      intro i j hij
      rw [ComplexShape.up_Rel] at hij
      subst hij
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun (z : T ⊗[R] HA.flagSum F i) => ?_
      show ((HA.totalDiagram G).d i (i + 1)).hom (totHom e i z)
        = totHom e (i + 1) (((DR.extendComplex T (HA.totalDiagram F)).d i (i + 1)).hom z)
      rw [HA.totalDiagram_d]
      refine TensorProduct.induction_on z ?_ (fun t x => ?_) (fun a b ha hb => ?_)
      · simp only [map_zero]
      · have hd : ((DR.extendComplex T (HA.totalDiagram F)).d i (i + 1)).hom (t ⊗ₜ[R] x)
            = (t ⊗ₜ[R] HA.flagD F i x : T ⊗[R] HA.flagSum F (i + 1)) := by
          refine (DR.extendComplex_d_tmul T (HA.totalDiagram F) i (i + 1) t x).trans ?_
          rw [HA.totalDiagram_d]
          rfl
        rw [hd, totHom_tmul, totHom_tmul, map_smul]
        exact congrArg (t • ·) (tot_d e hnat i x)
      · simp only [map_add, ha, hb])

theorem totIso_hom_tmul (n : ℤ) (x : HA.flagSum F n) :
    ((totIso e hnat).hom.f n).hom ((1 : T) ⊗ₜ[R] x : T ⊗[R] HA.flagSum F n) = tot e n x := by
  show totHom e n ((1 : T) ⊗ₜ[R] x) = tot e n x
  rw [totHom_tmul, one_smul]

theorem totIso_hom (n : ℤ) (z : T ⊗[R] HA.flagSum F n) :
    ((totIso e hnat).hom.f n).hom z = totHom e n z := rfl

end General

/-! ## Naturality in the diagrams -/

section Natural
variable {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra R T]
  {S : Type} [PartialOrder S] [Fintype S]
  {F F' : HA.Diagram R S} {G G' : HA.Diagram T S}
  (e : ∀ (a b : S) (h : a ≤ b), DR.extendComplex T (F.obj a b h) ≅ G.obj a b h)
  (e' : ∀ (a b : S) (h : a ≤ b), DR.extendComplex T (F'.obj a b h) ≅ G'.obj a b h)
  (u : HA.DiagramHom F F') (v : HA.DiagramHom G G')
  (huv : ∀ (a b : S) (h : a ≤ b) (n : ℤ) (x : (F.obj a b h).X n),
    cmp e' a b h n (((u.app a b h).f n).hom x) = ((v.app a b h).f n).hom (cmp e a b h n x))

include huv

theorem tot_natural (n : ℤ) (x : HA.flagSum F n) :
    tot e' n (HA.flagSumMap u n x) = HA.flagSumMap v n (tot e n x) := by
  refine flagSum_induction x ?_ (fun a b ha hb => ?_) (fun p σ z => ?_)
  · simp only [map_zero]
  · simp only [map_add, ha, hb]
  · rw [HA.flagSumMap_in, HA.flagColumnMap_in, tot_in_in, tot_in_in, HA.flagSumMap_in,
      HA.flagColumnMap_in]
    congr 2
    exact huv _ _ _ _ z

theorem totIso_natural
    (hnat : ∀ (a b c d : S) (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) (n : ℤ)
      (x : (F.obj a b h).X n),
      cmp e c d i n (((F.map h i l r).f n).hom x) = ((G.map h i l r).f n).hom (cmp e a b h n x))
    (hnat' : ∀ (a b c d : S) (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) (n : ℤ)
      (x : (F'.obj a b h).X n),
      cmp e' c d i n (((F'.map h i l r).f n).hom x)
        = ((G'.map h i l r).f n).hom (cmp e' a b h n x)) :
    DR.extendMap T (HA.totalMap u) ≫ (totIso e' hnat').hom
      = (totIso e hnat).hom ≫ HA.totalMap v := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun (z : T ⊗[R] HA.flagSum F n) => ?_
  show totHom e' n (((DR.extendMap T (HA.totalMap u)).f n).hom z)
    = HA.flagSumMap v n (totHom e n z)
  refine TensorProduct.induction_on z ?_ (fun t x => ?_) (fun a b ha hb => ?_)
  · simp only [map_zero]
  · have hm : ((DR.extendMap T (HA.totalMap u)).f n).hom (t ⊗ₜ[R] x)
        = (t ⊗ₜ[R] HA.flagSumMap u n x : T ⊗[R] HA.flagSum F' n) :=
      DR.extendMap_tmul T (HA.totalMap u) n t x
    rw [hm, totHom_tmul, totHom_tmul, map_smul]
    exact congrArg (t • ·) (tot_natural e e' u v huv n x)
  · simp only [map_add, ha, hb]

end Natural


/-! ## The comparisons of the virtual cochains -/

section Result
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
  {R : Type} [CommRing R] (h : GA.UnitsAt A.lab R)
  {T : Type} [CommRing T] [Algebra R T] (p : PartialVirtualComparison A R T)

theorem scalarImage_add {C : HA.ComplexOf R} {D : HA.ComplexOf T}
    (f : DR.extendComplex T C ⟶ D) (q : ℤ) (x y : C.X q) :
    scalarImage f q (x + y) = scalarImage f q x + scalarImage f q y := by
  unfold scalarImage
  rw [map_add, map_add]

theorem scalarImage_zero {C : HA.ComplexOf R} {D : HA.ComplexOf T}
    (f : DR.extendComplex T C ⟶ D) (q : ℤ) : scalarImage f q (0 : C.X q) = 0 := by
  unfold scalarImage
  rw [map_zero, map_zero]

theorem scalarImage_smul {C : HA.ComplexOf R} {D : HA.ComplexOf T}
    (f : DR.extendComplex T C ⟶ D) (q : ℤ) (r : R) (x : C.X q) :
    scalarImage f q (r • x) = algebraMap R T r • scalarImage f q x := by
  unfold scalarImage DR.coefficientMap
  rw [map_smul]
  exact (map_smul (f.f q).hom (algebraMap R T r)
    ((TensorProduct.mk R T (C.X q) 1) x) ▸
      congrArg (f.f q).hom (algebraMap_smul T r ((TensorProduct.mk R T (C.X q) 1) x)).symm)

theorem castX_castX (C : HA.ComplexOf R) {a b c : ℤ} (k : a = b) (l : b = c) (x : C.X a) :
    HA.castX C l (HA.castX C k x) = HA.castX C (k.trans l) x := by
  subst k
  subst l
  simp [HA.castX]

theorem castX_self (C : HA.ComplexOf R) {a : ℤ} (k : a = a) (x : C.X a) : HA.castX C k x = x := by
  simp [HA.castX]

def relE (K : KSet X) (a b : Finset ι) (hab : a ≤ b) :
    DR.extendComplex T ((relDiagram A R h K).obj a b hab) ≅
      (relDiagram A T (unitsAt_map R T A.lab h) K).obj a b hab :=
  p.rel a b K

def absE (K : KSet X) (a b : Finset ι) (hab : a ≤ b) :
    DR.extendComplex T ((absDiagram A R h K).obj a b hab) ≅
      (absDiagram A T (unitsAt_map R T A.lab h) K).obj a b hab :=
  p.abs a b K

/-- A square of chain maps under `extendComplex`, evaluated on `1 ⊗ x`. -/
theorem square_apply {C C' : HA.ComplexOf R} {D D' : HA.ComplexOf T}
    (α : C ⟶ C') (β : D ⟶ D') (f : DR.extendComplex T C ⟶ D) (f' : DR.extendComplex T C' ⟶ D')
    (sq : DR.extendMap T α ≫ f' = f ≫ β) (n : ℤ) (x : C.X n) :
    (f'.f n).hom ((1 : T) ⊗ₜ[R] ((α.f n).hom x) : T ⊗[R] (C'.X n))
      = (β.f n).hom ((f.f n).hom ((1 : T) ⊗ₜ[R] x : T ⊗[R] (C.X n))) := by
  have k := congrArg (fun g => (g.f n).hom ((1 : T) ⊗ₜ[R] x : T ⊗[R] (C.X n))) sq
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply] at k
  refine Eq.trans (congrArg (f'.f n).hom ?_) k
  exact (DR.extendMap_tmul T α n 1 x).symm

theorem relNat (K : KSet X) (a b c c' : Finset ι) (hab : a ≤ b) (i : c ≤ c') (l : a ≤ c)
    (r : c' ≤ b) (n : ℤ) (x : ((relDiagram A R h K).obj a b hab).X n) :
    cmp (relE h p K) c c' i n ((((relDiagram A R h K).map hab i l r).f n).hom x)
      = (((relDiagram A T (unitsAt_map R T A.lab h) K).map hab i l r).f n).hom
          (cmp (relE h p K) a b hab n x) := by
  have e1 : (((relDiagram A R h K).map hab i l r).f n).hom x
      = transitionWeight A.lab R h b c' • (((relTransfer A R a b l i r).app K).f n).hom x := rfl
  have e2 : ∀ y, (((relDiagram A T (unitsAt_map R T A.lab h) K).map hab i l r).f n).hom y
      = transitionWeight A.lab T (unitsAt_map R T A.lab h) b c'
          • (((relTransfer A T a b l i r).app K).f n).hom y := fun y => rfl
  rw [e1, cmp_smul, e2, transitionWeight_map R T A.lab h b c']
  refine congrArg _ ?_
  exact square_apply ((relTransfer A R a b l i r).app K) ((relTransfer A T a b l i r).app K)
    (p.rel a b K).hom (p.rel c c' K).hom (p.rel_transfer a b c c' l i r K) n x

theorem absNat (K : KSet X) (a b c c' : Finset ι) (hab : a ≤ b) (i : c ≤ c') (l : a ≤ c)
    (r : c' ≤ b) (n : ℤ) (x : ((absDiagram A R h K).obj a b hab).X n) :
    cmp (absE h p K) c c' i n ((((absDiagram A R h K).map hab i l r).f n).hom x)
      = (((absDiagram A T (unitsAt_map R T A.lab h) K).map hab i l r).f n).hom
          (cmp (absE h p K) a b hab n x) := by
  have e1 : (((absDiagram A R h K).map hab i l r).f n).hom x
      = transitionWeight A.lab R h b c' • (((absTransfer A R a b l i r).app K).f n).hom x := rfl
  have e2 : ∀ y, (((absDiagram A T (unitsAt_map R T A.lab h) K).map hab i l r).f n).hom y
      = transitionWeight A.lab T (unitsAt_map R T A.lab h) b c'
          • (((absTransfer A T a b l i r).app K).f n).hom y := fun y => rfl
  rw [e1, cmp_smul, e2, transitionWeight_map R T A.lab h b c']
  refine congrArg _ ?_
  exact square_apply ((absTransfer A R a b l i r).app K) ((absTransfer A T a b l i r).app K)
    (p.abs a b K).hom (p.abs c c' K).hom (p.abs_transfer a b c c' l i r K) n x

def virtRelIso (K : KSet X) :
    DR.extendComplex T ((virtualRel A R h).obj K) ≅
      (virtualRel A T (unitsAt_map R T A.lab h)).obj K :=
  totIso (relE h p K) (relNat h p K)

def virtAbsIso (K : KSet X) :
    DR.extendComplex T ((virtualAbs A R h).obj K) ≅
      (virtualAbs A T (unitsAt_map R T A.lab h)).obj K :=
  totIso (absE h p K) (absNat h p K)

theorem virtRel_image (K : KSet X) (n : ℤ) (x : HA.flagSum (relDiagram A R h K) n) :
    scalarImage (virtRelIso h p K).hom n x = tot (relE h p K) n x :=
  totIso_hom_tmul (relE h p K) (relNat h p K) n x

theorem virtAbs_image (K : KSet X) (n : ℤ) (x : HA.flagSum (absDiagram A R h K) n) :
    scalarImage (virtAbsIso h p K).hom n x = tot (absE h p K) n x :=
  totIso_hom_tmul (absE h p K) (absNat h p K) n x

theorem virtual_push (q : ℤ) (x : ((virtualRel A R h).obj (fullSupport X)).X (d + q)) :
    scalarImage (p.obsIso Finset.univ).hom q (((virtualPush A R h).f q).hom x) =
      ((virtualPush A T (unitsAt_map R T A.lab h)).f q).hom
        (scalarImage (virtRelIso h p (fullSupport X)).hom (d + q) x) := by
  rw [virtRel_image]
  refine flagSum_induction (F := relDiagram A R h (fullSupport X)) (n := d + q) x ?_
    (fun a b ha hb => ?_) (fun r σ z => ?_)
  · erw [map_zero, map_zero]
    exact scalarImage_zero _ _
  · erw [map_add, map_add, map_add]
    rw [scalarImage_add, ha, hb]
  · rw [tot_in_in]
    cases r with
    | zero =>
      obtain ⟨I, rfl⟩ : ∃ I, σ = HA.vertexFlag I :=
        ⟨σ 0, DFunLike.ext _ _ fun i => by rw [Fin.eq_zero i]; rfl⟩
      have k : d + q + ((0 : ℕ) : ℤ) = d + q := by simp
      let F := relDiagram A R h (fullSupport X)
      let G := relDiagram A T (unitsAt_map R T A.lab h) (fullSupport X)
      let w : (F.obj I I le_rfl).X (d + q) := HA.castX (F.obj I I le_rfl) k z
      have hz : HA.flagSumIn F 0 (d + q) (HA.flagIn F 0 _ (HA.vertexFlag I) z)
          = HA.vertexInclAux F I (d + q) w := by
        have hc : HA.castX (F.obj I I le_rfl) k.symm w = z :=
          (castX_castX _ k k.symm z).trans (castX_self _ _ z)
        exact (congrArg (fun y => HA.flagSumIn F 0 (d + q)
          (HA.flagIn F 0 _ (HA.vertexFlag I) y)) hc).symm
      let c := cmp (relE h p (fullSupport X)) I I le_rfl (d + q + ((0 : ℕ) : ℤ)) z
      have hz' : HA.flagSumIn G 0 (d + q) (HA.flagIn G 0 _ (HA.vertexFlag I) c)
          = HA.vertexInclAux G I (d + q) (HA.castX (G.obj I I le_rfl) k c) := by
        have hc : HA.castX (G.obj I I le_rfl) k.symm (HA.castX (G.obj I I le_rfl) k c) = c :=
          (castX_castX _ k k.symm c).trans (castX_self _ _ c)
        exact (congrArg (fun y => HA.flagSumIn G 0 (d + q)
          (HA.flagIn G 0 _ (HA.vertexFlag I) y)) hc).symm
      have hcw : HA.castX (G.obj I I le_rfl) k c
          = cmp (relE h p (fullSupport X)) I I le_rfl (d + q) w := by
        have aux : ∀ (m : ℤ) (l : d + q + ((0 : ℕ) : ℤ) = m),
            HA.castX (G.obj I I le_rfl) l c
              = cmp (relE h p (fullSupport X)) I I le_rfl m (HA.castX (F.obj I I le_rfl) l z) := by
          intro m l
          subst l
          rw [castX_self, castX_self]
        exact aux _ k
      have hv : ∀ (y : ((partialRel A R I I).obj (fullSupport X)).X (d + q)),
          ((virtualPush A R h).f q).hom (HA.vertexInclAux F I (d + q) y)
            = transitionWeight A.lab R h I ∅ • ((partialPush A R I I).f q).hom y := fun y =>
        congrArg (fun f => (f.f q).hom y) (virtualPush_vertex A R h I)
      have hv' : ∀ (y : ((partialRel A T I I).obj (fullSupport X)).X (d + q)),
          ((virtualPush A T (unitsAt_map R T A.lab h)).f q).hom (HA.vertexInclAux G I (d + q) y)
            = transitionWeight A.lab T (unitsAt_map R T A.lab h) I ∅
              • ((partialPush A T I I).f q).hom y := fun y =>
        congrArg (fun f => (f.f q).hom y) (virtualPush_vertex A T (unitsAt_map R T A.lab h) I)
      refine Eq.trans (congrArg (fun y => scalarImage (p.obsIso Finset.univ).hom q
        (((virtualPush A R h).f q).hom y)) hz) ?_
      refine Eq.trans (congrArg (fun y => scalarImage (p.obsIso Finset.univ).hom q y) (hv w)) ?_
      refine Eq.trans (scalarImage_smul _ _ _ _) ?_
      rw [transitionWeight_map R T A.lab h I ∅]
      refine Eq.trans ?_ (congrArg (fun y =>
        ((virtualPush A T (unitsAt_map R T A.lab h)).f q).hom y) hz').symm
      refine Eq.trans ?_ (hv' _).symm
      refine congrArg _ ?_
      rw [hcw]
      exact p.partial_push I I q w
    | succ r =>
      erw [virtualPush_positive A R h q r, virtualPush_positive A T (unitsAt_map R T A.lab h) q r]
      exact scalarImage_zero _ _

def comparison : VirtualComparison A R h T where
  orient := p.orient
  obsIso := p.obsIso
  obsIso_formula := p.obsIso_formula
  rel := p.rel
  rel_formula := p.rel_formula
  bd := p.bd
  bd_formula := p.bd_formula
  abs := p.abs
  abs_formula := p.abs_formula
  virtRel := virtRelIso h p
  virtRel_formula K q r σ x := by
    refine (virtRel_image h p K q _).trans ?_
    exact tot_in_in (relE h p K) q r σ x
  virtAbs := virtAbsIso h p
  virtAbs_formula K q r σ x := by
    refine (virtAbs_image h p K q _).trans ?_
    exact tot_in_in (absE h p K) q r σ x
  rel_res := p.rel_res
  bd_res := p.bd_res
  abs_res := p.abs_res
  virtRel_res K L k :=
    totIso_natural (relE h p K) (relE h p L) (relDiagramRes A R h K L k)
      (relDiagramRes A T (unitsAt_map R T A.lab h) K L k)
      (fun a b _ n x => square_apply ((partialRel A R a b).res K L k)
        ((partialRel A T a b).res K L k) (p.rel a b K).hom (p.rel a b L).hom
        (p.rel_res a b K L k) n x)
      (relNat h p K) (relNat h p L)
  virtAbs_res K L k :=
    totIso_natural (absE h p K) (absE h p L) (absDiagramRes A R h K L k)
      (absDiagramRes A T (unitsAt_map R T A.lab h) K L k)
      (fun a b _ n x => square_apply ((partialAbs A R a b).res K L k)
        ((partialAbs A T a b).res K L k) (p.abs a b K).hom (p.abs a b L).hom
        (p.abs_res a b K L k) n x)
      (absNat h p K) (absNat h p L)
  rel_transfer := p.rel_transfer
  abs_transfer := p.abs_transfer
  bd_transfer := p.bd_transfer
  boundary_arrow := p.boundary_arrow
  partial_incl := p.partial_incl
  virtual_incl K :=
    totIso_natural (relE h p K) (absE h p K) (inclDiagramHom A R h K)
      (inclDiagramHom A T (unitsAt_map R T A.lab h) K)
      (fun a b _ n x => square_apply ((partialIncl A R a b).app K)
        ((partialIncl A T a b).app K) (p.rel a b K).hom (p.abs a b K).hom
        (p.partial_incl a b K) n x)
      (relNat h p K) (absNat h p K)
  partial_push := p.partial_push
  virtual_push := virtual_push h p

end Result

end ImplicitAtlas.Full.VA.XPBaseChangeHocolim

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Hocolim
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA

theorem proved : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type}
    [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R]
    (h : GA.UnitsAt A.lab R) (T : Type) [CommRing T] [Algebra R T]
    (p : PartialVirtualComparison A R T),
    ∃ b : VirtualComparison A R h T, b.toPartial = p := by
  intro X _ _ _ ι _ _ d A R _ h T _ _ p
  refine ⟨ImplicitAtlas.Full.VA.XPBaseChangeHocolim.comparison h p, ?_⟩
  cases p
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Hocolim
end
