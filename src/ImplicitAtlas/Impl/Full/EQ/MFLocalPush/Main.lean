import ImplicitAtlas.Impl.Full.EQ.MFPairModel.Main
import ImplicitAtlas.Impl.Full.VA.GlobalObstructionPush.RawPush

/-!
# The weighted obstruction projection for relative MF chains
Pardon (4.2.7), (4.2.12), (8.7.23)–(8.7.25), (A.7.1).

Only vertex lifts require a choice of common order. For an interval, composing
the existing transfer with a vertex lift determines the map on representatives.
-/
open CategoryTheory
open scoped Classical TensorProduct DirectSum

noncomputable section
namespace ImplicitAtlas.Full.EQ.MFLocalPush
open MFChainOps VA

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1400000

/-! Generator calculations adapted from MFAtlasAssembly.Main. -/
section InducedLaws

variable {I A X V W : Type} [TopologicalSpace X] [TopologicalSpace V] [TopologicalSpace W]
  {Y : MFSet I} {T : Set X} {U : Set V} {S : Set W} {R : Type} [CommRing R]

private def postGen (f : C(X, V)) (g : AugmentedGen Y A X) : AugmentedGen Y A V :=
  ⟨g.i, g.k, fun x => f (g.f x), f.continuous.comp g.cont⟩

private theorem post_augGen (f : C(X, V)) (n : ℕ) (g : AugmentedGen Y A X)
    (x : AugmentedOr Y A X g) :
    mfPostcompose Y A f n (augGen n g x) = augGen n (postGen f g) x := by
  by_cases hg : AugmentedGen.degree Y A g = n
  · rw [augGen_of_degree hg, augGen_of_degree (g := postGen f g) hg]
    unfold mfPostcompose
    rw [DirectSum.toModule_lof]
    rfl
  · rw [augGen_of_ne hg, augGen_of_ne (g := postGen f g) hg, map_zero]

private theorem post_comp (Y : MFSet I) (A : Type) (f : C(X, V)) (p : C(V, W)) (n : ℕ) :
    mfPostcompose Y A (p.comp f) n =
      (mfPostcompose Y A p n).comp (mfPostcompose Y A f n) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, post_augGen, post_augGen, post_augGen]
  rfl

private theorem induced_comp (M : MFPairModel Y A T R) (N : MFPairModel Y A U R)
    (P : MFPairModel Y A S R) {f : C(X, V)} {p : C(V, W)} {g : M.C ⟶ N.C} {q : N.C ⟶ P.C}
    (hg : M.Induced N f g) (hq : N.Induced P p q) :
    M.Induced P (p.comp f) (g ≫ q) := by
  intro n r x
  have h : (g.f n).hom ((M.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A T n).mkQ x)) =
      (N.rep n).symm (r ⊗ₜ[ℤ] (mfPairSupported Y A U n).mkQ (mfPostcompose Y A f n x)) := by
    apply (N.rep n).injective
    rw [LinearEquiv.apply_symm_apply, hg n r x]
  change P.rep n ((q.f n).hom ((g.f n).hom _)) = _
  rw [h, hq n, post_comp, LinearMap.comp_apply]

/-- Equality of the space maps suffices to compare two already constructed lifts.
This avoids having to choose new lifts for every composite. -/
private theorem induced_ext {M : MFPairModel Y A T R} {N : MFPairModel Y A U R}
    {f p : C(X, V)} {g q : M.C ⟶ N.C}
    (hg : M.Induced N f g) (hq : M.Induced N p q) (he : ∀ x, f x = p x) : g = q := by
  cases ContinuousMap.ext he
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := (M.rep n).symm.surjective y
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul r w =>
    obtain ⟨x, rfl⟩ := (mfPairSupported Y A T n).mkQ_surjective w
    exact (N.rep n).injective ((hg n r x).trans (hq n r x).symm)
  | add z w hz hw => rw [map_add, map_add, map_add, hz, hw]

end InducedLaws

/-! Descent on a shifted interval totalization. Adapted from
VA.GlobalObstructionPush.RawPush, allowing arbitrary diagram objects. -/
section Descent
variable {R S : Type} [CommRing R] [PartialOrder S] [Fintype S]
  {d : ℤ} {Z : HA.ComplexOf R} (D : HA.Diagram R S)
  (v : ∀ U, Offset.translate d (D.obj U U le_rfl) ⟶ Z)

/-- The two sides of an edge agree because the image is independent of the
intermediate vertex. We choose the right endpoint as the common value. -/
private def Coherent : Prop :=
  ∀ {U V W : S} (h : U ≤ V) (a : U ≤ W) (c : W ≤ V),
    Offset.translateMap d (D.map h le_rfl a c) ≫ v W =
      Offset.translateMap d (D.map h le_rfl h le_rfl) ≫ v V

/-- The projection on the vertex column, in total degree `d + q`. -/
private def columnZero (q m : ℤ) (hm : m = d + q) :
    HA.flagColumn D 0 (m + ((0 : ℕ) : ℤ)) →ₗ[R]
      Z.X q :=
  columnDesc D 0 (m + ((0 : ℕ) : ℤ)) fun σ =>
    ((v (σ 0)).f q).hom ∘ₗ
      HA.castX (HA.flagValue D σ)
        (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp)

private theorem columnZero_in (q m : ℤ) (hm : m = d + q) (σ : HA.BarFlag S 0)
    (z : (HA.flagValue D σ).X (m + ((0 : ℕ) : ℤ))) :
    columnZero D v q m hm (HA.flagIn D 0 _ σ z) =
      ((v (σ 0)).f q).hom
        (HA.castX (HA.flagValue D σ)
          (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp) z) :=
  columnDesc_in _ _ _ _ σ z

/-- The projection from total degree `d + q`: column `0` only. -/
private def descLin (q m : ℤ) (hm : m = d + q) :
    HA.flagSum D m →ₗ[R]
      Z.X q :=
  DirectSum.toModule R ℕ _ fun p => match p with
    | 0 => columnZero D v q m hm
    | _ + 1 => 0

private theorem descLin_zero (q m : ℤ) (hm : m = d + q)
    (y : HA.flagColumn D 0 (m + ((0 : ℕ) : ℤ))) :
    descLin D v q m hm (HA.flagSumIn D 0 m y) =
      columnZero D v q m hm y := by
  simp only [descLin, HA.flagSumIn, DirectSum.toModule_lof]

private theorem descLin_succ (q m : ℤ) (hm : m = d + q) (p : ℕ)
    (y : HA.flagColumn D (p+1) (m + ((p+1 : ℕ) : ℤ))) :
    descLin D v q m hm (HA.flagSumIn D (p+1) m y) = 0 := by
  simp only [descLin, HA.flagSumIn, DirectSum.toModule_lof, LinearMap.zero_apply]

/-- The projection commutes with the internal differential on the vertex column. -/
private theorem desc_internal (q m n : ℤ) (hm : m = d + q) (hn : n = d + (q+1))
    (σ : HA.BarFlag S 0)
    (z : (HA.flagValue D σ).X (m + ((0 : ℕ) : ℤ))) :
    Z.d q (q+1)
        (((v (σ 0)).f q).hom
          (HA.castX (HA.flagValue D σ)
            (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp) z)) =
      ((v (σ 0)).f (q+1)).hom
        (HA.castX (HA.flagValue D σ)
          (show n + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hn]; simp)
          ((HA.flagValue D σ).d
            (m + ((0 : ℕ) : ℤ)) (n + ((0 : ℕ) : ℤ)) z)) := by
  have hcomm := (v (σ 0)).comm q (q+1)
  have h1 := congrArg (fun f => f.hom
    (HA.castX (HA.flagValue D σ)
      (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp) z)) hcomm
  have h2 := HA.castX_d (HA.flagValue D σ)
    (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp)
    (show n + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hn]; simp) z
  exact h1.trans (congrArg (fun w =>
    ((v (σ 0)).f (q+1)).hom w) h2)

variable [DecidableEq S]

/-- Each face of a strict edge has the same projection to the right vertex. -/
private theorem desc_face (hv : Coherent D v) (q m : ℤ) (hm : m = d + (q+1)) (σ : HA.BarFlag S 1)
    (i : Fin 2)
    (z : (HA.flagValue D σ).X (m + ((0 : ℕ) : ℤ))) :
    columnZero D v (q+1) m hm
        (HA.flagIn D 0 _ (HA.flagFace σ i)
          ((HA.flagFaceMap D σ i).f _ z)) =
      ((Offset.translateMap d (D.map (σ.monotone (Fin.zero_le (Fin.last 1))) le_rfl
          (σ.monotone (Fin.zero_le (Fin.last 1))) le_rfl) ≫ v (σ (Fin.last 1))).f (q+1)).hom
        (HA.castX (HA.flagValue D σ)
          (show m + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hm]; simp) z) := by
  rw [columnZero_in]
  have hcast := HA.castX_app (HA.flagFaceMap D σ i)
    (show m + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hm]; simp) z
  refine (congrArg (fun w => ((v ((HA.flagFace σ i) 0)).f (q+1)).hom w) hcast.symm).trans ?_
  exact congrArg (fun f => (f.f (q+1)).hom
      (HA.castX (HA.flagValue D σ) (show m + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hm]; simp) z))
    (hv (σ.monotone (Fin.zero_le (Fin.last 1)))
      (σ.monotone (Fin.zero_le (i.succAbove 0))) (σ.monotone (Fin.le_last (i.succAbove 0))))

/-- The two faces of a strict edge cancel. -/
private theorem desc_horizontal (hv : Coherent D v) (q m : ℤ) (hm : m = d + (q+1)) (b : ℤ)
    (hb : b = m + ((0 : ℕ) : ℤ)) (σ : HA.BarFlag S 1)
    (z : (HA.flagValue D σ).X b) :
    columnZero D v (q+1) m hm
      (cast (congrArg (HA.flagColumn D 0) hb)
        (HA.flagHorizontal D 0 b
          (HA.flagIn D 1 b σ z))) = 0 := by
  subst hb
  change columnZero D v (q+1) m hm
    (HA.flagHorizontal D 0 _
      (HA.flagIn D 1 _ σ z)) = 0
  rw [HA.flagHorizontal_in, Fin.sum_univ_two, map_add, map_smul, map_smul,
    desc_face D v hv q m hm σ 0 z, desc_face D v hv q m hm σ 1 z]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    add_neg_cancel]

private theorem desc_comm_zero (q m : ℤ) (hm : m = d + q) (hn : m + 1 = d + (q+1))
    (σ : HA.BarFlag S 0)
    (z : (HA.flagValue D σ).X (m + ((0 : ℕ) : ℤ))) :
    Z.d q (q+1)
        (descLin D v q m hm (HA.flagSumIn D 0 m
          (HA.flagIn D 0 _ σ z))) =
      descLin D v (q+1) (m+1) hn (HA.flagD D m
        (HA.flagSumIn D 0 m
          (HA.flagIn D 0 _ σ z))) := by
  rw [descLin_zero, columnZero_in, HA.flagD_zero_in, HA.flagInternal_in,
    descLin_zero, columnZero_in]
  exact desc_internal D v q m (m+1) hm hn σ z

private theorem desc_comm_one (hv : Coherent D v) (q m : ℤ) (hm : m = d + q) (hn : m + 1 = d + (q+1))
    (σ : HA.BarFlag S 1)
    (z : (HA.flagValue D σ).X (m + ((0+1 : ℕ) : ℤ))) :
    Z.d q (q+1)
        (descLin D v q m hm (HA.flagSumIn D (0+1) m
          (HA.flagIn D (0+1) _ σ z))) =
      descLin D v (q+1) (m+1) hn (HA.flagD D m
        (HA.flagSumIn D (0+1) m
          (HA.flagIn D (0+1) _ σ z))) := by
  rw [descLin_succ, map_zero, HA.flagD_succ_in, map_add, map_smul, descLin_succ,
    smul_zero, add_zero, descLin_zero, HA.flagHStep_apply]
  exact (desc_horizontal D v hv q (m+1) hn _ (HA.flag_succ_eq m 0) σ z).symm

private theorem desc_comm_two (q m : ℤ) (hm : m = d + q) (hn : m + 1 = d + (q+1)) (p : ℕ)
    (y : HA.flagColumn D (p+1+1)
      (m + ((p+1+1 : ℕ) : ℤ))) :
    Z.d q (q+1)
        (descLin D v q m hm
          (HA.flagSumIn D (p+1+1) m y)) =
      descLin D v (q+1) (m+1) hn (HA.flagD D m
        (HA.flagSumIn D (p+1+1) m y)) := by
  simp only [HA.flagD_succ_in, map_add, map_smul, descLin_succ, map_zero, smul_zero,
    add_zero]

/-- The chain-map identity of the projection on the total differential. -/
private theorem desc_comm (hv : Coherent D v) (q m : ℤ) (hm : m = d + q) (hn : m + 1 = d + (q+1))
    (x : HA.flagSum D m) :
    Z.d q (q+1) (descLin D v q m hm x) =
      descLin D v (q+1) (m+1) hn (HA.flagD D m x) := by
  refine flagSum_induction D m
    (P := fun x => Z.d q (q+1) (descLin D v q m hm x) =
      descLin D v (q+1) (m+1) hn (HA.flagD D m x))
    ?_ ?_ ?_ x
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro p σ z
    match p, σ, z with
    | 0, σ, z => exact desc_comm_zero D v q m hm hn σ z
    | 1, σ, z => exact desc_comm_one D v hv q m hm hn σ z
    | p + 2, σ, z => exact desc_comm_two D v q m hm hn p _

private theorem desc_total (hv : Coherent D v) (q m n : ℤ) (hm : m = d + q) (hn : n = d + (q+1))
    (x : HA.flagSum D m) :
    Z.d q (q+1) (descLin D v q m hm x) =
      descLin D v (q+1) n hn
        ((HA.totalDiagram D).d m n x) := by
  have hmn : n = m + 1 := by omega
  subst hmn
  rw [HA.totalDiagram_d]
  exact desc_comm D v hv q m hm hn x

/-- Descend the compatible family to the total complex. -/
private def desc (hv : Coherent D v) :
    Offset.translate d (HA.totalDiagram D) ⟶
      Z where
  f q := ModuleCat.ofHom (descLin D v q (d+q) rfl)
  comm' q r hqr := by
    rw [ComplexShape.up_Rel] at hqr
    subst hqr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact desc_total D v hv q (d+q) (d+(q+1)) rfl rfl x

/-- Recover the prescribed map on each vertex. -/
private theorem desc_vertex (hv : Coherent D v) (I : S) :
    Offset.translateMap d (HA.vertexIncl D I) ≫ desc D v hv =
      v I := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change descLin D v q (d+q) rfl
      (HA.vertexInclAux D I (d+q) x) =
    ((v I).f q).hom x
  unfold HA.vertexInclAux
  rw [LinearMap.comp_apply, LinearMap.comp_apply, descLin_zero, columnZero_in]
  have key : ∀ (b : ℤ) (e : d+q = b) (e' : b = d+q),
      HA.castX (HA.flagValue D (HA.vertexFlag I)) e'
        (HA.castX (HA.flagValue D (HA.vertexFlag I)) e x) = x := by
    intro b e e'
    subst e
    simp [HA.castX]
  exact congrArg (fun w => ((v I).f q).hom w) (key _ _ _)

/-- The descended map vanishes on every column of positive length. -/
private theorem desc_positive (hv : Coherent D v) (q : ℤ) (p : ℕ)
    (x : HA.flagColumn D (p+1) (d+q+((p+1 : ℕ) : ℤ))) :
    (desc D v hv).f q
      (HA.flagSumIn D (p+1) (d+q) x) = 0 :=
  descLin_succ D v q (d+q) rfl p x
end Descent

/-- Use both coordinate isomorphisms when transporting a weighted arrow. -/
private theorem through_iso {R : Type} [CommRing R] (d m : ℤ)
    {C B E : ChainComplex (ModuleCat.{0} R) ℕ}
    {K L : HA.ComplexOf R} (t : K ⟶ L)
    (e : K ≅ (HA.regradeFunctor R (d+m)).obj C)
    (e' : L ≅ (HA.regradeFunctor R (d+m)).obj B)
    (f : C ⟶ B) (g : B ⟶ E) (w z : R)
    (ht : e.inv ≫ t ≫ e'.hom = w • (HA.regradeFunctor R (d+m)).map f) :
    Offset.translateMap d t ≫ (z • (Offset.translateMap d e'.hom ≫ Offset.map d m g)) =
      (w*z) • (Offset.translateMap d e.hom ≫ Offset.map d m (f ≫ g)) := by
  have he := congrArg (fun u => e.hom ≫ u) ht
  dsimp only at he
  rw [Iso.hom_inv_id_assoc, Linear.comp_smul] at he
  have hc : ∀ {K L N : HA.ComplexOf R} (a : K ⟶ L) (b : L ⟶ N),
      Offset.translateMap d a ≫ Offset.translateMap d b = Offset.translateMap d (a ≫ b) :=
    fun _ _ => rfl
  have hs : ∀ {K L : HA.ComplexOf R} (a : K ⟶ L),
      Offset.translateMap d (w • a) = w • Offset.translateMap d a := by
    intro K L a
    apply HomologicalComplex.Hom.ext
    rfl
  rw [Linear.comp_smul, ← Category.assoc, hc, he, hs, Linear.smul_comp,
    ← hc, Category.assoc, Offset.map_precomp, smul_smul, mul_comm z w]

section Projection
variable {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
  {Y : MFSet I} {Jdx R : Type} [CommRing R] {units : GA.UnitsAt A.lab R}
  (M : MFAtlasAssembly A Y Jdx R units)
  (O : MFObstructionModel Y Jdx R A.lab Finset.univ)
  (raw : ∀ U, (M.term U U).rel.C ⟶ O.raw.C)
  (eqv : ∀ U g, (M.term U U).act g ≫ raw U = raw U ≫ O.act g)

private theorem equivariant
    (hr : ∀ U, (M.term U U).rel.Induced O.raw (obstructionProj A U U) (raw U))
    (U : Finset ι) (g : GA.Gamma A.lab Finset.univ) :
    (M.term U U).act g ≫ raw U = raw U ≫ O.act g :=
  induced_ext (induced_comp _ _ _ ((M.term U U).act_eq g) (hr U))
    (induced_comp _ _ _ (hr U) (O.act_eq g)) (deformAct_vec A U U g)

private def vertex (U : Finset ι) :
    Offset.translate d (M.relDiag.obj U U le_rfl) ⟶ O.cx :=
  transitionWeight A.lab R units U ∅ •
    (Offset.translateMap d (M.relIso U U le_rfl).hom ≫
      Offset.map d (GA.dimE A.lab Finset.univ : ℤ)
        (fixedMap R A.lab Finset.univ _ (M.term U U).act _ O.act (raw U) (eqv U)))

/-- After crossing either endpoint the scalar is determined by V alone. -/
private theorem through_vertex {U V W : Finset ι} (h : U ≤ V) (a : U ≤ W) (c : W ≤ V) :
    Offset.translateMap d (M.relDiag.map h le_rfl a c) ≫ vertex M O raw eqv W =
      transitionWeight A.lab R units V ∅ •
        (Offset.translateMap d (M.relIso U V h).hom ≫
          Offset.map d (GA.dimE A.lab Finset.univ : ℤ)
            (fixedMap R A.lab Finset.univ _ (M.term U V).act _ (M.term W W).act
                (M.rawTransfer a (Finset.Subset.refl W) c)
                (M.transfer_comm a (Finset.Subset.refl W) c) ≫
              fixedMap R A.lab Finset.univ _ (M.term W W).act _ O.act (raw W) (eqv W))) := by
  unfold vertex
  rw [through_iso d (GA.dimE A.lab Finset.univ : ℤ) _ (M.relIso U V h)
    (M.relIso W W le_rfl) _ _ _ _ (M.transfer_eq h a le_rfl c),
    transitionWeight_comp A.lab R units ∅ W V (Finset.empty_subset _) c]

/-- The map from an interval through any vertex is induced by projecting
the same vector coordinate. Its source need not have the target's order. -/
private theorem coherent_vertex
    (hr : ∀ U, (M.term U U).rel.Induced O.raw (obstructionProj A U U) (raw U)) :
    Coherent M.relDiag (vertex M O raw eqv) := by
  intro U V W h a c
  rw [through_vertex, through_vertex, fixedMap_comp, fixedMap_comp]
  apply congrArg
  apply congrArg
  apply congrArg
  apply RelativePartial.fixedCongr
  exact induced_ext
    (induced_comp _ _ _ (M.rawTransfer_eq a (Finset.Subset.refl W) c) (hr W))
    (induced_comp _ _ _ (M.rawTransfer_eq h (Finset.Subset.refl V) (Finset.Subset.refl V)) (hr V))
    (fun x => (deformMap_vec A U V a (Finset.Subset.refl W) c x).trans
      (deformMap_vec A U V h (Finset.Subset.refl V) (Finset.Subset.refl V) x).symm)

end Projection

/-- The normalized obstruction projection on the relative MF total complex,
assuming order agreement only at the vertices. -/
theorem exists_local_push
    {I X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} {A : GA.Atlas X ι d}
    {Y : MFSet I} {Jdx R : Type} [CommRing R] {units : GA.UnitsAt A.lab R}
    (M : MFAtlasAssembly A Y Jdx R units)
    (O : MFObstructionModel Y Jdx R A.lab Finset.univ)
    (hord : ∀ U : Finset ι, (M.term U U).rel.horiz.indexOrder = O.raw.horiz.indexOrder) :
    Nonempty (MFLocalPush M O) := by
  choose raw hr using fun U => (MFPair.existsUnique_induced (M.term U U).rel O.raw (hord U)
    (obstructionProj A U U) (obstructionProj_mapsTo A U U)).exists
  let eqv := equivariant M O raw hr
  let v := vertex M O raw eqv
  have hv : Coherent M.relDiag v := coherent_vertex M O raw eqv hr
  exact ⟨⟨raw, hr, eqv, desc M.relDiag v hv, desc_vertex M.relDiag v hv,
    fun p q => desc_positive M.relDiag v hv q p⟩⟩

end ImplicitAtlas.Full.EQ.MFLocalPush
end
