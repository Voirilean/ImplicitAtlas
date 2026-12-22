import ImplicitAtlas.Specs.Full.HA.IntervalTotalization

/-!
Pardon, arXiv:1309.2370v6, Definition A.7.2.

Right tensoring a homotopy colimit with a fixed complex.  A compatible family of chain
maps `F_{ab} ⊗ V ⟶ G_{e a, e b}` along an order embedding `e` of the indexing posets
induces a chain map `hocolim F ⊗ V ⟶ hocolim G`: the flag `σ` goes to `e ∘ σ` and no
further sign occurs, since the factor `V` always stays on the right.
-/
open CategoryTheory
open scoped Classical TensorProduct DirectSum
noncomputable section
namespace ImplicitAtlas.Full.VA.VirtualExtension

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

theorem shiftSign_add_natCast (i : ℤ) (m : ℕ) :
    HA.shiftSign R (i + (m : ℤ)) = HA.shiftSign R i * (-1 : R) ^ m := by
  induction m with
  | zero => rw [Nat.cast_zero, add_zero, pow_zero, mul_one]
  | succ m ih =>
    rw [Nat.cast_succ, ← add_assoc, HA.shiftSign_succ, ih, pow_succ, mul_neg, mul_one, mul_neg]

/-- The differential of a tensor summand, between arbitrary names of the degrees. -/
theorem tensor_d (C V : HA.ComplexOf R) (a b i j i' j' : ℤ) (hab : a + 1 = b)
    (h : i + j = a) (hi : i + 1 = i') (hj : j + 1 = j') (x : C.X i) (z : V.X j) :
    (HA.tensorCx C V).d a b (HA.tensorIn C V a i j h (x ⊗ₜ[R] z)) =
      HA.tensorIn C V b i' j (by omega) (C.d i i' x ⊗ₜ[R] z) +
        HA.shiftSign R i • HA.tensorIn C V b i j' (by omega) (x ⊗ₜ[R] V.d j j' z) := by
  subst hab hi hj
  rw [HA.tensorCx_d]
  exact HA.tensorD_in C V a i j h x z

/-- Renaming the degrees of the left factor renames the degree of the value. -/
theorem map_tensorIn_castX {C V D : HA.ComplexOf R} (f : HA.tensorCx C V ⟶ D)
    {i i' n n' : ℤ} (hi : i = i') (hn : n = n') (j : ℤ) (h : i + j = n) (h' : i' + j = n')
    (x : C.X i) (z : V.X j) :
    f.f n' (HA.tensorIn C V n' i' j h' (HA.castX C hi x ⊗ₜ[R] z)) =
      HA.castX D hn (f.f n (HA.tensorIn C V n i j h (x ⊗ₜ[R] z))) := by
  subst hi hn
  simp [HA.castX]

variable {S T : Type} [PartialOrder S] [Fintype S] [PartialOrder T] [Fintype T]

theorem hstep_in (F : HA.Diagram R S) (p : ℕ) {a b : ℤ} (e : a = b) (σ : HA.BarFlag S (p+1))
    (x : (HA.flagValue F σ).X a) :
    HA.flagHStep F p e (HA.flagIn F (p+1) a σ x) =
      ∑ k : Fin (p+2), ((-1 : R) ^ k.val) •
        HA.flagIn F p b (HA.flagFace σ k)
          (HA.castX (HA.flagValue F (HA.flagFace σ k)) e ((HA.flagFaceMap F σ k).f a x)) := by
  subst e
  rw [HA.flagHStep_apply]
  simp only [cast_eq]
  rw [HA.flagHorizontal_in]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [HA.castX]

variable (F : HA.Diagram R S) (G : HA.Diagram R T) (V : HA.ComplexOf R) (e : S ↪o T)
  (f : ∀ a b (h : a ≤ b), HA.tensorCx (F.obj a b h) V ⟶ G.obj (e a) (e b) (e.monotone h))

/-- The image of a strict flag; it is strict because `e` is an order embedding. -/
def mapFlag {p : ℕ} (σ : HA.BarFlag S p) : HA.BarFlag T p := σ.trans e

omit [Fintype S] [Fintype T] in
theorem mapFlag_apply {p : ℕ} (σ : HA.BarFlag S p) (k : Fin (p+1)) :
    mapFlag e σ k = e (σ k) := rfl

/-- The value on one flag summand. -/
def term {p : ℕ} (σ : HA.BarFlag S p) (n i j : ℤ) (h : i + j = n) :
    ((HA.flagValue F σ).X (i + (p : ℤ))) ⊗[R] (V.X j) →ₗ[R] HA.flagSum G n :=
  (HA.flagSumIn G p n).comp ((HA.flagIn G p (n + (p : ℤ)) (mapFlag e σ)).comp
    (((f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (n + (p : ℤ))).hom.comp
      (HA.tensorIn (HA.flagValue F σ) V (n + (p : ℤ)) (i + (p : ℤ)) j (by omega))))

theorem term_apply {p : ℕ} (σ : HA.BarFlag S p) (n i j : ℤ) (h : i + j = n)
    (x : (HA.flagValue F σ).X (i + (p : ℤ))) (z : V.X j) :
    term F G V e f σ n i j h (x ⊗ₜ[R] z) =
      HA.flagSumIn G p n (HA.flagIn G p (n + (p : ℤ)) (mapFlag e σ)
        ((f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (n + (p : ℤ))
          (HA.tensorIn (HA.flagValue F σ) V (n + (p : ℤ)) (i + (p : ℤ)) j (by omega)
            (x ⊗ₜ[R] z)))) := rfl

def bil (n i j : ℤ) (h : i + j = n) : HA.flagSum F i →ₗ[R] (V.X j) →ₗ[R] HA.flagSum G n :=
  DirectSum.toModule R ℕ ((V.X j) →ₗ[R] HA.flagSum G n) fun p =>
    DirectSum.toModule R (HA.BarFlag S p) ((V.X j) →ₗ[R] HA.flagSum G n) fun σ =>
      TensorProduct.curry (term F G V e f σ n i j h)

def extendAux (n : ℤ) : HA.tensorTerm (HA.totalDiagram F) V n →ₗ[R] HA.flagSum G n :=
  DirectSum.toModule R (HA.TensorIdx n) (HA.flagSum G n) fun ij =>
    TensorProduct.lift (bil F G V e f n ij.1.1 ij.1.2 ij.2)

theorem bil_in (n i j : ℤ) (h : i + j = n) (p : ℕ) (σ : HA.BarFlag S p)
    (x : (HA.flagValue F σ).X (i + (p : ℤ))) (z : V.X j) :
    bil F G V e f n i j h (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x)) z =
      term F G V e f σ n i j h (x ⊗ₜ[R] z) := by
  simp only [bil, HA.flagSumIn, HA.flagIn, DirectSum.toModule_lof, TensorProduct.curry_apply]

theorem extendAux_in (n i j : ℤ) (h : i + j = n) (X : HA.flagSum F i) (z : V.X j) :
    extendAux F G V e f n (HA.tensorIn (HA.totalDiagram F) V n i j h (X ⊗ₜ[R] z)) =
      bil F G V e f n i j h X z := by
  simp only [extendAux, HA.tensorIn]
  erw [DirectSum.toModule_lof]
  rfl

variable (hf : ∀ a b c d (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b),
  HA.tensorMap (F.map h i l r) (𝟙 V) ≫ f c d i =
    f a b h ≫ G.map (e.monotone h) (e.monotone i) (e.monotone l) (e.monotone r))

include hf in
/-- The face maps of the two diagrams commute with the family. -/
theorem face_term {p : ℕ} (σ : HA.BarFlag S (p+1)) (k : Fin (p+2)) (a i j : ℤ)
    (h : i + j = a) (x : (HA.flagValue F σ).X i) (z : V.X j) :
    (HA.flagFaceMap G (mapFlag e σ) k).f a
        ((f (σ 0) (σ (Fin.last (p+1))) (σ.monotone (Fin.zero_le _))).f a
          (HA.tensorIn (HA.flagValue F σ) V a i j h (x ⊗ₜ[R] z))) =
      (f (HA.flagFace σ k 0) (HA.flagFace σ k (Fin.last p))
          ((HA.flagFace σ k).monotone (Fin.zero_le _))).f a
        (HA.tensorIn (HA.flagValue F (HA.flagFace σ k)) V a i j h
          ((HA.flagFaceMap F σ k).f i x ⊗ₜ[R] z)) := by
  have H := hf _ _ _ _ (σ.monotone (Fin.zero_le (Fin.last (p+1))))
    ((HA.flagFace σ k).monotone (Fin.zero_le (Fin.last p)))
    (σ.monotone (Fin.zero_le (k.succAbove 0)))
    (σ.monotone (Fin.le_last (k.succAbove (Fin.last p))))
  have H' := congrArg (fun m => (m.f a).hom
    (HA.tensorIn (HA.flagValue F σ) V a i j h (x ⊗ₜ[R] z))) H
  have E := HA.tensorMapAux_in (HA.flagFaceMap F σ k) (𝟙 V) a i j h x z
  exact H'.symm.trans (congrArg (fun w =>
    (f (HA.flagFace σ k 0) (HA.flagFace σ k (Fin.last p))
      ((HA.flagFace σ k).monotone (Fin.zero_le _))).f a w) E)

/-- The internal differential of one summand. -/
theorem internal_term {p : ℕ} (σ : HA.BarFlag S p) (n i j : ℤ) (h : i + j = n)
    (x : (HA.flagValue F σ).X (i + (p : ℤ))) (z : V.X j) :
    (HA.flagValue G (mapFlag e σ)).d (n + (p : ℤ)) (n + 1 + (p : ℤ))
        ((f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (n + (p : ℤ))
          (HA.tensorIn (HA.flagValue F σ) V (n + (p : ℤ)) (i + (p : ℤ)) j (by omega)
            (x ⊗ₜ[R] z))) =
      (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (n + 1 + (p : ℤ))
          (HA.tensorIn (HA.flagValue F σ) V (n + 1 + (p : ℤ)) (i + 1 + (p : ℤ)) j (by omega)
            ((HA.flagValue F σ).d (i + (p : ℤ)) (i + 1 + (p : ℤ)) x ⊗ₜ[R] z)) +
        (HA.shiftSign R i * (-1 : R) ^ p) •
          (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (n + 1 + (p : ℤ))
            (HA.tensorIn (HA.flagValue F σ) V (n + 1 + (p : ℤ)) (i + (p : ℤ)) (j + 1) (by omega)
              (x ⊗ₜ[R] V.d j (j + 1) z)) := by
  have hc := congrArg (fun m => m.hom
      (HA.tensorIn (HA.flagValue F σ) V (n + (p : ℤ)) (i + (p : ℤ)) j (by omega) (x ⊗ₜ[R] z)))
    ((f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).comm
      (n + (p : ℤ)) (n + 1 + (p : ℤ)))
  refine hc.trans ?_
  refine (congrArg (fun w => (f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f
    (n + 1 + (p : ℤ)) w) (tensor_d (HA.flagValue F σ) V (n + (p : ℤ)) (n + 1 + (p : ℤ))
      (i + (p : ℤ)) j (i + 1 + (p : ℤ)) (j + 1) (by omega) (by omega) (by omega) rfl x z)).trans ?_
  rw [map_add, map_smul, shiftSign_add_natCast]

include hf in
theorem bil_d (n i j : ℤ) (h : i + j = n) (X : HA.flagSum F i) (z : V.X j) :
    HA.flagD G n (bil F G V e f n i j h X z) =
      bil F G V e f (n+1) (i+1) j (by omega) (HA.flagD F i X) z +
        HA.shiftSign R i • bil F G V e f (n+1) i (j+1) (by omega) X (V.d j (j+1) z) := by
  have key : (HA.flagD G n).comp ((bil F G V e f n i j h).flip z) =
      ((bil F G V e f (n+1) (i+1) j (by omega)).flip z).comp (HA.flagD F i) +
        HA.shiftSign R i • (bil F G V e f (n+1) i (j+1) (by omega)).flip (V.d j (j+1) z) := by
    refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
      LinearMap.ext fun x => ?_
    change HA.flagD G n (bil F G V e f n i j h
        (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x)) z) =
      bil F G V e f (n+1) (i+1) j (by omega)
          (HA.flagD F i (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x))) z +
        HA.shiftSign R i • bil F G V e f (n+1) i (j+1) (by omega)
          (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x)) (V.d j (j+1) z)
    rw [bil_in, bil_in]
    have I := internal_term F G V e f σ n i j h x z
    cases p with
    | zero =>
      simp only [term_apply]
      rw [HA.flagD_zero_in, HA.flagD_zero_in, HA.flagInternal_in, HA.flagInternal_in, bil_in]
      simp only [term_apply]
      refine (congrArg (fun w => HA.flagSumIn G 0 (n+1)
        (HA.flagIn G 0 (n + 1 + ((0 : ℕ) : ℤ)) (mapFlag e σ) w)) I).trans ?_
      rw [pow_zero, mul_one, map_add, map_add, map_smul, map_smul]
    | succ p =>
      have hs : ((-1 : R) ^ (p+1)) * (HA.shiftSign R i * (-1 : R) ^ (p+1)) = HA.shiftSign R i := by
        rw [mul_left_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, mul_one]
      have face : HA.flagSumIn G p (n+1) (HA.flagHStep G p (HA.flag_succ_eq n p)
            (HA.flagIn G (p+1) (n + ((p+1 : ℕ) : ℤ)) (mapFlag e σ)
              ((f (σ 0) (σ (Fin.last (p+1))) (σ.monotone (Fin.zero_le _))).f
                (n + ((p+1 : ℕ) : ℤ))
                (HA.tensorIn (HA.flagValue F σ) V (n + ((p+1 : ℕ) : ℤ)) (i + ((p+1 : ℕ) : ℤ)) j
                  (by omega) (x ⊗ₜ[R] z))))) =
          bil F G V e f (n+1) (i+1) j (by omega) (HA.flagSumIn F p (i+1)
            (HA.flagHStep F p (HA.flag_succ_eq i p)
              (HA.flagIn F (p+1) (i + ((p+1 : ℕ) : ℤ)) σ x))) z := by
        rw [hstep_in, hstep_in, map_sum, map_sum, map_sum, LinearMap.coeFn_sum,
          Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, map_smul, map_smul, LinearMap.smul_apply, bil_in]
        refine congrArg (fun w => ((-1 : R) ^ k.val) • w) ?_
        simp only [term_apply]
        refine congrArg (fun w => HA.flagSumIn G p (n+1)
          (HA.flagIn G p (n + 1 + (p : ℤ)) (mapFlag e (HA.flagFace σ k)) w)) ?_
        refine (congrArg (fun w => HA.castX
          (HA.flagValue G (HA.flagFace (mapFlag e σ) k)) (HA.flag_succ_eq n p) w)
          (face_term F G V e f hf σ k (n + ((p+1 : ℕ) : ℤ)) (i + ((p+1 : ℕ) : ℤ)) j
            (by omega) x z)).trans ?_
        exact (map_tensorIn_castX
          (f (HA.flagFace σ k 0) (HA.flagFace σ k (Fin.last p))
            ((HA.flagFace σ k).monotone (Fin.zero_le _)))
          (HA.flag_succ_eq i p) (HA.flag_succ_eq n p) j (by omega) (by omega)
          ((HA.flagFaceMap F σ k).f (i + ((p+1 : ℕ) : ℤ)) x) z).symm
      simp only [term_apply]
      rw [HA.flagD_succ_in, HA.flagD_succ_in, HA.flagInternal_in, HA.flagInternal_in]
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply]
      rw [bil_in, face]
      refine Eq.trans ?_ (add_assoc _ _ _).symm
      congr 1
      simp only [term_apply]
      refine (congrArg (fun w => ((-1 : R) ^ (p+1)) • HA.flagSumIn G (p+1) (n+1)
        (HA.flagIn G (p+1) (n + 1 + ((p+1 : ℕ) : ℤ)) (mapFlag e σ) w)) I).trans ?_
      rw [map_add, map_add, map_smul, map_smul, smul_add, smul_smul, hs]
  exact LinearMap.congr_fun key X

/-- The induced chain map `hocolim F ⊗ V ⟶ hocolim G`. -/
def extend : HA.tensorCx (HA.totalDiagram F) V ⟶ HA.totalDiagram G where
  f n := ModuleCat.ofHom (extendAux F G V e f n)
  comm' := by
    intro i' j' hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    rw [HA.totalDiagram_d, HA.tensorCx_d]
    change (HA.flagD G i').comp (extendAux F G V e f i') =
      (extendAux F G V e f (i'+1)).comp (HA.tensorD (HA.totalDiagram F) V i')
    refine DirectSum.linearMap_ext R fun ij => ?_
    refine TensorProduct.ext' fun X z => ?_
    change HA.flagD G i' (extendAux F G V e f i'
        (HA.tensorIn (HA.totalDiagram F) V i' ij.1.1 ij.1.2 ij.2 (X ⊗ₜ[R] z))) =
      extendAux F G V e f (i'+1) (HA.tensorD (HA.totalDiagram F) V i'
        (HA.tensorIn (HA.totalDiagram F) V i' ij.1.1 ij.1.2 ij.2 (X ⊗ₜ[R] z)))
    have E : (HA.totalDiagram F).d ij.1.1 (ij.1.1+1) X = HA.flagD F ij.1.1 X :=
      congrArg (fun m => m.hom X) (HA.totalDiagram_d F ij.1.1)
    rw [HA.tensorD_in, map_add, map_smul, extendAux_in, extendAux_in, E]
    erw [extendAux_in]
    exact bil_d F G V e f hf i' ij.1.1 ij.1.2 ij.2 X z

/-- The formula on a strict flag. -/
theorem extend_flag (n i j : ℤ) (h : i + j = n) (p : ℕ) (σ : HA.BarFlag S p)
    (x : (HA.flagValue F σ).X (i + (p : ℤ))) (z : V.X j) :
    (extend F G V e f hf).f n (HA.tensorIn (HA.totalDiagram F) V n i j h
        (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x) ⊗ₜ[R] z)) =
      HA.flagSumIn G p n (HA.flagIn G p (n + (p : ℤ)) (mapFlag e σ)
        ((f (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f (n + (p : ℤ))
          (HA.tensorIn (HA.flagValue F σ) V (n + (p : ℤ)) (i + (p : ℤ)) j (by omega)
            (x ⊗ₜ[R] z)))) :=
  (extendAux_in F G V e f n i j h _ z).trans (bil_in F G V e f n i j h p σ x z)

/-- The formula on the vertex summands. -/
theorem extend_vertex (a : S) :
    HA.tensorMap (HA.vertexIncl F a) (𝟙 V) ≫ extend F G V e f hf =
      f a a le_rfl ≫ HA.vertexIncl G (e a) := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun x z => ?_
  obtain ⟨⟨i, j⟩, h⟩ := ij
  change (extend F G V e f hf).f n (HA.tensorMapAux (HA.vertexIncl F a) (𝟙 V) n
      (HA.tensorIn (F.obj a a le_rfl) V n i j h (x ⊗ₜ[R] z))) =
    HA.vertexInclAux G (e a) n ((f a a le_rfl).f n
      (HA.tensorIn (F.obj a a le_rfl) V n i j h (x ⊗ₜ[R] z)))
  rw [HA.tensorMapAux_in]
  have hi : i = i + ((0 : ℕ) : ℤ) := by simp
  have hn : n = n + ((0 : ℕ) : ℤ) := by simp
  refine (extend_flag F G V e f hf n i j h 0 (HA.vertexFlag a)
    (HA.castX (HA.flagValue F (HA.vertexFlag a)) hi x) z).trans ?_
  exact congrArg (fun w => HA.flagSumIn G 0 n
      (HA.flagIn G 0 (n + ((0 : ℕ) : ℤ)) (HA.vertexFlag (e a)) w))
    (map_tensorIn_castX (f a a le_rfl) hi hn j h (by omega) x z)

/-- Naturality in both diagrams. -/
theorem extend_natural (F' : HA.Diagram R S) (G' : HA.Diagram R T)
    (f' : ∀ a b (h : a ≤ b), HA.tensorCx (F'.obj a b h) V ⟶ G'.obj (e a) (e b) (e.monotone h))
    (hf' : ∀ a b c d (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b),
      HA.tensorMap (F'.map h i l r) (𝟙 V) ≫ f' c d i =
        f' a b h ≫ G'.map (e.monotone h) (e.monotone i) (e.monotone l) (e.monotone r))
    (u : HA.DiagramHom F F') (v : HA.DiagramHom G G')
    (H : ∀ a b (h : a ≤ b), HA.tensorMap (u.app a b h) (𝟙 V) ≫ f' a b h =
      f a b h ≫ v.app (e a) (e b) (e.monotone h)) :
    HA.tensorMap (HA.totalMap u) (𝟙 V) ≫ extend F' G' V e f' hf' =
      extend F G V e f hf ≫ HA.totalMap v := by
  apply HomologicalComplex.hom_ext
  intro n
  apply ModuleCat.hom_ext
  refine DirectSum.linearMap_ext R fun ij => ?_
  refine TensorProduct.ext' fun X z => ?_
  obtain ⟨⟨i, j⟩, h⟩ := ij
  change (extend F' G' V e f' hf').f n (HA.tensorMapAux (HA.totalMap u) (𝟙 V) n
      (HA.tensorIn (HA.totalDiagram F) V n i j h (X ⊗ₜ[R] z))) =
    HA.flagSumMap v n (extendAux F G V e f n
      (HA.tensorIn (HA.totalDiagram F) V n i j h (X ⊗ₜ[R] z)))
  rw [HA.tensorMapAux_in, extendAux_in]
  change extendAux F' G' V e f' n (HA.tensorIn (HA.totalDiagram F') V n i j h
      (HA.flagSumMap u i X ⊗ₜ[R] z)) = HA.flagSumMap v n (bil F G V e f n i j h X z)
  rw [extendAux_in]
  have key : ((bil F' G' V e f' n i j h).flip z).comp (HA.flagSumMap u i) =
      (HA.flagSumMap v n).comp ((bil F G V e f n i j h).flip z) := by
    refine DirectSum.linearMap_ext R fun p => DirectSum.linearMap_ext R fun σ =>
      LinearMap.ext fun x => ?_
    change bil F' G' V e f' n i j h (HA.flagSumMap u i
        (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x))) z =
      HA.flagSumMap v n (bil F G V e f n i j h
        (HA.flagSumIn F p i (HA.flagIn F p (i + (p : ℤ)) σ x)) z)
    rw [HA.flagSumMap_in, HA.flagColumnMap_in, bil_in, bil_in]
    simp only [term_apply]
    rw [HA.flagSumMap_in, HA.flagColumnMap_in]
    refine congrArg (fun w => HA.flagSumIn G' p n
      (HA.flagIn G' p (n + (p : ℤ)) (mapFlag e σ) w)) ?_
    have H' := congrArg (fun m => (m.f (n + (p : ℤ))).hom
        (HA.tensorIn (HA.flagValue F σ) V (n + (p : ℤ)) (i + (p : ℤ)) j (by omega) (x ⊗ₜ[R] z)))
      (H (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)))
    have E := HA.tensorMapAux_in (u.app (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)))
      (𝟙 V) (n + (p : ℤ)) (i + (p : ℤ)) j (by omega) x z
    exact (congrArg (fun w => (f' (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _))).f
      (n + (p : ℤ)) w) E).symm.trans H'
  exact LinearMap.congr_fun key X

end ImplicitAtlas.Full.VA.VirtualExtension
end
