import ImplicitAtlas.Impl.Full.VA.GlobalObstructionPush.Coordinates

/-! # The obstruction projection on the unweighted hocolim (Pardon (4.2.12))

In the unweighted diagram the map `(4.2.7)` on the column `p = 0` and zero on the
higher columns is a chain map out of the total complex: it commutes with the
internal differential on vertices, and on a strict edge `I < J` the two faces give
the same original projection with opposite signs.
-/
open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas.Full.VA
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

section Descent
variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

/-- The map out of a column of a hocolim given on each strict flag. -/
def columnDesc (F : HA.Diagram R S) (p : ℕ) (a : ℤ) {N : Type} [AddCommGroup N] [Module R N]
    (φ : ∀ σ : HA.BarFlag S p, (HA.flagValue F σ).X a →ₗ[R] N) :
    HA.flagColumn F p a →ₗ[R] N :=
  DirectSum.toModule R (HA.BarFlag S p) N φ

theorem columnDesc_in (F : HA.Diagram R S) (p : ℕ) (a : ℤ) {N : Type} [AddCommGroup N]
    [Module R N] (φ : ∀ σ : HA.BarFlag S p, (HA.flagValue F σ).X a →ₗ[R] N)
    (σ : HA.BarFlag S p) (x : (HA.flagValue F σ).X a) :
    columnDesc F p a φ (HA.flagIn F p a σ x) = φ σ x := by
  simp only [columnDesc, HA.flagIn, DirectSum.toModule_lof]

/-- Induction on a total degree of a hocolim along the flag summands. -/
theorem flagSum_induction (F : HA.Diagram R S) (q : ℤ) {P : HA.flagSum F q → Prop}
    (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hin : ∀ (p : ℕ) (σ : HA.BarFlag S p) (z : (HA.flagValue F σ).X (q + (p : ℤ))),
      P (HA.flagSumIn F p q (HA.flagIn F p (q + (p : ℤ)) σ z)))
    (x : HA.flagSum F q) : P x := by
  induction x using DirectSum.induction_on with
  | H_zero => exact h0
  | H_basic p y =>
    have key : ∀ y : HA.flagColumn F p (q + (p : ℤ)), P (HA.flagSumIn F p q y) := by
      intro y
      induction y using DirectSum.induction_on with
      | H_zero => rw [map_zero]; exact h0
      | H_basic σ z => rw [← DirectSum.lof_eq_of R]; exact hin p σ z
      | H_plus a b ha hb => rw [map_add]; exact hadd _ _ ha hb
    rw [← DirectSum.lof_eq_of R]
    exact key y
  | H_plus a b ha hb => exact hadd _ _ ha hb

end Descent

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ}
  (A : GA.Atlas X ι d) (R : Type) [CommRing R]

/-- The projection on the vertex column, in total degree `d + q`. -/
def rawColumnZero (q m : ℤ) (hm : m = d + q) :
    HA.flagColumn (rawRelDiagram A R (fullSupport X)) 0 (m + ((0 : ℕ) : ℤ)) →ₗ[R]
      (vectorMinus R A.lab Finset.univ).X q :=
  columnDesc (rawRelDiagram A R (fullSupport X)) 0 (m + ((0 : ℕ) : ℤ)) fun σ =>
    ((partialPush A R (σ 0) (σ (Fin.last 0))).f q).hom ∘ₗ
      HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ)
        (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp)

theorem rawColumnZero_in (q m : ℤ) (hm : m = d + q) (σ : HA.BarFlag (Finset ι) 0)
    (z : (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ).X (m + ((0 : ℕ) : ℤ))) :
    rawColumnZero A R q m hm (HA.flagIn (rawRelDiagram A R (fullSupport X)) 0 _ σ z) =
      ((partialPush A R (σ 0) (σ (Fin.last 0))).f q).hom
        (HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ)
          (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp) z) :=
  columnDesc_in _ _ _ _ σ z

/-- The projection from total degree `d + q`: column `0` only. -/
def rawPushLin (q m : ℤ) (hm : m = d + q) :
    HA.flagSum (rawRelDiagram A R (fullSupport X)) m →ₗ[R]
      (vectorMinus R A.lab Finset.univ).X q :=
  DirectSum.toModule R ℕ _ fun p => match p with
    | 0 => rawColumnZero A R q m hm
    | _ + 1 => 0

theorem rawPushLin_zero (q m : ℤ) (hm : m = d + q)
    (y : HA.flagColumn (rawRelDiagram A R (fullSupport X)) 0 (m + ((0 : ℕ) : ℤ))) :
    rawPushLin A R q m hm (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) 0 m y) =
      rawColumnZero A R q m hm y := by
  simp only [rawPushLin, HA.flagSumIn, DirectSum.toModule_lof]

theorem rawPushLin_succ (q m : ℤ) (hm : m = d + q) (p : ℕ)
    (y : HA.flagColumn (rawRelDiagram A R (fullSupport X)) (p+1) (m + ((p+1 : ℕ) : ℤ))) :
    rawPushLin A R q m hm (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) (p+1) m y) = 0 := by
  simp only [rawPushLin, HA.flagSumIn, DirectSum.toModule_lof, LinearMap.zero_apply]

/-- The projection commutes with the internal differential on the vertex column. -/
theorem rawPush_internal (q m n : ℤ) (hm : m = d + q) (hn : n = d + (q+1))
    (σ : HA.BarFlag (Finset ι) 0)
    (z : (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ).X (m + ((0 : ℕ) : ℤ))) :
    (vectorMinus R A.lab Finset.univ).d q (q+1)
        (((partialPush A R (σ 0) (σ (Fin.last 0))).f q).hom
          (HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ)
            (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp) z)) =
      ((partialPush A R (σ 0) (σ (Fin.last 0))).f (q+1)).hom
        (HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ)
          (show n + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hn]; simp)
          ((HA.flagValue (rawRelDiagram A R (fullSupport X)) σ).d
            (m + ((0 : ℕ) : ℤ)) (n + ((0 : ℕ) : ℤ)) z)) := by
  have hcomm := (partialPush A R (σ 0) (σ (Fin.last 0))).comm q (q+1)
  have h1 := congrArg (fun f => f.hom
    (HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ)
      (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp) z)) hcomm
  have h2 := HA.castX_d (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ)
    (show m + ((0 : ℕ) : ℤ) = d + q by rw [hm]; simp)
    (show n + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hn]; simp) z
  exact h1.trans (congrArg (fun w =>
    ((partialPush A R (σ 0) (σ (Fin.last 0))).f (q+1)).hom w) h2)

/-- Each face of a strict edge has the same original projection as the edge. -/
theorem rawPush_face (q m : ℤ) (hm : m = d + (q+1)) (σ : HA.BarFlag (Finset ι) 1)
    (i : Fin 2)
    (z : (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ).X (m + ((0 : ℕ) : ℤ))) :
    rawColumnZero A R (q+1) m hm
        (HA.flagIn (rawRelDiagram A R (fullSupport X)) 0 _ (HA.flagFace σ i)
          ((HA.flagFaceMap (rawRelDiagram A R (fullSupport X)) σ i).f _ z)) =
      ((partialPush A R (σ 0) (σ (Fin.last 1))).f (q+1)).hom
        (HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ)
          (show m + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hm]; simp) z) := by
  rw [rawColumnZero_in]
  have hcast := HA.castX_app (HA.flagFaceMap (rawRelDiagram A R (fullSupport X)) σ i)
    (show m + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hm]; simp) z
  refine (congrArg (fun w => ((partialPush A R ((HA.flagFace σ i) 0)
    ((HA.flagFace σ i) (Fin.last 0))).f (q+1)).hom w) hcast.symm).trans ?_
  exact congrArg (fun f => f.hom (HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ)
      (show m + ((0 : ℕ) : ℤ) = d + (q+1) by rw [hm]; simp) z))
    (relTransfer_partialPush_f A R (σ 0) (σ (Fin.last 1))
      (σ.monotone (Fin.zero_le (i.succAbove 0)))
      ((HA.flagFace σ i).monotone (Fin.zero_le (Fin.last 0)))
      (σ.monotone (Fin.le_last (i.succAbove (Fin.last 0)))) (q+1))

/-- The two faces of a strict edge cancel. -/
theorem rawPush_horizontal (q m : ℤ) (hm : m = d + (q+1)) (b : ℤ)
    (hb : b = m + ((0 : ℕ) : ℤ)) (σ : HA.BarFlag (Finset ι) 1)
    (z : (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ).X b) :
    rawColumnZero A R (q+1) m hm
      (cast (congrArg (HA.flagColumn (rawRelDiagram A R (fullSupport X)) 0) hb)
        (HA.flagHorizontal (rawRelDiagram A R (fullSupport X)) 0 b
          (HA.flagIn (rawRelDiagram A R (fullSupport X)) 1 b σ z))) = 0 := by
  subst hb
  change rawColumnZero A R (q+1) m hm
    (HA.flagHorizontal (rawRelDiagram A R (fullSupport X)) 0 _
      (HA.flagIn (rawRelDiagram A R (fullSupport X)) 1 _ σ z)) = 0
  rw [HA.flagHorizontal_in, Fin.sum_univ_two, map_add, map_smul, map_smul,
    rawPush_face A R q m hm σ 0 z, rawPush_face A R q m hm σ 1 z]
  simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_one_smul,
    add_neg_cancel]

theorem rawPush_comm_zero (q m : ℤ) (hm : m = d + q) (hn : m + 1 = d + (q+1))
    (σ : HA.BarFlag (Finset ι) 0)
    (z : (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ).X (m + ((0 : ℕ) : ℤ))) :
    (vectorMinus R A.lab Finset.univ).d q (q+1)
        (rawPushLin A R q m hm (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) 0 m
          (HA.flagIn (rawRelDiagram A R (fullSupport X)) 0 _ σ z))) =
      rawPushLin A R (q+1) (m+1) hn (HA.flagD (rawRelDiagram A R (fullSupport X)) m
        (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) 0 m
          (HA.flagIn (rawRelDiagram A R (fullSupport X)) 0 _ σ z))) := by
  rw [rawPushLin_zero, rawColumnZero_in, HA.flagD_zero_in, HA.flagInternal_in,
    rawPushLin_zero, rawColumnZero_in]
  exact rawPush_internal A R q m (m+1) hm hn σ z

theorem rawPush_comm_one (q m : ℤ) (hm : m = d + q) (hn : m + 1 = d + (q+1))
    (σ : HA.BarFlag (Finset ι) 1)
    (z : (HA.flagValue (rawRelDiagram A R (fullSupport X)) σ).X (m + ((0+1 : ℕ) : ℤ))) :
    (vectorMinus R A.lab Finset.univ).d q (q+1)
        (rawPushLin A R q m hm (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) (0+1) m
          (HA.flagIn (rawRelDiagram A R (fullSupport X)) (0+1) _ σ z))) =
      rawPushLin A R (q+1) (m+1) hn (HA.flagD (rawRelDiagram A R (fullSupport X)) m
        (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) (0+1) m
          (HA.flagIn (rawRelDiagram A R (fullSupport X)) (0+1) _ σ z))) := by
  rw [rawPushLin_succ, map_zero, HA.flagD_succ_in, map_add, map_smul, rawPushLin_succ,
    smul_zero, add_zero, rawPushLin_zero, HA.flagHStep_apply]
  exact (rawPush_horizontal A R q (m+1) hn _ (HA.flag_succ_eq m 0) σ z).symm

theorem rawPush_comm_two (q m : ℤ) (hm : m = d + q) (hn : m + 1 = d + (q+1)) (p : ℕ)
    (y : HA.flagColumn (rawRelDiagram A R (fullSupport X)) (p+1+1)
      (m + ((p+1+1 : ℕ) : ℤ))) :
    (vectorMinus R A.lab Finset.univ).d q (q+1)
        (rawPushLin A R q m hm
          (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) (p+1+1) m y)) =
      rawPushLin A R (q+1) (m+1) hn (HA.flagD (rawRelDiagram A R (fullSupport X)) m
        (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) (p+1+1) m y)) := by
  simp only [HA.flagD_succ_in, map_add, map_smul, rawPushLin_succ, map_zero, smul_zero,
    add_zero]

/-- The chain-map identity of the projection on the total differential. -/
theorem rawPush_comm (q m : ℤ) (hm : m = d + q) (hn : m + 1 = d + (q+1))
    (x : HA.flagSum (rawRelDiagram A R (fullSupport X)) m) :
    (vectorMinus R A.lab Finset.univ).d q (q+1) (rawPushLin A R q m hm x) =
      rawPushLin A R (q+1) (m+1) hn (HA.flagD (rawRelDiagram A R (fullSupport X)) m x) := by
  refine flagSum_induction (rawRelDiagram A R (fullSupport X)) m
    (P := fun x => (vectorMinus R A.lab Finset.univ).d q (q+1) (rawPushLin A R q m hm x) =
      rawPushLin A R (q+1) (m+1) hn (HA.flagD (rawRelDiagram A R (fullSupport X)) m x))
    ?_ ?_ ?_ x
  · simp only [map_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy]
  · intro p σ z
    match p, σ, z with
    | 0, σ, z => exact rawPush_comm_zero A R q m hm hn σ z
    | 1, σ, z => exact rawPush_comm_one A R q m hm hn σ z
    | p + 2, σ, z => exact rawPush_comm_two A R q m hm hn p _

theorem rawPush_total (q m n : ℤ) (hm : m = d + q) (hn : n = d + (q+1))
    (x : HA.flagSum (rawRelDiagram A R (fullSupport X)) m) :
    (vectorMinus R A.lab Finset.univ).d q (q+1) (rawPushLin A R q m hm x) =
      rawPushLin A R (q+1) n hn
        ((HA.totalDiagram (rawRelDiagram A R (fullSupport X))).d m n x) := by
  have hmn : n = m + 1 := by omega
  subst hmn
  rw [HA.totalDiagram_d]
  exact rawPush_comm A R q m hm hn x

/-- The obstruction projection on the unweighted relative hocolim. -/
def rawPush :
    Offset.translate d (HA.totalDiagram (rawRelDiagram A R (fullSupport X))) ⟶
      vectorMinus R A.lab Finset.univ where
  f q := ModuleCat.ofHom (rawPushLin A R q (d+q) rfl)
  comm' q r hqr := by
    rw [ComplexShape.up_Rel] at hqr
    subst hqr
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact rawPush_total A R q (d+q) (d+(q+1)) rfl rfl x

/-- On a vertex the unweighted projection is `(4.2.7)` itself. -/
theorem rawPush_vertex (I : Finset ι) :
    Offset.translateMap d (HA.vertexIncl (rawRelDiagram A R (fullSupport X)) I) ≫ rawPush A R =
      partialPush A R I I := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change rawPushLin A R q (d+q) rfl
      (HA.vertexInclAux (rawRelDiagram A R (fullSupport X)) I (d+q) x) =
    ((partialPush A R I I).f q).hom x
  unfold HA.vertexInclAux
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rawPushLin_zero, rawColumnZero_in]
  have key : ∀ (b : ℤ) (e : d+q = b) (e' : b = d+q),
      HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) (HA.vertexFlag I)) e'
        (HA.castX (HA.flagValue (rawRelDiagram A R (fullSupport X)) (HA.vertexFlag I)) e x) = x := by
    intro b e e'
    subst e
    simp [HA.castX]
  exact congrArg (fun w => ((partialPush A R I I).f q).hom w) (key _ _ _)

/-- The unweighted projection vanishes on every column of positive length. -/
theorem rawPush_positive (q : ℤ) (p : ℕ)
    (x : HA.flagColumn (rawRelDiagram A R (fullSupport X)) (p+1) (d+q+((p+1 : ℕ) : ℤ))) :
    (rawPush A R).f q
      (HA.flagSumIn (rawRelDiagram A R (fullSupport X)) (p+1) (d+q) x) = 0 :=
  rawPushLin_succ A R q (d+q) rfl p x

end ImplicitAtlas.Full.VA
end
