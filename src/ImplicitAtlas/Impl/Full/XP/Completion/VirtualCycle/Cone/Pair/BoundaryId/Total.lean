import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk.Chains

/-!
Pardon arXiv:1309.2370v6, Theorem 4.3.4 for `∂X`: the boundary virtual cochains of `A` are the
relative virtual cochains of the boundary atlas, through the edge identification of the
deformation spaces.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.VA.PartialOrientation.Abs.BdStalk

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- `K ∩ ∂X` as a compactum of `∂X`. -/
def bdK (K : KSet X) : KSet ↥A.boundary :=
  ⟨Subtype.val ⁻¹' K.1,
    (A.boundary_closed.isClosedEmbedding_subtypeVal).isCompact_preimage K.2⟩

theorem mem_bdK (K : KSet X) : ∀ x : ↥A.boundary, x ∈ (bdK A K).1 ↔ x.val ∈ K.1 :=
  fun _ => Iff.rfl

theorem bdK_mono {K L : KSet X} (hKL : L.1 ⊆ K.1) : (bdK A L).1 ⊆ (bdK A K).1 :=
  Set.preimage_mono hKL

/-! ### The sign `(-1)^q` -/

def sg (q : ℤ) : R := (((q.negOnePow : ℤˣ) : ℤ) : R)

theorem sg_zero : sg R 0 = 1 := by simp [sg]

theorem sg_succ (q : ℤ) : sg R (q + 1) = -sg R q := by
  simp [sg, Int.negOnePow_succ]

theorem sg_sq (q : ℤ) : sg R q * sg R q = 1 := by
  unfold sg
  rcases Int.units_eq_one_or q.negOnePow with e | e <;> rw [e] <;> simp

/-! ### Maps out of the columns (the decidable equality on flags is the classical one) -/

section Generic

open scoped Classical

variable {S : Type} [PartialOrder S] [Fintype S] {F : HA.Diagram R S} {p : ℕ} {q : ℤ}
  {M : Type*} [AddCommGroup M] [Module R M]

def colLift (f : ∀ σ : HA.BarFlag S p, ↥((HA.flagValue F σ).X q) →ₗ[R] M) :
    HA.flagColumn F p q →ₗ[R] M :=
  DirectSum.toModule R (HA.BarFlag S p) M f

theorem colLift_in (f : ∀ σ : HA.BarFlag S p, ↥((HA.flagValue F σ).X q) →ₗ[R] M)
    (σ : HA.BarFlag S p) (x : (HA.flagValue F σ).X q) :
    colLift R f (HA.flagIn F p q σ x) = f σ x := by
  simp only [colLift, HA.flagIn, DirectSum.toModule_lof]

theorem col_ext {f g : HA.flagColumn F p q →ₗ[R] M}
    (H : ∀ σ x, f (HA.flagIn F p q σ x) = g (HA.flagIn F p q σ x)) : f = g :=
  DirectSum.linearMap_ext R fun σ => LinearMap.ext fun x => H σ x

end Generic

theorem sum_ext {F} {q : ℤ} {M : Type*} [AddCommGroup M] [Module R M]
    {f g : HA.flagSum (R := R) (S := Finset ι) F q →ₗ[R] M}
    (H : ∀ p y, f (HA.flagSumIn F p q y) = g (HA.flagSumIn F p q y)) : f = g :=
  DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => H p y

/-! ### Columns -/

def colF (K : KSet X) (p : ℕ) (a b : ℤ) (hab : a = b + 1) :
    HA.flagColumn (bdDiagram A R h K) p a →ₗ[R]
      HA.flagColumn (relDiagram (dA A) R h (bdK A K)) p b :=
  colLift R fun σ =>
    (HA.flagIn (relDiagram (dA A) R h (bdK A K)) p b σ).comp
      (shF A R (σ 0) (σ (Fin.last p)) K (bdK A K) (mem_bdK A K) b a hab)

def colB (K : KSet X) (p : ℕ) (b a : ℤ) (hab : a = b + 1) :
    HA.flagColumn (relDiagram (dA A) R h (bdK A K)) p b →ₗ[R]
      HA.flagColumn (bdDiagram A R h K) p a :=
  colLift R fun σ =>
    (HA.flagIn (bdDiagram A R h K) p a σ).comp
      (shB A R (σ 0) (σ (Fin.last p)) K (bdK A K) (mem_bdK A K) b a hab)

theorem colF_in (K : KSet X) (p : ℕ) (a b : ℤ) (hab : a = b + 1) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (bdDiagram A R h K) σ).X a) :
    colF A R h K p a b hab (HA.flagIn (bdDiagram A R h K) p a σ x) =
      HA.flagIn (relDiagram (dA A) R h (bdK A K)) p b σ
        (shF A R (σ 0) (σ (Fin.last p)) K (bdK A K) (mem_bdK A K) b a hab x) := by
  exact colLift_in R _ σ x

theorem colB_in (K : KSet X) (p : ℕ) (b a : ℤ) (hab : a = b + 1) (σ : HA.BarFlag (Finset ι) p)
    (x : (HA.flagValue (relDiagram (dA A) R h (bdK A K)) σ).X b) :
    colB A R h K p b a hab (HA.flagIn (relDiagram (dA A) R h (bdK A K)) p b σ x) =
      HA.flagIn (bdDiagram A R h K) p a σ
        (shB A R (σ 0) (σ (Fin.last p)) K (bdK A K) (mem_bdK A K) b a hab x) := by
  exact colLift_in R _ σ x

theorem sh_map (K : KSet X) {s t s' t' : Finset ι} (hst : s ≤ t) (hs' : s' ≤ t') (l : s ≤ s')
    (r : t' ≤ t) (a b : ℤ) (hab : a = b + 1)
    (x : ((bdDiagram A R h K).obj s t hst).X a) :
    shF A R s' t' K (bdK A K) (mem_bdK A K) b a hab
        ((((bdDiagram A R h K).map hst hs' l r).f a).hom x) =
      (((relDiagram (dA A) R h (bdK A K)).map hst hs' l r).f b).hom
        (shF A R s t K (bdK A K) (mem_bdK A K) b a hab x) := by
  change shF A R s' t' K (bdK A K) (mem_bdK A K) b a hab
      (transitionWeight A.lab R h t t' •
        (((boundaryTransfer A R s t l hs' r).app K).f a).hom x) =
    transitionWeight A.lab R h t t' •
      (((relTransfer (dA A) R s t l hs' r).app (bdK A K)).f b).hom
        (shF A R s t K (bdK A K) (mem_bdK A K) b a hab x)
  rw [map_smul]
  exact congrArg (transitionWeight A.lab R h t t' • ·)
    (shF_transfer A R s t K (bdK A K) (mem_bdK A K) l hs' r b a hab x).symm

theorem colF_horizontal (K : KSet X) (p : ℕ) (a b : ℤ) (hab : a = b + 1)
    (y : HA.flagColumn (bdDiagram A R h K) (p + 1) a) :
    HA.flagHorizontal (relDiagram (dA A) R h (bdK A K)) p b
        (colF A R h K (p + 1) a b hab y) =
      colF A R h K p a b hab (HA.flagHorizontal (bdDiagram A R h K) p a y) := by
  have key : (HA.flagHorizontal (relDiagram (dA A) R h (bdK A K)) p b).comp
        (colF A R h K (p + 1) a b hab) =
      (colF A R h K p a b hab).comp (HA.flagHorizontal (bdDiagram A R h K) p a) := by
    refine col_ext R fun σ x => ?_
    simp only [LinearMap.comp_apply]
    rw [colF_in, HA.flagHorizontal_in, HA.flagHorizontal_in, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, colF_in]
    congr 2
    exact (sh_map A R h K (σ.monotone (Fin.zero_le (Fin.last (p + 1))))
      ((HA.flagFace σ i).monotone (Fin.zero_le (Fin.last p)))
      (σ.monotone (Fin.zero_le (i.succAbove 0)))
      (σ.monotone (Fin.le_last (i.succAbove (Fin.last p)))) a b hab x).symm
  exact LinearMap.congr_fun key y

theorem colF_hstep (K : KSet X) (p : ℕ) {a b a' b' : ℤ} (hab : a = b + 1) (ha'b' : a' = b' + 1)
    (e : a = a') (e' : b = b') (y : HA.flagColumn (bdDiagram A R h K) (p + 1) a) :
    colF A R h K p a' b' ha'b' (HA.flagHStep (bdDiagram A R h K) p e y) =
      HA.flagHStep (relDiagram (dA A) R h (bdK A K)) p e' (colF A R h K (p + 1) a b hab y) := by
  subst e
  subst e'
  exact (colF_horizontal A R h K p a b hab y).symm

theorem colF_internal (K : KSet X) (p : ℕ) (a b a' b' : ℤ) (hab : a = b + 1)
    (ha'b' : a' = b' + 1) (hb : b' = b + 1) (y : HA.flagColumn (bdDiagram A R h K) p a) :
    HA.flagInternal (relDiagram (dA A) R h (bdK A K)) p b b' (colF A R h K p a b hab y) =
      colF A R h K p a' b' ha'b' (HA.flagInternal (bdDiagram A R h K) p a a' y) := by
  have key : (HA.flagInternal (relDiagram (dA A) R h (bdK A K)) p b b').comp
        (colF A R h K p a b hab) =
      (colF A R h K p a' b' ha'b').comp (HA.flagInternal (bdDiagram A R h K) p a a') := by
    refine col_ext R fun σ x => ?_
    simp only [LinearMap.comp_apply]
    rw [colF_in, HA.flagInternal_in, HA.flagInternal_in, colF_in]
    congr 1
    exact shF_d A R _ _ K (bdK A K) (mem_bdK A K) b a b' a' hab ha'b' hb x
  exact LinearMap.congr_fun key y

/-! ### The total complexes -/

def fwd (K : KSet X) (q : ℤ) : HA.flagSum (bdDiagram A R h K) (q + 1) →ₗ[R]
    HA.flagSum (relDiagram (dA A) R h (bdK A K)) q :=
  DirectSum.toModule R ℕ _ fun p => sg R q •
    (HA.flagSumIn (relDiagram (dA A) R h (bdK A K)) p q).comp
      (colF A R h K p (q + 1 + (p : ℤ)) (q + (p : ℤ)) (by omega))

def bwd (K : KSet X) (q : ℤ) : HA.flagSum (relDiagram (dA A) R h (bdK A K)) q →ₗ[R]
    HA.flagSum (bdDiagram A R h K) (q + 1) :=
  DirectSum.toModule R ℕ _ fun p => sg R q •
    (HA.flagSumIn (bdDiagram A R h K) p (q + 1)).comp
      (colB A R h K p (q + (p : ℤ)) (q + 1 + (p : ℤ)) (by omega))

theorem fwd_in (K : KSet X) (q : ℤ) (p : ℕ)
    (y : HA.flagColumn (bdDiagram A R h K) p (q + 1 + (p : ℤ))) :
    fwd A R h K q (HA.flagSumIn (bdDiagram A R h K) p (q + 1) y) =
      sg R q • HA.flagSumIn (relDiagram (dA A) R h (bdK A K)) p q
        (colF A R h K p (q + 1 + (p : ℤ)) (q + (p : ℤ)) (by omega) y) := by
  simp only [fwd, HA.flagSumIn, DirectSum.toModule_lof, LinearMap.smul_apply,
    LinearMap.comp_apply]

theorem bwd_in (K : KSet X) (q : ℤ) (p : ℕ)
    (y : HA.flagColumn (relDiagram (dA A) R h (bdK A K)) p (q + (p : ℤ))) :
    bwd A R h K q (HA.flagSumIn (relDiagram (dA A) R h (bdK A K)) p q y) =
      sg R q • HA.flagSumIn (bdDiagram A R h K) p (q + 1)
        (colB A R h K p (q + (p : ℤ)) (q + 1 + (p : ℤ)) (by omega) y) := by
  simp only [bwd, HA.flagSumIn, DirectSum.toModule_lof, LinearMap.smul_apply,
    LinearMap.comp_apply]

theorem fwd_bwd (K : KSet X) (q : ℤ)
    (z : HA.flagSum (relDiagram (dA A) R h (bdK A K)) q) :
    fwd A R h K q (bwd A R h K q z) = z := by
  have key : (fwd A R h K q).comp (bwd A R h K q) = LinearMap.id := by
    refine sum_ext R fun p y => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hc : (colF A R h K p (q + 1 + (p : ℤ)) (q + (p : ℤ)) (by omega)).comp
        (colB A R h K p (q + (p : ℤ)) (q + 1 + (p : ℤ)) (by omega)) = LinearMap.id := by
      refine col_ext R fun σ x => ?_
      rw [LinearMap.comp_apply, colB_in, colF_in, shF_shB, LinearMap.id_apply]
    have hc' := LinearMap.congr_fun hc y
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hc'
    rw [bwd_in, map_smul, fwd_in, smul_smul, sg_sq, one_smul, hc']
  exact LinearMap.congr_fun key z

theorem bwd_fwd (K : KSet X) (q : ℤ) (z : HA.flagSum (bdDiagram A R h K) (q + 1)) :
    bwd A R h K q (fwd A R h K q z) = z := by
  have key : (bwd A R h K q).comp (fwd A R h K q) = LinearMap.id := by
    refine sum_ext R fun p y => ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply]
    have hc : (colB A R h K p (q + (p : ℤ)) (q + 1 + (p : ℤ)) (by omega)).comp
        (colF A R h K p (q + 1 + (p : ℤ)) (q + (p : ℤ)) (by omega)) = LinearMap.id := by
      refine col_ext R fun σ x => ?_
      rw [LinearMap.comp_apply, colF_in, colB_in, shB_shF, LinearMap.id_apply]
    have hc' := LinearMap.congr_fun hc y
    rw [LinearMap.comp_apply, LinearMap.id_apply] at hc'
    rw [fwd_in, map_smul, bwd_in, smul_smul, sg_sq, one_smul, hc']
  exact LinearMap.congr_fun key z

theorem fwd_d (K : KSet X) (q : ℤ) (x : HA.flagSum (bdDiagram A R h K) (q + 1)) :
    fwd A R h K (q + 1) (HA.flagD (bdDiagram A R h K) (q + 1) x) =
      -(HA.flagD (relDiagram (dA A) R h (bdK A K)) q (fwd A R h K q x)) := by
  have key : (fwd A R h K (q + 1)).comp (HA.flagD (bdDiagram A R h K) (q + 1)) =
      -((HA.flagD (relDiagram (dA A) R h (bdK A K)) q).comp (fwd A R h K q)) := by
    refine sum_ext R fun p y => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    cases p with
    | zero =>
      rw [HA.flagD_zero_in, fwd_in, fwd_in, map_smul, HA.flagD_zero_in, sg_succ, neg_smul,
        colF_internal A R h K 0 (q + 1 + ((0 : ℕ) : ℤ)) (q + ((0 : ℕ) : ℤ))
          (q + 1 + 1 + ((0 : ℕ) : ℤ)) (q + 1 + ((0 : ℕ) : ℤ)) (by omega) (by omega) (by omega)]
    | succ p =>
      rw [HA.flagD_succ_in, map_add, map_smul, fwd_in, fwd_in, fwd_in, map_smul,
        HA.flagD_succ_in,
        colF_hstep A R h K p (a := q + 1 + ((p + 1 : ℕ) : ℤ)) (b := q + ((p + 1 : ℕ) : ℤ))
          (a' := q + 1 + 1 + (p : ℤ)) (b' := q + 1 + (p : ℤ)) (by omega) (by omega)
          (HA.flag_succ_eq (q + 1) p) (HA.flag_succ_eq q p),
        colF_internal A R h K (p + 1) (q + 1 + ((p + 1 : ℕ) : ℤ)) (q + ((p + 1 : ℕ) : ℤ))
          (q + 1 + 1 + ((p + 1 : ℕ) : ℤ)) (q + 1 + ((p + 1 : ℕ) : ℤ))
          (by omega) (by omega) (by omega)]
      simp only [sg_succ, neg_smul, smul_neg, smul_add, neg_add,
        smul_comm ((-1 : R) ^ (p + 1)) (sg R q)]
  exact LinearMap.congr_fun key x

/-- `C^{•-1}_vir(K ∩ ∂X) ≅ C^•_vir(K ∩ ∂X rel ∅)` of the boundary atlas. -/
def bdIso (K : KSet X) :
    (virtualBoundary A R h).obj K ≅ (virtualRel (dA A) R h).obj (bdK A K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (LinearEquiv.ofLinear (fwd A R h K q) (bwd A R h K q)
      (LinearMap.ext (fwd_bwd A R h K q)) (LinearMap.ext (bwd_fwd A R h K q))).toModuleIso)
    (fun i j hij => by
      obtain rfl : i + 1 = j := hij
      have h1 : ((virtualBoundary A R h).obj K).d i (i + 1) =
          ModuleCat.ofHom (X := HA.flagSum (bdDiagram A R h K) (i + 1))
            (Y := HA.flagSum (bdDiagram A R h K) (i + 1 + 1))
            (-(HA.flagD (bdDiagram A R h K) (i + 1))) := by
        refine (HA.shiftComplex_d ((virtualBd A R h).obj K) 1 i).trans ?_
        rw [show ((virtualBd A R h).obj K).d (i + 1) (i + 1 + 1) =
          ModuleCat.ofHom (HA.flagD (bdDiagram A R h K) (i + 1)) from
            HA.totalDiagram_d (bdDiagram A R h K) (i + 1)]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        show HA.shiftSign R 1 • HA.flagD (bdDiagram A R h K) (i + 1) x =
          -(HA.flagD (bdDiagram A R h K) (i + 1) x)
        rw [HA.shiftSign_one, neg_one_smul]
      have h2 : ((virtualRel (dA A) R h).obj (bdK A K)).d i (i + 1) =
          ModuleCat.ofHom (HA.flagD (relDiagram (dA A) R h (bdK A K)) i) :=
        HA.totalDiagram_d (relDiagram (dA A) R h (bdK A K)) i
      rw [h1, h2]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      show HA.flagD (relDiagram (dA A) R h (bdK A K)) i (fwd A R h K i x) =
        fwd A R h K (i + 1) (-(HA.flagD (bdDiagram A R h K) (i + 1) x))
      rw [map_neg, fwd_d, neg_neg])

/-! ### Naturality in the compactum -/

theorem chainFwd_restrict (I J : Finset ι) (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    chainFwd A R I J K (bdK A K) (mem_bdK A K) ≫
        twistedRestrict (dA A) R I J (bdK A K) (bdK A L) (bdK_mono A hKL) =
      boundaryRestrict A R I J K L hKL ≫ chainFwd A R I J L (bdK A L) (mem_bdK A L) := by
  unfold chainFwd boundaryRestrict twistedRestrict
  refine (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (fixedMap_comp R A.lab Finset.univ _ _ _ _ _ _ _ _ _ _).symm)
  apply VA.RelativePartial.fixedCongr
  unfold fwdRaw boundaryRawRestrict rawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  exact VA.RelativePartial.pairCongr fun p => rfl

theorem shF_res (I J : Finset ι) (K L : KSet X) (hKL : L.1 ⊆ K.1) (a b : ℤ) (hab : a = b + 1)
    (x : ((boundaryK A R I J).obj K).X a) :
    shF A R I J L (bdK A L) (mem_bdK A L) b a hab
        ((((boundaryK A R I J).res K L hKL).f a).hom x) =
      (((partialRel (dA A) R I J).res (bdK A K) (bdK A L) (bdK_mono A hKL)).f b).hom
        (shF A R I J K (bdK A K) (mem_bdK A K) b a hab x) :=
  (VA.StratumTotal.regradeShift_natural _ _ (boundaryRestrict A R I J K L hKL)
    (twistedRestrict (dA A) R I J (bdK A K) (bdK A L) (bdK_mono A hKL))
    (fun i y => congrArg (fun k => (k.f i).hom y) (chainFwd_restrict A R I J K L hKL))
    _ _ a b _ x).symm

theorem colF_res (K L : KSet X) (hKL : L.1 ⊆ K.1) (p : ℕ) (a b : ℤ) (hab : a = b + 1)
    (y : HA.flagColumn (bdDiagram A R h K) p a) :
    colF A R h L p a b hab (HA.flagColumnMap (bdDiagramRes A R h K L hKL) p a y) =
      HA.flagColumnMap (relDiagramRes (dA A) R h (bdK A K) (bdK A L) (bdK_mono A hKL)) p b
        (colF A R h K p a b hab y) := by
  have key : (colF A R h L p a b hab).comp
        (HA.flagColumnMap (bdDiagramRes A R h K L hKL) p a) =
      (HA.flagColumnMap (relDiagramRes (dA A) R h (bdK A K) (bdK A L) (bdK_mono A hKL)) p b).comp
        (colF A R h K p a b hab) := by
    refine col_ext R fun σ x => ?_
    simp only [LinearMap.comp_apply]
    rw [HA.flagColumnMap_in, colF_in, colF_in, HA.flagColumnMap_in]
    congr 1
    exact shF_res A R (σ 0) (σ (Fin.last p)) K L hKL a b hab x
  exact LinearMap.congr_fun key y

theorem fwd_res (K L : KSet X) (hKL : L.1 ⊆ K.1) (q : ℤ)
    (x : HA.flagSum (bdDiagram A R h K) (q + 1)) :
    fwd A R h L q (HA.flagSumMap (bdDiagramRes A R h K L hKL) (q + 1) x) =
      HA.flagSumMap (relDiagramRes (dA A) R h (bdK A K) (bdK A L) (bdK_mono A hKL)) q
        (fwd A R h K q x) := by
  have key : (fwd A R h L q).comp (HA.flagSumMap (bdDiagramRes A R h K L hKL) (q + 1)) =
      (HA.flagSumMap (relDiagramRes (dA A) R h (bdK A K) (bdK A L) (bdK_mono A hKL)) q).comp
        (fwd A R h K q) := by
    refine sum_ext R fun p y => ?_
    simp only [LinearMap.comp_apply]
    rw [HA.flagSumMap_in, fwd_in, fwd_in, map_smul, HA.flagSumMap_in, colF_res]
  exact LinearMap.congr_fun key x

theorem bdIso_res (K L : KSet X) (hKL : L.1 ⊆ K.1) :
    (virtualBoundary A R h).res K L hKL ≫ (bdIso A R h L).hom =
      (bdIso A R h K).hom ≫
        (virtualRel (dA A) R h).res (bdK A K) (bdK A L) (bdK_mono A hKL) := by
  refine HomologicalComplex.hom_ext _ _ fun q => ?_
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  exact fwd_res A R h K L hKL q x

/-! ### Vertex chains -/

theorem shF_castX (I J : Finset ι) (K : KSet X) (K' : KSet ↥A.boundary)
    (hK : ∀ x : ↥A.boundary, x ∈ K'.1 ↔ x.val ∈ K.1) {a b a' b' : ℤ}
    (hab : a = b + 1) (ha'b' : a' = b' + 1) (ea : a = a') (eb : b = b')
    (x : ((boundaryK A R I J).obj K).X a) :
    shF A R I J K K' hK b' a' ha'b' (HA.castX ((boundaryK A R I J).obj K) ea x) =
      HA.castX ((partialRel (dA A) R I J).obj K') eb (shF A R I J K K' hK b a hab x) := by
  subst ea
  subst eb
  rfl

theorem fwd_vertex (K : KSet X) (I : Finset ι) (x : ((boundaryK A R I I).obj K).X (0 + 1)) :
    fwd A R h K 0 (HA.vertexInclAux (bdDiagram A R h K) I (0 + 1) x) =
      HA.vertexInclAux (relDiagram (dA A) R h (bdK A K)) I 0
        (shF A R I I K (bdK A K) (mem_bdK A K) 0 (0 + 1) rfl x) := by
  unfold HA.vertexInclAux
  simp only [LinearMap.comp_apply]
  rw [fwd_in, colF_in, sg_zero, one_smul]
  congr 2

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.BoundaryId
end
