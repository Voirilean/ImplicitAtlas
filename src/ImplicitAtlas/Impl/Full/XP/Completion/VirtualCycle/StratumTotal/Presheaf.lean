import Mathlib
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Impl.Full.VA.VirtualPresheaves.Diagrams
import ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.Basic

/-!
# The stratified virtual cochains as a presheaf on compacta

Pardon, arXiv:1309.2370v6, Definition 6.2.2: `K ↦ C_vir(K, S; A)` with the restriction maps
induced stratum by stratum, and the naturality of (6.2.6)–(6.2.7) in `K`.
-/

open CategoryTheory CategoryTheory.Limits
open scoped DirectSum TensorProduct Classical

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1600000

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

section Flag
variable {R : Type} [CommRing R] {κ : Type} [DecidableEq κ] [Fintype κ]

theorem flagSumMap_flagD {F G : HA.Diagram R (Finset κ)} (u : HA.DiagramHom F G) (q : ℤ)
    (x : HA.flagSum F q) :
    HA.flagD G q (HA.flagSumMap u q x) = HA.flagSumMap u (q+1) (HA.flagD F q x) := by
  have e := (HA.totalMap u).comm q (q+1)
  rw [HA.totalDiagram_d, HA.totalDiagram_d] at e
  exact ConcreteCategory.congr_hom e x

theorem flagShift_flagSumMap {F G F' G' : HA.Diagram R (Finset κ)}
    (u : HA.DiagramHom F F') (v : HA.DiagramHom G G') (k : ℤ)
    (f : ∀ (a b : Finset κ) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (f' : ∀ (a b : Finset κ) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F'.obj a b h).X m →ₗ[R] (G'.obj a b h).X m'))
    (hc : ∀ (a b : Finset κ) (h : a ≤ b) (m m' : ℤ) (e : m' = m + k) (x : (F.obj a b h).X m),
      (v.app a b h).f m' (f a b h m m' e x) = f' a b h m m' e ((u.app a b h).f m x))
    (q q' : ℤ) (hq : q' = q + k) (x : HA.flagSum F q) :
    HA.flagSumMap v q' (flagShift F G k f q q' hq x) =
      flagShift F' G' k f' q q' hq (HA.flagSumMap u q x) := by
  have key : (HA.flagSumMap v q').comp (flagShift F G k f q q' hq) =
      (flagShift F' G' k f' q q' hq).comp (HA.flagSumMap u q) := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, flagShift_in, HA.flagSumMap_in,
      HA.flagColumnMap_in, HA.flagSumMap_in, HA.flagColumnMap_in, flagShift_in]
    exact congrArg (fun z => HA.flagSumIn G' p q' (HA.flagIn G' p (q'+(p:ℤ)) σ z))
      (hc _ _ _ _ _ _ y)
  exact LinearMap.congr_fun key x

end Flag

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)

/-! ## Restriction on one stratum -/

section Restrict
variable {K L : KSet X} (hKL : L.1 ⊆ K.1)

/-- Restriction of the interval diagram of `X_{≤ s}` along `L ⊆ K`. -/
def strataRes (s : S) :
    HA.DiagramHom (stratumDiagram SA hv R h K s) (stratumDiagram SA hv R h L s) :=
  relDiagramRes (closedAtlas SA hv s) R h (closedK SA K s) (closedK SA L s)
    (Set.preimage_mono hKL)

theorem fixStratum_res {s t : S} (hst : s ≤ t) (I J : Finset ι) :
    fixStratum SA hv I J R K hst ≫
      twistedRestrict (closedAtlas SA hv t) R I J (closedK SA K t) (closedK SA L t)
        (Set.preimage_mono hKL) =
    twistedRestrict (closedAtlas SA hv s) R I J (closedK SA K s) (closedK SA L s)
        (Set.preimage_mono hKL) ≫ fixStratum SA hv I J R L hst := by
  unfold fixStratum twistedRestrict
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawStratum rawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem fixTop_res (s : S) (I J : Finset ι)
    (w : ↥(deform (closedAtlas SA hv s) I J) → R) (hw : IsLocallyConstant w)
    (hg : ∀ g p, w (deformAct (closedAtlas SA hv s) I J g p) = w p) :
    fixTop SA hv I J R K s w hw hg ≫ twistedRestrict SA.atlas R I J K L hKL =
    twistedRestrict (closedAtlas SA hv s) R I J (closedK SA K s) (closedK SA L s)
        (Set.preimage_mono hKL) ≫ fixTop SA hv I J R L s w hw hg := by
  unfold fixTop twistedRestrict
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawTop rawRestrict weightedPush
  rw [Category.assoc, HA.pairMap_comp,
    ← Category.assoc (HA.pairMap R _ _ (ContinuousMap.id _) _),
    ← weightPair_natural _ _ (ContinuousMap.id _) _ w hw w hw (fun _ => rfl), Category.assoc,
    HA.pairMap_comp]
  rfl

theorem fixBdy_res {s : S} (hs : s ∈ SA.baseStrata.boundary) (I J : Finset ι)
    (w : ↥(deform (closedAtlas SA hv s) I J) → R) (hw : IsLocallyConstant w)
    (hg : ∀ g p, w (deformAct (closedAtlas SA hv s) I J g p) = w p) :
    fixBdy SA hv I J R K hs w hw hg ≫ boundaryRestrict SA.atlas R I J K L hKL =
    twistedRestrict (closedAtlas SA hv s) R I J (closedK SA K s) (closedK SA L s)
        (Set.preimage_mono hKL) ≫ fixBdy SA hv I J R L hs w hw hg := by
  unfold fixBdy twistedRestrict boundaryRestrict
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawBdy rawRestrict boundaryRawRestrict weightedPush
  rw [Category.assoc, HA.pairMap_comp,
    ← Category.assoc (HA.pairMap R _ _ (ContinuousMap.id _) _),
    ← weightPair_natural _ _ (ContinuousMap.id _) _ w hw w hw (fun _ => rfl), Category.assoc,
    HA.pairMap_comp]
  rfl

theorem fixStratumBdy_res {t s : S} (hts : t < s) (I J : Finset ι) :
    fixStratumBdy SA hv hts I J R K ≫
      boundaryRestrict (closedAtlas SA hv s) R I J (closedK SA K s) (closedK SA L s)
        (Set.preimage_mono hKL) =
    twistedRestrict (closedAtlas SA hv t) R I J (closedK SA K t) (closedK SA L t)
        (Set.preimage_mono hKL) ≫ fixStratumBdy SA hv hts I J R L := by
  unfold fixStratumBdy twistedRestrict boundaryRestrict
  erw [fixedMap_comp, fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawStratumBdy rawRestrict boundaryRawRestrict
  rw [HA.pairMap_comp, HA.pairMap_comp]
  rfl

theorem pushOp_res {s t : S} (hst : s ≤ t) (k : ℤ)
    (hk : SA.baseStrata.dim t = SA.baseStrata.dim s + k) (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    HA.flagSumMap (strataRes SA hv R h hKL t) q' (pushOp SA hv R h K hst k hk q q' hq x) =
      pushOp SA hv R h L hst k hk q q' hq (HA.flagSumMap (strataRes SA hv R h hKL s) q x) := by
  refine flagShift_flagSumMap _ _ k _ _ (fun I J _ m m' e y => ?_) q q' hq x
  refine regradeShift_natural _ _
    (twistedRestrict (closedAtlas SA hv s) R I J (closedK SA K s) (closedK SA L s)
      (Set.preimage_mono hKL))
    (twistedRestrict (closedAtlas SA hv t) R I J (closedK SA K t) (closedK SA L t)
      (Set.preimage_mono hKL)) (fun i z => ?_) _ _ _ _ _ y
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f i) (fixStratum_res SA hv R hKL hst I J)) z

theorem topOp_res {s : S} (w : StratumWeight SA s) (k : ℤ) (hk : SA.baseStrata.dim s + k = d)
    (q q' : ℤ) (hq : q' = q + k) (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    HA.flagSumMap (absDiagramRes SA.atlas R h K L hKL) q' (topOp SA hv R h K w k hk q q' hq x) =
      topOp SA hv R h L w k hk q q' hq (HA.flagSumMap (strataRes SA hv R h hKL s) q x) := by
  refine flagShift_flagSumMap _ _ k _ _ (fun I J _ m m' e y => ?_) q q' hq x
  have n := ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f m') ((partialIncl SA.atlas R I J).naturality K L hKL))
    (regradeShift (fun i => ((fixTop SA hv I J R K s (onDeform SA hv R w I J)
        (onDeform_lc SA hv R w I J) (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
      (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
      (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m m' (by omega) y)
  refine n.symm.trans (congrArg (((partialIncl SA.atlas R I J).app L).f m') ?_)
  refine regradeShift_natural _ _
    (twistedRestrict (closedAtlas SA hv s) R I J (closedK SA K s) (closedK SA L s)
      (Set.preimage_mono hKL))
    (twistedRestrict SA.atlas R I J K L hKL) (fun i z => ?_) _ _ _ _ _ y
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f i) (fixTop_res SA hv R hKL s I J _ _ _)) z

theorem bdyOp_res {s : S} (hs : s ∈ SA.baseStrata.boundary) (w : StratumWeight SA s) (k : ℤ)
    (hk : SA.baseStrata.dim s + 1 + k = d) (q q' : ℤ) (hq : q' = q + k)
    (x : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    HA.flagSumMap (absDiagramRes SA.atlas R h K L hKL) q'
        (bdyOp SA hv R h K hs w k hk q q' hq x) =
      bdyOp SA hv R h L hs w k hk q q' hq (HA.flagSumMap (strataRes SA hv R h hKL s) q x) := by
  refine flagShift_flagSumMap _ _ k _ _ (fun I J _ m m' e y => ?_) q q' hq x
  change ((partialAbs SA.atlas R I J).res K L hKL).f m'
      (HA.shiftSign R m • ((regradeShift (fun i => ((fixBdy SA hv I J R K hs
          (onDeform SA hv R w I J) (onDeform_lc SA hv R w I J)
          (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
        (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
        (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega) y,
          (0 : ((partialRel SA.atlas R I J).obj K).X m')) :
        ((boundaryK SA.atlas R I J).obj K).X (m'+1) × ((partialRel SA.atlas R I J).obj K).X m')) =
    HA.shiftSign R m • ((regradeShift (fun i => ((fixBdy SA hv I J R L hs
          (onDeform SA hv R w I J) (onDeform_lc SA hv R w I J)
          (fun g p => onDeform_inv SA hv R w I J g p)).f i).hom)
        (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
        (d + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega)
          (((partialRel (closedAtlas SA hv s) R I J).res (closedK SA K s) (closedK SA L s)
            (Set.preimage_mono hKL)).f m y),
          (0 : ((partialRel SA.atlas R I J).obj L).X m')) :
        ((boundaryK SA.atlas R I J).obj L).X (m'+1) × ((partialRel SA.atlas R I J).obj L).X m')
  rw [map_smul]
  refine congrArg (HA.shiftSign R m • ·) ?_
  rw [ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.partialAbs_res_apply, map_zero]
  refine congrArg (fun z => ((z, 0) : ((boundaryK SA.atlas R I J).obj L).X (m'+1) ×
    ((partialRel SA.atlas R I J).obj L).X m')) ?_
  refine regradeShift_natural _ _
    (twistedRestrict (closedAtlas SA hv s) R I J (closedK SA K s) (closedK SA L s)
      (Set.preimage_mono hKL))
    (boundaryRestrict SA.atlas R I J K L hKL) (fun i z => ?_) _ _ _ _ _ y
  exact ConcreteCategory.congr_hom
    (congrArg (fun φ => φ.f i) (fixBdy_res SA hv R hKL hs I J _ _ _)) z

/-! ## Restriction of the total complex -/

/-- Restriction of one degree of the stratified total complex. -/
def resTerm (q : ℤ) : StratumTerm SA hv R h K q →ₗ[R] StratumTerm SA hv R h L q :=
  DirectSum.toModule R S _ fun s => (stratumIn SA hv R h L s q).comp
    (TensorProduct.map (HA.flagSumMap (strataRes SA hv R h hKL s) q) LinearMap.id)

theorem resTerm_in (s : S) (q : ℤ) (z : stratumSummand SA hv R h K s q) :
    resTerm SA hv R h hKL q (stratumIn SA hv R h K s q z) =
      stratumIn SA hv R h L s q
        (TensorProduct.map (HA.flagSumMap (strataRes SA hv R h hKL s) q) LinearMap.id z) := by
  simp only [resTerm, stratumIn, DirectSum.toModule_lof, LinearMap.comp_apply]

theorem resTerm_tmul (s : S) (q : ℤ) (γ : HA.flagSum (stratumDiagram SA hv R h K s) q)
    (v : lineR SA R s) :
    resTerm SA hv R h hKL q (stratumIn SA hv R h K s q (γ ⊗ₜ[R] v)) =
      stratumIn SA hv R h L s q (HA.flagSumMap (strataRes SA hv R h hKL s) q γ ⊗ₜ[R] v) := by
  rw [resTerm_in]
  rfl

theorem resTerm_stratumD (q : ℤ) (x : StratumTerm SA hv R h K q) :
    resTerm SA hv R h hKL (q+1) (stratumD SA hv R h K q x) =
      stratumD SA hv R h L q (resTerm SA hv R h hKL q x) := by
  have key : (resTerm SA hv R h hKL (q+1)).comp (stratumD SA hv R h K q) =
      (stratumD SA hv R h L q).comp (resTerm SA hv R h hKL q) := by
    refine DirectSum.linearMap_ext R fun s => ?_
    refine TensorProduct.ext' fun γ v => ?_
    change resTerm SA hv R h hKL (q+1) (stratumD SA hv R h K q
        (stratumIn SA hv R h K s q (γ ⊗ₜ[R] v))) =
      stratumD SA hv R h L q (resTerm SA hv R h hKL q (stratumIn SA hv R h K s q (γ ⊗ₜ[R] v)))
    rw [resTerm_tmul, stratumD_tmul, stratumD_tmul, map_add, map_smul, map_sum, resTerm_tmul,
      flagSumMap_flagD]
    refine congrArg₂ (· + ·) rfl (congrArg (HA.shiftSign R q • ·) ?_)
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h'
    · rw [resTerm_tmul, pushOp_res]
    · rw [map_zero]
  exact LinearMap.congr_fun key x

end Restrict

theorem resTerm_id (K : KSet X) (q : ℤ) :
    resTerm SA hv R h (Set.Subset.refl K.1) q = LinearMap.id := by
  have e : ∀ s : S, HA.flagSumMap (strataRes SA hv R h (Set.Subset.refl K.1) s) q =
      LinearMap.id := fun s => by
    have e1 : strataRes SA hv R h (Set.Subset.refl K.1) s =
        HA.DiagramHom.id (stratumDiagram SA hv R h K s) :=
      relDiagramRes_id (closedAtlas SA hv s) R h (closedK SA K s)
    rw [e1]
    exact congrArg (fun φ => (φ.f q).hom) (HA.totalMap_id (stratumDiagram SA hv R h K s))
  refine DirectSum.linearMap_ext R fun s => ?_
  refine TensorProduct.ext' fun γ v => ?_
  change resTerm SA hv R h (Set.Subset.refl K.1) q (stratumIn SA hv R h K s q (γ ⊗ₜ[R] v)) =
    stratumIn SA hv R h K s q (γ ⊗ₜ[R] v)
  rw [resTerm_tmul, e]
  rfl

theorem resTerm_comp {K L M : KSet X} (hKL : L.1 ⊆ K.1) (hLM : M.1 ⊆ L.1) (q : ℤ)
    (x : StratumTerm SA hv R h K q) :
    resTerm SA hv R h hLM q (resTerm SA hv R h hKL q x) =
      resTerm SA hv R h (hLM.trans hKL) q x := by
  have e : ∀ (s : S) (γ : HA.flagSum (stratumDiagram SA hv R h K s) q),
      HA.flagSumMap (strataRes SA hv R h hLM s) q
          (HA.flagSumMap (strataRes SA hv R h hKL s) q γ) =
        HA.flagSumMap (strataRes SA hv R h (hLM.trans hKL) s) q γ := fun s γ => by
    have e1 : HA.DiagramHom.comp (strataRes SA hv R h hKL s) (strataRes SA hv R h hLM s) =
        strataRes SA hv R h (hLM.trans hKL) s :=
      relDiagramRes_comp (closedAtlas SA hv s) R h (closedK SA K s) (closedK SA L s)
        (closedK SA M s) (Set.preimage_mono hKL) (Set.preimage_mono hLM)
    exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f q)
      ((HA.totalMap_comp _ _).symm.trans (congrArg HA.totalMap e1))) γ
  have key : (resTerm SA hv R h hLM q).comp (resTerm SA hv R h hKL q) =
      resTerm SA hv R h (hLM.trans hKL) q := by
    refine DirectSum.linearMap_ext R fun s => ?_
    refine TensorProduct.ext' fun γ v => ?_
    change resTerm SA hv R h hLM q (resTerm SA hv R h hKL q
        (stratumIn SA hv R h K s q (γ ⊗ₜ[R] v))) =
      resTerm SA hv R h (hLM.trans hKL) q (stratumIn SA hv R h K s q (γ ⊗ₜ[R] v))
    rw [resTerm_tmul, resTerm_tmul, resTerm_tmul, e]
  exact LinearMap.congr_fun key x

/-! ## The presheaf of stratified virtual cochains -/

variable (hA : CoboundaryAnticommute SA)

/-- The restriction cochain map. -/
def resTotal {K L : KSet X} (hKL : L.1 ⊆ K.1) :
    stratumTotal SA hv R h K hA ⟶ stratumTotal SA hv R h L hA where
  f q := ModuleCat.ofHom (resTerm SA hv R h hKL q)
  comm' i j hij := by
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rw [stratumTotal_d, stratumTotal_d]
    exact (resTerm_stratumD SA hv R h hKL i x).symm

/-- `K ↦ C_vir(K, S; A)`. -/
def stratumK : HA.KComplex R X where
  obj K := stratumTotal SA hv R h K hA
  res K L hKL := resTotal SA hv R h hA hKL
  res_id K := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    exact congrArg ModuleCat.ofHom (resTerm_id SA hv R h K q)
  res_comp K L M hKL hLM := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact resTerm_comp SA hv R h hKL hLM q x

/-! ## Naturality of (6.2.6)–(6.2.7) -/

variable (F : StratumFrames SA)

theorem topPart_res {K L : KSet X} (hKL : L.1 ⊆ K.1) (s : S) (q : ℤ)
    (v : (SA.orientData.line s).carrier) (γ : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    HA.flagSumMap (absDiagramRes SA.atlas R h K L hKL) q (topPart SA hv R h K F s q v γ) =
      topPart SA hv R h L F s q v (HA.flagSumMap (strataRes SA hv R h hKL s) q γ) := by
  unfold topPart
  split_ifs with ht
  · exact topOp_res SA hv R h hKL (F.weight SA s ht v) 0 (by omega) q q (by omega) γ
  · simp only [AddMonoidHom.zero_apply, LinearMap.zero_apply, map_zero]

theorem bdyPart_res {K L : KSet X} (hKL : L.1 ⊆ K.1) (s : S) (q : ℤ)
    (v : (SA.orientData.line s).carrier) (γ : HA.flagSum (stratumDiagram SA hv R h K s) q) :
    HA.flagSumMap (absDiagramRes SA.atlas R h K L hKL) q (bdyPart SA hv R h K F s q v γ) =
      bdyPart SA hv R h L F s q v (HA.flagSumMap (strataRes SA hv R h hKL s) q γ) := by
  unfold bdyPart
  split_ifs with hs
  · rw [AddMonoidHom.finset_sum_apply, AddMonoidHom.finset_sum_apply, LinearMap.sum_apply,
      LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h'
    · exact bdyOp_res SA hv R h hKL hs.1 _ 0 (by omega) q q (by omega) γ
    · simp only [AddMonoidHom.zero_apply, LinearMap.zero_apply, map_zero]
  · simp only [AddMonoidHom.zero_apply, LinearMap.zero_apply, map_zero]

theorem stratumProjection_res {K L : KSet X} (hKL : L.1 ⊆ K.1) (q : ℤ)
    (x : StratumTerm SA hv R h K q) :
    HA.flagSumMap (absDiagramRes SA.atlas R h K L hKL) q (stratumProjection SA hv R h K F q x) =
      stratumProjection SA hv R h L F q (resTerm SA hv R h hKL q x) := by
  have key : (HA.flagSumMap (absDiagramRes SA.atlas R h K L hKL) q).comp
        (stratumProjection SA hv R h K F q) =
      (stratumProjection SA hv R h L F q).comp (resTerm SA hv R h hKL q) := by
    refine DirectSum.linearMap_ext R fun s => ?_
    refine line_ext fun γ v => ?_
    change HA.flagSumMap (absDiagramRes SA.atlas R h K L hKL) q (stratumProjection SA hv R h K F q
        (stratumIn SA hv R h K s q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) =
      stratumProjection SA hv R h L F q (resTerm SA hv R h hKL q
        (stratumIn SA hv R h K s q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))))
    have eb : ∀ (K' : KSet X) (γ' : HA.flagSum (stratumDiagram SA hv R h K' s) q),
        bdySummand SA hv R h K' F s q (γ' ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)) =
          bdyPart SA hv R h K' F s q v γ' :=
      fun K' γ' => (liftLine_tmul _ _ _ _).trans (one_smul _ _)
    have et : ∀ (K' : KSet X) (γ' : HA.flagSum (stratumDiagram SA hv R h K' s) q),
        topSummand SA hv R h K' F s q (γ' ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)) =
          topPart SA hv R h K' F s q v γ' :=
      fun K' γ' => (liftLine_tmul _ _ _ _).trans (one_smul _ _)
    rw [resTerm_tmul, stratumProjection_in, stratumProjection_in, map_add]
    refine (congrArg₂ (· + ·) (congrArg _ (eb K γ)) (congrArg _ (et K γ))).trans ?_
    refine Eq.trans ?_ (congrArg₂ (· + ·) (eb L _).symm (et L _).symm)
    exact congrArg₂ (· + ·) (bdyPart_res SA hv R h F hKL s q v γ)
      (topPart_res SA hv R h F hKL s q v γ)
  exact LinearMap.congr_fun key x

/-- (6.2.6) as a map of presheaves of complexes. -/
def projK (hI : InteriorFacesCancel SA F) :
    HA.KArrow (stratumK SA hv R h hA) (virtualAbs SA.atlas R h) where
  app K := stratumProjectionMap SA hv R h K F hA hI
  naturality K L hKL := by
    refine HomologicalComplex.hom_ext _ _ fun q => ?_
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (stratumProjection_res SA hv R h F hKL q x).symm

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
