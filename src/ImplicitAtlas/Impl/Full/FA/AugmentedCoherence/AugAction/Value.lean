import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Slice
import ImplicitAtlas.Specs.Full.GA.OrientationBaseChange

/-!
Naturality of the local description `IsConeValueAt` of the identification (4.3.1) under an
isomorphism of implicit atlases over a homeomorphism of the base spaces (Pardon,
arXiv:1309.2370v6, Lemma 4.3.2 and Definition 5.1.1).
-/

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.GA.UniversalIdent
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.Enlargement.Reindex

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

/-! ### Point homology -/

section Point

variable {R : Type} [CommRing R]

theorem castL_pointMap {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (u : U) (v : V)
    {n m : ℕ} (h : n = m) (f : C(U, V)) (hf : Set.MapsTo f {u}ᶜ {v}ᶜ) (a : HA.pointH R u n) :
    castL v h (HA.pointMap R u v n f hf a) = HA.pointMap R u v m f hf (castL u h a) := by
  subst h
  rfl

theorem castL_trans {U : Type} [TopologicalSpace U] (u : U) {n m k : ℕ} (h : n = m) (h' : m = k)
    (a : HA.pointH R u n) : castL u h' (castL u h a) = castL u (h.trans h') a := by
  subst h h'
  rfl

theorem castL_symm_cancel {U : Type} [TopologicalSpace U] (u : U) {n m : ℕ} (h : n = m)
    (a : HA.pointH R u m) : castL u h (castL u h.symm a) = a := by
  subst h
  rfl

theorem pointMap_cancel {U V : Type} [TopologicalSpace U] [TopologicalSpace V] (u : U) (v : V)
    (n : ℕ) (f : C(U, V)) (g : C(V, U)) (gf : ∀ z, g (f z) = z)
    (hf : Set.MapsTo f {u}ᶜ {v}ᶜ) (hg : Set.MapsTo g {v}ᶜ {u}ᶜ) (a : HA.pointH R u n) :
    HA.pointMap R v u n g hg (HA.pointMap R u v n f hf a) = a := by
  rw [← ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp R u v u n f g hf hg a]
  exact ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_pointMap_id R u n (g.comp f) gf
    (hg.comp hf) a

theorem extX_inv_natural {m m' : ℤ} (em : m = m') {C D : ChainComplex (ModuleCat.{0} R) ℕ}
    (f : C ⟶ D) (n : ℕ) (z : ℤ) (h1 : (chainIndex m).f n = z) (h2 : (chainIndex m').f n = z) :
    (C.extendXIso (chainIndex m) h1).inv ≫
        ((HA.regradeFunctor R m).map f ≫
          eqToHom (congrArg (fun k : ℤ => (HA.regradeFunctor R k).obj D) em)).f z =
      f.f n ≫ (D.extendXIso (chainIndex m') h2).inv := by
  subst em
  rw [eqToHom_refl, Category.comp_id]
  show (C.extendXIso (chainIndex m) h1).inv ≫
    (HomologicalComplex.extendMap f (chainIndex m)).f z = _
  rw [HomologicalComplex.extendMap_f f (chainIndex m) h1, Iso.inv_hom_id_assoc]

theorem coneMapC_isIso {A B A' B' : HA.ComplexOf R} (u : A ⟶ B) (u' : A' ⟶ B') (f : A ⟶ A')
    (g : B ⟶ B') (h : ∀ (n : ℤ) (x : A.X n), u'.f n (f.f n x) = g.f n (u.f n x))
    [IsIso f] [IsIso g] : IsIso (HA.coneMapC u u' f g h) := by
  have hc : ∀ n, IsIso ((HA.coneMapC u u' f g h).f n) := by
    intro n
    haveI : IsIso (f.f (n + 1)) :=
      (inferInstance : IsIso ((HomologicalComplex.eval _ _ (n + 1)).map f))
    haveI : IsIso (g.f n) :=
      (inferInstance : IsIso ((HomologicalComplex.eval _ _ n).map g))
    exact (LinearEquiv.prod (asIso (f.f (n + 1))).toLinearEquiv
      (asIso (g.f n)).toLinearEquiv).toModuleIso.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

end Point

theorem obsLineIso_castL {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {L : GA.Labels.{0, 0} ι}
    {M : GA.Labels.{0, 0} κ} {I : Finset ι} {K : Finset κ} (ψ : FinIso L I M K)
    (R : Type) [CommRing R] (l : ℕ) (hl0 : GA.dimE L I = l) (hl : GA.dimE M K = l)
    (a : HA.pointH R (0 : GA.E L I) l) :
    (obsLineIso ψ R).hom (castL (0 : GA.E L I) hl0.symm a) =
      castL (0 : GA.E M K) hl.symm
        (HA.pointMap R (0 : GA.E L I) (0 : GA.E M K) l (obsMapC ψ) (obsMapC_mapsTo ψ) a) := by
  subst hl0
  apply eq_of_heq
  exact (obsLineIso_heq ψ R a).trans (castL_heq (0 : GA.E M K) hl.symm _).symm

/-! ### The local description at arbitrary names of the degrees -/

section Deg

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

/-- `IsConeValueAt` with the degrees of the two factors named. -/
def IsConeValueAtDeg (u : GA.NormalProductLaws A R)
    (W : (HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
    (x : X)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop) : Prop :=
  (∀ (I : Finset ι) (y : A.Regular I) (p : GA.Foot A.transitions ∅ I y.val (A.base x))
      (hy : y.val ∉ A.charts.bd I) (k l : ℕ) (hk : GA.regDim A I = k)
      (hl : GA.dimE A.lab (Finset.univ \ I) = l)
      (hN : (chainIndex (chainShift A)).f (k + l) = 0)
      (b : (sliceChains A R I (pointK x)).X (k + l))
      (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0),
      (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).2 =
        ((HA.vertexIncl (relDiagram A R h (pointK x)) I).f 0).hom
          (((twistedChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hN).inv.hom
            (((sliceChainMap A R I (pointK x)).f (k + l)).hom b)) →
      (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx →
      ∀ (w : GA.ObsLine A.lab I R) (c : GA.interiorLine A I y R), int I y p hy w c →
      ∀ (v : HA.pointH R (0 : GA.E A.lab (Finset.univ \ I)) l)
        (ζ : (slicePair A R I y).cycles (k + l)),
        ((slicePair A R I y).iCycles (k + l)).hom ζ =
          ((evalChains A.lab Finset.univ _ (sliceChainAct A R I (pointK x))
              (obsCross A R u I w (castL (0 : GA.E A.lab (Finset.univ \ I)) hl.symm v)) ≫
            toPoint (sliceSupport A I (pointK x)) (y, 0)
              (slice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f (k + l)).hom b →
        ((slicePair A R I y).homologyπ (k + l)).hom ζ =
          HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I)) k l
            (castL y hk (show HA.pointH R y (GA.regDim A I) from c) ⊗ₜ[R] v)) ∧
  (∀ (I : Finset ι) (y : GA.BoundaryRegular A I)
      (p : GA.Foot A.transitions ∅ I y.val.val (A.base x)) (k l : ℕ)
      (hk : GA.regDim A I - 1 = k) (hl : GA.dimE A.lab (Finset.univ \ I) = l)
      (hM : (chainIndex (chainShift A)).f (k + l) = 1)
      (a : (boundarySliceChains A R I (pointK x)).X (k + l))
      (Wx : (HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).cycles 0),
      (((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).iCycles 0).hom Wx).1 =
        ((HA.vertexIncl (bdDiagram A R h (pointK x)) I).f (0 + 1)).hom
          (((boundaryChains A R I I (pointK x)).extendXIso (chainIndex (chainShift A)) hM).inv.hom
            (((boundarySliceChainMap A R I (pointK x)).f (k + l)).hom a)) →
      (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow A R h)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
            (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).homologyπ
            0).hom W) =
        ((HA.cone ((virtualBoundaryArrow A R h).app (pointK x))).homologyπ 0).hom Wx →
      ∀ (w : GA.ObsLine A.lab I R) (c : GA.boundaryLine A I y.val y.property R),
        bdv I y p w c →
      ∀ (v : HA.pointH R (0 : GA.E A.lab (Finset.univ \ I)) l)
        (ζ : (boundarySlicePair A R I y).cycles (k + l)),
        ((boundarySlicePair A R I y).iCycles (k + l)).hom ζ =
          ((evalChains A.lab Finset.univ _ (boundarySliceChainAct A R I (pointK x))
              (obsCross A R u I w (castL (0 : GA.E A.lab (Finset.univ \ I)) hl.symm v)) ≫
            toPoint (boundarySliceSupport A I (pointK x)) (y, 0)
              (boundarySlice_point_mem A I (pointK x) x (Set.mem_singleton x) y p)).f
              (k + l)).hom a →
        ((boundarySlicePair A R I y).homologyπ (k + l)).hom ζ =
          HA.pointCross R u.leibniz y (0 : GA.E A.lab (Finset.univ \ I)) k l
            (castL y hk (show HA.pointH R y (GA.regDim A I - 1) from c) ⊗ₜ[R] v))

theorem isConeValueAt_iff_deg (u : GA.NormalProductLaws A R)
    (W : (HA.cone ((virtualBoundaryArrow A R h).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
    (x : X)
    (int : ∀ (I : Finset ι) (y : A.Regular I), GA.Foot A.transitions ∅ I y.val (A.base x) →
      y.val ∉ A.charts.bd I → GA.ObsLine A.lab I R → GA.interiorLine A I y R → Prop)
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular A I),
      GA.Foot A.transitions ∅ I y.val.val (A.base x) → GA.ObsLine A.lab I R →
      GA.boundaryLine A I y.val y.property R → Prop) :
    IsConeValueAt A R h u W x int bdv ↔ IsConeValueAtDeg A R h u W x int bdv := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun I y p hy k l hk hl => ?_, fun I y p k l hk hl => ?_⟩
    · subst hk hl
      intro hN b Wx hWx hres w c hc v ζ hζ
      exact h1 I y p hy hN b Wx hWx hres w c hc v ζ hζ
    · subst hk hl
      intro hM a Wx hWx hres w c hc v ζ hζ
      exact h2 I y p hM a Wx hWx hres w c hc v ζ hζ
  · rintro ⟨h1, h2⟩
    refine ⟨fun I y p hy hN b Wx hWx hres w c hc v ζ hζ => ?_,
      fun I y p hM a Wx hWx hres w c hc v ζ hζ => ?_⟩
    · exact h1 I y p hy _ _ rfl rfl hN b Wx hWx hres w c hc v ζ hζ
    · exact h2 I y p _ _ rfl rfl hM a Wx hWx hres w c hc v ζ hζ

end Deg

/-! ### Transport -/

section Transport

variable {X Y ι κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [DecidableEq ι] [Fintype ι]
  [DecidableEq κ] [Fintype κ] {d e : ℤ} {P : GA.Atlas X ι d} {Q : GA.Atlas Y κ e}
  (Φ : Iso P Q)

theorem regDim_emb (I : Finset ι) : GA.regDim Q (emb Φ I) = GA.regDim P I := by
  unfold GA.regDim
  rw [← dimE_eq (finI Φ I)]
  exact congrArg (fun n : ℤ => (n + (GA.dimE P.lab I : ℤ)).toNat) Φ.toAtlasMap.dim_eq.symm

theorem regMap_mapsTo (I : Finset ι) (y : P.Regular I) :
    Set.MapsTo (regMap Φ I) {y}ᶜ {regMap Φ I y}ᶜ := by
  intro z hz h
  have := congrArg (regInv Φ I) (Set.mem_singleton_iff.1 h)
  rw [regInv_regMap, regInv_regMap] at this
  exact hz this

theorem regInv_mapsTo (I : Finset ι) (y : P.Regular I) :
    Set.MapsTo (regInv Φ I) {regMap Φ I y}ᶜ {y}ᶜ := by
  intro z hz h
  have := congrArg (regMap Φ I) (Set.mem_singleton_iff.1 h)
  rw [regMap_regInv] at this
  exact hz this

theorem bregMap_bregInv (I : Finset ι) (y : GA.BoundaryRegular Q (emb Φ I)) :
    bregMap Φ I (bregInv Φ I y) = y :=
  Subtype.ext (regMap_regInv Φ I y.val)

theorem bregInv_bregMap (I : Finset ι) (y : GA.BoundaryRegular P I) :
    bregInv Φ I (bregMap Φ I y) = y :=
  Subtype.ext (regInv_regMap Φ I y.val)

theorem bregMap_mapsTo (I : Finset ι) (y : GA.BoundaryRegular P I) :
    Set.MapsTo (bregMap Φ I) {y}ᶜ {bregMap Φ I y}ᶜ := by
  intro z hz h
  have := congrArg (bregInv Φ I) (Set.mem_singleton_iff.1 h)
  rw [bregInv_bregMap, bregInv_bregMap] at this
  exact hz this

theorem bregInv_mapsTo (I : Finset ι) (y : GA.BoundaryRegular P I) :
    Set.MapsTo (bregInv Φ I) {bregMap Φ I y}ᶜ {y}ᶜ := by
  intro z hz h
  have := congrArg (bregMap Φ I) (Set.mem_singleton_iff.1 h)
  rw [bregMap_bregInv] at this
  exact hz this

theorem corr_univ : Corr Φ ⟨Set.univ, isCompact_univ⟩ ⟨Set.univ, isCompact_univ⟩ :=
  fun _ => ⟨fun _ => trivial, fun _ => trivial⟩

theorem corr_point (x : X) : Corr Φ (pointK x) (pointK (Φ.σ x)) := fun _ =>
  Set.mem_singleton_iff.trans (Φ.σ.injective.eq_iff.trans Set.mem_singleton_iff.symm)

variable (R : Type) [CommRing R] (hP : GA.UnitsAt P.lab R) (hQ : GA.UnitsAt Q.lab R)

/-- The map of cones of `C_•vir(∂X) → C_•vir(X rel ∂)` over corresponding compacta. -/
def coneIso (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    HA.cone ((virtualBoundaryArrow P R hP).app Z) ⟶
      HA.cone ((virtualBoundaryArrow Q R hQ).app Z') :=
  HA.coneMapC _ _ (bdPhiZ Φ R hP hQ Z Z' hZ) (phiZ Φ R hP hQ Z Z' hZ) (fun n z =>
    (congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m n) z)
      (virtualArrow_natural Φ R hP hQ Z Z' hZ)).symm)

theorem coneIso_isIso (Z : KSet X) (Z' : KSet Y) (hZ : Corr Φ Z Z') :
    IsIso (coneIso Φ R hP hQ Z Z' hZ) := by
  haveI := bdPhiZ_isIso Φ R hP hQ Z Z' hZ
  haveI := phiZ_isIso Φ R hP hQ Z Z' hZ
  exact coneMapC_isIso _ _ _ _ _

theorem coneIso_res (K L : KSet X) (h : L.1 ⊆ K.1) (K' L' : KSet Y) (h' : L'.1 ⊆ K'.1)
    (hK : Corr Φ K K') (hL : Corr Φ L L') :
    (HA.kCone (virtualBoundaryArrow P R hP)).res K L h ≫ coneIso Φ R hP hQ L L' hL =
      coneIso Φ R hP hQ K K' hK ≫ (HA.kCone (virtualBoundaryArrow Q R hQ)).res K' L' h' := by
  apply HomologicalComplex.hom_ext
  intro i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a, b⟩
  refine Prod.ext ?_ ?_
  · exact congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m (i + 1)) a)
      (bdPhiZ_res Φ R hP hQ K L h K' L' h' hK hL)
  · exact congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m i) b)
      (phiZ_res Φ R hP hQ K L h K' L' h' hK hL)

/-- **Naturality of the local description (4.3.1).** -/
theorem isConeValueAt_transport (uP : GA.NormalProductLaws P R) (uQ : GA.NormalProductLaws Q R)
    (W : (HA.cone ((virtualBoundaryArrow P R hP).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
    (W' : (HA.cone ((virtualBoundaryArrow Q R hQ).app ⟨Set.univ, isCompact_univ⟩)).cycles 0)
    (hW : ((HA.cone ((virtualBoundaryArrow Q R hQ).app
          ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W' =
        ((coneIso Φ R hP hQ _ _ (corr_univ Φ)).f 0).hom
          (((HA.cone ((virtualBoundaryArrow P R hP).app
            ⟨Set.univ, isCompact_univ⟩)).iCycles 0).hom W))
    (x : X)
    (int : ∀ (I : Finset ι) (y : P.Regular I), GA.Foot P.transitions ∅ I y.val (P.base x) →
      y.val ∉ P.charts.bd I → GA.ObsLine P.lab I R → GA.interiorLine P I y R → Prop)
    (bdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular P I),
      GA.Foot P.transitions ∅ I y.val.val (P.base x) → GA.ObsLine P.lab I R →
      GA.boundaryLine P I y.val y.property R → Prop)
    (int' : ∀ (K : Finset κ) (y : Q.Regular K),
      GA.Foot Q.transitions ∅ K y.val (Q.base (Φ.σ x)) →
      y.val ∉ Q.charts.bd K → GA.ObsLine Q.lab K R → GA.interiorLine Q K y R → Prop)
    (bdv' : ∀ (K : Finset κ) (y : GA.BoundaryRegular Q K),
      GA.Foot Q.transitions ∅ K y.val.val (Q.base (Φ.σ x)) → GA.ObsLine Q.lab K R →
      GA.boundaryLine Q K y.val y.property R → Prop)
    (hint : ∀ (I : Finset ι) (y : P.Regular I)
      (p : GA.Foot P.transitions ∅ I y.val (P.base x)) (hy : y.val ∉ P.charts.bd I)
      (p' : GA.Foot Q.transitions ∅ (emb Φ I) (regMap Φ I y).val (Q.base (Φ.σ x)))
      (hy' : (regMap Φ I y).val ∉ Q.charts.bd (emb Φ I))
      (w : GA.ObsLine P.lab I R) (c : GA.interiorLine P I y R),
      int' (emb Φ I) (regMap Φ I y) p' hy' ((obsLineIso (finI Φ I) R).hom w)
        (castL (regMap Φ I y) (regDim_emb Φ I).symm
          (HA.pointMap R y (regMap Φ I y) (GA.regDim P I) (regMap Φ I)
            (regMap_mapsTo Φ I y) c)) →
      int I y p hy w c)
    (hbdv : ∀ (I : Finset ι) (y : GA.BoundaryRegular P I)
      (p : GA.Foot P.transitions ∅ I y.val.val (P.base x))
      (p' : GA.Foot Q.transitions ∅ (emb Φ I) (bregMap Φ I y).val.val (Q.base (Φ.σ x)))
      (w : GA.ObsLine P.lab I R) (c : GA.boundaryLine P I y.val y.property R),
      bdv' (emb Φ I) (bregMap Φ I y) p' ((obsLineIso (finI Φ I) R).hom w)
        (castL (bregMap Φ I y) (congrArg (fun n => n - 1) (regDim_emb Φ I)).symm
          (HA.pointMap R y (bregMap Φ I y) (GA.regDim P I - 1) (bregMap Φ I)
            (bregMap_mapsTo Φ I y) c)) →
      bdv I y p w c)
    (H : IsConeValueAt P R hP uP W x int bdv) :
    IsConeValueAt Q R hQ uQ W' (Φ.σ x) int' bdv' := by
  obtain ⟨H1, H2⟩ := (isConeValueAt_iff_deg P R hP uP W x int bdv).1 H
  rw [isConeValueAt_iff_deg]
  have hZ := corr_point Φ x
  have hE := memEmpty Φ
  haveI := coneIso_isIso Φ R hP hQ _ _ hZ
  have hWU : (HomologicalComplex.cyclesMap (coneIso Φ R hP hQ _ _ (corr_univ Φ)) 0).hom W =
      W' := by
    apply (ModuleCat.mono_iff_injective ((HA.cone ((virtualBoundaryArrow Q R hQ).app
      ⟨Set.univ, isCompact_univ⟩)).iCycles 0)).mp inferInstance
    refine Eq.trans ?_ hW.symm
    exact congrArg (fun m => ModuleCat.Hom.hom m W)
      (HomologicalComplex.cyclesMap_i (coneIso Φ R hP hQ _ _ (corr_univ Φ)) 0)
  -- the point cycle pulled back to `P`
  have key : ∀ Wx' : (HA.cone ((virtualBoundaryArrow Q R hQ).app (pointK (Φ.σ x)))).cycles 0,
      (HomologicalComplex.homologyMap
          ((HA.kCone (virtualBoundaryArrow Q R hQ)).res ⟨Set.univ, isCompact_univ⟩
            (pointK (Φ.σ x)) (Set.subset_univ _)) 0).hom
          (((HA.cone ((virtualBoundaryArrow Q R hQ).app
            ⟨Set.univ, isCompact_univ⟩)).homologyπ 0).hom W') =
        ((HA.cone ((virtualBoundaryArrow Q R hQ).app (pointK (Φ.σ x)))).homologyπ 0).hom Wx' →
      ∃ Wx : (HA.cone ((virtualBoundaryArrow P R hP).app (pointK x))).cycles 0,
        ((coneIso Φ R hP hQ _ _ hZ).f 0).hom
            (((HA.cone ((virtualBoundaryArrow P R hP).app (pointK x))).iCycles 0).hom Wx) =
          ((HA.cone ((virtualBoundaryArrow Q R hQ).app (pointK (Φ.σ x)))).iCycles 0).hom Wx' ∧
        (HomologicalComplex.homologyMap
            ((HA.kCone (virtualBoundaryArrow P R hP)).res ⟨Set.univ, isCompact_univ⟩ (pointK x)
              (Set.subset_univ _)) 0).hom
            (((HA.cone ((virtualBoundaryArrow P R hP).app
              ⟨Set.univ, isCompact_univ⟩)).homologyπ 0).hom W) =
          ((HA.cone ((virtualBoundaryArrow P R hP).app (pointK x))).homologyπ 0).hom Wx := by
    intro Wx' hres'
    let ψ := coneIso Φ R hP hQ _ _ hZ
    let Wx := (HomologicalComplex.cyclesMap (inv ψ) 0).hom Wx'
    have hWx : (HomologicalComplex.cyclesMap ψ 0).hom Wx = Wx' := by
      have := congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.cyclesMap m 0) Wx') (IsIso.inv_hom_id ψ)
      simp only [HomologicalComplex.cyclesMap_comp, HomologicalComplex.cyclesMap_id] at this
      exact this
    refine ⟨Wx, ?_, ?_⟩
    · refine Eq.trans ?_ (congrArg (fun z => ((HA.cone ((virtualBoundaryArrow Q R hQ).app
        (pointK (Φ.σ x)))).iCycles 0).hom z) hWx)
      exact (congrArg (fun m => ModuleCat.Hom.hom m Wx) (HomologicalComplex.cyclesMap_i ψ 0)).symm
    · have hinj : Function.Injective (HomologicalComplex.homologyMap ψ 0).hom :=
        (ModuleCat.mono_iff_injective _).mp inferInstance
      apply hinj
      have s1 := congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.homologyMap m 0)
        (((HA.cone ((virtualBoundaryArrow P R hP).app
          ⟨Set.univ, isCompact_univ⟩)).homologyπ 0).hom W))
        (coneIso_res Φ R hP hQ ⟨Set.univ, isCompact_univ⟩ (pointK x) (Set.subset_univ _)
          ⟨Set.univ, isCompact_univ⟩ (pointK (Φ.σ x)) (Set.subset_univ _) (corr_univ Φ) hZ)
      simp only [HomologicalComplex.homologyMap_comp] at s1
      have s2 := congrArg (fun m => ModuleCat.Hom.hom m W)
        (HomologicalComplex.homologyπ_naturality (coneIso Φ R hP hQ _ _ (corr_univ Φ)) 0)
      have s3 := congrArg (fun m => ModuleCat.Hom.hom m Wx) (HomologicalComplex.homologyπ_naturality ψ 0)
      refine s1.trans ?_
      refine (congrArg (fun z => (HomologicalComplex.homologyMap
        ((HA.kCone (virtualBoundaryArrow Q R hQ)).res ⟨Set.univ, isCompact_univ⟩
          (pointK (Φ.σ x)) (Set.subset_univ _)) 0).hom z)
        (s2.trans (congrArg (fun z => ((HA.cone ((virtualBoundaryArrow Q R hQ).app
          ⟨Set.univ, isCompact_univ⟩)).homologyπ 0).hom z) hWU))).trans ?_
      refine hres'.trans ?_
      exact (s3.trans (congrArg (fun z => ((HA.cone ((virtualBoundaryArrow Q R hQ).app
        (pointK (Φ.σ x)))).homologyπ 0).hom z) hWx)).symm
  refine ⟨?_, ?_⟩
  · intro K y' p' hy' k l hk hl hN b' Wx' hWx' hres' w' c' hc' v' ζ' hζ'
    obtain ⟨I, rfl⟩ := emb_surj Φ K
    obtain ⟨y, rfl⟩ : ∃ y, regMap Φ I y = y' := ⟨regInv Φ I y', regMap_regInv Φ I y'⟩
    have p : GA.Foot P.transitions ∅ I y.val (P.base x) :=
      Φ.foot_of ∅ ∅ hE I (emb Φ I) (memEmb Φ I) y.val (P.base x)
        (by rw [Φ.base hE]; exact p')
    have hy : y.val ∉ P.charts.bd I := fun h =>
      hy' ((Φ.bd_iff I (emb Φ I) (memEmb Φ I) y.val).2 h)
    have hk0 : GA.regDim P I = k := (regDim_emb Φ I).symm.trans hk
    have hl0 : GA.dimE P.lab (Finset.univ \ I) = l := (dimE_eq (finC Φ I)).trans hl
    have hN0 : (chainIndex (chainShift P)).f (k + l) = 0 :=
      (congrArg (fun m => (chainIndex m).f (k + l)) Φ.toAtlasMap.total_eq).trans hN
    haveI := sliceTw_isIso Φ R I _ _ hZ
    let b := ((inv (sliceTw Φ R I _ _ hZ)).f (k + l)).hom b'
    have hb : ((sliceTw Φ R I _ _ hZ).f (k + l)).hom b = b' :=
      congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m (k + l)) b')
        (IsIso.inv_hom_id (sliceTw Φ R I _ _ hZ))
    obtain ⟨Wx, hWxc, hresP⟩ := key Wx' hres'
    have hWxP : (((HA.cone ((virtualBoundaryArrow P R hP).app (pointK x))).iCycles 0).hom Wx).2 =
        ((HA.vertexIncl (relDiagram P R hP (pointK x)) I).f 0).hom
          (((twistedChains P R I I (pointK x)).extendXIso (chainIndex (chainShift P)) hN0).inv.hom
            (((sliceChainMap P R I (pointK x)).f (k + l)).hom b)) := by
      haveI := phiZ_isIso Φ R hP hQ _ _ hZ
      haveI : IsIso ((phiZ Φ R hP hQ _ _ hZ).f 0) :=
        (inferInstance : IsIso ((HomologicalComplex.eval _ _ 0).map (phiZ Φ R hP hQ _ _ hZ)))
      apply (ModuleCat.mono_iff_injective ((phiZ Φ R hP hQ _ _ hZ).f 0)).mp inferInstance
      refine (congrArg Prod.snd hWxc).trans (hWx'.trans ?_)
      have v1 := congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m 0)
        (((twistedChains P R I I (pointK x)).extendXIso (chainIndex (chainShift P)) hN0).inv.hom
          (((sliceChainMap P R I (pointK x)).f (k + l)).hom b)))
        (phiZ_vertex Φ R hP hQ _ _ hZ I)
      have v2 := congrArg (fun m => ModuleCat.Hom.hom m (((sliceChainMap P R I (pointK x)).f (k + l)).hom b))
        (extX_inv_natural Φ.toAtlasMap.total_eq (twisted Φ R I I _ _ hZ) (k + l) 0 hN0 hN)
      have v3 := congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m (k + l)) b)
        (slice_natural Φ R I _ _ hZ)
      refine Eq.trans ?_ v1.symm
      refine congrArg (fun z => ((HA.vertexIncl (relDiagram Q R hQ (pointK (Φ.σ x)))
        (emb Φ I)).f 0).hom z) ?_
      refine Eq.trans ?_ v2.symm
      refine congrArg (fun z => ((twistedChains Q R (emb Φ I) (emb Φ I)
        (pointK (Φ.σ x))).extendXIso (chainIndex (chainShift Q)) hN).inv.hom z) ?_
      exact (congrArg (fun z => ((sliceChainMap Q R (emb Φ I) (pointK (Φ.σ x))).f
        (k + l)).hom z) hb).symm.trans v3
    let d' := castL (regMap Φ I y) (regDim_emb Φ I)
      (show HA.pointH R (regMap Φ I y) (GA.regDim Q (emb Φ I)) from c')
    let c : HA.pointH R y (GA.regDim P I) :=
      HA.pointMap R (regMap Φ I y) y (GA.regDim P I) (regInv Φ I) (regInv_mapsTo Φ I y) d'
    have hcd : HA.pointMap R y (regMap Φ I y) (GA.regDim P I) (regMap Φ I)
        (regMap_mapsTo Φ I y) c = d' :=
      pointMap_cancel (regMap Φ I y) y (GA.regDim P I) (regInv Φ I) (regMap Φ I)
        (regMap_regInv Φ I) (regInv_mapsTo Φ I y) (regMap_mapsTo Φ I y) d'
    have hcc : castL (regMap Φ I y) (regDim_emb Φ I).symm
        (HA.pointMap R y (regMap Φ I y) (GA.regDim P I) (regMap Φ I)
          (regMap_mapsTo Φ I y) c) = c' :=
      (congrArg (fun z => castL (regMap Φ I y) (regDim_emb Φ I).symm z) hcd).trans
        (castL_symm_cancel (regMap Φ I y) (regDim_emb Φ I).symm _)
    let w := (obsLineIso (finI Φ I) R).inv w'
    have hww : (obsLineIso (finI Φ I) R).hom w = w' :=
      congrArg (fun m => ModuleCat.Hom.hom m w') (obsLineIso (finI Φ I) R).inv_hom_id
    have hc : int I y p hy w c :=
      hint I y p hy p' hy' w c (by rw [hww, hcc]; exact hc')
    have hsymm : Set.MapsTo (⟨(obsEq (finC Φ I)).symm, (obsEq (finC Φ I)).symm.continuous⟩ :
        C(GA.E Q.lab (Finset.univ \ emb Φ I), GA.E P.lab (Finset.univ \ I))) {0}ᶜ {0}ᶜ :=
      fun z hz h0 => hz ((obsEq (finC Φ I)).symm.map_eq_zero_iff.mp h0)
    let v : HA.pointH R (0 : GA.E P.lab (Finset.univ \ I)) l :=
      HA.pointMap R (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) 0 l _ hsymm v'
    have hvv0 : HA.pointMap R (0 : GA.E P.lab (Finset.univ \ I))
        (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) l (obsMapC (finC Φ I))
        (obsMapC_mapsTo (finC Φ I)) v = v' :=
      pointMap_cancel (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) 0 l _ (obsMapC (finC Φ I))
        (fun z => (obsEq (finC Φ I)).apply_symm_apply z) hsymm (obsMapC_mapsTo (finC Φ I)) v'
    have hvv : (obsLineIso (finC Φ I) R).hom
        (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v) =
          castL (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) hl.symm v' :=
      (obsLineIso_castL (finC Φ I) R l hl0 hl v).trans
        (congrArg (fun z => castL (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) hl.symm z) hvv0)
    have hfg : Set.MapsTo (sliceIncl Φ I) {(y, (0 : GA.E P.lab (Finset.univ \ I)))}ᶜ
        {(regMap Φ I y, (0 : GA.E Q.lab (Finset.univ \ emb Φ I)))}ᶜ := by
      intro z hz h
      have := congrArg (sliceInv Φ I) (Set.mem_singleton_iff.1 h)
      rw [sliceInv_sliceIncl] at this
      refine hz (this.trans ?_)
      exact Prod.ext (regInv_regMap Φ I y) (map_zero (obsEq (finC Φ I)).symm)
    have hgf : Set.MapsTo (sliceInv Φ I)
        {(regMap Φ I y, (0 : GA.E Q.lab (Finset.univ \ emb Φ I)))}ᶜ
        {(y, (0 : GA.E P.lab (Finset.univ \ I)))}ᶜ := by
      intro z hz h
      have := congrArg (sliceIncl Φ I) (Set.mem_singleton_iff.1 h)
      rw [sliceIncl_sliceInv] at this
      refine hz (this.trans ?_)
      exact Prod.ext rfl (map_zero (obsEq (finC Φ I)))
    let ι' : slicePair P R I y ⟶ slicePair Q R (emb Φ I) (regMap Φ I y) :=
      HA.pairMap R _ _ (sliceIncl Φ I) hfg
    haveI : IsIso ι' := pairMap_isIso _ _ _ (sliceInv Φ I) hfg hgf
      (sliceInv_sliceIncl Φ I) (sliceIncl_sliceInv Φ I)
    let ζ := (HomologicalComplex.cyclesMap (inv ι') (k + l)).hom ζ'
    have hζζ : (HomologicalComplex.cyclesMap ι' (k + l)).hom ζ = ζ' := by
      have := congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.cyclesMap m (k + l)) ζ')
        (IsIso.inv_hom_id ι')
      simp only [HomologicalComplex.cyclesMap_comp, HomologicalComplex.cyclesMap_id] at this
      exact this
    have hζ : ((slicePair P R I y).iCycles (k + l)).hom ζ =
        ((evalChains P.lab Finset.univ _ (sliceChainAct P R I (pointK x))
            (obsCross P R uP I w (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v)) ≫
          toPoint (sliceSupport P I (pointK x)) (y, 0)
            (slice_point_mem P I (pointK x) x (Set.mem_singleton x) y p)).f (k + l)).hom b := by
      haveI : IsIso (ι'.f (k + l)) :=
        (inferInstance : IsIso ((HomologicalComplex.eval _ _ (k + l)).map ι'))
      apply (ModuleCat.mono_iff_injective (ι'.f (k + l))).mp inferInstance
      have s1 := congrArg (fun m => ModuleCat.Hom.hom m ζ) (HomologicalComplex.cyclesMap_i ι' (k + l))
      refine s1.symm.trans ?_
      refine (congrArg (fun z => ((slicePair Q R (emb Φ I) (regMap Φ I y)).iCycles
        (k + l)).hom z) hζζ).trans (hζ'.trans ?_)
      have nat := eval_natural Φ R I (pointK x) (pointK (Φ.σ x)) hZ
        (obsCross P R uP I w (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v))
        (y, 0) (slice_point_mem P I (pointK x) x (Set.mem_singleton x) y p)
        (regMap Φ I y, 0) (Prod.ext rfl (map_zero (obsEq (finC Φ I))))
        (slice_point_mem Q (emb Φ I) (pointK (Φ.σ x)) (Φ.σ x) (Set.mem_singleton _)
          (regMap Φ I y) p') hfg
      have hω : obsCross Q R uQ (emb Φ I) w'
            (castL (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) hl.symm v') =
          (obsLineIso (finU Φ) R).hom
            (obsCross P R uP I w (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v)) := by
        rw [← hww, ← hvv]
        exact obsCross_natural Φ R uP uQ I w _
      rw [hω]
      refine (congrArg (fun z => ((evalChains Q.lab Finset.univ _ (sliceChainAct Q R (emb Φ I)
          (pointK (Φ.σ x)))
          ((obsLineIso (finU Φ) R).hom
            (obsCross P R uP I w (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v))) ≫
        toPoint (sliceSupport Q (emb Φ I) (pointK (Φ.σ x))) (regMap Φ I y, 0)
          (slice_point_mem Q (emb Φ I) (pointK (Φ.σ x)) (Φ.σ x) (Set.mem_singleton _)
            (regMap Φ I y) p')).f (k + l)).hom z) hb).symm.trans ?_
      exact congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m (k + l)) b) nat
    have r := H1 I y p hy k l hk0 hl0 hN0 b Wx hWxP hresP w c hc v ζ hζ
    have s2 := congrArg (fun m => ModuleCat.Hom.hom m ζ) (HomologicalComplex.homologyπ_naturality ι' (k + l))
    refine (congrArg (fun z => ((slicePair Q R (emb Φ I) (regMap Φ I y)).homologyπ
      (k + l)).hom z) hζζ).symm.trans (s2.symm.trans ?_)
    refine (congrArg (fun z => (HomologicalComplex.homologyMap ι' (k + l)).hom z) r).trans ?_
    have nat := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R uP.leibniz y
      (0 : GA.E P.lab (Finset.univ \ I)) (regMap Φ I y)
      (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) (regMap Φ I) (obsMapC (finC Φ I))
      (by
        intro z hz h
        have := congrArg (regInv Φ I) (Set.mem_singleton_iff.1 h)
        rw [regInv_regMap, regInv_regMap] at this
        exact hz this)
      (obsMapC_mapsTo (finC Φ I)) hfg k l (castL y hk0 c) v
    refine nat.trans ?_
    have e1 : HA.pointMap R y (regMap Φ I y) k (regMap Φ I) (regMap_mapsTo Φ I y)
          (castL y hk0 c) =
        castL (regMap Φ I y) hk
          (show HA.pointH R (regMap Φ I y) (GA.regDim Q (emb Φ I)) from c') := by
      refine (castL_pointMap y (regMap Φ I y) hk0 (regMap Φ I) (regMap_mapsTo Φ I y) c).symm.trans
        ?_
      conv_rhs => rw [← hcc]
      exact (castL_trans (regMap Φ I y) (regDim_emb Φ I).symm hk _).symm
    exact congrArg₂ (fun a b => HA.pointCross R uQ.leibniz (regMap Φ I y)
      (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) k l (a ⊗ₜ[R] b)) e1 hvv0
  · intro K y' p' k l hk hl hM a' Wx' hWx' hres' w' c' hc' v' ζ' hζ'
    obtain ⟨I, rfl⟩ := emb_surj Φ K
    obtain ⟨y, rfl⟩ : ∃ y, bregMap Φ I y = y' := ⟨bregInv Φ I y', bregMap_bregInv Φ I y'⟩
    have p : GA.Foot P.transitions ∅ I y.val.val (P.base x) :=
      Φ.foot_of ∅ ∅ hE I (emb Φ I) (memEmb Φ I) y.val.val (P.base x)
        (by rw [Φ.base hE]; exact p')
    have hk0 : GA.regDim P I - 1 = k := by
      rw [← regDim_emb Φ I]
      exact hk
    have hl0 : GA.dimE P.lab (Finset.univ \ I) = l := (dimE_eq (finC Φ I)).trans hl
    have hM0 : (chainIndex (chainShift P)).f (k + l) = 1 :=
      (congrArg (fun m => (chainIndex m).f (k + l)) Φ.toAtlasMap.total_eq).trans hM
    haveI := bsliceTw_isIso Φ R I _ _ hZ
    let a := ((inv (bsliceTw Φ R I _ _ hZ)).f (k + l)).hom a'
    have ha : ((bsliceTw Φ R I _ _ hZ).f (k + l)).hom a = a' :=
      congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m (k + l)) a')
        (IsIso.inv_hom_id (bsliceTw Φ R I _ _ hZ))
    obtain ⟨Wx, hWxc, hresP⟩ := key Wx' hres'
    have hWxP : (((HA.cone ((virtualBoundaryArrow P R hP).app (pointK x))).iCycles 0).hom Wx).1 =
        ((HA.vertexIncl (bdDiagram P R hP (pointK x)) I).f (0 + 1)).hom
          (((boundaryChains P R I I (pointK x)).extendXIso (chainIndex (chainShift P)) hM0).inv.hom
            (((boundarySliceChainMap P R I (pointK x)).f (k + l)).hom a)) := by
      haveI := bdPhiZ_isIso Φ R hP hQ _ _ hZ
      haveI : IsIso ((bdPhiZ Φ R hP hQ _ _ hZ).f (0 + 1)) :=
        (inferInstance : IsIso ((HomologicalComplex.eval _ _ (0 + 1)).map
          (bdPhiZ Φ R hP hQ _ _ hZ)))
      apply (ModuleCat.mono_iff_injective ((bdPhiZ Φ R hP hQ _ _ hZ).f (0 + 1))).mp inferInstance
      refine (congrArg Prod.fst hWxc).trans (hWx'.trans ?_)
      have v1 := congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m (0 + 1))
        (((boundaryChains P R I I (pointK x)).extendXIso (chainIndex (chainShift P)) hM0).inv.hom
          (((boundarySliceChainMap P R I (pointK x)).f (k + l)).hom a)))
        (bdPhiZ_vertex Φ R hP hQ _ _ hZ I)
      have v2 := congrArg (fun m => ModuleCat.Hom.hom m
        (((boundarySliceChainMap P R I (pointK x)).f (k + l)).hom a))
        (extX_inv_natural Φ.toAtlasMap.total_eq (bdTwisted Φ R I I _ _ hZ) (k + l) 1
          hM0 hM)
      have v3 := congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m (k + l)) a)
        (bslice_natural Φ R I _ _ hZ)
      refine Eq.trans ?_ v1.symm
      refine congrArg (fun z => ((HA.vertexIncl (bdDiagram Q R hQ (pointK (Φ.σ x)))
        (emb Φ I)).f (0 + 1)).hom z) ?_
      refine Eq.trans ?_ v2.symm
      refine congrArg (fun z => ((boundaryChains Q R (emb Φ I) (emb Φ I)
        (pointK (Φ.σ x))).extendXIso (chainIndex (chainShift Q)) hM).inv.hom z) ?_
      exact (congrArg (fun z => ((boundarySliceChainMap Q R (emb Φ I) (pointK (Φ.σ x))).f
        (k + l)).hom z) ha).symm.trans v3
    have hreg : GA.regDim Q (emb Φ I) - 1 = GA.regDim P I - 1 :=
      congrArg (fun n => n - 1) (regDim_emb Φ I)
    let d' := castL (bregMap Φ I y) hreg
      (show HA.pointH R (bregMap Φ I y) (GA.regDim Q (emb Φ I) - 1) from c')
    let c : HA.pointH R y (GA.regDim P I - 1) :=
      HA.pointMap R (bregMap Φ I y) y (GA.regDim P I - 1) (bregInv Φ I)
        (bregInv_mapsTo Φ I y) d'
    have hcd : HA.pointMap R y (bregMap Φ I y) (GA.regDim P I - 1) (bregMap Φ I)
        (bregMap_mapsTo Φ I y) c = d' :=
      pointMap_cancel (bregMap Φ I y) y (GA.regDim P I - 1) (bregInv Φ I) (bregMap Φ I)
        (bregMap_bregInv Φ I) (bregInv_mapsTo Φ I y) (bregMap_mapsTo Φ I y) d'
    have hcc : castL (bregMap Φ I y) hreg.symm
        (HA.pointMap R y (bregMap Φ I y) (GA.regDim P I - 1) (bregMap Φ I)
          (bregMap_mapsTo Φ I y) c) = c' :=
      (congrArg (fun z => castL (bregMap Φ I y) hreg.symm z) hcd).trans
        (castL_symm_cancel (bregMap Φ I y) hreg.symm _)
    let w := (obsLineIso (finI Φ I) R).inv w'
    have hww : (obsLineIso (finI Φ I) R).hom w = w' :=
      congrArg (fun m => ModuleCat.Hom.hom m w') (obsLineIso (finI Φ I) R).inv_hom_id
    have hc : bdv I y p w c :=
      hbdv I y p p' w c (by rw [hww]; erw [hcc]; exact hc')
    have hsymm : Set.MapsTo (⟨(obsEq (finC Φ I)).symm, (obsEq (finC Φ I)).symm.continuous⟩ :
        C(GA.E Q.lab (Finset.univ \ emb Φ I), GA.E P.lab (Finset.univ \ I))) {0}ᶜ {0}ᶜ :=
      fun z hz h0 => hz ((obsEq (finC Φ I)).symm.map_eq_zero_iff.mp h0)
    let v : HA.pointH R (0 : GA.E P.lab (Finset.univ \ I)) l :=
      HA.pointMap R (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) 0 l _ hsymm v'
    have hvv0 : HA.pointMap R (0 : GA.E P.lab (Finset.univ \ I))
        (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) l (obsMapC (finC Φ I))
        (obsMapC_mapsTo (finC Φ I)) v = v' :=
      pointMap_cancel (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) 0 l _ (obsMapC (finC Φ I))
        (fun z => (obsEq (finC Φ I)).apply_symm_apply z) hsymm (obsMapC_mapsTo (finC Φ I)) v'
    have hvv : (obsLineIso (finC Φ I) R).hom
        (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v) =
          castL (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) hl.symm v' :=
      (obsLineIso_castL (finC Φ I) R l hl0 hl v).trans
        (congrArg (fun z => castL (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) hl.symm z) hvv0)
    have hfg : Set.MapsTo (bsliceIncl Φ I) {(y, (0 : GA.E P.lab (Finset.univ \ I)))}ᶜ
        {(bregMap Φ I y, (0 : GA.E Q.lab (Finset.univ \ emb Φ I)))}ᶜ := by
      intro z hz h
      have := congrArg (bsliceInv Φ I) (Set.mem_singleton_iff.1 h)
      rw [bsliceInv_bsliceIncl] at this
      refine hz (this.trans ?_)
      exact Prod.ext (bregInv_bregMap Φ I y) (map_zero (obsEq (finC Φ I)).symm)
    have hgf : Set.MapsTo (bsliceInv Φ I)
        {(bregMap Φ I y, (0 : GA.E Q.lab (Finset.univ \ emb Φ I)))}ᶜ
        {(y, (0 : GA.E P.lab (Finset.univ \ I)))}ᶜ := by
      intro z hz h
      have := congrArg (bsliceIncl Φ I) (Set.mem_singleton_iff.1 h)
      rw [bsliceIncl_bsliceInv] at this
      refine hz (this.trans ?_)
      exact Prod.ext rfl (map_zero (obsEq (finC Φ I)))
    let ι' : boundarySlicePair P R I y ⟶ boundarySlicePair Q R (emb Φ I) (bregMap Φ I y) :=
      HA.pairMap R _ _ (bsliceIncl Φ I) hfg
    haveI : IsIso ι' := pairMap_isIso _ _ _ (bsliceInv Φ I) hfg hgf
      (bsliceInv_bsliceIncl Φ I) (bsliceIncl_bsliceInv Φ I)
    let ζ := (HomologicalComplex.cyclesMap (inv ι') (k + l)).hom ζ'
    have hζζ : (HomologicalComplex.cyclesMap ι' (k + l)).hom ζ = ζ' := by
      have := congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.cyclesMap m (k + l)) ζ')
        (IsIso.inv_hom_id ι')
      simp only [HomologicalComplex.cyclesMap_comp, HomologicalComplex.cyclesMap_id] at this
      exact this
    have hζ : ((boundarySlicePair P R I y).iCycles (k + l)).hom ζ =
        ((evalChains P.lab Finset.univ _ (boundarySliceChainAct P R I (pointK x))
            (obsCross P R uP I w (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v)) ≫
          toPoint (boundarySliceSupport P I (pointK x)) (y, 0)
            (boundarySlice_point_mem P I (pointK x) x (Set.mem_singleton x) y p)).f
            (k + l)).hom a := by
      haveI : IsIso (ι'.f (k + l)) :=
        (inferInstance : IsIso ((HomologicalComplex.eval _ _ (k + l)).map ι'))
      apply (ModuleCat.mono_iff_injective (ι'.f (k + l))).mp inferInstance
      have s1 := congrArg (fun m => ModuleCat.Hom.hom m ζ) (HomologicalComplex.cyclesMap_i ι' (k + l))
      refine s1.symm.trans ?_
      refine (congrArg (fun z => ((boundarySlicePair Q R (emb Φ I) (bregMap Φ I y)).iCycles
        (k + l)).hom z) hζζ).trans (hζ'.trans ?_)
      have nat := beval_natural Φ R I (pointK x) (pointK (Φ.σ x)) hZ
        (obsCross P R uP I w (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v))
        (y, 0) (boundarySlice_point_mem P I (pointK x) x (Set.mem_singleton x) y p)
        (bregMap Φ I y, 0) (Prod.ext rfl (map_zero (obsEq (finC Φ I))))
        (boundarySlice_point_mem Q (emb Φ I) (pointK (Φ.σ x)) (Φ.σ x) (Set.mem_singleton _)
          (bregMap Φ I y) p') hfg
      have hω : obsCross Q R uQ (emb Φ I) w'
            (castL (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) hl.symm v') =
          (obsLineIso (finU Φ) R).hom
            (obsCross P R uP I w (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v)) := by
        rw [← hww, ← hvv]
        exact obsCross_natural Φ R uP uQ I w _
      rw [hω]
      refine (congrArg (fun z => ((evalChains Q.lab Finset.univ _ (boundarySliceChainAct Q R
          (emb Φ I) (pointK (Φ.σ x)))
          ((obsLineIso (finU Φ) R).hom
            (obsCross P R uP I w (castL (0 : GA.E P.lab (Finset.univ \ I)) hl0.symm v))) ≫
        toPoint (boundarySliceSupport Q (emb Φ I) (pointK (Φ.σ x))) (bregMap Φ I y, 0)
          (boundarySlice_point_mem Q (emb Φ I) (pointK (Φ.σ x)) (Φ.σ x) (Set.mem_singleton _)
            (bregMap Φ I y) p')).f (k + l)).hom z) ha).symm.trans ?_
      exact congrArg (fun m => ModuleCat.Hom.hom (HomologicalComplex.Hom.f m (k + l)) a) nat
    have r := H2 I y p k l hk0 hl0 hM0 a Wx hWxP hresP w c hc v ζ hζ
    have s2 := congrArg (fun m => ModuleCat.Hom.hom m ζ) (HomologicalComplex.homologyπ_naturality ι' (k + l))
    refine (congrArg (fun z => ((boundarySlicePair Q R (emb Φ I) (bregMap Φ I y)).homologyπ
      (k + l)).hom z) hζζ).symm.trans (s2.symm.trans ?_)
    refine (congrArg (fun z => (HomologicalComplex.homologyMap ι' (k + l)).hom z) r).trans ?_
    have nat := ImplicitAtlas.Full.HA.Impl.LocalCross.pointCross_natural R uP.leibniz y
      (0 : GA.E P.lab (Finset.univ \ I)) (bregMap Φ I y)
      (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) (bregMap Φ I) (obsMapC (finC Φ I))
      (bregMap_mapsTo Φ I y) (obsMapC_mapsTo (finC Φ I)) hfg k l (castL y hk0 c) v
    refine nat.trans ?_
    have e1 : HA.pointMap R y (bregMap Φ I y) k (bregMap Φ I) (bregMap_mapsTo Φ I y)
          (castL y hk0 c) =
        castL (bregMap Φ I y) hk
          (show HA.pointH R (bregMap Φ I y) (GA.regDim Q (emb Φ I) - 1) from c') := by
      refine (castL_pointMap y (bregMap Φ I y) hk0 (bregMap Φ I) (bregMap_mapsTo Φ I y)
        c).symm.trans ?_
      conv_rhs => rw [← hcc]
      exact (castL_trans (bregMap Φ I y) hreg.symm hk _).symm
    exact congrArg₂ (fun a b => HA.pointCross R uQ.leibniz (bregMap Φ I y)
      (0 : GA.E Q.lab (Finset.univ \ emb Φ I)) k l (a ⊗ₜ[R] b)) e1 hvv0

end Transport

end ImplicitAtlas.Full.FA.AugmentedCoherence.AugAction

end
