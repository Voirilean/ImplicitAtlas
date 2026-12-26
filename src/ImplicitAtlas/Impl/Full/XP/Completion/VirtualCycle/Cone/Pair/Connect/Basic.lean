import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.Cech
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.Purity
import ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof

/-!
Pardon, arXiv:1309.2370v6, Proposition 4.4.2 (and (4.4.3)), the sheaf theoretic part: the
comparison squares for the three virtual cochain complexes of `(X, ∂X)` and their
compatibility with the maps of the long exact sequences, including the Čech connecting map.
The squares in degree zero homology and the exactness on stalks of the orientation sequence
are premises.
-/

noncomputable section
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA
  ImplicitAtlas.Full.VA.StratumTotal

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect

open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact
open ImplicitAtlas.Full.HA.CompactCech.PairConnect

/-- The lift of a cocycle `x'` of `A` to a complex `D ≅ cone(u)`: its differential is the image
of `u x'`, with the sign convention `d(a, b) = (-da, ua + db)` of the cone. -/
theorem exists_cone_lift {R : Type} [CommRing R] {A B D : CochainComplex (ModuleCat.{0} R) ℤ}
    (u : A ⟶ B) (e : D ≅ HA.cone u) (i : B ⟶ D) (hi : i ≫ e.hom = HA.coneIncl u)
    (q : ℤ) (x' : A.X (q + 1)) (hx' : A.d (q + 1) (q + 1 + 1) x' = 0) :
    ∃ w : D.X q, (HA.coneProj u).f q (e.hom.f q w) = x' ∧
      D.d q (q + 1) w = i.f (q + 1) (u.f (q + 1) x') := by
  have hinv : ∀ (i : ℤ) (y : (HA.cone u).X i), e.hom.f i (e.inv.f i y) = y := fun i y => by
    have h0 := congrArg (fun ψ : HA.cone u ⟶ HA.cone u => ψ.f i y) e.inv_hom_id
    exact h0
  have hhom : ∀ (i : ℤ) (y : D.X i), e.inv.f i (e.hom.f i y) = y := fun i y => by
    have h0 := congrArg (fun ψ : D ⟶ D => ψ.f i y) e.hom_inv_id
    exact h0
  set z : (HA.cone u).X q := ((x', 0) : A.X (q + 1) × B.X q) with hz
  refine ⟨e.inv.f q z, ?_, ?_⟩
  · rw [hinv]
    rfl
  · have h1 : e.hom.f (q + 1) (D.d q (q + 1) (e.inv.f q z)) =
        e.hom.f (q + 1) (i.f (q + 1) (u.f (q + 1) x')) := by
      have hA : e.hom.f (q + 1) (D.d q (q + 1) (e.inv.f q z)) = (HA.cone u).d q (q + 1) z := by
        rw [← u_d e.hom q (q + 1), hinv]
      have hB : e.hom.f (q + 1) (i.f (q + 1) (u.f (q + 1) x')) =
          (HA.coneIncl u).f (q + 1) (u.f (q + 1) x') := by
        have h0 := congrArg (fun ψ : B ⟶ HA.cone u => ψ.f (q + 1) (u.f (q + 1) x')) hi
        exact h0
      rw [hA, hB, hz]
      refine (cdiff u q x' 0).trans ?_
      rw [hx', neg_zero, map_zero, add_zero]
      rfl
    have h2 := congrArg (e.inv.f (q + 1)) h1
    rwa [hhom, hhom] at h2

section Arrows

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R) (φ : VirtualCone A R h)

/-- The projection `C^•_vir(X) → C^•_vir(∂X)` as a morphism of complexes of `K`-presheaves. -/
def projArrow : HA.KArrow (virtualAbs A R h) (virtualBoundary A R h) where
  app K := virtualProjection A R h φ K
  naturality K L hKL := by
    show (virtualAbs A R h).res K L hKL ≫ (φ.iso L).hom ≫
        (HA.CompactCech.kConeProj (virtualBoundaryArrow A R h)).app L =
      ((φ.iso K).hom ≫ (HA.CompactCech.kConeProj (virtualBoundaryArrow A R h)).app K) ≫
        (virtualBoundary A R h).res K L hKL
    rw [← Category.assoc, φ.natural K L hKL, Category.assoc, Category.assoc]
    exact congrArg _
      ((HA.CompactCech.kConeProj (virtualBoundaryArrow A R h)).naturality K L hKL)

theorem incl_proj (K : KSet X) :
    (virtualIncl A R h).app K ≫ (projArrow A R h φ).app K = 0 := by
  show (virtualIncl A R h).app K ≫ (φ.iso K).hom ≫
      (HA.CompactCech.kConeProj (virtualBoundaryArrow A R h)).app K = 0
  rw [← Category.assoc, φ.incl K]
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro y
  rfl

end Arrows

theorem proved :
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
    [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)
    (O : GA.OrientationSystem X R) (hb : GA.BoundaryRestrictionValid A)
    (Obd : GA.OrientationSystem ↥A.boundary R) (e : GA.OrientationIdentification A R O)
    (he : GA.CompatibleIdentification A R O e)
    (eb : GA.OrientationIdentification (GA.boundaryAtlas A hb) R Obd)
    (heb : GA.CompatibleIdentification (GA.boundaryAtlas A hb) R Obd eb),
    GA.LocallyOrientable A →
    ∀ (φ : VirtualCone A R h)
    (jr : HA.KArrow (HA.degreeZero (virtualRel A R h)) (orientationComplex O A.boundary))
    (ja : HA.KArrow (HA.degreeZero (virtualAbs A R h)) (orientationComplex O ∅))
    (jb : HA.KArrow (HA.degreeZero (virtualBoundary A R h))
      (HA.CompactCech.moduleKComplex (boundarySections A R Obd))),
    ZerothIso jr → ZerothIso ja → ZerothIso jb →
    let S := orientationShortComplex A R O hb Obd e he eb heb
    let K : KSet X := ⟨Set.univ, isCompact_univ⟩
    S.stalkExact →
    (∀ (L : KSet X) (z : ((virtualRel A R h).obj L).homology 0),
      zerothMap ja L (HomologicalComplex.homologyMap ((virtualIncl A R h).app L) 0 z) =
        S.u.app (Opposite.op L) (zerothMap jr L z)) →
    (∀ (L : KSet X) (z : ((virtualAbs A R h).obj L).homology 0),
      zerothMap jb L (HomologicalComplex.homologyMap (virtualProjection A R h φ L) 0 z) =
        S.v.app (Opposite.op L) (zerothMap ja L z)) →
    (∀ q : ℤ,
      (∃ c, comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) jr q c) ∧
      (∃ c, comparisonSquare (virtualAbs A R h) (orientationComplex O ∅) ja q c) ∧
      (∃ c, comparisonSquare (virtualBoundary A R h)
        (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) jb q c)) ∧
    ∀ (cr : ∀ q : ℤ, ((virtualRel A R h).obj K).homology q ≃ₗ[R]
          HA.compactCechH (orientationComplex O A.boundary) q)
      (ca : ∀ q : ℤ, ((virtualAbs A R h).obj K).homology q ≃ₗ[R]
          HA.compactCechH (orientationComplex O ∅) q)
      (cb : ∀ q : ℤ, ((virtualBoundary A R h).obj K).homology q ≃ₗ[R]
          HA.compactCechH (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) q),
      (∀ q, comparisonSquare (virtualRel A R h) (orientationComplex O A.boundary) jr q (cr q)) →
      (∀ q, comparisonSquare (virtualAbs A R h) (orientationComplex O ∅) ja q (ca q)) →
      (∀ q, comparisonSquare (virtualBoundary A R h)
        (HA.CompactCech.moduleKComplex (boundarySections A R Obd)) jb q (cb q)) →
      ∀ q : ℤ,
        (∀ z, ca q (HomologicalComplex.homologyMap ((virtualIncl A R h).app K) q z) =
          HA.coefficient (HA.CompactCech.moduleKArrow S.u) q (cr q z)) ∧
        (∀ z, cb q (HomologicalComplex.homologyMap (virtualProjection A R h φ K) q z) =
          HA.coefficient (HA.CompactCech.moduleKArrow S.v) q (ca q z)) ∧
        (∀ (x : ((virtualBoundary A R h).obj K).cycles q)
          (x' : ((virtualBd A R h).obj K).X (q + 1))
          (r : ((virtualRel A R h).obj K).cycles (q + 1)),
          HEq ((((virtualBoundary A R h).obj K).iCycles q).hom x) x' →
          (((virtualRel A R h).obj K).iCycles (q + 1)).hom r =
            (((virtualBoundaryArrow A R h).app K).f (q + 1)).hom x' →
          CechConnects R S q
            (cb q ((((virtualBoundary A R h).obj K).homologyπ q).hom x))
            (cr (q + 1) ((((virtualRel A R h).obj K).homologyπ (q + 1)).hom r))) := by
  intro X _ _ _ ι _ _ d A R _ h O hb Obd e he eb heb hlo φ jr ja jb hjr hja hjb S K hst hu hv
  obtain ⟨habs, hrel, cabs, crel⟩ :=
    ImplicitAtlas.Impl.Full.XP.Completion.AbsoluteRelative.proved X ι d A R h hlo
  have hinj : ∀ x : X, Function.Injective (HomologicalComplex.homologyMap
      ((virtualIncl A R h).app ⟨{x}, isCompact_singleton⟩) 0) := by
    intro x z z' hz
    apply (hjr ⟨{x}, isCompact_singleton⟩).1
    apply (hst x).1
    exact (hu _ z).symm.trans ((congrArg _ hz).trans (hu _ z'))
  have cbd : HA.comparison (virtualBoundary A R h) :=
    (ImplicitAtlas.Full.XP.cech_purity_proved.2.2 R X) _
      (pure_virtualBoundary A R h φ habs hrel hinj)
  refine ⟨fun q => ⟨exists_square jr crel hjr q, exists_square ja cabs hja q,
    exists_square jb cbd hjb q⟩, fun cr ca cb hr ha hb' q => ?_⟩
  have hcu : HA.KArrow.comp (HA.CompactCech.zeroKMap (virtualIncl A R h)) ja =
      HA.KArrow.comp jr (HA.CompactCech.moduleKArrow S.u) :=
    comp_identification (virtualIncl A R h) S.u jr ja hu
  have hcv : HA.KArrow.comp (HA.CompactCech.zeroKMap (projArrow A R h φ)) jb =
      HA.KArrow.comp ja (HA.CompactCech.moduleKArrow S.v) :=
    comp_identification (projArrow A R h φ) S.v ja jb hv
  refine ⟨fun z => ?_, fun z => ?_, fun x x' r hx hr' => ?_⟩
  · exact square_natural (virtualIncl A R h) S.u jr ja hcu q (cabs q).2.2.1 (cr q) (ca q)
      (hr q) (ha q) z
  · exact square_natural (projArrow A R h φ) S.v ja jb hcv q (cbd q).2.2.1 (ca q) (cb q)
      (ha q) (hb' q) z
  · have hxx : ((virtualBoundary A R h).obj K).iCycles q x = x' := eq_of_heq hx
    have hd : ((virtualBd A R h).obj K).d (q + 1) (q + 1 + 1) x' = 0 := by
      have h0 := d_iCycles_apply (C := (virtualBoundary A R h).obj K) q (q + 1) x
      rw [hxx] at h0
      exact neg_eq_zero.1 ((sdiff (A := (virtualBd A R h).obj K) q x').symm.trans h0)
    obtain ⟨w, hw1, hw2⟩ := exists_cone_lift ((virtualBoundaryArrow A R h).app K) (φ.iso K)
      ((virtualIncl A R h).app K) (φ.incl K) q x' hd
    rw [← hr'] at hw2
    obtain ⟨ωF, hF1, hF2⟩ := hr (q + 1) ((((virtualRel A R h).obj K).homologyπ (q + 1)) r)
    obtain ⟨ωH, hH1, hH2⟩ := hb' q ((((virtualBoundary A R h).obj K).homologyπ q) x)
    obtain ⟨a, η, γ, ψ, hγ, hψ, hωH, hωF⟩ := exists_connecting_lift (virtualIncl A R h)
      (projArrow A R h φ) (incl_proj A R h φ) q (cabs q).2.2.2 (cabs (q + 1)).2.2.1
      (cbd q).2.2.1 x w r (hw1.trans hxx.symm) hw2 ωF hF1 ωH hH1
    refine ⟨a.1, a.2,
      HomologicalComplex.cyclesMap (HA.CompactCech.cechCoeffMap a.2 jb) q η,
      (HA.CompactCech.cechCoeffMap a.2 ja).f q γ,
      HomologicalComplex.cyclesMap (HA.CompactCech.cechCoeffMap a.2 jr) (q + 1) ψ,
      ?_, ?_, ?_, ?_⟩
    · refine (coeff_square (HA.CompactCech.zeroKMap (projArrow A R h φ)) jb ja
        (HA.CompactCech.moduleKArrow S.v) hcv a.2 q γ).symm.trans ?_
      rw [hγ]
      exact (iCycles_map _ _ _).symm
    · refine (congrArg _ (iCycles_map _ _ _)).trans ?_
      refine (coeff_square (HA.CompactCech.zeroKMap (virtualIncl A R h)) ja jr
        (HA.CompactCech.moduleKArrow S.u) hcu a.2 (q + 1) _).symm.trans ?_
      exact (congrArg _ hψ).trans (u_d (HA.CompactCech.cechCoeffMap a.2 ja) q (q + 1) γ).symm
    · refine hH2.symm.trans ?_
      refine (congrArg _ hωH).trans ((coefficient_cls jb q a _).trans ?_)
      exact congrArg _ (map_π _ _ _)
    · refine hF2.symm.trans ?_
      refine (congrArg _ hωF).trans ((coefficient_cls jr (q + 1) a _).trans ?_)
      exact congrArg _ (map_π _ _ _)

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect
end
