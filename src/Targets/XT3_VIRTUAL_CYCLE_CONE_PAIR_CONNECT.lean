import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.Basic
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal CategoryTheory

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

theorem verify_XT3_VIRTUAL_CYCLE_CONE_PAIR_CONNECT :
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
            (cr (q + 1) ((((virtualRel A R h).obj K).homologyπ (q + 1)).hom r)))
    :=
  ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Connect.proved
