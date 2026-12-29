import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.GermInt

/-!
# Exterior products multiply point values (from the transport statement)
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerValue
open ImplicitAtlas.Full.FA.AugmentedCoherence.CornerTransport
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConeScalar
open ImplicitAtlas.Full.FA.AugmentedCoherence.AugConePin
open ImplicitAtlas.Full.FA.AugBoundaryCornerProd
open ImplicitAtlas.Full.GA.Impl.ScalarOrient (Chg chg_exists chg_unique chg_smul)
open ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Point
open ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone
open ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
open scoped TensorProduct Classical

set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 200000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

theorem crossN_scale_cancel {R : Type} [CommRing R] {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (l : HA.RelativeShuffleLeibniz R) (x : U) (y : V) (p q n : ℕ)
    (hn : p + q = n) (s1 s2 : R) (a b : HA.pointH R x p) (v : HA.pointH R y q)
    (z : HA.pointH R (x, y) n)
    (h1 : z = s1 • crossN R l x y p q n hn a v)
    (h2 : a = s2 • b) (h3 : s1 * s2 = 1) :
    z = crossN R l x y p q n hn b v := by
  rw [h1, h2, crossN_smul_left, smul_smul, h3, one_smul]

theorem chg_scale_of_eq {R : Type} [CommRing R] {U : Type} [TopologicalSpace U] {x : U} {n : ℕ}
    {a b : HA.pointH ℤ x n} {aR bR : HA.pointH R x n} (s : ℤ)
    (heq : a = s • b)
    (h1 : Chg ℤ R ({x}ᶜ : Set U) n a aR)
    (h2 : Chg ℤ R ({x}ᶜ : Set U) n b bR) :
    aR = (s : R) • bR := by
  rw [heq] at h1
  refine chg_unique ℤ R ({x}ᶜ : Set U) n (s • b) aR ((s : R) • bR) h1 ?_
  have hs := chg_smul ℤ R ({x}ᶜ : Set U) n b bR h2 s
  rw [eq_intCast (algebraMap ℤ R)] at hs
  have e := int_smul_eq_zsmul (HA.pointH ℤ x n).isModule s b
  exact Eq.mp (congrArg (fun z : HA.pointH ℤ x n =>
    Chg ℤ R ({x}ᶜ : Set U) n z ((s : R) • bR)) e) hs

theorem t2_normed (V : Type) [NormedAddCommGroup V] : T2Space V :=
  ⟨fun x y h =>
    ⟨Metric.ball x (dist x y / 2), Metric.ball y (dist x y / 2), Metric.isOpen_ball,
      Metric.isOpen_ball, Metric.mem_ball_self (half_pos (dist_pos.2 h)),
      Metric.mem_ball_self (half_pos (dist_pos.2 h)),
      Metric.ball_disjoint_ball (add_halves _).le⟩⟩

/-- `cross_surj` between obstruction spaces, stated for abstract labels. -/
theorem cross_surj_obs {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]
    (R : Type) [CommRing R] (l : HA.RelativeShuffleLeibniz R) (L : GA.Labels.{0, 0} ι)
    (M : GA.Labels.{0, 0} κ) (N : GA.Labels.{0, 0} μ) (I : Finset ι) (J : Finset κ) (K : Finset μ)
    (f : C(GA.E L I × GA.E M J, GA.E N K)) (g : C(GA.E N K, GA.E L I × GA.E M J))
    (hgf : ∀ v, g (f v) = v) (hfg : ∀ u, f (g u) = u)
    (hf0 : f ((0 : GA.E L I), (0 : GA.E M J)) = 0) (p q n : ℕ)
    (hp : Module.finrank ℝ (GA.E L I) = p) (hq : Module.finrank ℝ (GA.E M J) = q) (hn : p + q = n)
    (a : HA.pointH R (0 : GA.E L I) p) (b : HA.pointH R (0 : GA.E M J) q)
    (ha : Function.Surjective (fun r : R => r • a))
    (hb : Function.Surjective (fun r : R => r • b))
    (hm : Set.MapsTo f {((0 : GA.E L I), (0 : GA.E M J))}ᶜ {0}ᶜ) :
    Function.Surjective (fun r : R => r • HA.pointMap R ((0 : GA.E L I), (0 : GA.E M J))
      (0 : GA.E N K) n f hm (crossN R l (0 : GA.E L I) (0 : GA.E M J) p q n hn a b)) :=
  by
  haveI := t2_normed (GA.E L I)
  haveI := t2_normed (GA.E M J)
  haveI := t2_normed (GA.E N K)
  exact cross_surj R l f g hgf hfg hf0 p q n hp hq hn a b ha hb hm

section Factor

variable {X Z μ κ : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Z]
  [CompactSpace Z] [T2Space Z] [DecidableEq μ] [Fintype μ] [DecidableEq κ] {d d' : ℤ}
  (P : GA.Atlas X μ d) (pA : GA.Atlas Z κ d') (f : μ → κ) (g : X ≃ₜ Z)
  (hc : ∀ I : Finset μ, P.charts.space I ≃ₜ pA.charts.space (I.image f))
  (hr : IsRestriction P.toPre pA.toPre f (fun x z => z = g x) hc)
  (hdim : d = d')

include hr hdim

/-- A referred value of a relative class is carried by a slice representative, a chart of the
reference atlas and a generator. -/
theorem factor_data (O : GA.OrientationSystem Z ℤ) (e : GA.OrientationIdentification pA ℤ O)
    (hlo : GA.LocallyOrientable pA) (R : Type) [CommRing R]
    (m : ∀ I : Finset μ, C(P.charts.space I, pA.charts.space (I.image f)))
    (hm : ∀ I y, m I y = hc I y) (h : GA.UnitsAt P.lab R) (u : GA.NormalProductLaws P R) (x : X)
    (hx : x ∉ P.boundary) (v : O.fiber (g x))
    (z : ((virtualRel P R h).obj (pointK x)).cycles 0)
    (hv : IsRelValueAt P R h u x z
      (fun I y _ hy w c => RefValue P R pA O e f m (g x) ((1 : R) ⊗ₜ[ℤ] v) I y hy w c)) :
    ∃ (I : Finset μ) (y : P.Regular I) (p : GA.Foot P.transitions ∅ I y.val (P.base x))
      (hy : y.val ∉ P.charts.bd I) (y' : pA.Regular (I.image f))
      (hf' : GA.Foot pA.transitions ∅ (I.image f) y'.val (pA.base (g x)))
      (hy' : y'.val ∉ pA.charts.bd (I.image f))
      (φ : C(GA.E P.lab I, GA.E pA.lab (I.image f))) (hφ : Set.MapsTo φ {0}ᶜ {0}ᶜ)
      (hd : GA.dimE P.lab I = GA.dimE pA.lab (I.image f))
      (χ : C(P.Regular I, pA.Regular (I.image f))) (hχ : Set.MapsTo χ {y}ᶜ {y'}ᶜ)
      (wz : GA.ObsLine P.lab I ℤ) (w : GA.ObsLine P.lab I R) (cz : GA.chartLine P I y ℤ)
      (cR : GA.interiorLine P I y R),
      y'.val = hc I y.val ∧ (∀ z, (χ z).val = hc I z.val) ∧
      (∀ v (a : ↥I), HEq (φ v ⟨f a.1, Finset.mem_image_of_mem f a.2⟩) (v a)) ∧
      HEq (HA.pointMap ℤ y y' (GA.regDim P I) χ hχ (intPart y hy cz))
        (intPart y' hy' (e (I.image f) (g x) y' hf' v ((obsLineMap φ hφ hd).hom wz))) ∧
      Chg ℤ R ({0}ᶜ : Set (GA.E P.lab I)) (GA.dimE P.lab I) wz w ∧
      Function.Surjective (fun r : R => r • w) ∧
      Chg ℤ R ({y}ᶜ : Set (P.Regular I)) (GA.regDim P I) (intPart y hy cz) cR ∧
      ∃ (hN : (chainIndex (chainShift P)).f
            (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)) = 0)
        (b : (sliceChains P R I (pointK x)).X
          (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)))
        (zc : ((partialRel P R I I).obj (pointK x)).cycles 0),
        (((partialRel P R I I).obj (pointK x)).iCycles 0).hom zc =
          (((twistedChains P R I I (pointK x)).extendXIso (chainIndex (chainShift P)) hN).inv.hom
              (((sliceChainMap P R I (pointK x)).f _).hom b)) ∧
        (((virtualRel P R h).obj (pointK x)).homologyπ 0).hom z =
          (((virtualRel P R h).obj (pointK x)).homologyπ 0).hom
            ((HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram P R h (pointK x)) I) 0).hom
              zc) ∧
        ∀ vI : GA.ObsLine P.lab (Finset.univ \ I) R,
          ∃ ζ : (slicePair P R I y).cycles
              (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I)),
            ((slicePair P R I y).iCycles
                (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom ζ =
              ((evalChains P.lab Finset.univ _ (sliceChainAct P R I (pointK x))
                  (obsCross P R u I w vI) ≫
                toPoint (sliceSupport P I (pointK x)) (y, 0)
                  (slice_point_mem P I (pointK x) x (Set.mem_singleton x) y p)).f _).hom b ∧
            ((slicePair P R I y).homologyπ
                (GA.regDim P I + GA.dimE P.lab (Finset.univ \ I))).hom ζ =
              crossN R u.leibniz y (0 : GA.E P.lab (Finset.univ \ I)) (GA.regDim P I)
                (GA.dimE P.lab (Finset.univ \ I)) _ rfl cR vI := by
  obtain ⟨I, y0, hyreg, p⟩ := P.covering x
  let y : P.Regular I := ⟨y0, hyreg⟩
  have hy : y.val ∉ P.charts.bd I := fun hy =>
    hx ((P.compatible.2.2.2.2.2.2 ∅ I y0 (P.base x) p).1 hy)
  obtain ⟨wz, w, hchg, -, hbw⟩ := obs_gen ℤ R P.lab I
  obtain ⟨y', hf', hy', φ, hφ, hd, χ, hχ, cz, w', cR, h1, h2, h3, h4, h5, h6, h7⟩ :=
    witness P pA f g hc hr hdim O e R m hm x I y p hy v wz
  obtain rfl : w' = w := chg_unique ℤ R _ _ _ _ _ h5 hchg
  rw [eqToHom_hom_symm (GA.chartLine_of_not_bd P I y hy R)] at h6
  have hloP := locallyOrientable_ref P pA f g hc hr hdim hlo
  obtain ⟨O', e', he'⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.orientationExists μ X d P R h
      hloP
  obtain ⟨-, hexa⟩ := ImplicitAtlas.Impl.Full.VA.AbsoluteIdentification.proved _ _ _
    P R h O' hloP u e' he'
  obtain ⟨ja, hja, -⟩ := hexa
  have φc := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.cone_data P R h
  obtain ⟨hN, b, zc, -, hzc, hz, hζ⟩ :=
    exists_rel_rep' P R h φc O' u e' ja he' hloP hja x I y p hy z
  refine ⟨I, y, p, hy, y', hf', hy', φ, hφ, hd, χ, hχ, wz, w', cz, cR, h1, h2, h3, h4, h5,
    hbw.2, h6, hN, b, zc, hzc, hz, fun vI => ?_⟩
  obtain ⟨ζ, hζ1⟩ := hζ w' vI
  refine ⟨ζ, hζ1, ?_⟩
  have hzx : (((virtualRel P R h).obj (pointK x)).iCycles 0).hom
      ((HomologicalComplex.cyclesMap (HA.vertexIncl (relDiagram P R h (pointK x)) I) 0).hom zc) =
      ((HA.vertexIncl (relDiagram P R h (pointK x)) I).f 0).hom
        (((twistedChains P R I I (pointK x)).extendXIso (chainIndex (chainShift P)) hN).inv.hom
          (((sliceChainMap P R I (pointK x)).f _).hom b)) :=
    (ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact.iCycles_map _ 0 zc).trans
      (congrArg ((HA.vertexIncl (relDiagram P R h (pointK x)) I).f 0).hom hzc)
  exact hv I y p hy hN b _ hzx hz w' cR h7 vI ζ hζ1

end Factor

section Slice

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ]
  [Fintype κ] {d e : ℤ}

theorem atlas_regDim_eq (A : GA.Atlas X ι d) (I : Finset ι) (y : A.Regular I) :
    d + (GA.dimE A.lab I : ℤ) = (GA.regDim A I : ℤ) := by
  have h := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.chainDeg_zero A I y
  have hs := dimE_split A.lab I
  change d + (GA.dimE A.lab Finset.univ : ℤ) -
    ((GA.regDim A I + GA.dimE A.lab (Finset.univ \ I) : ℕ) : ℤ) = 0 at h
  push_cast at h
  omega

/-- The slice-level product class and representative, stated for abstract atlases so no concrete
corner-atlas construction is unfolded. -/
theorem prod_slice_class (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)
    (P : GA.Atlas (X × Y) (ι ⊕ κ) (d + e)) (R : Type) [CommRing R]
    (hA : GA.UnitsAt A.lab R) (hB : GA.UnitsAt B.lab R) (hP : GA.UnitsAt P.lab R)
    (T : RelativeExteriorProduct A B P hA hB hP)
    (uA : GA.NormalProductLaws A R) (uB : GA.NormalProductLaws B R)
    (uP : GA.NormalProductLaws P R)
    (IA : Finset ι) (IB : Finset κ) (xA : X) (xB : Y)
    (Φ : (GA.E A.lab Finset.univ × GA.E B.lab Finset.univ) ≃L[ℝ] GA.E P.lab Finset.univ)
    (hdimΦ : GA.dimE A.lab Finset.univ + GA.dimE B.lab Finset.univ = GA.dimE P.lab Finset.univ)
    (hmS : Set.MapsTo (sliceProd T.isProduct IA IB Φ)
      (HA.relativeShuffleSet (sliceSupport A IA (pointK xA))ᶜ (sliceSupport B IB (pointK xB))ᶜ)
      (sliceSupport P (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))ᶜ)
    (hΦ : IsProductObsEquiv Φ)
    (hrep : ∀ (p q : ℕ) (x : (sliceChains A R IA (pointK xA)).X p)
      (y : (sliceChains B R IB (pointK xB)).X q) (i j k : ℤ)
      (hi : (chainIndex (chainShift A)).f p = i) (hj : (chainIndex (chainShift B)).f q = j)
      (hk : (chainIndex (chainShift P)).f (p + q) = k) (hij : i + j = k),
      ∃ bP : (sliceChains P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB))).X (p + q),
        fixedVal R P.lab Finset.univ
            (HA.singularPair R (sliceSupport P (productIndex IA IB)
              (productSupport (pointK xA) (pointK xB)))ᶜ)
            (sliceChainAct P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
            (p + q) bP =
          HA.shiftSign R (chainShift A * j + (GA.dimE A.lab Finset.univ : ℤ) * e) •
            rawProd T.isProduct IA IB Φ hdimΦ (pointK xA) (pointK xB) hmS p q x y ∧
        ((twistedChains P R (productIndex IA IB) (productIndex IA IB)
            (productSupport (pointK xA) (pointK xB))).extendXIso
              (chainIndex (chainShift P)) hk).inv.hom
            (((sliceChainMap P R (productIndex IA IB)
              (productSupport (pointK xA) (pointK xB))).f (p + q)).hom bP) =
          ((T.partialProduct IA IA IB IB (pointK xA) (pointK xB)).f k).hom
            (HA.tensorIn ((partialRel A R IA IA).obj (pointK xA))
              ((partialRel B R IB IB).obj (pointK xB)) k i j hij
              ((((twistedChains A R IA IA (pointK xA)).extendXIso
                  (chainIndex (chainShift A)) hi).inv.hom
                  (((sliceChainMap A R IA (pointK xA)).f p).hom x)) ⊗ₜ[R]
                (((twistedChains B R IB IB (pointK xB)).extendXIso
                  (chainIndex (chainShift B)) hj).inv.hom
                  (((sliceChainMap B R IB (pointK xB)).f q).hom y)))))
    (yA0 : A.Regular IA) (yB0 : B.Regular IB)
    (pfA : GA.Foot A.transitions ∅ IA yA0.val (A.base xA))
    (pfB : GA.Foot B.transitions ∅ IB yB0.val (B.base xB))
    (pP : GA.Foot P.transitions ∅ (productIndex IA IB)
      (regProd T.isProduct IA IB (yA0, yB0)).val (P.base (xA, xB)))
    (hdI : GA.dimE A.lab IA + GA.dimE B.lab IB = GA.dimE P.lab (productIndex IA IB))
    (hdc : GA.dimE A.lab (Finset.univ \ IA) + GA.dimE B.lab (Finset.univ \ IB) =
      GA.dimE P.lab (Finset.univ \ productIndex IA IB))
    (hnP : GA.regDim A IA + GA.regDim B IB = GA.regDim P (productIndex IA IB))
    (hn : GA.regDim P (productIndex IA IB) + GA.dimE P.lab (Finset.univ \ productIndex IA IB) =
      (GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)) +
      (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB)))
    (hNA : (chainIndex (chainShift A)).f (GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)) = 0)
    (hNB : (chainIndex (chainShift B)).f (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB)) = 0)
    (hNP : (chainIndex (chainShift P)).f
      ((GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)) +
        (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB))) = 0)
    (wA : GA.ObsLine A.lab IA R) (wB : GA.ObsLine B.lab IB R)
    (hmI : Set.MapsTo (prodIn A B P Φ IA IB) {(0, 0)}ᶜ {0}ᶜ)
    (hmc : Set.MapsTo (prodOut A B P Φ IA IB) {(0, 0)}ᶜ {0}ᶜ)
    (hmτ : Set.MapsTo (regProd T.isProduct IA IB) {(yA0, yB0)}ᶜ
      {regProd T.isProduct IA IB (yA0, yB0)}ᶜ)
    (bA : (sliceChains A R IA (pointK xA)).X (GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)))
    (bB : (sliceChains B R IB (pointK xB)).X (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB)))
    (zcA : ((partialRel A R IA IA).obj (pointK xA)).cycles 0)
    (zcB : ((partialRel B R IB IB).obj (pointK xB)).cycles 0)
    (hzcA : (((partialRel A R IA IA).obj (pointK xA)).iCycles 0).hom zcA =
      (((twistedChains A R IA IA (pointK xA)).extendXIso (chainIndex (chainShift A)) hNA).inv.hom
        (((sliceChainMap A R IA (pointK xA)).f _).hom bA)))
    (hzcB : (((partialRel B R IB IB).obj (pointK xB)).iCycles 0).hom zcB =
      (((twistedChains B R IB IB (pointK xB)).extendXIso (chainIndex (chainShift B)) hNB).inv.hom
        (((sliceChainMap B R IB (pointK xB)).f _).hom bB)))
    (cA : GA.interiorLine A IA yA0 R) (cB : GA.interiorLine B IB yB0 R)
    (hζA : ∀ vI : GA.ObsLine A.lab (Finset.univ \ IA) R,
      ∃ ζ : (slicePair A R IA yA0).cycles (GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)),
        ((slicePair A R IA yA0).iCycles
            (GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA))).hom ζ =
          ((evalChains A.lab Finset.univ _ (sliceChainAct A R IA (pointK xA))
              (obsCross A R uA IA wA vI) ≫
            toPoint (sliceSupport A IA (pointK xA)) (yA0, 0)
              (slice_point_mem A IA (pointK xA) xA (Set.mem_singleton xA) yA0 pfA)).f _).hom bA ∧
        ((slicePair A R IA yA0).homologyπ
            (GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA))).hom ζ =
          crossN R uA.leibniz yA0 (0 : GA.E A.lab (Finset.univ \ IA)) (GA.regDim A IA)
            (GA.dimE A.lab (Finset.univ \ IA)) _ rfl cA vI)
    (hζB : ∀ vI : GA.ObsLine B.lab (Finset.univ \ IB) R,
      ∃ ζ : (slicePair B R IB yB0).cycles (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB)),
        ((slicePair B R IB yB0).iCycles
            (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB))).hom ζ =
          ((evalChains B.lab Finset.univ _ (sliceChainAct B R IB (pointK xB))
              (obsCross B R uB IB wB vI) ≫
            toPoint (sliceSupport B IB (pointK xB)) (yB0, 0)
              (slice_point_mem B IB (pointK xB) xB (Set.mem_singleton xB) yB0 pfB)).f _).hom bB ∧
        ((slicePair B R IB yB0).homologyπ
            (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB))).hom ζ =
          crossN R uB.leibniz yB0 (0 : GA.E B.lab (Finset.univ \ IB)) (GA.regDim B IB)
            (GA.dimE B.lab (Finset.univ \ IB)) _ rfl cB vI) :
    let y0 := regProd T.isProduct IA IB (yA0, yB0)
    let wP : GA.ObsLine P.lab (productIndex IA IB) R :=
      HA.pointMap R ((0 : GA.E A.lab IA), (0 : GA.E B.lab IB))
        (0 : GA.E P.lab (productIndex IA IB)) (GA.dimE P.lab (productIndex IA IB))
        (prodIn A B P Φ IA IB) hmI
        (crossN R uP.leibniz (0 : GA.E A.lab IA) (0 : GA.E B.lab IB) (GA.dimE A.lab IA)
          (GA.dimE B.lab IB) (GA.dimE P.lab (productIndex IA IB)) hdI wA wB)
    let hxM : (xA, xB) ∈ (productSupport (pointK xA) (pointK xB)).1 :=
      ⟨Set.mem_singleton _, Set.mem_singleton _⟩
    ∃ (vP0 : GA.ObsLine P.lab (Finset.univ \ productIndex IA IB) R)
      (bP : (sliceChains P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB))).X
        ((GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)) +
          (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB))))
      (ζP : (slicePair P R (productIndex IA IB) y0).cycles
        ((GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)) +
          (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB)))),
      Function.Surjective (fun r : R => r • vP0) ∧
      (((T.partialProduct IA IA IB IB (pointK xA) (pointK xB)).f 0).hom
        (HA.tensorIn ((partialRel A R IA IA).obj (pointK xA))
          ((partialRel B R IB IB).obj (pointK xB)) 0 0 0 (add_zero 0)
          ((((partialRel A R IA IA).obj (pointK xA)).iCycles 0).hom zcA ⊗ₜ[R]
            (((partialRel B R IB IB).obj (pointK xB)).iCycles 0).hom zcB)) =
        (((twistedChains P R (productIndex IA IB) (productIndex IA IB)
            (productSupport (pointK xA) (pointK xB))).extendXIso
              (chainIndex (chainShift P)) hNP).inv.hom
          (((sliceChainMap P R (productIndex IA IB)
            (productSupport (pointK xA) (pointK xB))).f _).hom bP))) ∧
      (((slicePair P R (productIndex IA IB) y0).iCycles _).hom ζP =
        ((evalChains P.lab Finset.univ _
            (sliceChainAct P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
            (obsCross P R uP (productIndex IA IB) wP vP0) ≫
          toPoint (sliceSupport P (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
            (y0, 0) (slice_point_mem P (productIndex IA IB)
              (productSupport (pointK xA) (pointK xB)) (xA, xB) hxM y0 pP)).f _).hom bP) ∧
      (((slicePair P R (productIndex IA IB) y0).homologyπ _).hom ζP =
        (HA.shiftSign R (chainShift A * 0 + (GA.dimE A.lab Finset.univ : ℤ) * e) *
          (-1) ^ (GA.dimE A.lab (Finset.univ \ IA) * GA.dimE B.lab IB) *
          (-1) ^ (GA.dimE A.lab (Finset.univ \ IA) * GA.regDim B IB)) •
          crossN R uP.leibniz y0 (0 : GA.E P.lab (Finset.univ \ productIndex IA IB))
            (GA.regDim P (productIndex IA IB))
            (GA.dimE P.lab (Finset.univ \ productIndex IA IB)) _ hn
            (HA.pointMap R (yA0, yB0) y0 (GA.regDim P (productIndex IA IB))
              (regProd T.isProduct IA IB) hmτ
              (crossN R uP.leibniz yA0 yB0 (GA.regDim A IA) (GA.regDim B IB) _ hnP cA cB))
            vP0) := by
  intro y0 wP hxM
  obtain ⟨-, vAR, -, -, hvAs⟩ := obs_gen ℤ R A.lab (Finset.univ \ IA)
  obtain ⟨-, vBR, -, -, hvBs⟩ := obs_gen ℤ R B.lab (Finset.univ \ IB)
  let vP0 : GA.ObsLine P.lab (Finset.univ \ productIndex IA IB) R :=
    HA.pointMap R ((0 : GA.E A.lab (Finset.univ \ IA)), (0 : GA.E B.lab (Finset.univ \ IB)))
      (0 : GA.E P.lab (Finset.univ \ productIndex IA IB))
      (GA.dimE P.lab (Finset.univ \ productIndex IA IB)) (prodOut A B P Φ IA IB) hmc
      (crossN R uP.leibniz (0 : GA.E A.lab (Finset.univ \ IA))
        (0 : GA.E B.lab (Finset.univ \ IB)) (GA.dimE A.lab (Finset.univ \ IA))
        (GA.dimE B.lab (Finset.univ \ IB))
        (GA.dimE P.lab (Finset.univ \ productIndex IA IB)) hdc vAR vBR)
  have hvP0 : Function.Surjective (fun r : R => r • vP0) :=
    cross_surj_obs R uP.leibniz A.lab B.lab P.lab _ _ _ (prodOut A B P Φ IA IB)
      (prodOutInv A B P Φ IA IB) (prodOutInv_prodOut A B P Φ hΦ IA IB)
      (prodOut_prodOutInv A B P Φ hΦ IA IB) (prodOut_zero A B P Φ IA IB) _ _ _
      (ImplicitAtlas.Full.VA.finrank_obstruction A.lab (Finset.univ \ IA))
      (ImplicitAtlas.Full.VA.finrank_obstruction B.lab (Finset.univ \ IB)) hdc vAR vBR hvAs.2
      hvBs.2 hmc
  obtain ⟨bP, hbP, hbPe⟩ := hrep _ _ bA bB 0 0 0 hNA hNB hNP (add_zero 0)
  have hucyc := tensor_cycle ((partialRel A R IA IA).obj (pointK xA))
    ((partialRel B R IB IB).obj (pointK xB))
    ((partialRel P R (productIndex IA IB) (productIndex IA IB)).obj
      (productSupport (pointK xA) (pointK xB)))
    (T.partialProduct IA IA IB IB (pointK xA) (pointK xB))
    ((((partialRel A R IA IA).obj (pointK xA)).iCycles 0).hom zcA)
    ((((partialRel B R IB IB).obj (pointK xB)).iCycles 0).hom zcB)
    (ConcreteCategory.congr_hom (((partialRel A R IA IA).obj (pointK xA)).iCycles_d 0 1) zcA)
    (ConcreteCategory.congr_hom (((partialRel B R IB IB).obj (pointK xB)).iCycles_d 0 1) zcB)
  rw [hzcA, hzcB, ← hbPe] at hucyc
  have htw := cycle_of_ext (twistedChains P R (productIndex IA IB) (productIndex IA IB)
    (productSupport (pointK xA) (pointK xB))) (chainShift P) _ hNP _ hucyc
  have hbPc : ((sliceChains P R (productIndex IA IB)
      (productSupport (pointK xA) (pointK xB))).d
      ((GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)) +
        (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB)))
      ((ComplexShape.down ℕ).next
        ((GA.regDim A IA + GA.dimE A.lab (Finset.univ \ IA)) +
          (GA.regDim B IB + GA.dimE B.lab (Finset.univ \ IB))))).hom bP = 0 := by
    apply sliceChainMap_injective P (productIndex IA IB) (productSupport (pointK xA) (pointK xB))
    rw [map_zero]
    exact (ConcreteCategory.congr_hom ((sliceChainMap P R (productIndex IA IB)
      (productSupport (pointK xA) (pointK xB))).comm _ _) bP).symm.trans htw
  obtain ⟨ζA, hζA1, hζA2⟩ := hζA vAR
  obtain ⟨ζB, hζB1, hζB2⟩ := hζB vBR
  have hsA := slice_point_mem A IA (pointK xA) xA (Set.mem_singleton _) yA0 pfA
  have hsB := slice_point_mem B IB (pointK xB) xB (Set.mem_singleton _) yB0 pfB
  have hsP := slice_point_mem P (productIndex IA IB) (productSupport (pointK xA) (pointK xB))
    (xA, xB) hxM y0 pP
  let fx := evalChains P.lab Finset.univ _
      (sliceChainAct P R (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
      (obsCross P R uP (productIndex IA IB) wP vP0) ≫
    toPoint (sliceSupport P (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
      (y0, 0) hsP
  obtain ⟨ζP, hζP⟩ := ImplicitAtlas.Full.HA.Impl.LocalExcision.lift_cycle
    (slicePair P R (productIndex IA IB) y0) _ (fx.f _ bP)
    (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.map_cycle _ _ fx bP hbPc)
  have hcls := prod_class R T.isProduct uA uB uP uP.leibniz Φ hΦ hdimΦ IA IB (pointK xA)
    (pointK xB) hdI hdc hmS yA0 yB0 hsA hsB hsP wA vAR wB vBR hmI hmc _ (shiftSign_mul_self _) _ _
    rfl rfl bA bB bP hbP ζA ζB hζA1 hζB1 cA cB hζA2 hζB2 ζP hζP hnP hn hmτ
  have hbPe' : (((T.partialProduct IA IA IB IB (pointK xA) (pointK xB)).f 0).hom
      (HA.tensorIn ((partialRel A R IA IA).obj (pointK xA))
        ((partialRel B R IB IB).obj (pointK xB)) 0 0 0 (add_zero 0)
        ((((partialRel A R IA IA).obj (pointK xA)).iCycles 0).hom zcA ⊗ₜ[R]
          (((partialRel B R IB IB).obj (pointK xB)).iCycles 0).hom zcB)) =
      (((twistedChains P R (productIndex IA IB) (productIndex IA IB)
          (productSupport (pointK xA) (pointK xB))).extendXIso
            (chainIndex (chainShift P)) hNP).inv.hom
        (((sliceChainMap P R (productIndex IA IB)
          (productSupport (pointK xA) (pointK xB))).f _).hom bP))) :=
    (congrArg₂ (fun a b => (((T.partialProduct IA IA IB IB (pointK xA) (pointK xB)).f 0).hom
        (HA.tensorIn ((partialRel A R IA IA).obj (pointK xA))
          ((partialRel B R IB IB).obj (pointK xB)) 0 0 0 (add_zero 0) (a ⊗ₜ[R] b))))
      hzcA hzcB).trans hbPe.symm
  exact ⟨vP0, bP, ζP, hvP0, hbPe', hζP, hcls⟩

end Slice

section RefAbs

variable {XA XB YA YB YT : Type} [TopologicalSpace XA] [CompactSpace XA] [T2Space XA]
  [TopologicalSpace XB] [CompactSpace XB] [T2Space XB]
  [TopologicalSpace YA] [CompactSpace YA] [T2Space YA]
  [TopologicalSpace YB] [CompactSpace YB] [T2Space YB]
  [TopologicalSpace YT] [CompactSpace YT] [T2Space YT]
  {ιA ιB κA κB κT : Type} [DecidableEq ιA] [Fintype ιA] [DecidableEq ιB] [Fintype ιB]
  [DecidableEq κA] [DecidableEq κB] [DecidableEq κT]
  {dA dB dA' dB' dT' : ℤ}

set_option maxHeartbeats 200000 in
theorem prod_ref_value_abs
    (AA : GA.Atlas XA ιA dA) (BB : GA.Atlas XB ιB dB)
    (PP : GA.Atlas (XA × XB) (ιA ⊕ ιB) (dA + dB))
    (pa : GA.Atlas YA κA dA') (pb : GA.Atlas YB κB dB') (pt : GA.Atlas YT κT dT')
    (R : Type) [CommRing R]
    (hA : GA.UnitsAt AA.lab R) (hB : GA.UnitsAt BB.lab R) (hPP : GA.UnitsAt PP.lab R)
    (Tx : RelativeExteriorProduct AA BB PP hA hB hPP)
    (uA : GA.NormalProductLaws AA R) (uB : GA.NormalProductLaws BB R)
    (uP : GA.NormalProductLaws PP R)
    (fA : ιA → κA) (gA : XA ≃ₜ YA)
    (hcA : ∀ I : Finset ιA, AA.charts.space I ≃ₜ pa.charts.space (I.image fA))
    (hrA : IsRestriction AA.toPre pa.toPre fA (fun x z => z = gA x) hcA) (hdimA : dA = dA')
    (OA : GA.OrientationSystem YA ℤ) (eA_or : GA.OrientationIdentification pa ℤ OA)
    (hloA : GA.LocallyOrientable pa)
    (mA : ∀ I : Finset ιA, C(AA.charts.space I, pa.charts.space (I.image fA)))
    (hmA : ∀ I y, mA I y = hcA I y)
    (fB : ιB → κB) (gB : XB ≃ₜ YB)
    (hcB : ∀ I : Finset ιB, BB.charts.space I ≃ₜ pb.charts.space (I.image fB))
    (hrB : IsRestriction BB.toPre pb.toPre fB (fun x z => z = gB x) hcB) (hdimB : dB = dB')
    (OB : GA.OrientationSystem YB ℤ) (eB_or : GA.OrientationIdentification pb ℤ OB)
    (hloB : GA.LocallyOrientable pb)
    (mB : ∀ I : Finset ιB, C(BB.charts.space I, pb.charts.space (I.image fB)))
    (hmB : ∀ I y, mB I y = hcB I y)
    (fP : ιA ⊕ ιB → κT) (gP : (XA × XB) ≃ₜ YT)
    (hcP_ref : ∀ I : Finset (ιA ⊕ ιB), PP.charts.space I ≃ₜ pt.charts.space (I.image fP))
    (hrP : IsRestriction PP.toPre pt.toPre fP (fun x z => z = gP x) hcP_ref)
    (hdimP : dA + dB = dT')
    (OT : GA.OrientationSystem YT ℤ) (eT_or : GA.OrientationIdentification pt ℤ OT)
    (heT_or : GA.CompatibleIdentification pt ℤ OT eT_or) (hloT : GA.LocallyOrientable pt)
    (mP : ∀ I : Finset (ιA ⊕ ιB), C(PP.charts.space I, pt.charts.space (I.image fP)))
    (hmP : ∀ I y, mP I y = hcP_ref I y)
    (lZ : HA.RelativeShuffleLeibniz ℤ)
    (xA : XA) (xB : XB) (hxA : xA ∉ AA.boundary) (hxB : xB ∉ BB.boundary)
    (vA : OA.fiber (gA xA)) (vB : OB.fiber (gB xB)) (vP : OT.fiber (gP (xA, xB)))
    (yA : ((virtualRel AA R hA).obj (fullSupport XA)).X 0)
    (yB : ((virtualRel BB R hB).obj (fullSupport XB)).X 0)
    (zA : ((virtualRel AA R hA).obj (pointK xA)).cycles 0)
    (zB : ((virtualRel BB R hB).obj (pointK xB)).cycles 0)
    (hzA : (((virtualRel AA R hA).res (fullSupport _) (pointK xA) (Set.subset_univ _)).f 0).hom yA =
      (((virtualRel AA R hA).obj (pointK xA)).iCycles 0).hom zA)
    (hzB : (((virtualRel BB R hB).res (fullSupport _) (pointK xB) (Set.subset_univ _)).f 0).hom yB =
      (((virtualRel BB R hB).obj (pointK xB)).iCycles 0).hom zB)
    (hvA : IsRelValueAt AA R hA uA xA zA
      (fun I y _ hy w c => RefValue AA R pa OA eA_or fA mA (gA xA) ((1 : R) ⊗ₜ[ℤ] vA) I y hy w c))
    (hvB : IsRelValueAt BB R hB uB xB zB
      (fun I y _ hy w c => RefValue BB R pb OB eB_or fB mB (gB xB) ((1 : R) ⊗ₜ[ℤ] vB) I y hy w c))
    (hdI_fn : ∀ (IA : Finset ιA) (IB : Finset ιB),
      GA.dimE AA.lab IA = GA.dimE pa.lab (IA.image fA) →
      GA.dimE BB.lab IB = GA.dimE pb.lab (IB.image fB) →
      GA.dimE AA.lab IA + GA.dimE BB.lab IB = GA.dimE PP.lab (productIndex IA IB))
    (hGerm : ∀ (IA : Finset ιA) (IB : Finset ιB)
      (yA0 : AA.Regular IA) (yB0 : BB.Regular IB)
      (hyA : yA0.val ∉ AA.charts.bd IA) (hyB : yB0.val ∉ BB.charts.bd IB)
      (yA' : pa.Regular (IA.image fA))
      (hfA' : GA.Foot pa.transitions ∅ (IA.image fA) yA'.val (pa.base (gA xA)))
      (hyA' : yA'.val ∉ pa.charts.bd (IA.image fA))
      (yB' : pb.Regular (IB.image fB))
      (hfB' : GA.Foot pb.transitions ∅ (IB.image fB) yB'.val (pb.base (gB xB)))
      (hyB' : yB'.val ∉ pb.charts.bd (IB.image fB))
      (φA : C(GA.E AA.lab IA, GA.E pa.lab (IA.image fA))) (hφA : Set.MapsTo φA {0}ᶜ {0}ᶜ)
      (hdA : GA.dimE AA.lab IA = GA.dimE pa.lab (IA.image fA))
      (χA : C(AA.Regular IA, pa.Regular (IA.image fA))) (hχA : Set.MapsTo χA {yA0}ᶜ {yA'}ᶜ)
      (wzA : GA.ObsLine AA.lab IA ℤ) (czA : GA.chartLine AA IA yA0 ℤ)
      (_a1 : yA'.val = hcA IA yA0.val) (_a2 : ∀ z, (χA z).val = hcA IA z.val)
      (_a3 : ∀ v (a : ↥IA), HEq (φA v ⟨fA a.1, Finset.mem_image_of_mem _ a.2⟩) (v a))
      (_a4 : HEq (HA.pointMap ℤ yA0 yA' (GA.regDim AA IA) χA hχA (intPart yA0 hyA czA))
        (intPart yA' hyA' (eA_or (IA.image fA) (gA xA) yA' hfA' vA
          ((obsLineMap φA hφA hdA).hom wzA))))
      (φB : C(GA.E BB.lab IB, GA.E pb.lab (IB.image fB))) (hφB : Set.MapsTo φB {0}ᶜ {0}ᶜ)
      (hdB : GA.dimE BB.lab IB = GA.dimE pb.lab (IB.image fB))
      (χB : C(BB.Regular IB, pb.Regular (IB.image fB))) (hχB : Set.MapsTo χB {yB0}ᶜ {yB'}ᶜ)
      (wzB : GA.ObsLine BB.lab IB ℤ) (czB : GA.chartLine BB IB yB0 ℤ)
      (_b1 : yB'.val = hcB IB yB0.val) (_b2 : ∀ z, (χB z).val = hcB IB z.val)
      (_b3 : ∀ v (a : ↥IB), HEq (φB v ⟨fB a.1, Finset.mem_image_of_mem _ a.2⟩) (v a))
      (_b4 : HEq (HA.pointMap ℤ yB0 yB' (GA.regDim BB IB) χB hχB (intPart yB0 hyB czB))
        (intPart yB' hyB' (eB_or (IB.image fB) (gB xB) yB' hfB' vB
          ((obsLineMap φB hφB hdB).hom wzB))))
      (Φ : (GA.E AA.lab Finset.univ × GA.E BB.lab Finset.univ) ≃L[ℝ] GA.E PP.lab Finset.univ)
      (_hΦ : IsProductObsEquiv Φ)
      (hy0 : (regProd Tx.isProduct IA IB (yA0, yB0)).val ∉ PP.charts.bd (productIndex IA IB))
      (y0' : pt.Regular ((productIndex IA IB).image fP))
      (hf0' : GA.Foot pt.transitions ∅ ((productIndex IA IB).image fP) y0'.val
        (pt.base (gP (xA, xB))))
      (hy0' : y0'.val ∉ pt.charts.bd ((productIndex IA IB).image fP))
      (φP : C(GA.E PP.lab (productIndex IA IB), GA.E pt.lab ((productIndex IA IB).image fP)))
      (hφP : Set.MapsTo φP {0}ᶜ {0}ᶜ)
      (hdP : GA.dimE PP.lab (productIndex IA IB) = GA.dimE pt.lab ((productIndex IA IB).image fP))
      (χP : C(PP.Regular (productIndex IA IB), pt.Regular ((productIndex IA IB).image fP)))
      (hχP : Set.MapsTo χP {regProd Tx.isProduct IA IB (yA0, yB0)}ᶜ {y0'}ᶜ)
      (czP : GA.chartLine PP (productIndex IA IB) (regProd Tx.isProduct IA IB (yA0, yB0)) ℤ)
      (_p1 : y0'.val = hcP_ref (productIndex IA IB) (regProd Tx.isProduct IA IB (yA0, yB0)).val)
      (_p2 : ∀ z, (χP z).val = hcP_ref (productIndex IA IB) z.val)
      (_p3 : ∀ v (a : ↥(productIndex IA IB)),
        HEq (φP v ⟨fP a.1, Finset.mem_image_of_mem _ a.2⟩) (v a))
      (hdI : GA.dimE AA.lab IA + GA.dimE BB.lab IB = GA.dimE PP.lab (productIndex IA IB))
      (hnP : GA.regDim AA IA + GA.regDim BB IB = GA.regDim PP (productIndex IA IB))
      (hmI : Set.MapsTo (prodIn AA BB PP Φ IA IB) {(0, 0)}ᶜ {0}ᶜ)
      (hmτ : Set.MapsTo (regProd Tx.isProduct IA IB) {(yA0, yB0)}ᶜ
        {regProd Tx.isProduct IA IB (yA0, yB0)}ᶜ)
      (_p4 : HEq (HA.pointMap ℤ (regProd Tx.isProduct IA IB (yA0, yB0)) y0'
          (GA.regDim PP (productIndex IA IB)) χP hχP
          (intPart (regProd Tx.isProduct IA IB (yA0, yB0)) hy0 czP))
        (intPart y0' hy0' (eT_or ((productIndex IA IB).image fP) (gP (xA, xB)) y0' hf0' vP
          ((obsLineMap φP hφP hdP).hom
            (HA.pointMap ℤ ((0 : GA.E AA.lab IA), (0 : GA.E BB.lab IB))
              (0 : GA.E PP.lab (productIndex IA IB)) (GA.dimE PP.lab (productIndex IA IB))
              (prodIn AA BB PP Φ IA IB) hmI
              (crossN ℤ lZ
                (0 : GA.E AA.lab IA) (0 : GA.E BB.lab IB) (GA.dimE AA.lab IA)
                (GA.dimE BB.lab IB) (GA.dimE PP.lab (productIndex IA IB)) hdI wzA wzB)))))),
      let y0 := regProd Tx.isProduct IA IB (yA0, yB0)
      HA.pointMap ℤ (yA0, yB0) y0 (GA.regDim PP (productIndex IA IB)) (regProd Tx.isProduct IA IB)
          hmτ (crossN ℤ lZ yA0 yB0 (GA.regDim AA IA) (GA.regDim BB IB) _ hnP
            (intPart yA0 hyA czA) (intPart yB0 hyB czB)) =
        paritySign ((GA.dimE pa.lab (IA.image fA) : ℤ) * dB') • intPart y0 hy0 czP)
    (k : ℤ) :
    HasRefValueAt PP R hPP uP pt OT eT_or fP mP (xA, xB) (gP (xA, xB)) ((1 : R) ⊗ₜ[ℤ] (k • vP))
      (k • ((eqToHom (congrArg (virtualRel PP R hPP).obj productSupport_fullSupport)).f 0).hom
        ((Tx.rel (fullSupport XA) (fullSupport XB)).f 0 |>.hom
          (HA.tensorIn ((virtualRel AA R hA).obj (fullSupport XA))
            ((virtualRel BB R hB).obj (fullSupport XB)) 0 0 0 (add_zero 0) (yA ⊗ₜ[R] yB)))) := by
  obtain ⟨IA, yA0, pfA, hyA, yA', hfA', hyA', φA, hφA, hdA, χA, hχA, wzA, wA, czA, cA, restA⟩ :=
    factor_data AA pa fA gA hcA hrA hdimA OA eA_or hloA R mA hmA hA uA xA hxA vA zA hvA
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, restA2⟩ := restA
  obtain ⟨hNA, bA, zcA, hzcA, hzAc, hζA⟩ := restA2
  obtain ⟨IB, yB0, pfB, hyB, yB', hfB', hyB', φB, hφB, hdB, χB, hχB, wzB, wB, czB, cB, restB⟩ :=
    factor_data BB pb fB gB hcB hrB hdimB OB eB_or hloB R mB hmB hB uB xB hxB vB zB hvB
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, restB2⟩ := restB
  obtain ⟨hNB, bB, zcB, hzcB, hzBc, hζB⟩ := restB2
  have hcP := Tx.isProduct
  obtain ⟨Φ, hdimΦ, hmS, hΦ, hrep⟩ := exists_prod_rep Tx IA IB (pointK xA) (pointK xB)
  let y0 := regProd hcP IA IB (yA0, yB0)
  have hy0v : Tx.chart IA IB y0.val = (yA0.val, yB0.val) :=
    (Tx.chart IA IB).apply_symm_apply _
  have hy0 : y0.val ∉ PP.charts.bd (productIndex IA IB) := by
    intro h
    rw [hcP.bd IA IB y0.val, hy0v] at h
    exact h.elim hyA hyB
  have pP : GA.Foot PP.transitions ∅ (productIndex IA IB) y0.val (PP.base (xA, xB)) := by
    have key := (hcP.foot ∅ ∅ IA IB y0.val
      (cast (congrArg PP.charts.space productIndex_empty.symm) (PP.base (xA, xB)))).2 (by
      have e1 := hcP.base (xA, xB)
      rw [e1, hy0v]
      exact ⟨pfA, pfB⟩)
    exact foot_cast PP productIndex_empty (cast_heq _ _) key
  have hmI : Set.MapsTo (prodIn AA BB PP Φ IA IB) {(0, 0)}ᶜ {0}ᶜ := fun p hp h =>
    hp (prodIn_injective AA BB PP Φ hΦ IA IB (h.trans (prodIn_zero AA BB PP Φ IA IB).symm))
  have hmc : Set.MapsTo (prodOut AA BB PP Φ IA IB) {(0, 0)}ᶜ {0}ᶜ := fun p hp h =>
    hp (prodOut_injective AA BB PP Φ hΦ IA IB (h.trans (prodOut_zero AA BB PP Φ IA IB).symm))
  have hmτ : Set.MapsTo (regProd hcP IA IB) {(yA0, yB0)}ᶜ {y0}ᶜ :=
    fun p hp h => hp (regProd_injective hcP IA IB h)
  have hdI : GA.dimE AA.lab IA + GA.dimE BB.lab IB = GA.dimE PP.lab (productIndex IA IB) :=
    hdI_fn IA IB hdA hdB
  have sA' := dimE_split AA.lab IA
  have sB' := dimE_split BB.lab IB
  have sP' := dimE_split PP.lab (productIndex IA IB)
  have hdc : GA.dimE AA.lab (Finset.univ \ IA) + GA.dimE BB.lab (Finset.univ \ IB) =
      GA.dimE PP.lab (Finset.univ \ productIndex IA IB) := by
    have h1 : (GA.dimE AA.lab IA + GA.dimE BB.lab IB) +
        (GA.dimE AA.lab (Finset.univ \ IA) + GA.dimE BB.lab (Finset.univ \ IB)) =
        GA.dimE PP.lab (productIndex IA IB) +
        GA.dimE PP.lab (Finset.univ \ productIndex IA IB) := by
      rw [sP', ← hdimΦ, ← sA', ← sB']; ring
    rw [hdI] at h1
    exact Nat.add_left_cancel h1
  have eA := atlas_regDim_eq AA IA yA0
  have eB := atlas_regDim_eq BB IB yB0
  have eP := atlas_regDim_eq PP (productIndex IA IB) y0
  have hnP : GA.regDim AA IA + GA.regDim BB IB = GA.regDim PP (productIndex IA IB) := by
    have h1 : ((GA.regDim AA IA + GA.regDim BB IB : ℕ) : ℤ) =
        (GA.regDim PP (productIndex IA IB) : ℤ) := by
      push_cast
      rw [← eA, ← eB, ← eP, ← hdI]
      push_cast
      ring
    exact Int.ofNat.inj h1
  have hn : GA.regDim PP (productIndex IA IB) +
      GA.dimE PP.lab (Finset.univ \ productIndex IA IB) =
      (GA.regDim AA IA + GA.dimE AA.lab (Finset.univ \ IA)) +
      (GA.regDim BB IB + GA.dimE BB.lab (Finset.univ \ IB)) := by
    rw [← hnP, ← hdc]; ring
  have dP := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.chainDeg_zero
    PP (productIndex IA IB) y0
  have hNP : (chainIndex (chainShift PP)).f
      ((GA.regDim AA IA + GA.dimE AA.lab (Finset.univ \ IA)) +
      (GA.regDim BB IB + GA.dimE BB.lab (Finset.univ \ IB))) = 0 := hn ▸ dP
  let wzP : GA.ObsLine PP.lab (productIndex IA IB) ℤ :=
    HA.pointMap ℤ ((0 : GA.E AA.lab IA), (0 : GA.E BB.lab IB))
      (0 : GA.E PP.lab (productIndex IA IB)) (GA.dimE PP.lab (productIndex IA IB))
      (prodIn AA BB PP Φ IA IB) hmI
      (crossN ℤ lZ (0 : GA.E AA.lab IA) (0 : GA.E BB.lab IB) (GA.dimE AA.lab IA)
        (GA.dimE BB.lab IB) (GA.dimE PP.lab (productIndex IA IB)) hdI wzA wzB)
  obtain ⟨y0', hf0', hy0', φP, hφP, hdP, χP, hχP, czP, wP, cP, restP⟩ :=
    witness PP pt fP gP hcP_ref hrP hdimP OT eT_or R mP hmP
      (xA, xB) (productIndex IA IB) y0 pP hy0 vP wzP
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := restP
  rw [eqToHom_hom_symm (GA.chartLine_of_not_bd PP (productIndex IA IB) y0 hy0 R)] at p6
  let wP0 : GA.ObsLine PP.lab (productIndex IA IB) R :=
    HA.pointMap R ((0 : GA.E AA.lab IA), (0 : GA.E BB.lab IB))
      (0 : GA.E PP.lab (productIndex IA IB)) (GA.dimE PP.lab (productIndex IA IB))
      (prodIn AA BB PP Φ IA IB) hmI
      (crossN R uP.leibniz (0 : GA.E AA.lab IA) (0 : GA.E BB.lab IB) (GA.dimE AA.lab IA)
        (GA.dimE BB.lab IB) (GA.dimE PP.lab (productIndex IA IB)) hdI wA wB)
  obtain rfl : wP = wP0 := chg_unique ℤ R _ _ wzP _ _ p5
    (chg_pointMap ℤ R _ _ _ _ hmI _ _
      (chg_crossN R _ _ _ _ _ hdI lZ uP.leibniz a5 b5))
  have hwP : Function.Surjective (fun r : R => r • wP0) :=
    cross_surj_obs R uP.leibniz AA.lab BB.lab PP.lab _ _ _ (prodIn AA BB PP Φ IA IB)
      (prodInInv AA BB PP Φ IA IB) (prodInInv_prodIn AA BB PP Φ hΦ IA IB)
      (prodIn_prodInInv AA BB PP Φ hΦ IA IB) (prodIn_zero AA BB PP Φ IA IB) _ _ _
      (ImplicitAtlas.Full.VA.finrank_obstruction AA.lab IA)
      (ImplicitAtlas.Full.VA.finrank_obstruction BB.lab IB) hdI wA wB a6 b6 hmI
  obtain ⟨vP0, bP, ζP, hvP0, hbPe', hζP, hcls⟩ :=
    prod_slice_class AA BB PP R hA hB hPP Tx uA uB uP
      IA IB xA xB Φ hdimΦ hmS hΦ hrep yA0 yB0 pfA pfB pP hdI hdc hnP hn hNA hNB hNP
      wA wB hmI hmc hmτ bA bB zcA zcB hzcA hzcB cA cB hζA hζB
  have hE := hGerm IA IB yA0 yB0 hyA hyB yA' hfA' hyA' yB' hfB' hyB'
    φA hφA hdA χA hχA wzA czA a1 a2 a3 a4 φB hφB hdB χB hχB wzB czB b1 b2 b3 b4
    Φ hΦ hy0 y0' hf0' hy0' φP hφP hdP χP hχP czP p1 p2 p3 hdI hnP hmI hmτ p4
  have hcR := chg_scale_of_eq
    (paritySign ((GA.dimE pa.lab (IA.image fA) : ℤ) * dB')) hE
    (chg_pointMap ℤ R (yA0, yB0) y0 _ (regProd hcP IA IB) hmτ _ _
      (chg_crossN R yA0 yB0 _ _ _ hnP lZ uP.leibniz a7 b7)) p6
  have hsign : (HA.shiftSign R (chainShift AA * 0 + (GA.dimE AA.lab Finset.univ : ℤ) * dB) *
        (-1) ^ (GA.dimE AA.lab (Finset.univ \ IA) * GA.dimE BB.lab IB) *
        (-1) ^ (GA.dimE AA.lab (Finset.univ \ IA) * GA.regDim BB IB)) *
      ((paritySign ((GA.dimE pa.lab (IA.image fA) : ℤ) * dB') : ℤ) : R) = 1 := by
    have key := sign_cancel R (GA.dimE AA.lab Finset.univ) (GA.dimE AA.lab IA)
      (GA.dimE AA.lab (Finset.univ \ IA)) (GA.dimE BB.lab IB) (GA.regDim BB IB)
      dB' sA'.symm (eB.symm.trans (congrArg (· + (GA.dimE BB.lab IB : ℤ)) hdimB))
    rw [mul_zero, zero_add, ← hdA]
    exact Eq.trans (congrArg (fun z : ℤ =>
      HA.shiftSign R ((GA.dimE AA.lab Finset.univ : ℤ) * z) *
        (-1) ^ (GA.dimE AA.lab (Finset.univ \ IA) * GA.dimE BB.lab IB) *
        (-1) ^ (GA.dimE AA.lab (Finset.univ \ IA) * GA.regDim BB IB) *
      ((paritySign ((GA.dimE AA.lab IA : ℤ) * dB') : ℤ) : R)) hdimB) key
  have hcls2 := crossN_scale_cancel uP.leibniz y0
    (0 : GA.E PP.lab (Finset.univ \ productIndex IA IB))
    (GA.regDim PP (productIndex IA IB))
    (GA.dimE PP.lab (Finset.univ \ productIndex IA IB)) _ hn _ _ _ cP vP0 _ hcls hcR hsign
  have hxM : (xA, xB) ∈ (productSupport (pointK xA) (pointK xB)).1 :=
    ⟨Set.mem_singleton _, Set.mem_singleton _⟩
  exact prod_tail AA BB PP R hA hB hPP Tx uP xA xB yA yB zA zB
    hzA hzB IA IB zcA zcB hzAc hzBc y0 pP hy0 hxM _ hn hNP bP
    hbPe' wP0 hwP vP0 hvP0 ζP hζP cP hcls2 pt fP gP hcP_ref hrP hdimP OT eT_or heT_or hloT
    mP hmP vP p7 k

end RefAbs

section RefFinal

set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 400000

theorem tensorIn_heq_of_eq {R : Type} [CommRing R]
    {C1 C1' C2 C2' : HA.ComplexOf R} (h1 : C1 = C1') (h2 : C2 = C2')
    {n p q : ℤ} (hn : p + q = n)
    {x : C1.X p} {x' : C1'.X p} (hx : HEq x x')
    {y : C2.X q} {y' : C2'.X q} (hy : HEq y y') :
    HEq (HA.tensorIn C1 C2 n p q hn (x ⊗ₜ[R] y))
      (HA.tensorIn C1' C2' n p q hn (x' ⊗ₜ[R] y')) := by
  subst h1; subst h2; cases hx; cases hy; rfl

theorem relV_eq (c : GeomContext) (t : FlowTriple c.P) (s : c.F.X.Strata t) :
    (virtualRel (closedA c.data t (le_refl s)) c.R (c.data.units t s)).obj (fullSupport _) =
      relV c.data t (le_refl s) := rfl

variable (c : GeomContext) {T A B : FlowTriple c.P} (d : ProdDatum T A B) (sA : c.F.X.Strata A)
  (sB : c.F.X.Strata B)

local notation "AA" => closedA (GeomContext.data c) A (le_refl sA)
local notation "BB" => closedA (GeomContext.data c) B (le_refl sB)
local notation "pin" => ResolutionPinning.ProdData.input (GeomContext.prods c d)
local notation "PP" => ProductInput.atlas pin (le_refl sA) (le_refl sB)
local notation "Tx" => ProductInput.exterior pin (le_refl sA) (le_refl sB)
local notation "hPP" => ProductInput.units pin (le_refl sA) (le_refl sB)
local notation "pa" => VA.StratifiedAtlas.atlas (CornerAtlas.atlas
  (EquivariantCornerAtlas.toCornerAtlas (GeomContext.Atl c)) A sA)
local notation "pb" => VA.StratifiedAtlas.atlas (CornerAtlas.atlas
  (EquivariantCornerAtlas.toCornerAtlas (GeomContext.Atl c)) B sB)
local notation "pt" => VA.StratifiedAtlas.atlas (CornerAtlas.atlas
  (EquivariantCornerAtlas.toCornerAtlas (GeomContext.Atl c)) T (prodStratum _ d sA sB))

/-- Reference-atlas value of the exterior product of two interior corner classes. -/
theorem prod_ref_value
    (uA : GA.NormalProductLaws (closedA c.data A (le_refl sA)) c.R)
    (uB : GA.NormalProductLaws (closedA c.data B (le_refl sB)) c.R)
    (uP : GA.NormalProductLaws ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R)
    (xA : ↥(VA.closedStratum (c.subB.atlas A sA).baseStrata ⟨sA, le_refl _⟩))
    (xB : ↥(VA.closedStratum (c.subB.atlas B sB).baseStrata ⟨sB, le_refl _⟩))
    (hxA : xA ∉ (closedA c.data A (le_refl sA)).boundary)
    (hxB : xB ∉ (closedA c.data B (le_refl sB)).boundary)
    (vA : ↥((c.ω.O A sA).fiber xA.val)) (vB : ↥((c.ω.O B sB).fiber xB.val))
    (vP : ↥((c.ω.O T (prodStratum c.F.X d sA sB)).fiber (prodBase c d sA sB (xA, xB))))
    (hprod : IsProdValue c d sA sB xA.val xB.val (prodBase c d sA sB (xA, xB)) vA vB vP)
    (yA : (relV c.data A (le_refl sA)).X 0) (yB : (relV c.data B (le_refl sB)).X 0)
    (zA : ((virtualRel (closedA c.data A (le_refl sA)) c.R
      (c.data.units A sA)).obj (pointK xA)).cycles 0)
    (zB : ((virtualRel (closedA c.data B (le_refl sB)) c.R
      (c.data.units B sB)).obj (pointK xB)).cycles 0)
    (hzA : (((virtualRel (closedA c.data A (le_refl sA)) c.R (c.data.units A sA)).res
        (fullSupport _) (pointK xA) (Set.subset_univ _)).f 0).hom yA =
      (((virtualRel (closedA c.data A (le_refl sA)) c.R
        (c.data.units A sA)).obj (pointK xA)).iCycles 0).hom zA)
    (hzB : (((virtualRel (closedA c.data B (le_refl sB)) c.R (c.data.units B sB)).res
        (fullSupport _) (pointK xB) (Set.subset_univ _)).f 0).hom yB =
      (((virtualRel (closedA c.data B (le_refl sB)) c.R
        (c.data.units B sB)).obj (pointK xB)).iCycles 0).hom zB)
    (hvA : IsRelValueAt (closedA c.data A (le_refl sA)) c.R (c.data.units A sA) uA xA zA
      (intValueAt c A sA xA ((1 : c.R) ⊗ₜ[ℤ] vA)))
    (hvB : IsRelValueAt (closedA c.data B (le_refl sB)) c.R (c.data.units B sB) uB xB zB
      (intValueAt c B sB xB ((1 : c.R) ⊗ₜ[ℤ] vB)))
    (k : ℤ) :
    HasRefValueAt ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R
      ((c.prods d).input.units (le_refl sA) (le_refl sB)) uP
      (c.Atl.atlas T (prodStratum c.F.X d sA sB)).atlas (c.ω.O T (prodStratum c.F.X d sA sB))
      (c.ω.isOrientation T (prodStratum c.F.X d sA sB)) (prodF c d sA sB)
      (fun I => ⟨prodM c d sA sB I, (prodM c d sA sB I).continuous⟩) (xA, xB)
      (prodBase c d sA sB (xA, xB)) ((1 : c.R) ⊗ₜ[ℤ] (k • vP))
      (k • ((eqToHom (congrArg (virtualRel ((c.prods d).input.atlas (le_refl sA) (le_refl sB)) c.R
            ((c.prods d).input.units (le_refl sA) (le_refl sB))).obj
              productSupport_fullSupport)).f 0).hom
        ((((c.prods d).input.exterior (le_refl sA) (le_refl sB)).rel (fullSupport _)
            (fullSupport _)).f 0 |>.hom
          (HA.tensorIn ((virtualRel (closedA c.data A (le_refl sA)) c.R
              (c.data.units A sA)).obj (fullSupport _))
            ((virtualRel (closedA c.data B (le_refl sB)) c.R
              (c.data.units B sB)).obj (fullSupport _)) 0 0 0
            (add_zero 0) (yA ⊗ₜ[c.R] yB)))) := by
  have hrP := prodM_isRestriction c d sA sB
  have hK_fn : ∀ IA IB,
      ((IA.image (Resolution.incIdx c.e A sA)).disjSum
          (IB.image (Resolution.incIdx c.e B sB))).image (prodIdx c.Atl.index d sA sB) =
        (productIndex IA IB).image (prodF c d sA sB) := fun IA IB => by
    rw [productIndex, Finset.image_union]
    ext a
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_disjSum]
    constructor
    · rintro ⟨b, (⟨a', ha', rfl⟩ | ⟨a', ha', rfl⟩), rfl⟩
      · obtain ⟨a'', h'', rfl⟩ := ha'
        exact Or.inl ⟨Sum.inl a'', ⟨a'', h'', rfl⟩, by rw [prodF_eq]; rfl⟩
      · obtain ⟨a'', h'', rfl⟩ := ha'
        exact Or.inr ⟨Sum.inr a'', ⟨a'', h'', rfl⟩, by rw [prodF_eq]; rfl⟩
    · rintro (⟨b, ⟨a', ha', rfl⟩, rfl⟩ | ⟨b, ⟨a', ha', rfl⟩, rfl⟩)
      · exact ⟨Sum.inl (Resolution.incIdx c.e A sA a'), Or.inl ⟨_, ⟨a', ha', rfl⟩, rfl⟩,
          by rw [prodF_eq]; rfl⟩
      · exact ⟨Sum.inr (Resolution.incIdx c.e B sB a'), Or.inr ⟨_, ⟨a', ha', rfl⟩, rfl⟩,
          by rw [prodF_eq]; rfl⟩
  have hdI_fn : ∀ IA IB,
      GA.dimE (AA).lab IA = GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) →
      GA.dimE (BB).lab IB = GA.dimE (pb).lab (IB.image (Resolution.incIdx c.e B sB)) →
      GA.dimE (AA).lab IA + GA.dimE (BB).lab IB = GA.dimE (PP).lab (productIndex IA IB) := by
    intro IA IB hdA hdB
    obtain ⟨r1, r2, r3, _⟩ := c.Atl.identification.prod_isRestrictionOfProd d sA sB
    obtain ⟨_, _, hφod, _, _⟩ :=
      ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.exists_obsProd (pa).lab (pb).lab (pt).lab
        (prodIdx c.Atl.index d sA sB) r1 r2 r3 (IA.image (Resolution.incIdx c.e A sA))
        (IB.image (Resolution.incIdx c.e B sB))
    have hdEP := dimE_ref PP pt (prodF c d sA sB) (prodHomeo c d sA sB) (prodM c d sA sB) hrP
      (productIndex IA IB)
    rw [hdEP, ← hK_fn IA IB, hφod, hdA, hdB]
  have lZ : HA.RelativeShuffleLeibniz ℤ :=
    (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws _ _ _
      AA ℤ).leibniz
  have p1 := prod_ref_value_abs AA BB PP pa pb pt c.R (c.data.units A sA) (c.data.units B sB) hPP Tx
    uA uB uP
  have p2 := p1
    (Resolution.incIdx c.e A sA) (fullHomeo c A sA) (stratumRef c A sA)
    (stratumRef_isRestriction c A sA) (hdimF c A sA)
    (c.ω.O A sA) (c.ω.isOrientation A sA) (c.ω.locallyOrientable A sA)
    (mR c A sA) (fun I y => (stratumRef_apply c A sA I y).symm)
  have p3 := p2
    (Resolution.incIdx c.e B sB) (fullHomeo c B sB) (stratumRef c B sB)
    (stratumRef_isRestriction c B sB) (hdimF c B sB)
    (c.ω.O B sB) (c.ω.isOrientation B sB) (c.ω.locallyOrientable B sB)
    (mR c B sB) (fun I y => (stratumRef_apply c B sB I y).symm)
  have p4 := p3
    (prodF c d sA sB) (prodHomeo c d sA sB) (prodM c d sA sB) hrP (hdimP c d sA sB)
    (c.ω.O T (prodStratum c.F.X d sA sB)) (c.ω.isOrientation T (prodStratum c.F.X d sA sB))
    (c.ω.orientationCompatible T (prodStratum c.F.X d sA sB))
    (c.ω.locallyOrientable T (prodStratum c.F.X d sA sB))
    (fun I => ⟨prodM c d sA sB I, (prodM c d sA sB I).continuous⟩) (fun _ _ => rfl)
    lZ
  have p5 := p4 xA xB hxA hxB vA vB vP yA yB zA zB hzA hzB
  have p6 := p5 hvA hvB
  have p7 := p6 hdI_fn
    (fun IA IB yA0 yB0 hyA hyB yA' hfA' hyA' yB' hfB' hyB'
      φA hφA hdA χA hχA wzA czA a1 a2 a3 a4 φB hφB hdB χB hχB wzB czB b1 b2 b3 b4
      Φ hΦ hy0 y0' hf0' hy0' φP hφP hdP χP hχP czP p1 p2 p3 hdI hnP hmI hmτ p4 =>
      prod_germ_int c d sA sB lZ xA xB vA vB vP hprod IA IB yA0 yB0 hyA hyB yA' hfA' hyA' yB'
        hfB' hyB' φA hφA hdA χA hχA wzA czA a1 a2 a3 a4 φB hφB hdB χB hχB wzB czB b1 b2 b3 b4
        Φ hΦ hy0 y0' hf0' hy0' φP hφP hdP χP hχP czP p1 p2 p3 hdI hnP hmI hmτ (hK_fn IA IB) p4)
    k
  exact p7

end RefFinal

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end
