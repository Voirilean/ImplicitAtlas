import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product.Tail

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

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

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

section Main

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

set_option maxHeartbeats 6000000 in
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
          (HA.tensorIn (relV c.data A (le_refl sA)) (relV c.data B (le_refl sB)) 0 0 0
            (add_zero 0) (yA ⊗ₜ[c.R] yB)))) := by
  -- the two factors
  obtain ⟨IA, yA0, pfA, hyA, yA', hfA', hyA', φA, hφA, hdA, χA, hχA, wzA, wA, czA, cA, restA⟩ :=
    factor_data (closedA c.data A (le_refl sA)) (c.Atl.atlas A sA).atlas
      (Resolution.incIdx c.e A sA) (fullHomeo c A sA) (stratumRef c A sA)
      (stratumRef_isRestriction c A sA) (hdimF c A sA) (c.ω.O A sA) (c.ω.isOrientation A sA)
      (c.ω.locallyOrientable A sA) c.R (mR c A sA)
      (fun I y => (stratumRef_apply c A sA I y).symm) (c.data.units A sA) uA xA hxA vA zA hvA
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, restA2⟩ := restA
  obtain ⟨hNA, bA, zcA, hzcA, hzAc, hζA⟩ := restA2
  obtain ⟨IB, yB0, pfB, hyB, yB', hfB', hyB', φB, hφB, hdB, χB, hχB, wzB, wB, czB, cB, restB⟩ :=
    factor_data (closedA c.data B (le_refl sB)) (c.Atl.atlas B sB).atlas
      (Resolution.incIdx c.e B sB) (fullHomeo c B sB) (stratumRef c B sB)
      (stratumRef_isRestriction c B sB) (hdimF c B sB) (c.ω.O B sB) (c.ω.isOrientation B sB)
      (c.ω.locallyOrientable B sB) c.R (mR c B sB)
      (fun I y => (stratumRef_apply c B sB I y).symm) (c.data.units B sB) uB xB hxB vB zB hvB
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, restB2⟩ := restB
  obtain ⟨hNB, bB, zcB, hzcB, hzBc, hζB⟩ := restB2
  -- the product chart
  have hcP := (Tx).isProduct
  obtain ⟨Φ, hdimΦ, hmS, hΦ, hrep⟩ := exists_prod_rep Tx IA IB (pointK xA) (pointK xB)
  have lZ : HA.RelativeShuffleLeibniz ℤ :=
    (ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws _ _ _
      AA ℤ).leibniz
  let y0 := regProd hcP IA IB (yA0, yB0)
  have hy0v : (Tx).chart IA IB y0.val = (yA0.val, yB0.val) :=
    ((Tx).chart IA IB).apply_symm_apply _
  have hy0 : y0.val ∉ (PP).charts.bd (productIndex IA IB) := by
    intro h
    rw [hcP.bd IA IB y0.val, hy0v] at h
    exact h.elim hyA hyB
  have pP : GA.Foot (PP).transitions ∅ (productIndex IA IB) y0.val ((PP).base (xA, xB)) := by
    have key := (hcP.foot ∅ ∅ IA IB y0.val
      (cast (congrArg (PP).charts.space productIndex_empty.symm) ((PP).base (xA, xB)))).2 (by
      have e1 := hcP.base (xA, xB)
      rw [e1, hy0v]
      exact ⟨pfA, pfB⟩)
    exact foot_cast PP productIndex_empty (cast_heq _ _) key
  -- the witness on the product
  have hrP := prodM_isRestriction c d sA sB
  have hdP0 := hdimP c d sA sB
  have hmI : Set.MapsTo (prodIn AA BB PP Φ IA IB) {(0, 0)}ᶜ {0}ᶜ := fun p hp h =>
    hp (prodIn_injective AA BB PP Φ hΦ IA IB (h.trans (prodIn_zero AA BB PP Φ IA IB).symm))
  have hmc : Set.MapsTo (prodOut AA BB PP Φ IA IB) {(0, 0)}ᶜ {0}ᶜ := fun p hp h =>
    hp (prodOut_injective AA BB PP Φ hΦ IA IB (h.trans (prodOut_zero AA BB PP Φ IA IB).symm))
  -- degrees of the obstruction coordinates
  obtain ⟨r1, r2, r3, _, _, _, _, rreg, rbd, restR⟩ :=
    c.Atl.identification.prod_isRestrictionOfProd d sA sB
  obtain ⟨_, _, _, _⟩ := restR
  obtain ⟨φo, hφo0, hφod, hφoA, hφoB⟩ :=
    ImplicitAtlas.Full.FA.AugmentedCoherence.OddOmega.exists_obsProd (pa).lab (pb).lab (pt).lab
      (prodIdx c.Atl.index d sA sB) r1 r2 r3 (IA.image (Resolution.incIdx c.e A sA))
      (IB.image (Resolution.incIdx c.e B sB))
  have hK : ((IA.image (Resolution.incIdx c.e A sA)).disjSum
        (IB.image (Resolution.incIdx c.e B sB))).image (prodIdx c.Atl.index d sA sB) =
      (productIndex IA IB).image (prodF c d sA sB) := by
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
  have hdEA : GA.dimE (AA).lab IA = GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) :=
    hdA
  have hdEB : GA.dimE (BB).lab IB = GA.dimE (pb).lab (IB.image (Resolution.incIdx c.e B sB)) :=
    hdB
  have hdEP := dimE_ref PP pt (prodF c d sA sB) (prodHomeo c d sA sB) (prodM c d sA sB) hrP
    (productIndex IA IB)
  have hdI : GA.dimE (AA).lab IA + GA.dimE (BB).lab IB =
      GA.dimE (PP).lab (productIndex IA IB) := by
    rw [hdEP, ← hK, hφod, hdEA, hdEB]
  have sA' := dimE_split (AA).lab IA
  have sB' := dimE_split (BB).lab IB
  have sP' := dimE_split (PP).lab (productIndex IA IB)
  have hdc : GA.dimE (AA).lab (Finset.univ \ IA) + GA.dimE (BB).lab (Finset.univ \ IB) =
      GA.dimE (PP).lab (Finset.univ \ productIndex IA IB) := by omega
  -- the witness
  let wzP : GA.ObsLine (PP).lab (productIndex IA IB) ℤ :=
    HA.pointMap ℤ ((0 : GA.E (AA).lab IA), (0 : GA.E (BB).lab IB))
      (0 : GA.E (PP).lab (productIndex IA IB)) (GA.dimE (PP).lab (productIndex IA IB))
      (prodIn AA BB PP Φ IA IB) hmI
      (crossN ℤ lZ (0 : GA.E (AA).lab IA) (0 : GA.E (BB).lab IB) (GA.dimE (AA).lab IA)
        (GA.dimE (BB).lab IB) (GA.dimE (PP).lab (productIndex IA IB)) hdI wzA wzB)
  obtain ⟨y0', hf0', hy0', φP, hφP, hdP, χP, hχP, czP, wP, cP, restP⟩ :=
    witness PP pt (prodF c d sA sB) (prodHomeo c d sA sB) (prodM c d sA sB) hrP hdP0
      (c.ω.O T (prodStratum c.F.X d sA sB)) (c.ω.isOrientation T (prodStratum c.F.X d sA sB))
      c.R (fun I => ⟨prodM c d sA sB I, (prodM c d sA sB I).continuous⟩) (fun _ _ => rfl)
      (xA, xB) (productIndex IA IB) y0 pP hy0 vP wzP
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := restP
  rw [eqToHom_hom_symm (GA.chartLine_of_not_bd PP (productIndex IA IB) y0 hy0 c.R)] at p6
  -- the product generator
  let wP0 : GA.ObsLine (PP).lab (productIndex IA IB) c.R :=
    HA.pointMap c.R ((0 : GA.E (AA).lab IA), (0 : GA.E (BB).lab IB))
      (0 : GA.E (PP).lab (productIndex IA IB)) (GA.dimE (PP).lab (productIndex IA IB))
      (prodIn AA BB PP Φ IA IB) hmI
      (crossN c.R uA.leibniz (0 : GA.E (AA).lab IA) (0 : GA.E (BB).lab IB) (GA.dimE (AA).lab IA)
        (GA.dimE (BB).lab IB) (GA.dimE (PP).lab (productIndex IA IB)) hdI wA wB)
  obtain rfl : wP = wP0 := chg_unique ℤ c.R _ _ wzP _ _ p5
    (chg_pointMap ℤ c.R _ _ _ _ hmI _ _
      (chg_crossN c.R _ _ _ _ _ hdI lZ uA.leibniz a5 b5))
  let wP := wP0
  obtain ⟨-, vAR, -, -, hvAs⟩ := obs_gen ℤ c.R (AA).lab (Finset.univ \ IA)
  obtain ⟨-, vBR, -, -, hvBs⟩ := obs_gen ℤ c.R (BB).lab (Finset.univ \ IB)
  have hwP : Function.Surjective (fun r : c.R => r • wP) :=
    cross_surj_obs c.R uA.leibniz (AA).lab (BB).lab (PP).lab _ _ _ (prodIn AA BB PP Φ IA IB) (prodInInv AA BB PP Φ IA IB)
      (prodInInv_prodIn AA BB PP Φ hΦ IA IB) (prodIn_prodInInv AA BB PP Φ hΦ IA IB)
      (prodIn_zero AA BB PP Φ IA IB) _ _ _ (ImplicitAtlas.Full.VA.finrank_obstruction (AA).lab IA)
      (ImplicitAtlas.Full.VA.finrank_obstruction (BB).lab IB) hdI wA wB a6 b6 hmI
  let vP0 : GA.ObsLine (PP).lab (Finset.univ \ productIndex IA IB) c.R :=
    HA.pointMap c.R ((0 : GA.E (AA).lab (Finset.univ \ IA)), (0 : GA.E (BB).lab (Finset.univ \ IB)))
      (0 : GA.E (PP).lab (Finset.univ \ productIndex IA IB))
      (GA.dimE (PP).lab (Finset.univ \ productIndex IA IB)) (prodOut AA BB PP Φ IA IB) hmc
      (crossN c.R uA.leibniz (0 : GA.E (AA).lab (Finset.univ \ IA))
        (0 : GA.E (BB).lab (Finset.univ \ IB)) (GA.dimE (AA).lab (Finset.univ \ IA))
        (GA.dimE (BB).lab (Finset.univ \ IB))
        (GA.dimE (PP).lab (Finset.univ \ productIndex IA IB)) hdc vAR vBR)
  have hvP0 : Function.Surjective (fun r : c.R => r • vP0) :=
    cross_surj_obs c.R uA.leibniz (AA).lab (BB).lab (PP).lab _ _ _ (prodOut AA BB PP Φ IA IB) (prodOutInv AA BB PP Φ IA IB)
      (prodOutInv_prodOut AA BB PP Φ hΦ IA IB) (prodOut_prodOutInv AA BB PP Φ hΦ IA IB)
      (prodOut_zero AA BB PP Φ IA IB) _ _ _
      (ImplicitAtlas.Full.VA.finrank_obstruction (AA).lab (Finset.univ \ IA))
      (ImplicitAtlas.Full.VA.finrank_obstruction (BB).lab (Finset.univ \ IB)) hdc vAR vBR hvAs.2
      hvBs.2 hmc
  -- degrees of the chart lines
  have dA := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.chainDeg_zero
    AA IA yA0
  have dB := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.chainDeg_zero
    BB IB yB0
  have dP := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.Pair.Squares.chainDeg_zero
    PP (productIndex IA IB) y0
  have eA : (c.subB.atlas A sA).baseStrata.dim ⟨sA, le_refl sA⟩ + (GA.dimE (AA).lab IA : ℤ) =
      (GA.regDim AA IA : ℤ) := by
    have h := dA
    change (c.subB.atlas A sA).baseStrata.dim ⟨sA, le_refl sA⟩ +
      (GA.dimE (AA).lab Finset.univ : ℤ) -
      ((GA.regDim AA IA + GA.dimE (AA).lab (Finset.univ \ IA) : ℕ) : ℤ) = 0 at h
    push_cast at h
    omega
  have eB : (c.subB.atlas B sB).baseStrata.dim ⟨sB, le_refl sB⟩ + (GA.dimE (BB).lab IB : ℤ) =
      (GA.regDim BB IB : ℤ) := by
    have h := dB
    change (c.subB.atlas B sB).baseStrata.dim ⟨sB, le_refl sB⟩ +
      (GA.dimE (BB).lab Finset.univ : ℤ) -
      ((GA.regDim BB IB + GA.dimE (BB).lab (Finset.univ \ IB) : ℕ) : ℤ) = 0 at h
    push_cast at h
    omega
  have eP : (c.subB.atlas A sA).baseStrata.dim ⟨sA, le_refl sA⟩ +
      (c.subB.atlas B sB).baseStrata.dim ⟨sB, le_refl sB⟩ +
      (GA.dimE (PP).lab (productIndex IA IB) : ℤ) =
      (GA.regDim PP (productIndex IA IB) : ℤ) := by
    have h := dP
    change (c.subB.atlas A sA).baseStrata.dim ⟨sA, le_refl sA⟩ +
      (c.subB.atlas B sB).baseStrata.dim ⟨sB, le_refl sB⟩ +
      (GA.dimE (PP).lab Finset.univ : ℤ) -
      ((GA.regDim PP (productIndex IA IB) +
        GA.dimE (PP).lab (Finset.univ \ productIndex IA IB) : ℕ) : ℤ) = 0 at h
    push_cast at h
    omega
  have hnP : GA.regDim AA IA + GA.regDim BB IB = GA.regDim PP (productIndex IA IB) := by omega
  have hn : GA.regDim PP (productIndex IA IB) +
      GA.dimE (PP).lab (Finset.univ \ productIndex IA IB) =
      (GA.regDim AA IA + GA.dimE (AA).lab (Finset.univ \ IA)) +
      (GA.regDim BB IB + GA.dimE (BB).lab (Finset.univ \ IB)) := by omega
  -- the product representative
  have hNP : (chainIndex (chainShift PP)).f
      ((GA.regDim AA IA + GA.dimE (AA).lab (Finset.univ \ IA)) +
      (GA.regDim BB IB + GA.dimE (BB).lab (Finset.univ \ IB))) = 0 := hn ▸ dP
  obtain ⟨bP, hbP, hbPe⟩ := hrep _ _ bA bB 0 0 0 hNA hNB hNP (add_zero 0)
  have hps : productSupport (pointK xA) (pointK xB) = pointK (xA, xB) := by
    apply Subtype.ext
    change ({xA} : Set _) ×ˢ ({xB} : Set _) = {(xA, xB)}
    exact Set.singleton_prod_singleton
  have hxM : (xA, xB) ∈ (productSupport (pointK xA) (pointK xB)).1 :=
    ⟨Set.mem_singleton _, Set.mem_singleton _⟩
  -- its chain is closed
  have hucyc := tensor_cycle ((partialRel AA c.R IA IA).obj (pointK xA))
    ((partialRel BB c.R IB IB).obj (pointK xB))
    ((partialRel PP c.R (productIndex IA IB) (productIndex IA IB)).obj
      (productSupport (pointK xA) (pointK xB)))
    ((Tx).partialProduct IA IA IB IB (pointK xA) (pointK xB))
    ((((partialRel AA c.R IA IA).obj (pointK xA)).iCycles 0).hom zcA)
    ((((partialRel BB c.R IB IB).obj (pointK xB)).iCycles 0).hom zcB)
    (ConcreteCategory.congr_hom (((partialRel AA c.R IA IA).obj (pointK xA)).iCycles_d 0 1) zcA)
    (ConcreteCategory.congr_hom (((partialRel BB c.R IB IB).obj (pointK xB)).iCycles_d 0 1) zcB)
  rw [hzcA, hzcB, ← hbPe] at hucyc
  have htw := cycle_of_ext (twistedChains PP c.R (productIndex IA IB) (productIndex IA IB)
    (productSupport (pointK xA) (pointK xB))) (chainShift PP) _ hNP _ hucyc
  have hbPc : ((sliceChains PP c.R (productIndex IA IB)
      (productSupport (pointK xA) (pointK xB))).d
      ((GA.regDim AA IA + GA.dimE (AA).lab (Finset.univ \ IA)) +
        (GA.regDim BB IB + GA.dimE (BB).lab (Finset.univ \ IB)))
      ((ComplexShape.down ℕ).next
        ((GA.regDim AA IA + GA.dimE (AA).lab (Finset.univ \ IA)) +
          (GA.regDim BB IB + GA.dimE (BB).lab (Finset.univ \ IB))))).hom bP = 0 := by
    apply sliceChainMap_injective PP (productIndex IA IB)
      (productSupport (pointK xA) (pointK xB))
    rw [map_zero]
    exact (ConcreteCategory.congr_hom ((sliceChainMap PP c.R (productIndex IA IB)
      (productSupport (pointK xA) (pointK xB))).comm _ _) bP).symm.trans htw
  -- the slice class
  obtain ⟨ζA, hζA1, hζA2⟩ := hζA vAR
  obtain ⟨ζB, hζB1, hζB2⟩ := hζB vBR
  have hsA := slice_point_mem AA IA (pointK xA) xA (Set.mem_singleton _) yA0 pfA
  have hsB := slice_point_mem BB IB (pointK xB) xB (Set.mem_singleton _) yB0 pfB
  have hsP := slice_point_mem PP (productIndex IA IB) (productSupport (pointK xA) (pointK xB))
    (xA, xB) hxM y0 pP
  let fx := evalChains (PP).lab Finset.univ _
      (sliceChainAct PP c.R (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
      (obsCross PP c.R uP (productIndex IA IB) wP vP0) ≫
    toPoint (sliceSupport PP (productIndex IA IB) (productSupport (pointK xA) (pointK xB)))
      (y0, 0) hsP
  obtain ⟨ζP, hζP⟩ := ImplicitAtlas.Full.HA.Impl.LocalExcision.lift_cycle
    (slicePair PP c.R (productIndex IA IB) y0) _ (fx.f _ bP)
    (ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.DiagPoint.map_cycle _ _ fx bP hbPc)
  have hmτ : Set.MapsTo (regProd hcP IA IB) {(yA0, yB0)}ᶜ {regProd hcP IA IB (yA0, yB0)}ᶜ :=
    fun p hp h => hp (regProd_injective hcP IA IB h)
  have hcls := prod_class c.R hcP uA uB uP uA.leibniz Φ hΦ hdimΦ IA IB (pointK xA) (pointK xB)
    hdI hdc hmS yA0 yB0 hsA hsB hsP wA vAR wB vBR hmI hmc _ (shiftSign_mul_self _) _ _ rfl rfl
    bA bB bP hbP ζA ζB hζA1 hζB1 cA cB hζA2 hζB2 ζP hζP hnP hn hmτ
  -- the germ relation
  let fG : C((pa).Regular (IA.image (Resolution.incIdx c.e A sA)) ×
      (pb).Regular (IB.image (Resolution.incIdx c.e B sB)),
      (pt).Regular (((IA.image (Resolution.incIdx c.e A sA)).disjSum
        (IB.image (Resolution.incIdx c.e B sB))).image (prodIdx c.Atl.index d sA sB))) :=
    ⟨fun p => ⟨c.Atl.identification.prod d sA sB _ _ (p.1.val, p.2.val),
      (rreg _ _ _).1 ⟨p.1.property, p.2.property⟩⟩, by
      apply Continuous.subtype_mk
      exact (c.Atl.identification.prod d sA sB _ _).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prod_mk
          (continuous_subtype_val.comp continuous_snd))⟩
  have fGinj : Function.Injective fG := by
    intro p q h
    have h' := (c.Atl.identification.prod d sA sB _ _).injective (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (Prod.mk.inj h').1) (Subtype.ext (Prod.mk.inj h').2)
  have hpm : ∀ z : (PP).charts.space (productIndex IA IB),
      HEq (prodM c d sA sB (productIndex IA IB) z)
        (c.Atl.identification.prod d sA sB (IA.image (Resolution.incIdx c.e A sA))
          (IB.image (Resolution.incIdx c.e B sB))
          (stratumRef c A sA IA ((Tx).chart IA IB z).1,
            stratumRef c B sB IB ((Tx).chart IA IB z).2)) := fun z =>
    prodRef_heq (prodF_eq c d sA sB) (Tx).chart (stratumRef c A sA) (stratumRef c B sB)
      (c.Atl.identification.prod d sA sB) IA IB (productIndex IA IB) rfl z z HEq.rfl
  -- injectivity of the chart map of the product
  obtain ⟨_, _, _, _, _, hregP, resthP⟩ := id hrP
  obtain ⟨_⟩ := resthP
  have hχo : Topology.IsOpenEmbedding χP := by
    have e : χP = ⟨subtypeHomeo (prodM c d sA sB (productIndex IA IB)) _ _
        (hregP (productIndex IA IB)), (subtypeHomeo _ _ _ _).continuous⟩ :=
      ContinuousMap.ext fun z => Subtype.ext (p2 z)
    rw [e]
    exact (subtypeHomeo _ _ _ _).isOpenEmbedding
  have h0 : χP y0 = y0' := Subtype.ext ((p2 y0).trans p1.symm)
  have hpinj := (ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_bijective ℤ χP hχo y0 y0' h0
    (GA.regDim PP (productIndex IA IB)) hχP).1
  -- the values at the reference points
  have hχreg : ∀ a b, (χP (regProd hcP IA IB (a, b))).val =
      (prodM c d sA sB (productIndex IA IB) (regProd hcP IA IB (a, b)).val) := fun a b => p2 _
  have hχG : ∀ a b, HEq (χP (regProd hcP IA IB (a, b))).val (fG (χA a, χB b)).val := by
    intro a b
    refine (heq_of_eq (hχreg a b)).trans ((hpm _).trans (heq_of_eq ?_))
    have e : (Tx).chart IA IB (regProd hcP IA IB (a, b)).val = (a.val, b.val) :=
      ((Tx).chart IA IB).apply_symm_apply _
    rw [e]
    change _ = c.Atl.identification.prod d sA sB _ _ ((χA a).val, (χB b).val)
    rw [a2, b2]
  have hy0G : HEq y0'.val (fG (yA', yB')).val := by
    have h1 : χA yA0 = yA' := Subtype.ext ((a2 yA0).trans a1.symm)
    have h2 : χB yB0 = yB' := Subtype.ext ((b2 yB0).trans b1.symm)
    have h3 := hχG yA0 yB0
    rw [h1, h2] at h3
    exact (heq_of_eq (congrArg Subtype.val h0).symm).trans h3
  have p3' : ∀ v (a : ↥(productIndex IA IB))
      (b : ↥((productIndex IA IB).image (prodF c d sA sB))),
      b.1 = prodF c d sA sB a.1 → HEq (φP v b) (v a) := by
    intro v a b hb
    obtain rfl : b = ⟨prodF c d sA sB a.1, Finset.mem_image_of_mem _ a.2⟩ := Subtype.ext hb
    exact p3 v a
  -- these mention the image before it is generalized
  clear p1 p2 p3 hχreg hχo h0
  have hrPP := regDim_ref PP pt (prodF c d sA sB) (prodHomeo c d sA sB) (prodM c d sA sB) hrP
    hdP0 (productIndex IA IB)
  generalize (productIndex IA IB).image (prodF c d sA sB) = K at hK y0' hf0' hy0' φP hφP hdP χP hχP p4 p3' hχG hy0G hpinj hrPP
  subst hK
  have hy0e : y0' = fG (yA', yB') := Subtype.ext (eq_of_heq hy0G)
  subst hy0e
  have hχe : ∀ a b, χP (regProd hcP IA IB (a, b)) = fG (χA a, χB b) := fun a b =>
    Subtype.ext (eq_of_heq (hχG a b))
  have hdK : GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) +
      GA.dimE (pb).lab (IB.image (Resolution.incIdx c.e B sB)) =
      GA.dimE (pt).lab (((IA.image (Resolution.incIdx c.e A sA)).disjSum
        (IB.image (Resolution.incIdx c.e B sB))).image (prodIdx c.Atl.index d sA sB)) := hφod.symm
  have hφoinj : Set.MapsTo (⟨φo, φo.continuous⟩ : C(_, _)) {(0, 0)}ᶜ {0}ᶜ :=
    fun p hp h => hp (φo.injective (h.trans hφo0.symm))
  let W : GA.ObsLine (pt).lab (((IA.image (Resolution.incIdx c.e A sA)).disjSum
      (IB.image (Resolution.incIdx c.e B sB))).image (prodIdx c.Atl.index d sA sB)) ℤ :=
    HA.pointMap ℤ (0, 0) 0 _ ⟨φo, φo.continuous⟩ hφoinj
      (crossN ℤ lZ (0 : GA.E (pa).lab (IA.image (Resolution.incIdx c.e A sA)))
        (0 : GA.E (pb).lab (IB.image (Resolution.incIdx c.e B sB))) _ _ _ hdK
        ((obsLineMap φA hφA hdA).hom wzA) ((obsLineMap φB hφB hdB).hom wzB))
  have hW : HEq ((obsLineMap φP hφP hdP).hom wzP) W := by
    refine (obsLineMap_heq φP hφP hdP wzP).trans ?_
    have hcomp := ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp ℤ
      ((0 : GA.E (AA).lab IA), (0 : GA.E (BB).lab IB)) (0 : GA.E (PP).lab (productIndex IA IB))
      (0 : GA.E (pt).lab _) (GA.dimE (PP).lab (productIndex IA IB)) (prodIn AA BB PP Φ IA IB) φP
      hmI hφP
    refine (heq_of_eq (hcomp _).symm).trans ?_
    refine cross_obs_heq ℤ lZ (0 : GA.E (AA).lab IA) (0 : GA.E (BB).lab IB)
      (0 : GA.E (pa).lab _) (0 : GA.E (pb).lab _) (0 : GA.E (pt).lab _) φA φB hφA hφB
      ⟨φo, φo.continuous⟩ (φP.comp (prodIn AA BB PP Φ IA IB)) ?_ hφo0 (hφP.comp hmI) hφoinj
      _ _ _ _ _ _ hdEA hdEB hdP hdI hdK
      wzA wzB _ _ (obsLineMap_heq φA hφA hdA wzA) (obsLineMap_heq φB hφB hdB wzB)
    intro a b
    change φP (prodIn AA BB PP Φ IA IB (a, b)) = φo (φA a, φB b)
    funext s
    apply eq_of_heq
    obtain ⟨s, hs⟩ := s
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hs
    rcases Finset.mem_disjSum.1 hs' with ⟨α, hα, rfl⟩ | ⟨β, hβ, rfl⟩
    · obtain ⟨α', hα', rfl⟩ := Finset.mem_image.1 hα
      have hm : Sum.inl α' ∈ productIndex IA IB := by simpa [productIndex] using hα'
      refine (p3' _ ⟨Sum.inl α', hm⟩ _ (by rw [prodF_eq]; rfl)).trans
        ((prodIn_inl AA BB PP Φ hΦ IA IB a b α' hα' hm).trans ?_)
      exact ((hφoA (φA a, φB b) ⟨_, hα⟩ ⟨_, hs⟩ rfl).trans (a3 a ⟨α', hα'⟩)).symm
    · obtain ⟨β', hβ', rfl⟩ := Finset.mem_image.1 hβ
      have hm : Sum.inr β' ∈ productIndex IA IB := by simpa [productIndex] using hβ'
      refine (p3' _ ⟨Sum.inr β', hm⟩ _ (by rw [prodF_eq]; rfl)).trans
        ((prodIn_inr AA BB PP Φ hΦ IA IB a b β' hβ' hm).trans ?_)
      exact ((hφoB (φA a, φB b) ⟨_, hβ⟩ ⟨_, hs⟩ rfl).trans (b3 b ⟨β', hβ'⟩)).symm
  have hobs : ObsMatchesProd (pa).lab (pb).lab (pt).lab (prodIdx c.Atl.index d sA sB)
      (IA.image (Resolution.incIdx c.e A sA)) (IB.image (Resolution.incIdx c.e B sB))
      ⟨φo, φo.continuous⟩ :=
    ⟨φo.injective, hφo0, fun p a => hφoA p a ⟨_, _⟩ rfl, fun p b => hφoB p b ⟨_, _⟩ rfl⟩
  have hpush : PushesTo (⟨φo, φo.continuous⟩ : C(_, _)) (0, 0) 0
      (HA.pointCrossBilinear ℤ lZ (0 : GA.E (pa).lab (IA.image (Resolution.incIdx c.e A sA)))
        (0 : GA.E (pb).lab (IB.image (Resolution.incIdx c.e B sB))) (GA.dimE (pa).lab _)
        (GA.dimE (pb).lab _) ((obsLineMap φA hφA hdA).hom wzA) ((obsLineMap φB hφB hdB).hom wzB))
      W := by
    intro hm
    have key : ∀ (n : ℕ) (hn : GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) +
        GA.dimE (pb).lab (IB.image (Resolution.incIdx c.e B sB)) = n)
        (a : HA.pointH ℤ (0 : GA.E (pa).lab (IA.image (Resolution.incIdx c.e A sA))) _)
        (b : HA.pointH ℤ (0 : GA.E (pb).lab (IB.image (Resolution.incIdx c.e B sB))) _),
        HEq (HA.pointMap ℤ (0, 0) (0 : GA.E (pt).lab (((IA.image (Resolution.incIdx c.e A sA)).disjSum
              (IB.image (Resolution.incIdx c.e B sB))).image (prodIdx c.Atl.index d sA sB))) _
            ⟨φo, φo.continuous⟩ hm (HA.pointCrossBilinear ℤ lZ 0 0 _ _ a b))
          (HA.pointMap ℤ (0, 0) 0 n ⟨φo, φo.continuous⟩ hφoinj
            (crossN ℤ lZ 0 0 _ _ n hn a b)) := by
      intro n hn a b
      subst hn
      rfl
    exact key _ hdK _ _
  have hgerm := hprod lZ _ _ yA' yB' hfA' hfB' fG fGinj (fun _ => rfl) hf0' ⟨φo, φo.continuous⟩
    hobs _ _ W hpush
  have hG := germProd_apply lZ fG yA' yB' _ _ _ _ hgerm hyA' hyB' hy0'
  -- the integral chain level identity
  have hrA := regDim_ref AA pa (Resolution.incIdx c.e A sA) (fullHomeo c A sA) (stratumRef c A sA)
    (stratumRef_isRestriction c A sA) (hdimF c A sA) IA
  have hrB := regDim_ref BB pb (Resolution.incIdx c.e B sB) (fullHomeo c B sB) (stratumRef c B sB)
    (stratumRef_isRestriction c B sB) (hdimF c B sB) IB
  have hτinj : Function.Injective (regProd hcP IA IB) := regProd_injective hcP IA IB
  have hE : HA.pointMap ℤ (yA0, yB0) y0 (GA.regDim PP (productIndex IA IB)) (regProd hcP IA IB)
        hmτ (crossN ℤ lZ yA0 yB0 (GA.regDim AA IA) (GA.regDim BB IB) _ hnP
          (intPart yA0 hyA czA) (intPart yB0 hyB czB)) =
      paritySign ((GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) : ℤ) *
          cornerDim c.F.toFlowCategoryDiagram B sB) • intPart y0 hy0 czP := by
    apply hpinj
    rw [map_zsmul]
    apply eq_of_heq
    have hcomp := ImplicitAtlas.Full.HA.Impl.LocalCross.pointMap_comp ℤ (yA0, yB0) y0
      (fG (yA', yB')) (GA.regDim PP (productIndex IA IB)) (regProd hcP IA IB) χP hmτ hχP

    refine (heq_of_eq (hcomp _).symm).trans ?_
    have h1 : χA yA0 = yA' := Subtype.ext ((a2 yA0).trans a1.symm)
    have h2 : χB yB0 = yB' := Subtype.ext ((b2 yB0).trans b1.symm)
    have hfGm : Set.MapsTo fG {(yA', yB')}ᶜ {fG (yA', yB')}ᶜ := fun p hp h => hp (fGinj h)
    have hA' : Set.MapsTo χA {yA0}ᶜ {yA'}ᶜ := hχA
    refine (cross_obs_heq ℤ lZ yA0 yB0 yA' yB' (fG (yA', yB')) χA χB hχA hχB fG
      (χP.comp (regProd hcP IA IB)) (fun a b => hχe a b) rfl (hχP.comp hmτ) hfGm _ _ _ _ _ _
      hrA hrB (hnP.symm.trans (by rw [hrA, hrB])) hnP rfl _ _ _ _ a4.symm b4.symm).trans ?_
    have e1 : crossN ℤ lZ yA' yB' (GA.regDim pa (IA.image (Resolution.incIdx c.e A sA)))
          (GA.regDim pb (IB.image (Resolution.incIdx c.e B sB))) _ rfl
          (intPart yA' hyA' (c.ω.isOrientation A sA _ xA.val yA' hfA' vA
            ((obsLineMap φA hφA hdA).hom wzA)))
          (intPart yB' hyB' (c.ω.isOrientation B sB _ xB.val yB' hfB' vB
            ((obsLineMap φB hφB hdB).hom wzB))) =
        HA.pointCrossBilinear ℤ lZ yA' yB' _ _
          (intPart yA' hyA' (c.ω.isOrientation A sA _ xA.val yA' hfA' vA
            ((obsLineMap φA hφA hdA).hom wzA)))
          (intPart yB' hyB' (c.ω.isOrientation B sB _ xB.val yB' hfB' vB
            ((obsLineMap φB hφB hdB).hom wzB))) := rfl
    refine (heq_of_eq (congrArg (HA.pointMap ℤ (yA', yB') (fG (yA', yB')) _ fG hfGm) e1)).trans ?_
    refine (hG hfGm).trans ?_
    have hcongr : ∀ (n m : ℕ) (h : n = m) (s : ℤ) (a : HA.pointH ℤ (fG (yA', yB')) n)
        (b : HA.pointH ℤ (fG (yA', yB')) m), HEq a b → HEq (s • b) (s • a) := by
      intro n m h s a b hab
      subst h
      rw [eq_of_heq hab]
    rw [eq_of_heq hW] at p4
    exact hcongr _ _ hrPP _ _ _ p4
  -- change of coefficients
  have hcR : HA.pointMap c.R (yA0, yB0) (regProd hcP IA IB (yA0, yB0)) (GA.regDim PP (productIndex IA IB))
        (regProd hcP IA IB) hmτ (crossN c.R uA.leibniz yA0 yB0 (GA.regDim AA IA)
          (GA.regDim BB IB) _ hnP cA cB) =
      ((paritySign ((GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) : ℤ) *
        cornerDim c.F.toFlowCategoryDiagram B sB) : ℤ) : c.R) • cP := by
    have h1 := chg_pointMap ℤ c.R (yA0, yB0) y0 _ (regProd hcP IA IB) hmτ _ _
      (chg_crossN c.R yA0 yB0 _ _ _ hnP lZ uA.leibniz a7 b7)
    rw [hE] at h1
    refine chg_unique ℤ c.R _ _ _ _ _ h1 ?_
    have h2 := chg_smul ℤ c.R _ _ _ _ p6
      (paritySign ((GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) : ℤ) *
        cornerDim c.F.toFlowCategoryDiagram B sB))
    rw [eq_intCast (algebraMap ℤ c.R)] at h2
    have e := int_smul_eq_zsmul
      (HA.pointH ℤ y0 (GA.regDim PP (productIndex IA IB))).isModule
      (paritySign ((GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) : ℤ) *
        cornerDim c.F.toFlowCategoryDiagram B sB)) (intPart y0 hy0 czP)
    exact Eq.mp (congrArg (fun z : HA.pointH ℤ y0 (GA.regDim PP (productIndex IA IB)) =>
      Chg ℤ c.R ({y0}ᶜ : Set ((PP).Regular (productIndex IA IB)))
        (GA.regDim PP (productIndex IA IB)) z
        (((paritySign ((GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) : ℤ) *
          cornerDim c.F.toFlowCategoryDiagram B sB) : ℤ) : c.R) • cP)) e) h2
  simp only [hcR, crossN_smul_left, smul_smul] at hcls
  have hsign : (HA.shiftSign c.R (chainShift AA * 0 +
          (GA.dimE (AA).lab Finset.univ : ℤ) * (c.subB.atlas B sB).baseStrata.dim ⟨sB, le_refl sB⟩) *
        (-1) ^ (GA.dimE (AA).lab (Finset.univ \ IA) * GA.dimE (BB).lab IB) *
        (-1) ^ (GA.dimE (AA).lab (Finset.univ \ IA) * GA.regDim BB IB)) *
      ((paritySign ((GA.dimE (pa).lab (IA.image (Resolution.incIdx c.e A sA)) : ℤ) *
        cornerDim c.F.toFlowCategoryDiagram B sB) : ℤ) : c.R) = 1 := by
    have key := sign_cancel c.R (GA.dimE (AA).lab Finset.univ) (GA.dimE (AA).lab IA)
      (GA.dimE (AA).lab (Finset.univ \ IA)) (GA.dimE (BB).lab IB) (GA.regDim BB IB)
      (cornerDim c.F.toFlowCategoryDiagram B sB) sA'.symm
      (eB.symm.trans (congrArg (· + (GA.dimE (BB).lab IB : ℤ)) (hdimF c B sB)))
    rw [mul_zero, zero_add, ← hdEA]
    exact Eq.trans (congrArg (fun z : ℤ =>
      HA.shiftSign c.R ((GA.dimE (AA).lab Finset.univ : ℤ) * z) *
        (-1) ^ (GA.dimE (AA).lab (Finset.univ \ IA) * GA.dimE (BB).lab IB) *
        (-1) ^ (GA.dimE (AA).lab (Finset.univ \ IA) * GA.regDim BB IB) *
      ((paritySign ((GA.dimE (AA).lab IA : ℤ) *
        cornerDim c.F.toFlowCategoryDiagram B sB) : ℤ) : c.R)) (hdimF c B sB)) key
  simp only [hsign, one_smul] at hcls
  -- the value of the product representative
  exact prod_tail AA BB PP c.R (c.data.units A sA) (c.data.units B sB) hPP Tx uP xA xB yA yB zA zB
    hzA hzB IA IB zcA zcB hzAc hzBc y0 pP hy0 hxM _ hn hNP bP
    (by simp only [hzcA, hzcB]; exact hbPe.symm) wP hwP vP0 hvP0 ζP hζP cP hcls pt (prodF c d sA sB)
    (prodHomeo c d sA sB) (prodM c d sA sB) hrP hdP0 (c.ω.O T (prodStratum c.F.X d sA sB))
    (c.ω.isOrientation T (prodStratum c.F.X d sA sB))
    (c.ω.orientationCompatible T (prodStratum c.F.X d sA sB))
    (c.ω.locallyOrientable T (prodStratum c.F.X d sA sB))
    (fun I => ⟨prodM c d sA sB I, (prodM c d sA sB I).continuous⟩) (fun _ _ => rfl) vP p7 k

end Main

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.Product

end

