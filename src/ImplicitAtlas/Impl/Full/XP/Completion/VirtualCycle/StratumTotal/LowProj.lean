import Mathlib
import ImplicitAtlas.Specs.Full.VA.StratumTotal
import ImplicitAtlas.Impl.Full.VA.StratumTotal.Geometry
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal.Presheaf

/-!
# The comparison with a closed stratum

Pardon, arXiv:1309.2370v6, Proposition 6.2.3 (the diagram with middle vertex
`C_vir(K, S_{≤ t}; A)`): the projection of the stratified complex to the strata `r ≤ t`
followed by (6.2.6) for `X_{≤ t}` is a cochain map.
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

theorem flagSumMap_flagShift {F G G' : HA.Diagram R (Finset κ)}
    (v : HA.DiagramHom G G') (k : ℤ)
    (f : ∀ (a b : Finset κ) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (f' : ∀ (a b : Finset κ) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G'.obj a b h).X m'))
    (hc : ∀ (a b : Finset κ) (h : a ≤ b) (m m' : ℤ) (e : m' = m + k) (x : (F.obj a b h).X m),
      (v.app a b h).f m' (f a b h m m' e x) = f' a b h m m' e x)
    (q q' : ℤ) (hq : q' = q + k) (x : HA.flagSum F q) :
    HA.flagSumMap v q' (flagShift F G k f q q' hq x) = flagShift F G' k f' q q' hq x := by
  have key : (HA.flagSumMap v q').comp (flagShift F G k f q q' hq) =
      flagShift F G' k f' q q' hq := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    rw [LinearMap.comp_apply, flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in, flagShift_in]
    exact congrArg (fun z => HA.flagSumIn G' p q' (HA.flagIn G' p (q'+(p:ℤ)) σ z))
      (hc _ _ _ _ _ _ y)
  exact LinearMap.congr_fun key x

end Flag

variable {X S : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder S] [Fintype S]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (SA : StratifiedAtlas X S ι d)
variable (hv : ClosedStratumValid SA) (R : Type) [CommRing R] (h : GA.UnitsAt SA.atlas.lab R)
variable (K : KSet X)

/-! ## Chain-level identities -/

theorem fixStratumBdy_incl {t s : S} (hts : t < s) (I J : Finset ι) :
    fixStratumBdy SA hv hts I J R K ≫
        boundaryChainIncl (closedAtlas SA hv s) R I J (closedK SA K s) =
      fixStratum SA hv I J R K hts.le := by
  unfold fixStratumBdy fixStratum boundaryChainIncl
  erw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawStratumBdy rawStratum rawBoundaryIncl
  rw [HA.pairMap_comp]
  rfl

theorem fixStratum_fixStratumBdy {r u t : S} (hru : r ≤ u) (hut : u < t) (hrt : r < t)
    (I J : Finset ι) :
    fixStratum SA hv I J R K hru ≫ fixStratumBdy SA hv hut I J R K =
      fixStratumBdy SA hv hrt I J R K := by
  unfold fixStratum fixStratumBdy
  erw [fixedMap_comp]
  apply RelativePartial.fixedCongr
  unfold rawStratum rawStratumBdy
  rw [HA.pairMap_comp]
  rfl

/-- The boundary inclusion of a lower stratum on one chart interval, with the degree of the
cochain raised by `k`. -/
def lowComp {r t : S} (hrt : r < t) (k : ℤ) (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + (k+1))
    (I J : Finset ι) (m m' : ℤ) (e : m' = m + k) :
    ((partialRel (closedAtlas SA hv r) R I J).obj (closedK SA K r)).X m →ₗ[R]
      ((partialAbs (closedAtlas SA hv t) R I J).obj (closedK SA K t)).X m' :=
  HA.shiftSign R m •
    ((LinearMap.inl R (((boundaryK (closedAtlas SA hv t) R I J).obj (closedK SA K t)).X (m'+1))
        (((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA K t)).X m')).comp
      (regradeShift (fun i => ((fixStratumBdy SA hv hrt I J R K).f i).hom)
        (SA.baseStrata.dim r + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
        (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega)))

theorem lowComp_d {t s : S} (hts : t < s) (hd : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (hd0 : SA.baseStrata.dim s = SA.baseStrata.dim t + (0+1))
    (I J : Finset ι) (m m' m1 m1' : ℤ) (e : m' = m + 0) (e1 : m1' = m1 + 0)
    (e2 : m1' = m + (0+1)) (hm : m1 = m + 1)
    (x : ((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA K t)).X m) :
    ((partialAbs (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d m' m1'
        (lowComp SA hv R K hts 0 hd0 I J m m' e x) =
      lowComp SA hv R K hts 0 hd0 I J m1 m1' e1
          (((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA K t)).d m m1 x) +
        HA.shiftSign R m •
          ((partialIncl (closedAtlas SA hv s) R I J).app (closedK SA K s)).f m1'
            (pushComp SA hv R K hts.le 1 hd I J m m1' (by omega) x) := by
  have em : m' = m := by omega
  have em1 : m1 = m + 1 := hm
  have em1' : m1' = m + 1 := by omega
  subst em
  subst em1
  subst em1'
  set z := regradeShift (fun i => ((fixStratumBdy SA hv hts I J R K).f i).hom)
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m' (m'+1) (by omega) x with hz
  set z' := regradeShift (fun i => ((fixStratumBdy SA hv hts I J R K).f i).hom)
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) (m'+1) (m'+1+1) (by omega)
    (((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA K t)).d m' (m'+1) x) with hz'
  have hbd : ((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d (m'+1) (m'+1+1)
      z = z' := by
    refine regradeShift_d _ (fun i j y => ConcreteCategory.congr_hom
      ((fixStratumBdy SA hv hts I J R K).comm i j) y) _ _ _ _ _ _ _ _ rfl x
  have hincl : ((boundaryArrow (closedAtlas SA hv s) R I J).app (closedK SA K s)).f (m'+1) z =
      regradeShift (fun i => ((fixStratum SA hv I J R K hts.le).f i).hom)
        (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
        (SA.baseStrata.dim s + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m' (m'+1) (by omega) x := by
    refine Eq.trans (regradeShift_natural _ (fun i => ((fixStratum SA hv I J R K hts.le).f i).hom)
        (𝟙 _) (boundaryChainIncl (closedAtlas SA hv s) R I J (closedK SA K s))
        (fun i y => ?_) _ _ _ _ _ x) ?_
    · exact ConcreteCategory.congr_hom
        (congrArg (fun φ => φ.f i) (fixStratumBdy_incl SA hv R K hts I J)) y
    · rw [CategoryTheory.Functor.map_id]
      rfl
  have h1 : lowComp SA hv R K hts 0 hd0 I J m' m' e x =
      HA.shiftSign R m' • ((z, 0) :
        ↥(((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1)) ×
        ↥(((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X m')) := rfl
  have h2 : lowComp SA hv R K hts 0 hd0 I J (m'+1) (m'+1) e1
        (((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA K t)).d m' (m'+1) x) =
      HA.shiftSign R (m'+1) • ((z', 0) :
        ↥(((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1+1)) ×
        ↥(((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1))) := rfl
  have h3 : ((partialIncl (closedAtlas SA hv s) R I J).app (closedK SA K s)).f (m'+1)
        (pushComp SA hv R K hts.le 1 hd I J m' (m'+1) (by omega) x) =
      ((0, ((boundaryArrow (closedAtlas SA hv s) R I J).app (closedK SA K s)).f (m'+1) z) :
        ↥(((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1+1)) ×
        ↥(((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1))) := by
    rw [hincl]
    exact partialIncl_apply (closedAtlas SA hv s) R I J (closedK SA K s) (m'+1) _
  have hr0 : ((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d m' (m'+1) 0 = 0 :=
    map_zero _
  have h4 := partialAbs_d (closedAtlas SA hv s) R I J (closedK SA K s) m' z 0
  rw [hbd, hr0, add_zero] at h4
  rw [h1, h2, h3, HA.shiftSign_succ]
  refine (map_smul (((partialAbs (closedAtlas SA hv s) R I J).obj (closedK SA K s)).d
    m' (m'+1)).hom _ _).trans ?_
  refine (congrArg (HA.shiftSign R m' • ·) h4).trans ?_
  change HA.shiftSign R m' • ((-z',
        ((boundaryArrow (closedAtlas SA hv s) R I J).app (closedK SA K s)).f (m'+1) z) :
        ↥(((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1+1)) ×
        ↥(((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1))) =
    (-HA.shiftSign R m') • ((z', 0) :
        ↥(((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1+1)) ×
        ↥(((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1))) +
    HA.shiftSign R m' • ((0,
        ((boundaryArrow (closedAtlas SA hv s) R I J).app (closedK SA K s)).f (m'+1) z) :
        ↥(((boundaryK (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1+1)) ×
        ↥(((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1)))
  rw [neg_smul, ← smul_neg, ← smul_add]
  refine congrArg _ (Prod.ext ?_ ?_)
  · exact (add_zero _).symm
  · show _ = -(0 : ↥(((partialRel (closedAtlas SA hv s) R I J).obj (closedK SA K s)).X (m'+1))) + _
    rw [neg_zero, zero_add]

theorem relTransfer_lowComp {r t : S} (hrt : r < t) (k : ℤ)
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + (k+1))
    {I J I' J' : Finset ι} (a : I ⊆ I') (b : I' ⊆ J') (c : J' ⊆ J) (m m' : ℤ) (e : m' = m + k)
    (x : ((partialRel (closedAtlas SA hv r) R I J).obj (closedK SA K r)).X m) :
    ((absTransfer (closedAtlas SA hv t) R I J a b c).app (closedK SA K t)).f m'
        (lowComp SA hv R K hrt k hd I J m m' e x) =
      lowComp SA hv R K hrt k hd I' J' m m' e
        (((relTransfer (closedAtlas SA hv r) R I J a b c).app (closedK SA K r)).f m x) := by
  set z := regradeShift (fun i => ((fixStratumBdy SA hv hrt I J R K).f i).hom)
    (SA.baseStrata.dim r + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega) x with hz
  set z' := regradeShift (fun i => ((fixStratumBdy SA hv hrt I' J' R K).f i).hom)
    (SA.baseStrata.dim r + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
    (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m'+1) (by omega)
    (((relTransfer (closedAtlas SA hv r) R I J a b c).app (closedK SA K r)).f m x) with hz'
  have hb : ((boundaryTransfer (closedAtlas SA hv t) R I J a b c).app (closedK SA K t)).f (m'+1)
      z = z' := by
    refine regradeShift_natural _ _ (twistedTransfer (closedAtlas SA hv r) R I J a b c
      (closedK SA K r)) (boundaryChainTransfer (closedAtlas SA hv t) R I J a b c (closedK SA K t))
      (fun i y => ?_) _ _ _ _ _ x
    have e' : fixStratumBdy SA hv hrt I J R K ≫
          boundaryChainTransfer (closedAtlas SA hv t) R I J a b c (closedK SA K t) =
        twistedTransfer (closedAtlas SA hv r) R I J a b c (closedK SA K r) ≫
          fixStratumBdy SA hv hrt I' J' R K := by
      unfold fixStratumBdy twistedTransfer boundaryChainTransfer
      erw [fixedMap_comp, fixedMap_comp]
      apply RelativePartial.fixedCongr
      unfold rawStratumBdy rawTransfer boundaryRawTransfer
      rw [HA.pairMap_comp, HA.pairMap_comp]
      rfl
    exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) e') y
  have h1 : lowComp SA hv R K hrt k hd I J m m' e x =
      HA.shiftSign R m • ((z, 0) :
        ↥(((boundaryK (closedAtlas SA hv t) R I J).obj (closedK SA K t)).X (m'+1)) ×
        ↥(((partialRel (closedAtlas SA hv t) R I J).obj (closedK SA K t)).X m')) := rfl
  have h2 : lowComp SA hv R K hrt k hd I' J' m m' e
        (((relTransfer (closedAtlas SA hv r) R I J a b c).app (closedK SA K r)).f m x) =
      HA.shiftSign R m • ((z', 0) :
        ↥(((boundaryK (closedAtlas SA hv t) R I' J').obj (closedK SA K t)).X (m'+1)) ×
        ↥(((partialRel (closedAtlas SA hv t) R I' J').obj (closedK SA K t)).X m')) := rfl
  rw [h1, h2]
  refine (map_smul (((absTransfer (closedAtlas SA hv t) R I J a b c).app (closedK SA K t)).f
    m').hom _ _).trans (congrArg (HA.shiftSign R m • ·) ?_)
  refine (absTransfer_apply (closedAtlas SA hv t) R I J a b c (closedK SA K t) m' z 0).trans
    (Prod.ext hb ?_)
  exact map_zero (((relTransfer (closedAtlas SA hv t) R I J a b c).app (closedK SA K t)).f m').hom

/-! ## The operators on flags -/

theorem lowBdyOp_eq {t s : S} (hts : t < s) (hd : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (hd0 : SA.baseStrata.dim s = SA.baseStrata.dim t + (0+1)) (q : ℤ)
    (x : HA.flagSum (stratumDiagram SA hv R h K t) q) :
    lowBdyOp SA hv R h K hts hd q x =
      flagShift _ (absDiagram (closedAtlas SA hv s) R h (closedK SA K s)) 0
        (fun I J _ m m' e => lowComp SA hv R K hts 0 hd0 I J m m' e) q q (by omega) x := rfl

/-- The codimension two version of `lowBdyOp`, raising the degree by one. -/
def lowBdyOp2 {r t : S} (hrt : r < t) (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + (1+1))
    (q q' : ℤ) (hq : q' = q + 1) : HA.flagSum (stratumDiagram SA hv R h K r) q →ₗ[R]
      HA.flagSum (absDiagram (closedAtlas SA hv t) R h (closedK SA K t)) q' :=
  flagShift _ _ 1 (fun I J _ m m' e => lowComp SA hv R K hrt 1 hd I J m m' e) q q' hq

theorem lowBdyOp_d {t s : S} (hts : t < s) (hd : SA.baseStrata.dim s = SA.baseStrata.dim t + 1)
    (q : ℤ) (x : HA.flagSum (stratumDiagram SA hv R h K t) q) :
    HA.flagD (absDiagram (closedAtlas SA hv s) R h (closedK SA K s)) q
        (lowBdyOp SA hv R h K hts hd q x) =
      lowBdyOp SA hv R h K hts hd (q+1) (HA.flagD (stratumDiagram SA hv R h K t) q x) +
        HA.shiftSign R q •
          HA.flagSumMap (inclDiagramHom (closedAtlas SA hv s) R h (closedK SA K s)) (q+1)
            (pushOp SA hv R h K hts.le 1 hd q (q+1) rfl x) := by
  have hd0 : SA.baseStrata.dim s = SA.baseStrata.dim t + (0+1) := by omega
  have e : HA.flagSumMap (inclDiagramHom (closedAtlas SA hv s) R h (closedK SA K s)) (q+1)
        (pushOp SA hv R h K hts.le 1 hd q (q+1) rfl x) =
      flagShift (stratumDiagram SA hv R h K t)
        (absDiagram (closedAtlas SA hv s) R h (closedK SA K s)) (0+1)
        (fun I J _ m m' e =>
          (((partialIncl (closedAtlas SA hv s) R I J).app (closedK SA K s)).f m').hom.comp
            (pushComp SA hv R K hts.le 1 hd I J m m' (by omega))) q (q+1) (by omega) x := by
    refine flagSumMap_flagShift _ 1 _ _ (fun a b _ m m' e y => rfl) q (q+1) rfl x
  rw [e, lowBdyOp_eq SA hv R h K hts hd hd0, lowBdyOp_eq SA hv R h K hts hd hd0]
  refine flagShift_flagD_homotopy 0 _ _ (fun I J _ m m' m1 m1' e e1 e2 hm y =>
      lowComp_d SA hv R K hts hd hd0 I J m m' m1 m1' e e1 e2 hm y)
    (fun a b c e' hab hce l r m m' em y => ?_) q q (q+1) (q+1) (by omega) rfl rfl x
  change transitionWeight SA.atlas.lab R h b e' •
      ((absTransfer (closedAtlas SA hv s) R a b l hce r).app (closedK SA K s)).f m'
        (lowComp SA hv R K hts 0 hd0 a b m m' em y) =
    lowComp SA hv R K hts 0 hd0 c e' m m' em
      (transitionWeight SA.atlas.lab R h b e' •
        ((relTransfer (closedAtlas SA hv t) R a b l hce r).app (closedK SA K t)).f m y)
  rw [map_smul, relTransfer_lowComp]

theorem lowBdyOp_pushOp {r u t : S} (hru : r ≤ u) (hut : u < t) (hrt : r < t)
    (h1 : SA.baseStrata.dim u = SA.baseStrata.dim r + 1)
    (h2 : SA.baseStrata.dim t = SA.baseStrata.dim u + 1)
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + (1+1)) (q : ℤ)
    (x : HA.flagSum (stratumDiagram SA hv R h K r) q) :
    lowBdyOp SA hv R h K hut h2 (q+1) (pushOp SA hv R h K hru 1 h1 q (q+1) rfl x) =
      - lowBdyOp2 SA hv R h K hrt hd q (q+1) rfl x := by
  have h20 : SA.baseStrata.dim t = SA.baseStrata.dim u + (0+1) := by omega
  rw [lowBdyOp_eq SA hv R h K hut h2 h20]
  refine Eq.trans (flagShift_comp 1 0 1 _ _
    (fun a b _ m m' e => - lowComp SA hv R K hrt 1 hd a b m m' e)
    (by omega) ?_ q (q+1) (q+1) rfl (by omega) rfl x) ?_
  · intro a b _ m m' m'' e e' e'' y
    have em : m'' = m' := by omega
    subst em
    subst e
    set z := regradeShift (fun i => ((fixStratumBdy SA hv hut a b R K).f i).hom)
      (SA.baseStrata.dim u + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
      (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) (m+1) (m+1+1) (by omega)
      (pushComp SA hv R K hru 1 h1 a b m (m+1) rfl y) with hz
    set z' := regradeShift (fun i => ((fixStratumBdy SA hv hrt a b R K).f i).hom)
      (SA.baseStrata.dim r + (GA.dimE SA.atlas.lab Finset.univ : ℤ))
      (SA.baseStrata.dim t + (GA.dimE SA.atlas.lab Finset.univ : ℤ)) m (m+1+1) (by omega) y with hz'
    have hzz : z = z' := by
      refine regradeShift_comp _ _ _ (fun i w => ?_) _ _ _ _ _ _ _ _ _ y
      exact ConcreteCategory.congr_hom
        (congrArg (fun φ => φ.f i) (fixStratum_fixStratumBdy SA hv R K hru hut hrt a b)) w
    have g1 : lowComp SA hv R K hut 0 h20 a b (m+1) (m+1) e'
          (pushComp SA hv R K hru 1 h1 a b m (m+1) rfl y) =
        HA.shiftSign R (m+1) • ((z, 0) :
          ↥(((boundaryK (closedAtlas SA hv t) R a b).obj (closedK SA K t)).X (m+1+1)) ×
          ↥(((partialRel (closedAtlas SA hv t) R a b).obj (closedK SA K t)).X (m+1))) := rfl
    have g2 : lowComp SA hv R K hrt 1 hd a b m (m+1) e'' y =
        HA.shiftSign R m • ((z', 0) :
          ↥(((boundaryK (closedAtlas SA hv t) R a b).obj (closedK SA K t)).X (m+1+1)) ×
          ↥(((partialRel (closedAtlas SA hv t) R a b).obj (closedK SA K t)).X (m+1))) := rfl
    refine g1.trans ?_
    refine Eq.trans ?_ (congrArg Neg.neg g2).symm
    rw [hzz, HA.shiftSign_succ]
    exact neg_smul _ _
  · exact flagShift_neg 1 _ _ (fun a b _ m m' e y => rfl) q (q+1) rfl x

/-! ## The cochain map to `X_{≤ t}` -/

variable (t : S) (lam : (SA.orientData.line t).carrier ≃ₗ[ℤ] ℤ)

/-- The projection to the strata `r ≤ t` followed by (6.2.6) for `X_{≤ t}`, after trivializing
`o_t`. -/
def gMap (q : ℤ) : StratumTerm SA hv R h K q →ₗ[R]
    HA.flagSum (absDiagram (closedAtlas SA hv t) R h (closedK SA K t)) q :=
  (contractLine R lam).comp (lowProj SA hv R h K t q)

theorem contractLine_tmul {M : Type} [AddCommGroup M] [Module R M] {L : Type} [AddCommGroup L]
    (lam' : L ≃ₗ[ℤ] ℤ) (m : M) (l : L) :
    contractLine R lam' (m ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] l)) = ((lam' l : ℤ) : R) • m := by
  refine (liftLine_tmul _ _ _ _).trans ?_
  rw [one_smul]
  rfl

theorem gMap_self (q : ℤ) (γ : HA.flagSum (stratumDiagram SA hv R h K t) q)
    (v : (SA.orientData.line t).carrier) :
    gMap SA hv R h K t lam q (stratumIn SA hv R h K t q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))) =
      ((lam v : ℤ) : R) •
        HA.flagSumMap (inclDiagramHom (closedAtlas SA hv t) R h (closedK SA K t)) q γ := by
  refine (congrArg (contractLine R lam) (lowProj_in SA hv R h K t q
    (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))).trans ?_
  exact contractLine_tmul R lam _ _

theorem lowProj_in_of_ne (r : S) (hr : r ≠ t) (q : ℤ) (z : stratumSummand SA hv R h K r q) :
    lowProj SA hv R h K t q (stratumIn SA hv R h K r q z) =
      if h' : r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1 then
        TensorProduct.map
          (lowBdyOp SA hv R h K (lt_of_le_of_ne h'.1 (by rintro rfl; omega)) h'.2 q)
          (coboundaryR SA R h'.1 h'.2) z
      else 0 := by
  rw [lowProj, LinearMap.add_apply, LinearMap.comp_apply, DirectSum.component.of, dif_neg hr,
    map_zero, zero_add, LinearMap.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single r]
  · split_ifs with h'
    · rw [LinearMap.comp_apply, DirectSum.component.of, dif_pos rfl]
    · rfl
  · intro u _ hu
    split_ifs with h'
    · rw [LinearMap.comp_apply, DirectSum.component.of, dif_neg (Ne.symm hu), map_zero]
    · rfl
  · intro hr'
    exact absurd (Finset.mem_univ r) hr'

theorem gMap_cover (r : S) (hrt : r ≤ t) (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + 1)
    (hlt : r < t) (q : ℤ) (γ : HA.flagSum (stratumDiagram SA hv R h K r) q)
    (v : (SA.orientData.line r).carrier) :
    gMap SA hv R h K t lam q (stratumIn SA hv R h K r q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))) =
      ((lam (SA.orientData.coboundary hrt hd v) : ℤ) : R) •
        lowBdyOp SA hv R h K hlt hd q γ := by
  refine (congrArg (contractLine R lam) ((lowProj_in_of_ne SA hv R h K t lam r hlt.ne q
    (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))).trans (dif_pos ⟨hrt, hd⟩))).trans ?_
  exact contractLine_tmul R lam _ _

theorem gMap_other (r : S) (hr : r ≠ t)
    (h' : ¬ (r ≤ t ∧ SA.baseStrata.dim t = SA.baseStrata.dim r + 1)) (q : ℤ)
    (z : stratumSummand SA hv R h K r q) :
    gMap SA hv R h K t lam q (stratumIn SA hv R h K r q z) = 0 := by
  refine (congrArg (contractLine R lam) ((lowProj_in_of_ne SA hv R h K t lam r hr q z).trans
    (dif_neg h'))).trans (map_zero _)

/-- `g (d x)` on one generator of the summand of `r`. -/
theorem gMap_stratumD (q : ℤ) (r : S) (γ : HA.flagSum (stratumDiagram SA hv R h K r) q)
    (v : (SA.orientData.line r).carrier) :
    gMap SA hv R h K t lam (q+1) (stratumD SA hv R h K q
        (stratumIn SA hv R h K r q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) =
      gMap SA hv R h K t lam (q+1) (stratumIn SA hv R h K r (q+1)
          (HA.flagD (stratumDiagram SA hv R h K r) q γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v))) +
        HA.shiftSign R q • ∑ u : S,
          if h' : r ≤ u ∧ SA.baseStrata.dim u = SA.baseStrata.dim r + 1 then
            gMap SA hv R h K t lam (q+1) (stratumIn SA hv R h K u (q+1)
              (pushOp SA hv R h K h'.1 1 h'.2 q (q+1) rfl γ ⊗ₜ[R]
                ((1 : R) ⊗ₜ[ℤ] SA.orientData.coboundary h'.1 h'.2 v)))
          else 0 := by
  rw [stratumD_tmul, map_add, map_smul, map_sum]
  refine congrArg₂ (· + ·) rfl (congrArg (HA.shiftSign R q • ·) ?_)
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with h'
  · rfl
  · rw [map_zero]

theorem gMap_d_self (q : ℤ) (γ : HA.flagSum (stratumDiagram SA hv R h K t) q)
    (v : (SA.orientData.line t).carrier) :
    HA.flagD (absDiagram (closedAtlas SA hv t) R h (closedK SA K t)) q
        (gMap SA hv R h K t lam q
          (stratumIn SA hv R h K t q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) =
      gMap SA hv R h K t lam (q+1) (stratumD SA hv R h K q
        (stratumIn SA hv R h K t q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) := by
  rw [gMap_stratumD, gMap_self, gMap_self, map_smul, flagSumMap_flagD, Finset.sum_eq_zero,
    smul_zero, add_zero]
  intro u _
  split_ifs with h'
  · refine gMap_other SA hv R h K t lam u ?_ ?_ _ _
    · rintro rfl
      omega
    · rintro ⟨-, c⟩
      omega
  · rfl

theorem gMap_d_cover (q : ℤ) (r : S) (hrt : r ≤ t)
    (hd : SA.baseStrata.dim t = SA.baseStrata.dim r + 1) (hlt : r < t)
    (γ : HA.flagSum (stratumDiagram SA hv R h K r) q) (v : (SA.orientData.line r).carrier) :
    HA.flagD (absDiagram (closedAtlas SA hv t) R h (closedK SA K t)) q
        (gMap SA hv R h K t lam q
          (stratumIn SA hv R h K r q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) =
      gMap SA hv R h K t lam (q+1) (stratumD SA hv R h K q
        (stratumIn SA hv R h K r q (γ ⊗ₜ[R] ((1 : R) ⊗ₜ[ℤ] v)))) := by
  rw [gMap_stratumD, gMap_cover SA hv R h K t lam r hrt hd hlt,
    gMap_cover SA hv R h K t lam r hrt hd hlt, map_smul, lowBdyOp_d, smul_add,
    smul_comm _ (HA.shiftSign R q), Finset.sum_eq_single t]
  · rw [dif_pos ⟨hrt, hd⟩, gMap_self]
  · intro u _ hu
    split_ifs with h'
    · refine gMap_other SA hv R h K t lam u hu ?_ _ _
      rintro ⟨-, c⟩
      omega
    · rfl
  · intro ht
    exact absurd (Finset.mem_univ t) ht

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.StratumTotal
end
