import ImplicitAtlas.Impl.Full.FA.ResolutionPullback.TransportSheaf.Lines

/-!
# The sheaf condition of a pulled back identification

A relative cycle on the regular locus is pushed forward along a homeomorphism of regular loci
preserving the boundaries; this gives `SheafIdentification` for `pullbackIdentification`.
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.GA.UniversalIdent (heq_eqToHom pointMap_congr heq_pointMap heq_f
  isClassOf_congr cycle_cast_core)

noncomputable section

namespace ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

theorem chain_comm {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) (i j : ℕ) (x : P.X i) :
    Q.d i j (φ.f i x) = φ.f j (P.d i j x) :=
  congrArg (fun m : P.X i ⟶ Q.X j => m x) (φ.comm i j)

theorem pairMap_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    {f g : C(X, Y)} (h : f = g) (hf : Set.MapsTo f A B) (hg : Set.MapsTo g A B) :
    HA.pairMap R A B f hf = HA.pairMap R A B g hg := by
  subst h
  rfl

theorem isClassOf_push {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (φ : P ⟶ Q) {n m : ℕ}
    (h : n = m) {b : P.X n} {b' : Q.X m} (hb : HEq (φ.f n b) b') {v : P.homology n}
    {v' : Q.homology m} (hv : HEq ((HomologicalComplex.homologyMap φ n).hom v) v')
    (hc : GA.IsClassOf P n b v) : GA.IsClassOf Q m b' v' := by
  subst h
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hv
  exact GA.Impl.BoundaryExact.isClassOf_map φ hc

theorem pushed_heq {P Q P' Q' : ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) (g : Q ⟶ Q')
    (f' : P ⟶ P') (g' : P' ⟶ Q') (sq : f ≫ g = f' ≫ g') {n m : ℕ} (h : n = m) (b : P.X n)
    (b1 : P'.X m) (hb1 : HEq (f'.f n b) b1) : HEq (g.f n (f.f n b)) (g'.f m b1) := by
  subst h
  obtain rfl := eq_of_heq hb1
  exact heq_of_eq (congrArg (fun φ : P ⟶ Q' => φ.f n b) sq)

theorem pointMap_self {X : Type} [TopologicalSpace X] (x : X) (n : ℕ) (f : C(X, X))
    (hf : f = ContinuousMap.id X) (h : Set.MapsTo f {x}ᶜ {x}ᶜ) (a : HA.pointH R x n) :
    HA.pointMap R x x n f h a = a := by
  subst hf
  unfold HA.pointMap
  rw [HA.pairMap_id, HomologicalComplex.homologyMap_id]
  rfl

theorem pointMap_inv_heq {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (e : Y ≃ₜ Z)
    (y : Y) (z : Z) (h : e y = z) (h' : e.symm z = y) (n m : ℕ) (hnm : n = m)
    (a : HA.pointH R y n) (b : HA.pointH R z m)
    (hb : HEq b (HA.pointMap R y z n ⟨e, e.continuous⟩ (mapsTo_homeo e y z h) a)) :
    HEq a (HA.pointMap R z y m ⟨e.symm, e.symm.continuous⟩ (mapsTo_homeo e.symm z y h') b) := by
  subst hnm h
  rw [eq_of_heq hb, ← HA.Impl.LocalCross.pointMap_comp]
  exact heq_of_eq (pointMap_self (R := R) y n _
    (ContinuousMap.ext fun u => e.symm_apply_apply u) _ a).symm

/-! ### Pushing relative cycles forward -/

section Push

variable {ι ι' : Type} [DecidableEq ι] [DecidableEq ι'] {X X' : Type} [TopologicalSpace X]
  [CompactSpace X] [T2Space X] [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {d d' : ℤ}
  {A : GA.Atlas X ι d} {A' : GA.Atlas X' ι' d'} {I : Finset ι} {I' : Finset ι'}

/-- The map of boundary subsets induced by a homeomorphism of regular loci. -/
def bdMap (χ : A.Regular I ≃ₜ A'.Regular I')
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I') :
    C(↥(GA.bdSet A I), ↥(GA.bdSet A' I')) :=
  ⟨fun y => ⟨χ y.1, (hbd y.1).1 y.2⟩, (χ.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem mapsTo_bdMap (χ : A.Regular I ≃ₜ A'.Regular I')
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1) :
    Set.MapsTo (bdMap χ hbd) (GA.reliefBdSet A I K)ᶜ (GA.reliefBdSet A' I' K')ᶜ :=
  fun y hy h => hy ((hK y.1).2 h)

theorem mapsTo_regMap (χ : A.Regular I ≃ₜ A'.Regular I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1) :
    Set.MapsTo (⟨χ, χ.continuous⟩ : C(A.Regular I, A'.Regular I')) K.1ᶜ K'.1ᶜ :=
  fun y hy h => hy ((hK y).2 h)

theorem push_cycle (χ : A.Regular I ≃ₜ A'.Regular I')
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I')
    (hn : GA.regDim A I = GA.regDim A' I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1)
    (c : GA.ReliefCycle A I R K) :
    ∃ cc : GA.ReliefCycle A' I' R K',
      HEq ((HA.pairMap R (GA.reliefBdSet A I K)ᶜ (GA.reliefBdSet A' I' K')ᶜ (bdMap χ hbd)
          (mapsTo_bdMap χ hbd K K' hK)).f (GA.regDim A I - 1) c.bdChain) cc.bdChain ∧
        HEq ((HA.pairMap R K.1ᶜ K'.1ᶜ (⟨χ, χ.continuous⟩ : C(A.Regular I, A'.Regular I'))
          (mapsTo_regMap χ K K' hK)).f (GA.regDim A I) c.chain) cc.chain := by
  let fP := HA.pairMap R (GA.reliefBdSet A I K)ᶜ (GA.reliefBdSet A' I' K')ᶜ (bdMap χ hbd)
    (mapsTo_bdMap χ hbd K K' hK)
  let fQ := HA.pairMap R K.1ᶜ K'.1ᶜ (⟨χ, χ.continuous⟩ : C(A.Regular I, A'.Regular I'))
    (mapsTo_regMap χ K K' hK)
  let iP := HA.pairMap R (GA.reliefBdSet A I K)ᶜ K.1ᶜ (GA.bdSetIncl A I) (fun _ hy => hy)
  let iP' := HA.pairMap R (GA.reliefBdSet A' I' K')ᶜ K'.1ᶜ (GA.bdSetIncl A' I') (fun _ hy => hy)
  have sq : fP ≫ iP' = iP ≫ fQ := by
    simp only [fP, fQ, iP, iP']
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact pairMap_eq (R := R) _ _ (ContinuousMap.ext fun _ => rfl) _ _
  have h1 : (HA.singularPair R (GA.reliefBdSet A' I' K')ᶜ).d (GA.regDim A I - 1)
      ((ComplexShape.down ℕ).next (GA.regDim A I - 1))
      (fP.f (GA.regDim A I - 1) c.bdChain) = 0 := by
    rw [chain_comm fP, c.bd_closed, map_zero]
  have h2 : (HA.singularPair R K'.1ᶜ).d (GA.regDim A I) (GA.regDim A I - 1)
        (fQ.f (GA.regDim A I) c.chain) =
      -(iP'.f (GA.regDim A I - 1) (fP.f (GA.regDim A I - 1) c.bdChain)) := by
    rw [chain_comm fQ, c.boundary_eq, map_neg]
    exact congrArg Neg.neg
      (congrArg (fun m => m.f (GA.regDim A I - 1) c.bdChain) sq).symm
  have mk : ∀ (n : ℕ) (b : (HA.singularPair R (GA.reliefBdSet A' I' K')ᶜ).X (n - 1))
      (q : (HA.singularPair R K'.1ᶜ).X n),
      (HA.singularPair R (GA.reliefBdSet A' I' K')ᶜ).d (n - 1)
        ((ComplexShape.down ℕ).next (n - 1)) b = 0 →
      (HA.singularPair R K'.1ᶜ).d n (n - 1) q = -(iP'.f (n - 1) b) →
      n = GA.regDim A' I' →
      ∃ (b' : (HA.singularPair R (GA.reliefBdSet A' I' K')ᶜ).X (GA.regDim A' I' - 1))
        (q' : (HA.singularPair R K'.1ᶜ).X (GA.regDim A' I')),
        HEq b b' ∧ HEq q q' ∧
        (HA.singularPair R (GA.reliefBdSet A' I' K')ᶜ).d (GA.regDim A' I' - 1)
          ((ComplexShape.down ℕ).next (GA.regDim A' I' - 1)) b' = 0 ∧
        (HA.singularPair R K'.1ᶜ).d (GA.regDim A' I') (GA.regDim A' I' - 1) q' =
          -(iP'.f (GA.regDim A' I' - 1) b') := by
    intro n b q hb hq hnn
    subst hnn
    exact ⟨b, q, HEq.rfl, HEq.rfl, hb, hq⟩
  obtain ⟨b', q', hb, hq, k1, k2⟩ := mk _ _ _ h1 h2 hn
  exact ⟨{ bdChain := b', chain := q', bd_closed := k1, boundary_eq := k2 }, hb, hq⟩

theorem push_pointBd (χ : A.Regular I ≃ₜ A'.Regular I')
    (β : GA.BoundaryRegular A I ≃ₜ GA.BoundaryRegular A' I') (hβ : ∀ y, (β y).val = χ y.val)
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I')
    (hn : GA.regDim A I = GA.regDim A' I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1)
    (c : GA.ReliefCycle A I R K) (cc : GA.ReliefCycle A' I' R K')
    (hcb : HEq ((HA.pairMap R (GA.reliefBdSet A I K)ᶜ (GA.reliefBdSet A' I' K')ᶜ (bdMap χ hbd)
      (mapsTo_bdMap χ hbd K K' hK)).f (GA.regDim A I - 1) c.bdChain) cc.bdChain)
    (z : A.Regular I) (hb : z.val ∈ A.charts.bd I) (hz : z ∈ K.1) (z' : A'.Regular I')
    (hb' : z'.val ∈ A'.charts.bd I') (hz' : z' ∈ K'.1) (hz1 : β ⟨z, hb⟩ = ⟨z', hb'⟩) :
    HEq ((HA.pairMap R ({⟨z, hb⟩} : Set (GA.BoundaryRegular A I))ᶜ
        ({⟨z', hb'⟩} : Set (GA.BoundaryRegular A' I'))ᶜ
        (⟨β, β.continuous⟩ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' I'))
        (mapsTo_homeo β _ _ hz1)).f (GA.regDim A I - 1) (c.pointBdChain z hb hz))
      (cc.pointBdChain z' hb' hz') := by
  have h1 := GA.mapsTo_bd_singleton (K := K) z hb hz
  have h2 := mapsTo_homeo β (⟨z, hb⟩ : GA.BoundaryRegular A I) ⟨z', hb'⟩ hz1
  have h3 := mapsTo_bdMap χ hbd K K' hK
  have h4 := GA.mapsTo_bd_singleton (K := K') z' hb' hz'
  have e1 := HA.pairMap_comp R _ _ _ (GA.bdSetIdent A I)
    (⟨β, β.continuous⟩ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' I')) h1 h2
  have e2 := HA.pairMap_comp R _ _ _ (bdMap χ hbd) (GA.bdSetIdent A' I') h3 h4
  have e3 := pairMap_eq (R := R) (GA.reliefBdSet A I K)ᶜ
    ({⟨z', hb'⟩} : Set (GA.BoundaryRegular A' I'))ᶜ
    (f := (⟨β, β.continuous⟩ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' I')).comp
      (GA.bdSetIdent A I))
    (g := (GA.bdSetIdent A' I').comp (bdMap χ hbd))
    (ContinuousMap.ext fun y => Subtype.ext (hβ ⟨y.1, y.2⟩)) (fun _ hx => h2 (h1 hx))
    (fun _ hx => h4 (h3 hx))
  exact pushed_heq (R := R) _ _ _ _ (e1.trans (e3.trans e2.symm)) (congrArg (· - 1) hn)
    c.bdChain cc.bdChain hcb

theorem push_point (χ : A.Regular I ≃ₜ A'.Regular I') (hn : GA.regDim A I = GA.regDim A' I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1)
    (c : GA.ReliefCycle A I R K) (cc : GA.ReliefCycle A' I' R K')
    (hcc : HEq ((HA.pairMap R K.1ᶜ K'.1ᶜ (⟨χ, χ.continuous⟩ : C(A.Regular I, A'.Regular I'))
      (mapsTo_regMap χ K K' hK)).f (GA.regDim A I) c.chain) cc.chain)
    (z : A.Regular I) (hz : z ∈ K.1) (z' : A'.Regular I') (hz' : z' ∈ K'.1) (h : χ z = z') :
    HEq ((HA.pairMap R ({z}ᶜ : Set (A.Regular I)) ({z'}ᶜ : Set (A'.Regular I'))
        (⟨χ, χ.continuous⟩ : C(A.Regular I, A'.Regular I')) (mapsTo_homeo χ _ _ h)).f
        (GA.regDim A I) (c.pointChain z hz))
      (cc.pointChain z' hz') := by
  have sq3 : HA.pairMap R K.1ᶜ ({z}ᶜ : Set (A.Regular I)) (ContinuousMap.id _)
        (GA.mapsTo_compl_singleton z hz) ≫
      HA.pairMap R ({z}ᶜ : Set (A.Regular I)) ({z'}ᶜ : Set (A'.Regular I'))
        (⟨χ, χ.continuous⟩ : C(A.Regular I, A'.Regular I')) (mapsTo_homeo χ _ _ h) =
      HA.pairMap R K.1ᶜ K'.1ᶜ (⟨χ, χ.continuous⟩ : C(A.Regular I, A'.Regular I'))
          (mapsTo_regMap χ K K' hK) ≫
        HA.pairMap R K'.1ᶜ ({z'}ᶜ : Set (A'.Regular I')) (ContinuousMap.id _)
          (GA.mapsTo_compl_singleton z' hz') := by
    rw [HA.pairMap_comp, HA.pairMap_comp]
    exact pairMap_eq (R := R) _ _ (ContinuousMap.ext fun _ => rfl) _ _
  exact pushed_heq (R := R) _ _ _ _ sq3 hn c.chain cc.chain hcc

theorem relief_push (χ : A.Regular I ≃ₜ A'.Regular I')
    (β : GA.BoundaryRegular A I ≃ₜ GA.BoundaryRegular A' I') (hβ : ∀ y, (β y).val = χ y.val)
    (hbd : ∀ y : A.Regular I, y.val ∈ A.charts.bd I ↔ (χ y).val ∈ A'.charts.bd I')
    (hn : GA.regDim A I = GA.regDim A' I')
    (K : KSet (A.Regular I)) (K' : KSet (A'.Regular I')) (hK : ∀ y, y ∈ K.1 ↔ χ y ∈ K'.1)
    (c : GA.ReliefCycle A I R K) :
    ∃ c' : GA.ReliefCycle A' I' R K', ∀ (z : A.Regular I) (hz : z ∈ K.1) (z' : A'.Regular I')
      (h : χ z = z') (hz' : z' ∈ K'.1) (v : GA.chartLine A I z R) (v' : GA.chartLine A' I' z' R),
      (∀ (hb : z.val ∈ A.charts.bd I) (hb' : z'.val ∈ A'.charts.bd I'),
        HEq ((eqToHom (GA.chartLine_of_bd A' I' z' hb' R)).hom v')
          (HA.pointMap R (⟨z, hb⟩ : GA.BoundaryRegular A I)
            (⟨z', hb'⟩ : GA.BoundaryRegular A' I') (GA.regDim A I - 1) ⟨β, β.continuous⟩
            (mapsTo_homeo β _ _ (Subtype.ext ((hβ ⟨z, hb⟩).trans h)))
            ((eqToHom (GA.chartLine_of_bd A I z hb R)).hom v))) →
      (∀ (hb : z.val ∉ A.charts.bd I) (hb' : z'.val ∉ A'.charts.bd I'),
        HEq ((eqToHom (GA.chartLine_of_not_bd A' I' z' hb' R)).hom v')
          (HA.pointMap R z z' (GA.regDim A I) ⟨χ, χ.continuous⟩ (mapsTo_homeo χ _ _ h)
            ((eqToHom (GA.chartLine_of_not_bd A I z hb R)).hom v))) →
      c.Represents z hz v → c'.Represents z' hz' v' := by
  obtain ⟨cc, hcb, hcc⟩ := push_cycle χ hbd hn K K' hK c
  refine ⟨cc, ?_⟩
  intro z hz z' h hz' v v' hvb hvi hc
  unfold GA.ReliefCycle.Represents at hc ⊢
  by_cases hb : z.val ∈ A.charts.bd I
  · have hb' : z'.val ∈ A'.charts.bd I' := h ▸ (hbd z).1 hb
    rw [dif_pos hb] at hc
    rw [dif_pos hb']
    have hz1 : β ⟨z, hb⟩ = ⟨z', hb'⟩ := Subtype.ext ((hβ ⟨z, hb⟩).trans h)
    exact isClassOf_push (R := R)
      (HA.pairMap R ({⟨z, hb⟩} : Set (GA.BoundaryRegular A I))ᶜ
        ({⟨z', hb'⟩} : Set (GA.BoundaryRegular A' I'))ᶜ
        (⟨β, β.continuous⟩ : C(GA.BoundaryRegular A I, GA.BoundaryRegular A' I'))
        (mapsTo_homeo β _ _ hz1)) (congrArg (· - 1) hn)
      (push_pointBd χ β hβ hbd hn K K' hK c cc hcb z hb hz z' hb' hz' hz1)
      (hvb hb hb').symm hc
  · have hb' : z'.val ∉ A'.charts.bd I' := h ▸ mt (hbd z).2 hb
    rw [dif_neg hb] at hc
    rw [dif_neg hb']
    exact isClassOf_push (R := R)
      (HA.pairMap R ({z}ᶜ : Set (A.Regular I)) ({z'}ᶜ : Set (A'.Regular I'))
        (⟨χ, χ.continuous⟩ : C(A.Regular I, A'.Regular I')) (mapsTo_homeo χ _ _ h)) hn
      (push_point χ hn K K' hK c cc hcc z hz z' hz' h)
      (hvi hb hb').symm hc

/-- Transport of a value of `chartLine` along an equality of points. -/
def lineCast {y y' : A.Regular I} (h : y = y') :
    GA.chartLine A I y R ≃ₗ[R] GA.chartLine A I y' R := by
  subst h
  exact LinearEquiv.refl _ _

theorem lineCast_heq {y y' : A.Regular I} (h : y = y') (v : GA.chartLine A I y R) :
    HEq (lineCast h v) v := by
  subst h
  rfl

theorem regularZero_ext (z w : GA.RegularZero A I) (h1 : z.base = w.base) (h2 : z.chart = w.chart) :
    z = w := by
  cases z
  cases w
  subst h1 h2
  rfl

end Push

/-! ### The sheaf condition -/

section Atlas

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
  [CompactSpace X'] [T2Space X'] {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d d' : ℤ}
  {A : GA.Atlas X κ d} {A' : GA.Atlas X' ι d'} {g : X ≃ₜ X'} {r : κ ≃ ι}
  {h : ∀ I : Finset κ, A.charts.space I ≃ₜ A'.charts.space (I.image r)}
  (hr : IsRestriction A.toPre A'.toPre r (fun x y => y = g x) h)

include hr

theorem foot_empty_iff (I : Finset κ) (x : X) (y : A.Regular I) :
    GA.Foot A.transitions ∅ I y.val (A.base x) ↔
      GA.Foot A'.transitions ∅ (I.image r) (chi hr I y).val (A'.base (g x)) := by
  have key : ∀ {J : Finset ι}, J = ∅ → ∀ (w : A'.charts.space (I.image r))
      (u : A'.charts.space J) (u' : A'.charts.space ∅), HEq u u' →
      (GA.Foot A'.transitions J (I.image r) w u ↔
        GA.Foot A'.transitions ∅ (I.image r) w u') := by
    intro J hJ w u u' hu
    subst hJ
    rw [eq_of_heq hu]
  exact (R_foot hr ∅ I y.val (A.base x)).trans
    (key (Finset.image_empty r) _ _ _ (R_base hr x))

/-- The identification of the regular zero sets. -/
def zeroH (I : Finset κ) : GA.RegularZero A I ≃ₜ GA.RegularZero A' (I.image r) where
  toFun z := ⟨g z.base, chi hr I z.chart, (foot_empty_iff hr I _ _).1 z.foot⟩
  invFun z := ⟨g.symm z.base, (chi hr I).symm z.chart, (foot_empty_iff hr I _ _).2 (by
    rw [(chi hr I).apply_symm_apply, g.apply_symm_apply]
    exact z.foot)⟩
  left_inv z := regularZero_ext _ _ (g.symm_apply_apply _) ((chi hr I).symm_apply_apply _)
  right_inv z := regularZero_ext _ _ (g.apply_symm_apply _) ((chi hr I).apply_symm_apply _)
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact (g.continuous.prodMap (chi hr I).continuous).comp
      (GA.RegularZero.continuous_toProd A I)
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact (g.symm.continuous.prodMap (chi hr I).symm.continuous).comp
      (GA.RegularZero.continuous_toProd A' (I.image r))

variable {R : Type} [CommRing R] (hd : d = d') (O : GA.OrientationSystem X' R)
  (e : GA.OrientationIdentification A' R O)

theorem sheaf_pullback (he : GA.SheafIdentification A' R O e) :
    GA.SheafIdentification A R (pullbackOrientation g O)
      (pullbackIdentification hr hd O e) := by
  intro I S hS
  let φ := zeroH hr I
  let S1 : Set (GA.RegularZero A' (I.image r)) := φ '' S
  have hS1 : IsOpen S1 := φ.isOpenMap _ hS
  have mem : ∀ z : S1, φ.symm z.1 ∈ S := by
    rintro ⟨_, w, hw, rfl⟩
    rw [φ.symm_apply_apply]
    exact hw
  let ψ' : C(S1, S) := ⟨fun z => ⟨φ.symm z.1, mem z⟩,
    (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ψ : C(S, S1) := ⟨fun z => ⟨φ z.1, ⟨z.1, z.2, rfl⟩⟩,
    (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hψ : ∀ z : S, ψ' (ψ z) = z := fun z => Subtype.ext (φ.symm_apply_apply z.1)
  obtain ⟨h1, h2⟩ := he (I.image r) S1 hS1
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs1 := GA.IsPulledBackSection.comap (pullbackOrientation g O) hs ψ' ψ'.continuous
    have hs2 := (isPulledBackSection_pullback g O _ _).1 hs1
    have hf : (fun z : S1 => g (ψ' z).1.base) = (fun z : S1 => z.1.base) :=
      funext fun z => g.apply_symm_apply _
    have hs3 := isPulledBackSection_congr O hf _
      (fun z => fibCast O (congrFun hf z) (pullbackFiber g O _ (s (ψ' z))))
      (fun z => (fibCast_heq O _ _).symm) hs2
    have hr1 := h1 _ hs3
    have hcong : ∀ z1 z2 : S, z1 = z2 →
        HEq (pullbackFiber g O z1.1.base (s z1)) (pullbackFiber g O z2.1.base (s z2)) := by
      rintro z1 z2 rfl
      rfl
    intro z0
    obtain ⟨K', hK', H⟩ := hr1 (ψ z0)
    let K : KSet (A.Regular I) := ⟨(chi hr I).symm '' K'.1, K'.2.image (chi hr I).symm.continuous⟩
    have hKK' : ∀ y, y ∈ K'.1 ↔ (chi hr I).symm y ∈ K.1 := fun y =>
      ((chi hr I).symm.injective.mem_set_image).symm
    refine ⟨K, ?_, fun w => ?_⟩
    · change z0.1.chart ∈ interior ((chi hr I).symm '' K'.1)
      rw [← (chi hr I).symm.image_interior]
      exact ⟨chi hr I z0.1.chart, hK', (chi hr I).symm_apply_apply _⟩
    obtain ⟨c', hc'⟩ := H (obsEq hr (memI I) w)
    obtain ⟨c, hc⟩ := relief_push (chi hr I).symm (beta hr I).symm (fun _ => rfl)
      (fun y => ((R_bd hr I ((chi hr I).symm y).val).trans
        (by rw [← chi_val hr, (chi hr I).apply_symm_apply])).symm)
      (regDim_img hr hd I).symm K' K hKK' c'
    refine ⟨c, fun z hz => ?_⟩
    have hz' : chi hr I z.1.chart ∈ K'.1 :=
      (hKK' _).2 (by rw [(chi hr I).symm_apply_apply]; exact hz)
    have hcz := hc' (ψ z) hz'
    have hv : e (I.image r) (g z.1.base) (chi hr I z.1.chart) (ψ z).1.foot
        (fibCast O (congrFun hf (ψ z)) (pullbackFiber g O _ (s (ψ' (ψ z)))))
          (obsEq hr (memI I) w) =
        chartEq hr hd I z.1.chart
          (pullbackIdentification hr hd O e I z.1.base z.1.chart z.1.foot (s z) w) := by
      rw [chartEq_pullbackIdentification]
      have hs4 : fibCast O (congrFun hf (ψ z)) (pullbackFiber g O _ (s (ψ' (ψ z)))) =
          pullbackFiber g O z.1.base (s z) :=
        eq_of_heq ((fibCast_heq O _ _).trans (hcong _ _ (hψ z)))
      rw [hs4]
    refine hc (chi hr I z.1.chart) hz' z.1.chart ((chi hr I).symm_apply_apply _) hz _ _
      (fun hb hb' => ?_) (fun hb hb' => ?_) hcz
    · exact pointMap_inv_heq (R := R) (beta hr I) ⟨z.1.chart, hb'⟩ ⟨chi hr I z.1.chart, hb⟩
        rfl ((beta hr I).symm_apply_apply ⟨z.1.chart, hb'⟩) _ _
        (congrArg (· - 1) (regDim_img hr hd I)) _ _
        ((heq_eqToHom _ _).trans ((heq_of_eq hv).trans
          (chartEq_heq_bd hr hd I z.1.chart hb' _)))
    · exact pointMap_inv_heq (R := R) (chi hr I) z.1.chart (chi hr I z.1.chart)
        rfl ((chi hr I).symm_apply_apply z.1.chart) _ _ (regDim_img hr hd I) _ _
        ((heq_eqToHom _ _).trans ((heq_of_eq hv).trans
          (chartEq_heq_int hr hd I z.1.chart hb' _)))
  · intro t ht
    let t' : ∀ z : S1, GA.ObsLine A'.lab (I.image r) R →ₗ[R]
        GA.chartLine A' (I.image r) z.1.chart R :=
      fun z => (lineCast ((chi hr I).apply_symm_apply z.1.chart)).toLinearMap ∘ₗ
        (chartEq hr hd I (ψ' z).1.chart).toLinearMap ∘ₗ t (ψ' z) ∘ₗ
        (obsEq (R := R) hr (memI I)).symm.toLinearMap
    have ht' : GA.IsRegularSection A' (I.image r) R S1 t' := by
      intro z0
      obtain ⟨K, hK, H⟩ := ht (ψ' z0)
      let K' : KSet (A'.Regular (I.image r)) :=
        ⟨chi hr I '' K.1, K.2.image (chi hr I).continuous⟩
      have hKK' : ∀ y, y ∈ K.1 ↔ chi hr I y ∈ K'.1 := fun y =>
        ((chi hr I).injective.mem_set_image).symm
      refine ⟨K', ?_, fun w => ?_⟩
      · change z0.1.chart ∈ interior (chi hr I '' K.1)
        rw [← (chi hr I).image_interior]
        exact ⟨(chi hr I).symm z0.1.chart, hK, (chi hr I).apply_symm_apply _⟩
      obtain ⟨c, hc⟩ := H ((obsEq hr (memI I)).symm w)
      obtain ⟨c', hc'⟩ := relief_push (chi hr I) (beta hr I) (fun _ => rfl)
        (fun y => R_bd hr I y.val) (regDim_img hr hd I) K K' hKK' c
      refine ⟨c', fun z hz => ?_⟩
      have hz1 : (ψ' z).1.chart ∈ K.1 :=
        (hKK' _).2 (show chi hr I ((chi hr I).symm z.1.chart) ∈ K'.1 by
          rw [(chi hr I).apply_symm_apply]; exact hz)
      have hap : chi hr I (ψ' z).1.chart = z.1.chart := (chi hr I).apply_symm_apply _
      refine hc' (ψ' z).1.chart hz1 z.1.chart hap hz _ _ (fun hb hb' => ?_) (fun hb hb' => ?_)
        (hc (ψ' z) hz1)
      · refine (heq_eqToHom _ _).trans ((lineCast_heq _ _).trans
          ((chartEq_heq_bd hr hd I (ψ' z).1.chart hb _).trans ?_))
        exact heq_pointMap (R := R) rfl (Subtype.ext hap) _ _ _ rfl HEq.rfl
      · refine (heq_eqToHom _ _).trans ((lineCast_heq _ _).trans
          ((chartEq_heq_int hr hd I (ψ' z).1.chart hb _).trans ?_))
        exact heq_pointMap (R := R) rfl hap _ _ _ rfl HEq.rfl
    have hpb := GA.IsPulledBackSection.comap O (h2 t' ht') ψ ψ.continuous
    have hcong : ∀ (a : GA.ObsLine A.lab I R) (z1 z2 : S), z1 = z2 →
        HEq (chartEq hr hd I z1.1.chart (t z1 a)) (chartEq hr hd I z2.1.chart (t z2 a)) := by
      rintro a z1 z2 rfl
      rfl
    have hq : ∀ z : S,
        (e (I.image r) (g z.1.base) (chi hr I z.1.chart) (ψ z).1.foot).symm (t' (ψ z)) =
          pullbackFiber g O z.1.base
            ((pullbackIdentification hr hd O e I z.1.base z.1.chart z.1.foot).symm (t z)) := by
      intro z
      rw [LinearEquiv.symm_apply_eq]
      refine LinearMap.ext fun w => ?_
      have h3 := chartEq_pullbackIdentification hr hd O e I z.1.base z.1.chart z.1.foot
        ((pullbackIdentification hr hd O e I z.1.base z.1.chart z.1.foot).symm (t z))
        ((obsEq hr (memI I)).symm w)
      rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h3
      refine Eq.trans ?_ h3
      apply eq_of_heq
      exact (lineCast_heq _ _).trans (hcong _ _ _ (hψ z))
    exact (isPulledBackSection_pullback g O (fun z : S => z.1.base) _).2
      (isPulledBackSection_congr O rfl _ _ (fun z => heq_of_eq (hq z)) hpb)

end Atlas

end ImplicitAtlas.Full.FA.ResolutionPullback.TransportOrient
