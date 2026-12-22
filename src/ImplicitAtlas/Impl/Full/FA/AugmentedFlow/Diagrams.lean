/-
FA04 support: the homotopy diagrams (7.3.3)–(7.3.4) and the arrow between them.

The three laws of `Coherent` are the only input which is not constructed: the maps decreasing
`u` must be unital, compose, and commute with the pushforwards.  In the paper this holds because
the fundamental cycles added along `A_{≥ u} ⊆ A_{≥ u'}` are products of the fixed cycles
`[E_α]`.  The laws concerning pushforwards alone are proved here.
-/
import ImplicitAtlas.Impl.Full.FA.AugmentedFlow.Flow

open CategoryTheory
open scoped TensorProduct DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Full.FA.AugmentedFlow

open ImplicitAtlas.Full.VA ImplicitAtlas.Full.VA.StratumTotal

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {D : FlowCategoryDiagram Z P}
  {A : CornerAtlas D} [∀ t, Finite (A.index t)] {R : Type} [CommRing R]
  (data : AugmentationData A R) (t : FlowTriple P)

theorem flagSumMap_flagShift {T : Type} [PartialOrder T] [Fintype T] {F G H : HA.Diagram R T}
    (u : HA.DiagramHom G H) (k k' : ℤ) (hk : k' = k)
    (f : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k →
      ((F.obj a b h).X m →ₗ[R] (G.obj a b h).X m'))
    (c : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ), m' = m + k' →
      ((F.obj a b h).X m →ₗ[R] (H.obj a b h).X m'))
    (hc : ∀ (a b : T) (h : a ≤ b) (m m' : ℤ) (e : m' = m + k) (e' : m' = m + k')
      (x : (F.obj a b h).X m), (u.app a b h).f m' (f a b h m m' e x) = c a b h m m' e' x)
    (q q' : ℤ) (hq : q' = q + k) (hq' : q' = q + k') (x : HA.flagSum F q) :
    HA.flagSumMap u q' (flagShift F G k f q q' hq x) = flagShift F H k' c q q' hq' x := by
  subst hk
  have key : (HA.flagSumMap u q').comp (flagShift F G k' f q q' hq) =
      flagShift F H k' c q q' hq' := by
    refine flagSum_linearMap_ext fun p σ y => ?_
    rw [LinearMap.comp_apply, flagShift_in, flagShift_in, HA.flagSumMap_in, HA.flagColumnMap_in]
    exact congrArg (fun z => HA.flagSumIn H p q' (HA.flagIn H p (q' + (p : ℤ)) σ z))
      (hc _ _ _ _ _ _ _ y)
  exact LinearMap.congr_fun key x

/-! ### Pushforwards -/

theorem pushMap_self {s u : D.X.Strata t} (h : s ≤ u) : pushMap data t le_rfl h = 𝟙 _ := by
  simp [pushMap]

theorem pushMap_of_ne {s s' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u) (e : s ≠ s') :
    pushMap data t h h' = pushHom data t h h' := dif_neg e

theorem pushHom_comp {a c e u : D.X.Strata t} (h : a ≤ c) (h' : c ≤ e) (h'' : e ≤ u) :
    pushHom data t h (h'.trans h'') ≫ pushHom data t h' h'' = pushHom data t (h.trans h') h'' := by
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact pushOp_comp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
    (s := ⟨a, h.trans (h'.trans h'')⟩) (t := ⟨c, h'.trans h''⟩) (u := ⟨e, h''⟩) h h'
    ((a.codim : ℤ) - c.codim) ((c.codim : ℤ) - e.codim) ((a.codim : ℤ) - e.codim)
    (codim_dim t h (h'.trans h'')) (codim_dim t h' h'') (codim_dim t (h.trans h') h'')
    (q - a.codim) (q - c.codim) (q - e.codim) (by omega) (by omega) (by omega) x

theorem pushMap_comp {a c e u : D.X.Strata t} (h : a ≤ c) (h' : c ≤ e) (h'' : e ≤ u) :
    pushMap data t h (h'.trans h'') ≫ pushMap data t h' h'' = pushMap data t (h.trans h') h'' := by
  by_cases e1 : a = c
  · subst e1
    rw [pushMap_self, Category.id_comp]
  by_cases e2 : c = e
  · subst e2
    rw [pushMap_self, Category.comp_id]
  have e3 : a ≠ e := fun e3 => e1 (le_antisymm h (h'.trans e3.ge))
  rw [pushMap_of_ne data t _ _ e1, pushMap_of_ne data t _ _ e2, pushMap_of_ne data t _ _ e3,
    pushHom_comp]

/-- Pushing forward to `≤ c` and then into the boundary of `≤ e` is pushing into the boundary. -/
theorem pushMap_bdPush {a c e u : D.X.Strata t} (h : a ≤ c) (h' : c < e) (h'' : e ≤ u)
    (he : e.codim = 0) :
    pushMap data t h (h'.le.trans h'') ≫ bdPush data t h' h'' he =
      bdPush data t (h.trans_lt h') h'' he := by
  by_cases e1 : a = c
  · subst e1
    rw [pushMap_self, Category.id_comp]
  have hac : a < c := lt_of_le_of_ne h e1
  rw [pushMap_of_ne data t _ _ e1]
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change bdFlag data t h' h'' he (q - c.codim) q (by omega)
      (pushOp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
        (s := ⟨a, h.trans (h'.le.trans h'')⟩) (t := ⟨c, h'.le.trans h''⟩) h
        ((a.codim : ℤ) - c.codim) (codim_dim t h (h'.le.trans h'')) (q - a.codim) (q - c.codim)
        (by omega) x) =
    bdFlag data t (h.trans_lt h') h'' he (q - a.codim) q (by omega) x
  unfold bdFlag pushOp
  refine flagShift_comp ((a.codim : ℤ) - c.codim) (c.codim : ℤ) (a.codim : ℤ) _ _ _ (by omega)
    ?_ (q - a.codim) (q - c.codim) q (by omega) (by omega) (by omega) x
  intro I J _ m m' m'' _ _ _ y
  refine regradeShift_comp _ _ _ (fun i z => ?_) _ _ _ _ _ _ _ _ _ y
  have k : fixStratum (A.atlas t u) (data.valid t u) I J R (fullSupport _)
        (s := ⟨a, h.trans (h'.le.trans h'')⟩) (t := ⟨c, h'.le.trans h''⟩) h ≫
      fixStratumBdy (A.atlas t u) (data.valid t u) (t := ⟨c, h'.le.trans h''⟩) (s := ⟨e, h''⟩)
        h' I J R (fullSupport _) =
      fixStratumBdy (A.atlas t u) (data.valid t u) (t := ⟨a, h.trans (h'.le.trans h'')⟩)
        (s := ⟨e, h''⟩) (h.trans_lt h') I J R (fullSupport _) := by
    unfold fixStratum fixStratumBdy
    erw [fixedMap_comp]
    apply RelativePartial.fixedCongr
    unfold rawStratum rawStratumBdy
    erw [HA.pairMap_comp]
    rfl
  exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) k) z

/-- The pushforward into the boundary followed by the inclusion of the boundary cochains is the
pushforward. -/
theorem bdPush_arrow {a c u : D.X.Strata t} (hac : a < c) (hcu : c ≤ u) (hc : c.codim = 0) :
    bdPush data t hac hcu hc ≫
        (virtualBoundaryArrow (closedA data t hcu) R (data.units t u)).app (fullSupport _) ≫
          toShift (c.codim : ℤ) (by omega) (relV data t hcu) =
      pushMap data t hac.le hcu := by
  rw [pushMap_of_ne data t _ _ hac.ne]
  ext q : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have key : ∀ (q' : ℤ) (hq' : q = q') (e : q' = q - a.codim + ((a.codim : ℤ) - c.codim)),
      ((relV data t hcu).XIsoOfEq hq').hom.hom
          (HA.flagSumMap (bdDiagramArrow (closedA data t hcu) R (data.units t u) (fullSupport _)) q
            (bdFlag data t hac hcu hc (q - a.codim) q (by omega) x)) =
        pushOp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
          (s := ⟨a, hac.le.trans hcu⟩) (t := ⟨c, hcu⟩) hac.le ((a.codim : ℤ) - c.codim)
          (codim_dim t hac.le hcu) (q - a.codim) q' e x := by
    intro q' hq' e
    subst hq'
    change HA.flagSumMap (bdDiagramArrow (closedA data t hcu) R (data.units t u) (fullSupport _)) q
      (bdFlag data t hac hcu hc (q - a.codim) q (by omega) x) =
      pushOp (A.atlas t u) (data.valid t u) R (data.units t u) (fullSupport _)
        (s := ⟨a, hac.le.trans hcu⟩) (t := ⟨c, hcu⟩) hac.le ((a.codim : ℤ) - c.codim)
        (codim_dim t hac.le hcu) (q - a.codim) q e x
    unfold bdFlag pushOp
    refine flagSumMap_flagShift _ (a.codim : ℤ) ((a.codim : ℤ) - c.codim) (by omega) _ _
      (fun I J _ m m' e1 e2 y => ?_) (q - a.codim) q (by omega) e x
    refine (regradeShift_natural _ (fun i => ((fixStratum (A.atlas t u) (data.valid t u) _ _ R
      (fullSupport _) (s := ⟨a, hac.le.trans hcu⟩) (t := ⟨c, hcu⟩) hac.le).f i).hom) (𝟙 _)
      (boundaryChainIncl (closedA data t hcu) R _ _ (fullSupport _)) (fun i z => ?_)
      _ _ _ _ _ y).trans ?_
    · have k : fixStratumBdy (A.atlas t u) (data.valid t u) (t := ⟨a, hac.le.trans hcu⟩)
            (s := ⟨c, hcu⟩) hac I J R (fullSupport _) ≫
          boundaryChainIncl (closedA data t hcu) R I J (fullSupport _) =
          fixStratum (A.atlas t u) (data.valid t u) I J R (fullSupport _)
            (s := ⟨a, hac.le.trans hcu⟩) (t := ⟨c, hcu⟩) hac.le := by
        unfold fixStratum fixStratumBdy boundaryChainIncl
        erw [fixedMap_comp]
        apply RelativePartial.fixedCongr
        unfold rawStratum rawStratumBdy rawBoundaryIncl
        erw [HA.pairMap_comp]
        rfl
      exact ConcreteCategory.congr_hom (congrArg (fun φ => φ.f i) k) z
    · rw [CategoryTheory.Functor.map_id]
      rfl
  exact key (q - c.codim) (by omega) (by omega)

/-! ### Coherence of the enlargement maps -/

/-- The laws of the maps decreasing `u`. -/
structure Coherent : Prop where
  extend_self : ∀ {s u : D.X.Strata t} (h : s ≤ u), extendMap data t h le_rfl = 𝟙 _
  extend_trans : ∀ {s u'' u' u : D.X.Strata t} (hs : s ≤ u'') (h' : u'' ≤ u') (h : u' ≤ u),
    extendMap data t (hs.trans h') h ≫ extendMap data t hs h' = extendMap data t hs (h'.trans h)
  extend_push : ∀ {s s' u' u : D.X.Strata t} (h : s ≤ s') (h' : s' ≤ u') (hu : u' ≤ u),
    shiftMap (extendMap data t (h.trans h') hu) (s.codim : ℤ) ≫ pushMap data t h h' =
      pushMap data t h (h'.trans hu) ≫ shiftMap (extendMap data t h' hu) (s'.codim : ℤ)

variable {data t} (coh : Coherent data t)

include coh

theorem relMap_id {a b : D.X.Strata t} (h : a ≤ b) : relMap data t h h le_rfl le_rfl = 𝟙 _ := by
  unfold relMap
  rw [coh.extend_self, shiftMap_id, pushMap_self]
  exact Category.id_comp _

/-- Enlargement after pushforward, rewritten by `extend_push` and `extend_trans`. -/
theorem relMap_extend {a b c d f : D.X.Strata t} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b)
    (i' : c ≤ f) (r' : f ≤ d) :
    relMap data t h i l r ≫ shiftMap (extendMap data t i' r') (c.codim : ℤ) =
      shiftMap (extendMap data t (l.trans i') (r'.trans r)) (a.codim : ℤ) ≫
        pushMap data t l i' := by
  unfold relMap
  rw [Category.assoc, ← coh.extend_push l i' r', ← Category.assoc, ← shiftMap_comp,
    coh.extend_trans (l.trans i') r' r]

theorem relMap_comp {a b c d e f : D.X.Strata t} (h : a ≤ b) (i : c ≤ d) (j : e ≤ f)
    (l : a ≤ c) (r : d ≤ b) (l' : c ≤ e) (r' : f ≤ d) :
    relMap data t h i l r ≫ relMap data t i j l' r' =
      relMap data t h j (l.trans l') (r'.trans r) := by
  change relMap data t h i l r ≫ (shiftMap (extendMap data t (l'.trans j) r') (c.codim : ℤ) ≫
    pushMap data t l' j) = _
  rw [← Category.assoc, relMap_extend coh h i l r (l'.trans j) r', Category.assoc,
    pushMap_comp data t l l' j]
  rfl

/-- The diagram (7.3.3). -/
def relDiag : HA.Diagram R (D.X.Strata t) where
  obj _ _ h := relTerm data t h
  map h i l r := relMap data t h i l r
  map_id h := relMap_id coh h
  map_comp h i j l r l' r' := relMap_comp coh h i j l r l' r'

omit coh

/-! ### The boundary diagram -/

abbrev IsTopPair (a b : D.X.Strata t) : Prop := a.codim = 0 ∧ b.codim = 0

theorem top_eq {a c : D.X.Strata t} (ha : a.codim = 0) (h : a ≤ c) : a = c := by
  by_contra e
  have := FModule.Strata.codim_strictAnti (lt_of_le_of_ne h e)
  omega

theorem isTopPair_mono {a b c d : D.X.Strata t} (l : a ≤ c) (r : d ≤ b) (hab : IsTopPair a b)
    (i : c ≤ d) : IsTopPair c d := by
  obtain rfl := top_eq hab.1 l
  refine ⟨hab.1, ?_⟩
  have h1 := FModule.Strata.codim_antitone i
  have := hab.1
  omega

theorem isTopPair_eq {a b c d : D.X.Strata t} (l : a ≤ c) (r : d ≤ b) (hab : IsTopPair a b)
    (hcd : IsTopPair c d) : a = c ∧ b = d :=
  ⟨top_eq hab.1 l, (top_eq hcd.2 r).symm⟩

theorem lt_of_isTopPair {a b c d : D.X.Strata t} (l : a ≤ c) (r : d ≤ b) (hcd : IsTopPair c d)
    (hab : ¬ IsTopPair a b) : a < c := by
  refine lt_of_le_of_ne l fun e => hab ?_
  subst e
  refine ⟨hcd.1, ?_⟩
  have h1 := FModule.Strata.codim_antitone r
  have := hcd.2
  omega

variable (data t)

/-- The structure maps of (7.3.4). -/
def bdMap {a b c d : D.X.Strata t} (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) :
    bdTerm data t h ⟶ bdTerm data t i :=
  if hcd : IsTopPair c d then
    if hab : IsTopPair a b then
      eqToHom (by
        obtain ⟨rfl, rfl⟩ := isTopPair_eq l r hab hcd
        rfl)
    else
      eqToHom (bdTerm_of_not data t h hab) ≫
        shiftMap (extendMap data t (l.trans i) r) (a.codim : ℤ) ≫
          bdPush data t (lt_of_isTopPair l r hcd hab) i hcd.1 ≫
            eqToHom (bdTerm_top data t i hcd).symm
  else
    eqToHom (bdTerm_of_not data t h fun hab => hcd (isTopPair_mono l r hab i)) ≫
      relMap data t h i l r ≫ eqToHom (bdTerm_of_not data t i hcd).symm

theorem bdMap_self {a b : D.X.Strata t} (h : a ≤ b) (hab : IsTopPair a b) :
    bdMap data t h h le_rfl le_rfl = 𝟙 _ := by
  rw [bdMap, dif_pos hab, dif_pos hab]
  rfl

variable {data t}
include coh

theorem bdMap_id {a b : D.X.Strata t} (h : a ≤ b) : bdMap data t h h le_rfl le_rfl = 𝟙 _ := by
  by_cases hab : IsTopPair a b
  · exact bdMap_self data t h hab
  rw [bdMap, dif_neg hab, relMap_id coh]
  simp

theorem bdMap_comp {a b c d e f : D.X.Strata t} (h : a ≤ b) (i : c ≤ d) (j : e ≤ f)
    (l : a ≤ c) (r : d ≤ b) (l' : c ≤ e) (r' : f ≤ d) :
    bdMap data t h i l r ≫ bdMap data t i j l' r' =
      bdMap data t h j (l.trans l') (r'.trans r) := by
  by_cases hcd : IsTopPair c d
  · have hef := isTopPair_mono l' r' hcd j
    obtain ⟨rfl, rfl⟩ := isTopPair_eq l' r' hcd hef
    rw [bdMap_self data t i hcd]
    exact Category.comp_id _
  have hab : ¬ IsTopPair a b := fun hab => hcd (isTopPair_mono l r hab i)
  by_cases hef : IsTopPair e f
  · have key : relMap data t h i l r ≫
        shiftMap (extendMap data t (l'.trans j) r') (c.codim : ℤ) ≫
          bdPush data t (lt_of_isTopPair l' r' hef hcd) j hef.1 =
        shiftMap (extendMap data t ((l.trans l').trans j) (r'.trans r)) (a.codim : ℤ) ≫
          bdPush data t (lt_of_isTopPair (l.trans l') (r'.trans r) hef hab) j hef.1 := by
      rw [← Category.assoc, relMap_extend coh h i l r (l'.trans j) r', Category.assoc,
        pushMap_bdPush data t l (lt_of_isTopPair l' r' hef hcd) j hef.1]
    rw [bdMap, bdMap, bdMap, dif_neg hcd, dif_pos hef, dif_neg hcd, dif_pos hef, dif_neg hab]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% key]
  · rw [bdMap, bdMap, bdMap, dif_neg hcd, dif_neg hef, dif_neg hef]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [reassoc_of% (relMap_comp coh h i j l r l' r')]

/-- The diagram (7.3.4). -/
def bdDiag : HA.Diagram R (D.X.Strata t) where
  obj _ _ h := bdTerm data t h
  map h i l r := bdMap data t h i l r
  map_id h := bdMap_id coh h
  map_comp h i j l r l' r' := bdMap_comp coh h i j l r l' r'

omit coh
variable (data t)

/-- The components of the arrow (7.3.4) → (7.3.3): the inclusion of the boundary cochains at the
top vertex, and the identity elsewhere. -/
def bdArrowApp {a b : D.X.Strata t} (h : a ≤ b) : bdTerm data t h ⟶ relTerm data t h :=
  if hab : IsTopPair a b then
    eqToHom (bdTerm_top data t h hab) ≫
      (virtualBoundaryArrow (closedA data t h) R (data.units t b)).app (fullSupport _) ≫
        toShift (a.codim : ℤ) (by have := hab.1; omega) (relV data t h)
  else eqToHom (bdTerm_of_not data t h hab)

variable {data t}

def bdArrow : HA.DiagramHom (bdDiag coh) (relDiag coh) where
  app _ _ h := bdArrowApp data t h
  naturality {a b c d} h i l r := by
    change bdMap data t h i l r ≫ bdArrowApp data t i =
      bdArrowApp data t h ≫ relMap data t h i l r
    by_cases hcd : IsTopPair c d
    · by_cases hab : IsTopPair a b
      · obtain ⟨rfl, rfl⟩ := isTopPair_eq l r hab hcd
        rw [bdMap_self data t h hab, relMap_id coh]
        simp
      · have hac := lt_of_isTopPair l r hcd hab
        rw [bdMap, dif_pos hcd, dif_neg hab, bdArrowApp, bdArrowApp, dif_pos hcd, dif_neg hab]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [bdPush_arrow data t hac i hcd.1]
        rfl
    · have hab : ¬ IsTopPair a b := fun hab => hcd (isTopPair_mono l r hab i)
      rw [bdMap, dif_neg hcd, bdArrowApp, bdArrowApp, dif_neg hcd, dif_neg hab]
      simp

/-! ### The augmented complexes -/

/-- `C^•_vir(X rel ∂)^+`, (7.3.3). -/
abbrev augRel : HA.ComplexOf R := HA.totalDiagram (relDiag coh)

/-- `C^{• - 1}_vir(∂X)^+`, (7.3.4). -/
abbrev augBd : HA.ComplexOf R := HA.totalDiagram (bdDiag coh)

/-- `C^{• - 1}_vir(∂X)^+ → C^•_vir(X rel ∂)^+`, the top line of (7.3.5). -/
def augArrow : augBd coh ⟶ augRel coh := HA.totalMap (bdArrow coh)

/-- The inclusion of the term `s = t = s_top`, the right vertical arrow of (7.3.5). -/
def relTop (s : D.X.Strata t) (hs : s.codim = 0) : relV data t (le_refl s) ⟶ augRel coh :=
  toShift (s.codim : ℤ) (by omega) _ ≫ HA.vertexIncl (relDiag coh) s

/-- The inclusion of the boundary term `s = t = s_top`, the left vertical arrow of (7.3.5). -/
def bdTop (s : D.X.Strata t) (hs : s.codim = 0) : bdV data t (le_refl s) ⟶ augBd coh :=
  eqToHom (bdTerm_top data t (le_refl s) ⟨hs, hs⟩).symm ≫ HA.vertexIncl (bdDiag coh) s

end ImplicitAtlas.Full.FA.AugmentedFlow
end
