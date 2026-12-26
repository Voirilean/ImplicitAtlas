import ImplicitAtlas.Specs.Full.SA.LocalNerveSystem

/-!
Scratch: proposed replacement for `ChangeTrivializationExistenceStatement`, with a proof.
The premise `A.Comparable B e` is unchanged.  The conclusion first reads both descent data over
a common refinement `P` of the two bases (the pull back of Pardon Def. A.9.11).
-/

noncomputable section
open CategoryTheory
namespace ImplicitAtlas.Full.SA.ChangeTrivializationFix

variable (R : Type) [CommRing R] {X : Type} [TopologicalSpace X]

/-- A chart on `S` is a chart on every subset of `S`. -/
def restrictChart {F : HA.OpenModule R X} {S T : Set X} {M : ModuleCat.{0} R}
    (C : StalkChart F S M) (h : T ⊆ S) : StalkChart F T M where
  coord x hx := C.coord x (h hx)
  locally U s x hx hxU := by
    obtain ⟨V, hv, e⟩ := C.locally U s x (h hx) hxU
    exact ⟨V, hv, fun y k hy hyV => e y (h k) hy hyV⟩
  realized m x hx := by
    obtain ⟨U, hxU, s, e⟩ := C.realized m x (h hx)
    exact ⟨U, hxU, s, fun y k hy => e y (h k) hy⟩

/-- The same descent datum read over a finer base partition. -/
def refineBase (A : AdaptedPartition R X) (P : Pieces X) (h : A.base ≤ P) :
    AdaptedPartition R X where
  coeff := A.coeff
  base := P
  model v := A.model (A.key ⟨P, h⟩ v)
  chart v := restrictChart R (A.chart (A.key ⟨P, h⟩ v)) (A.incl ⟨P, h⟩ v)
  descent a b x y ha hb ka kb :=
    A.descent _ _ x y (A.incl ⟨P, h⟩ a ha) (A.incl ⟨P, h⟩ b hb)
      (A.incl ⟨P, h⟩ a ka) (A.incl ⟨P, h⟩ b kb)

/-- The proposed statement. -/
def Fixed (R X : Type) [CommRing R] [TopologicalSpace X] : Prop :=
  ∀ (A B : AdaptedPartition R X) (e : A.coeff = B.coeff), A.Comparable B e →
    ∃ (P : Pieces X) (h : A.base ≤ P) (k : B.base ≤ P),
      ∃ c : ChangeTrivialization R (refineBase R A P h) (refineBase R B P k),
        ∀ (T : AdaptedPartition.CommonRefinements R (refineBase R A P h) (refineBase R B P k))
          (v : ↥T.val.parts), v.val.Nonempty → IsIso ((c.map T).app v)

section Compose
variable {P P' : Pieces X} {hh : P ≤ P'}

def stepThenChange {F : NerveTransport R P'} {F' G' : NerveTransport R P}
    (s : TransportMap (NerveArrow.refine hh) F F')
    (m : TransportMap (NerveArrow.identity P) F' G') :
    TransportMap (NerveArrow.refine hh) F G' where
  app v := s.app v ≫ m.app ((NerveArrow.refine hh).vertex v)
  naturality v w g k := by
    rw [← Category.assoc, s.naturality v w g k, Category.assoc, Category.assoc]
    exact congrArg (s.app v ≫ ·) (m.naturality _ _ k k)

def changeThenStep {F G : NerveTransport R P'} {G' : NerveTransport R P}
    (m : TransportMap (NerveArrow.identity P') F G)
    (s : TransportMap (NerveArrow.refine hh) G G') :
    TransportMap (NerveArrow.refine hh) F G' where
  app v := m.app v ≫ s.app v
  naturality v w g k := by
    have n := m.naturality v w g g
    change (F.edge v w g).hom ≫ m.app w = m.app v ≫ (G.edge v w g).hom at n
    change (F.edge v w g).hom ≫ (m.app w ≫ s.app w) = (m.app v ≫ s.app v) ≫ _
    rw [← Category.assoc, n, Category.assoc, s.naturality v w g k, ← Category.assoc]

/-- Chain-level square from an equality at the actual vertices. -/
theorem chain_square {F G : NerveTransport R P'} {F' G' : NerveTransport R P}
    (s : TransportMap (NerveArrow.refine hh) F F')
    (m : TransportMap (NerveArrow.identity P) F' G')
    (m' : TransportMap (NerveArrow.identity P') F G)
    (t : TransportMap (NerveArrow.refine hh) G G')
    (H : ∀ x : ↥P'.parts, x.val.Nonempty →
      s.app x ≫ m.app ((NerveArrow.refine hh).vertex x) = m'.app x ≫ t.app x) :
    transportChainMap R s ≫ transportChainMap R m =
      transportChainMap R m' ≫ transportChainMap R t := by
  have e1 : transportChainMap R (stepThenChange R s m) =
      transportChainMap R s ≫ transportChainMap R m :=
    transportChainMap_comp R s m _ (fun _ _ => rfl) (fun x _ => by
      rw [eqToHom_refl, Category.comp_id]; rfl)
  have e2 : transportChainMap R (changeThenStep R m' t) =
      transportChainMap R m' ≫ transportChainMap R t :=
    transportChainMap_comp R m' t _ (fun _ _ => rfl) (fun x _ => by
      rw [eqToHom_refl, Category.comp_id]; rfl)
  rw [← e1, ← e2]
  refine transportChainMap_agree R _ _ (fun _ _ => rfl) (fun x hx => ?_)
  rw [eqToHom_refl, Category.comp_id]
  exact H x hx

end Compose

section Change
variable (A B : AdaptedPartition R X) (e : A.coeff = B.coeff) (P : Pieces X)
  (h : A.base ≤ P) (k : B.base ≤ P) (hc : A.CompareOn B e P h k)

open Classical in
/-- The isomorphism of models supplied by `CompareOn`, zero on the empty piece. -/
def changeApp (u : ↥P.parts) : A.model (A.key ⟨P, h⟩ u) ⟶ B.model (B.key ⟨P, k⟩ u) :=
  if hu : u.val.Nonempty then (hc u hu).choose.hom else 0

include hc in
theorem changeApp_coord (u : ↥P.parts) (x : X) (hx : x ∈ closure u.val) :
    ((A.chart _).coord x (A.incl ⟨P, h⟩ u hx)).hom ≫ changeApp R A B e P h k hc u =
      eqToHom (congrArg (fun F : LocalModuleSheaf R X => HA.openStalk F.presheaf x) e) ≫
        ((B.chart _).coord x (B.incl ⟨P, k⟩ u hx)).hom := by
  have hu := AdaptedPartition.vertex_nonempty u hx
  unfold changeApp
  rw [dif_pos hu]
  have := congrArg Iso.hom ((hc u hu).choose_spec x hx)
  simpa using this

theorem changeApp_natural (u u' : ↥P.parts)
    (g : (closure u.val ∩ closure u'.val).Nonempty) :
    ((refineBase R A P h).change u u' g).hom ≫ changeApp R A B e P h k hc u' =
      changeApp R A B e P h k hc u ≫ ((refineBase R B P k).change u u' g).hom := by
  obtain ⟨x, hu, hu'⟩ := g
  rw [(refineBase R A P h).change_at u u' x hu hu', (refineBase R B P k).change_at u u' x hu hu']
  change (((A.chart _).coord x (A.incl ⟨P, h⟩ u hu)).inv ≫
        ((A.chart _).coord x (A.incl ⟨P, h⟩ u' hu')).hom) ≫ changeApp R A B e P h k hc u' =
      changeApp R A B e P h k hc u ≫ (((B.chart _).coord x (B.incl ⟨P, k⟩ u hu)).inv ≫
        ((B.chart _).coord x (B.incl ⟨P, k⟩ u' hu')).hom)
  have h1 := changeApp_coord R A B e P h k hc u x hu
  have h2 := changeApp_coord R A B e P h k hc u' x hu'
  rw [Category.assoc, h2, (Iso.eq_inv_comp _).mpr h1]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

theorem changeApp_transport (u1 u2 : ↥P.parts) (q : u1 = u2) :
    eqToHom (congrArg (refineBase R A P h).model q) ≫ changeApp R A B e P h k hc u2 =
      changeApp R A B e P h k hc u1 ≫ eqToHom (congrArg (refineBase R B P k).model q) := by
  subst q
  rw [eqToHom_refl, eqToHom_refl]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

def changeMap (T : AdaptedPartition.CommonRefinements R (refineBase R A P h) (refineBase R B P k)) :
    TransportMap (NerveArrow.identity T.val)
      ((refineBase R A P h).transport (AdaptedPartition.toLeft R _ _ T))
      ((refineBase R B P k).transport (AdaptedPartition.toRight R _ _ T)) where
  app v := changeApp R A B e P h k hc (Pieces.coarseOf (show P ≤ T.val from T.property.1) v)
  naturality v w g _ :=
    changeApp_natural R A B e P h k hc _ _
      ⟨g.choose,
        (refineBase R A P h).incl (AdaptedPartition.toLeft R _ _ T) v g.choose_spec.1,
        (refineBase R A P h).incl (AdaptedPartition.toLeft R _ _ T) w g.choose_spec.2⟩

def changeData : ChangeTrivialization R (refineBase R A P h) (refineBase R B P k) where
  map := changeMap R A B e P h k hc
  coherent {T T'} hTT := by
    refine chain_square R _ _ _ _ (fun x hx => ?_)
    rw [(refineBase R A P h).step_app _ x hx, (refineBase R B P k).step_app _ x hx]
    exact changeApp_transport R A B e P h k hc _ _
      ((refineBase R A P h).key_refine ((AdaptedPartition.toLeft R _ _).mono hTT) x hx)

end Change

theorem fixed (R X : Type) [CommRing R] [TopologicalSpace X] : Fixed R X := by
  intro A B e hcmp
  obtain ⟨P, h, k, hc⟩ := hcmp
  refine ⟨P, h, k, changeData R A B e P h k hc, fun T v hv => ?_⟩
  have hu : (Pieces.coarseOf (show P ≤ T.val from T.property.1) v).val.Nonempty :=
    hv.mono (Pieces.subset_coarseOf _ v)
  change IsIso (changeApp R A B e P h k hc (Pieces.coarseOf (show P ≤ T.val from T.property.1) v))
  unfold changeApp
  rw [dif_pos hu]
  exact Iso.isIso_hom _

/-! ### Comparison with the original base: `localSteenrod` is unchanged up to quasi-isomorphism -/

section Comparison
variable (A : AdaptedPartition R X) (P : Pieces X) (h : A.base ≤ P)

def refineIncl : (refineBase R A P h).Refines →o A.Refines :=
  ⟨fun Q => ⟨Q.val, h.trans Q.property⟩, fun _ _ q => q⟩

theorem refineIncl_cofinal : CofinalIndices (refineIncl R A P h) := fun Q =>
  ⟨⟨P.commonRefinement Q.val, Pieces.le_commonRefinement_left _ _⟩,
    Pieces.le_commonRefinement_right _ _⟩

theorem key_eq (Q : (refineBase R A P h).Refines) (x : ↥Q.val.parts) (hx : x.val.Nonempty) :
    A.key (refineIncl R A P h Q) x =
      A.key ⟨P, h⟩ (Pieces.coarseOf (show P ≤ Q.val from Q.property) x) :=
  (AdaptedPartition.coarse_comp h (show P ≤ Q.val from Q.property) x hx).symm

theorem refine_change (u u' : ↥P.parts) (g : (closure u.val ∩ closure u'.val).Nonempty)
    (g' : (closure (A.key ⟨P, h⟩ u).val ∩ closure (A.key ⟨P, h⟩ u').val).Nonempty) :
    (refineBase R A P h).change u u' g = A.change (A.key ⟨P, h⟩ u) (A.key ⟨P, h⟩ u') g' := by
  obtain ⟨x, hu, hu'⟩ := g
  rw [(refineBase R A P h).change_at u u' x hu hu',
    A.change_at _ _ x (A.incl ⟨P, h⟩ u hu) (A.incl ⟨P, h⟩ u' hu')]
  rfl

def toRefined (Q : (refineBase R A P h).Refines) :
    TransportMap (NerveArrow.identity Q.val) (A.transport (refineIncl R A P h Q))
      ((refineBase R A P h).transport Q) where
  app x := A.identify (A.key (refineIncl R A P h Q) x)
    (A.key ⟨P, h⟩ (Pieces.coarseOf (show P ≤ Q.val from Q.property) x))
  naturality v w g _ := by
    have hv := AdaptedPartition.vertex_nonempty v g.choose_spec.1
    have hw := AdaptedPartition.vertex_nonempty w g.choose_spec.2
    have gP : (closure (Pieces.coarseOf (show P ≤ Q.val from Q.property) v).val ∩
        closure (Pieces.coarseOf (show P ≤ Q.val from Q.property) w).val).Nonempty :=
      ⟨g.choose, (refineBase R A P h).incl Q v g.choose_spec.1,
        (refineBase R A P h).incl Q w g.choose_spec.2⟩
    have gA : (closure (A.key ⟨P, h⟩ (Pieces.coarseOf (show P ≤ Q.val from Q.property) v)).val ∩
        closure (A.key ⟨P, h⟩ (Pieces.coarseOf (show P ≤ Q.val from Q.property) w)).val).Nonempty :=
      ⟨g.choose, A.incl ⟨P, h⟩ _ ((refineBase R A P h).incl Q v g.choose_spec.1),
        A.incl ⟨P, h⟩ _ ((refineBase R A P h).incl Q w g.choose_spec.2)⟩
    change (A.change (A.key (refineIncl R A P h Q) v) (A.key (refineIncl R A P h Q) w) _).hom ≫
        A.identify _ _ =
      A.identify _ _ ≫ ((refineBase R A P h).change _ _ gP).hom
    rw [refine_change R A P h _ _ gP gA]
    exact A.identify_change _ _ _ _ (key_eq R A P h Q v hv) (key_eq R A P h Q w hw) _ gA

def ofRefined (Q : (refineBase R A P h).Refines) :
    TransportMap (NerveArrow.identity Q.val) ((refineBase R A P h).transport Q)
      (A.transport (refineIncl R A P h Q)) where
  app x := A.identify (A.key ⟨P, h⟩ (Pieces.coarseOf (show P ≤ Q.val from Q.property) x))
    (A.key (refineIncl R A P h Q) x)
  naturality v w g _ := by
    have hv := AdaptedPartition.vertex_nonempty v g.choose_spec.1
    have hw := AdaptedPartition.vertex_nonempty w g.choose_spec.2
    have gP : (closure (Pieces.coarseOf (show P ≤ Q.val from Q.property) v).val ∩
        closure (Pieces.coarseOf (show P ≤ Q.val from Q.property) w).val).Nonempty :=
      ⟨g.choose, (refineBase R A P h).incl Q v g.choose_spec.1,
        (refineBase R A P h).incl Q w g.choose_spec.2⟩
    have gA : (closure (A.key ⟨P, h⟩ (Pieces.coarseOf (show P ≤ Q.val from Q.property) v)).val ∩
        closure (A.key ⟨P, h⟩ (Pieces.coarseOf (show P ≤ Q.val from Q.property) w)).val).Nonempty :=
      ⟨g.choose, A.incl ⟨P, h⟩ _ ((refineBase R A P h).incl Q v g.choose_spec.1),
        A.incl ⟨P, h⟩ _ ((refineBase R A P h).incl Q w g.choose_spec.2)⟩
    change ((refineBase R A P h).change _ _ gP).hom ≫ A.identify _ _ =
      A.identify _ _ ≫
        (A.change (A.key (refineIncl R A P h Q) v) (A.key (refineIncl R A P h Q) w) _).hom
    rw [refine_change R A P h _ _ gP gA]
    exact A.identify_change _ _ _ _ (key_eq R A P h Q v hv).symm (key_eq R A P h Q w hw).symm gA _

theorem toRefined_app (Q : (refineBase R A P h).Refines) (x : ↥Q.val.parts) (hx : x.val.Nonempty) :
    (toRefined R A P h Q).app x = eqToHom (congrArg A.model (key_eq R A P h Q x hx)) :=
  A.identify_eq (key_eq R A P h Q x hx)

theorem ofRefined_app (Q : (refineBase R A P h).Refines) (x : ↥Q.val.parts) (hx : x.val.Nonempty) :
    (ofRefined R A P h Q).app x = eqToHom (congrArg A.model (key_eq R A P h Q x hx).symm) :=
  A.identify_eq (key_eq R A P h Q x hx).symm

def toHom : InverseComplex.Hom ((localNerveSystem R A).reindex (refineIncl R A P h))
    (localNerveSystem R (refineBase R A P h)) where
  app Q := transportChainMap R (toRefined R A P h Q)
  comm {V W} hVW := by
    refine chain_square R _ _ _ _ (fun x hx => ?_)
    rw [A.step_app _ x hx, toRefined_app R A P h _ x hx,
      toRefined_app R A P h V ((NerveArrow.refine (show V.val ≤ W.val from hVW)).vertex x)
        (hx.mono (Pieces.subset_coarseOf (show V.val ≤ W.val from hVW) x)),
      (refineBase R A P h).step_app _ x hx]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

def ofHom : InverseComplex.Hom (localNerveSystem R (refineBase R A P h))
    ((localNerveSystem R A).reindex (refineIncl R A P h)) where
  app Q := transportChainMap R (ofRefined R A P h Q)
  comm {V W} hVW := by
    refine chain_square R _ _ _ _ (fun x hx => ?_)
    rw [(refineBase R A P h).step_app _ x hx, ofRefined_app R A P h _ x hx,
      ofRefined_app R A P h V ((NerveArrow.refine (show V.val ≤ W.val from hVW)).vertex x)
        (hx.mono (Pieces.subset_coarseOf (show V.val ≤ W.val from hVW) x)),
      A.step_app ((refineIncl R A P h).mono hVW) x hx]
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

theorem toRefined_ofRefined (Q : (refineBase R A P h).Refines) :
    transportChainMap R (toRefined R A P h Q) ≫ transportChainMap R (ofRefined R A P h Q) =
      𝟙 _ := by
  let w : TransportMap (NerveArrow.identity Q.val) (A.transport (refineIncl R A P h Q))
      (A.transport (refineIncl R A P h Q)) :=
    { app := fun x => 𝟙 _
      naturality := fun v w g _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  have e1 : transportChainMap R w = 𝟙 _ := transportChainMap_id_of_identity R w (fun _ => rfl)
  refine Eq.trans (Eq.symm (transportChainMap_comp R _ _ w (fun _ _ => rfl) (fun x hx => ?_))) e1
  rw [toRefined_app R A P h Q x hx, eqToHom_refl, Category.comp_id]
  change 𝟙 _ = eqToHom _ ≫ (ofRefined R A P h Q).app x
  rw [ofRefined_app R A P h Q x hx]
  exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm

theorem ofRefined_toRefined (Q : (refineBase R A P h).Refines) :
    transportChainMap R (ofRefined R A P h Q) ≫ transportChainMap R (toRefined R A P h Q) =
      𝟙 _ := by
  let w : TransportMap (NerveArrow.identity Q.val) ((refineBase R A P h).transport Q)
      ((refineBase R A P h).transport Q) :=
    { app := fun x => 𝟙 _
      naturality := fun v w g _ => (Category.comp_id _).trans (Category.id_comp _).symm }
  have e1 : transportChainMap R w = 𝟙 _ := transportChainMap_id_of_identity R w (fun _ => rfl)
  refine Eq.trans (Eq.symm (transportChainMap_comp R _ _ w (fun _ _ => rfl) (fun x hx => ?_))) e1
  rw [ofRefined_app R A P h Q x hx, eqToHom_refl, Category.comp_id]
  change 𝟙 _ = eqToHom _ ≫ (toRefined R A P h Q).app x
  rw [toRefined_app R A P h Q x hx]
  exact ((eqToHom_trans _ _).trans (eqToHom_refl _ _)).symm

/-- The comparison `localSteenrod A ⟶ localSteenrod (refineBase A P h)`. -/
def comparison : localSteenrod R A ⟶ localSteenrod R (refineBase R A P h) :=
  limitRestriction (localNerveSystem R A) (refineIncl R A P h) ≫
    derivedLimitMap (toHom R A P h)

theorem comparison_quasiIso
    (hcof : DerivedLimitCofinality R A.Refines (refineBase R A P h).Refines) :
    QuasiIso (comparison R A P h) := by
  have h1 : (toHom R A P h).comp (ofHom R A P h) = InverseComplex.Hom.id _ := by
    apply InverseComplex.Hom.ext
    funext Q
    exact toRefined_ofRefined R A P h Q
  have h2 : (ofHom R A P h).comp (toHom R A P h) = InverseComplex.Hom.id _ := by
    apply InverseComplex.Hom.ext
    funext Q
    exact ofRefined_toRefined R A P h Q
  haveI : IsIso (derivedLimitMap (toHom R A P h)) :=
    ⟨derivedLimitMap (ofHom R A P h),
      by rw [← derivedLimitMap_comp, h1, derivedLimitMap_id],
      by rw [← derivedLimitMap_comp, h2, derivedLimitMap_id]⟩
  haveI : QuasiIso (limitRestriction (localNerveSystem R A) (refineIncl R A P h)) :=
    hcof A.directed (refineBase R A P h).directed _ (refineIncl_cofinal R A P h) _
  unfold comparison localSteenrod
  infer_instance

end Comparison

#print axioms fixed
#print axioms comparison_quasiIso

end ImplicitAtlas.Full.SA.ChangeTrivializationFix
end
