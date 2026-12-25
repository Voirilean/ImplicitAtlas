import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.DR.CompactDual.Gamma

/-!
# Pardon, Lemma A.9.12: the chain-level duality `C_•(X; Hom(F,M)) ≅ Hom((A.9.17), M)`

arXiv:1309.2370v6, p. 135.  On one partition the nerve chains with coefficients in the dual local
system are dual to the Čech cochains with frame-constant coefficients; the two boundaries are
adjoint and pushforward of chains is adjoint to pullback of cochains.  Assembling over chains of
refinements identifies the derived inverse limit with the Hom complex out of the homotopy colimit.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped DirectSum Classical

noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.ChainDuality

set_option maxHeartbeats 1000000

/-- The `Θ` conjunct of `SA.LemmaA912Statement`, for every descent datum. -/
def Statement : Prop :=
  ∀ {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (S : SA.DualSetup F M),
    DR.finiteLocalSheaf F →
      ∃ Θ : SA.localSteenrod R S.B ≅ DR.derivedDual (SA.complex917 S.B S.frames) M,
        SA.IsChainDuality S Θ.hom ∧ ∀ Φ, SA.IsChainDuality S Φ → Φ = Θ.hom

open SA SA.Hocolim

variable {R : Type} [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
  {F : HA.CompactModule R X} {M : ModuleCat.{0} R} (S : SA.DualSetup F M)

/-! ## Germ pairing and change of chart -/

theorem germ_change (a b : ↥S.B.base.parts) (y : X) (ha : y ∈ closure a.val)
    (hb : y ∈ closure b.val) (h : (closure a.val ∩ closure b.val).Nonempty) (m : S.B.model a) :
    germPair F M S.B S.θ S.ev b y hb ((S.B.change a b h).hom m) =
      germPair F M S.B S.θ S.ev a y ha m := by
  rw [show S.B.change a b h = ((S.B.chart a).coord y ha).symm ≪≫ (S.B.chart b).coord y hb from
    S.B.change_at a b y ha hb]
  have e : ((S.B.chart b).coord y hb).inv
      ((((S.B.chart a).coord y ha).symm ≪≫ (S.B.chart b).coord y hb).hom m) =
      ((S.B.chart a).coord y ha).inv m := by
    rw [Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply, ← ModuleCat.comp_apply _
      ((S.B.chart b).coord y hb).inv, Iso.hom_inv_id]
    rfl
  unfold germPair
  simp only [LinearMap.comp_apply]
  exact congrArg (fun w => (S.ev y) ((HA.aroundStalkMap S.θ.hom {y}).hom w)) e

theorem germ_eqToHom (b b' : ↥S.B.base.parts) (e : b = b') (y : X) (hb : y ∈ closure b.val)
    (hb' : y ∈ closure b'.val) (m : S.B.model b) :
    germPair F M S.B S.θ S.ev b' y hb' ((eqToHom (congrArg S.B.model e)).hom m) =
      germPair F M S.B S.θ S.ev b y hb m := by
  subst e
  rfl

theorem germ_bijective (b : ↥S.B.base.parts) (y : X) (hb : y ∈ closure b.val) :
    Function.Bijective (germPair F M S.B S.θ S.ev b y hb) := by
  have h1 : Function.Bijective ((S.B.chart b).coord y hb).inv :=
    ((S.B.chart b).coord y hb).symm.toLinearEquiv.bijective
  have h2 : Function.Bijective (HA.aroundStalkMap S.θ.hom {y}).hom := by
    haveI : IsIso (HA.aroundStalkMap S.θ.hom {y}) := by
      refine ⟨HA.aroundStalkMap S.θ.inv {y}, ?_, ?_⟩
      · rw [← HA.aroundStalkMap_comp, Iso.hom_inv_id, HA.aroundStalkMap_id]
      · rw [← HA.aroundStalkMap_comp, Iso.inv_hom_id, HA.aroundStalkMap_id]
    exact (asIso (HA.aroundStalkMap S.θ.hom {y})).toLinearEquiv.bijective
  exact (S.ev y).bijective.comp (h2.comp h1)

/-! ## The pairing on a face -/

/-- The dual coefficient of the block `b`, paired with constant sections on `K` at `y`. -/
def pairK (b : ↥S.B.base.parts) (K : KSet X) (hK : K.1 ⊆ closure b.val) (y : X) (hy : y ∈ K.1) :
    S.B.model b →ₗ[R] (↥(S.frames.sections K) →ₗ[R] M) :=
  (LinearMap.lcomp R M
    ((DR.sectionValue F K y hy).comp (S.frames.sections K).subtype)).comp
    (germPair F M S.B S.θ S.ev b y (hK hy))

theorem pairK_apply (b : ↥S.B.base.parts) (K : KSet X) (hK : K.1 ⊆ closure b.val) (y : X)
    (hy : y ∈ K.1) (m : S.B.model b) (z : ↥(S.frames.sections K)) :
    pairK S b K hK y hy m z =
      germPair F M S.B S.θ S.ev b y (hK hy) m (DR.sectionValue F K y hy z.val) := rfl

theorem pairK_indep (b : ↥S.B.base.parts) (K : KSet X) (hK : K.1 ⊆ closure b.val) (y y' : X)
    (hy : y ∈ K.1) (hy' : y' ∈ K.1) : pairK S b K hK y hy = pairK S b K hK y' hy' := by
  refine LinearMap.ext fun m => LinearMap.ext fun z => ?_
  have e := z.property b y y' hy hy' (hK hy) (hK hy')
  set w := (S.frames b).fiber y (hK hy) (DR.sectionValue F K y hy z.val) with hw
  have e1 : DR.sectionValue F K y hy z.val = ((S.frames b).fiber y (hK hy)).symm w := by
    rw [hw, LinearEquiv.symm_apply_apply]
  have e2 : DR.sectionValue F K y' hy' z.val = ((S.frames b).fiber y' (hK hy')).symm w := by
    rw [e, LinearEquiv.symm_apply_apply]
  rw [pairK_apply, pairK_apply, e1, e2]
  exact S.adapted b y y' (hK hy) (hK hy') m w

theorem sectionValue_bijective (b : ↥S.B.base.parts) (K : KSet X) (hK : K.1 ⊆ closure b.val)
    (y : X) (hy : y ∈ K.1) : Function.Bijective
      ((DR.sectionValue F K y hy).comp (S.frames.sections K).subtype) := by
  constructor
  · intro z z' h
    apply Subtype.ext
    apply ((S.frames b).coord K hK).injective
    ext p : 1
    have key : ∀ t : ↥(S.frames.sections K), (S.frames b).coord K hK t.val p =
        (S.frames b).fiber y (hK hy) (DR.sectionValue F K y hy t.val) := by
      intro t
      have e := DR.Frame.fiber_section (S.frames b) K hK t.val p.val p.property
      exact e.symm.trans (t.property b p.val y p.property hy (hK p.property) (hK hy))
    rw [key z, key z']
    exact congrArg _ h
  · intro s
    set w := (S.frames b).fiber y (hK hy) s with hw
    set z0 := ((S.frames b).coord K hK).symm (LocallyConstant.const _ w) with hz0
    have hfib : ∀ (p : X) (hp : p ∈ K.1),
        (S.frames b).fiber p (hK hp) (DR.sectionValue F K p hp z0) = w := by
      intro p hp
      rw [DR.Frame.fiber_section (S.frames b) K hK z0 p hp, hz0, LinearEquiv.apply_symm_apply]
      rfl
    have hmem : z0 ∈ S.frames.sections K := by
      intro v x x' hx hx' u u'
      have key : ∀ (p : X) (hp : p ∈ K.1) (up : p ∈ closure v.val),
          (S.frames v).fiber p up (DR.sectionValue F K p hp z0) =
            (S.frames b).change (S.frames v) p (hK hp) up w := by
        intro p hp up
        unfold DR.Frame.change
        rw [LinearEquiv.trans_apply, ← hfib p hp, LinearEquiv.symm_apply_apply]
      rw [key x hx u, key x' hx' u', S.descends b v x x' (hK hx) (hK hx') u u']
    refine ⟨⟨z0, hmem⟩, ?_⟩
    apply ((S.frames b).fiber y (hK hy)).injective
    exact hfib y hy

theorem pairK_bijective (b : ↥S.B.base.parts) (K : KSet X) (hK : K.1 ⊆ closure b.val) (y : X)
    (hy : y ∈ K.1) : Function.Bijective (pairK S b K hK y hy) := by
  have hs := sectionValue_bijective S b K hK y hy
  have hg := germ_bijective S b y (hK hy)
  constructor
  · intro m m' h
    apply hg.injective
    refine LinearMap.ext fun t => ?_
    obtain ⟨z, rfl⟩ := hs.surjective t
    exact LinearMap.congr_fun h z
  · intro L
    let e := LinearEquiv.ofBijective _ hs
    obtain ⟨m, hm⟩ := hg.surjective (L.comp e.symm.toLinearMap)
    refine ⟨m, LinearMap.ext fun z => ?_⟩
    change germPair F M S.B S.θ S.ev b y (hK hy) m (e z) = L z
    rw [hm, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-! ## Simplices of the nerve and sets of labels -/

instance labelFinite (P : Pieces X) : Finite (PieceLabel P) :=
  Finite.of_injective (PieceLabel.vertex (P := P)) PieceLabel.vertex_injective

instance labelFintype (P : Pieces X) : Fintype (PieceLabel P) := Fintype.ofFinite _

instance faceFinite (P : Pieces X) (p : ℕ) : Finite (nerveFaces P p) :=
  inferInstanceAs (Finite {T : Finset ↥P.parts //
    T.card = p + 1 ∧ ∃ x : X, ∀ E ∈ T, x ∈ closure E.val})

instance faceFintype (P : Pieces X) (p : ℕ) : Fintype (nerveFaces P p) := Fintype.ofFinite _

theorem mem_image_iff' {α β : Type*} {inst : DecidableEq β} {f : α → β} {s : Finset α} {b : β} :
    b ∈ @Finset.image α β inst f s ↔ ∃ a ∈ s, f a = b := Finset.mem_image

theorem mem_erase_iff' {α : Type*} {inst : DecidableEq α} {a b : α} {s : Finset α} :
    a ∈ @Finset.erase α inst s b ↔ a ≠ b ∧ a ∈ s := Finset.mem_erase

/-- The labels of the vertices of a simplex. -/
def labels {P : Pieces X} {p : ℕ} (T : nerveFaces P p) : Finset (PieceLabel P) :=
  Finset.univ.filter fun w => w.vertex ∈ T.val

theorem mem_labels {P : Pieces X} {p : ℕ} (T : nerveFaces P p) (w : PieceLabel P) :
    w ∈ labels T ↔ w.vertex ∈ T.val := by
  simp [labels]

theorem vertex_nonempty {P : Pieces X} {p : ℕ} (T : nerveFaces P p) (v : ↥P.parts)
    (hv : v ∈ T.val) : v.val.Nonempty := by
  obtain ⟨x, hx⟩ := T.2.2
  exact closure_nonempty_iff.mp ⟨x, hx v hv⟩

theorem image_labels {P : Pieces X} {p : ℕ} (T : nerveFaces P p) :
    (labels T).image PieceLabel.vertex = T.val := by
  ext v
  rw [Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact (mem_labels T w).mp hw
  · intro hv
    exact ⟨⟨v, vertex_nonempty T v hv⟩, (mem_labels T _).mpr hv, rfl⟩

theorem card_labels {P : Pieces X} {p : ℕ} (T : nerveFaces P p) : (labels T).card = p + 1 := by
  rw [← Finset.card_image_of_injective _ PieceLabel.vertex_injective, image_labels]
  exact T.2.1

/-- The labels of a simplex, as an index of the Čech column. -/
def lab {P : Pieces X} {p : ℕ} (T : nerveFaces P p) :
    {U : Finset (PieceLabel P) // U.card = p + 1} := ⟨labels T, card_labels T⟩

theorem face_point {P : Pieces X} {p : ℕ} (T : nerveFaces P p) :
    ∃ x, x ∈ (pieceFace P (lab T).val).1 := by
  obtain ⟨x, hx⟩ := T.2.2
  exact ⟨x, (mem_pieceFace P _ x).mpr fun w hw => hx _ ((mem_labels T w).mp hw)⟩

theorem lab_nerveFace {P : Pieces X} {p : ℕ} (U : {U : Finset (PieceLabel P) // U.card = p + 1})
    (x : X) (hx : x ∈ (pieceFace P U.val).1) : lab (nerveFace P U x hx) = U := by
  apply Subtype.ext
  refine Finset.ext fun w => ?_
  change w ∈ labels (nerveFace P U x hx) ↔ w ∈ U.val
  rw [mem_labels]
  constructor
  · intro h
    obtain ⟨w', hw', e⟩ := mem_image_iff'.mp h
    rwa [← PieceLabel.vertex_injective e]
  · exact fun h => mem_image_iff'.mpr ⟨w, h, rfl⟩

theorem nerveFace_lab {P : Pieces X} {p : ℕ} (T : nerveFaces P p) (x : X)
    (hx : x ∈ (pieceFace P (lab T).val).1) : nerveFace P (lab T) x hx = T := by
  apply Subtype.ext
  refine Finset.ext fun v => ?_
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_image_iff'.mp h
    exact (mem_labels T w).mp hw
  · intro hv
    exact mem_image_iff'.mpr ⟨⟨v, vertex_nonempty T v hv⟩, (mem_labels T _).mpr hv, rfl⟩

theorem lab_injective {P : Pieces X} {p : ℕ} :
    Function.Injective (lab (P := P) (p := p)) := by
  intro T T' h
  apply Subtype.ext
  rw [← image_labels T, ← image_labels T']
  exact congrArg (fun U => U.val.image PieceLabel.vertex) h

/-! ## The pairing on one partition -/

/-- Frame-constant Čech cochains of degree `p`, with coefficients in degree zero. -/
abbrev Faces (P : S.B.Refines) (p : ℕ) : Type :=
  ∀ U : {U : Finset (PieceLabel P.val) // U.card = p + 1},
    ↥(S.frames.sections (pieceFace P.val U.val))

theorem face_subset (P : S.B.Refines) {p : ℕ} (T : nerveFaces P.val p) :
    (pieceFace P.val (lab T).val).1 ⊆ closure (S.B.key P (transportMin T)).val := by
  intro x hx
  have hmin : transportMin T ∈ T.val := transportMin_mem T
  exact S.B.incl P (transportMin T)
    ((mem_pieceFace P.val _ x).mp hx ⟨transportMin T, vertex_nonempty T _ hmin⟩
      ((mem_labels T _).mpr hmin))

/-- The pairing of one simplex. -/
def pairT (P : S.B.Refines) (p : ℕ) (T : nerveFaces P.val p) :
    ↥((S.B.transport P).fiber (transportMin T)) →ₗ[R] (Faces S P p →ₗ[R] M) :=
  (LinearMap.lcomp R M (LinearMap.proj (lab T))).comp
    (pairK S (S.B.key P (transportMin T)) (pieceFace P.val (lab T).val) (face_subset S P T)
      (face_point T).choose (face_point T).choose_spec)

theorem pairT_apply (P : S.B.Refines) (p : ℕ) (T : nerveFaces P.val p)
    (m : ↥((S.B.transport P).fiber (transportMin T))) (w : Faces S P p) (y : X)
    (hy : y ∈ (pieceFace P.val (lab T).val).1) :
    pairT S P p T m w =
      germPair F M S.B S.θ S.ev (S.B.key P (transportMin T)) y (face_subset S P T hy) m
        (DR.sectionValue F _ y hy (w (lab T)).val) := by
  have e := pairK_indep S (S.B.key P (transportMin T)) (pieceFace P.val (lab T).val)
    (face_subset S P T) (face_point T).choose y (face_point T).choose_spec hy
  exact LinearMap.congr_fun (LinearMap.congr_fun e m) (w (lab T))

/-- The pairing of chains with frame-constant cochains. -/
def pairP (P : S.B.Refines) (p : ℕ) :
    transportGroup R (S.B.transport P) p →ₗ[R] (Faces S P p →ₗ[R] M) :=
  DirectSum.toModule R (nerveFaces P.val p) (Faces S P p →ₗ[R] M) (pairT S P p)

theorem pairP_lof (P : S.B.Refines) (p : ℕ) (T : nerveFaces P.val p)
    (m : ↥((S.B.transport P).fiber (transportMin T))) :
    pairP S P p (DirectSum.lof R (nerveFaces P.val p)
      (fun T => ↥((S.B.transport P).fiber (transportMin T))) T m) = pairT S P p T m :=
  DirectSum.toModule_lof _ _ _

theorem sections_eq_zero (P : S.B.Refines) {p : ℕ}
    (U : {U : Finset (PieceLabel P.val) // U.card = p + 1})
    (hU : ¬ ∃ x, x ∈ (pieceFace P.val U.val).1)
    (z : ↥(S.frames.sections (pieceFace P.val U.val))) : z = 0 := by
  obtain ⟨v, hv⟩ : U.val.Nonempty := Finset.card_pos.mp (by rw [U.property]; omega)
  have hsub : (pieceFace P.val U.val).1 ⊆ closure (S.B.key P v.vertex).val := fun x hx =>
    S.B.incl P v.vertex ((mem_pieceFace P.val _ x).mp hx v hv)
  haveI : IsEmpty ↥(pieceFace P.val U.val).1 := ⟨fun x => hU ⟨x.val, x.property⟩⟩
  apply Subtype.ext
  apply ((S.frames (S.B.key P v.vertex)).coord _ hsub).injective
  ext x
  exact isEmptyElim x

theorem pairP_bijective (P : S.B.Refines) (p : ℕ) : Function.Bijective (pairP S P p) := by
  have single_other : ∀ (T T' : nerveFaces P.val p)
      (z : ↥(S.frames.sections (pieceFace P.val (lab T).val))), T' ≠ T →
      (Pi.single (lab T) z : Faces S P p) (lab T') = 0 := fun T T' z h => by
    rw [Pi.single_eq_of_ne]
    exact fun e => h (lab_injective e)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    refine DirectSum.ext_component R fun T => ?_
    rw [map_zero]
    obtain ⟨y, hy⟩ := face_point T
    change c T = 0
    apply (pairK_bijective S (S.B.key P (transportMin T)) _ (face_subset S P T) y hy).injective
    rw [map_zero]
    refine LinearMap.ext fun z => ?_
    have total : pairP S P p c = ∑ T', pairT S P p T' (c T') := by
      conv_lhs => rw [← DirectSum.sum_univ_of c]
      rw [map_sum]
      exact Finset.sum_congr rfl fun T' _ => pairP_lof S P p T' (c T')
    have h0 := LinearMap.congr_fun (total.symm.trans hc) (Pi.single (lab T) z)
    rw [LinearMap.sum_apply, Finset.sum_eq_single T] at h0
    · rw [pairT_apply S P p T (c T) _ y hy, Pi.single_eq_same] at h0
      exact h0
    · intro T' _ hne
      obtain ⟨y', hy'⟩ := face_point T'
      rw [pairT_apply S P p T' (c T') _ y' hy', single_other T T' z hne]
      simp only [ZeroMemClass.coe_zero, map_zero]
    · exact fun h => absurd (Finset.mem_univ T) h
  · intro L
    have ex : ∀ T : nerveFaces P.val p, ∃ m : ↥((S.B.transport P).fiber (transportMin T)),
        ∀ w : Faces S P p, pairT S P p T m w = L (Pi.single (lab T) (w (lab T))) := by
      intro T
      obtain ⟨y, hy⟩ := face_point T
      obtain ⟨m, hm⟩ := (pairK_bijective S (S.B.key P (transportMin T)) _
        (face_subset S P T) y hy).surjective (L.comp (LinearMap.single R
          (fun U : {U : Finset (PieceLabel P.val) // U.card = p + 1} =>
            ↥(S.frames.sections (pieceFace P.val U.val))) (lab T)))
      refine ⟨m, fun w => ?_⟩
      rw [pairT_apply S P p T m w y hy]
      exact LinearMap.congr_fun hm (w (lab T))
    choose m hm using ex
    refine ⟨∑ T, DirectSum.lof R (nerveFaces P.val p)
      (fun T => ↥((S.B.transport P).fiber (transportMin T))) T (m T), LinearMap.ext fun w => ?_⟩
    rw [map_sum, LinearMap.sum_apply]
    have e1 : ∀ T ∈ Finset.univ, (pairP S P p (DirectSum.lof R (nerveFaces P.val p)
        (fun T => ↥((S.B.transport P).fiber (transportMin T))) T (m T))) w =
        L (Pi.single (lab T) (w (lab T))) := fun T _ => by rw [pairP_lof]; exact hm T w
    rw [Finset.sum_congr rfl e1]
    have e2 : L w = ∑ U, L (Pi.single U (w U)) := by
      rw [← map_sum, Finset.univ_sum_single]
    rw [e2, ← Finset.sum_image (f := fun U => L (Pi.single U (w U)))
      (g := fun T : nerveFaces P.val p => lab T) (s := Finset.univ)
      (fun a _ b _ h => lab_injective h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun U _ hU => ?_
    have he : ¬ ∃ x, x ∈ (pieceFace P.val U.val).1 := by
      rintro ⟨x, hx⟩
      exact hU (Finset.mem_image.mpr ⟨nerveFace P.val U x hx, Finset.mem_univ _,
        lab_nerveFace U x hx⟩)
    rw [sections_eq_zero S P U he (w U), Pi.single_zero, map_zero]

/-- On a single face the pairing is the germ of the corresponding coefficient. -/
theorem pairP_single (P : S.B.Refines) (p : ℕ) (g : transportGroup R (S.B.transport P) p)
    (U : {U : Finset (PieceLabel P.val) // U.card = p + 1}) (y : X)
    (hy : y ∈ (pieceFace P.val U.val).1)
    (z : ↥(S.frames.sections (pieceFace P.val U.val))) :
    pairP S P p g (Pi.single U z) =
      germPair F M S.B S.θ S.ev (S.B.key P (transportMin (nerveFace P.val U y hy))) y
        (S.B.incl P _ (mem_nerveFace_min P.val U y hy))
        (g (nerveFace P.val U y hy)) (DR.sectionValue F _ y hy z.val) := by
  set T := nerveFace P.val U y hy with hT
  have hU : lab T = U := lab_nerveFace U y hy
  have total : pairP S P p g = ∑ T', pairT S P p T' (g T') := by
    conv_lhs => rw [← DirectSum.sum_univ_of g]
    rw [map_sum]
    exact Finset.sum_congr rfl fun T' _ => pairP_lof S P p T' (g T')
  rw [total, LinearMap.sum_apply, Finset.sum_eq_single T]
  · have hyT : y ∈ (pieceFace P.val (lab T).val).1 := by rw [hU]; exact hy
    rw [pairT_apply S P p T (g T) _ y hyT]
    have key : ∀ (V : {V : Finset (PieceLabel P.val) // V.card = p + 1}) (hV : V = U)
        (hyV : y ∈ (pieceFace P.val V.val).1),
        DR.sectionValue F _ y hyV ((Pi.single U z : Faces S P p) V).val =
          DR.sectionValue F _ y hy z.val := by
      intro V hV hyV
      subst hV
      rw [Pi.single_eq_same]
    exact congrArg _ (key (lab T) hU hyT)
  · intro T' _ hne
    obtain ⟨y', hy'⟩ := face_point T'
    have hne' : lab T' ≠ U := fun e => hne (lab_injective (e.trans hU.symm))
    rw [pairT_apply S P p T' (g T') _ y' hy', Pi.single_eq_of_ne hne']
    simp only [ZeroMemClass.coe_zero, map_zero]
  · exact fun h => absurd (Finset.mem_univ T) h

/-! ## The two adjunctions on one partition -/

/-- The Čech differential of frame-constant cochains. -/
def delta (P : S.B.Refines) (p : ℕ) (w : Faces S P p) : Faces S P (p + 1) := fun U =>
  ∑ a : ↥U.val, faceSign R U.val a.val •
    (S.frames.Fpre.res (pieceFace P.val (U.val.erase a.val)) (pieceFace P.val U.val)
      (pieceFace_mono P.val _ _ (Finset.erase_subset _ _))).hom
      (w ⟨U.val.erase a.val, by
        rw [Finset.card_erase_of_mem a.property, U.property]; rfl⟩)

/-- The boundary of chains is adjoint to the Čech differential. -/
theorem pairP_boundary (P : S.B.Refines) (p : ℕ)
    (g : transportGroup R (S.B.transport P) (p + 1)) (w : Faces S P p) :
    pairP S P p (transportBoundary R (S.B.transport P) p g) w =
      pairP S P (p + 1) g (delta S P p w) := by
  letI := nerveOrder P.val
  induction g using DirectSum.induction_on with
  | H_zero => simp only [map_zero, LinearMap.zero_apply]
  | H_plus a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | H_basic T x =>
    rw [← DirectSum.lof_eq_of R, transportBoundary_lof, pairP_lof, map_sum,
      LinearMap.sum_apply]
    obtain ⟨y, hy⟩ := face_point T
    rw [pairT_apply S P (p + 1) T x _ y hy]
    have hsum : DR.sectionValue F _ y hy (delta S P p w (lab T)).val =
        ∑ a : ↥(labels T), faceSign R (labels T) a.val •
          DR.sectionValue F _ y
            (pieceFace_mono P.val ((labels T).erase a.val) (labels T)
              (Finset.erase_subset _ _) hy)
            (w ⟨(labels T).erase a.val, by
              rw [Finset.card_erase_of_mem a.property, card_labels]; rfl⟩).val := by
      change DR.sectionValue F _ y hy ((S.frames.sections _).subtype
        (∑ a : ↥(labels T), _)) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, map_smul]
      exact congrArg _ (DR.Frames.sectionValue_res _ _ _ _ y hy)
    rw [hsum, map_sum]
    let e : ↥(labels T) ≃ ↥T.val :=
      { toFun := fun a => ⟨a.val.vertex, (mem_labels T _).mp a.property⟩
        invFun := fun v => ⟨⟨v.val, vertex_nonempty T _ v.property⟩,
          (mem_labels T _).mpr v.property⟩
        left_inv := fun a => Subtype.ext (PieceLabel.vertex_injective rfl)
        right_inv := fun v => rfl }
    refine (Fintype.sum_equiv e _ _ fun a => ?_).symm
    have hsign : faceSign R (labels T) a.val = faceSign R T.val (e a).val := by
      unfold faceSign
      congr 1
      refine Finset.card_bij (fun b _ => b.vertex) ?_ ?_ ?_
      · intro b hb
        rw [Finset.mem_filter] at hb ⊢
        exact ⟨(mem_labels T _).mp hb.1, hb.2⟩
      · intro b _ c _ h
        exact PieceLabel.vertex_injective h
      · intro v hv
        rw [Finset.mem_filter] at hv
        exact ⟨⟨v, vertex_nonempty T v hv.1⟩,
          Finset.mem_filter.mpr ⟨(mem_labels T _).mpr hv.1, hv.2⟩, rfl⟩
    have hlab : (lab (nerveDelete T (e a))).val = (labels T).erase a.val := by
      ext w'
      change w' ∈ labels (nerveDelete T (e a)) ↔ _
      rw [mem_labels, Finset.mem_erase, mem_labels]
      constructor
      · intro h
        have h' := mem_erase_iff'.mp h
        exact ⟨fun e' => h'.1 (congrArg PieceLabel.vertex e'), h'.2⟩
      · intro h
        exact mem_erase_iff'.mpr ⟨fun e' => h.1 (PieceLabel.vertex_injective e'), h.2⟩
    have hy' : y ∈ (pieceFace P.val (lab (nerveDelete T (e a))).val).1 := by
      rw [hlab]
      exact pieceFace_mono P.val _ _ (Finset.erase_subset _ _) hy
    rw [map_smul (pairP S P p), LinearMap.smul_apply, pairP_lof,
      pairT_apply S P p _ _ w y hy', hsign, map_smul]
    refine congrArg _ ?_
    have key : ∀ (V : {V : Finset (PieceLabel P.val) // V.card = p + 1})
        (W : {V : Finset (PieceLabel P.val) // V.card = p + 1}) (hVW : V = W)
        (hV : y ∈ (pieceFace P.val V.val).1) (hW : y ∈ (pieceFace P.val W.val).1),
        DR.sectionValue F _ y hV (w V).val = DR.sectionValue F _ y hW (w W).val := by
      intro V W hVW hV hW
      subst hVW
      rfl
    have hW : y ∈ (pieceFace P.val ((labels T).erase a.val)).1 :=
      pieceFace_mono P.val _ _ (Finset.erase_subset _ _) hy
    rw [key (lab (nerveDelete T (e a))) ⟨(labels T).erase a.val, by
      rw [Finset.card_erase_of_mem a.property, card_labels]; rfl⟩ (Subtype.ext hlab) hy' hW]
    have hmin : y ∈ closure (S.B.key P (transportMin T)).val := face_subset S P T hy
    exact (LinearMap.congr_fun (germ_change S (S.B.key P (transportMin T))
      (S.B.key P (transportMin (nerveDelete T (e a)))) y hmin
      (face_subset S P _ hy') _ x) _).symm

/-- Pullback of frame-constant cochains to a refinement. -/
def pull (P Q : S.B.Refines) (h : P ≤ Q) (p : ℕ) (w : Faces S P p) : Faces S Q p := fun U =>
  if e : (U.val.image (PieceLabel.coarse (show P.val ≤ Q.val from h))).card = p + 1 then
    pullSign (PieceLabel.coarse (show P.val ≤ Q.val from h)) U.val •
      (S.frames.Fpre.res _ (pieceFace Q.val U.val)
        (pieceFace_coarse (show P.val ≤ Q.val from h) U.val)).hom (w ⟨_, e⟩)
  else 0

/-- Pushforward of chains is adjoint to pullback of cochains. -/
theorem pairP_push (P Q : S.B.Refines) (h : P ≤ Q) (p : ℕ)
    (g : transportGroup R (S.B.transport Q) p) (w : Faces S P p) :
    pairP S P p (transportPush R (S.B.step h) p g) w = pairP S Q p g (pull S P Q h p w) := by
  letI := nerveOrder P.val
  letI := nerveOrder Q.val
  have hPQ : P.val ≤ Q.val := h
  induction g using DirectSum.induction_on with
  | H_zero => simp only [map_zero, LinearMap.zero_apply]
  | H_plus a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | H_basic T x =>
    rw [← DirectSum.lof_eq_of R, pairP_lof]
    obtain ⟨y, hy⟩ := face_point T
    rw [pairT_apply S Q p T x _ y hy]
    set arrow := NerveArrow.refine hPQ with harrow
    have hvert : ∀ v : PieceLabel Q.val,
        (PieceLabel.coarse hPQ v).vertex = arrow.vertex v.vertex := fun v => rfl
    have himage : ((labels T).image (PieceLabel.coarse hPQ)).image PieceLabel.vertex =
        T.val.image arrow.vertex := by
      rw [← image_labels T, Finset.image_image, Finset.image_image]
      rfl
    have hcard : ((labels T).image (PieceLabel.coarse hPQ)).card =
        (T.val.image arrow.vertex).card := by
      rw [← himage, Finset.card_image_of_injective _ PieceLabel.vertex_injective]
    by_cases hinj : Set.InjOn arrow.vertex T.val
    swap
    · rw [transportPush_collapsed R (S.B.step h) p T x hinj, map_zero, LinearMap.zero_apply]
      have hne : ¬ ((lab T).val.image (PieceLabel.coarse hPQ)).card = p + 1 := by
        intro e
        change ((labels T).image (PieceLabel.coarse hPQ)).card = p + 1 at e
        exact hinj (Finset.card_image_iff.mp ((hcard.symm.trans e).trans T.2.1.symm))
      have h0 : pull S P Q h p w (lab T) = 0 := dif_neg hne
      rw [h0]
      simp only [ZeroMemClass.coe_zero, map_zero]
    · rw [transportPush_lof R (S.B.step h) p T x hinj, map_smul, LinearMap.smul_apply,
        pairP_lof]
      set T' := arrow.imageFace T hinj with hT'
      have himg : (labels T).image (PieceLabel.coarse hPQ) = labels T' := by
        apply Finset.image_injective PieceLabel.vertex_injective
        rw [himage, image_labels]
        exact Finset.ext fun v => ⟨fun hv => mem_image_iff'.mpr (mem_image_iff'.mp hv),
          fun hv => mem_image_iff'.mpr (mem_image_iff'.mp hv)⟩
      have e : ((lab T).val.image (PieceLabel.coarse hPQ)).card = p + 1 := by
        change ((labels T).image (PieceLabel.coarse hPQ)).card = p + 1
        rw [himg, card_labels]
      have hyP : y ∈ (pieceFace P.val (lab T').val).1 := by
        have := pieceFace_coarse hPQ (labels T) hy
        rwa [himg] at this
      have hsign : pullSign (PieceLabel.coarse hPQ) (labels T) = pullSign arrow.vertex T.val := by
        unfold pullSign inversions
        congr 1
        refine Finset.card_bij (fun ab _ => (ab.1.vertex, ab.2.vertex)) ?_ ?_ ?_
        · intro ab hab
          rw [Finset.mem_filter, Finset.mem_product] at hab ⊢
          exact ⟨⟨(mem_labels T _).mp hab.1.1, (mem_labels T _).mp hab.1.2⟩, hab.2⟩
        · intro a _ b _ e'
          rw [Prod.mk.injEq] at e'
          exact Prod.ext (PieceLabel.vertex_injective e'.1) (PieceLabel.vertex_injective e'.2)
        · intro c hc
          rw [Finset.mem_filter, Finset.mem_product] at hc
          refine ⟨(⟨c.1, vertex_nonempty T _ hc.1.1⟩, ⟨c.2, vertex_nonempty T _ hc.1.2⟩), ?_, rfl⟩
          rw [Finset.mem_filter, Finset.mem_product]
          exact ⟨⟨(mem_labels T _).mpr hc.1.1, (mem_labels T _).mpr hc.1.2⟩, hc.2⟩
      have h1 : pull S P Q h p w (lab T) = pullSign (PieceLabel.coarse hPQ) (labels T) •
          (S.frames.Fpre.res _ (pieceFace Q.val (lab T).val)
            (pieceFace_coarse hPQ (lab T).val)).hom (w ⟨_, e⟩) := dif_pos e
      have h2 : DR.sectionValue F _ y hy (pull S P Q h p w (lab T)).val =
          pullSign arrow.vertex T.val • DR.sectionValue F _ y hyP (w (lab T')).val := by
        rw [h1, hsign]
        change DR.sectionValue F _ y hy ((S.frames.sections _).subtype
          (pullSign arrow.vertex T.val • _)) = _
        rw [map_zsmul, map_zsmul]
        refine congrArg _ ?_
        refine (DR.Frames.sectionValue_res _ _ _ _ y hy).trans ?_
        have key : ∀ (V W : {V : Finset (PieceLabel P.val) // V.card = p + 1}) (hVW : V = W)
            (hV : y ∈ (pieceFace P.val V.val).1) (hW : y ∈ (pieceFace P.val W.val).1),
            DR.sectionValue F _ y hV (w V).val = DR.sectionValue F _ y hW (w W).val := by
          intro V W hVW hV hW
          subst hVW
          rfl
        exact key ⟨_, e⟩ (lab T') (Subtype.ext himg) _ hyP
      rw [h2, pairT_apply S P p T' _ w y hyP, map_zsmul,
        Int.cast_smul_eq_zsmul R (pullSign arrow.vertex T.val)]
      refine congrArg _ ?_
      have hmin : transportMin T ∈ T.val := transportMin_mem T
      have hne := vertex_nonempty T _ hmin
      have hyQ : y ∈ closure (transportMin T).val :=
        (mem_pieceFace Q.val _ y).mp hy ⟨transportMin T, hne⟩ ((mem_labels T _).mpr hmin)
      have hya : y ∈ closure (S.B.key P (arrow.vertex (transportMin T))).val :=
        S.B.incl P _ (closure_mono (Pieces.subset_coarseOf hPQ _) hyQ)
      have hyk : y ∈ closure (S.B.key Q (transportMin T)).val := S.B.incl Q _ hyQ
      have e3 : germPair F M S.B S.θ S.ev (S.B.key P (arrow.vertex (transportMin T))) y hya
          (((S.B.step h).app (transportMin T)).hom x) =
          germPair F M S.B S.θ S.ev (S.B.key Q (transportMin T)) y hyk x := by
        rw [S.B.step_app h (transportMin T) hne]
        exact germ_eqToHom S _ _ (S.B.key_refine h (transportMin T) hne) y hyk hya x
      refine LinearMap.congr_fun ?_ _
      refine Eq.trans ?_ e3
      exact germ_change S (S.B.key P (arrow.vertex (transportMin T)))
        (S.B.key P (transportMin T')) y hya (face_subset S P T' hyP) _ _

/-! ## The pairing in all degrees -/

open ImplicitAtlas.Full.DR.CompactDual.Gamma (castX eq_zero_of_isZero)

/-- Chains of degree `-p`, as a direct sum over simplices. -/
def chainRead (P : S.B.Refines) (m : ℤ) (p : ℕ) (h : m = -(p : ℤ)) :
    ↥((transportComplex R (S.B.transport P)).X m) →ₗ[R] transportGroup R (S.B.transport P) p :=
  (transportCoef (S.B.transport P) p).comp
    ((transportComplex R (S.B.transport P)).XIsoOfEq h).hom.hom

theorem transportCoef_bijective (P : S.B.Refines) (p : ℕ) :
    Function.Bijective (transportCoef (S.B.transport P) p) := by
  cases p <;> exact Function.bijective_id

theorem chainRead_bijective (P : S.B.Refines) (m : ℤ) (p : ℕ) (h : m = -(p : ℤ)) :
    Function.Bijective (chainRead S P m p h) :=
  (transportCoef_bijective S P p).comp
    ((transportComplex R (S.B.transport P)).XIsoOfEq h).toLinearEquiv.bijective

/-- Degree zero of a Čech column. -/
def colRead (P : S.B.Refines) (p : ℕ) (j : ℤ) (hj : j - (p : ℤ) = 0) :
    (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p (j - (p : ℤ)) →ₗ[R] Faces S P p :=
  LinearMap.pi fun U =>
    ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (S.frames.Fpre.obj (pieceFace P.val U.val)) (j - (p : ℤ)) hj).hom.hom).comp
      (LinearMap.proj U)

theorem colRead_bijective (P : S.B.Refines) (p : ℕ) (j : ℤ) (hj : j - (p : ℤ) = 0) :
    Function.Bijective (colRead S P p j hj) := by
  have h : ∀ U : {U : Finset (PieceLabel P.val) // U.card = p + 1}, Function.Bijective
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (S.frames.Fpre.obj (pieceFace P.val U.val)) (j - (p : ℤ)) hj).hom :=
    fun U => (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (S.frames.Fpre.obj (pieceFace P.val U.val)) (j - (p : ℤ)) hj).toLinearEquiv.bijective
  constructor
  · intro a b e
    funext U
    exact (h U).injective (congrFun e U)
  · intro w
    choose y hy using fun U => (h U).surjective (w U)
    exact ⟨y, funext hy⟩

/-- Chains of degree `m` paired with cochains of degree `-m` on one partition. -/
def levelPair (P : S.B.Refines) (m j : ℤ) (hj : j = -m) :
    ↥((transportComplex R (S.B.transport P)).X m) →ₗ[R]
      ((partSys (RigidCech.singleK S.frames.Fpre) P.val).Cochains j →ₗ[R] M) where
  toFun c := DirectSum.toModule R ℕ M fun p =>
    if h : m = -(p : ℤ) then
      (pairP S P p (chainRead S P m p h c)).comp (colRead S P p j (by omega))
    else 0
  map_add' c c' := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
    simp only [LinearMap.add_comp, LinearMap.comp_apply, LinearMap.add_apply,
      DirectSum.toModule_lof]
    split_ifs
    · simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply]
    · simp only [LinearMap.zero_apply, add_zero]
  map_smul' r c := by
    refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
    simp only [RingHom.id_apply, LinearMap.smul_comp, LinearMap.comp_apply,
      LinearMap.smul_apply, DirectSum.toModule_lof]
    split_ifs
    · simp only [map_smul, LinearMap.comp_apply, LinearMap.smul_apply]
    · simp only [LinearMap.zero_apply, smul_zero]

theorem levelPair_pos (P : S.B.Refines) (m j : ℤ) (hj : j = -m)
    (c : ↥((transportComplex R (S.B.transport P)).X m)) (p : ℕ) (h : m = -(p : ℤ))
    (y : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p (j - (p : ℤ))) :
    levelPair S P m j hj c (DirectSum.lof R ℕ
        (fun p : ℕ => (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p (j - (p : ℤ)))
        p y) =
      pairP S P p (chainRead S P m p h c) (colRead S P p j (by omega) y) := by
  refine (DirectSum.toModule_lof _ _ _).trans ?_
  rw [dif_pos h]
  rfl

theorem levelPair_neg (P : S.B.Refines) (m j : ℤ) (hj : j = -m)
    (c : ↥((transportComplex R (S.B.transport P)).X m)) (p : ℕ) (h : m ≠ -(p : ℤ))
    (y : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p (j - (p : ℤ))) :
    levelPair S P m j hj c (DirectSum.lof R ℕ
        (fun p : ℕ => (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p (j - (p : ℤ)))
        p y) = 0 := by
  refine (DirectSum.toModule_lof _ _ _).trans ?_
  rw [dif_neg h]
  rfl

theorem column_eq_zero (P : S.B.Refines) (p : ℕ) (i : ℤ) (hi : i ≠ 0)
    (y : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p i) : y = 0 := by
  funext U
  exact eq_zero_of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
    (S.frames.Fpre.obj (pieceFace P.val U.val)) i hi) (y U)

theorem levelPair_bijective (P : S.B.Refines) (m j : ℤ) (hj : j = -m) :
    Function.Bijective (levelPair S P m j hj) := by
  by_cases hm : 0 < m
  · haveI := transportComplex_positive R (S.B.transport P) m hm
    have h0 : ∀ v : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Cochains j, v = 0 := by
      intro v
      refine DirectSum.ext_component R fun p => ?_
      rw [map_zero]
      exact column_eq_zero S P p _ (by omega) _
    refine ⟨fun a b _ => Subsingleton.elim _ _, fun L => ⟨0, ?_⟩⟩
    refine LinearMap.ext fun v => ?_
    rw [h0 v, map_zero, map_zero]
  obtain ⟨p, rfl⟩ : ∃ p : ℕ, m = -(p : ℤ) := ⟨(-m).toNat, by omega⟩
  have hjp : j - (p : ℤ) = 0 := by omega
  constructor
  · rw [injective_iff_map_eq_zero]
    intro c hc
    apply (chainRead_bijective S P _ p rfl).injective
    rw [map_zero]
    apply (pairP_bijective S P p).injective
    rw [map_zero]
    refine LinearMap.ext fun w => ?_
    obtain ⟨y, rfl⟩ := (colRead_bijective S P p j hjp).surjective w
    rw [LinearMap.zero_apply, ← levelPair_pos S P _ j hj c p rfl y, hc, LinearMap.zero_apply]
  · intro L
    let e := LinearEquiv.ofBijective _ (colRead_bijective S P p j hjp)
    obtain ⟨c', hc'⟩ := (pairP_bijective S P p).surjective
      ((L.comp (DirectSum.lof R ℕ
        (fun p : ℕ => (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p (j - (p : ℤ)))
        p)).comp e.symm.toLinearMap)
    obtain ⟨c, hc⟩ := (chainRead_bijective S P (-(p : ℤ)) p rfl).surjective c'
    refine ⟨c, DirectSum.linearMap_ext R fun p' => LinearMap.ext fun y => ?_⟩
    simp only [LinearMap.comp_apply]
    by_cases hp : p' = p
    · subst hp
      rw [levelPair_pos S P _ j hj c p' rfl y, hc, hc', LinearMap.comp_apply,
        LinearMap.comp_apply]
      change L (DirectSum.lof R ℕ _ p' (e.symm (e y))) = _
      rw [LinearEquiv.symm_apply_apply]
    · rw [column_eq_zero S P p' _ (by omega) y, map_zero, map_zero, map_zero]

theorem chain_boundary (P : S.B.Refines) (p : ℕ) (m m' : ℤ) (hm : m = -((p + 1 : ℕ) : ℤ))
    (hm' : m' = -(p : ℤ)) (c : ↥((transportComplex R (S.B.transport P)).X m)) :
    chainRead S P m' p hm' ((transportComplex R (S.B.transport P)).d m m' c) =
      transportBoundary R (S.B.transport P) p (chainRead S P m (p + 1) hm c) := by
  subst hm
  subst hm'
  cases p with
  | zero => exact congrArg (fun f => f c) (transportComplex_d_zero R (S.B.transport P))
  | succ p => exact congrArg (fun f => f c) (transportComplex_d_succ R (S.B.transport P) p)

theorem chain_step (P Q : S.B.Refines) (h : P ≤ Q) (p : ℕ) (m : ℤ) (hm : m = -(p : ℤ))
    (c : ↥((transportComplex R (S.B.transport Q)).X m)) :
    chainRead S P m p hm ((transportChainMap R (S.B.step h)).f m c) =
      transportPush R (S.B.step h) p (chainRead S Q m p hm c) := by
  subst hm
  cases p with
  | zero => exact congrArg (fun f => f c) (transportChainMap_degree R (S.B.step h) 0)
  | succ p => exact congrArg (fun f => f c) (transportChainMap_f R (S.B.step h) p)

theorem single_read {A B : ModuleCat.{0} R} (f : A ⟶ B) (i : ℤ) (hi : i = 0)
    (x : ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj A).X i) :
    (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 B i hi).hom
        ((((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map f).f i) x) =
      f ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 A i hi).hom x) := by
  subst hi
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).hom
      ((((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).map f).f 0) x) =
    f ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom x)
  rw [HomologicalComplex.single_map_f_self, ModuleCat.comp_apply, ModuleCat.comp_apply,
    ← ModuleCat.comp_apply _ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).hom,
    Iso.inv_hom_id]
  rfl

theorem colRead_hStep (P : S.B.Refines) (p : ℕ) (j j' : ℤ) (hj : j - (p : ℤ) = 0)
    (e : j - (p : ℤ) = j' - ((p + 1 : ℕ) : ℤ)) (hj' : j' - ((p + 1 : ℕ) : ℤ) = 0)
    (y : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p (j - (p : ℤ))) :
    colRead S P (p + 1) j' hj'
        ((partSys (RigidCech.singleK S.frames.Fpre) P.val).hStep p e y) =
      delta S P p (colRead S P p j hj y) := by
  have key : ∀ (i i' : ℤ) (hi : i = 0) (hi' : i' = 0) (e : i = i')
      (y : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Column p i)
      (U : {U : Finset (PieceLabel P.val) // U.card = p + 1 + 1}),
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (S.frames.Fpre.obj (pieceFace P.val U.val)) i' hi').hom
        ((partSys (RigidCech.singleK S.frames.Fpre) P.val).hStep p e y U) =
      ∑ a : ↥U.val, faceSign R U.val a.val •
        (S.frames.Fpre.res (pieceFace P.val (U.val.erase a.val)) (pieceFace P.val U.val)
          (pieceFace_mono P.val _ _ (Finset.erase_subset _ _))).hom
          ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            (S.frames.Fpre.obj (pieceFace P.val (U.val.erase a.val))) i hi).hom
            (y ⟨U.val.erase a.val, by
              rw [Finset.card_erase_of_mem a.property, U.property]; rfl⟩)) := by
    intro i i' hi hi' e y U
    subst e
    rw [FaceSystem.hStep_rfl]
    change (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
      (S.frames.Fpre.obj (pieceFace P.val U.val)) i hi').hom.hom (∑ a : ↥U.val, _) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    exact congrArg _ (single_read _ i hi _)
  funext U
  exact key _ _ hj hj' e y U

/-- The boundary of chains is adjoint to the differential of the Čech complex. -/
theorem levelPair_d (P : S.B.Refines) (m m' j j' : ℤ) (hm : m + 1 = m') (hj : j = -m')
    (hj' : j' = -m) (c : ↥((transportComplex R (S.B.transport P)).X m))
    (v : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Cochains j) :
    levelPair S P m' j hj ((transportComplex R (S.B.transport P)).d m m' c) v =
      levelPair S P m j' hj' c
        ((partCech (RigidCech.singleK S.frames.Fpre) P.val).d j j' v) := by
  obtain rfl : j' = j + 1 := by omega
  have hd : (partCech (RigidCech.singleK S.frames.Fpre) P.val).d j (j + 1) =
      ModuleCat.ofHom ((partSys (RigidCech.singleK S.frames.Fpre) P.val).cechD j) :=
    (partSys (RigidCech.singleK S.frames.Fpre) P.val).total_d j
  rw [hd]
  change _ = levelPair S P m (j + 1) hj' c
    ((partSys (RigidCech.singleK S.frames.Fpre) P.val).cechD j v)
  induction v using DirectSum.induction_on with
  | H_zero => simp only [map_zero]
  | H_plus a b ha hb => simp only [map_add, ha, hb]
  | H_basic p y =>
    rw [← DirectSum.lof_eq_of R, FaceSystem.cechD_lof, map_add]
    have hv : (partSys (RigidCech.singleK S.frames.Fpre) P.val).vertical p (j - (p : ℤ))
        (j + 1 - (p : ℤ)) y = 0 := by
      funext U
      rw [FaceSystem.vertical_apply]
      have h0 : ((partSys (RigidCech.singleK S.frames.Fpre) P.val).obj U.val).d (j - (p : ℤ))
          (j + 1 - (p : ℤ)) = 0 :=
        HomologicalComplex.single_obj_d _ _ _ _ _
      rw [h0]
      exact smul_zero _
    rw [hv, map_zero, map_zero, add_zero]
    by_cases h : m' = -(p : ℤ)
    · have hm1 : m = -((p + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [levelPair_pos S P m' j hj _ p h, levelPair_pos S P m (j + 1) hj' c (p + 1) hm1,
        chain_boundary S P p m m' hm1 h, pairP_boundary,
        colRead_hStep S P p j (j + 1) (by omega)]
    · have hm1 : m ≠ -((p + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [levelPair_neg S P m' j hj _ p h, levelPair_neg S P m (j + 1) hj' c (p + 1) hm1]

/-- Pushforward of chains is adjoint to pullback of Čech cochains. -/
theorem levelPair_step (P Q : S.B.Refines) (h : P ≤ Q) (m j : ℤ) (hj : j = -m)
    (c : ↥((transportComplex R (S.B.transport Q)).X m))
    (v : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Cochains j) :
    levelPair S P m j hj ((transportChainMap R (S.B.step h)).f m c) v =
      levelPair S Q m j hj c
        ((partStep (RigidCech.singleK S.frames.Fpre) (show P.val ≤ Q.val from h)).f j v) := by
  have hPQ : P.val ≤ Q.val := h
  change _ = levelPair S Q m j hj c
    ((faceDatum (RigidCech.singleK S.frames.Fpre) (pieceFace P.val) (pieceFace_mono P.val)
      (pieceFace Q.val) (pieceFace_mono Q.val) (PieceLabel.coarse hPQ)
      (pieceFace_coarse hPQ)).pullback.f j v)
  induction v using DirectSum.induction_on with
  | H_zero => simp only [map_zero]
  | H_plus a b ha hb => simp only [map_add, ha, hb]
  | H_basic p y =>
    rw [← DirectSum.lof_eq_of R]
    refine Eq.trans ?_ (congrArg (levelPair S Q m j hj c)
      (PullDatum.pullback_lof _ j p y)).symm
    by_cases hm : m = -(p : ℤ)
    swap
    · rw [levelPair_neg S P m j hj _ p hm, levelPair_neg S Q m j hj c p hm]
    have hjp : j - (p : ℤ) = 0 := by omega
    rw [levelPair_pos S P m j hj _ p hm, levelPair_pos S Q m j hj c p hm,
      chain_step S P Q h p m hm, pairP_push]
    refine congrArg _ ?_
    funext U
    change pull S P Q h p (colRead S P p j (by omega) y) U =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (S.frames.Fpre.obj (pieceFace Q.val U.val)) (j - (p : ℤ)) hjp).hom
        ((faceDatum (RigidCech.singleK S.frames.Fpre) (pieceFace P.val) (pieceFace_mono P.val)
          (pieceFace Q.val) (pieceFace_mono Q.val) (PieceLabel.coarse hPQ)
          (pieceFace_coarse hPQ)).column p (j - (p : ℤ)) y U)
    rw [PullDatum.column_apply]
    unfold pull
    by_cases e : (U.val.image (PieceLabel.coarse hPQ)).card = p + 1
    · rw [dif_pos e, dif_pos e]
      refine Eq.trans ?_ (map_zsmul _ _ _).symm
      exact congrArg _ (single_read _ _ hjp _).symm
    · rw [dif_neg e, dif_neg e, map_zero]

theorem levelPair_step_cast (P Q : S.B.Refines) (h : P ≤ Q) (m m' : ℤ) (e : m = m') (j j' : ℤ)
    (e' : j = j') (hj : j = -m') (hj' : j' = -m)
    (c : ↥((transportComplex R (S.B.transport Q)).X m))
    (v : (partSys (RigidCech.singleK S.frames.Fpre) P.val).Cochains j) :
    levelPair S P m' j hj (castX (transportComplex R (S.B.transport P)) e
        ((transportChainMap R (S.B.step h)).f m c)) v =
      levelPair S Q m j' hj' c (castX (partCech (RigidCech.singleK S.frames.Fpre) Q.val) e'
        ((partStep (RigidCech.singleK S.frames.Fpre) (show P.val ≤ Q.val from h)).f j v)) := by
  subst e e'
  exact levelPair_step S P Q h m j hj c v

/-! ## The derived inverse limit against the homotopy colimit -/

/-- The system of chain groups. -/
abbrev chains : InverseComplex R S.B.Refines := localNerveSystem R S.B

/-- The system of cochain complexes of (A.9.17). -/
abbrev cochains : S.B.Refines ⥤ CochainComplex (ModuleCat.{0} R) ℤ :=
  frameSystem S.B S.frames

/-- Chains of degree `n` paired with cochains of degree `-n`, over one chain of refinements. -/
def atChain (n k : ℤ) (hk : k = -n) (q : ℕ) (σ : Fin (q + 1) →o S.B.Refines) :
    ↥(((chains S).obj (σ 0)).X (n - (q : ℤ))) →ₗ[R]
      (↥(((cochains S).obj (σ 0)).X (k + (q : ℤ))) →ₗ[R] M) :=
  levelPair S (σ 0) (n - (q : ℤ)) (k + (q : ℤ)) (by omega)

/-- The pairing of the derived inverse limit with the homotopy colimit. -/
def evRaw (n k : ℤ) (hk : k = -n) :
    (chains S).Total n →ₗ[R] (Hocolim.Cochains (cochains S) k →ₗ[R] M) where
  toFun x := DirectSum.toModule R ℕ M fun q =>
    DirectSum.toModule R (Fin (q + 1) →o S.B.Refines) M fun σ =>
      atChain S n k hk q σ (x q σ)
  map_add' x x' := by
    refine DirectSum.linearMap_ext R fun q => ?_
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, DirectSum.toModule_lof, Pi.add_apply,
      map_add]
  map_smul' r x := by
    refine DirectSum.linearMap_ext R fun q => ?_
    refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun v => ?_
    simp only [RingHom.id_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      DirectSum.toModule_lof, Pi.smul_apply, map_smul]

theorem cochains_ext {I : Type} [Preorder I] (D : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ) {n : ℤ}
    {N : Type} [AddCommGroup N] [Module R N] {f g : Hocolim.Cochains D n →ₗ[R] N}
    (h : ∀ (q : ℕ) (σ : Fin (q + 1) →o I) (v : (D.obj (σ 0)).X (n + (q : ℤ))),
      f (tinj D n q (inj D q _ σ v)) = g (tinj D n q (inj D q _ σ v))) : f = g := by
  refine DirectSum.linearMap_ext R fun q => ?_
  refine DirectSum.linearMap_ext R fun σ => LinearMap.ext fun v => ?_
  exact h q σ v

theorem toModule_lof' {ι : Type} {d d' : DecidableEq ι} {A : ι → Type} [∀ i, AddCommGroup (A i)]
    [∀ i, Module R (A i)] {N : Type} [AddCommGroup N] [Module R N] (φ : ∀ i, A i →ₗ[R] N) (i : ι)
    (x : A i) :
    (by letI := d; exact DirectSum.toModule R ι N φ : (⨁ i, A i) →ₗ[R] N)
      (by letI := d'; exact DirectSum.lof R ι A i x : ⨁ i, A i) = φ i x := by
  obtain rfl : d = d' := Subsingleton.elim _ _
  letI := d
  exact DirectSum.toModule_lof R i x

theorem evRaw_inj (n k : ℤ) (hk : k = -n) (x : (chains S).Total n) (q : ℕ)
    (σ : Fin (q + 1) →o S.B.Refines) (v : ((cochains S).obj (σ 0)).X (k + (q : ℤ))) :
    evRaw S n k hk x (tinj (cochains S) k q (inj (cochains S) q _ σ v)) =
      atChain S n k hk q σ (x q σ) v := by
  have h1 : ∀ y : Hocolim.Column (cochains S) q (k + (q : ℤ)),
      evRaw S n k hk x (tinj (cochains S) k q y) =
        DirectSum.toModule R (Fin (q + 1) →o S.B.Refines) M
          (fun σ => atChain S n k hk q σ (x q σ)) y := fun y =>
    toModule_lof' (fun q => DirectSum.toModule R (Fin (q + 1) →o S.B.Refines) M
      fun σ => atChain S n k hk q σ (x q σ)) q y
  rw [h1]
  exact toModule_lof' (fun σ => atChain S n k hk q σ (x q σ)) σ v

theorem evRaw_bijective (n k : ℤ) (hk : k = -n) : Function.Bijective (evRaw S n k hk) := by
  have hb : ∀ (q : ℕ) (σ : Fin (q + 1) →o S.B.Refines),
      Function.Bijective (atChain S n k hk q σ) := fun q σ => levelPair_bijective S _ _ _ _
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    funext q σ
    apply (hb q σ).injective
    refine Eq.trans ?_ (map_zero (atChain S n k hk q σ)).symm
    refine LinearMap.ext fun v => ?_
    rw [← evRaw_inj, hx]
    rfl
  · intro L
    have ex : ∀ (q : ℕ) (σ : Fin (q + 1) →o S.B.Refines),
        ∃ c, atChain S n k hk q σ c = L.comp
          ((tinj (cochains S) k q).comp (inj (cochains S) q _ σ)) := fun q σ =>
      (hb q σ).surjective _
    choose x hx using ex
    refine ⟨fun q σ => x q σ, cochains_ext (cochains S) fun q σ v => ?_⟩
    exact (evRaw_inj S n k hk _ q σ v).trans (LinearMap.congr_fun (hx q σ) v)

theorem shift_inj {I : Type} [Preorder I] (D : I ⥤ CochainComplex (ModuleCat.{0} R) ℤ) (q : ℕ)
    {a b : ℤ} (e : a = b) (σ : Fin (q + 1) →o I) (y : (D.obj (σ 0)).X a) :
    Hocolim.shift D q e (inj D q a σ y) = inj D q b σ (castX (D.obj (σ 0)) e y) := by
  subst e
  rfl

theorem hStep_value (x : (chains S).Total n) (q : ℕ) {i j : ℤ} (e : i = j)
    (y : (chains S).Column q i) (σ : Fin (q + 2) →o S.B.Refines) :
    (chains S).hStep q e y σ =
      castX ((chains S).obj (σ 0)) e ((chains S).horizontal q i y σ) := by
  subst e
  rfl

theorem evRaw_totalD_generator (n i : ℤ) (hi : i = -(n + 1)) (x : (chains S).Total n)
    (q : ℕ) (σ : Fin (q + 1) →o S.B.Refines) (v : ((cochains S).obj (σ 0)).X (i + (q : ℤ))) :
    evRaw S (n + 1) i hi ((chains S).totalD n x)
        (tinj (cochains S) i q (inj (cochains S) q _ σ v)) =
      evRaw S n (i + 1) (by omega) x
        (hoD (cochains S) i (tinj (cochains S) i q (inj (cochains S) q _ σ v))) := by
  have htot : (chains S).totalD n x q σ =
      (-1 : R) ^ q • ((chains S).obj (σ 0)).d (n - (q : ℤ)) (n + 1 - (q : ℤ)) (x q σ) +
        (chains S).nerve n x q σ := rfl
  rw [evRaw_inj, htot, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, hoD_tinj]
  unfold atChain
  cases q with
  | zero =>
    have h0 : (chains S).nerve n x 0 σ = 0 := rfl
    rw [h0]
    simp only [map_zero, LinearMap.zero_apply, add_zero]
    rw [dOn_zero, internal_inj]
    simp only [map_smul, LinearMap.smul_apply, evRaw_inj]
    unfold atChain
    exact congrArg _ (levelPair_d S (σ 0) _ _ _ _ (by push_cast; ring) _ _ (x 0 σ) v)
  | succ r =>
    rw [dOn_succ, internal_inj, face_inj]
    simp only [map_add, map_smul, map_sum, shift_inj, evRaw_inj, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sum_apply]
    unfold atChain
    refine congrArg₂ (· + ·) (congrArg _ (levelPair_d S (σ 0) _ _ _ _ (by push_cast; ring) _ _
      (x (r + 1) σ) v)) ?_
    have h1 : (chains S).nerve n x (r + 1) σ =
        castX ((chains S).obj (σ 0))
          (show n - (r : ℤ) = n + 1 - ((r + 1 : ℕ) : ℤ) by push_cast; ring)
          (∑ k : Fin (r + 2), (-1 : R) ^ k.val •
            ((chains S).step (first_le_face σ k)).f (n - (r : ℤ)) (x r (faceChain σ k))) :=
      hStep_value S x r _ (x r) σ
    rw [h1]
    simp only [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_smul, LinearMap.smul_apply]
    refine congrArg _ ?_
    exact levelPair_step_cast S (σ 0) ((chainFace σ k) 0) (le_chainFace_zero σ k)
      (n - (r : ℤ)) _ (show n - (r : ℤ) = n + 1 - ((r + 1 : ℕ) : ℤ) by push_cast; ring)
      (i + ((r + 1 : ℕ) : ℤ)) (i + 1 + (r : ℤ)) (by push_cast; ring) (by push_cast; omega)
      (by omega) (x r (faceChain σ k)) v

/-- The pairing turns the differential of chains into the differential of (A.9.17). -/
theorem evRaw_totalD (n i : ℤ) (hi : i = -(n + 1)) (x : (chains S).Total n)
    (w : Hocolim.Cochains (cochains S) i) :
    evRaw S (n + 1) i hi ((chains S).totalD n x) w =
      evRaw S n (i + 1) (by omega) x (hoD (cochains S) i w) :=
  LinearMap.congr_fun (cochains_ext (cochains S)
    (f := evRaw S (n + 1) i hi ((chains S).totalD n x))
    (g := (evRaw S n (i + 1) (by omega) x).comp (hoD (cochains S) i))
    (evRaw_totalD_generator S n i hi x)) w

/-! ## The duality -/

/-- Placement of a value in the degree zero term of `M[0]`. -/
def writeZero (M : ModuleCat.{0} R) (i n : ℤ) (h : i + n = 0) :
    M →ₗ[R] (DR.coefficientZero M).X (i + n) :=
  (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M (i + n) h).inv.hom

theorem coefficient_eq_zero (M : ModuleCat.{0} R) (i : ℤ) (hi : i ≠ 0)
    (z : (DR.coefficientZero M).X i) : z = 0 :=
  eq_zero_of_isZero (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi) z

theorem read_write (n : ℤ) (h : -n + n = 0) (m : M) : readZero M n (writeZero M (-n) n h m) = m := by
  have key : ∀ (k : ℤ) (hk : k = 0) (e : k = 0),
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
        (((DR.coefficientZero M).XIsoOfEq e).hom
          ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M k hk).inv m)) = m := by
    intro k hk e
    subst hk
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv m) = m
    rw [← ModuleCat.comp_apply, Iso.inv_hom_id]
    rfl
  exact key _ h (neg_add_cancel n)

theorem write_read (n : ℤ) (h : -n + n = 0) (z : (DR.coefficientZero M).X (-n + n)) :
    writeZero M (-n) n h (readZero M n z) = z := by
  have key : ∀ (k : ℤ) (hk : k = 0) (e : k = 0) (z : (DR.coefficientZero M).X k),
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M k hk).inv
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom
          (((DR.coefficientZero M).XIsoOfEq e).hom z)) = z := by
    intro k hk e z
    subst hk
    change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom z) = z
    rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
    rfl
  exact key _ h (neg_add_cancel n) z

theorem move_write (n i a b : ℤ) (ha : a + n = 0) (hb : i + b = 0) (e : a + n = i + b) (m : M) :
    DR.HomProduct.move (DR.coefficientZero M) e (writeZero M a n ha m) = writeZero M i b hb m := by
  have key : ∀ (u v : ℤ) (hu : u = 0) (hv : v = 0) (e : u = v),
      DR.HomProduct.move (DR.coefficientZero M) e
        ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M u hu).inv m) =
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 M v hv).inv m := by
    intro u v hu hv e
    subst e
    rfl
  exact key _ _ ha hb e

/-- The duality in degree `n`, before the Koszul sign. -/
def theta (n : ℤ) : (chains S).Total n →ₗ[R]
    DR.HomFamily (complex917 S.B S.frames) (DR.coefficientZero M) n :=
  LinearMap.pi fun i =>
    if h : i + n = 0 then
      (LinearMap.llcomp R (Hocolim.Cochains (cochains S) i) M ((DR.coefficientZero M).X (i + n))
        (writeZero M i n h)).comp (evRaw S n i (by omega))
    else 0

theorem theta_pos (n i : ℤ) (h : i + n = 0) (x : (chains S).Total n)
    (w : Hocolim.Cochains (cochains S) i) :
    theta S n x i w = writeZero M i n h (evRaw S n i (by omega) x w) := by
  change (if h : i + n = 0 then _ else _ :
    (chains S).Total n →ₗ[R] (Hocolim.Cochains (cochains S) i →ₗ[R]
      (DR.coefficientZero M).X (i + n))) x w = _
  rw [dif_pos h]
  rfl

theorem theta_bijective (n : ℤ) : Function.Bijective (theta S n) := by
  have h0 : -n + n = 0 := neg_add_cancel n
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply (evRaw_bijective S n (-n) rfl).injective
    rw [map_zero]
    refine LinearMap.ext fun w => ?_
    have e := theta_pos S n (-n) h0 x w
    rw [hx] at e
    have e' := congrArg (readZero M n) e
    rw [read_write] at e'
    exact e'.symm.trans (map_zero _)
  · intro φ
    obtain ⟨x, hx⟩ := (evRaw_bijective S n (-n) rfl).surjective
      ((readZero M n).comp (φ (-n)))
    refine ⟨x, funext fun i => LinearMap.ext fun w => ?_⟩
    by_cases hi : i + n = 0
    · obtain rfl : i = -n := by omega
      rw [theta_pos S n (-n) hi x w, hx]
      exact write_read n hi (φ (-n) w)
    · exact (coefficient_eq_zero M _ hi _).trans (coefficient_eq_zero M _ hi _).symm

theorem sign_step (n : ℤ) : (((chainSign (n + 1) : ℤˣ) : ℤ) : R) =
    -(HA.shiftSign R n) * (((chainSign n : ℤˣ) : ℤ) : R) := by
  have h1 : (n + 1) * (n + 1 + 1) / 2 = n * (n + 1) / 2 + (n + 1) := by
    rw [show (n + 1) * (n + 1 + 1) = n * (n + 1) + (n + 1) * 2 by ring]
    exact Int.add_mul_ediv_right _ _ (by norm_num)
  have h2 : chainSign (n + 1) = chainSign n * (-1 : ℤˣ) ^ (n + 1) := by
    unfold chainSign
    rw [h1, zpow_add]
  have h3 : ((((-1 : ℤˣ) ^ (n + 1) : ℤˣ) : ℤ) : R) = -(HA.shiftSign R n) := by
    have hu : ∀ k : ℤ, ((-1 : ℤˣ)) ^ (k + k) = 1 := fun k => by
      rw [zpow_add, Int.units_mul_self]
    unfold HA.shiftSign HA.parityOf
    rcases Int.even_or_odd n with h | h
    · have h0 : (n : ZMod 2) = 0 := by
        obtain ⟨k, rfl⟩ := h
        push_cast
        exact ZModModule.add_self _
      have hp : ((-1 : ℤˣ)) ^ (n + 1) = -1 := by
        obtain ⟨k, rfl⟩ := h
        rw [zpow_add, hu, one_mul, zpow_one]
      rw [if_pos h0, hp]
      simp
    · have hne : ¬ (n : ZMod 2) = 0 := by
        obtain ⟨k, rfl⟩ := h
        push_cast
        rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
        decide
      have hp : ((-1 : ℤˣ)) ^ (n + 1) = 1 := by
        obtain ⟨k, rfl⟩ := h
        rw [show 2 * k + 1 + 1 = (k + 1) + (k + 1) by ring, hu]
      rw [if_neg hne, hp]
      simp
  rw [h2, Units.val_mul, Int.cast_mul, h3, mul_comm]

/-- The duality in degree `n`, with the Koszul sign. -/
def thetaS (n : ℤ) : (chains S).Total n →ₗ[R]
    DR.HomFamily (complex917 S.B S.frames) (DR.coefficientZero M) n :=
  (((chainSign n : ℤˣ) : ℤ) : R) • theta S n

theorem thetaS_bijective (n : ℤ) : Function.Bijective (thetaS S n) := by
  have hs : (((chainSign n : ℤˣ) : ℤ) : R) * (((chainSign n : ℤˣ) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  set s : R := (((chainSign n : ℤˣ) : ℤ) : R) with hsdef
  constructor
  · intro a b h
    apply (theta_bijective S n).injective
    have h' : s • theta S n a = s • theta S n b := h
    have := congrArg (fun t => s • t) h'
    simpa only [smul_smul, hs, one_smul] using this
  · intro φ
    obtain ⟨x, hx⟩ := (theta_bijective S n).surjective (s • φ)
    refine ⟨x, ?_⟩
    change s • theta S n x = φ
    rw [hx, smul_smul, hs, one_smul]

theorem thetaS_apply (n i : ℤ) (x : (chains S).Total n) (w : Hocolim.Cochains (cochains S) i) :
    thetaS S n x i w = (((chainSign n : ℤˣ) : ℤ) : R) • theta S n x i w := rfl

theorem theta_comm (n : ℤ) (x : (chains S).Total n) :
    DR.HomProduct.delta (complex917 S.B S.frames) (DR.coefficientZero M) n (thetaS S n x) =
      thetaS S (n + 1) ((chains S).totalD n x) := by
  refine funext fun i => LinearMap.ext fun w => ?_
  rw [DR.HomProduct.delta_apply]
  have hD : (DR.coefficientZero M).d (i + n) (i + (n + 1)) = 0 :=
    HomologicalComplex.single_obj_d _ _ _ _ _
  rw [hD]
  change (0 : (DR.coefficientZero M).X (i + (n + 1))) - _ = _
  rw [zero_sub]
  by_cases hi : i + (n + 1) = 0
  swap
  · exact (coefficient_eq_zero M _ hi _).trans (coefficient_eq_zero M _ hi _).symm
  have hi1 : i + 1 + n = 0 := by omega
  have hdw : (complex917 S.B S.frames).d i (i + 1) w = hoD (cochains S) i w := by
    have h := hocolim_d (cochains S) i
    exact congrArg (fun f => f w) h
  rw [thetaS_apply, thetaS_apply, theta_pos S n (i + 1) hi1,
    theta_pos S (n + 1) i hi, evRaw_totalD S n i (by omega), hdw, sign_step,
    neg_mul, neg_smul, mul_smul]
  refine congrArg Neg.neg (congrArg _ ?_)
  refine (map_smul (DR.HomProduct.move (DR.coefficientZero M)
    (show i + 1 + n = i + (n + 1) by omega)) _ _).trans ?_
  exact congrArg _ (move_write (M := M) n i (i + 1) (n + 1) hi1 hi (by omega) _)

/-- The duality as an isomorphism of complexes. -/
def thetaIso : localSteenrod R S.B ≅ DR.derivedDual (complex917 S.B S.frames) M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (LinearEquiv.ofBijective (thetaS S n) (thetaS_bijective S n)).toModuleIso)
    (by
      intro n n' h
      change n + 1 = n' at h
      subst h
      have h1 : (DR.derivedDual (complex917 S.B S.frames) M).d n (n + 1) =
          ModuleCat.ofHom (DR.HomProduct.delta (complex917 S.B S.frames)
            (DR.coefficientZero M) n) := DR.derivedHom_d _ _ n
      have h2 : (localSteenrod R S.B).d n (n + 1) = ModuleCat.ofHom ((chains S).totalD n) :=
        derivedLimit_d (chains S) n
      rw [h1, h2]
      apply ModuleCat.hom_ext
      refine LinearMap.ext fun x => ?_
      exact theta_comm S n x)

theorem thetaIso_apply (n : ℤ) (x : (localSteenrod R S.B).X n) :
    (thetaIso S).hom.f n x = thetaS S n x := rfl

theorem thetaIso_duality : IsChainDuality S (thetaIso S).hom := by
  intro n x q σ p h S' y hy z
  intro T
  have h0 : -n + n = 0 := neg_add_cancel n
  change readZero M n (thetaS S n x (-n) (gen917 S.B S.frames q p n h σ S' z)) = _
  rw [thetaS_apply, theta_pos S n (-n) h0, map_smul, read_write,
    Int.cast_smul_eq_zsmul R ((chainSign n : ℤˣ) : ℤ)]
  refine congrArg _ ?_
  unfold gen917
  refine (evRaw_inj S n (-n) rfl x q σ _).trans ?_
  unfold atChain
  have hm : n - (q : ℤ) = -(p : ℤ) := by omega
  have hjp : -n + (q : ℤ) - (p : ℤ) = 0 := by omega
  refine (levelPair_pos S (σ 0) (n - (q : ℤ)) (-n + (q : ℤ)) (by omega) (x q σ) p hm _).trans ?_
  have hcol : colRead S (σ 0) p (-n + (q : ℤ)) hjp
      (Pi.single S' ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (S.frames.Fpre.obj (pieceFace (σ 0).val S'.val)) (-n + (q : ℤ) - (p : ℤ)) hjp).inv z)) =
      Pi.single S' z := by
    funext U
    by_cases hU : U = S'
    · subst hU
      rw [Pi.single_eq_same]
      change (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (S.frames.Fpre.obj (pieceFace (σ 0).val U.val)) (-n + (q : ℤ) - (p : ℤ)) hjp).hom
          ((Pi.single U ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            (S.frames.Fpre.obj (pieceFace (σ 0).val U.val))
            (-n + (q : ℤ) - (p : ℤ)) hjp).inv z) :
            (partSys (RigidCech.singleK S.frames.Fpre) (σ 0).val).Column p
              (-n + (q : ℤ) - (p : ℤ))) U) = z
      rw [Pi.single_eq_same, ← ModuleCat.comp_apply, Iso.inv_hom_id]
      rfl
    · rw [Pi.single_eq_of_ne hU]
      change (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
        (S.frames.Fpre.obj (pieceFace (σ 0).val U.val)) (-n + (q : ℤ) - (p : ℤ)) hjp).hom
          ((Pi.single S' ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
            (S.frames.Fpre.obj (pieceFace (σ 0).val S'.val))
            (-n + (q : ℤ) - (p : ℤ)) hjp).inv z) :
            (partSys (RigidCech.singleK S.frames.Fpre) (σ 0).val).Column p
              (-n + (q : ℤ) - (p : ℤ))) U) = 0
      rw [Pi.single_eq_of_ne hU]
      exact map_zero _
  rw [hcol, pairP_single S (σ 0) p _ S' y hy z]
  rfl

theorem duality_unique (Φ : localSteenrod R S.B ⟶
    DR.derivedDual (complex917 S.B S.frames) M) (hΦ : IsChainDuality S Φ) :
    Φ = (thetaIso S).hom := by
  refine HomologicalComplex.Hom.ext (funext fun n => ?_)
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x => ?_
  let φ : DR.HomFamily (complex917 S.B S.frames) (DR.coefficientZero M) n := Φ.f n x
  have main : ∀ i : ℤ, φ i = thetaS S n x i := by
    intro i
    by_cases hi : i + n = 0
    swap
    · exact LinearMap.ext fun w =>
        (coefficient_eq_zero M _ hi _).trans (coefficient_eq_zero M _ hi _).symm
    obtain rfl : i = -n := by omega
    refine cochains_ext (cochains S) fun q σ v => ?_
    let A : (partSys (RigidCech.singleK S.frames.Fpre) (σ 0).val).Cochains (-n + (q : ℤ)) →ₗ[R]
        (DR.coefficientZero M).X (-n + n) :=
      (φ (-n)).comp ((tinj (cochains S) (-n) q).comp (inj (cochains S) q _ σ))
    let B : (partSys (RigidCech.singleK S.frames.Fpre) (σ 0).val).Cochains (-n + (q : ℤ)) →ₗ[R]
        (DR.coefficientZero M).X (-n + n) :=
      (thetaS S n x (-n)).comp ((tinj (cochains S) (-n) q).comp (inj (cochains S) q _ σ))
    change (partSys (RigidCech.singleK S.frames.Fpre) (σ 0).val).Cochains (-n + (q : ℤ)) at v
    have gen : A = B := by
      refine DirectSum.linearMap_ext R fun p => LinearMap.ext fun y => ?_
      change A (DirectSum.lof R ℕ
          (fun p => (partSys (RigidCech.singleK S.frames.Fpre) (σ 0).val).Column p
            (-n + (q : ℤ) - (p : ℤ))) p y) =
        B (DirectSum.lof R ℕ
          (fun p => (partSys (RigidCech.singleK S.frames.Fpre) (σ 0).val).Column p
            (-n + (q : ℤ) - (p : ℤ))) p y)
      by_cases hp : (p : ℤ) = q - n
      swap
      · rw [column_eq_zero S (σ 0) p _ (by omega) y]
        simp only [map_zero]
      have hjp : -n + (q : ℤ) - (p : ℤ) = 0 := by omega
      rw [← Finset.univ_sum_single y]
      simp only [map_sum]
      refine Finset.sum_congr rfl fun U _ => ?_
      by_cases hne : ∃ a, a ∈ (pieceFace (σ 0).val U.val).1
      swap
      · have hU : y U = 0 := by
          have h1 := sections_eq_zero S (σ 0) U hne (colRead S (σ 0) p _ hjp y U)
          have hb : Function.Injective (HomologicalComplex.singleObjXIsoOfEq
              (ComplexShape.up ℤ) 0 (S.frames.Fpre.obj (pieceFace (σ 0).val U.val))
              (-n + (q : ℤ) - (p : ℤ)) hjp).hom :=
            (HomologicalComplex.singleObjXIsoOfEq
              (ComplexShape.up ℤ) 0 (S.frames.Fpre.obj (pieceFace (σ 0).val U.val))
              (-n + (q : ℤ) - (p : ℤ)) hjp).toLinearEquiv.injective
          exact hb (h1.trans (map_zero _).symm)
        rw [hU, Pi.single_zero]
        simp only [map_zero]
      obtain ⟨a, ha⟩ := hne
      set z := colRead S (σ 0) p _ hjp y U with hz
      have hyU : y U = (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (S.frames.Fpre.obj (pieceFace (σ 0).val U.val))
          (-n + (q : ℤ) - (p : ℤ)) hjp).inv z := by
        rw [hz]
        change y U = (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
          (S.frames.Fpre.obj (pieceFace (σ 0).val U.val))
          (-n + (q : ℤ) - (p : ℤ)) hjp).inv
            ((HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0
              (S.frames.Fpre.obj (pieceFace (σ 0).val U.val))
              (-n + (q : ℤ) - (p : ℤ)) hjp).hom (y U))
        rw [← ModuleCat.comp_apply, Iso.hom_inv_id]
        rfl
      rw [hyU]
      have e1 := hΦ n x q σ p hp U a ha z
      have e2 := thetaIso_duality S n x q σ p hp U a ha z
      have e := congrArg (writeZero M (-n) n hi) (e1.trans e2.symm)
      rw [write_read, write_read] at e
      exact e
    exact LinearMap.congr_fun gen v
  exact funext main

theorem proved : Statement := by
  intro R _ X _ _ _ F M S _
  exact ⟨thetaIso S, thetaIso_duality S, fun Φ hΦ => duality_unique S Φ hΦ⟩

end ImplicitAtlas.Full.DR.CompactDual.ChainDuality
