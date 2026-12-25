import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.DR.CompactDual.DualSetup
import ImplicitAtlas.Impl.Full.DR.DualSheaf.Closed

/-!
Pardon, Definition A.9.11 and Lemma A.9.12 (pp. 133–135), closed subspace version.

For a closed pair and a descent datum `S` of `Hom(F,M)` on the ambient space we build the
restricted descent datum on the closed subspace together with the pushforward of Def. A.9.11
along the inclusion.  The pieces are the traces of the base pieces of `S`, the frames are the
restrictions of the frames of `S`, and the coefficients are literally `Hom(F|_Y, M)`.

The fibre maps are dual to the restriction of germs.  They do not depend on the chosen point of
a piece because `S.adapted` says that the germ pairing of `S` is constant, in frame
coordinates, on the whole closed piece.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
noncomputable section
namespace ImplicitAtlas.Full.DR.CompactDual.PairSetup

open ImplicitAtlas.Full

variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
variable {F : HA.CompactModule R X} {M : ModuleCat.{0} R}

/-! ### The stalk evaluation is unique -/

theorem const_value_of_germ_eq (x : X) (U : Opens X) (h : (DR.pointK x).1 ⊆ U.1)
    (g g' : (HA.constantOpen (X := X) M).obj U)
    (e : HA.aroundι (HA.constantOpen M) U (DR.pointK x) h g =
      HA.aroundι (HA.constantOpen M) U (DR.pointK x) h g') :
    DR.DualSheaf.cval M U x (h rfl) g = DR.DualSheaf.cval M U x (h rfl) g' := by
  have h0 : DR.DualSheaf.germι (HA.constantOpen M) (DR.pointK x).1 U h (g - g') = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr e
  obtain ⟨V, i, hV, hr⟩ := DR.DualSheaf.germ_eq_zero _ _ _ _ _ h0
  have := congrArg (DR.DualSheaf.cval M V x (hV rfl)) hr
  rw [map_zero, DR.DualSheaf.cval_res, map_sub, sub_eq_zero] at this
  exact this

theorem ev_unique (hF : DR.finiteLocal F) (x : X)
    (e : HA.compactStalk (DR.localDual F M) x ≃ₗ[R] (HA.compactStalk F x →ₗ[R] M))
    (he : SA.IsStalkEvaluation F M x e) : e = CompactDual.DualSetup.stalkEv hF M x := by
  apply LinearEquiv.ext
  intro z
  apply LinearMap.ext
  intro ζ
  obtain ⟨U, h, φ, hz⟩ := DR.DualSheaf.germ_exists (DR.dualOpenM F M) (DR.pointK x).1 z
  subst hz
  obtain ⟨W, hWU, hxW, s, hs⟩ := DR.DualSheaf.exists_section hF U x (h rfl) ζ
  have hW : (DR.pointK x).1 ⊆ W.1 := Set.singleton_subset_iff.mpr hxW
  rw [← DR.DualSheaf.germι_res (DR.dualOpenM F M) (DR.pointK x).1 hWU hW φ]
  have e1 := he W hW ((DR.dualOpenM F M).res U W hWU φ) s
  have e2 := CompactDual.DualSetup.stalkEv_evaluates hF M x W hW
    ((DR.dualOpenM F M).res U W hWU φ) s
  have e3 := const_value_of_germ_eq x W hW _ _ (e1.trans e2.symm)
  rw [DR.DualSheaf.cval_toConstant, DR.DualSheaf.cval_toConstant] at e3
  have hs' : HA.insideπ F W (DR.pointK x) hW s = ζ := hs
  rw [hs'] at e3
  exact e3

/-! ### Germ coordinates of a descent datum -/

variable (S : SA.DualSetup F M)

def thetaStalk (x : X) :
    HA.openStalk S.B.coeff.presheaf x ≅ HA.openStalk (DR.dualOpenM F M) x where
  hom := HA.aroundStalkMap (F := S.B.coeff.presheaf) (G := DR.dualOpenM F M) S.θ.hom {x}
  inv := HA.aroundStalkMap (F := DR.dualOpenM F M) (G := S.B.coeff.presheaf) S.θ.inv {x}
  hom_inv_id := by
    refine (HA.aroundStalkMap_comp (F := S.B.coeff.presheaf) (G := DR.dualOpenM F M)
      (H := S.B.coeff.presheaf) S.θ.hom S.θ.inv {x}).symm.trans ?_
    rw [S.θ.hom_inv_id]
    exact HA.aroundStalkMap_id _ _
  inv_hom_id := by
    refine (HA.aroundStalkMap_comp (F := DR.dualOpenM F M) (G := S.B.coeff.presheaf)
      (H := DR.dualOpenM F M) S.θ.inv S.θ.hom {x}).symm.trans ?_
    rw [S.θ.inv_hom_id]
    exact HA.aroundStalkMap_id _ _

theorem thetaStalk_inv_germ (x : X) (U : Opens X) (hx : x ∈ U)
    (s : S.B.coeff.presheaf.obj U) :
    (thetaStalk S x).inv (SA.nerveGerm (DR.dualOpenM F M) U x hx (S.θ.hom.app (op U) s)) =
      SA.nerveGerm S.B.coeff.presheaf U x hx s := by
  have e1 := ConcreteCategory.congr_hom
    (HA.aroundStalkMap_ι (F := DR.dualOpenM F M) (G := S.B.coeff.presheaf) S.θ.inv {x}
      (op ⟨U, Set.singleton_subset_iff.mpr hx⟩)) (S.θ.hom.app (op U) s)
  have e2 := ConcreteCategory.congr_hom (S.θ.hom_inv_id_app (op U)) s
  refine e1.trans ?_
  exact congrArg (SA.nerveGerm S.B.coeff.presheaf U x hx) e2

/-- The germ pairing of `S` on a base piece, as an equivalence. -/
def germEquiv (b : ↥S.B.base.parts) (x : X) (hx : x ∈ closure b.val) :
    ↥(S.B.model b) ≃ₗ[R] (HA.compactStalk F x →ₗ[R] M) :=
  ((S.B.chart b).coord x hx).symm.toLinearEquiv ≪≫ₗ (thetaStalk S x).toLinearEquiv ≪≫ₗ S.ev x

theorem germEquiv_apply (b : ↥S.B.base.parts) (x : X) (hx : x ∈ closure b.val)
    (m : ↥(S.B.model b)) :
    germEquiv S b x hx m = SA.germPair F M S.B S.θ S.ev b x hx m := rfl

theorem germEquiv_coord (b : ↥S.B.base.parts) (x : X) (hx : x ∈ closure b.val)
    (z : HA.openStalk S.B.coeff.presheaf x) :
    germEquiv S b x hx (((S.B.chart b).coord x hx).hom z) =
      S.ev x ((thetaStalk S x).hom z) :=
  congrArg (fun w => S.ev x ((thetaStalk S x).hom w))
    (((S.B.chart b).coord x hx).toLinearEquiv.symm_apply_apply z)

theorem germEquiv_change (b c : ↥S.B.base.parts) (x : X) (hb : x ∈ closure b.val)
    (hc : x ∈ closure c.val) (h : (closure b.val ∩ closure c.val).Nonempty)
    (m : ↥(S.B.model b)) :
    germEquiv S c x hc ((S.B.change b c h).hom m) = germEquiv S b x hb m := by
  have e : (S.B.change b c h).hom m =
      ((S.B.chart c).coord x hc).hom (((S.B.chart b).coord x hb).inv m) :=
    ConcreteCategory.congr_hom (congrArg Iso.hom (S.B.change_at b c x hb hc)) m
  rw [e, germEquiv_coord]
  rfl

/-- The map from the dual of a frame on the piece `c` to the model of the piece `b`, read at a
point `y₀`. -/
def lam (c b : ↥S.B.base.parts) (y₀ : X) (hb : y₀ ∈ closure b.val) (hc : y₀ ∈ closure c.val) :
    (Fin (S.frames c).rank → M) →ₗ[R] ↥(S.B.model b) :=
  (germEquiv S b y₀ hb).symm.toLinearMap ∘ₗ
    LinearMap.lcomp R M ((S.frames c).fiber y₀ hc).toLinearMap ∘ₗ
    (LinearEquiv.piRing R M (Fin (S.frames c).rank) R).symm.toLinearMap

theorem germEquiv_lam (c b : ↥S.B.base.parts) (h : c = b) (y₀ : X) (hb : y₀ ∈ closure b.val)
    (hc : y₀ ∈ closure c.val) (y : X) (hy : y ∈ closure b.val) (hyc : y ∈ closure c.val)
    (m : Fin (S.frames c).rank → M) (ζ : HA.compactStalk F y) :
    germEquiv S b y hy (lam S c b y₀ hb hc m) ζ =
      (LinearEquiv.piRing R M (Fin (S.frames c).rank) R).symm m ((S.frames c).fiber y hyc ζ) := by
  subst h
  have h0 : germEquiv S c y₀ hb (lam S c c y₀ hb hc m) =
      LinearMap.lcomp R M ((S.frames c).fiber y₀ hc).toLinearMap
        ((LinearEquiv.piRing R M (Fin (S.frames c).rank) R).symm m) :=
    (germEquiv S c y₀ hb).apply_symm_apply _
  have h1 := S.adapted c y₀ y hb hy (lam S c c y₀ hb hc m) ((S.frames c).fiber y hyc ζ)
  rw [← germEquiv_apply, ← germEquiv_apply, h0, LinearEquiv.symm_apply_apply] at h1
  rw [← h1, LinearMap.lcomp_apply]
  exact congrArg _ (((S.frames c).fiber y₀ hc).apply_symm_apply _)

/-! ### The restricted descent datum -/

variable (p : DR.ClosedPair F)

def piecesY : SA.Pieces ↥p.Y := SA.Pieces.comap p.incl S.B.base

/-- A base piece of `S` whose trace is the given piece of the subspace. -/
def srcPiece (k : ↥(piecesY S p).parts) : ↥S.B.base.parts :=
  SA.Pieces.comapVertex p.incl S.B.base k

theorem preimage_srcPiece (k : ↥(piecesY S p).parts) : p.incl ⁻¹' (srcPiece S p k).val = k.val :=
  SA.Pieces.preimage_comapVertex _ _ k

theorem mem_srcPiece (k : ↥(piecesY S p).parts) (y : ↥p.Y) (hy : y ∈ k.val) :
    y.val ∈ (srcPiece S p k).val := by
  rw [← preimage_srcPiece S p k] at hy
  exact hy

theorem srcPiece_eq (k : ↥(piecesY S p).parts) (b : ↥S.B.base.parts) (y : ↥p.Y)
    (hy : y ∈ k.val) (hb : y.val ∈ b.val) : srcPiece S p k = b := by
  apply Subtype.ext
  by_contra ne
  exact Set.disjoint_left.mp (S.B.base.pairwiseDisjoint (srcPiece S p k).2 b.2 ne)
    (mem_srcPiece S p k y hy) hb

theorem closure_sub (k : ↥(piecesY S p).parts) :
    closure k.val ⊆ Subtype.val ⁻¹' closure (srcPiece S p k).val := by
  intro y hy
  rw [← preimage_srcPiece S p k] at hy
  exact p.incl.continuous.closure_preimage_subset _ hy

def framesY : DR.Frames p.source (piecesY S p) := fun k =>
  (DR.DualSheaf.frameOn (S.frames (srcPiece S p k)) p.Y).restrict (closure_sub S p k)

theorem framesY_fiber (k : ↥(piecesY S p).parts) (y : ↥p.Y) (hy : y ∈ closure k.val)
    (c : p.source.obj (DR.pointK y)) :
    (framesY S p k).fiber y hy c =
      (S.frames (srcPiece S p k)).fiber y.1 (closure_sub S p k hy)
        (DR.DualSheaf.rho p.Y y c) :=
  DR.DualSheaf.frameOn_fiber (S.frames (srcPiece S p k)) y (closure_sub S p k hy) c

theorem framesY_fiber_symm (k : ↥(piecesY S p).parts) (y : ↥p.Y) (hy : y ∈ closure k.val)
    (m : Fin (S.frames (srcPiece S p k)).rank → R) :
    ((framesY S p k).fiber y hy).symm m =
      (DR.DualSheaf.rho p.Y y).symm
        (((S.frames (srcPiece S p k)).fiber y.1 (closure_sub S p k hy)).symm m) := by
  apply ((framesY S p k).fiber y hy).injective
  refine (((framesY S p k).fiber y hy).apply_symm_apply m).trans ?_
  rw [framesY_fiber, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

theorem framesY_descends : (framesY S p).descends := by
  intro v w x y hx hy kx ky
  apply LinearEquiv.ext
  intro m
  have key : ∀ (z : ↥p.Y) (hz : z ∈ closure v.val) (kz : z ∈ closure w.val),
      (framesY S p w).fiber z kz (((framesY S p v).fiber z hz).symm m) =
        (S.frames (srcPiece S p v)).change (S.frames (srcPiece S p w)) z.1
          (closure_sub S p v hz) (closure_sub S p w kz) m := by
    intro z hz kz
    rw [framesY_fiber_symm, framesY_fiber, LinearEquiv.apply_symm_apply]
    rfl
  refine (key x hx kx).trans (Eq.trans ?_ (key y hy ky).symm)
  exact LinearEquiv.congr_fun (S.descends (srcPiece S p v) (srcPiece S p w) x.1 y.1
    (closure_sub S p v hx) (closure_sub S p v hy) (closure_sub S p w kx)
    (closure_sub S p w ky)) m

variable [CompactSpace ↥p.Y]

def sub : SA.DualSetup p.source M :=
  CompactDual.DualSetup.setup (F := p.source) (DR.DualSheaf.finiteLocal_on p.coeff.2 p.Y) M
    (piecesY S p) (framesY S p) (framesY_descends S p)

theorem comap_le {P Q : SA.Pieces X} (h : P ≤ Q) :
    SA.Pieces.comap p.incl P ≤ SA.Pieces.comap p.incl Q := by
  intro E hE
  obtain ⟨F₁, hF₁, rfl⟩ := (SA.Pieces.mem_comapParts _ _).mp hE
  obtain ⟨E₁, hE₁, hsub⟩ := h F₁ hF₁
  exact ⟨p.incl ⁻¹' E₁, (SA.Pieces.mem_comapParts _ _).mpr ⟨E₁, hE₁, rfl⟩,
    Set.preimage_mono hsub⟩

def src : S.B.Refines →o (sub S p).B.Refines where
  toFun Q := ⟨SA.Pieces.comap p.incl Q.val, comap_le p Q.property⟩
  monotone' _ _ h := comap_le p h

def arrow (Q : S.B.Refines) : SA.NerveArrow (src S p Q).val Q.val :=
  SA.NerveArrow.pull p.incl Q.val

theorem arrow_over (Q : S.B.Refines) (v : ↥(src S p Q).val.parts) :
    Set.MapsTo p.incl v.val ((arrow S p Q).vertex v).val := by
  intro y hy
  have e : p.incl ⁻¹' ((arrow S p Q).vertex v).val = v.val :=
    SA.Pieces.preimage_comapVertex _ _ v
  rw [← e] at hy
  exact hy

/-! ### The fibre maps -/

def pushMap (k : ↥(piecesY S p).parts) (b : ↥S.B.base.parts) :
    (Fin (S.frames (srcPiece S p k)).rank → M) →ₗ[R] ↥(S.B.model b) := by
  classical
  exact if h : ∃ y : ↥p.Y, y ∈ k.val ∧ y.1 ∈ closure b.val then
    lam S (srcPiece S p k) b h.choose.1 h.choose_spec.2
      (closure_sub S p k (subset_closure h.choose_spec.1))
  else 0

theorem germEquiv_pushMap (k : ↥(piecesY S p).parts) (b : ↥S.B.base.parts)
    (hne : ∃ y : ↥p.Y, y ∈ k.val ∧ y.1 ∈ closure b.val) (hs : srcPiece S p k = b)
    (z : X) (hz : z ∈ closure b.val) (hz' : z ∈ closure (srcPiece S p k).val)
    (m : Fin (S.frames (srcPiece S p k)).rank → M) (ζ : HA.compactStalk F z) :
    germEquiv S b z hz (pushMap S p k b m) ζ =
      (LinearEquiv.piRing R M (Fin (S.frames (srcPiece S p k)).rank) R).symm m
        ((S.frames (srcPiece S p k)).fiber z hz' ζ) := by
  have e : pushMap S p k b = lam S (srcPiece S p k) b hne.choose.1 hne.choose_spec.2
      (closure_sub S p k (subset_closure hne.choose_spec.1)) := dif_pos hne
  rw [e]
  exact germEquiv_lam S (srcPiece S p k) b hs _ _ _ z hz hz' m ζ

/-- The piece of the subspace and the base piece of `S` attached to a vertex. -/
theorem vertex_data (Q : S.B.Refines) (v : ↥(src S p Q).val.parts) (y : ↥p.Y) (hy : y ∈ v.val) :
    y ∈ ((sub S p).B.key (src S p Q) v).val ∧
      y.1 ∈ (S.B.key Q ((arrow S p Q).vertex v)).val :=
  ⟨SA.Pieces.subset_coarseOf (src S p Q).property v hy,
    SA.Pieces.subset_coarseOf Q.property _ (arrow_over S p Q v hy)⟩

def pushHom (k : ↥(piecesY S p).parts) (b : ↥S.B.base.parts) :
    (sub S p).B.model k ⟶ S.B.model b :=
  ModuleCat.ofHom (pushMap S p k b)

theorem germEquiv_push (Q : S.B.Refines) (v : ↥(src S p Q).val.parts)
    (hv : v.val.Nonempty) (z : ↥p.Y)
    (hz : z.1 ∈ closure (S.B.key Q ((arrow S p Q).vertex v)).val)
    (hz' : z ∈ closure ((sub S p).B.key (src S p Q) v).val)
    (m : Fin (S.frames (srcPiece S p ((sub S p).B.key (src S p Q) v))).rank → M)
    (ζ : HA.compactStalk F z.1) :
    germEquiv S (S.B.key Q ((arrow S p Q).vertex v)) z.1 hz
        (pushMap S p ((sub S p).B.key (src S p Q) v) (S.B.key Q ((arrow S p Q).vertex v)) m) ζ =
      (LinearEquiv.piRing R M
        (Fin (S.frames (srcPiece S p ((sub S p).B.key (src S p Q) v))).rank) R).symm m
        ((S.frames (srcPiece S p ((sub S p).B.key (src S p Q) v))).fiber z.1
          (closure_sub S p _ hz') ζ) := by
  obtain ⟨y, hy⟩ := hv
  obtain ⟨h1, h2⟩ := vertex_data S p Q v y hy
  exact germEquiv_pushMap S p _ _ ⟨y, h1, subset_closure h2⟩
    (srcPiece_eq S p _ _ y h1 h2) z.1 hz _ m ζ

theorem closure_vertex (Q : S.B.Refines) (v : ↥(src S p Q).val.parts) (x : ↥p.Y)
    (hx : x ∈ closure v.val) :
    x.1 ∈ closure (S.B.key Q ((arrow S p Q).vertex v)).val :=
  S.B.incl Q _ ((arrow_over S p Q v).closure p.incl.continuous hx)

theorem sub_stalkEv_dcoord_symm (k : ↥(piecesY S p).parts) (x : ↥p.Y) (hx : x ∈ closure k.val)
    (m : Fin (S.frames (srcPiece S p k)).rank → M) (c : p.source.obj (DR.pointK x)) :
    (sub S p).ev x (((sub S p).B.chart k).coord x hx |>.inv m) c =
      (LinearEquiv.piRing R M (Fin (S.frames (srcPiece S p k)).rank) R).symm m
        ((framesY S p k).fiber x hx c) := by
  rw [LinearEquiv.piRing_symm_apply]
  exact CompactDual.DualSetup.stalkEv_dcoord_symm (F := p.source)
    (DR.DualSheaf.finiteLocal_on p.coeff.2 p.Y) M (framesY S p k) x hx m c

theorem sub_piRing_coord (k : ↥(piecesY S p).parts) (x : ↥p.Y) (hx : x ∈ closure k.val)
    (ξ : HA.openStalk (sub S p).B.coeff.presheaf x)
    (w : Fin (S.frames (srcPiece S p k)).rank → R) :
    (LinearEquiv.piRing R M (Fin (S.frames (srcPiece S p k)).rank) R).symm
        ((((sub S p).B.chart k).coord x hx).hom ξ) w =
      (sub S p).ev x ξ (((framesY S p k).fiber x hx).symm w) := by
  have e := sub_stalkEv_dcoord_symm S p k x hx ((((sub S p).B.chart k).coord x hx).hom ξ)
    (((framesY S p k).fiber x hx).symm w)
  have e0 : (((sub S p).B.chart k).coord x hx).inv ((((sub S p).B.chart k).coord x hx).hom ξ) = ξ :=
    (((sub S p).B.chart k).coord x hx).toLinearEquiv.symm_apply_apply ξ
  rw [e0] at e
  exact (e.trans (congrArg _ (((framesY S p k).fiber x hx).apply_symm_apply w))).symm

theorem push_naturality (Q : S.B.Refines) (v w : ↥(src S p Q).val.parts)
    (h : (closure v.val ∩ closure w.val).Nonempty)
    (k : (closure ((arrow S p Q).vertex v).val ∩ closure ((arrow S p Q).vertex w).val).Nonempty) :
    (((sub S p).B.transport (src S p Q)).edge v w h).hom ≫
        pushHom S p ((sub S p).B.key (src S p Q) w) (S.B.key Q ((arrow S p Q).vertex w)) =
      pushHom S p ((sub S p).B.key (src S p Q) v) (S.B.key Q ((arrow S p Q).vertex v)) ≫
        ((S.B.transport Q).edge ((arrow S p Q).vertex v) ((arrow S p Q).vertex w) k).hom := by
  obtain ⟨x, hxv, hxw⟩ := h
  have hv : v.val.Nonempty := SA.AdaptedPartition.vertex_nonempty v hxv
  have hw : w.val.Nonempty := SA.AdaptedPartition.vertex_nonempty w hxw
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro m
  set kv := (sub S p).B.key (src S p Q) v with hkv
  set kw := (sub S p).B.key (src S p Q) w with hkw
  set bv := S.B.key Q ((arrow S p Q).vertex v) with hbv
  set bw := S.B.key Q ((arrow S p Q).vertex w) with hbw
  have xv : x ∈ closure kv.val := (sub S p).B.incl (src S p Q) v hxv
  have xw : x ∈ closure kw.val := (sub S p).B.incl (src S p Q) w hxw
  have yv : x.1 ∈ closure bv.val := closure_vertex S p Q v x hxv
  have yw : x.1 ∈ closure bw.val := closure_vertex S p Q w x hxw
  change pushMap S p kw bw (((sub S p).B.change kv kw ⟨x, xv, xw⟩).hom m) =
    (S.B.change bv bw ⟨x.1, yv, yw⟩).hom (pushMap S p kv bv m)
  apply (germEquiv S bw x.1 yw).injective
  rw [germEquiv_change S bv bw x.1 yv yw]
  apply LinearMap.ext
  intro ζ
  have e1 := germEquiv_push S p Q w hw x yw xw
    (((sub S p).B.change kv kw ⟨x, xv, xw⟩).hom m) ζ
  have e2 := germEquiv_push S p Q v hv x yv xv m ζ
  refine e1.trans (Eq.trans ?_ e2.symm)
  have ec : ((sub S p).B.change kv kw ⟨x, xv, xw⟩).hom m =
      (((sub S p).B.chart kw).coord x xw).hom ((((sub S p).B.chart kv).coord x xv).inv m) :=
    ConcreteCategory.congr_hom (congrArg Iso.hom ((sub S p).B.change_at kv kw x xv xw)) m
  rw [ec]
  refine (sub_piRing_coord S p kw x xw _ _).trans ?_
  refine (sub_stalkEv_dcoord_symm S p kv x xv m _).trans ?_
  refine congrArg _ ?_
  rw [framesY_fiber_symm, framesY_fiber, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply]

def push (Q : S.B.Refines) :
    SA.TransportMap (arrow S p Q) ((sub S p).B.transport (src S p Q)) (S.B.transport Q) where
  app v := pushHom S p ((sub S p).B.key (src S p Q) v) (S.B.key Q ((arrow S p Q).vertex v))
  naturality v w h k := push_naturality S p Q v w h k

theorem pushHom_congr {k₁ k₂ : ↥(piecesY S p).parts} {b₁ b₂ : ↥S.B.base.parts}
    (hk : k₂ = k₁) (hb : b₂ = b₁) :
    eqToHom (congrArg (sub S p).B.model hk) ≫ pushHom S p k₁ b₁ =
      pushHom S p k₂ b₂ ≫ eqToHom (congrArg S.B.model hb) := by
  subst hk hb
  exact (Category.id_comp _).trans (Category.comp_id _).symm

theorem coherent {Q Q' : S.B.Refines} (h : Q ≤ Q') :
    SA.transportChainMap R ((sub S p).B.step ((src S p).mono h)) ≫
        SA.transportChainMap R (push S p Q) =
      SA.transportChainMap R (push S p Q') ≫ SA.transportChainMap R (S.B.step h) := by
  have hs : (src S p Q).val ≤ (src S p Q').val := (src S p).mono h
  have hQ : Q.val ≤ Q'.val := h
  let a₁ := SA.NerveArrow.refine hs
  let a₂ := SA.NerveArrow.refine hQ
  let u := (sub S p).B.step ((src S p).mono h)
  let s := S.B.step h
  let wL : SA.TransportMap (a₁.comp (arrow S p Q))
      ((sub S p).B.transport (src S p Q')) (S.B.transport Q) :=
    { app := fun x => u.app x ≫ (push S p Q).app (a₁.vertex x)
      naturality := fun x y hxy k => by
        have m : (closure (a₁.vertex x).val ∩ closure (a₁.vertex y).val).Nonempty := by
          obtain ⟨z, hz, hz'⟩ := hxy
          exact ⟨z, closure_mono (SA.Pieces.subset_coarseOf hs x) hz,
            closure_mono (SA.Pieces.subset_coarseOf hs y) hz'⟩
        have n1 := u.naturality x y hxy m
        have n2 := (push S p Q).naturality (a₁.vertex x) (a₁.vertex y) m k
        rw [← Category.assoc, n1, Category.assoc, n2, ← Category.assoc]
        rfl }
  let wR : SA.TransportMap ((arrow S p Q').comp a₂)
      ((sub S p).B.transport (src S p Q')) (S.B.transport Q) :=
    { app := fun x => (push S p Q').app x ≫ s.app ((arrow S p Q').vertex x)
      naturality := fun x y hxy k => by
        have m : (closure ((arrow S p Q').vertex x).val ∩
            closure ((arrow S p Q').vertex y).val).Nonempty := by
          obtain ⟨z, hz, hz'⟩ := hxy
          exact ⟨z.1, (arrow_over S p Q' x).closure p.incl.continuous hz,
            (arrow_over S p Q' y).closure p.incl.continuous hz'⟩
        have n1 := (push S p Q').naturality x y hxy m
        have n2 := s.naturality ((arrow S p Q').vertex x) ((arrow S p Q').vertex y) m k
        rw [← Category.assoc, n1, Category.assoc, n2, ← Category.assoc]
        rfl }
  rw [← SA.transportChainMap_comp_comp R u (push S p Q) wL (fun _ => rfl),
    ← SA.transportChainMap_comp_comp R (push S p Q') s wR (fun _ => rfl)]
  have hvert : ∀ x : ↥(src S p Q').val.parts, x.val.Nonempty →
      (a₁.comp (arrow S p Q)).vertex x = ((arrow S p Q').comp a₂).vertex x := by
    rintro x ⟨y, hy⟩
    have h1 : y.1 ∈ ((arrow S p Q).vertex (a₁.vertex x)).val :=
      arrow_over S p Q _ (SA.Pieces.subset_coarseOf hs x hy)
    have h2 : y.1 ∈ (a₂.vertex ((arrow S p Q').vertex x)).val :=
      SA.Pieces.subset_coarseOf hQ _ (arrow_over S p Q' x hy)
    apply Subtype.ext
    by_contra ne
    exact Set.disjoint_left.mp (Q.val.pairwiseDisjoint
      ((arrow S p Q).vertex (a₁.vertex x)).2 (a₂.vertex ((arrow S p Q').vertex x)).2 ne) h1 h2
  refine SA.transportChainMap_agree R wL wR hvert ?_
  intro x hx
  have hx1 : (a₁.vertex x).val.Nonempty := hx.mono (SA.Pieces.subset_coarseOf hs x)
  have hk : (sub S p).B.key (src S p Q') x = (sub S p).B.key (src S p Q) (a₁.vertex x) :=
    (sub S p).B.key_refine ((src S p).mono h) x hx
  have hx2 : ((arrow S p Q').vertex x).val.Nonempty := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨y.1, arrow_over S p Q' x hy⟩
  have hb0 : S.B.key Q' ((arrow S p Q').vertex x) =
      S.B.key Q (a₂.vertex ((arrow S p Q').vertex x)) :=
    S.B.key_refine h _ hx2
  have hb : S.B.key Q' ((arrow S p Q').vertex x) =
      S.B.key Q ((arrow S p Q).vertex (a₁.vertex x)) :=
    hb0.trans (congrArg (S.B.key Q) (hvert x hx).symm)
  have eu : u.app x = eqToHom (congrArg (sub S p).B.model hk) :=
    (sub S p).B.step_app ((src S p).mono h) x hx
  have es : s.app ((arrow S p Q').vertex x) = eqToHom (congrArg S.B.model hb0) :=
    S.B.step_app h _ hx2
  change u.app x ≫ (push S p Q).app (a₁.vertex x) =
    ((push S p Q').app x ≫ s.app ((arrow S p Q').vertex x)) ≫
      eqToHom (congrArg (S.B.transport Q).fiber (hvert x hx).symm)
  rw [eu, es, Category.assoc, eqToHom_trans]
  exact pushHom_congr S p hk hb

def lift : SA.LocalLift R (sub S p).B S.B p.incl (src S p) where
  arrow := arrow S p
  over := arrow_over S p
  push := push S p
  coherent h := coherent S p h

/-! ### Germs on the trace, sections and duality -/

def germE (y : ↥p.Y) :
    HA.openStalk (sub S p).B.coeff.presheaf y ≃ₗ[R] HA.openStalk S.B.coeff.presheaf y.1 :=
  (sub S p).ev y ≪≫ₗ (DR.DualSheaf.rho p.Y y).arrowCongr (LinearEquiv.refl R M) ≪≫ₗ
    (S.ev y.1).symm ≪≫ₗ (thetaStalk S y.1).toLinearEquiv.symm

theorem ev_germE (y : ↥p.Y) (ξ : HA.openStalk (sub S p).B.coeff.presheaf y)
    (ζ : HA.compactStalk F y.1) :
    S.ev y.1 ((thetaStalk S y.1).hom (germE S p y ξ)) ζ =
      (sub S p).ev y ξ ((DR.DualSheaf.rho p.Y y).symm ζ) := by
  have e : (thetaStalk S y.1).hom (germE S p y ξ) =
      (S.ev y.1).symm ((DR.DualSheaf.rho p.Y y).arrowCongr (LinearEquiv.refl R M)
        ((sub S p).ev y ξ)) :=
    (thetaStalk S y.1).toLinearEquiv.apply_symm_apply _
  rw [e, LinearEquiv.apply_symm_apply]
  rfl

theorem germs : DR.traceOnGerms p S.B (sub S p).B (src S p) (lift S p) := by
  refine ⟨fun y => (germE S p y).toModuleIso, ?_, ?_⟩
  · intro U s
    refine ⟨DR.DualSheaf.rMap (Y := p.Y) p.coeff.2 M U (S.θ.hom.app (op U) s), ?_⟩
    intro y hy
    change germE S p y (SA.nerveGerm (DR.dualOpenM p.source M) (DR.DualSheaf.preim p.Y U) y hy
      (DR.DualSheaf.rMap (Y := p.Y) p.coeff.2 M U (S.θ.hom.app (op U) s))) =
      SA.nerveGerm S.B.coeff.presheaf U y.1 hy s
    have hFY := DR.DualSheaf.finiteLocal_on p.coeff.2 p.Y
    set φ : (DR.dualOpenM F M).obj U := S.θ.hom.app (op U) s with hφ
    have e1 : (sub S p).ev y (SA.nerveGerm (DR.dualOpenM p.source M)
        (DR.DualSheaf.preim p.Y U) y hy (DR.DualSheaf.rMap (Y := p.Y) p.coeff.2 M U φ)) =
        DR.DualSheaf.fib p.coeff.2 φ y.1 hy ∘ₗ (DR.DualSheaf.rho p.Y y).toLinearMap :=
      (CompactDual.DualSetup.stalkEv_germ (F := p.source) hFY M y _ hy _).trans
        (DR.DualSheaf.fib_rMap p.coeff.2 M φ y hy)
    have e2 : S.ev y.1 (SA.nerveGerm (DR.dualOpenM F M) U y.1 hy φ) =
        DR.DualSheaf.fib p.coeff.2 φ y.1 hy := by
      rw [ev_unique p.coeff.2 y.1 (S.ev y.1) (S.evaluates y.1)]
      exact CompactDual.DualSetup.stalkEv_germ p.coeff.2 M y.1 U hy φ
    have e3 : (thetaStalk S y.1).hom (germE S p y (SA.nerveGerm (DR.dualOpenM p.source M)
        (DR.DualSheaf.preim p.Y U) y hy (DR.DualSheaf.rMap (Y := p.Y) p.coeff.2 M U φ))) =
        SA.nerveGerm (DR.dualOpenM F M) U y.1 hy φ := by
      apply (S.ev y.1).injective
      apply LinearMap.ext
      intro ζ
      refine (ev_germE S p y _ ζ).trans ?_
      refine (LinearMap.congr_fun e1 _).trans ?_
      exact (congrArg (DR.DualSheaf.fib p.coeff.2 φ y.1 hy)
        ((DR.DualSheaf.rho p.Y y).apply_symm_apply ζ)).trans (LinearMap.congr_fun e2 ζ).symm
    have e4 := congrArg (thetaStalk S y.1).inv e3
    refine ((thetaStalk S y.1).toLinearEquiv.symm_apply_apply _).symm.trans (e4.trans ?_)
    exact thetaStalk_inv_germ S y.1 U hy s
  · intro Q v y hy
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ξ
    set k := (sub S p).B.key (src S p Q) v with hk
    set b := S.B.key Q ((arrow S p Q).vertex v) with hb
    have yk : y ∈ closure k.val := (sub S p).B.incl (src S p Q) v (subset_closure hy)
    have yb : y.1 ∈ closure b.val := closure_vertex S p Q v y (subset_closure hy)
    change pushMap S p k b ((((sub S p).B.chart k).coord y yk).hom ξ) =
      ((S.B.chart b).coord y.1 yb).hom (germE S p y ξ)
    apply (germEquiv S b y.1 yb).injective
    rw [germEquiv_coord]
    apply LinearMap.ext
    intro ζ
    have e1 := germEquiv_push S p Q v ⟨y, hy⟩ y yb yk
      ((((sub S p).B.chart k).coord y yk).hom ξ) ζ
    refine e1.trans (Eq.trans ?_ (ev_germE S p y ξ ζ).symm)
    refine (sub_piRing_coord S p k y yk ξ _).trans ?_
    refine congrArg _ ?_
    rw [framesY_fiber_symm, LinearEquiv.symm_apply_apply]

theorem restricts (K : KSet ↥p.Y) (L : KSet X) (h : DR.subspaceMap p.Y K ≤ L)
    (z : ↥(F.obj L)) (hz : z ∈ S.frames.sections L) :
    (F.res L (DR.subspaceMap p.Y K) h).hom z ∈ (sub S p).frames.sections K := by
  intro v x y hx hy u w
  change (framesY S p v).fiber x u (DR.sectionValue p.source K x hx
      ((F.res L (DR.subspaceMap p.Y K) h).hom z)) =
    (framesY S p v).fiber y w (DR.sectionValue p.source K y hy
      ((F.res L (DR.subspaceMap p.Y K) h).hom z))
  have key : ∀ (t : ↥p.Y) (ht : t ∈ K.1),
      DR.DualSheaf.rho p.Y t (DR.sectionValue p.source K t ht
        ((F.res L (DR.subspaceMap p.Y K) h).hom z)) =
        DR.sectionValue F L t.1 (h ⟨t, ht, rfl⟩) z := by
    intro t ht
    have e1 := ConcreteCategory.congr_hom (F.res_comp L (DR.subspaceMap p.Y K)
      (DR.subspaceMap p.Y (DR.pointK t)) h
      (Set.image_mono (Set.singleton_subset_iff.mpr ht))) z
    have e2 := ConcreteCategory.congr_hom (F.res_comp L (DR.subspaceMap p.Y (DR.pointK t))
      (DR.pointK t.1) (Set.Subset.trans (Set.image_mono (Set.singleton_subset_iff.mpr ht)) h)
      (show (DR.pointK t.1).1 ⊆ (DR.subspaceMap p.Y (DR.pointK t)).1 from
        fun _ e => ⟨t, rfl, Eq.symm e⟩)) z
    exact (congrArg (DR.DualSheaf.rho p.Y t) e1).trans e2
  rw [framesY_fiber, framesY_fiber, key x hx, key y hy]
  exact hz (srcPiece S p v) x.1 y.1 _ _ (closure_sub S p v u) (closure_sub S p v w)

theorem sub_germPair (k : ↥(piecesY S p).parts) (x : ↥p.Y) (hx : x ∈ closure k.val)
    (m : Fin (S.frames (srcPiece S p k)).rank → M) (c : p.source.obj (DR.pointK x)) :
    SA.germPair p.source M (sub S p).B (sub S p).θ (sub S p).ev k x hx m c =
      (LinearEquiv.piRing R M (Fin (S.frames (srcPiece S p k)).rank) R).symm m
        ((framesY S p k).fiber x hx c) := by
  change (sub S p).ev x (HA.aroundStalkMap (𝟙 (DR.dualOpenM p.source M).diagram) {x}
    ((((sub S p).B.chart k).coord x hx).inv m)) c = _
  rw [HA.aroundStalkMap_id]
  exact sub_stalkEv_dcoord_symm S p k x hx m c

theorem dual (Q : S.B.Refines) (v : ↥(src S p Q).val.parts) (y : ↥p.Y) (hy : y ∈ v.val)
    (m : ↥((sub S p).B.model ((sub S p).B.key (src S p Q) v))) (ζ : HA.compactStalk F y.1) :
    SA.germPair F M S.B S.θ S.ev (S.B.key Q (((lift S p).arrow Q).vertex v)) y.1
        (S.B.incl Q _ (subset_closure ((lift S p).over Q v hy))) (((lift S p).push Q).app v m) ζ =
      SA.germPair p.source M (sub S p).B (sub S p).θ (sub S p).ev
        ((sub S p).B.key (src S p Q) v) y
        ((sub S p).B.incl (src S p Q) v (subset_closure hy)) m
        ((F.res (DR.pointK y.1) (DR.subspaceMap p.Y (DR.pointK y))
          (show (Subtype.val '' ({y} : Set ↥p.Y)) ⊆ {y.1} from
            (Set.image_singleton).le)).hom ζ) := by
  have yk : y ∈ closure ((sub S p).B.key (src S p Q) v).val :=
    (sub S p).B.incl (src S p Q) v (subset_closure hy)
  have yb : y.1 ∈ closure (S.B.key Q ((arrow S p Q).vertex v)).val :=
    closure_vertex S p Q v y (subset_closure hy)
  refine (germEquiv_push S p Q v ⟨y, hy⟩ y yb yk m ζ).trans
    (Eq.trans ?_ (sub_germPair S p _ y yk m _).symm)
  refine congrArg _ ?_
  rw [framesY_fiber]
  exact (congrArg _ ((DR.DualSheaf.rho p.Y y).apply_symm_apply ζ)).symm

def pairSetup : SA.PairSetup p S where
  sub := sub S p
  src := src S p
  lift := lift S p
  germs := germs S p
  restricts := restricts S p
  dual := dual S p

theorem pairSetupExists : SA.PairSetupExistsStatement p S := ⟨pairSetup S p⟩

/-- CD08: for a closed pair and every descent datum `S` of `Hom(F,M)` there is a `PairSetup`
whose datum on the subspace has literally `Hom(F|_Y,M)` as coefficient presheaf, with `θ` the
identity comparison. -/
def Statement : Prop :=
  ∀ (R : Type) [CommRing R] (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (F : HA.CompactModule R X) (M : ModuleCat.{0} R) (p : DR.ClosedPair F) [CompactSpace ↥p.Y]
    (S : SA.DualSetup F M),
    ∃ (T : SA.PairSetup p S) (h : T.sub.B.coeff.presheaf = DR.dualOpenM p.source M),
      T.sub.θ = eqToIso (congrArg HA.ModuleDiagram.diagram h)

theorem proved : Statement := by
  intro R _ X _ _ _ F M p _ S
  exact ⟨pairSetup S p, rfl, rfl⟩

end ImplicitAtlas.Full.DR.CompactDual.PairSetup
end
