import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly.Connecting

/-! Pardon §5.3: a short exact sequence restricted to an open subset, restriction of relative
classes, its compatibility with the connecting relation, and `H^0` over an open subset. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Set
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open TopologicalSpace (MetrizableSpace)

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]

/-! ### Open subsets of an open subset -/

def img (W : Opens Z) (V : Opens ↥W) : Opens Z :=
  ⟨Subtype.val '' (V : Set ↥W), W.2.isOpenMap_subtype_val _ V.2⟩

theorem mem_img {W : Opens Z} {V : Opens ↥W} {z : Z} :
    z ∈ img W V ↔ ∃ h : z ∈ W, (⟨z, h⟩ : ↥W) ∈ V := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w.2, hw⟩
  · rintro ⟨h, hz⟩
    exact ⟨⟨z, h⟩, hz, rfl⟩

theorem val_mem_img {W : Opens Z} {V : Opens ↥W} {w : ↥W} (hw : w ∈ V) : w.1 ∈ img W V :=
  ⟨w, hw, rfl⟩

theorem img_mono (W : Opens Z) {V V' : Opens ↥W} (h : V ≤ V') : img W V ≤ img W V' :=
  Set.image_subset Subtype.val (show (V : Set ↥W) ⊆ V' from h)

theorem img_le (W : Opens Z) (V : Opens ↥W) : img W V ≤ W := fun z hz => (mem_img.1 hz).1

theorem le_img_top (W : Opens Z) : W ≤ img W ⊤ := fun z hz => mem_img.2 ⟨hz, trivial⟩

theorem img_preOpen_le (W U : Opens Z) : img W (preOpen (opensVal W) U) ≤ U := fun _ hz =>
  (mem_img.1 hz).2

theorem img_incl_le {W' W : Opens Z} (h : W' ≤ W) (V : Opens ↥W) :
    img W' (preOpen (opensIncl W' W h) V) ≤ img W V := by
  intro z hz
  obtain ⟨hz', hV⟩ := mem_img.1 hz
  exact mem_img.2 ⟨h hz', hV⟩

theorem le_img_preOpen (W U : Opens Z) : W ⊓ U ≤ img W (preOpen (opensVal W) U) := fun z hz =>
  mem_img.2 ⟨hz.1, hz.2⟩

/-! ### Restricted presheaves -/

def resOpen (F : HA.OpenModule R Z) (W : Opens Z) : HA.OpenModule R ↥W :=
  F.along ⟨fun V => img W V, fun _ _ h => img_mono W h⟩

def resOpenHom {F G : HA.OpenModule R Z} (u : F.Hom G) (W : Opens Z) :
    (resOpen F W).Hom (resOpen G W) :=
  HA.ModuleDiagram.alongMap _ u

theorem resOpen_isSheaf {F : HA.OpenModule R Z} (hF : HA.OpenSheafCondition F) (W : Opens Z) :
    HA.OpenSheafCondition (resOpen F W) := by
  intro A U s hs
  have hle : ∀ a, img W (U a) ≤ img W (⨆ a, U a) := fun a => img_mono W (le_iSup U a)
  have hcov : img W (⨆ a, U a) ≤ ⨆ a, img W (U a) := by
    intro z hz
    obtain ⟨h, hz'⟩ := mem_img.1 hz
    obtain ⟨a, ha⟩ := Opens.mem_iSup.1 hz'
    exact Opens.mem_iSup.2 ⟨a, mem_img.2 ⟨h, ha⟩⟩
  have hinf : ∀ a b, img W (U a) ⊓ img W (U b) ≤ img W (U a ⊓ U b) := by
    intro a b z hz
    obtain ⟨h, ha⟩ := mem_img.1 hz.1
    obtain ⟨_, hb⟩ := mem_img.1 hz.2
    exact mem_img.2 ⟨h, ha, hb⟩
  have compat : ∀ a b,
      (F.res (img W (U a)) (img W (U a) ⊓ img W (U b)) inf_le_left).hom (s a) =
      (F.res (img W (U b)) (img W (U a) ⊓ img W (U b)) inf_le_right).hom (s b) := by
    intro a b
    have e := congrArg (F.res (img W (U a ⊓ U b)) (img W (U a) ⊓ img W (U b)) (hinf a b)).hom
      (hs a b)
    exact (F.res_res_apply _ _ _).symm.trans (e.trans (F.res_res_apply _ _ _))
  obtain ⟨g, hg⟩ := sheaf_glue hF (img W (⨆ a, U a)) (fun a => img W (U a)) hle hcov s compat
  refine ⟨g, hg, fun g' hg' => ?_⟩
  exact sheaf_sep hF (img W (⨆ a, U a)) (fun a => img W (U a)) hle hcov _ _
    (fun a => (hg' a).trans (hg a).symm)

def resDiscrete {G : HA.OpenModule R Z} (D : Discrete G) (W : Opens Z) :
    Discrete (resOpen G W) where
  M w := D.M w.1
  acg w := D.acg w.1
  mod w := D.mod w.1
  ev V :=
    { toFun := fun s w => D.ev (img W V) s ⟨w.1.1, val_mem_img w.2⟩
      map_add' := fun s t => funext fun w =>
        congrFun (map_add (D.ev (img W V)) s t) ⟨w.1.1, val_mem_img w.2⟩
      map_smul' := fun r s => funext fun w =>
        congrFun (map_smul (D.ev (img W V)) r s) ⟨w.1.1, val_mem_img w.2⟩
      invFun := fun f => (D.ev (img W V)).symm
        (fun z => f ⟨⟨z.1, img_le W V z.2⟩, (mem_img.1 z.2).2⟩)
      left_inv := fun s => (D.ev (img W V)).symm_apply_apply s
      right_inv := fun f => funext fun w =>
        congrFun ((D.ev (img W V)).apply_symm_apply
          (fun z => f ⟨⟨z.1, img_le W V z.2⟩, (mem_img.1 z.2).2⟩))
          ⟨w.1.1, val_mem_img w.2⟩ }
  ev_res U V h s x := D.ev_res (img W U) (img W V) (img_mono W h) s ⟨x.1.1, val_mem_img x.2⟩

def Ses.res (S : Ses R Z) (W : Opens Z) : Ses R ↥W where
  F := resOpen S.F W
  G := resOpen S.G W
  Q := resOpen S.Q W
  i := resOpenHom S.i W
  π := resOpenHom S.π W
  shF := resOpen_isSheaf S.shF W
  shQ := resOpen_isSheaf S.shQ W
  disc := resDiscrete S.disc W
  inj V := S.inj (img W V)
  comp V := S.comp (img W V)
  exact' V := S.exact' (img W V)
  surj U q x hx := by
    obtain ⟨V', hle, hxV, s, hs⟩ := S.surj (img W U) q x.1 (val_mem_img hx)
    have hU : preOpen (opensVal W) V' ≤ U := by
      intro w hw
      obtain ⟨_, hw'⟩ := mem_img.1 (hle hw)
      exact hw'
    have h1 : img W (preOpen (opensVal W) V') ≤ V' := img_preOpen_le W V'
    refine ⟨preOpen (opensVal W) V', hU, hxV, (S.G.res V' _ h1).hom s, ?_⟩
    change (S.π.app (op (img W (preOpen (opensVal W) V')))).hom ((S.G.res V' _ h1).hom s) =
      (S.Q.res (img W U) (img W (preOpen (opensVal W) V')) (img_mono W hU)).hom q
    rw [app_res, hs]
    exact S.Q.res_res_apply _ _ _

/-! ### Restriction of relative classes -/

/-- The coefficient map of the restriction to an open subset. -/
def gcoeff (F : HA.OpenModule R Z) (W : Opens Z) :
    F.Hom (HA.directOpen (opensVal W) (resOpen F W)) where
  app U := F.res U.unop (img W (preOpen (opensVal W) U.unop)) (img_preOpen_le W U.unop)
  naturality _ _ _ := (F.res_comp _ _ _ _ _).trans (F.res_comp _ _ _ _ _).symm

/-- The coefficient map of a restriction between open subsets. -/
def wcoeff (F : HA.OpenModule R Z) {W' W : Opens Z} (h : W' ≤ W) :
    (resOpen F W).Hom (HA.directOpen (opensIncl W' W h) (resOpen F W')) where
  app U := F.res (img W U.unop) (img W' (preOpen (opensIncl W' W h) U.unop))
    (img_incl_le h U.unop)
  naturality _ _ _ := (F.res_comp _ _ _ _ _).trans (F.res_comp _ _ _ _ _).symm

abbrev HW (F : HA.OpenModule R Z) (A : Opens Z) (q : ℕ) (W : Opens Z) : Type 1 :=
  RelCechH (resOpen F W) (preOpen (opensVal W) A) q

def rg (F : HA.OpenModule R Z) (A : Opens Z) (q : ℕ) (W : Opens Z) :
    RelCechH F A q →ₗ[R] HW F A q W :=
  relPull (opensVal W) (A := preOpen (opensVal W) A) (A' := A) (fun _ h => h) (gcoeff F W) q

def rr (F : HA.OpenModule R Z) (A : Opens Z) (q : ℕ) {W' W : Opens Z} (h : W' ≤ W) :
    HW F A q W →ₗ[R] HW F A q W' :=
  relPull (opensIncl W' W h) (A := preOpen (opensVal W') A) (A' := preOpen (opensVal W) A)
    (fun _ hx => hx) (wcoeff F h) q

theorem rr_rg (F : HA.OpenModule R Z) (A : Opens Z) (q : ℕ) {W' W : Opens Z} (h : W' ≤ W)
    (x : RelCechH F A q) : rr F A q h (rg F A q W x) = rg F A q W' x :=
  Euler.relPull_relPull (opensVal W) (A := preOpen (opensVal W) A) (A' := A) (fun _ h => h)
    (gcoeff F W) (opensIncl W' W h) (A0 := preOpen (opensVal W') A) (fun _ hx => hx)
    (wcoeff F h) (fun _ hx => hx) (gcoeff F W')
    (fun _ _ => (F.res_res_apply _ _ _).symm) x

theorem rr_rr (F : HA.OpenModule R Z) (A : Opens Z) (q : ℕ) {W'' W' W : Opens Z} (h' : W'' ≤ W')
    (h : W' ≤ W) (x : HW F A q W) :
    rr F A q h' (rr F A q h x) = rr F A q (h'.trans h) x :=
  Euler.relPull_relPull (opensIncl W' W h) (A := preOpen (opensVal W') A)
    (A' := preOpen (opensVal W) A) (fun _ h => h)
    (wcoeff F h) (opensIncl W'' W' h') (A0 := preOpen (opensVal W'') A) (fun _ hx => hx)
    (wcoeff F h') (fun _ hx => hx) (wcoeff F (h'.trans h))
    (fun _ _ => (F.res_res_apply _ _ _).symm) x

/-! ### Naturality of the connecting relation -/

theorem conn_pull {Z' : Type} [TopologicalSpace Z'] (S : Ses R Z) (S' : Ses R Z') (f : C(Z', Z))
    {A : Opens Z} {A' : Opens Z'} (hf : ∀ x ∈ A', f x ∈ A)
    (φF : S.F.Hom (HA.directOpen f S'.F)) (φG : S.G.Hom (HA.directOpen f S'.G))
    (φQ : S.Q.Hom (HA.directOpen f S'.Q))
    (hi : ∀ (U : Opens Z) (a : S.F.obj U), (S'.i.app (op (preOpen f U))).hom
      ((φF.app (op U)).hom a) = (φG.app (op U)).hom ((S.i.app (op U)).hom a))
    (hπ : ∀ (U : Opens Z) (b : S.G.obj U), (S'.π.app (op (preOpen f U))).hom
      ((φG.app (op U)).hom b) = (φQ.app (op U)).hom ((S.π.app (op U)).hom b))
    {q : ℕ} {x : RelCechH S.Q A q} {y : RelCechH S.F A (q + 1)} (h : S.Conn A q x y) :
    S'.Conn A' q (relPull f hf φQ q x) (relPull f hf φF (q + 1) y) := by
  obtain ⟨V, c, b, a, ⟨hc, ha, hb, hbv, hπb, hia⟩, rfl, rfl⟩ := h
  set m := PairCover.comapMap f hf V with hm
  have nat_i : ∀ (p : ℕ) (z : HA.CechCochains S.F V.cover p),
      cmap S'.i (PairCover.comap f hf V).cover p (m.pull φF p z) =
        m.pull φG p (cmap S.i V.cover p z) := by
    intro p z
    funext t
    exact (app_res S'.i _ _).trans (congrArg _ (hi _ _))
  have nat_π : ∀ (p : ℕ) (z : HA.CechCochains S.G V.cover p),
      cmap S'.π (PairCover.comap f hf V).cover p (m.pull φG p z) =
        m.pull φQ p (cmap S.π V.cover p z) := by
    intro p z
    funext t
    exact (app_res S'.π _ _).trans (congrArg _ (hπ _ _))
  have d : S'.Data (PairCover.comap f hf V) q (m.pull φQ q c) (m.pull φG q b)
      (m.pull φF (q + 1) a) := by
    refine ⟨m.pull_cocycles _ _ c hc, m.pull_cocycles _ _ a ha,
      pairPull_alt _ _ _ _ _ _ q b hb, m.pull_vanishing φG q b hbv, ?_, ?_⟩
    · rw [nat_π, hπb]
    · rw [nat_i, hia]
      exact (pairPull_d _ _ _ _ _ _ q b).symm
  refine ⟨PairCover.comap f hf V, _, _, _, d, ?_, ?_⟩
  · exact (Euler.relPull_relClass f hf φQ V c hc).symm
  · exact (Euler.relPull_relClass f hf φF V a ha).symm

theorem conn_rg (S : Ses R Z) {A : Opens Z} (W : Opens Z) {q : ℕ} {x : RelCechH S.Q A q}
    {y : RelCechH S.F A (q + 1)} (h : S.Conn A q x y) :
    (S.res W).Conn (preOpen (opensVal W) A) q (rg S.Q A q W x) (rg S.F A (q + 1) W y) :=
  conn_pull S (S.res W) (opensVal W) (A' := preOpen (opensVal W) A) (fun _ h => h)
    (gcoeff S.F W) (gcoeff S.G W) (gcoeff S.Q W)
    (fun _ _ => app_res S.i _ _) (fun _ _ => app_res S.π _ _) h

theorem conn_rr (S : Ses R Z) {A : Opens Z} {W' W : Opens Z} (h : W' ≤ W) {q : ℕ}
    {x : HW S.Q A q W} {y : HW S.F A (q + 1) W}
    (hc : (S.res W).Conn (preOpen (opensVal W) A) q x y) :
    (S.res W').Conn (preOpen (opensVal W') A) q (rr S.Q A q h x) (rr S.F A (q + 1) h y) :=
  conn_pull (S.res W) (S.res W') (opensIncl W' W h) (A' := preOpen (opensVal W') A)
    (fun _ hx => hx) (wcoeff S.F h) (wcoeff S.G h) (wcoeff S.Q h)
    (fun _ _ => app_res S.i _ _) (fun _ _ => app_res S.π _ _) hc

/-! ### `H^0` -/

theorem relPull_h0 {Z' : Type} [TopologicalSpace Z'] {G : HA.OpenModule R Z}
    {F : HA.OpenModule R Z'} (f : C(Z', Z)) {A : Opens Z} {A' : Opens Z'}
    (hf : ∀ x ∈ A', f x ∈ A) (φ : G.Hom (HA.directOpen f F)) (σ : Gam G A ⊤)
    (τ : Gam F A' ⊤) (e : (φ.app (op ⊤)).hom σ.1 = τ.1) :
    relPull f hf φ 0 (h0 σ) = h0 τ := by
  set V := Sheaf.Limit.basic A with hV
  set m := PairCover.comapMap f hf V with hm
  have key : m.pull φ 0 (onCover V σ.1) = onCover (PairCover.comap f hf V) τ.1 := by
    funext t
    change (F.res _ _ _).hom ((φ.app _).hom ((G.res ⊤ _ le_top).hom σ.1)) =
      (F.res ⊤ _ le_top).hom τ.1
    rw [← e]
    refine (congrArg _ (HA.ModuleDiagram.hom_res_apply φ _ _)).trans ?_
    exact F.res_res_apply _ _ _
  refine (Euler.relPull_relClass f hf φ V _ (onCover_mem V σ.2)).trans ?_
  refine (relClass_congr key _ (onCover_mem _ τ.2)).trans ?_
  exact h0At_eq _ τ

section Gamma

variable (F : HA.OpenModule R Z) (A : Opens Z) (W : Opens Z)

theorem toTop_mem {σ : F.obj W} (hσ : σ ∈ Gam F A W) :
    (F.res W (img W ⊤) (img_le W ⊤)).hom σ ∈
      Gam (resOpen F W) (preOpen (opensVal W) A) ⊤ := by
  change (F.res (img W ⊤) (img W (⊤ ⊓ preOpen (opensVal W) A)) (img_mono W inf_le_left)).hom
    ((F.res W (img W ⊤) (img_le W ⊤)).hom σ) = 0
  have hle : img W (⊤ ⊓ preOpen (opensVal W) A) ≤ W ⊓ A := by
    intro z hz
    obtain ⟨h, hz'⟩ := mem_img.1 hz
    exact ⟨h, hz'.2⟩
  have h0 := congrArg (F.res (W ⊓ A) (img W (⊤ ⊓ preOpen (opensVal W) A)) hle).hom
    (show (F.res W (W ⊓ A) inf_le_left).hom σ = 0 from hσ)
  rw [map_zero, F.res_res_apply] at h0
  exact (F.res_res_apply _ _ _).trans h0

def toTop : Gam F A W →ₗ[R] Gam (resOpen F W) (preOpen (opensVal W) A) ⊤ where
  toFun σ := ⟨(F.res W (img W ⊤) (img_le W ⊤)).hom σ.1, toTop_mem F A W σ.2⟩
  map_add' σ τ := Subtype.ext (map_add (F.res W (img W ⊤) (img_le W ⊤)).hom σ.1 τ.1)
  map_smul' r σ := Subtype.ext (map_smul (F.res W (img W ⊤) (img_le W ⊤)).hom r σ.1)

theorem toTop_surj : Function.Surjective (toTop F A W) := by
  rintro ⟨τ, hτ⟩
  set σ := (F.res (img W ⊤) W (le_img_top W)).hom τ with hσ
  have back : (F.res W (img W ⊤) (img_le W ⊤)).hom σ = τ :=
    (F.res_res_apply _ _ _).trans (F.res_self_apply _ _)
  have hmem : σ ∈ Gam F A W := by
    change (F.res W (W ⊓ A) inf_le_left).hom σ = 0
    have hle : W ⊓ A ≤ img W (⊤ ⊓ preOpen (opensVal W) A) := fun z hz =>
      mem_img.2 ⟨hz.1, trivial, hz.2⟩
    have h0 := congrArg (F.res (img W (⊤ ⊓ preOpen (opensVal W) A)) (W ⊓ A) hle).hom
      (show (F.res (img W ⊤) (img W (⊤ ⊓ preOpen (opensVal W) A))
        (img_mono W inf_le_left)).hom τ = 0 from hτ)
    rw [map_zero, F.res_res_apply] at h0
    exact (F.res_res_apply _ _ _).trans h0
  exact ⟨⟨σ, hmem⟩, Subtype.ext back⟩

theorem toTop_inj : Function.Injective (toTop F A W) := by
  intro σ τ h
  have e : (F.res W (img W ⊤) (img_le W ⊤)).hom σ.1 =
      (F.res W (img W ⊤) (img_le W ⊤)).hom τ.1 := congrArg Subtype.val h
  have back : ∀ z : F.obj W, (F.res (img W ⊤) W (le_img_top W)).hom
      ((F.res W (img W ⊤) (img_le W ⊤)).hom z) = z := fun z =>
    (F.res_res_apply _ _ _).trans (F.res_self_apply _ _)
  exact Subtype.ext ((back σ.1).symm.trans ((congrArg _ e).trans (back τ.1)))

/-- `H^0` over an open subset in terms of sections. -/
def gam : Gam F A W →ₗ[R] HW F A 0 W := h0 ∘ₗ toTop F A W

variable {F}

theorem gam_surj (hF : HA.OpenSheafCondition F) : Function.Surjective (gam F A W) := fun x => by
  obtain ⟨τ, hτ⟩ := h0_surj (resOpen_isSheaf hF W) x
  obtain ⟨σ, hσ⟩ := toTop_surj F A W τ
  exact ⟨σ, (congrArg h0 hσ).trans hτ⟩

theorem gam_inj (hF : HA.OpenSheafCondition F) : Function.Injective (gam F A W) :=
  (h0_inj (resOpen_isSheaf hF W)).comp (toTop_inj F A W)

end Gamma

/-- Restriction of sections vanishing on `A`. -/
def gres (F : HA.OpenModule R Z) (A : Opens Z) {W' W : Opens Z} (h : W' ≤ W) :
    Gam F A W →ₗ[R] Gam F A W' where
  toFun σ := ⟨(F.res W W' h).hom σ.1, by
    change (F.res W' (W' ⊓ A) inf_le_left).hom ((F.res W W' h).hom σ.1) = 0
    have h0 := congrArg (F.res (W ⊓ A) (W' ⊓ A) (inf_le_inf_right A h)).hom
      (show (F.res W (W ⊓ A) inf_le_left).hom σ.1 = 0 from σ.2)
    rw [map_zero, F.res_res_apply] at h0
    exact (F.res_res_apply _ _ _).trans h0⟩
  map_add' σ τ := Subtype.ext (map_add (F.res W W' h).hom σ.1 τ.1)
  map_smul' r σ := Subtype.ext (map_smul (F.res W W' h).hom r σ.1)

/-- A morphism on sections vanishing on `A`. -/
def gmap {F G : HA.OpenModule R Z} (u : F.Hom G) (A W : Opens Z) : Gam F A W →ₗ[R] Gam G A W where
  toFun σ := ⟨(u.app (op W)).hom σ.1, Ses.map_Gam u σ.2⟩
  map_add' σ τ := Subtype.ext (map_add (u.app (op W)).hom σ.1 τ.1)
  map_smul' r σ := Subtype.ext (map_smul (u.app (op W)).hom r σ.1)

theorem gres_gres (F : HA.OpenModule R Z) (A : Opens Z) {W'' W' W : Opens Z} (h' : W'' ≤ W')
    (h : W' ≤ W) (σ : Gam F A W) : gres F A h' (gres F A h σ) = gres F A (h'.trans h) σ :=
  Subtype.ext (F.res_res_apply _ _ _)

theorem gmap_gres {F G : HA.OpenModule R Z} (u : F.Hom G) (A : Opens Z) {W' W : Opens Z}
    (h : W' ≤ W) (σ : Gam F A W) : gmap u A W' (gres F A h σ) = gres G A h (gmap u A W σ) :=
  Subtype.ext (app_res u _ _)

theorem rr_gam (F : HA.OpenModule R Z) (A : Opens Z) {W' W : Opens Z} (h : W' ≤ W)
    (σ : Gam F A W) : rr F A 0 h (gam F A W σ) = gam F A W' (gres F A h σ) :=
  relPull_h0 (opensIncl W' W h) (A' := preOpen (opensVal W') A) (fun _ hx => hx) (wcoeff F h)
    (toTop F A W σ) (toTop F A W' (gres F A h σ))
    ((F.res_res_apply _ _ _).trans (F.res_res_apply _ _ _).symm)

theorem rg_h0 (F : HA.OpenModule R Z) (A W : Opens Z) (σ : Gam F A ⊤) :
    rg F A 0 W (h0 σ) = gam F A W (gres F A le_top σ) :=
  relPull_h0 (opensVal W) (A' := preOpen (opensVal W) A) (fun _ hx => hx) (gcoeff F W)
    σ (toTop F A W (gres F A le_top σ)) (F.res_res_apply _ _ _).symm

theorem Ses.conn_gam_image (S : Ses R Z) (A W : Opens Z) (τ : Gam S.G A W) :
    (S.res W).Conn (preOpen (opensVal W) A) 0 (gam S.Q A W (gmap S.π A W τ)) 0 := by
  have h := (S.res W).conn_image (A := preOpen (opensVal W) A) (toTop S.G A W τ)
  have e : (⟨(((S.res W).π).app (op ⊤)).hom (toTop S.G A W τ).1,
      Ses.map_Gam (S.res W).π (toTop S.G A W τ).2⟩ :
        Gam (S.res W).Q (preOpen (opensVal W) A) ⊤) = toTop S.Q A W (gmap S.π A W τ) :=
    Subtype.ext (app_res S.π _ _)
  rw [e] at h
  exact h

theorem Ses.conn_gam_kernel (S : Ses R Z) [MetrizableSpace Z] (A W : Opens Z) (q : Gam S.Q A W)
    (h : (S.res W).Conn (preOpen (opensVal W) A) 0 (gam S.Q A W q) 0) :
    ∃ τ : Gam S.G A W, gmap S.π A W τ = q := by
  haveI : MetrizableSpace ↥W := Topology.IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨τ', hτ⟩ := (S.res W).conn_kernel h
  obtain ⟨τ, rfl⟩ := toTop_surj S.G A W τ'
  refine ⟨τ, gam_inj A W S.shQ ?_⟩
  refine (congrArg h0 ?_).trans hτ.symm
  exact Subtype.ext (app_res S.π _ _).symm

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

end
