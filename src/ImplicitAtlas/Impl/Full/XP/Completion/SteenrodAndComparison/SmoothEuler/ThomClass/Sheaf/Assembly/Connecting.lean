import Mathlib
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly.Cochain

/-! Pardon §5.3: the connecting relation of a short exact sequence of sheaves
`0 → F → G → Q → 0` in relative Čech cohomology, where `G` is a presheaf of arbitrary pointwise
families.  `Conn` relates a class of `H^q(Q)` to a class of `H^{q+1}(F)`; it is total, onto,
one-to-one in positive degrees, and in degree zero its kernel is the image of the sections of `G`. -/

noncomputable section
open CategoryTheory TopologicalSpace Opposite Set
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA
open ImplicitAtlas.Full.XP.CechOpenBasics
open TopologicalSpace (MetrizableSpace)

variable {R : Type} [CommRing R] {Z : Type} [TopologicalSpace Z]

structure Ses (R : Type) [CommRing R] (Z : Type) [TopologicalSpace Z] where
  F : HA.OpenModule R Z
  G : HA.OpenModule R Z
  Q : HA.OpenModule R Z
  i : F.Hom G
  π : G.Hom Q
  shF : HA.OpenSheafCondition F
  shQ : HA.OpenSheafCondition Q
  disc : Discrete G
  inj : ∀ U : Opens Z, Function.Injective (i.app (op U)).hom
  comp : ∀ (U : Opens Z) (a : F.obj U), (π.app (op U)).hom ((i.app (op U)).hom a) = 0
  exact' : ∀ (U : Opens Z) (s : G.obj U), (π.app (op U)).hom s = 0 →
    ∃ a, (i.app (op U)).hom a = s
  surj : ∀ (U : Opens Z) (q : Q.obj U) (x : Z), x ∈ U → ∃ (V : Opens Z) (h : V ≤ U), x ∈ V ∧
    ∃ s : G.obj V, (π.app (op V)).hom s = (Q.res U V h).hom q

/-! ### Vanishing and reverse transport of conditions -/

section Aux

variable {F G : HA.OpenModule R Z}

theorem d_van (V : HA.OpenCechCover Z) (S : Set V.ι) (p : ℕ) {c : HA.CechCochains F V p}
    (hc : c ∈ relVanishing F V S p) : HA.cechD F V p c ∈ relVanishing F V S (p + 1) := by
  intro t ht
  change ∑ i : Fin (p + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    (F.res _ _ (HA.cechPatch_le_comp V t i.succAbove)).hom (c (t ∘ i.succAbove)) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  have h0 : c (t ∘ i.succAbove) = 0 := hc _ fun j => ht _
  rw [h0, map_zero, smul_zero]

theorem cmap_alt_rev (i : F.Hom G) (hi : ∀ U : Opens Z, Function.Injective (i.app (op U)).hom)
    (V : HA.OpenCechCover Z) (p : ℕ) {c : HA.CechCochains F V p}
    (hc : cmap i V p c ∈ HA.cechAlt G V p) : c ∈ HA.cechAlt F V p := by
  refine ⟨fun t ht => hi _ ?_, fun σ t => hi _ ?_⟩
  · rw [map_zero]
    exact hc.1 t ht
  · refine (app_res i _ _).trans ?_
    exact (hc.2 σ t).trans (map_zsmul (i.app (op (HA.cechPatch V t))).hom _ _).symm

theorem cmap_van_rev (i : F.Hom G) (hi : ∀ U : Opens Z, Function.Injective (i.app (op U)).hom)
    (V : HA.OpenCechCover Z) (S : Set V.ι) (p : ℕ) {c : HA.CechCochains F V p}
    (hc : cmap i V p c ∈ relVanishing G V S p) : c ∈ relVanishing F V S p := fun t ht => hi _ (by
  rw [map_zero]
  exact hc t ht)

theorem relClass_zero' (A : Opens Z) (V : PairCover Z A) (p : ℕ)
    (h : (0 : HA.CechCochains F V.cover p) ∈ relCocycles F V p) : relClass F A p V 0 h = 0 :=
  congrArg Submodule.Quotient.mk (Subtype.ext (map_zero (relIn F A p V)))

end Aux

namespace Ses

variable (S : Ses R Z) {A : Opens Z} {V W : PairCover Z A} {q : ℕ}

/-- Every `Q`-cochain lifts to `G` after a refinement. -/
theorem refine_image [MetrizableSpace Z] (V : PairCover Z A) (p : ℕ)
    (c : HA.CechCochains S.Q V.cover p) :
    ∃ (W : PairCover Z A) (m : PairCoverMap (ContinuousMap.id Z) V W), ∀ t,
      ∃ g, (S.π.app (op (HA.cechPatch W.cover t))).hom g = m.pull (idCoeff S.Q) p c t := by
  let img : ∀ U : Opens Z, Submodule R (S.Q.obj U) := fun U =>
    LinearMap.range (S.π.app (op U)).hom
  have himg : ∀ (U V' : Opens Z) (h : V' ≤ U), img U ≤ (img V').comap (S.Q.res U V' h).hom := by
    rintro U V' h _ ⟨g, rfl⟩
    exact ⟨(S.G.res U V' h).hom g, app_res S.π h g⟩
  let P : HA.OpenModule R Z :=
    { obj := fun U => ModuleCat.of R (S.Q.obj U ⧸ img U)
      res := fun U V' h => ModuleCat.ofHom
        (Submodule.mapQ (img U) (img V') (S.Q.res U V' h).hom (himg U V' h))
      res_id := fun U => by
        apply ModuleCat.hom_ext
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        exact congrArg Submodule.Quotient.mk (S.Q.res_self_apply le_rfl x)
      res_comp := fun U V' W' h k => by
        apply ModuleCat.hom_ext
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        exact congrArg Submodule.Quotient.mk (S.Q.res_res_apply h k x) }
  have hbot : Subsingleton (P.obj ⊥) := by
    have : Subsingleton (S.Q.obj ⊥) := ⟨fun a b =>
      sheaf_sep S.shQ ⊥ (PEmpty.elim : PEmpty.{1} → Opens Z) (fun a => a.elim) bot_le a b
        (fun a => a.elim)⟩
    exact (Submodule.Quotient.mk_surjective (img ⊥)).subsingleton
  have hloc : ∀ (U : Opens Z) (s : P.obj U) (x : Z), x ∈ U →
      ∃ (V' : Opens Z) (h : V' ≤ U), x ∈ V' ∧ (P.res U V' h).hom s = 0 := by
    intro U s x hx
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (img U) s
    obtain ⟨V', h, hxV, g, hg⟩ := S.surj U y x hx
    exact ⟨V', h, hxV, (Submodule.Quotient.mk_eq_zero (img V')).2 ⟨g, hg⟩⟩
  obtain ⟨W, m, hm⟩ := Sheaf.Refine.proved R Z P hbot hloc A p V
    (fun t => Submodule.Quotient.mk (c t))
  refine ⟨W, m, fun t => ?_⟩
  exact (Submodule.Quotient.mk_eq_zero (img (HA.cechPatch W.cover t))).1 (congrFun hm t)

/-- Cochain data of the connecting relation on one pair cover. -/
def Data (V : PairCover Z A) (q : ℕ) (c : HA.CechCochains S.Q V.cover q)
    (b : HA.CechCochains S.G V.cover q) (a : HA.CechCochains S.F V.cover (q + 1)) : Prop :=
  c ∈ relCocycles S.Q V q ∧ a ∈ relCocycles S.F V (q + 1) ∧ b ∈ HA.cechAlt S.G V.cover q ∧
    b ∈ relVanishing S.G V.cover V.sub q ∧ cmap S.π V.cover q b = c ∧
    cmap S.i V.cover (q + 1) a = HA.cechD S.G V.cover q b

def Conn (A : Opens Z) (q : ℕ) (x : RelCechH S.Q A q) (y : RelCechH S.F A (q + 1)) : Prop :=
  ∃ (V : PairCover Z A) (c : HA.CechCochains S.Q V.cover q) (b : HA.CechCochains S.G V.cover q)
    (a : HA.CechCochains S.F V.cover (q + 1)) (h : S.Data V q c b a),
    relClass S.Q A q V c h.1 = x ∧ relClass S.F A (q + 1) V a h.2.1 = y

theorem Data.pull {c : HA.CechCochains S.Q V.cover q} {b : HA.CechCochains S.G V.cover q}
    {a : HA.CechCochains S.F V.cover (q + 1)} (h : S.Data V q c b a)
    (m : PairCoverMap (ContinuousMap.id Z) V W) :
    S.Data W q (m.pull (idCoeff S.Q) q c) (m.pull (idCoeff S.G) q b)
      (m.pull (idCoeff S.F) (q + 1) a) := by
  obtain ⟨hc, ha, hb, hv, hπ, hi⟩ := h
  refine ⟨m.pull_cocycles _ _ c hc, m.pull_cocycles _ _ a ha, pull_alt m hb,
    m.pull_vanishing (idCoeff S.G) q b hv, ?_, ?_⟩
  · rw [← cmap_pull, hπ]
  · rw [← cmap_pull, pull_d, hi]

theorem Conn.intro {c : HA.CechCochains S.Q V.cover q} {b : HA.CechCochains S.G V.cover q}
    {a : HA.CechCochains S.F V.cover (q + 1)} (h : S.Data V q c b a) :
    S.Conn A q (relClass S.Q A q V c h.1) (relClass S.F A (q + 1) V a h.2.1) :=
  ⟨V, c, b, a, h, rfl, rfl⟩

theorem conn_zero : S.Conn A q 0 0 := by
  have h : S.Data (Sheaf.Limit.basic A) q 0 0 0 :=
    ⟨zero_mem _, zero_mem _, zero_mem _, zero_mem _, map_zero _, by rw [map_zero, map_zero]⟩
  have := Conn.intro S h
  rwa [relClass_zero', relClass_zero'] at this

theorem conn_add {x x' : RelCechH S.Q A q} {y y' : RelCechH S.F A (q + 1)}
    (h : S.Conn A q x y) (h' : S.Conn A q x' y') : S.Conn A q (x + x') (y + y') := by
  obtain ⟨V, c, b, a, d, rfl, rfl⟩ := h
  obtain ⟨V', c', b', a', d', rfl, rfl⟩ := h'
  have e := Data.pull S d (Sheaf.Limit.fst V V')
  have e' := Data.pull S d' (Sheaf.Limit.snd V V')
  have sum : S.Data (Sheaf.Limit.meet V V') q
      ((Sheaf.Limit.fst V V').pull (idCoeff S.Q) q c +
        (Sheaf.Limit.snd V V').pull (idCoeff S.Q) q c')
      ((Sheaf.Limit.fst V V').pull (idCoeff S.G) q b +
        (Sheaf.Limit.snd V V').pull (idCoeff S.G) q b')
      ((Sheaf.Limit.fst V V').pull (idCoeff S.F) (q + 1) a +
        (Sheaf.Limit.snd V V').pull (idCoeff S.F) (q + 1) a') := by
    refine ⟨add_mem e.1 e'.1, add_mem e.2.1 e'.2.1, add_mem e.2.2.1 e'.2.2.1,
      add_mem e.2.2.2.1 e'.2.2.2.1, ?_, ?_⟩
    · rw [map_add, e.2.2.2.2.1, e'.2.2.2.2.1]
    · rw [map_add, map_add, e.2.2.2.2.2, e'.2.2.2.2.2]
  have := Conn.intro S sum
  rwa [relClass_add _ _ e.1 e'.1, relClass_add _ _ e.2.1 e'.2.1, relClass_pull, relClass_pull,
    relClass_pull, relClass_pull] at this

theorem conn_smul (r : R) {x : RelCechH S.Q A q} {y : RelCechH S.F A (q + 1)}
    (h : S.Conn A q x y) : S.Conn A q (r • x) (r • y) := by
  obtain ⟨V, c, b, a, d, rfl, rfl⟩ := h
  have e : S.Data V q (r • c) (r • b) (r • a) := by
    refine ⟨Submodule.smul_mem _ r d.1, Submodule.smul_mem _ r d.2.1,
      Submodule.smul_mem _ r d.2.2.1, Submodule.smul_mem _ r d.2.2.2.1, ?_, ?_⟩
    · rw [map_smul, d.2.2.2.2.1]
    · rw [map_smul, map_smul, d.2.2.2.2.2]
  have := Conn.intro S e
  rwa [relClass_smul r c d.1, relClass_smul r a d.2.1] at this

theorem conn_sub {x x' : RelCechH S.Q A q} {y y' : RelCechH S.F A (q + 1)}
    (h : S.Conn A q x y) (h' : S.Conn A q x' y') : S.Conn A q (x - x') (y - y') := by
  have := S.conn_add h (S.conn_smul (-1 : R) h')
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

theorem conn_total [MetrizableSpace Z] (x : RelCechH S.Q A q) : ∃ y, S.Conn A q x y := by
  obtain ⟨V, c, hc, rfl⟩ := Sheaf.Limit.exists_representative x
  obtain ⟨W, m, hm⟩ := S.refine_image V q c
  set c' := m.pull (idCoeff S.Q) q c with hc'def
  have hc' : c' ∈ relCocycles S.Q W q := m.pull_cocycles _ _ c hc
  obtain ⟨b, hb, hbv, hπb⟩ := alt_lift S.π W q c' hc'.1.1 hc'.2 hm
  have hdc : HA.cechD S.Q W.cover q c' = 0 := hc'.1.2
  have hker : cmap S.π W.cover (q + 1) (HA.cechD S.G W.cover q b) = 0 := by
    rw [← cmap_d, hπb, hdc]
  choose a ha using fun t => S.exact' _ _ (congrFun hker t)
  have hia : cmap S.i W.cover (q + 1) a = HA.cechD S.G W.cover q b := funext ha
  have haalt : a ∈ HA.cechAlt S.F W.cover (q + 1) :=
    cmap_alt_rev S.i S.inj _ _ (hia ▸ cechD_alt _ _ hb)
  have havan : a ∈ relVanishing S.F W.cover W.sub (q + 1) :=
    cmap_van_rev S.i S.inj _ _ _ (hia ▸ d_van _ _ _ hbv)
  have had : HA.cechD S.F W.cover (q + 1) a = 0 := by
    apply cmap_inj S.i S.inj
    rw [← cmap_d, hia, cechD_cechD, map_zero]
  have d : S.Data W q c' b a := ⟨hc', ⟨⟨haalt, had⟩, havan⟩, hb, hbv, hπb, hia⟩
  refine ⟨relClass S.F A (q + 1) W a d.2.1, W, c', b, a, d, ?_, rfl⟩
  exact relClass_pull m c hc

/-- Lifting a relative alternating `Q`-cochain to `G`, after a refinement. -/
theorem refine_lift [MetrizableSpace Z] (V : PairCover Z A) (p : ℕ)
    (c : HA.CechCochains S.Q V.cover p) (hc : c ∈ HA.cechAlt S.Q V.cover p)
    (hv : c ∈ relVanishing S.Q V.cover V.sub p) :
    ∃ (W : PairCover Z A) (m : PairCoverMap (ContinuousMap.id Z) V W)
      (f : HA.CechCochains S.G W.cover p), f ∈ HA.cechAlt S.G W.cover p ∧
      f ∈ relVanishing S.G W.cover W.sub p ∧
      cmap S.π W.cover p f = m.pull (idCoeff S.Q) p c := by
  obtain ⟨W, m, hm⟩ := S.refine_image V p c
  obtain ⟨f, hf, hfv, hπf⟩ := alt_lift S.π W p _ (pull_alt m hc)
    (m.pull_vanishing (idCoeff S.Q) p c hv) hm
  exact ⟨W, m, f, hf, hfv, hπf⟩

/-- A `G`-cochain killed by `π` comes from a relative alternating `F`-cochain. -/
theorem pull_back (V : PairCover Z A) (p : ℕ) (z : HA.CechCochains S.G V.cover p)
    (hz : cmap S.π V.cover p z = 0) (halt : z ∈ HA.cechAlt S.G V.cover p)
    (hvan : z ∈ relVanishing S.G V.cover V.sub p) :
    ∃ g : HA.CechCochains S.F V.cover p, cmap S.i V.cover p g = z ∧
      g ∈ HA.cechAlt S.F V.cover p ∧ g ∈ relVanishing S.F V.cover V.sub p := by
  choose g hg using fun t => S.exact' _ _ (congrFun hz t)
  have hig : cmap S.i V.cover p g = z := funext hg
  exact ⟨g, hig, cmap_alt_rev S.i S.inj _ _ (hig ▸ halt),
    cmap_van_rev S.i S.inj _ _ _ (hig ▸ hvan)⟩

theorem conn_zero_aux [MetrizableSpace Z] (W : PairCover Z A)
    (c' : HA.CechCochains S.Q W.cover q) (b' : HA.CechCochains S.G W.cover q)
    (a' : HA.CechCochains S.F W.cover (q + 1)) (d' : S.Data W q c' b' a')
    (hm : c' ∈ relCoboundaries S.Q W q) : relClass S.F A (q + 1) W a' d'.2.1 = 0 := by
  cases q with
  | zero =>
    have h0 : c' = 0 := (Submodule.mem_bot R).1 hm
    obtain ⟨g, hig, hgalt, hgvan⟩ := S.pull_back W 0 b' (d'.2.2.2.2.1.trans h0) d'.2.2.1
      d'.2.2.2.1
    refine relClass_zero_of_cobound _ ⟨g, ⟨hgalt, hgvan⟩, ?_⟩
    apply cmap_inj S.i S.inj
    rw [← cmap_d, hig, d'.2.2.2.2.2]
  | succ k =>
    obtain ⟨e, ⟨healt, hevan⟩, hde⟩ := hm
    obtain ⟨W', n, f, hf, hfv, hπf⟩ := S.refine_lift W k e healt hevan
    have d'' := Data.pull S d' n
    rw [← relClass_pull n a' d'.2.1]
    have hz : cmap S.π W'.cover (k + 1)
        (n.pull (idCoeff S.G) (k + 1) b' - HA.cechD S.G W'.cover k f) = 0 := by
      rw [map_sub, d''.2.2.2.2.1, ← cmap_d, hπf, pull_d, hde, sub_self]
    obtain ⟨g, hig, hgalt, hgvan⟩ := S.pull_back W' (k + 1) _ hz
      (sub_mem d''.2.2.1 (cechD_alt _ _ hf)) (sub_mem d''.2.2.2.1 (d_van _ _ _ hfv))
    refine relClass_zero_of_cobound _ ⟨g, ⟨hgalt, hgvan⟩, ?_⟩
    apply cmap_inj S.i S.inj
    rw [← cmap_d, hig, d''.2.2.2.2.2, map_sub, cechD_cechD, sub_zero]

theorem conn_zero_left [MetrizableSpace Z] {y : RelCechH S.F A (q + 1)}
    (h : S.Conn A q 0 y) : y = 0 := by
  obtain ⟨V, c, b, a, d, hx, rfl⟩ := h
  obtain ⟨W, m, hm⟩ := (Sheaf.Limit.relClass_eq_zero_iff V c d.1).1 hx
  have d' := Data.pull S d m
  exact (relClass_pull m a d.2.1).symm.trans (S.conn_zero_aux W _ _ _ d' hm)

theorem conn_unique [MetrizableSpace Z] {x : RelCechH S.Q A q} {y y' : RelCechH S.F A (q + 1)}
    (h : S.Conn A q x y) (h' : S.Conn A q x y') : y = y' := by
  have := S.conn_sub h h'
  rw [sub_self] at this
  exact sub_eq_zero.1 (S.conn_zero_left this)

theorem conn_surj (y : RelCechH S.F A (q + 1)) : ∃ x, S.Conn A q x y := by
  obtain ⟨V, a, ha, rfl⟩ := Sheaf.Limit.exists_representative y
  have had : HA.cechD S.F V.cover (q + 1) a = 0 := ha.1.2
  have hz : cmap S.i V.cover (q + 1) a ∈ relCocycles S.G V (q + 1) := by
    refine ⟨⟨cmap_alt S.i _ _ ha.1.1, ?_⟩, cmap_van S.i _ _ _ ha.2⟩
    change HA.cechD S.G V.cover (q + 1) (cmap S.i V.cover (q + 1) a) = 0
    rw [cmap_d, had, map_zero]
  obtain ⟨b, ⟨hb, hbv⟩, hdb⟩ := S.disc.cocycle_coboundary V q _ hz
  have hπi : cmap S.π V.cover (q + 1) (cmap S.i V.cover (q + 1) a) = 0 :=
    funext fun t => S.comp _ _
  have hc : cmap S.π V.cover q b ∈ relCocycles S.Q V q := by
    refine ⟨⟨cmap_alt S.π _ _ hb, ?_⟩, cmap_van S.π _ _ _ hbv⟩
    change HA.cechD S.Q V.cover q (cmap S.π V.cover q b) = 0
    rw [cmap_d, hdb, hπi]
  have d : S.Data V q (cmap S.π V.cover q b) b a := ⟨hc, ha, hb, hbv, rfl, hdb.symm⟩
  exact ⟨relClass S.Q A q V _ d.1, V, _, b, a, d, rfl, rfl⟩

theorem conn_inj [MetrizableSpace Z] {k : ℕ} {x : RelCechH S.Q A (k + 1)}
    (h : S.Conn A (k + 1) x 0) : x = 0 := by
  obtain ⟨V, c, b, a, d, rfl, hy⟩ := h
  obtain ⟨W, m, hm⟩ := (Sheaf.Limit.relClass_eq_zero_iff V a d.2.1).1 hy
  have d' := Data.pull S d m
  rw [← relClass_pull m c d.1]
  obtain ⟨g, ⟨hgalt, hgvan⟩, hdg⟩ := hm
  have hz : m.pull (idCoeff S.G) (k + 1) b - cmap S.i W.cover (k + 1) g ∈
      relCocycles S.G W (k + 1) := by
    refine ⟨⟨sub_mem d'.2.2.1 (cmap_alt S.i _ _ hgalt), ?_⟩,
      sub_mem d'.2.2.2.1 (cmap_van S.i _ _ _ hgvan)⟩
    change HA.cechD S.G W.cover (k + 1)
      (m.pull (idCoeff S.G) (k + 1) b - cmap S.i W.cover (k + 1) g) = 0
    rw [map_sub, cmap_d, hdg, d'.2.2.2.2.2, sub_self]
  obtain ⟨e, ⟨he, hev⟩, hde⟩ := S.disc.cocycle_coboundary W k _ hz
  refine relClass_zero_of_cobound _ ⟨cmap S.π W.cover k e,
    ⟨cmap_alt S.π _ _ he, cmap_van S.π _ _ _ hev⟩, ?_⟩
  have hπg : cmap S.π W.cover (k + 1) (cmap S.i W.cover (k + 1) g) = 0 :=
    funext fun t => S.comp _ _
  rw [cmap_d, hde, map_sub, hπg, sub_zero, d'.2.2.2.2.1]

end Ses

/-! ### Degree zero is the module of sections vanishing on `A` -/

/-- Sections over `W` vanishing on `W ∩ A`. -/
def Gam (F : HA.OpenModule R Z) (A W : Opens Z) : Submodule R (F.obj W) :=
  LinearMap.ker (F.res W (W ⊓ A) inf_le_left).hom

section Zero

variable {F : HA.OpenModule R Z} {A : Opens Z}

def onCover (V : PairCover Z A) (σ : F.obj ⊤) : HA.CechCochains F V.cover 0 :=
  fun t => (F.res ⊤ (HA.cechPatch V.cover t) le_top).hom σ

theorem onCover_mem (V : PairCover Z A) {σ : F.obj ⊤} (hσ : σ ∈ Gam F A ⊤) :
    onCover V σ ∈ relCocycles F V 0 := by
  have hinj : ∀ t : Fin (0 + 1) → V.cover.ι, Function.Injective t := fun t a b _ => by
    rw [Fin.eq_zero a, Fin.eq_zero b]
  refine ⟨⟨⟨fun t ht => absurd (hinj t) ht, fun τ t => ?_⟩, ?_⟩,
    fun t ht => ?_⟩
  · have hτ : τ = 1 := Equiv.ext fun x => by
      rw [Fin.eq_zero (τ x), Fin.eq_zero ((1 : Equiv.Perm (Fin (0 + 1))) x)]
    subst hτ
    rw [map_one, Units.val_one, one_smul]
    exact F.res_res_apply _ _ _
  · change HA.cechD F V.cover 0 (onCover V σ) = 0
    funext t
    change ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) •
      (F.res _ _ (HA.cechPatch_le_comp V.cover t i.succAbove)).hom
        ((F.res ⊤ _ le_top).hom σ) = 0
    simp only [F.res_res_apply, Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one,
      pow_one, neg_smul, add_neg_cancel]
  · have hle : HA.cechPatch V.cover t ≤ ⊤ ⊓ A :=
      fun x hx => ⟨trivial, V.sub_le (t 0) (ht 0) (hx 0)⟩
    have h0 : (F.res ⊤ (⊤ ⊓ A) inf_le_left).hom σ = 0 := hσ
    have h := congrArg (F.res (⊤ ⊓ A) (HA.cechPatch V.cover t) hle).hom h0
    rw [map_zero] at h
    exact (F.res_res_apply _ _ _).symm.trans h

theorem pull_onCover {V W : PairCover Z A} (m : PairCoverMap (ContinuousMap.id Z) V W)
    (σ : F.obj ⊤) : m.pull (idCoeff F) 0 (onCover V σ) = onCover W σ :=
  funext fun _ => F.res_res_apply _ _ _

def h0At (V : PairCover Z A) : Gam F A ⊤ →ₗ[R] RelCechH F A 0 where
  toFun σ := relClass F A 0 V (onCover V σ.1) (onCover_mem V σ.2)
  map_add' σ τ := by
    have e : onCover V (σ + τ).1 = onCover V σ.1 + onCover V τ.1 :=
      funext fun t => map_add (F.res ⊤ (HA.cechPatch V.cover t) le_top).hom σ.1 τ.1
    exact (relClass_congr e (onCover_mem V (σ + τ).2)
      (add_mem (onCover_mem V σ.2) (onCover_mem V τ.2))).trans (relClass_add _ _ _ _)
  map_smul' r σ := by
    have e : onCover V (r • σ).1 = r • onCover V σ.1 :=
      funext fun t => map_smul (F.res ⊤ (HA.cechPatch V.cover t) le_top).hom r σ.1
    exact (relClass_congr e (onCover_mem V (r • σ).2)
      (Submodule.smul_mem _ r (onCover_mem V σ.2))).trans (relClass_smul r _ (onCover_mem V σ.2))

/-- `H^0` in terms of sections. -/
def h0 : Gam F A ⊤ →ₗ[R] RelCechH F A 0 := h0At (Sheaf.Limit.basic A)

theorem h0At_eq (V : PairCover Z A) (σ : Gam F A ⊤) : h0At V σ = h0 σ := by
  have key : ∀ (U W : PairCover Z A) (m : PairCoverMap (ContinuousMap.id Z) U W),
      h0At W σ = h0At U σ := by
    intro U W m
    refine (relClass_congr (pull_onCover m σ.1).symm (onCover_mem W σ.2)
      (m.pull_cocycles _ _ _ (onCover_mem U σ.2))).trans ?_
    exact relClass_pull m _ (onCover_mem U σ.2)
  exact (key V _ (Sheaf.Limit.fst V (Sheaf.Limit.basic A))).symm.trans
    (key _ _ (Sheaf.Limit.snd V (Sheaf.Limit.basic A)))

theorem glue0 (hF : HA.OpenSheafCondition F) (V : PairCover Z A)
    (c : HA.CechCochains F V.cover 0) (hc : c ∈ relCocycles F V 0) :
    ∃ σ : Gam F A ⊤, c = onCover V σ.1 := by
  obtain ⟨⟨-, hd⟩, hvan⟩ := hc
  let U : V.cover.ι → Opens Z := fun i => HA.cechPatch V.cover (fun _ : Fin 1 => i)
  have hcov : (⊤ : Opens Z) ≤ ⨆ i, U i := fun x _ => by
    obtain ⟨i, hi⟩ := V.cover.covers x
    exact Opens.mem_iSup.2 ⟨i, fun _ => hi⟩
  have tr : ∀ (s s' : Fin 1 → V.cover.ι) (_ : s = s') (O : Opens Z)
      (h : O ≤ HA.cechPatch V.cover s) (h' : O ≤ HA.cechPatch V.cover s'),
      (F.res _ O h).hom (c s) = (F.res _ O h').hom (c s') := by
    intro s s' e O h h'
    subst e
    rfl
  have compat : ∀ i j, (F.res (U i) (U i ⊓ U j) inf_le_left).hom (c fun _ => i) =
      (F.res (U j) (U i ⊓ U j) inf_le_right).hom (c fun _ => j) := by
    intro i j
    have hle : U i ⊓ U j ≤ HA.cechPatch V.cover (![i, j]) := fun x hx k => by
      fin_cases k
      · exact hx.1 0
      · exact hx.2 0
    have h := congrArg (fun z => (F.res _ (U i ⊓ U j) hle).hom (z (![i, j])))
      (show HA.cechD F V.cover 0 c = 0 from hd)
    simp only [Pi.zero_apply, map_zero] at h
    change (F.res _ (U i ⊓ U j) hle).hom (∑ k : Fin 2, ((-1 : ℤ) ^ (k : ℕ)) •
      (F.res _ _ (HA.cechPatch_le_comp V.cover (![i, j]) k.succAbove)).hom
        (c (![i, j] ∘ k.succAbove))) = 0 at h
    simp only [Fin.sum_univ_two, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_smul, map_add, map_neg, F.res_res_apply] at h
    rw [add_neg_eq_zero] at h
    have e0 : (![i, j] ∘ (0 : Fin 2).succAbove) = fun _ => j := by
      funext k
      fin_cases k
      rfl
    have e1 : (![i, j] ∘ (1 : Fin 2).succAbove) = fun _ => i := by
      funext k
      fin_cases k
      rfl
    have l0 : U i ⊓ U j ≤ HA.cechPatch V.cover (fun _ : Fin 1 => j) := inf_le_right
    have l1 : U i ⊓ U j ≤ HA.cechPatch V.cover (fun _ : Fin 1 => i) := inf_le_left
    exact ((tr _ _ e1 _ _ l1).symm.trans h.symm).trans (tr _ _ e0 _ _ l0)
  obtain ⟨σ, hσ⟩ := sheaf_glue hF ⊤ U (fun _ => le_top) hcov (fun i => c fun _ => i) compat
  have hres : onCover V σ = c := by
    funext t
    have e : t = fun _ => t 0 := funext fun k => by rw [Fin.eq_zero k]
    have h := hσ (t 0)
    have l : HA.cechPatch V.cover t ≤ U (t 0) := fun x hx _ => hx 0
    have h' := congrArg (F.res (U (t 0)) (HA.cechPatch V.cover t) l).hom h
    rw [F.res_res_apply] at h'
    refine h'.trans ?_
    exact (tr _ _ e.symm _ l le_rfl).trans (F.res_self_apply _ _)
  have hmem : σ ∈ Gam F A ⊤ := by
    change (F.res ⊤ (⊤ ⊓ A) inf_le_left).hom σ = 0
    refine sheaf_sep hF (⊤ ⊓ A) (fun i : V.sub => U i.1)
      (fun i x hx => ⟨trivial, V.sub_le i.1 i.2 (hx 0)⟩) (fun x hx => ?_) _ _ fun i => ?_
    · obtain ⟨i, hi, hxi⟩ := V.sub_covers x hx.2
      exact Opens.mem_iSup.2 ⟨⟨i, hi⟩, fun _ => hxi⟩
    · rw [map_zero, F.res_res_apply]
      exact (hσ i.1).trans (hvan _ fun _ => i.2)
  exact ⟨⟨σ, hmem⟩, hres.symm⟩

theorem h0_surj (hF : HA.OpenSheafCondition F) : Function.Surjective (h0 (F := F) (A := A)) := by
  intro x
  obtain ⟨V, c, hc, rfl⟩ := Sheaf.Limit.exists_representative x
  obtain ⟨σ, hσ⟩ := glue0 hF V c hc
  exact ⟨σ, (h0At_eq V σ).symm.trans (relClass_congr hσ.symm (onCover_mem V σ.2) hc)⟩

theorem h0_inj (hF : HA.OpenSheafCondition F) : Function.Injective (h0 (F := F) (A := A)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro σ hσ
  obtain ⟨W, m, hm⟩ := (Sheaf.Limit.relClass_eq_zero_iff (Sheaf.Limit.basic A) _
    (onCover_mem _ σ.2)).1 hσ
  have h0' : m.pull (idCoeff F) 0 (onCover (Sheaf.Limit.basic A) σ.1) = 0 :=
    (Submodule.mem_bot R).1 hm
  rw [pull_onCover] at h0'
  refine Subtype.ext (sheaf_sep hF ⊤ (fun i : W.cover.ι =>
    HA.cechPatch W.cover (fun _ : Fin 1 => i)) (fun _ => le_top) (fun x _ => ?_) _ _ fun i => ?_)
  · obtain ⟨i, hi⟩ := W.cover.covers x
    exact Opens.mem_iSup.2 ⟨i, fun _ => hi⟩
  · rw [ZeroMemClass.coe_zero, map_zero]
    exact congrFun h0' (fun _ => i)

end Zero

namespace Ses

variable (S : Ses R Z) {A : Opens Z}

theorem map_Gam {F G : HA.OpenModule R Z} (u : F.Hom G) {W : Opens Z} {σ : F.obj W}
    (hσ : σ ∈ Gam F A W) : (u.app (op W)).hom σ ∈ Gam G A W := by
  change (G.res W (W ⊓ A) inf_le_left).hom ((u.app (op W)).hom σ) = 0
  rw [← app_res]
  exact (congrArg _ (show (F.res W (W ⊓ A) inf_le_left).hom σ = 0 from hσ)).trans (map_zero _)

theorem cmap_onCover {F G : HA.OpenModule R Z} (u : F.Hom G) (V : PairCover Z A) (σ : F.obj ⊤) :
    cmap u V.cover 0 (onCover V σ) = onCover V ((u.app (op ⊤)).hom σ) :=
  funext fun _ => app_res u _ _

/-- The image of the sections of `G` lies in the kernel of the connecting relation. -/
theorem conn_image (τ : Gam S.G A ⊤) :
    S.Conn A 0 (h0 ⟨(S.π.app (op ⊤)).hom τ.1, map_Gam S.π τ.2⟩) 0 := by
  set V := Sheaf.Limit.basic A with hV
  have hb := onCover_mem V τ.2
  have hbd : HA.cechD S.G V.cover 0 (onCover V τ.1) = 0 := hb.1.2
  have hc : onCover V ((S.π.app (op ⊤)).hom τ.1) ∈ relCocycles S.Q V 0 :=
    onCover_mem V (map_Gam S.π τ.2)
  have d : S.Data V 0 (onCover V ((S.π.app (op ⊤)).hom τ.1)) (onCover V τ.1) 0 :=
    ⟨hc, zero_mem _, hb.1.1, hb.2, cmap_onCover _ _ _, by rw [map_zero, hbd]⟩
  have := Conn.intro S d
  rwa [relClass_zero'] at this

/-- In degree zero the kernel of the connecting relation is the image of the sections of `G`. -/
theorem conn_kernel [MetrizableSpace Z] {x : RelCechH S.Q A 0} (h : S.Conn A 0 x 0) :
    ∃ τ : Gam S.G A ⊤, x = h0 ⟨(S.π.app (op ⊤)).hom τ.1, map_Gam S.π τ.2⟩ := by
  obtain ⟨V, c, b, a, d, rfl, hy⟩ := h
  obtain ⟨W, m, hm⟩ := (Sheaf.Limit.relClass_eq_zero_iff V a d.2.1).1 hy
  have d' := Data.pull S d m
  obtain ⟨g, ⟨hgalt, hgvan⟩, hdg⟩ := hm
  have hz : m.pull (idCoeff S.G) 0 b - cmap S.i W.cover 0 g ∈ relCocycles S.G W 0 := by
    refine ⟨⟨sub_mem d'.2.2.1 (cmap_alt S.i _ _ hgalt), ?_⟩,
      sub_mem d'.2.2.2.1 (cmap_van S.i _ _ _ hgvan)⟩
    change HA.cechD S.G W.cover 0 (m.pull (idCoeff S.G) 0 b - cmap S.i W.cover 0 g) = 0
    rw [map_sub, cmap_d, hdg, d'.2.2.2.2.2, sub_self]
  obtain ⟨τ, hτ⟩ := glue0 S.disc.isSheaf W _ hz
  have hπg : cmap S.π W.cover 0 (cmap S.i W.cover 0 g) = 0 := funext fun t => S.comp _ _
  have e : m.pull (idCoeff S.Q) 0 c = onCover W ((S.π.app (op ⊤)).hom τ.1) := by
    rw [← cmap_onCover, ← hτ, map_sub, hπg, sub_zero, d'.2.2.2.2.1]
  refine ⟨τ, (relClass_pull m c d.1).symm.trans ?_⟩
  exact (relClass_congr e _ (onCover_mem W (map_Gam S.π τ.2))).trans
    (h0At_eq W ⟨_, map_Gam S.π τ.2⟩)

end Ses

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Sheaf.Assembly

end
