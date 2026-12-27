import ImplicitAtlas.Impl.Full.FA.SystemLift.Closed
import ImplicitAtlas.Impl.Full.FA.FlowCategory.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels.DerivedQuasiIso
import ImplicitAtlas.Specs.Full.FA.FlowCofibration

/-!
# Pardon, Lemma 7.4.8 for chain systems (Definition 7.5.1)

A chain system on `W` lifts along a termwise surjective quasi-isomorphism `π : Q → W` to an
equivariant chain system on `Q`.  The chains are constructed by induction on the codimension of the
strata posets, one orbit representative at a time.
-/

noncomputable section
namespace ImplicitAtlas.Full.FA.SystemLift

open CategoryTheory MonoidalCategory FreeResolution Resolution
open scoped Classical
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.LocalModels

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {R : Type} [CommRing R]

/-! ### One lift -/

theorem lift_step {K L : SuperComplex R} (f : K ⟶ L) (hqi : ∀ i, IsIso ((Hf R i).map f))
    (hs : ∀ i, Function.Surjective (lmap (f.f i))) (n : ℤ) (c : L.X n) (b : K.X (n + 1))
    (hb : dd1 K (n + 1) b = 0) (h : (f.f (n + 1)).hom b = dd1 L n c) :
    ∃ x : K.X n, (f.f n).hom x = c ∧ dd1 K n x = b := by
  have : QuasiIso f := ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 (hqi i)⟩
  obtain ⟨v, u, h1, h2⟩ := lift_of_quasiIso f (n - 1) n (n + 1) (n + 1 + 1) (by omega) rfl rfl
    b c hb h
  obtain ⟨u', hu'⟩ := hs (n - 1) u
  have hu : (f.f (n - 1)).hom u' = u := hu'
  refine ⟨v + (K.d (n - 1) n).hom u', ?_, ?_⟩
  · have hc := congrArg (fun φ => φ.hom u') (f.comm (n - 1) n)
    change (L.d (n - 1) n).hom ((f.f (n - 1)).hom u') =
      (f.f n).hom ((K.d (n - 1) n).hom u') at hc
    rw [map_add, ← hc, hu]
    exact h2
  · have h0 := congrArg (fun φ => φ.hom u') (K.d_comp_d (n - 1) n (n + 1))
    change (K.d n (n + 1)).hom ((K.d (n - 1) n).hom u') = 0 at h0
    change (K.d n (n + 1)).hom (v + (K.d (n - 1) n).hom u') = b
    rw [map_add, h0, add_zero]
    exact h1

/-! ### The action on generators and triples -/

variable {H : Type} [Group H] (ρ : GeneratorAction Z P H)

/-- The action on the total set of generators. -/
def gmap (g : H) (x : P.total) : P.total := ⟨x.1, ρ.act x.1 g x.2⟩

theorem gmap_one (x : P.total) : gmap ρ 1 x = x := by
  unfold gmap; rw [ρ.act_one]; exact Sigma.eta x

theorem gmap_mul (g h : H) (x : P.total) : gmap ρ (g * h) x = gmap ρ g (gmap ρ h x) := by
  unfold gmap; rw [ρ.act_mul]

theorem act_gmap (g : H) (x : P.total) : act (gmap ρ g x) = ρ.a g + act x := ρ.action_act _ _ _

theorem grd_gmap (g : H) (x : P.total) : grd (gmap ρ g x) = ρ.gr g + grd x := ρ.grade_act _ _ _

theorem pT_triple (g : H) (t : FlowTriple P) : pT (ρ.triple g t) = gmap ρ g (pT t) := rfl

theorem qT_triple (g : H) (t : FlowTriple P) : qT (ρ.triple g t) = gmap ρ g (qT t) := rfl

theorem deg_triple (g : H) (t : FlowTriple P) : deg (ρ.triple g t) = deg t := by
  rw [deg_eq, deg_eq, pT_triple, qT_triple, grd_gmap, grd_gmap,
    show (ρ.triple g t).n = t.n from rfl]
  ring

theorem valid_triple (g : H) {t : FlowTriple P} {k : ℕ} {x : P.total} (h : Valid t k x) :
    Valid (ρ.triple g t) k (gmap ρ g x) :=
  ⟨h.le, h.vert,
    h.left.imp id (fun h' => by rw [pT_triple, act_gmap, act_gmap]; linarith),
    h.right.imp id (fun h' => by rw [qT_triple, act_gmap, act_gmap]; linarith)⟩

theorem valid_triple_iff (g : H) (t : FlowTriple P) (k : ℕ) (x : P.total) :
    Valid (ρ.triple g t) k (gmap ρ g x) ↔ Valid t k x := by
  refine ⟨fun h => ?_, valid_triple ρ g⟩
  have h' := valid_triple ρ g⁻¹ h
  rw [ρ.triple_inv, ← gmap_mul, inv_mul_cancel, gmap_one] at h'
  exact h'

theorem triple_ofTotal (g : H) {n : ℕ} (σ : Z.cell n) (p q : P.total)
    (hp : p.1 = Z.vertex σ) (hq : q.1 = Z.lastVertex σ)
    (h : 0 < n ∨ P.action p.1 p.2 < P.action q.1 q.2)
    (hp' : (gmap ρ g p).1 = Z.vertex σ) (hq' : (gmap ρ g q).1 = Z.lastVertex σ)
    (h' : 0 < n ∨ P.action (gmap ρ g p).1 (gmap ρ g p).2 <
      P.action (gmap ρ g q).1 (gmap ρ g q).2) :
    ρ.triple g (FlowTriple.ofTotal σ p q hp hq h) =
      FlowTriple.ofTotal σ (gmap ρ g p) (gmap ρ g q) hp' hq' h' := by
  obtain ⟨zp, p⟩ := p
  obtain ⟨zq, q⟩ := q
  change zp = _ at hp
  change zq = _ at hq
  subst hp hq
  rfl

theorem triple_sub (g : H) (t : FlowTriple P) {pos : FactorPos t.n} {p q p' q' : P.total}
    {hp : p.1 = Z.vertexAt t.σ pos.first} {hq : q.1 = Z.vertexAt t.σ pos.last}
    {h : 0 < pos.m ∨ P.action p.1 p.2 < P.action q.1 q.2}
    (ep : gmap ρ g p = p') (eq : gmap ρ g q = q')
    {hp' : p'.1 = Z.vertexAt t.σ pos.first} {hq' : q'.1 = Z.vertexAt t.σ pos.last}
    {h' : 0 < pos.m ∨ P.action p'.1 p'.2 < P.action q'.1 q'.2} :
    ρ.triple g (t.sub pos p q hp hq h) = (ρ.triple g t).sub pos p' q' hp' hq' h' := by
  subst ep eq
  exact triple_ofTotal ρ g _ _ _ _ _ _ _ _ _

theorem lft_triple (g : H) (t : FlowTriple P) (k : ℕ) (x : P.total) :
    lft (ρ.triple g t) k (gmap ρ g x) = ρ.triple g (lft t k x) := by
  by_cases h : Valid t k x
  · have h' := valid_triple ρ g h
    rw [lft_eq h, lft_eq h']
    unfold FlowTriple.left
    exact (triple_sub ρ g t (p := ⟨_, t.p⟩) (q := ⟨_, genV h⟩) rfl
      ((congrArg (gmap ρ g) (genV_total h)).trans (genV_total h').symm)).symm
  · have h' : ¬ Valid (ρ.triple g t) k (gmap ρ g x) := fun h' =>
      h ((valid_triple_iff ρ g t k x).1 h')
    unfold lft
    rw [dif_neg h, dif_neg h']

theorem rgt_triple (g : H) (t : FlowTriple P) (k : ℕ) (x : P.total) :
    rgt (ρ.triple g t) k (gmap ρ g x) = ρ.triple g (rgt t k x) := by
  by_cases h : Valid t k x
  · have h' := valid_triple ρ g h
    rw [rgt_eq h, rgt_eq h']
    unfold FlowTriple.right
    exact (triple_sub ρ g t (p := ⟨_, genV h⟩) (q := ⟨_, t.q⟩)
      ((congrArg (gmap ρ g) (genV_total h)).trans (genV_total h').symm) rfl).symm
  · have h' : ¬ Valid (ρ.triple g t) k (gmap ρ g x) := fun h' =>
      h ((valid_triple_iff ρ g t k x).1 h')
    unfold rgt
    rw [dif_neg h, dif_neg h']

theorem omt_triple (g : H) (t : FlowTriple P) (j : ℕ) :
    omt (ρ.triple g t) j = ρ.triple g (omt t j) := by
  by_cases h : 0 < j ∧ j < t.n
  · have h' : 0 < j ∧ j < (ρ.triple g t).n := h
    rw [omt_eq h, omt_eq h']
    unfold FlowTriple.omit
    exact (triple_sub ρ g t (p := ⟨_, t.p⟩) (q := ⟨_, t.q⟩) rfl rfl).symm
  · have h' : ¬ (0 < j ∧ j < (ρ.triple g t).n) := h
    unfold omt
    rw [dif_neg h, dif_neg h']

theorem triple_free {g : H} {s : FlowTriple P} (h : ρ.triple g s = s) : g = 1 := by
  have hp := congrArg pT h
  rw [pT_triple] at hp
  unfold gmap pT at hp
  exact ρ.free _ g s.p (eq_of_heq (Sigma.mk.inj_iff.1 hp).2)

theorem triple_cancel {g h : H} {s : FlowTriple P} (e : ρ.triple g s = ρ.triple h s) : g = h := by
  have : ρ.triple (h⁻¹ * g) s = s := by rw [ρ.triple_mul, e, ρ.triple_inv]
  exact (inv_mul_eq_one.1 (triple_free ρ this)).symm

/-! ### Orbit representatives -/

/-- The orbit relation on triples. -/
def orb : Setoid (FlowTriple P) :=
  ⟨fun s t => ∃ g : H, ρ.triple g s = t,
    ⟨fun s => ⟨1, ρ.triple_one s⟩,
      fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h, ρ.triple_inv]⟩,
      fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [ρ.triple_mul, h, h']⟩⟩⟩

/-- The chosen representative of the orbit of `t`. -/
def orep (t : FlowTriple P) : FlowTriple P := (Quotient.mk (orb ρ) t).out

theorem orep_spec (t : FlowTriple P) : ∃ g : H, ρ.triple g (orep ρ t) = t :=
  Quotient.mk_out (s := orb ρ) t

/-- The group element moving the representative to `t`. -/
def gel (t : FlowTriple P) : H := (orep_spec ρ t).choose

theorem gel_spec (t : FlowTriple P) : ρ.triple (gel ρ t) (orep ρ t) = t :=
  (orep_spec ρ t).choose_spec

theorem orep_triple (h : H) (t : FlowTriple P) : orep ρ (ρ.triple h t) = orep ρ t := by
  have e : Quotient.mk (orb ρ) t = Quotient.mk (orb ρ) (ρ.triple h t) :=
    Quotient.sound (s := orb ρ) ⟨h, rfl⟩
  unfold orep
  rw [e]

theorem orep_orep (t : FlowTriple P) : orep ρ (orep ρ t) = orep ρ t := by
  have h := orep_triple ρ (gel ρ t) (orep ρ t)
  rw [gel_spec] at h
  exact h.symm

theorem gel_triple (h : H) (t : FlowTriple P) : gel ρ (ρ.triple h t) = h * gel ρ t := by
  apply triple_cancel ρ (s := orep ρ t)
  have e := gel_spec ρ (ρ.triple h t)
  rw [orep_triple] at e
  rw [e, ρ.triple_mul, gel_spec]

/-! ### The action on an F-module -/

theorem heq_comp_eqToHom {X Y Y' : SuperComplex R} (f : X ⟶ Y) (g : X ⟶ Y') (h : Y = Y')
    (hfg : HEq f g) : f ≫ eqToHom h = g := by
  subst h
  rw [eqToHom_refl, Category.comp_id]
  exact eq_of_heq hfg

theorem cst_heq {K : SuperComplex R} {i j : ℤ} (h : i = j) (v : K.X i) : HEq (cst K h v) v := by
  subst h
  rw [cst_rfl]

theorem hom_cst {K L : SuperComplex R} (f : K ⟶ L) {m n : ℤ} (h : m = n) (v : K.X m) :
    (f.f n).hom (cst K h v) = cst L h ((f.f m).hom v) := by
  subst h
  rw [cst_rfl, cst_rfl]

variable {Q W : FModule (SuperComplex R) P}
  (actQ : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t))

theorem eqToHom_f_heq {s t : FlowTriple P} (h : s = t) (n : ℤ) (v : (Q.obj s).X n) :
    HEq (((eqToHom (congrArg Q.obj h)).f n).hom v) v := by
  subst h
  simp

/-- The action on chains of degree `deg s`. -/
def gpush (g : H) (s : FlowTriple P) :
    (Q.obj s).X (deg s) →ₗ[R] (Q.obj (ρ.triple g s)).X (deg (ρ.triple g s)) :=
  (cst _ (deg_triple ρ g s).symm).comp ((actQ g s).f (deg s)).hom

/-- The action on chains of degree `deg s + 1`. -/
def gpush1 (g : H) (s : FlowTriple P) :
    (Q.obj s).X (deg s + 1) →ₗ[R] (Q.obj (ρ.triple g s)).X (deg (ρ.triple g s) + 1) :=
  (cst _ (show deg s + 1 = deg (ρ.triple g s) + 1 by rw [deg_triple])).comp
    ((actQ g s).f (deg s + 1)).hom

theorem gpush_apply (g : H) (s : FlowTriple P) (v : (Q.obj s).X (deg s)) :
    gpush ρ actQ g s v = cst _ (deg_triple ρ g s).symm (((actQ g s).f (deg s)).hom v) := rfl

theorem gpush_congr {g g' : H} {s s' : FlowTriple P} (hg : g = g') (hs : s = s')
    {v : (Q.obj s).X (deg s)} {v' : (Q.obj s').X (deg s')} (hv : HEq v v') :
    HEq (gpush ρ actQ g s v) (gpush ρ actQ g' s' v') := by
  subst hg hs
  rw [eq_of_heq hv]

theorem dd1_gpush (g : H) (s : FlowTriple P) (v : (Q.obj s).X (deg s)) :
    dd1 (Q.obj (ρ.triple g s)) (deg (ρ.triple g s)) (gpush ρ actQ g s v) =
      gpush1 ρ actQ g s (dd1 (Q.obj s) (deg s) v) := by
  rw [gpush_apply, dd1_cst, hom_d_apply]
  rfl

theorem gpush_one (hone : ∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t))) (s : FlowTriple P)
    (v : (Q.obj s).X (deg s)) : HEq (gpush ρ actQ 1 s v) v := by
  have h1 := heq_comp_eqToHom (actQ 1 s) (𝟙 (Q.obj s)) (congrArg Q.obj (ρ.triple_one s)) (hone s)
  have e := congrArg (fun φ => (φ.f (deg s)).hom v) h1
  rw [gpush_apply]
  exact (cst_heq _ _).trans
    ((eqToHom_f_heq (Q := Q) (ρ.triple_one s) (deg s) _).symm.trans (heq_of_eq e))

variable (hmul : ∀ g h t, HEq (actQ (g * h) t) (actQ h t ≫ actQ g (ρ.triple h t)))

include hmul in
theorem gpush_mul (h g : H) (r : FlowTriple P) (v : (Q.obj r).X (deg r)) :
    HEq (gpush ρ actQ (h * g) r v)
      (gpush ρ actQ h (ρ.triple g r) (gpush ρ actQ g r v)) := by
  have h1 := heq_comp_eqToHom (actQ (h * g) r) (actQ g r ≫ actQ h (ρ.triple g r))
    (congrArg Q.obj (ρ.triple_mul h g r)) (hmul h g r)
  have e := congrArg (fun φ => (φ.f (deg r)).hom v) h1
  rw [gpush_apply, gpush_apply ρ actQ h, gpush_apply ρ actQ g, hom_cst]
  refine (cst_heq _ _).trans (HEq.trans ?_ (cst_heq _ _).symm)
  refine HEq.trans ?_ (cst_heq _ _).symm
  exact (eqToHom_f_heq (Q := Q) (ρ.triple_mul h g r) (deg r) _).symm.trans (heq_of_eq e)

include hmul in
theorem supp_act (hone : ∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t))) (g : H) {t : FlowTriple P}
    (ht : Q.Supp t) : Q.Supp (ρ.triple g t) := by
  induction ht with
  | nonzero t h =>
    refine FModule.Supp.nonzero _ fun hi => h ?_
    rw [SuperComplex.isInitialObj_iff] at hi ⊢
    intro n
    have h1 : HEq (actQ g t ≫ actQ g⁻¹ (ρ.triple g t)) (𝟙 (Q.obj t)) := by
      refine (hmul g⁻¹ g t).symm.trans (HEq.trans ?_ (hone t))
      rw [inv_mul_cancel]
    have h2 := heq_comp_eqToHom _ _ (congrArg Q.obj (ρ.triple_inv g t)) h1
    have key : ∀ v : (Q.obj t).X n,
        ((actQ g⁻¹ (ρ.triple g t) ≫ eqToHom (congrArg Q.obj (ρ.triple_inv g t))).f n).hom
          (((actQ g t).f n).hom v) = v := fun v => by
      have h3 : actQ g t ≫ (actQ g⁻¹ (ρ.triple g t) ≫
          eqToHom (congrArg Q.obj (ρ.triple_inv g t))) = 𝟙 _ := by
        rw [← Category.assoc]; exact h2
      exact congrArg (fun φ => (φ.f n).hom v) h3
    have := hi n
    refine ⟨fun a b => ?_⟩
    calc a = _ := (key a).symm
      _ = _ := congrArg _ (Subsingleton.elim _ _)
      _ = b := key b
  | prod t k q hl hr _ _ ihl ihr =>
    have hv : Valid t k.val ⟨_, q⟩ :=
      ⟨Nat.le_of_lt_succ k.isLt, (vx_of_lt t k.isLt).symm, hl, hr⟩
    have hv' := valid_triple ρ g hv
    have el : lft t k.val ⟨_, q⟩ = t.left k q hl := by rw [lft_eq hv]; rfl
    have er : rgt t k.val ⟨_, q⟩ = t.right k q hr := by rw [rgt_eq hv]; rfl
    rw [← el, ← lft_triple, lft_eq hv'] at ihl
    rw [← er, ← rgt_triple, rgt_eq hv'] at ihr
    exact FModule.Supp.prod _ _ _ hv'.hl hv'.hr ihl ihr
  | face t k h0 hn _ ih =>
    have h : 0 < k.val ∧ k.val < t.n := ⟨h0, hn⟩
    have h' : 0 < k.val ∧ k.val < (ρ.triple g t).n := h
    have e : omt t k.val = t.omit k h0 hn := by rw [omt_eq h]
    rw [← e, ← omt_triple, omt_eq h'] at ih
    exact FModule.Supp.face _ _ _ _ ih

/-! ### The measure of the induction -/

variable (Q) in
/-- The maximal codimension of a stratum. -/
def nuQ (t : FlowTriple P) : ℕ := sSup (Set.range fun s : FModule.Strata Q t => s.codim)

variable (Q) in
/-- The invariant version of `nuQ`. -/
def muQ (t : FlowTriple P) : ℕ := sInf (Set.range fun g : H => nuQ Q (ρ.triple g t))

variable (hfin : ∀ t, Finite (FModule.Strata Q t))

include hfin in
theorem le_nuQ {t : FlowTriple P} (s : FModule.Strata Q t) : s.codim ≤ nuQ Q t := by
  have := hfin t
  exact le_csSup (Set.finite_range _).bddAbove ⟨s, rfl⟩

include hfin in
theorem exists_nuQ {t : FlowTriple P} (h : Q.Supp t) :
    ∃ s : FModule.Strata Q t, s.codim = nuQ Q t := by
  have := hfin t
  exact Nat.sSup_mem (s := Set.range fun s : FModule.Strata Q t => s.codim)
    ⟨_, ⟨FModule.Strata.top Q t h, rfl⟩⟩ (Set.finite_range _).bddAbove

theorem muQ_triple (g : H) (t : FlowTriple P) : muQ ρ Q (ρ.triple g t) = muQ ρ Q t := by
  unfold muQ
  congr 1
  ext m
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k * g, ?_⟩
    show nuQ Q (ρ.triple (k * g) t) = nuQ Q (ρ.triple k (ρ.triple g t))
    rw [ρ.triple_mul]
  · rintro ⟨k, rfl⟩
    refine ⟨k * g⁻¹, ?_⟩
    show nuQ Q (ρ.triple (k * g⁻¹) (ρ.triple g t)) = nuQ Q (ρ.triple k t)
    rw [← ρ.triple_mul, inv_mul_cancel_right]

theorem muQ_le (t : FlowTriple P) : muQ ρ Q t ≤ nuQ Q t := by
  have h : muQ ρ Q t ≤ nuQ Q (ρ.triple 1 t) := Nat.sInf_le ⟨1, rfl⟩
  rwa [ρ.triple_one] at h

theorem exists_muQ (t : FlowTriple P) : ∃ g : H, nuQ Q (ρ.triple g t) = muQ ρ Q t :=
  Nat.sInf_mem (s := Set.range fun g : H => nuQ Q (ρ.triple g t)) ⟨_, ⟨1, rfl⟩⟩

theorem muQ_orep (t : FlowTriple P) : muQ ρ Q (orep ρ t) = muQ ρ Q t := by
  rw [← muQ_triple ρ (gel ρ t) (orep ρ t), gel_spec]

include hfin in
theorem nuQ_prod {u : FlowTriple P} {k : ℕ} {y : P.total} (hv : Valid u k y)
    (hl : Q.Supp (lft u k y)) (hr : Q.Supp (rgt u k y)) :
    nuQ Q (lft u k y) < nuQ Q u ∧ nuQ Q (rgt u k y) < nuQ Q u := by
  rw [lft_eq hv] at hl ⊢
  rw [rgt_eq hv] at hr ⊢
  obtain ⟨a, ha⟩ := exists_nuQ hfin hl
  obtain ⟨b, hb⟩ := exists_nuQ hfin hr
  have h1 := le_nuQ hfin (FModule.Strata.product Q u ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv)
    hv.hl hv.hr a (FModule.Strata.top Q _ hr))
  have h2 := le_nuQ hfin (FModule.Strata.product Q u ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv)
    hv.hl hv.hr (FModule.Strata.top Q _ hl) b)
  rw [FModule.Strata.codim_product] at h1 h2
  omega

section Measure

variable (hone : ∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t)))

include hfin hmul hone in
theorem muQ_prod {t : FlowTriple P} {k : ℕ} {x : P.total} (hv : Valid t k x)
    (hl : Q.Supp (lft t k x)) (hr : Q.Supp (rgt t k x)) :
    muQ ρ Q (lft t k x) < muQ ρ Q t ∧ muQ ρ Q (rgt t k x) < muQ ρ Q t := by
  obtain ⟨g, hg⟩ := exists_muQ ρ (Q := Q) t
  have hv' := valid_triple ρ g hv
  have hl' := supp_act ρ actQ hmul hone g hl
  have hr' := supp_act ρ actQ hmul hone g hr
  rw [← lft_triple] at hl'
  rw [← rgt_triple] at hr'
  have key := nuQ_prod hfin hv' hl' hr'
  constructor
  · have h1 := muQ_le ρ (Q := Q) (lft (ρ.triple g t) k (gmap ρ g x))
    rw [lft_triple, muQ_triple] at h1
    rw [lft_triple] at key
    have := key.1
    omega
  · have h1 := muQ_le ρ (Q := Q) (rgt (ρ.triple g t) k (gmap ρ g x))
    rw [rgt_triple, muQ_triple] at h1
    rw [rgt_triple] at key
    have := key.2
    omega

include hfin hmul hone in
theorem muQ_face {t : FlowTriple P} {j : ℕ} (hj : 0 < j ∧ j < t.n) (hs : Q.Supp (omt t j)) :
    muQ ρ Q (omt t j) < muQ ρ Q t := by
  obtain ⟨g, hg⟩ := exists_muQ ρ (Q := Q) t
  have hs' := supp_act ρ actQ hmul hone g hs
  rw [← omt_triple] at hs'
  have hj' : 0 < j ∧ j < (ρ.triple g t).n := hj
  have key : nuQ Q (omt (ρ.triple g t) j) < nuQ Q (ρ.triple g t) := by
    rw [omt_eq hj'] at hs' ⊢
    obtain ⟨a, ha⟩ := exists_nuQ hfin hs'
    have h1 := le_nuQ hfin (FModule.Strata.innerFace Q (ρ.triple g t)
      ⟨j, Nat.lt_succ_of_lt hj'.2⟩ hj'.1 hj'.2 a)
    rw [FModule.Strata.codim_innerFace] at h1
    omega
  have h1 := muQ_le ρ (Q := Q) (omt (ρ.triple g t) j)
  rw [omt_triple, muQ_triple] at h1
  rw [omt_triple] at key
  omega

end Measure

/-! ### The terms of `μ` for an arbitrary decomposition -/

theorem P2_congr (M : FModule (SuperComplex R) P) (F : ∀ s : FlowTriple P, (M.obj s).X (deg s))
    {t A B A' B' : FlowTriple P} (d : ProdDatum t A B) (d' : ProdDatum t A' B') (hA : A = A')
    (hB : B = B') (hk : d.k = d'.k) (hq : HEq d.q d'.q) (h : deg A + deg B = deg t + 1)
    (h' : deg A' + deg B' = deg t + 1) :
    P2 M d (deg A) (deg B) (deg t + 1) h (F A) (F B) =
      P2 M d' (deg A') (deg B') (deg t + 1) h' (F A') (F B') := by
  subst hA hB
  obtain ⟨k, q, hl, hr, eA, eB⟩ := d
  obtain ⟨k', q', hl', hr', eA', eB'⟩ := d'
  dsimp only at hk hq
  subst hk
  cases eq_of_heq hq
  rfl

theorem pTerm_datum (M : FModule (SuperComplex R) P) (F : ∀ s : FlowTriple P, (M.obj s).X (deg s))
    {t A B : FlowTriple P} (d : ProdDatum t A B) (h : deg A + deg B = deg t + 1) :
    pTerm M F t d.k.val ⟨_, d.q⟩ = P2 M d (deg A) (deg B) (deg t + 1) h (F A) (F B) := by
  have hv : Valid t d.k.val ⟨_, d.q⟩ :=
    ⟨Nat.le_of_lt_succ d.k.isLt, (vx_of_lt t d.k.isLt).symm, d.hl, d.hr⟩
  rw [pTerm, dif_pos hv]
  refine P2_congr M F (prodData hv) d ?_ ?_ rfl ?_ _ _
  · rw [lft_eq hv]; exact d.left_eq
  · rw [rgt_eq hv]; exact d.right_eq
  · show HEq (genV hv) d.q
    exact cast_heq _ _

theorem F1_congr (M : FModule (SuperComplex R) P) (F : ∀ s : FlowTriple P, (M.obj s).X (deg s))
    {t X X' : FlowTriple P} (e : FaceDatum t X) (e' : FaceDatum t X') (hX : X = X')
    (hk : e.k = e'.k) (h : deg X = deg t + 1) (h' : deg X' = deg t + 1) :
    F1 M e (deg t + 1) (cst (M.obj X) h (F X)) =
      F1 M e' (deg t + 1) (cst (M.obj X') h' (F X')) := by
  subst hX
  obtain ⟨k, h0, hn, eX⟩ := e
  obtain ⟨k', h0', hn', eX'⟩ := e'
  dsimp only at hk
  subst hk
  rfl

theorem fTerm_datum (M : FModule (SuperComplex R) P) (F : ∀ s : FlowTriple P, (M.obj s).X (deg s))
    {t X : FlowTriple P} (e : FaceDatum t X) (h : deg X = deg t + 1) :
    fTerm M F t e.k.val = F1 M e (deg t + 1) (cst _ h (F X)) := by
  have hj : 0 < e.k.val ∧ e.k.val < t.n := ⟨e.h0, e.hn⟩
  rw [fTerm, dif_pos hj]
  exact F1_congr M F (faceData hj) e (by rw [omt_eq hj]; exact e.omit_eq) rfl _ _

theorem P2_cst_both (M : FModule (SuperComplex R) P) {t A B : FlowTriple P} (d : ProdDatum t A B)
    {i j n i' j' n' : ℤ} (hi : i = i') (hj : j = j') (hn : n = n') (h : i + j = n)
    (h' : i' + j' = n') (a : (M.obj A).X i) (b : (M.obj B).X j) :
    P2 M d i' j' n' h' (cst _ hi a) (cst _ hj b) = cst _ hn (P2 M d i j n h a b) := by
  subst hi hj hn
  simp only [cst_rfl]

theorem bdry_congr (M : FModule (SuperComplex R) P)
    (F G : ∀ s : FlowTriple P, (M.obj s).X (deg s)) (t : FlowTriple P)
    (S : FlowTriple P → Prop) (h0 : ∀ s, ¬ S s → F s = 0 ∧ G s = 0)
    (h1 : ∀ k x, Valid t k x → S (lft t k x) → S (rgt t k x) →
      F (lft t k x) = G (lft t k x) ∧ F (rgt t k x) = G (rgt t k x))
    (h2 : ∀ j, 0 < j ∧ j < t.n → S (omt t j) → F (omt t j) = G (omt t j)) :
    bdry M F t = bdry M G t := by
  have hp : ∀ k x, pTerm M F t k x = pTerm M G t k x := by
    intro k x
    by_cases hv : Valid t k x
    swap
    · rw [pTerm, pTerm, dif_neg hv, dif_neg hv]
    rw [pTerm, pTerm, dif_pos hv, dif_pos hv]
    by_cases hl : S (lft t k x)
    swap
    · rw [(h0 _ hl).1, (h0 _ hl).2]; simp only [map_zero, LinearMap.zero_apply]
    by_cases hr : S (rgt t k x)
    swap
    · rw [(h0 _ hr).1, (h0 _ hr).2]; simp only [map_zero]
    rw [(h1 k x hv hl hr).1, (h1 k x hv hl hr).2]
  have hf : ∀ j, fTerm M F t j = fTerm M G t j := by
    intro j
    by_cases hj : 0 < j ∧ j < t.n
    swap
    · rw [fTerm, fTerm, dif_neg hj, dif_neg hj]
    rw [fTerm, fTerm, dif_pos hj, dif_pos hj]
    by_cases hs : S (omt t j)
    · rw [h2 j hj hs]
    · rw [(h0 _ hs).1, (h0 _ hs).2]
  unfold bdry
  simp only [hp, hf]

theorem bdry_zero (M : FModule (SuperComplex R) P) (F : ∀ s : FlowTriple P, (M.obj s).X (deg s))
    (t : FlowTriple P)
    (h1 : ∀ k x, Valid t k x → F (lft t k x) = 0 ∨ F (rgt t k x) = 0)
    (h2 : ∀ j, 0 < j ∧ j < t.n → F (omt t j) = 0) : bdry M F t = 0 := by
  have hp : ∀ k x, pTerm M F t k x = 0 := by
    intro k x
    by_cases hv : Valid t k x
    swap
    · rw [pTerm, dif_neg hv]
    rw [pTerm, dif_pos hv]
    rcases h1 k x hv with h | h
    · rw [h, map_zero, LinearMap.zero_apply]
    · rw [h, map_zero]
  have hf : ∀ j, fTerm M F t j = 0 := by
    intro j
    by_cases hj : 0 < j ∧ j < t.n
    swap
    · rw [fTerm, dif_neg hj]
    rw [fTerm, dif_pos hj, h2 j hj, map_zero, map_zero]
  unfold bdry
  simp [hp, hf]

/-! ### The sum over the middle generators -/

theorem sum_middle (M : FModule (SuperComplex R) P) (F : ∀ s : FlowTriple P, (M.obj s).X (deg s))
    (t : FlowTriple P) (k : ℕ) (hk : k < t.n + 1)
    (φ : MiddleIndexR t k →₀ (M.obj t).X (deg t + 1))
    (hφ : ∀ m, φ m = pTerm M F t k ⟨_, m.2⟩) :
    (φ.sum fun _ x => x) = ∑ᶠ x : P.total, pTerm M F t k x := by
  have e1 : (φ.sum fun _ x => x) = ∑ᶠ m, φ m :=
    (finsum_eq_sum_of_support_subset (⇑φ) (s := φ.support)
      (by rw [Finsupp.fun_support_eq])).symm
  let emb : MiddleIndexR t k → P.total := fun m => ⟨_, m.2⟩
  have hinj : Function.Injective emb := by
    rintro ⟨h, q⟩ ⟨h', q'⟩ e
    have := eq_of_heq (Sigma.mk.inj_iff.1 e).2
    subst this
    rfl
  have hsup : Function.support (fun x => pTerm M F t k x) ⊆ Set.range emb := by
    intro x hx
    have hv := (pTerm_ne M F hx).1
    exact ⟨⟨hk, genV hv⟩, genV_total hv⟩
  calc (φ.sum fun _ x => x) = ∑ᶠ m, φ m := e1
    _ = ∑ᶠ m, pTerm M F t k (emb m) := finsum_congr hφ
    _ = ∑ᶠ x ∈ Set.range emb, pTerm M F t k x :=
        (finsum_mem_range (f := fun x => pTerm M F t k x) hinj).symm
    _ = ∑ᶠ x, pTerm M F t k x := by rw [finsum_mem_def, Set.indicator_eq_self.2 hsup]

theorem sys_eq_bdry (M : FModule (SuperComplex R) P)
    (F : ∀ s : FlowTriple P, (M.obj s).X (deg s)) (t : FlowTriple P)
    (products : ∀ k, MiddleIndexR t k →₀ (M.obj t).X (deg t + 1))
    (faces : ℕ → (M.obj t).X (deg t + 1))
    (hp : ∀ k, k < t.n + 1 → ∀ m, products k m = pTerm M F t k ⟨_, m.2⟩)
    (hf : ∀ j, 0 < j ∧ j < t.n → faces j = fTerm M F t j) :
    systemBoundaryR t.n (P.grade _ t.p) products faces = bdry M F t := by
  unfold systemBoundaryR bdry
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [sum_middle M F t k (Finset.mem_range.1 hk) (products k) (hp k (Finset.mem_range.1 hk))]
    rfl
  · have h1 : (∑ j ∈ Finset.Ico 1 t.n, flowSign j (P.grade _ t.p) • faces j) =
        ∑ j ∈ Finset.Ico 1 t.n, eps t j • fTerm M F t j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hf j (by simp only [Finset.mem_Ico] at hj; omega)]
      rfl
    rw [h1]
    refine Finset.sum_subset (fun j hj => ?_) fun j hj1 hj => ?_
    · simp only [Finset.mem_Ico] at hj
      simp only [Finset.mem_range]; omega
    · simp only [Finset.mem_range] at hj1
      simp only [Finset.mem_Ico] at hj
      rw [fTerm, dif_neg (show ¬ (0 < j ∧ j < t.n) by omega), smul_zero]

theorem bdry_of_chain (M : FModule (SuperComplex R) P)
    (c : Resolution.ChainSystemData M FreeResolution.cochainDegree) (t : FlowTriple P) :
    dd1 (M.obj t) (deg t) (c.chain t) = bdry M c.chain t := by
  rw [show dd1 (M.obj t) (deg t) (c.chain t) =
    systemBoundaryR t.n (P.grade _ t.p) (c.products t) (c.faces t) from c.boundary t]
  refine sys_eq_bdry M c.chain t _ _ (fun k hk m => ?_) (fun j hj => ?_)
  · obtain ⟨h, q⟩ := m
    by_cases hm : Valid t k ⟨_, q⟩
    · have e := c.products_eq hdeg t ⟨k, h⟩ q hm.left hm.right
      have e' := pTerm_datum M c.chain
        (⟨⟨k, h⟩, q, hm.left, hm.right, rfl, rfl⟩ : ProdDatum t _ _)
        (hdeg.prod t ⟨k, h⟩ q hm.left hm.right)
      refine e.trans (Eq.trans ?_ e'.symm)
      rw [P2_apply]
      simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
    · rw [show pTerm M c.chain t k ⟨_, q⟩ = 0 from dif_neg hm]
      by_contra hne
      have hmem := c.products_mem t k ⟨h, q⟩ (Finsupp.mem_support_iff.2 hne)
      exact hm ⟨Nat.le_of_lt_succ h, (vx_of_lt t h).symm, hmem.1, hmem.2⟩
  · have e := c.faces_eq hdeg t ⟨j, Nat.lt_succ_of_lt hj.2⟩ hj.1 hj.2
    have e' := fTerm_datum M c.chain
      (⟨⟨j, Nat.lt_succ_of_lt hj.2⟩, hj.1, hj.2, rfl⟩ : FaceDatum t _)
      (hdeg.face t ⟨j, Nat.lt_succ_of_lt hj.2⟩ hj.1 hj.2)
    refine e.trans (Eq.trans ?_ e'.symm)
    simp only [F1, FModuleData.faceMap, eqToHom_refl, Category.id_comp]
    rfl

/-! ### Equivariance of `μ` -/

variable (hprod : ∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
    (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
    d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
    Q.toFModuleData.prodMap d ≫ actQ g T =
      (actQ g U ⊗ actQ g V) ≫ Q.toFModuleData.prodMap d')
  (hface : ∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
    (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
    Q.toFModuleData.faceMap d ≫ actQ g T = actQ g U ≫ Q.toFModuleData.faceMap d')
  (F : ∀ s : FlowTriple P, (Q.obj s).X (deg s))
  (hF : ∀ g s, F (ρ.triple g s) = gpush ρ actQ g s (F s))

include hprod hF in
theorem pTerm_push (g : H) (t : FlowTriple P) (k : ℕ) (x : P.total) :
    pTerm Q F (ρ.triple g t) k (gmap ρ g x) = gpush1 ρ actQ g t (pTerm Q F t k x) := by
  by_cases hv : Valid t k x
  swap
  · have hv' : ¬ Valid (ρ.triple g t) k (gmap ρ g x) := fun h =>
      hv ((valid_triple_iff ρ g t k x).1 h)
    rw [pTerm, pTerm, dif_neg hv, dif_neg hv', map_zero]
  have hv' := valid_triple ρ g hv
  let d' : ProdDatum (ρ.triple g t) (ρ.triple g (lft t k x)) (ρ.triple g (rgt t k x)) :=
    ⟨⟨k, Nat.lt_succ_of_le hv'.le⟩, genV hv', hv'.hl, hv'.hr,
      by rw [← lft_eq hv', lft_triple], by rw [← rgt_eq hv', rgt_triple]⟩
  have e1 : pTerm Q F (ρ.triple g t) k (gmap ρ g x) =
      P2 Q d' (deg (ρ.triple g (lft t k x))) (deg (ρ.triple g (rgt t k x)))
        (deg (ρ.triple g t) + 1) (degProd d') (F (ρ.triple g (lft t k x)))
        (F (ρ.triple g (rgt t k x))) := by
    have h := pTerm_datum Q F d' (degProd d')
    rw [show (⟨_, d'.q⟩ : P.total) = gmap ρ g x from genV_total hv'] at h
    exact h
  have hq : HEq d'.q (ρ.act _ g (prodData hv).q) := by
    have h : (⟨_, genV hv'⟩ : P.total) = gmap ρ g ⟨_, genV hv⟩ :=
      (genV_total hv').trans (congrArg (gmap ρ g) (genV_total hv)).symm
    exact (Sigma.mk.inj_iff.1 h).2
  have e3 := hprod g t _ _ (prodData hv) d' rfl hq
  have e4 := congrArg (fun φ => (φ.f (deg t + 1)).hom
    (tensorElem (Q.obj (lft t k x)) (Q.obj (rgt t k x)) (deg (lft t k x)) (deg (rgt t k x))
      (deg t + 1) (degProd (prodData hv)) (F (lft t k x)) (F (rgt t k x)))) e3
  have rhs : (((actQ g (lft t k x) ⊗ actQ g (rgt t k x)) ≫ Q.toFModuleData.prodMap d').f
      (deg t + 1)).hom
      (tensorElem (Q.obj (lft t k x)) (Q.obj (rgt t k x)) (deg (lft t k x)) (deg (rgt t k x))
        (deg t + 1) (degProd (prodData hv)) (F (lft t k x)) (F (rgt t k x))) =
      P2 Q d' (deg (lft t k x)) (deg (rgt t k x)) (deg t + 1) (degProd (prodData hv))
        (((actQ g (lft t k x)).f (deg (lft t k x))).hom (F (lft t k x)))
        (((actQ g (rgt t k x)).f (deg (rgt t k x))).hom (F (rgt t k x))) := by
    rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, TwistedRelations.tensorElem_map]
    rfl
  rw [e1, pTerm, dif_pos hv, hF g (lft t k x), hF g (rgt t k x), gpush_apply, gpush_apply,
    P2_cst_both Q d' (deg_triple ρ g (lft t k x)).symm (deg_triple ρ g (rgt t k x)).symm
      (show deg t + 1 = deg (ρ.triple g t) + 1 by rw [deg_triple]) (degProd (prodData hv))]
  exact congrArg (cst (Q.obj (ρ.triple g t))
    (show deg t + 1 = deg (ρ.triple g t) + 1 by rw [deg_triple])) (rhs.symm.trans e4.symm)

include hface hF in
theorem fTerm_push (g : H) (t : FlowTriple P) (j : ℕ) :
    fTerm Q F (ρ.triple g t) j = gpush1 ρ actQ g t (fTerm Q F t j) := by
  by_cases hj : 0 < j ∧ j < t.n
  swap
  · have hj' : ¬ (0 < j ∧ j < (ρ.triple g t).n) := hj
    rw [fTerm, fTerm, dif_neg hj, dif_neg hj', map_zero]
  have hj' : 0 < j ∧ j < (ρ.triple g t).n := hj
  let e' : FaceDatum (ρ.triple g t) (ρ.triple g (omt t j)) :=
    ⟨⟨j, Nat.lt_succ_of_lt hj'.2⟩, hj'.1, hj'.2, by rw [← omt_triple, omt_eq hj']⟩
  have e1 : fTerm Q F (ρ.triple g t) j =
      F1 Q e' (deg (ρ.triple g t) + 1) (cst _ (degFace e') (F (ρ.triple g (omt t j)))) :=
    fTerm_datum Q F e' (degFace e')
  have e3 := hface g t (omt t j) (faceData hj) e' rfl
  have e4 : ∀ w : (Q.obj (omt t j)).X (deg t + 1),
      ((actQ g t).f (deg t + 1)).hom (F1 Q (faceData hj) (deg t + 1) w) =
        F1 Q e' (deg t + 1) (((actQ g (omt t j)).f (deg t + 1)).hom w) := fun w =>
    congrArg (fun φ => (φ.f (deg t + 1)).hom w) e3
  have e5 : gpush1 ρ actQ g t (fTerm Q F t j) =
      cst (Q.obj (ρ.triple g t)) (show deg t + 1 = deg (ρ.triple g t) + 1 by rw [deg_triple])
        (F1 Q e' (deg t + 1) (cst (Q.obj (ρ.triple g (omt t j))) (degFace (faceData hj))
          (((actQ g (omt t j)).f (deg (omt t j))).hom (F (omt t j))))) := by
    rw [fTerm, dif_pos hj, ← hom_cst, ← e4]
    rfl
  rw [e1, e5, hF g (omt t j), gpush_apply, cst_cst, ← F1_cst, cst_cst]

include hprod hface hF hfin in
theorem bdry_push (g : H) (hg : Even (ρ.gr g)) (t : FlowTriple P) :
    bdry Q F (ρ.triple g t) = gpush1 ρ actQ g t (bdry Q F t) := by
  have he : ∀ k, eps (ρ.triple g t) k = eps t k := by
    intro k
    unfold eps
    rw [pT_triple, grd_gmap, flowSign_eq, flowSign_eq,
      show (k : ℤ) + (ρ.gr g + grd (pT t)) = ρ.gr g + ((k : ℤ) + grd (pT t)) by ring,
      Int.negOnePow_add, Int.negOnePow_even _ hg, one_mul]
  have hs : ∀ k, (∑ᶠ x : P.total, pTerm Q F (ρ.triple g t) k x) =
      gpush1 ρ actQ g t (∑ᶠ x : P.total, pTerm Q F t k x) := by
    intro k
    let E : P.total ≃ P.total :=
      { toFun := gmap ρ g
        invFun := gmap ρ g⁻¹
        left_inv := fun x => by rw [← gmap_mul, inv_mul_cancel, gmap_one]
        right_inv := fun x => by rw [← gmap_mul, mul_inv_cancel, gmap_one] }
    have h1 : (∑ᶠ x : P.total, pTerm Q F (ρ.triple g t) k (gmap ρ g x)) =
        ∑ᶠ x : P.total, pTerm Q F (ρ.triple g t) k x :=
      finsum_comp_equiv E (f := fun x => pTerm Q F (ρ.triple g t) k x)
    rw [← h1]
    simp only [pTerm_push ρ actQ hprod F hF]
    exact ((gpush1 ρ actQ g t).toAddMonoidHom.map_finsum (pTerm_support Q F hfin t k)).symm
  unfold bdry
  rw [map_sub, map_sum, map_sum]
  congr 1
  · refine Finset.sum_congr (show Finset.range ((ρ.triple g t).n + 1) = Finset.range (t.n + 1)
      from rfl) fun k _ => ?_
    rw [map_zsmul, he, hs]
  · refine Finset.sum_congr (show Finset.range ((ρ.triple g t).n + 1) = Finset.range (t.n + 1)
      from rfl) fun j _ => ?_
    rw [map_zsmul, he, fTerm_push ρ actQ hface F hF]

/-! ### The recursion -/

variable (π : FModule.Hom Q W) (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)

/-- A chain over `c r` with prescribed boundary `b` (zero when this is allowed). -/
def liftSol (r : FlowTriple P) (b : (Q.obj r).X (deg r + 1)) : (Q.obj r).X (deg r) :=
  if c.chain r = 0 ∧ b = 0 then 0 else
    if h : ∃ x : (Q.obj r).X (deg r),
        ((π.app r).f (deg r)).hom x = c.chain r ∧ dd1 (Q.obj r) (deg r) x = b then h.choose else 0

theorem liftSol_spec (r : FlowTriple P) (b : (Q.obj r).X (deg r + 1))
    (h : ∃ x : (Q.obj r).X (deg r),
      ((π.app r).f (deg r)).hom x = c.chain r ∧ dd1 (Q.obj r) (deg r) x = b) :
    ((π.app r).f (deg r)).hom (liftSol π c r b) = c.chain r ∧
      dd1 (Q.obj r) (deg r) (liftSol π c r b) = b := by
  unfold liftSol
  split_ifs with h0
  · exact ⟨by rw [map_zero, h0.1], by rw [map_zero, h0.2]⟩
  · exact h.choose_spec

theorem liftSol_zero (r : FlowTriple P) (b : (Q.obj r).X (deg r + 1)) (hc : c.chain r = 0)
    (hb : b = 0) : liftSol π c r b = 0 := if_pos ⟨hc, hb⟩

variable (Q) in
/-- The family of chains, defined by induction on the codimension. -/
def fam : ∀ t : FlowTriple P, (Q.obj t).X (deg t) :=
  WellFounded.fix (InvImage.wf (muQ ρ Q) Nat.lt_wfRel.wf) fun t IH =>
    (gel_spec ρ t) ▸ gpush ρ actQ (gel ρ t) (orep ρ t)
      (liftSol π c (orep ρ t) (bdry Q (fun s =>
        if h : muQ ρ Q s < muQ ρ Q (orep ρ t) then
          IH s (lt_of_lt_of_eq h (muQ_orep ρ t)) else 0) (orep ρ t)))

variable (Q) in
/-- The chain chosen at `r`. -/
def famY (r : FlowTriple P) : (Q.obj r).X (deg r) :=
  liftSol π c r (bdry Q (fun s =>
    if muQ ρ Q s < muQ ρ Q r then fam ρ Q actQ π c s else 0) r)

theorem transport_heq {s t : FlowTriple P} (h : s = t) (v : (Q.obj s).X (deg s)) :
    HEq (h ▸ v : (Q.obj t).X (deg t)) v := by
  subst h
  rfl

theorem fam_eq (t : FlowTriple P) :
    fam ρ Q actQ π c t =
      (gel_spec ρ t) ▸ gpush ρ actQ (gel ρ t) (orep ρ t) (famY ρ Q actQ π c (orep ρ t)) := by
  rw [fam, WellFounded.fix_eq]
  rfl

theorem famY_heq {r r' : FlowTriple P} (h : r = r') :
    HEq (famY ρ Q actQ π c r) (famY ρ Q actQ π c r') := by
  subst h
  rfl

include hmul in
theorem fam_equiv (h : H) (t : FlowTriple P) :
    fam ρ Q actQ π c (ρ.triple h t) = gpush ρ actQ h t (fam ρ Q actQ π c t) := by
  apply eq_of_heq
  rw [fam_eq ρ actQ π c (ρ.triple h t), fam_eq ρ actQ π c t]
  refine (transport_heq _ _).trans ?_
  have e1 := gpush_congr ρ actQ (gel_triple ρ h t) (orep_triple ρ h t)
    (famY_heq ρ actQ π c (orep_triple ρ h t))
  refine e1.trans ((gpush_mul ρ actQ hmul _ _ _ _).trans ?_)
  exact gpush_congr ρ actQ rfl (gel_spec ρ t) (transport_heq _ _).symm

include hmul in
theorem fam_orep (hone : ∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t))) (r : FlowTriple P)
    (hr : orep ρ r = r) : fam ρ Q actQ π c r = famY ρ Q actQ π c r := by
  apply eq_of_heq
  rw [fam_eq ρ actQ π c r]
  refine (transport_heq _ _).trans ?_
  have hg : gel ρ r = 1 := by
    have e := gel_spec ρ r
    rw [hr] at e
    exact triple_free ρ e
  refine (gpush_congr ρ actQ hg hr (famY_heq ρ actQ π c hr)).trans ?_
  exact gpush_one ρ actQ hone _ _

/-! ### The theorem -/

theorem exists_lift :
    ∀ {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
      (ρ : GeneratorAction Z P H) {R : Type} [CommRing R] (Q W : FModule (SuperComplex R) P)
      (π : FModule.Hom Q W),
      (∀ t i, Function.Surjective (lmap ((π.app t).f i))) →
      (∀ t i, IsIso ((Hf R i).map (π.app t))) →
      (∀ t, Finite (FModule.Strata Q t)) →
      ∀ (c : Resolution.ChainSystemData W FreeResolution.cochainDegree)
        (actQ : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (ρ.triple g t))
        (actW : ∀ (g : H) (t : FlowTriple P), W.obj t ⟶ W.obj (ρ.triple g t)),
        (∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t))) →
        (∀ g h t, HEq (actQ (g * h) t) (actQ h t ≫ actQ g (ρ.triple h t))) →
        (∀ (g : H) (T U : FlowTriple P) (d : FaceDatum T U)
          (d' : FaceDatum (ρ.triple g T) (ρ.triple g U)), d'.k.val = d.k.val →
          Q.toFModuleData.faceMap d ≫ actQ g T = actQ g U ≫ Q.toFModuleData.faceMap d') →
        (∀ (g : H) (T U V : FlowTriple P) (d : ProdDatum T U V)
          (d' : ProdDatum (ρ.triple g T) (ρ.triple g U) (ρ.triple g V)),
          d'.k.val = d.k.val → HEq d'.q (ρ.act _ g d.q) →
          Q.toFModuleData.prodMap d ≫ actQ g T =
            (actQ g U ⊗ actQ g V) ≫ Q.toFModuleData.prodMap d') →
        (∀ g t, π.app t ≫ actW g t = actQ g t ≫ π.app (ρ.triple g t)) →
        (∀ g t, HEq (((actW g t).f (FreeResolution.cochainDegree t)).hom (c.chain t))
          (c.chain (ρ.triple g t))) →
        ((∀ g : H, Even (ρ.gr g)) ∨
          ((∀ (T A B : FlowTriple P), ProdDatum T A B → c.chain A = 0 ∨ c.chain B = 0) ∧
            (∀ (T X : FlowTriple P), FaceDatum T X → c.chain X = 0))) →
        ∃ c' : Resolution.ChainSystemData Q FreeResolution.cochainDegree,
          (∀ t, ((π.app t).f (FreeResolution.cochainDegree t)).hom (c'.chain t) = c.chain t) ∧
          (∀ g t, HEq (((actQ g t).f (FreeResolution.cochainDegree t)).hom (c'.chain t))
            (c'.chain (ρ.triple g t))) := by
  intro Z P H _ ρ R _ Q W π hsurj hqi hfin c actQ actW hone hmul hface hprod hπ hcW hcase
  set F := fam ρ Q actQ π c with hFdef
  have hF : ∀ g s, F (ρ.triple g s) = gpush ρ actQ g s (F s) :=
    fun g s => fam_equiv ρ actQ hmul π c g s
  -- projection of an action
  have pi_push : ∀ (g : H) (s : FlowTriple P) (v : (Q.obj s).X (deg s)),
      ((π.app s).f (deg s)).hom v = c.chain s →
      ((π.app (ρ.triple g s)).f (deg (ρ.triple g s))).hom (gpush ρ actQ g s v) =
        c.chain (ρ.triple g s) := by
    intro g s v hv
    apply eq_of_heq
    refine HEq.trans ?_ (hcW g s)
    rw [gpush_apply, hom_cst]
    refine (cst_heq _ _).trans (heq_of_eq ?_)
    have e := congrArg (fun φ => (φ.f (deg s)).hom v) (hπ g s)
    change ((actW g s).f (deg s)).hom (((π.app s).f (deg s)).hom v) =
      ((π.app (ρ.triple g s)).f (deg s)).hom (((actQ g s).f (deg s)).hom v) at e
    rw [← e, hv]
  -- unsupported triples
  have c_zero : ∀ s, ¬ Q.Supp s → c.chain s = 0 := by
    intro s hs
    obtain ⟨u, hu⟩ := hsurj s (deg s) (c.chain s)
    have h0 : u = 0 := eq_zero_of_not_supp Q hs u
    rw [← hu, h0, map_zero]
  set Good : FlowTriple P → Prop := fun t =>
    ((π.app t).f (deg t)).hom (F t) = c.chain t ∧
      dd1 (Q.obj t) (deg t) (F t) = bdry Q F t ∧
      (((∀ (T A B : FlowTriple P), ProdDatum T A B → c.chain A = 0 ∨ c.chain B = 0) ∧
        (∀ (T X : FlowTriple P), FaceDatum T X → c.chain X = 0)) →
        c.chain t = 0 → F t = 0) with hGood
  have zero_case : ∀ u : FlowTriple P, (∀ s, muQ ρ Q s < muQ ρ Q u → Good s) →
      ((∀ (T A B : FlowTriple P), ProdDatum T A B → c.chain A = 0 ∨ c.chain B = 0) ∧
        (∀ (T X : FlowTriple P), FaceDatum T X → c.chain X = 0)) → bdry Q F u = 0 := by
    intro u IH h2
    refine bdry_zero Q F u (fun k x hv => ?_) (fun j hj => ?_)
    · by_cases hl : Q.Supp (lft u k x)
      swap
      · exact Or.inl (eq_zero_of_not_supp Q hl _)
      by_cases hr : Q.Supp (rgt u k x)
      swap
      · exact Or.inr (eq_zero_of_not_supp Q hr _)
      have hm := muQ_prod ρ actQ hmul hfin hone hv hl hr
      rcases h2.1 u _ _ (prodData hv) with h | h
      · exact Or.inl ((IH _ hm.1).2.2 h2 h)
      · exact Or.inr ((IH _ hm.2).2.2 h2 h)
    · by_cases hs : Q.Supp (omt u j)
      swap
      · exact eq_zero_of_not_supp Q hs _
      exact (IH _ (muQ_face ρ actQ hmul hfin hone hj hs)).2.2 h2 (h2.2 u _ (faceData hj))
  have main : ∀ t, Good t := by
    intro t
    refine (InvImage.wf (muQ ρ Q) Nat.lt_wfRel.wf).induction (C := Good) t fun t IH => ?_
    change ∀ s, muQ ρ Q s < muQ ρ Q t → Good s at IH
    obtain ⟨r, hr, g, hg⟩ : ∃ r, orep ρ r = r ∧ ∃ g : H, ρ.triple g r = t :=
      ⟨orep ρ t, orep_orep ρ t, gel ρ t, gel_spec ρ t⟩
    subst hg
    have IHr : ∀ s, muQ ρ Q s < muQ ρ Q r → Good s := fun s hs =>
      IH s (by rw [muQ_triple]; exact hs)
    have Pr : Good r := by
      have htr : bdry Q (fun s => if muQ ρ Q s < muQ ρ Q r then F s else 0) r = bdry Q F r := by
        refine bdry_congr Q _ _ r Q.Supp
          (fun s hs => ⟨eq_zero_of_not_supp Q hs _, eq_zero_of_not_supp Q hs _⟩)
          (fun k x hv hl hr' => ?_) (fun j hj hs => ?_)
        · have hm := muQ_prod ρ actQ hmul hfin hone hv hl hr'
          exact ⟨if_pos hm.1, if_pos hm.2⟩
        · exact if_pos (muQ_face ρ actQ hmul hfin hone hj hs)
      have hFr : F r = liftSol π c r (bdry Q F r) := by
        rw [← htr]
        exact fam_orep ρ actQ hmul π c hone r hr
      have hb : dd1 (Q.obj r) (deg r + 1) (bdry Q F r) = 0 := by
        refine d_bdry Q F hfin r (fun k x hv hl hr' => ?_) (fun j hj hs => ?_)
        · have hm := muQ_prod ρ actQ hmul hfin hone hv hl hr'
          exact ⟨(IHr _ hm.1).2.1, (IHr _ hm.2).2.1⟩
        · exact (IHr _ (muQ_face ρ actQ hmul hfin hone hj hs)).2.1
      have hπb : ((π.app r).f (deg r + 1)).hom (bdry Q F r) =
          dd1 (W.obj r) (deg r) (c.chain r) := by
        have h1 := app1_bdry π hfin F r
        change ((π.app r).f (deg r + 1)).hom (bdry Q F r) = _ at h1
        rw [h1, bdry_of_chain W c r]
        refine bdry_congr W _ _ r Q.Supp (fun s hs => ⟨?_, c_zero s hs⟩)
          (fun k x hv hl hr' => ?_) (fun j hj hs => ?_)
        · rw [eq_zero_of_not_supp Q hs (F s), map_zero]
        · have hm := muQ_prod ρ actQ hmul hfin hone hv hl hr'
          exact ⟨(IHr _ hm.1).1, (IHr _ hm.2).1⟩
        · exact (IHr _ (muQ_face ρ actQ hmul hfin hone hj hs)).1
      have hex := lift_step (π.app r) (hqi r) (hsurj r) (deg r) (c.chain r) (bdry Q F r) hb hπb
      have hsp := liftSol_spec π c r (bdry Q F r) hex
      rw [← hFr] at hsp
      refine ⟨hsp.1, hsp.2, fun h2 hc0 => ?_⟩
      rw [hFr]
      exact liftSol_zero π c r _ hc0 (zero_case r IHr h2)
    refine ⟨?_, ?_, fun h2 hc0 => ?_⟩
    · rw [hF g r]
      exact pi_push g r _ Pr.1
    · rw [hF g r, dd1_gpush, Pr.2.1]
      rcases hcase with heven | h2
      · exact (bdry_push ρ actQ hfin hprod hface F hF g (heven g) r).symm
      · rw [zero_case r IHr h2, map_zero, zero_case (ρ.triple g r) IH h2]
    · have h0 := pi_push g⁻¹ (ρ.triple g r) 0 (by rw [map_zero, hc0])
      rw [map_zero, map_zero] at h0
      have key : ∀ u, u = r → c.chain u = 0 → c.chain r = 0 := by
        rintro u rfl h
        exact h
      have hcr : c.chain r = 0 := key _ (ρ.triple_inv g r) h0.symm
      rw [hF g r, Pr.2.2 h2 hcr, map_zero]
  -- assemble the chain system
  have hfinsupp : ∀ (t : FlowTriple P) (k : ℕ),
      (Function.support fun m : MiddleIndexR t k => pTerm Q F t k ⟨_, m.2⟩).Finite := by
    intro t k
    have hinj : Function.Injective (fun m : MiddleIndexR t k => (⟨_, m.2⟩ : P.total)) := by
      rintro ⟨h, q⟩ ⟨h', q'⟩ e
      have := eq_of_heq (Sigma.mk.inj_iff.1 e).2
      subst this
      rfl
    exact ((Br_finite Q hfin t).preimage hinj.injOn).subset fun m hm => pTerm_ne_mem_Br Q F hm
  let prods : ∀ (t : FlowTriple P) (k : ℕ), MiddleIndexR t k →₀ (Q.obj t).X (deg t + 1) :=
    fun t k => Finsupp.ofSupportFinite _ (hfinsupp t k)
  refine ⟨{ chain := F
            products := prods
            products_mem := fun t k m hm => ?_
            faces := fun t j => fTerm Q F t j
            faces_mem := fun t j h => dif_neg h
            boundary := fun t => ?_
            products_eq := fun hd t k q hl hr => ?_
            faces_eq := fun hd t k h0 hn => ?_ },
    fun t => (main t).1, fun g t => ?_⟩
  · have hne : pTerm Q F t k ⟨_, m.2⟩ ≠ 0 := Finsupp.mem_support_iff.1 hm
    have hv := (pTerm_ne Q F hne).1
    exact ⟨hv.left, hv.right⟩
  · refine (main t).2.1.trans (sys_eq_bdry Q F t (prods t) _ (fun k _ m => ?_)
      (fun j _ => rfl)).symm
    rfl
  · have e' := pTerm_datum Q F (⟨k, q, hl, hr, rfl, rfl⟩ : ProdDatum t _ _)
      (hd.prod t k q hl hr)
    refine Eq.trans ?_ (e'.trans ?_)
    · rfl
    · rw [P2_apply]
      simp only [FModuleData.prodMap, eqToHom_refl, tensor_id, Category.id_comp]
  · have e' := fTerm_datum Q F (⟨k, h0, hn, rfl⟩ : FaceDatum t _) (hd.face t k h0 hn)
    refine e'.trans ?_
    simp only [F1, FModuleData.faceMap, eqToHom_refl, Category.id_comp]
    rfl
  · change HEq (((actQ g t).f (deg t)).hom (F t)) (F (ρ.triple g t))
    rw [hF g t, gpush_apply]
    exact (cst_heq _ _).symm

end ImplicitAtlas.Full.FA.SystemLift
