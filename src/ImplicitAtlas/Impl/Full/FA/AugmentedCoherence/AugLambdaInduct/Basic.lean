import ImplicitAtlas.Impl.Full.FA.SystemLift.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugAction.Main
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Main

/-!
# The `H`-invariant chain system `(λ, μ)` of the augmented resolution

The chains `λ_t` are constructed by induction on the codimension of the strata of the flow
category diagram, one `H`-orbit representative at a time.  Because `H` acts freely on the
generators, the stabilisers are trivial and no averaging is needed: the chain at `g · r` is the
transport of the chain at `r`.

* If `ω_t` vanishes identically then `λ_t = 0`; this is compatible with the boundary equation
  because every face and at least one factor of every product then also has vanishing `ω`.
* Otherwise `λ_r` is supplied by the one-step extension hypothesis.
* For `g · r` the equations follow from those at `r` using the action on the augmented
  resolution; when some element of `H` has odd degree all boundary terms vanish.

The chains `μ_t` need not be chosen invariantly; they are chosen triple by triple.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 4000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

namespace AugLambdaInduct

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.SystemLift ImplicitAtlas.Full.FA.Resolution
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]

theorem vdim_triple (ρ : GeneratorAction Z P H) (g : H) (t : FlowTriple P) :
    (ρ.triple g t).vdim = t.vdim := by
  have h := deg_triple ρ g t
  unfold deg FreeResolution.cochainDegree at h
  omega

/-! ### The measure, read off the strata of the flow category diagram -/

section Measure

variable (F : EquivariantFlowCategoryDiagram Z P H)

def nuX (t : FlowTriple P) : ℕ := sSup (Set.range fun s : FModule.Strata F.X t => s.codim)

def muX (t : FlowTriple P) : ℕ := sInf (Set.range fun g : H => nuX F (F.gen.triple g t))

theorem le_nuX {t : FlowTriple P} (s : FModule.Strata F.X t) : s.codim ≤ nuX F t := by
  have : Finite (FModule.Strata F.X t) := F.strataFinite t
  exact le_csSup (Set.finite_range _).bddAbove ⟨s, rfl⟩

theorem exists_nuX {t : FlowTriple P} (h : F.X.Supp t) :
    ∃ s : FModule.Strata F.X t, s.codim = nuX F t := by
  have : Finite (FModule.Strata F.X t) := F.strataFinite t
  exact Nat.sSup_mem (s := Set.range fun s : FModule.Strata F.X t => s.codim)
    ⟨_, ⟨FModule.Strata.top F.X t h, rfl⟩⟩ (Set.finite_range _).bddAbove

theorem muX_triple (g : H) (t : FlowTriple P) : muX F (F.gen.triple g t) = muX F t := by
  unfold muX
  congr 1
  ext m
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k * g, ?_⟩
    show nuX F (F.gen.triple (k * g) t) = nuX F (F.gen.triple k (F.gen.triple g t))
    rw [F.gen.triple_mul]
  · rintro ⟨k, rfl⟩
    refine ⟨k * g⁻¹, ?_⟩
    show nuX F (F.gen.triple (k * g⁻¹) (F.gen.triple g t)) = nuX F (F.gen.triple k t)
    rw [← F.gen.triple_mul, inv_mul_cancel_right]

theorem muX_le (t : FlowTriple P) : muX F t ≤ nuX F t := by
  have h : muX F t ≤ nuX F (F.gen.triple 1 t) := Nat.sInf_le ⟨1, rfl⟩
  rwa [F.gen.triple_one] at h

theorem exists_muX (t : FlowTriple P) : ∃ g : H, nuX F (F.gen.triple g t) = muX F t :=
  Nat.sInf_mem (s := Set.range fun g : H => nuX F (F.gen.triple g t)) ⟨_, ⟨1, rfl⟩⟩

theorem muX_orep (t : FlowTriple P) : muX F (orep F.gen t) = muX F t := by
  rw [← muX_triple F (gel F.gen t) (orep F.gen t), gel_spec]

theorem nuX_prod {u : FlowTriple P} {k : ℕ} {y : P.total} (hv : Valid u k y)
    (hl : F.X.Supp (lft u k y)) (hr : F.X.Supp (rgt u k y)) :
    nuX F (lft u k y) < nuX F u ∧ nuX F (rgt u k y) < nuX F u := by
  rw [lft_eq hv] at hl ⊢
  rw [rgt_eq hv] at hr ⊢
  obtain ⟨a, ha⟩ := exists_nuX F hl
  obtain ⟨b, hb⟩ := exists_nuX F hr
  have h1 := le_nuX F (FModule.Strata.product F.X u ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv)
    hv.hl hv.hr a (FModule.Strata.top F.X _ hr))
  have h2 := le_nuX F (FModule.Strata.product F.X u ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv)
    hv.hl hv.hr (FModule.Strata.top F.X _ hl) b)
  rw [FModule.Strata.codim_product] at h1 h2
  omega

theorem muX_prod {t : FlowTriple P} {k : ℕ} {x : P.total} (hv : Valid t k x)
    (hl : F.X.Supp (lft t k x)) (hr : F.X.Supp (rgt t k x)) :
    muX F (lft t k x) < muX F t ∧ muX F (rgt t k x) < muX F t := by
  obtain ⟨g, hg⟩ := exists_muX F t
  have hv' := valid_triple F.gen g hv
  have hl' := F.suppAct g _ hl
  have hr' := F.suppAct g _ hr
  rw [← lft_triple] at hl'
  rw [← rgt_triple] at hr'
  have key := nuX_prod F hv' hl' hr'
  constructor
  · have h1 := muX_le F (lft (F.gen.triple g t) k (gmap F.gen g x))
    rw [lft_triple, muX_triple] at h1
    rw [lft_triple] at key
    have := key.1
    omega
  · have h1 := muX_le F (rgt (F.gen.triple g t) k (gmap F.gen g x))
    rw [rgt_triple, muX_triple] at h1
    rw [rgt_triple] at key
    have := key.2
    omega

theorem muX_face {t : FlowTriple P} {j : ℕ} (hj : 0 < j ∧ j < t.n) (hs : F.X.Supp (omt t j)) :
    muX F (omt t j) < muX F t := by
  obtain ⟨g, hg⟩ := exists_muX F t
  have hs' := F.suppAct g _ hs
  rw [← omt_triple] at hs'
  have hj' : 0 < j ∧ j < (F.gen.triple g t).n := hj
  have key : nuX F (omt (F.gen.triple g t) j) < nuX F (F.gen.triple g t) := by
    rw [omt_eq hj'] at hs' ⊢
    obtain ⟨a, ha⟩ := exists_nuX F hs'
    have h1 := le_nuX F (FModule.Strata.innerFace F.X (F.gen.triple g t)
      ⟨j, Nat.lt_succ_of_lt hj'.2⟩ hj'.1 hj'.2 a)
    rw [FModule.Strata.codim_innerFace] at h1
    omega
  have h1 := muX_le F (omt (F.gen.triple g t) j)
  rw [omt_triple, muX_triple] at h1
  rw [omt_triple] at key
  omega

/-- Every predecessor of `t` in the recursion has smaller measure. -/
theorem muX_trans {s t : FlowTriple P}
    (h : Relation.TransGen (fun s u : FlowTriple P => F.X.Supp s ∧
      ((∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u s v)) ∨
       (∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u v s)) ∨
       Nonempty (FaceDatum u s))) s t) : muX F s < muX F t := by
  have one : ∀ s u : FlowTriple P, (F.X.Supp s ∧
      ((∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u s v)) ∨
       (∃ v : FlowTriple P, F.X.Supp v ∧ Nonempty (ProdDatum u v s)) ∨
       Nonempty (FaceDatum u s))) → muX F s < muX F u := by
    rintro s u ⟨hs, ⟨v, hv, ⟨d⟩⟩ | ⟨v, hv, ⟨d⟩⟩ | ⟨d⟩⟩
    · obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
      have hval : Valid u k.val ⟨_, q⟩ :=
        ⟨Nat.le_of_lt_succ k.isLt, (vx_of_lt u k.isLt).symm, hl, hr⟩
      have el : lft u k.val ⟨_, q⟩ = u.left k q hl := by rw [lft_eq hval]; rfl
      have er : rgt u k.val ⟨_, q⟩ = u.right k q hr := by rw [rgt_eq hval]; rfl
      have := (muX_prod F hval (el ▸ hs) (er ▸ hv)).1
      rwa [el] at this
    · obtain ⟨k, q, hl, hr, rfl, rfl⟩ := d
      have hval : Valid u k.val ⟨_, q⟩ :=
        ⟨Nat.le_of_lt_succ k.isLt, (vx_of_lt u k.isLt).symm, hl, hr⟩
      have el : lft u k.val ⟨_, q⟩ = u.left k q hl := by rw [lft_eq hval]; rfl
      have er : rgt u k.val ⟨_, q⟩ = u.right k q hr := by rw [rgt_eq hval]; rfl
      have := (muX_prod F hval (el ▸ hv) (er ▸ hs)).2
      rwa [er] at this
    · obtain ⟨k, h0, hn, rfl⟩ := d
      have hj : 0 < k.val ∧ k.val < u.n := ⟨h0, hn⟩
      have e : omt u k.val = u.omit k h0 hn := by rw [omt_eq hj]
      have := muX_face F hj (e ▸ hs)
      rwa [e] at this
  induction h with
  | single h => exact one _ _ h
  | tail _ h ih => exact ih.trans (one _ _ h)

end Measure

/-! ### Vanishing of the orientation data along faces, products and the action -/

section Orientation

variable {F : EquivariantFlowCategoryDiagram Z P H} (Atl : EquivariantCornerAtlas F)
  (ω : CornerAtlas.EquivariantCoherentOrientation F Atl)

theorem omega_prod {t X Y : FlowTriple P} (d : ProdDatum t X Y) (ht : F.X.Supp t)
    (hX : F.X.Supp X) (hY : F.X.Supp Y) (h0 : ∀ z, ω.ω t ht z = 0) :
    (∀ x, ω.ω X hX x = 0) ∨ (∀ y, ω.ω Y hY y = 0) := by
  have hP : ω.toCoherentOrientationCore.Pinned Atl.identification :=
    ω.identification_eq ▸ ω.pinned
  have l : HA.RelativeShuffleLeibniz ℤ := HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz ℤ
  rw [or_iff_not_imp_left, not_forall]
  rintro ⟨x, hx⟩ y
  obtain ⟨hp, hinc, Fm, hzero, law, _⟩ := OddOmega.prod_datum ω.toCoherentOrientationCore
    Atl.identification hP l d ht hX hY (FModule.Strata.top F.X X hX) rfl
    (FModule.Strata.top F.X Y hY) rfl
  have h := law x y x y rfl rfl (ω.ω X hX x) (ω.ω Y hY y) HEq.rfl HEq.rfl
  have h' : Fm x y (ω.ω X hX x) (ω.ω Y hY y) = 0 := by
    rcases OddOmega.paritySign_cases (((d.k : ℕ) : ℤ) + P.grade (Z.vertex t.σ) t.p) with e | e
    · rw [h.1 e, h0, map_zero]
    · rw [h.2 e, h0, map_zero, neg_zero]
  exact (hzero x y _ _ h').resolve_left hx

theorem omega_face {t X : FlowTriple P} (d : FaceDatum t X) (ht : F.X.Supp t) (hX : F.X.Supp X)
    (h0 : ∀ z, ω.ω t ht z = 0) : ∀ x, ω.ω X hX x = 0 := by
  intro x
  have hP : ω.toCoherentOrientationCore.Pinned Atl.identification :=
    ω.identification_eq ▸ ω.pinned
  obtain ⟨hp, hinc, Fm, law, _⟩ := OddOmega.face_datum ω.toCoherentOrientationCore
    Atl.identification hP d ht hX (FModule.Strata.top F.X X hX) rfl
  have h := law x x rfl (ω.ω X hX x) HEq.rfl
  have h' : Fm x (ω.ω X hX x) = 0 := by
    rw [← neg_eq_zero]
    rcases OddOmega.paritySign_cases (((d.k : ℕ) : ℤ) + P.grade (Z.vertex t.σ) t.p) with e | e
    · rw [h.1 e, h0, map_zero]
    · rw [h.2 e, h0, map_zero, neg_zero]
  exact (Fm x).injective (h'.trans (map_zero _).symm)

theorem omega_act_zero (g : H) (t : FlowTriple P) (ht : F.X.Supp t)
    (h0 : ∀ z, ω.ω (F.gen.triple g t) (F.suppAct g t ht) z = 0) : ∀ x, ω.ω t ht x = 0 := by
  intro x
  obtain ⟨G, hG, Fm, hF⟩ := OddOmega.exists_acted Atl ω.toCoherentOrientationCore g t
    (FModule.Strata.top F.X t ht) _ rfl
  have key : ∀ (R : F.X.Strata (F.gen.triple g t))
      (_ : R = FModule.Strata.top F.X (F.gen.triple g t) (F.suppAct g t ht))
      (y : CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t) R)
      (y1 : CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t)
        (FModule.Strata.top F.X (F.gen.triple g t) (F.suppAct g t ht)))
      (_ : y1.val = y.val) (w : (ω.O (F.gen.triple g t) R).fiber y),
      HEq w (ω.ω (F.gen.triple g t) (F.suppAct g t ht) y1) → w = 0 := by
    intro R hR y y1 hy w hw
    subst hR
    obtain rfl : y1 = y := Subtype.ext hy
    rw [h0] at hw
    exact eq_of_heq hw
  have hR : F.strataAct g (FModule.Strata.top F.X t ht) =
      FModule.Strata.top F.X (F.gen.triple g t) (F.suppAct g t ht) :=
    ResolutionPullback.Orient.strataAct_top Atl g t ht
  obtain ⟨y1, hy1⟩ : ∃ y1 : CornerSpace F.toFlowCategoryDiagram (F.gen.triple g t)
      (FModule.Strata.top F.X (F.gen.triple g t) (F.suppAct g t ht)), y1.val = (G x).val := by
    rw [← hR]; exact ⟨G x, rfl⟩
  have h := OddOmega.omega_acted Atl ω g t ht _ rfl _ rfl x (G x) (hG x) (Fm x) (hF x)
    (ω.ω t ht x) (fun x0 hx0 => by
      obtain rfl : x0 = x := Subtype.ext hx0
      exact HEq.rfl) y1 hy1
  have h' := key _ hR (G x) y1 hy1 (Fm x (ω.ω t ht x)) h
  exact (Fm x).injective (h'.trans (map_zero _).symm)

end Orientation

/-! ### The equivariant recursion -/

section Family

variable {R : Type} [CommRing R] (F : EquivariantFlowCategoryDiagram Z P H)
  (Q : FModule (SuperComplex R) P)
  (actQ : ∀ (g : H) (t : FlowTriple P), Q.obj t ⟶ Q.obj (F.gen.triple g t))
  (Y : ∀ r : FlowTriple P, (∀ s, (Q.obj s).X (deg s)) → (Q.obj r).X (deg r))

/-- The family of chains, defined by induction on the codimension. -/
def fam : ∀ t : FlowTriple P, (Q.obj t).X (deg t) :=
  WellFounded.fix (InvImage.wf (muX F) Nat.lt_wfRel.wf) fun t IH =>
    (gel_spec F.gen t) ▸ gpush F.gen actQ (gel F.gen t) (orep F.gen t)
      (Y (orep F.gen t) (fun s =>
        if h : muX F s < muX F (orep F.gen t) then
          IH s (lt_of_lt_of_eq h (muX_orep F t)) else 0))

/-- The chain chosen at `r`. -/
def famY (r : FlowTriple P) : (Q.obj r).X (deg r) :=
  Y r (fun s => if muX F s < muX F r then fam F Q actQ Y s else 0)

theorem fam_eq (t : FlowTriple P) :
    fam F Q actQ Y t =
      (gel_spec F.gen t) ▸ gpush F.gen actQ (gel F.gen t) (orep F.gen t)
        (famY F Q actQ Y (orep F.gen t)) := by
  rw [fam, WellFounded.fix_eq]
  rfl

theorem famY_heq {r r' : FlowTriple P} (h : r = r') :
    HEq (famY F Q actQ Y r) (famY F Q actQ Y r') := by
  subst h
  rfl

theorem fam_equiv
    (hmul : ∀ g h t, HEq (actQ (g * h) t) (actQ h t ≫ actQ g (F.gen.triple h t)))
    (h : H) (t : FlowTriple P) :
    fam F Q actQ Y (F.gen.triple h t) = gpush F.gen actQ h t (fam F Q actQ Y t) := by
  apply eq_of_heq
  rw [fam_eq F Q actQ Y (F.gen.triple h t), fam_eq F Q actQ Y t]
  refine (transport_heq _ _).trans ?_
  have e1 := gpush_congr F.gen actQ (gel_triple F.gen h t) (orep_triple F.gen h t)
    (famY_heq F Q actQ Y (orep_triple F.gen h t))
  refine e1.trans ((gpush_mul F.gen actQ hmul _ _ _ _).trans ?_)
  exact gpush_congr F.gen actQ rfl (gel_spec F.gen t) (transport_heq _ _).symm

theorem fam_orep
    (hmul : ∀ g h t, HEq (actQ (g * h) t) (actQ h t ≫ actQ g (F.gen.triple h t)))
    (hone : ∀ t, HEq (actQ 1 t) (𝟙 (Q.obj t))) (r : FlowTriple P)
    (hr : orep F.gen r = r) : fam F Q actQ Y r = famY F Q actQ Y r := by
  apply eq_of_heq
  rw [fam_eq F Q actQ Y r]
  refine (transport_heq _ _).trans ?_
  have hg : gel F.gen r = 1 := by
    have e := gel_spec F.gen r
    rw [hr] at e
    exact triple_free F.gen e
  refine (gpush_congr F.gen actQ hg hr (famY_heq F Q actQ Y hr)).trans ?_
  exact gpush_one F.gen actQ hone _ _

end Family

/-! ### The class condition -/

section Class

variable {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]

/-- `(-μ, x)` is a cycle of the mapping cone of `f` whose class is sent to `σ` by `v`. -/
def IsClass {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (n : ℤ)
    (v : (CochainComplex.mappingCone f).homology n →ₗ[R] M) (σ : M) (x : L.X n)
    (μ : K.X (n + 1)) : Prop :=
  ∃ z : (CochainComplex.mappingCone f).cycles n,
    ((CochainComplex.mappingCone f).iCycles n).hom z =
      ((CochainComplex.mappingCone.inl f).v (n + 1) n (by omega)).hom (-(μ)) +
        ((CochainComplex.mappingCone.inr f).f n).hom x ∧
    v (((CochainComplex.mappingCone f).homologyπ n).hom z) = σ

variable {K L : CochainComplex (ModuleCat.{0} R) ℤ} {f : K ⟶ L} {n : ℤ}
  {v : (CochainComplex.mappingCone f).homology n →ₗ[R] M} {σ : M} {x : L.X n} {μ : K.X (n + 1)}

theorem isClass_zero : IsClass f n v 0 0 0 :=
  ⟨0, by simp only [map_zero, neg_zero, add_zero], by simp only [map_zero]⟩

theorem isClass_smul (c : ℤ) (h : IsClass f n v σ x μ) :
    IsClass f n v (c • σ) (c • x) (c • μ) := by
  obtain ⟨z, h1, h2⟩ := h
  refine ⟨c • z, ?_, ?_⟩
  · rw [map_zsmul, h1, ← smul_neg, map_zsmul, map_zsmul, smul_add]
  · rw [map_zsmul, map_zsmul, h2]

end Class

theorem sign_mul_self (a : ℤ) :
    ((a.negOnePow : ℤˣ) : ℤ) * ((a.negOnePow : ℤˣ) : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

end AugLambdaInduct

end ImplicitAtlas.Full.FA.AugmentedCoherence
