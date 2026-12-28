import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.AugLambdaInduct.Basic
import ImplicitAtlas.Specs.Full.FA.ResolutionPinning

/-!
# The individual steps of the induction: the solution predicate and its transport
-/

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.AugmentedCoherence

namespace AugLambdaInduct

open CategoryTheory MonoidalCategory
open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.SystemLift ImplicitAtlas.Full.FA.Resolution
open scoped Classical

variable {Z : SemiBase.{0}} {P : Generators.{0, 0} Z} {H : Type} [Group H]
  {F : EquivariantFlowCategoryDiagram Z P H} {Atl : EquivariantCornerAtlas F}
  (ω : CornerAtlas.EquivariantCoherentOrientation F Atl)

/-- A multiple of a vanishing element is the value of the zero class. -/
theorem isClass_zsmul_of_eq_zero {R : Type} [CommRing R] {M : Type} [AddCommGroup M]
    [Module R M] {K L : CochainComplex (ModuleCat.{0} R) ℤ} {f : K ⟶ L} {n : ℤ}
    {v : (CochainComplex.mappingCone f).homology n →ₗ[R] M} {σ : M} (c : ℤ) (h : σ = 0) :
    IsClass f n v (c • σ) 0 0 := by
  rw [h, smul_zero]
  exact isClass_zero

/-! ### Vanishing -/

/-- The orientation datum of `t` vanishes identically. -/
def Vanish (t : FlowTriple P) : Prop := ∀ (h : F.X.Supp t), ∀ y, ω.ω t h y = 0

theorem supp_of_not_vanish {t : FlowTriple P} (h : ¬ Vanish ω t) : F.X.Supp t := by
  by_contra h'
  exact h (fun h'' => absurd h'' h')

theorem vanish_of_act (g : H) (r : FlowTriple P) (h : Vanish ω (F.gen.triple g r)) :
    Vanish ω r := fun hr x =>
  omega_act_zero Atl ω g r hr (fun z => h (F.suppAct g r hr) z) x

/-! ### Boundary terms -/

section Boundary

variable {R : Type} [CommRing R] {relF : FModule (SuperComplex R) P}
  (hsupp : ∀ t, relF.Supp t → F.X.Supp t)

include hsupp

theorem zero_obj {s : FlowTriple P} (hs : ¬ F.X.Supp s) {n : ℤ} (v : (relF.obj s).X n) :
    v = 0 :=
  eq_zero_of_not_supp relF (fun h => hs (hsupp s h)) v

theorem bdry_vanish (u : FlowTriple P) (lam : ∀ s, (relF.obj s).X (deg s))
    (hu : Vanish ω u) (hlam : ∀ s, muX F s < muX F u → Vanish ω s → lam s = 0) :
    bdry relF lam u = 0 := by
  by_cases hus : F.X.Supp u
  swap
  · exact zero_obj hsupp hus _
  refine bdry_zero relF lam u (fun k x hv => ?_) (fun j hj => ?_)
  · by_cases hl : relF.Supp (lft u k x)
    swap
    · exact Or.inl (eq_zero_of_not_supp relF hl _)
    by_cases hr : relF.Supp (rgt u k x)
    swap
    · exact Or.inr (eq_zero_of_not_supp relF hr _)
    have hl' := hsupp _ hl
    have hr' := hsupp _ hr
    have hm := muX_prod F hv hl' hr'
    rcases omega_prod Atl ω (prodData hv) hus hl' hr' (hu hus) with h | h
    · exact Or.inl (hlam _ hm.1 (fun _ => h))
    · exact Or.inr (hlam _ hm.2 (fun _ => h))
  · by_cases hs : relF.Supp (omt u j)
    swap
    · exact eq_zero_of_not_supp relF hs _
    have hs' := hsupp _ hs
    exact hlam _ (muX_face F hj hs')
      (fun _ => omega_face Atl ω (faceData hj) hus hs' (hu hus))

theorem bdry_odd (hodd : ∃ h : H, Odd (F.gen.gr h)) (u : FlowTriple P)
    (lam : ∀ s, (relF.obj s).X (deg s))
    (hlam : ∀ s, muX F s < muX F u → Vanish ω s → lam s = 0) : bdry relF lam u = 0 := by
  by_cases hus : F.X.Supp u
  swap
  · exact zero_obj hsupp hus _
  refine bdry_zero relF lam u (fun k x hv => ?_) (fun j hj => ?_)
  · by_cases hl : relF.Supp (lft u k x)
    swap
    · exact Or.inl (eq_zero_of_not_supp relF hl _)
    by_cases hr : relF.Supp (rgt u k x)
    swap
    · exact Or.inr (eq_zero_of_not_supp relF hr _)
    have hl' := hsupp _ hl
    have hr' := hsupp _ hr
    have hm := muX_prod F hv hl' hr'
    have el : lft u k x = u.left ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv) hv.hl := lft_eq hv
    have er : rgt u k x = u.right ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv) hv.hr := rgt_eq hv
    have h1 : F.X.Supp (u.left ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv) hv.hl) := el ▸ hl'
    have h2 : F.X.Supp (u.right ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv) hv.hr) := er ▸ hr'
    rcases (odd_omega F Atl ω hodd).1 u hus ⟨k, Nat.lt_succ_of_le hv.le⟩ (genV hv)
      hv.hl hv.hr h1 h2 with h | h
    · refine Or.inl (hlam _ hm.1 ?_)
      rw [el]
      exact fun _ => h
    · refine Or.inr (hlam _ hm.2 ?_)
      rw [er]
      exact fun _ => h
  · by_cases hs : relF.Supp (omt u j)
    swap
    · exact eq_zero_of_not_supp relF hs _
    have hs' := hsupp _ hs
    have eo : omt u j = u.omit ⟨j, Nat.lt_succ_of_lt hj.2⟩ hj.1 hj.2 := omt_eq hj
    have h1 : F.X.Supp (u.omit ⟨j, Nat.lt_succ_of_lt hj.2⟩ hj.1 hj.2) := eo ▸ hs'
    have h := (odd_omega F Atl ω hodd).2 u hus ⟨j, Nat.lt_succ_of_lt hj.2⟩ hj.1 hj.2 h1
    refine hlam _ (muX_face F hj hs') ?_
    rw [eo]
    exact fun _ => h

theorem bdry_trunc (r u : FlowTriple P) (lam : ∀ s, (relF.obj s).X (deg s))
    (hu : muX F u ≤ muX F r) :
    bdry relF (fun s => if muX F s < muX F r then lam s else 0) u = bdry relF lam u := by
  refine bdry_congr relF _ _ u relF.Supp
    (fun s hs => ⟨eq_zero_of_not_supp relF hs _, eq_zero_of_not_supp relF hs _⟩)
    (fun k x hv hl hr => ?_) (fun j hj hs => ?_)
  · have hm := muX_prod F hv (hsupp _ hl) (hsupp _ hr)
    exact ⟨if_pos (lt_of_lt_of_le hm.1 hu), if_pos (lt_of_lt_of_le hm.2 hu)⟩
  · exact if_pos (lt_of_lt_of_le (muX_face F hj (hsupp _ hs)) hu)

end Boundary

/-! ### The solution predicate -/

section Solution

variable {R : Type} [CommRing R] {relF bdF : FModule (SuperComplex R) P} (bdArrow : bdF ⟶ relF)
  (val : ∀ (t : FlowTriple P) (h : F.X.Supp t),
    (CochainComplex.mappingCone (bdArrow.app t)).homology (FreeResolution.cochainDegree t) →ₗ[R]
      ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R))

/-- The section `1 ⊗ ω_t`. -/
def one (t : FlowTriple P) (h : F.X.Supp t) :
    ↥(GA.coeffSections (ω.O t (FModule.Strata.top F.X t h)) R) :=
  GA.oneSection (ω.O t (FModule.Strata.top F.X t h)) R (ω.ω t h) (ω.ω_section t h)

theorem one_vanish {t : FlowTriple P} (h : F.X.Supp t) (hV : Vanish ω t) :
    one (R := R) ω t h = 0 := by
  apply Subtype.ext
  funext x
  show (1 : R) ⊗ₜ[ℤ] ω.ω t h x = 0
  rw [hV h x, TensorProduct.tmul_zero]

/-- The sign `(-1)^{vdim t}`. -/
def sgn (t : FlowTriple P) : ℤ := ((t.vdim.negOnePow : ℤˣ) : ℤ)

/-- `x` solves the extension problem at `r` against the chains `lam`. -/
def Sol (r : FlowTriple P) (lam : ∀ s, (relF.obj s).X (deg s)) (x : (relF.obj r).X (deg r)) :
    Prop :=
  dd1 (relF.obj r) (deg r) x = bdry relF lam r ∧
    ∀ h : F.X.Supp r, ∃ μ : (bdF.obj r).X (deg r + 1),
      dd1 (bdF.obj r) (deg r + 1) μ = 0 ∧
      ((bdArrow.app r).f (deg r + 1)).hom μ = bdry relF lam r ∧
      IsClass (bdArrow.app r) (deg r) (val r h) (sgn r • one ω r h) x μ

/-- The chain chosen at `r`. -/
def Y (r : FlowTriple P) (lam : ∀ s, (relF.obj s).X (deg s)) : (relF.obj r).X (deg r) :=
  if Vanish ω r then 0 else if h : ∃ x, Sol ω bdArrow val r lam x then h.choose else 0

theorem Y_vanish {r : FlowTriple P} (lam : ∀ s, (relF.obj s).X (deg s)) (h : Vanish ω r) :
    Y ω bdArrow val r lam = 0 := if_pos h

theorem Y_spec {r : FlowTriple P} {lam : ∀ s, (relF.obj s).X (deg s)} (h : ¬ Vanish ω r)
    (hex : ∃ x, Sol ω bdArrow val r lam x) : Sol ω bdArrow val r lam (Y ω bdArrow val r lam) := by
  have e : Y ω bdArrow val r lam = hex.choose := (if_neg h).trans (dif_pos hex)
  rw [e]
  exact hex.choose_spec

theorem sol_zero {r : FlowTriple P} {lam : ∀ s, (relF.obj s).X (deg s)} (hV : Vanish ω r)
    (hb : bdry relF lam r = 0) : Sol ω bdArrow val r lam 0 := by
  refine ⟨?_, fun h => ⟨0, ?_, ?_, ?_⟩⟩
  · rw [map_zero, hb]
  · rw [map_zero]
  · rw [map_zero, hb]
  · exact isClass_zsmul_of_eq_zero (sgn r) (one_vanish ω h hV)

theorem sol_congr {r : FlowTriple P} {lam lam' : ∀ s, (relF.obj s).X (deg s)}
    {x : (relF.obj r).X (deg r)} (e : bdry relF lam r = bdry relF lam' r)
    (h : Sol ω bdArrow val r lam x) : Sol ω bdArrow val r lam' x := by
  unfold Sol at h ⊢
  rw [← e]
  exact h

/-- Transport of a solution along the action of `H`. -/
theorem sol_transport
    (relA : ∀ (g : H) (t : FlowTriple P), relF.obj t ⟶ relF.obj (F.gen.triple g t))
    (g : H) (r : FlowTriple P) (lam : ∀ s, (relF.obj s).X (deg s)) (x : (relF.obj r).X (deg r))
    (hb : bdry relF lam (F.gen.triple g r) = gpush1 F.gen relA g r (bdry relF lam r))
    (hsol : Sol ω bdArrow val r lam x)
    (hact : ∀ (hr : F.X.Supp r) (h : F.X.Supp (F.gen.triple g r)),
      ∃ bdA : bdF.obj r ⟶ bdF.obj (F.gen.triple g r),
        bdA ≫ bdArrow.app (F.gen.triple g r) = bdArrow.app r ≫ relA g r ∧
        ∀ (x : (relF.obj r).X (deg r)) (μ : (bdF.obj r).X (deg r + 1)),
          IsClass (bdArrow.app r) (deg r) (val r hr) (one ω r hr) x μ →
          ∀ (x' : (relF.obj (F.gen.triple g r)).X (deg (F.gen.triple g r)))
            (μ' : (bdF.obj (F.gen.triple g r)).X (deg (F.gen.triple g r) + 1)),
            HEq x' (((relA g r).f (deg r)).hom x) →
            HEq μ' ((bdA.f (deg r + 1)).hom μ) →
            IsClass (bdArrow.app (F.gen.triple g r)) (deg (F.gen.triple g r))
              (val (F.gen.triple g r) h) (one ω (F.gen.triple g r) h) x' μ') :
    Sol ω bdArrow val (F.gen.triple g r) lam (gpush F.gen relA g r x) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [dd1_gpush, hsol.1, ← hb]
  · have hr : F.X.Supp r := by
      have := F.suppAct g⁻¹ _ h
      rwa [F.gen.triple_inv] at this
    obtain ⟨μ, k1, k2, k3⟩ := hsol.2 hr
    obtain ⟨bdA, hbdA, htrans⟩ := hact hr h
    have hcg : sgn (F.gen.triple g r) = sgn r := by
      unfold sgn
      rw [vdim_triple]
    have hcc : sgn r * sgn r = 1 := sign_mul_self _
    have hdg : deg (F.gen.triple g r) = deg r := deg_triple F.gen g r
    have hdg1 : deg r + 1 = deg (F.gen.triple g r) + 1 := by rw [hdg]
    obtain ⟨μ', hμ'⟩ : ∃ μ' : (bdF.obj (F.gen.triple g r)).X (deg (F.gen.triple g r) + 1),
        μ' = cst (bdF.obj (F.gen.triple g r)) hdg1 ((bdA.f (deg r + 1)).hom μ) := ⟨_, rfl⟩
    have hx' : gpush F.gen relA g r x =
        cst (relF.obj (F.gen.triple g r)) hdg.symm (((relA g r).f (deg r)).hom x) :=
      gpush_apply F.gen relA g r x
    have hμd : dd1 (bdF.obj (F.gen.triple g r)) (deg (F.gen.triple g r) + 1) μ' = 0 := by
      rw [hμ', dd1_cst, hom_d_apply, k1, map_zero, map_zero]
    have hμa : ((bdArrow.app (F.gen.triple g r)).f (deg (F.gen.triple g r) + 1)).hom μ' =
        bdry relF lam (F.gen.triple g r) := by
      have e0 := congrArg (fun φ => (φ.f (deg r + 1)).hom μ) hbdA
      change ((bdArrow.app (F.gen.triple g r)).f (deg r + 1)).hom ((bdA.f (deg r + 1)).hom μ) =
        ((relA g r).f (deg r + 1)).hom (((bdArrow.app r).f (deg r + 1)).hom μ) at e0
      rw [k2] at e0
      rw [hμ', hom_cst, e0, hb]
      rfl
    have k4 := isClass_smul (sgn r) k3
    rw [smul_smul, hcc, one_smul] at k4
    have h1 : HEq (sgn r • gpush F.gen relA g r x)
        (((relA g r).f (deg r)).hom (sgn r • x)) := by
      have a1 : ((relA g r).f (deg r)).hom (sgn r • x) =
          sgn r • ((relA g r).f (deg r)).hom x := map_zsmul _ _ _
      have a2 : sgn r • gpush F.gen relA g r x = cst (relF.obj (F.gen.triple g r)) hdg.symm
          (sgn r • ((relA g r).f (deg r)).hom x) := by
        rw [hx']
        exact (map_zsmul _ _ _).symm
      rw [a1, a2]
      exact cst_heq _ _
    have h2 : HEq (sgn r • μ') ((bdA.f (deg r + 1)).hom (sgn r • μ)) := by
      have a1 : (bdA.f (deg r + 1)).hom (sgn r • μ) = sgn r • (bdA.f (deg r + 1)).hom μ :=
        map_zsmul _ _ _
      have a2 : sgn r • μ' = cst (bdF.obj (F.gen.triple g r)) hdg1
          (sgn r • (bdA.f (deg r + 1)).hom μ) := by
        rw [hμ']
        exact (map_zsmul _ _ _).symm
      rw [a1, a2]
      exact cst_heq _ _
    have k5 := htrans (sgn r • x) (sgn r • μ) k4 (sgn r • gpush F.gen relA g r x) (sgn r • μ')
      h1 h2
    have k6 := isClass_smul (sgn r) k5
    rw [smul_smul (sgn r) (sgn r) (gpush F.gen relA g r x), smul_smul (sgn r) (sgn r) μ', hcc,
      one_smul, one_smul] at k6
    refine ⟨μ', hμd, hμa, ?_⟩
    rw [hcg]
    exact k6

end Solution

end AugLambdaInduct

end ImplicitAtlas.Full.FA.AugmentedCoherence
