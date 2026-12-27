import Mathlib
import ImplicitAtlas.Impl.Full.SA.ChainProductTotal.Total

/-!
# Vanishing of higher limits of finite dimensional inverse systems

For a directed index preorder and finite dimensional `ℚ`-coefficients the product cochain complex
of the nerve is exact in positive degrees. The proof is by duality: the dual chain complex is a
direct sum, and appending a common upper bound to every chain contracts each cycle. From this we
deduce the two statements about the product totalization that are needed to compare its
cohomology with the inverse limit of the cohomology of the terms.
-/

open CategoryTheory ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW

variable {I : Type} [Preorder I]

section Exact

open scoped Classical

variable (V : I → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℚ (V i)]
  [∀ i, FiniteDimensional ℚ (V i)] (ρ : ∀ i j : I, i ≤ j → V j →ₗ[ℚ] V i)

/-- The horizontal differential with coefficients at the first vertex. -/
def hor (q : ℕ) (x : ∀ σ : Fin (q+1) →o I, V (σ 0)) : ∀ σ : Fin (q+2) →o I, V (σ 0) :=
  fun σ => ∑ k : Fin (q+2), (-1 : ℚ)^(k : ℕ) • ρ _ _ (first_le_face σ k) (x (faceChain σ k))

/-- The dual chains. -/
abbrev Du (q : ℕ) : Type := Π₀ σ : Fin (q+1) →o I, Module.Dual ℚ (V (σ 0))

/-- The inclusion of one summand. -/
def lsg (q : ℕ) (σ : Fin (q+1) →o I) : Module.Dual ℚ (V (σ 0)) →ₗ[ℚ] Du V q :=
  DFinsupp.lsingle (R := ℚ) (M := fun τ : Fin (q+1) →o I => Module.Dual ℚ (V (τ 0))) σ

def dbd (q : ℕ) : Du V (q+1) →ₗ[ℚ] Du V q :=
  DFinsupp.lsum ℚ fun σ => ∑ k : Fin (q+2), (-1 : ℚ)^(k : ℕ) •
    (lsg V q (faceChain σ k)).comp (ρ _ _ (first_le_face σ k)).dualMap

def pr (q : ℕ) (x : ∀ σ : Fin (q+1) →o I, V (σ 0)) : Du V q →ₗ[ℚ] ℚ :=
  DFinsupp.lsum ℚ fun σ => Module.Dual.eval ℚ (V (σ 0)) (x σ)

theorem pr_single (q : ℕ) (x : ∀ σ : Fin (q+1) →o I, V (σ 0)) (σ : Fin (q+1) →o I)
    (φ : Module.Dual ℚ (V (σ 0))) : pr V q x (DFinsupp.single σ φ) = φ (x σ) := by
  rw [pr, DFinsupp.lsum_single, Module.Dual.eval_apply]

theorem dbd_single (q : ℕ) (σ : Fin (q+2) →o I) (φ : Module.Dual ℚ (V (σ 0))) :
    dbd V ρ q (DFinsupp.single σ φ) = ∑ k : Fin (q+2), (-1 : ℚ)^(k : ℕ) •
      DFinsupp.single (β := fun τ : Fin (q+1) →o I => Module.Dual ℚ (V (τ 0)))
        (faceChain σ k) ((ρ _ _ (first_le_face σ k)).dualMap φ) := by
  rw [dbd, DFinsupp.lsum_single, LinearMap.sum_apply]
  rfl

theorem pr_dbd (q : ℕ) (x : ∀ σ : Fin (q+1) →o I, V (σ 0)) :
    (pr V q x).comp (dbd V ρ q) = pr V (q+1) (hor V ρ q x) := by
  refine DFinsupp.lhom_ext fun σ φ => ?_
  rw [LinearMap.comp_apply, dbd_single, map_sum, pr_single, hor, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, pr_single]
  rfl

theorem pr_surj (q : ℕ) (f : Du V q →ₗ[ℚ] ℚ) : ∃ x, pr V q x = f := by
  refine ⟨fun σ => (Module.evalEquiv ℚ (V (σ 0))).symm (f.comp (lsg V q σ)),
    DFinsupp.lhom_ext fun σ φ => ?_⟩
  rw [pr_single, Module.apply_evalEquiv_symm_apply]
  rfl

theorem pr_inj (q : ℕ) (x y : ∀ σ : Fin (q+1) →o I, V (σ 0)) (h : pr V q x = pr V q y) :
    x = y := by
  funext σ
  have h1 : ∀ φ : Module.Dual ℚ (V (σ 0)), φ (x σ - y σ) = 0 := fun φ => by
    rw [map_sub, ← pr_single V q x σ φ, ← pr_single V q y σ φ, h, sub_self]
  exact sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 h1)

theorem pr_zero (q : ℕ) : pr V q 0 = 0 := by
  refine DFinsupp.lhom_ext fun σ φ => ?_
  rw [pr_single]
  exact map_zero φ

/-- Append a vertex at the end of a chain. -/
def upChain {q : ℕ} (σ : Fin (q+1) →o I) (m : I) (h : ∀ j, σ j ≤ m) : Fin (q+2) →o I :=
  ⟨fun j => if hj : j.val < q+1 then σ ⟨j.val, hj⟩ else m, by
    intro a b hab
    by_cases hb : b.val < q+1
    · have ha : a.val < q+1 := lt_of_le_of_lt (show a.val ≤ b.val from hab) hb
      simp only [dif_pos ha, dif_pos hb]
      exact σ.mono hab
    · simp only [dif_neg hb]
      split
      exacts [h _, le_rfl]⟩

theorem upChain_zero {q : ℕ} (σ : Fin (q+1) →o I) (m : I) (h : ∀ j, σ j ≤ m) :
    upChain σ m h 0 = σ 0 := dif_pos (Nat.succ_pos q)

theorem upChain_apply_lt {q : ℕ} (σ : Fin (q+1) →o I) (m : I) (h : ∀ j, σ j ≤ m)
    (j : Fin (q+2)) (hj : j.val < q+1) : upChain σ m h j = σ ⟨j.val, hj⟩ := dif_pos hj

theorem upChain_apply_ge {q : ℕ} (σ : Fin (q+1) →o I) (m : I) (h : ∀ j, σ j ≤ m)
    (j : Fin (q+2)) (hj : ¬ j.val < q+1) : upChain σ m h j = m := dif_neg hj

theorem upChain_face {q : ℕ} (σ : Fin (q+2) →o I) (m : I) (h : ∀ j, σ j ≤ m) (k : Fin (q+2)) :
    faceChain (upChain σ m h) k.castSucc = upChain (faceChain σ k) m (fun _ => h _) := by
  refine DFunLike.ext _ _ fun j => ?_
  change upChain σ m h (k.castSucc.succAbove j) = _
  have hv : (k.castSucc.succAbove j).val = if j.val < k.val then j.val else j.val + 1 := by
    rw [val_succAbove']
    rfl
  have hk := k.isLt
  by_cases hj : j.val < q+1
  · have h1 : (k.castSucc.succAbove j).val < q+2 := by
      rw [hv]; split <;> omega
    rw [upChain_apply_lt _ _ _ _ h1, upChain_apply_lt _ _ _ _ hj]
    change σ _ = σ (k.succAbove ⟨j.val, hj⟩)
    refine congrArg σ (Fin.ext ?_)
    change (k.castSucc.succAbove j).val = (k.succAbove ⟨j.val, hj⟩).val
    rw [hv, val_succAbove']
  · have h1 : ¬ (k.castSucc.succAbove j).val < q+2 := by
      have := j.isLt
      rw [hv]; split <;> omega
    rw [upChain_apply_ge _ _ _ _ h1, upChain_apply_ge _ _ _ _ hj]

theorem upChain_last {q : ℕ} (σ : Fin (q+2) →o I) (m : I) (h : ∀ j, σ j ≤ m) :
    faceChain (upChain σ m h) (Fin.last (q+2)) = σ := by
  refine DFunLike.ext _ _ fun j => ?_
  change upChain σ m h ((Fin.last (q+2)).succAbove j) = σ j
  have hv : ((Fin.last (q+2)).succAbove j).val = j.val := by
    rw [val_succAbove', Fin.val_last, if_pos j.isLt]
  have h1 : ((Fin.last (q+2)).succAbove j).val < q+2 := by rw [hv]; exact j.isLt
  rw [upChain_apply_lt _ _ _ _ h1]
  exact congrArg σ (Fin.ext hv)

def cone (m : I) (q : ℕ) : Du V q →ₗ[ℚ] Du V (q+1) :=
  DFinsupp.lsum ℚ fun σ =>
    if h : ∀ j, σ j ≤ m then
      (lsg V (q+1) (upChain σ m h)).comp
        (ρ (σ 0) (upChain σ m h 0) (le_of_eq (upChain_zero σ m h).symm)).dualMap
    else 0

theorem cone_single (m : I) (q : ℕ) (σ : Fin (q+1) →o I) (h : ∀ j, σ j ≤ m)
    (φ : Module.Dual ℚ (V (σ 0))) :
    cone V ρ m q (DFinsupp.single σ φ) =
      DFinsupp.single (β := fun τ : Fin (q+2) →o I => Module.Dual ℚ (V (τ 0)))
        (upChain σ m h)
        ((ρ (σ 0) (upChain σ m h 0) (le_of_eq (upChain_zero σ m h).symm)).dualMap φ) := by
  rw [cone, DFinsupp.lsum_single, dif_pos h]
  rfl

theorem single_congr {q : ℕ} {i : I} (a b : Fin (q+1) →o I) (e : a = b) (h : i ≤ a 0)
    (g : i ≤ b 0) (φ : Module.Dual ℚ (V i)) :
    DFinsupp.single (β := fun τ : Fin (q+1) →o I => Module.Dual ℚ (V (τ 0))) a
        ((ρ i (a 0) h).dualMap φ) =
      DFinsupp.single b ((ρ i (b 0) g).dualMap φ) := by
  subst e
  rfl

variable (hρi : ∀ i (v : V i), ρ i i le_rfl v = v)
  (hρc : ∀ i j k (h : i ≤ j) (g : j ≤ k) (v : V k), ρ i j h (ρ j k g v) = ρ i k (h.trans g) v)

include hρc in
theorem dm_comp {i j k : I} (h : i ≤ j) (g : j ≤ k) (φ : Module.Dual ℚ (V i)) :
    (ρ j k g).dualMap ((ρ i j h).dualMap φ) = (ρ i k (h.trans g)).dualMap φ := by
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.dualMap_apply, hρc]

include hρi hρc in
theorem cone_identity (m : I) (q : ℕ) (σ : Fin (q+2) →o I) (h : ∀ j, σ j ≤ m)
    (φ : Module.Dual ℚ (V (σ 0))) :
    dbd V ρ (q+1) (cone V ρ m (q+1) (DFinsupp.single σ φ)) =
      cone V ρ m q (dbd V ρ q (DFinsupp.single σ φ)) +
        (-1 : ℚ)^(q+2) • (DFinsupp.single σ φ : Du V (q+1)) := by
  rw [cone_single V ρ m (q+1) σ h, dbd_single, dbd_single, map_sum, Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, cone_single V ρ m q (faceChain σ k) (fun _ => h _), Fin.coe_castSucc]
    refine congrArg ((-1 : ℚ)^(k : ℕ) • ·) ?_
    rw [dm_comp V ρ hρc, dm_comp V ρ hρc]
    exact single_congr V ρ _ _ (upChain_face σ m h k) _ _ φ
  · rw [Fin.val_last]
    refine congrArg ((-1 : ℚ)^(q+2) • ·) ?_
    rw [dm_comp V ρ hρc]
    refine (single_congr V ρ _ _ (upChain_last σ m h) _ le_rfl φ).trans ?_
    refine congrArg (DFinsupp.single σ) (LinearMap.ext fun v => ?_)
    rw [LinearMap.dualMap_apply, hρi]

include hρi hρc in
theorem hor_exact (hdir : ∀ s : Finset I, ∃ m, ∀ i ∈ s, i ≤ m) (q : ℕ)
    (x : ∀ σ : Fin (q+2) →o I, V (σ 0)) (hx : hor V ρ (q+1) x = 0) :
    ∃ y, hor V ρ q y = x := by
  have hker : LinearMap.ker (dbd V ρ q) ≤ LinearMap.ker (pr V (q+1) x) := by
    intro z hz
    obtain ⟨m, hm⟩ := hdir (z.support.biUnion fun σ => Finset.univ.image σ)
    have key : dbd V ρ (q+1) (cone V ρ m (q+1) z) =
        cone V ρ m q (dbd V ρ q z) + (-1 : ℚ)^(q+2) • z := by
      have hz' : (∑ σ ∈ z.support, DFinsupp.single σ (z σ)) = z := DFinsupp.sum_single
      have hsum : ∀ s : Finset (Fin (q+2) →o I), s ⊆ z.support →
          dbd V ρ (q+1) (cone V ρ m (q+1) (∑ σ ∈ s, DFinsupp.single σ (z σ))) =
          cone V ρ m q (dbd V ρ q (∑ σ ∈ s, DFinsupp.single σ (z σ))) +
            (-1 : ℚ)^(q+2) • ∑ σ ∈ s, DFinsupp.single σ (z σ) := by
        intro s hs
        simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun σ hσ => ?_
        exact cone_identity V ρ hρi hρc m q σ (fun j => hm _ (Finset.mem_biUnion.2
          ⟨σ, hs hσ, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)) (z σ)
      have := hsum z.support (Finset.Subset.refl _)
      rwa [hz'] at this
    have h0 : dbd V ρ q z = 0 := hz
    rw [h0, map_zero, zero_add] at key
    have e1 : (-1 : ℚ)^(q+2) * (-1)^(q+2) = 1 := by
      rw [← mul_pow]; norm_num
    have e2 : z = dbd V ρ (q+1) ((-1 : ℚ)^(q+2) • cone V ρ m (q+1) z) := by
      rw [map_smul, key, smul_smul, e1, one_smul]
    rw [LinearMap.mem_ker, e2, ← LinearMap.comp_apply, pr_dbd, hx, pr_zero,
      LinearMap.zero_apply]
  obtain ⟨g, hg⟩ : ∃ g : Du V q →ₗ[ℚ] ℚ, g.comp (dbd V ρ q) = pr V (q+1) x := by
    obtain ⟨g, hg⟩ := LinearMap.exists_extend
      (((LinearMap.ker (dbd V ρ q)).liftQ (pr V (q+1) x) hker).comp
        (dbd V ρ q).quotKerEquivRange.symm.toLinearMap)
    refine ⟨g, LinearMap.ext fun z => ?_⟩
    have h1 := LinearMap.congr_fun hg ⟨dbd V ρ q z, LinearMap.mem_range_self _ z⟩
    have h2 : (dbd V ρ q).quotKerEquivRange.symm
        ⟨dbd V ρ q z, LinearMap.mem_range_self _ z⟩ = Submodule.Quotient.mk z := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext (LinearMap.quotKerEquivRange_apply_mk _ z).symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, h2] at h1
    exact h1
  obtain ⟨y, hy⟩ := pr_surj V q g
  exact ⟨y, pr_inj V (q+1) _ _ (by rw [← pr_dbd, hy, hg])⟩

end Exact

/-! ### The product totalization -/

section Total

variable (F : InverseComplex ℚ I)

/-- Cycles of a term. -/
abbrev Zc (j : I) (iw iz : ℤ) : Submodule ℚ ((F.obj j).X iw) :=
  LinearMap.ker ((F.obj j).d iw iz).hom

/-- Boundaries inside the cycles. -/
abbrev Bc (j : I) (iu iw iz : ℤ) : Submodule ℚ (Zc F j iw iz) :=
  (LinearMap.range ((F.obj j).d iu iw).hom).comap (Zc F j iw iz).subtype

def stepZ (iw iz : ℤ) (j k : I) (h : j ≤ k) : Zc F k iw iz →ₗ[ℚ] Zc F j iw iz :=
  LinearMap.restrict ((F.step h).f iw).hom (fun x hx => by
    change (F.obj j).d iw iz ((F.step h).f iw x) = 0
    rw [F.step_d]
    change (F.step h).f iz (((F.obj k).d iw iz).hom x) = 0
    rw [LinearMap.mem_ker.1 hx, map_zero])

def stepH (iu iw iz : ℤ) (j k : I) (h : j ≤ k) :
    (Zc F k iw iz ⧸ Bc F k iu iw iz) →ₗ[ℚ] (Zc F j iw iz ⧸ Bc F j iu iw iz) :=
  Submodule.mapQ (Bc F k iu iw iz) (Bc F j iu iw iz) (stepZ F iw iz j k h) (by
    rintro x ⟨u, hu⟩
    refine ⟨(F.step h).f iu u, ?_⟩
    change (F.obj j).d iu iw ((F.step h).f iu u) = (F.step h).f iw x.1
    rw [F.step_d]
    exact congrArg _ hu)

variable [∀ j n, FiniteDimensional ℚ ((F.obj j).X n)]
  (hdir : ∀ s : Finset I, ∃ m, ∀ i ∈ s, i ≤ m)

include hdir in
/-- A column of vertical cycles whose horizontal differential is a vertical boundary is a
horizontal boundary of cycles plus a vertical boundary. -/
theorem split_col (q : ℕ) (iu iv iv' iw iz ib ih : ℤ) (hvw : iv = iw) (hvv : iv + 1 = iv')
    (huw : iu + 1 = iw) (hwz : iw + 1 = iz) (hwh : iw = ih) (hbh : ib + 1 = ih)
    (w : F.Column (q+1) iw) (hw : F.vertical (q+1) iw iz w = 0) (b : F.Column (q+2) ib)
    (hb : F.hStep (q+1) hwh w = F.vertical (q+2) ib ih b) :
    ∃ v : F.Column q iv, F.vertical q iv iv' v = 0 ∧ ∃ u : F.Column (q+1) iu,
      w = F.hStep q hvw v + F.vertical (q+1) iu iw u := by
  subst hvw hwh
  obtain rfl : ib = iu := by omega
  obtain rfl : iv' = iz := by omega
  have hcyc : ∀ σ : Fin (q+2) →o I, w σ ∈ Zc F (σ 0) iv iv' := by
    intro σ
    have h1 : (-1 : ℚ)^(q+1) • (F.obj (σ 0)).d iv iv' (w σ) = 0 := congrFun hw σ
    exact (smul_eq_zero.1 h1).resolve_left (pow_ne_zero _ (by norm_num))
  let wz : ∀ σ : Fin (q+2) →o I, Zc F (σ 0) iv iv' := fun σ => ⟨w σ, hcyc σ⟩
  obtain ⟨vh, hvh⟩ := hor_exact (fun j => Zc F j iv iv' ⧸ Bc F j ib iv iv')
    (fun j k h => stepH F ib iv iv' j k h)
    (fun i x => by
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change (F.step (le_refl i)).f iv x.1 = x.1
        rw [F.step_id]
        rfl)
    (fun i j k h g x => by
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
        change (F.step h).f iv ((F.step g).f iv x.1) = (F.step (h.trans g)).f iv x.1
        exact F.step_twice h g iv x.1)
    hdir q (fun σ => Submodule.Quotient.mk (wz σ)) (by
      funext τ
      have h1 : hor (fun j => Zc F j iv iv' ⧸ Bc F j ib iv iv')
          (fun j k h => stepH F ib iv iv' j k h) (q+1)
          (fun σ => Submodule.Quotient.mk (wz σ)) τ =
          (Bc F (τ 0) ib iv iv').mkQ (∑ k : Fin (q+3), (-1 : ℚ)^(k : ℕ) •
            stepZ F iv iv' _ _ (first_le_face τ k) (wz (faceChain τ k))) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul]
        rfl
      rw [h1, Pi.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      refine ⟨(-1 : ℚ)^(q+2) • b τ, ?_⟩
      have h2 : (F.horizontal (q+1) iv w) τ = (-1 : ℚ)^(q+2) • (F.obj (τ 0)).d ib iv (b τ) :=
        congrFun hb τ
      rw [map_smul]
      refine h2.symm.trans ?_
      rw [Submodule.coe_subtype, AddSubmonoidClass.coe_finset_sum]
      rfl)
  choose v0 hv0 using fun σ : Fin (q+1) →o I =>
    Submodule.Quotient.mk_surjective (Bc F (σ 0) ib iv iv') (vh σ)
  have hv0' : (fun σ => Submodule.Quotient.mk (v0 σ)) = vh := funext hv0
  let v : F.Column q iv := fun σ => (v0 σ).1
  have hdiff : ∀ σ : Fin (q+2) →o I,
      ∃ u : (F.obj (σ 0)).X ib,
        (F.obj (σ 0)).d ib iv u = w σ - (F.horizontal q iv v) σ := by
    intro σ
    have h1 : hor (fun j => Zc F j iv iv' ⧸ Bc F j ib iv iv')
        (fun j k h => stepH F ib iv iv' j k h) q vh σ =
        (Bc F (σ 0) ib iv iv').mkQ (∑ k : Fin (q+2), (-1 : ℚ)^(k : ℕ) •
          stepZ F iv iv' _ _ (first_le_face σ k) (v0 (faceChain σ k))) := by
      rw [map_sum, ← hv0']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul]
      rfl
    have h2 := h1.symm.trans (congrFun hvh σ)
    rw [Submodule.mkQ_apply] at h2
    have h3 := (Submodule.Quotient.eq _).1 h2.symm
    obtain ⟨u, hu⟩ := h3
    refine ⟨u, hu.trans ?_⟩
    rw [Submodule.coe_subtype, AddSubgroupClass.coe_sub, AddSubmonoidClass.coe_finset_sum]
    rfl
  choose u0 hu0 using hdiff
  have e1 : (-1 : ℚ)^(q+1) * (-1)^(q+1) = 1 := by
    rw [← mul_pow]; norm_num
  refine ⟨v, ?_, fun σ => (-1 : ℚ)^(q+1) • u0 σ, ?_⟩
  · funext σ
    change (-1 : ℚ)^q • (F.obj (σ 0)).d iv iv' (v σ) = 0
    have h1 : (F.obj (σ 0)).d iv iv' (v σ) = 0 := (v0 σ).2
    rw [h1, smul_zero]
  · funext σ
    change w σ = (F.horizontal q iv v) σ +
      (-1 : ℚ)^(q+1) • (F.obj (σ 0)).d ib iv ((-1 : ℚ)^(q+1) • u0 σ)
    rw [map_smul, smul_smul, e1, one_smul, hu0]
    abel

include hdir in
/-- Every compatible family of cycles extends to a cycle of the totalization. -/
theorem total_surj (n : ℤ) (z : F.Column 0 (n - ((0 : ℕ) : ℤ)))
    (hz : F.vertical 0 (n - ((0 : ℕ) : ℤ)) (n + 1 - ((0 : ℕ) : ℤ)) z = 0)
    (b : F.Column 1 (n - ((1 : ℕ) : ℤ)))
    (hb : F.hStep 0 (by push_cast; ring : n - ((0 : ℕ) : ℤ) = n + 1 - ((1 : ℕ) : ℤ)) z =
      F.vertical 1 (n - ((1 : ℕ) : ℤ)) (n + 1 - ((1 : ℕ) : ℤ)) b) :
    ∃ x : F.Total n, F.totalD n x = 0 ∧ x 0 = z := by
  have e1 : ∀ q : ℕ, n - ((q+1 : ℕ) : ℤ) = n + 1 - ((q+2 : ℕ) : ℤ) := fun q => by
    push_cast; ring
  let P : ℕ → Type := fun q => {t : F.Column (q+1) (n - ((q+1 : ℕ) : ℤ)) //
    F.vertical (q+2) (n + 1 - ((q+2 : ℕ) : ℤ)) (n + 1 + 1 - ((q+2 : ℕ) : ℤ))
      (F.hStep (q+1) (e1 q) t) = 0}
  have step : ∀ q (t : P q), ∃ v : F.Column (q+1) (n - ((q+1 : ℕ) : ℤ)),
      F.vertical (q+1) (n - ((q+1 : ℕ) : ℤ)) (n + 1 - ((q+1 : ℕ) : ℤ)) v = 0 ∧
      ∃ t' : P (q+1),
        F.vertical (q+2) (n - ((q+2 : ℕ) : ℤ)) (n + 1 - ((q+2 : ℕ) : ℤ)) t'.1 +
          F.hStep (q+1) (e1 q) t.1 = F.hStep (q+1) (e1 q) v := by
    intro q t
    have hH : F.hStep (q+2) (show n + 1 - ((q+2 : ℕ) : ℤ) = n + 1 + 1 - ((q+3 : ℕ) : ℤ) by
          push_cast; ring) (F.hStep (q+1) (e1 q) t.1) =
        F.vertical (q+3) (n + 1 - ((q+3 : ℕ) : ℤ)) (n + 1 + 1 - ((q+3 : ℕ) : ℤ)) 0 := by
      rw [F.hStep_sq, map_zero]
    obtain ⟨v, hv, u, hu⟩ := split_col F hdir (q+1) (n - ((q+2 : ℕ) : ℤ))
      (n - ((q+1 : ℕ) : ℤ)) (n + 1 - ((q+1 : ℕ) : ℤ)) (n + 1 - ((q+2 : ℕ) : ℤ))
      (n + 1 + 1 - ((q+2 : ℕ) : ℤ)) (n + 1 - ((q+3 : ℕ) : ℤ)) (n + 1 + 1 - ((q+3 : ℕ) : ℤ))
      (e1 q) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      (by push_cast; ring) (by push_cast; ring) (F.hStep (q+1) (e1 q) t.1) t.2 0 hH
    have hVu : F.vertical (q+2) (n - ((q+2 : ℕ) : ℤ)) (n + 1 - ((q+2 : ℕ) : ℤ)) u =
        F.hStep (q+1) (e1 q) t.1 - F.hStep (q+1) (e1 q) v :=
      eq_sub_of_add_eq' hu.symm
    refine ⟨v, hv, ⟨-u, ?_⟩, ?_⟩
    · have hm := F.mixed_hStep (q+2) (e1 (q+1))
        (show n + 1 - ((q+2 : ℕ) : ℤ) = n + 1 + 1 - ((q+3 : ℕ) : ℤ) by push_cast; ring) u
      rw [map_neg, map_neg, neg_eq_zero, eq_neg_of_add_eq_zero_left hm, neg_eq_zero, hVu,
        map_sub, F.hStep_sq, F.hStep_sq, sub_zero]
    · rw [map_neg, hVu]
      abel
  choose v hv t' ht using step
  have t0 : {t : P 0 // t.1 = -b} := by
    refine ⟨⟨-b, ?_⟩, rfl⟩
    have hm := F.mixed_hStep 1 (e1 0)
      (show n + 1 - ((1 : ℕ) : ℤ) = n + 1 + 1 - ((2 : ℕ) : ℤ) by push_cast; ring) b
    rw [map_neg, map_neg, neg_eq_zero, eq_neg_of_add_eq_zero_left hm, neg_eq_zero, ← hb,
      F.hStep_sq]
  let t : ∀ q, P q := fun q => Nat.rec (motive := P) t0.1 (fun q t => t' q t) q
  have ts : ∀ q, t (q+1) = t' q (t q) := fun q => rfl
  have ts0 : (t 0).1 = -b := t0.2
  let x : F.Total n := fun q =>
    match q with
    | 0 => z
    | q+1 => (t q).1 - v q (t q)
  refine ⟨x, ?_, rfl⟩
  funext q
  match q with
  | 0 =>
    change F.vertical 0 _ _ z + 0 = 0
    rw [hz, add_zero]
  | 1 =>
    change F.vertical 1 (n - ((1 : ℕ) : ℤ)) (n + 1 - ((1 : ℕ) : ℤ)) ((t 0).1 - v 0 (t 0)) +
      F.hStep 0 _ z = 0
    rw [map_sub, hv, sub_zero, hb, ts0, map_neg, neg_add_cancel]
  | q+2 =>
    change F.vertical (q+2) (n - ((q+2 : ℕ) : ℤ)) (n + 1 - ((q+2 : ℕ) : ℤ))
        ((t (q+1)).1 - v (q+1) (t (q+1))) + F.hStep (q+1) (e1 q) ((t q).1 - v q (t q)) = 0
    rw [map_sub, hv (q+1) (t (q+1)), sub_zero, map_sub, add_sub, ts, ht q (t q), sub_self]

include hdir in
/-- A cycle of the totalization whose components in column zero are boundaries is a boundary. -/
theorem total_inj (m : ℤ) (x : F.Total (m+1)) (hx : F.totalD (m+1) x = 0)
    (b : F.Column 0 (m - ((0 : ℕ) : ℤ)))
    (hb : F.vertical 0 (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) b = x 0) :
    ∃ y : F.Total m, F.totalD m y = x := by
  have e0 : ∀ q : ℕ, m - (q : ℤ) = m + 1 - ((q+1 : ℕ) : ℤ) := fun q => by
    push_cast; ring
  have e1 : ∀ q : ℕ, m + 1 - (q : ℤ) = m + 1 + 1 - ((q+1 : ℕ) : ℤ) := fun q => by
    push_cast; ring
  have cyc : ∀ q : ℕ,
      F.vertical (q+1) (m + 1 - ((q+1 : ℕ) : ℤ)) (m + 1 + 1 - ((q+1 : ℕ) : ℤ)) (x (q+1)) +
        F.hStep q (e1 q) (x q) = 0 := fun q => congrFun hx (q+1)
  let P : ℕ → Type := fun q => {s : F.Column q (m - (q : ℤ)) //
    F.vertical (q+1) (m + 1 - ((q+1 : ℕ) : ℤ)) (m + 1 + 1 - ((q+1 : ℕ) : ℤ))
      (x (q+1) - F.hStep q (e0 q) s) = 0}
  have step : ∀ q (s : P q), ∃ v : F.Column q (m - (q : ℤ)),
      F.vertical q (m - (q : ℤ)) (m + 1 - (q : ℤ)) v = 0 ∧ ∃ s' : P (q+1),
        F.vertical (q+1) (m - ((q+1 : ℕ) : ℤ)) (m + 1 - ((q+1 : ℕ) : ℤ)) s'.1 +
          F.hStep q (e0 q) s.1 + F.hStep q (e0 q) v = x (q+1) := by
    intro q s
    have hH : F.hStep (q+1) (e1 (q+1)) (x (q+1) - F.hStep q (e0 q) s.1) =
        F.vertical (q+2) (m + 1 - ((q+2 : ℕ) : ℤ)) (m + 1 + 1 - ((q+2 : ℕ) : ℤ))
          (-(x (q+2))) := by
      rw [map_sub, F.hStep_sq, sub_zero, map_neg]
      exact eq_neg_of_add_eq_zero_right (cyc (q+1))
    obtain ⟨v, hv, u, hu⟩ := split_col F hdir q (m - ((q+1 : ℕ) : ℤ))
      (m - (q : ℤ)) (m + 1 - (q : ℤ)) (m + 1 - ((q+1 : ℕ) : ℤ))
      (m + 1 + 1 - ((q+1 : ℕ) : ℤ)) (m + 1 - ((q+2 : ℕ) : ℤ)) (m + 1 + 1 - ((q+2 : ℕ) : ℤ))
      (e0 q) (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
      (e1 (q+1)) (by push_cast; ring) (x (q+1) - F.hStep q (e0 q) s.1) s.2 (-(x (q+2))) hH
    have hVu : F.vertical (q+1) (m - ((q+1 : ℕ) : ℤ)) (m + 1 - ((q+1 : ℕ) : ℤ)) u =
        x (q+1) - F.hStep q (e0 q) s.1 - F.hStep q (e0 q) v :=
      eq_sub_of_add_eq' hu.symm
    refine ⟨v, hv, ⟨u, ?_⟩, ?_⟩
    · have hm := F.mixed_hStep (q+1) (e0 (q+1)) (e1 (q+1)) u
      rw [map_sub, eq_neg_of_add_eq_zero_left hm, sub_neg_eq_add, hVu, map_sub, map_sub,
        F.hStep_sq, F.hStep_sq, sub_zero, sub_zero]
      exact cyc (q+1)
    · rw [hVu]
      abel
  choose v hv s' hs using step
  have s0 : {s : P 0 // s.1 = b} := by
    refine ⟨⟨b, ?_⟩, rfl⟩
    have hm := F.mixed_hStep 0 (e0 0) (e1 0) b
    rw [map_sub, eq_neg_of_add_eq_zero_left hm, sub_neg_eq_add, hb]
    exact cyc 0
  let s : ∀ q, P q := fun q => Nat.rec (motive := P) s0.1 (fun q s => s' q s) q
  have ss : ∀ q, s (q+1) = s' q (s q) := fun q => rfl
  have ss0 : (s 0).1 = b := s0.2
  let y : F.Total m := fun q => (s q).1 + v q (s q)
  refine ⟨y, ?_⟩
  funext q
  match q with
  | 0 =>
    change F.vertical 0 (m - ((0 : ℕ) : ℤ)) (m + 1 - ((0 : ℕ) : ℤ)) ((s 0).1 + v 0 (s 0)) + 0 =
      x 0
    rw [map_add, hv, add_zero, add_zero, ss0, hb]
  | q+1 =>
    change F.vertical (q+1) (m - ((q+1 : ℕ) : ℤ)) (m + 1 - ((q+1 : ℕ) : ℤ))
        ((s (q+1)).1 + v (q+1) (s (q+1))) + F.hStep q (e0 q) ((s q).1 + v q (s q)) = x (q+1)
    rw [map_add, hv (q+1) (s (q+1)), add_zero, map_add, ← add_assoc, ss]
    exact hs q (s q)

end Total

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.FiniteCW
end
