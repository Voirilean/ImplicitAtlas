import ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off.Pieces

/-! Suspension by a vector space, the scalar action on the obstruction orientation line and the
group actions on the slice. -/

noncomputable section
set_option linter.unusedSectionVars false

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set
open ImplicitAtlas.Full ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.VA.PartialPurity

namespace ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

variable {R : Type} [CommRing R]

/-- Transport of a scalar action along a homeomorphism of pairs. -/
theorem acts_homeo {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X) (B : Set Y)
    (f : C(X, X)) (g : C(Y, Y)) (e : X ≃ₜ Y) (hf : MapsTo f A A) (hg : MapsTo g B B)
    (hmem : ∀ x, e x ∈ B ↔ x ∈ A) (h : ∀ x, e (f x) = g (e x)) (n : ℕ) (c : R)
    (ha : Acts R A f hf n c) : Acts R B g hg n c := by
  have he : MapsTo (e : C(X, Y)) A B := fun x hx => (hmem x).2 hx
  have he' : MapsTo (e.symm : C(Y, X)) B A := fun y hy => (hmem (e.symm y)).1 (by
    rw [e.apply_symm_apply]
    exact hy)
  exact acts_push A B f g (e : C(X, Y)) hf hg he h n c (Hm_bij_homeo A B e he he' n).2 ha

/-! ## Suspension by a finite dimensional space -/

section Vec

variable {W : Type} [TopologicalSpace W]

/-- Splitting off the first coordinate. -/
def consEquiv (k : ℕ) : ℝ × ((Fin k → ℝ) × W) ≃ₜ (Fin (k+1) → ℝ) × W where
  toFun p := (Fin.cons p.1 p.2.1, p.2.2)
  invFun q := (q.1 0, (Fin.tail q.1, q.2))
  left_inv p := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact Fin.cons_zero (α := fun _ => ℝ) p.1 p.2.1
    · exact Fin.tail_cons (α := fun _ => ℝ) p.1 p.2.1
  right_inv q := Prod.ext (Fin.cons_self_tail q.1) rfl
  continuous_toFun := by
    refine Continuous.prod_mk (continuous_pi fun i => ?_) (continuous_snd.comp continuous_snd)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      exact continuous_fst
    · simp only [Fin.cons_succ]
      exact (continuous_apply j).comp (continuous_fst.comp continuous_snd)
  continuous_invFun := by
    refine Continuous.prod_mk ((continuous_apply 0).comp continuous_fst)
      (Continuous.prod_mk ?_ continuous_snd)
    exact continuous_pi fun j => (continuous_apply j.succ).comp continuous_fst

theorem acts_pow (Z : Set W) (hZ : IsClosed Z) (f : C(W, W)) (hf : MapsTo f Zᶜ Zᶜ) (n : ℕ)
    (c : R) (h : Acts R Zᶜ f hf n c) (k : ℕ) :
    Acts R (slot (Fin k → ℝ) Z) (idProd _ f) (mapsTo_idProd hf) (n+k) c := by
  induction k with
  | zero =>
    let e : W ≃ₜ (Fin 0 → ℝ) × W :=
      { toFun := fun w => (0, w)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun p => Prod.ext (Subsingleton.elim _ _) rfl
        continuous_toFun := continuous_const.prod_mk continuous_id
        continuous_invFun := continuous_snd }
    have he : MapsTo (e : C(W, (Fin 0 → ℝ) × W)) Zᶜ (slot (Fin 0 → ℝ) Z) :=
      fun w hw => mem_slot.2 fun _ => hw
    have he' : MapsTo (e.symm : C((Fin 0 → ℝ) × W, W)) (slot (Fin 0 → ℝ) Z) Zᶜ :=
      fun p hp => mem_slot.1 hp (Subsingleton.elim _ _)
    exact acts_push _ _ f (idProd _ f) (e : C(W, (Fin 0 → ℝ) × W)) hf (mapsTo_idProd hf) he
      (fun _ => rfl) n c (Hm_bij_homeo _ _ e he he' n).2 h
  | succ k ih =>
    have hZk : IsClosed (({0} : Set (Fin k → ℝ)) ×ˢ Z) := isClosed_singleton.prod hZ
    have h1 := acts_susp (R := R) (({0} : Set (Fin k → ℝ)) ×ˢ Z) hZk (idProd _ f)
      (mapsTo_idProd hf) (n+k) c ih
    let e := consEquiv (W := W) k
    have he : MapsTo (e : C(ℝ × ((Fin k → ℝ) × W), (Fin (k+1) → ℝ) × W))
        (slot ℝ (({0} : Set (Fin k → ℝ)) ×ˢ Z)) (slot (Fin (k+1) → ℝ) Z) := by
      intro p hp
      refine mem_slot.2 fun h0 hz => ?_
      change (Fin.cons p.1 p.2.1 : Fin (k+1) → ℝ) = 0 at h0
      change p.2.2 ∈ Z at hz
      have h1 : p.1 = 0 := by
        have := congrFun h0 0
        rwa [Fin.cons_zero] at this
      have h2 : p.2.1 = 0 := by
        funext j
        have := congrFun h0 j.succ
        rwa [Fin.cons_succ] at this
      exact mem_slot.1 hp h1 ⟨h2, hz⟩
    have he' : MapsTo (e.symm : C((Fin (k+1) → ℝ) × W, ℝ × ((Fin k → ℝ) × W)))
        (slot (Fin (k+1) → ℝ) Z) (slot ℝ (({0} : Set (Fin k → ℝ)) ×ˢ Z)) := by
      intro q hq
      refine mem_slot.2 fun h0 hz => ?_
      change q.1 0 = 0 at h0
      change Fin.tail q.1 ∈ ({0} : Set (Fin k → ℝ)) ∧ q.2 ∈ Z at hz
      refine mem_slot.1 hq ?_ hz.2
      funext i
      refine Fin.cases h0 (fun j => ?_) i
      exact congrFun (mem_singleton_iff.1 hz.1) j
    exact acts_push _ _ (idProd ℝ (idProd _ f)) (idProd _ f)
      (e : C(ℝ × ((Fin k → ℝ) × W), (Fin (k+1) → ℝ) × W)) (mapsTo_idProd (mapsTo_idProd hf))
      (mapsTo_idProd hf) he (fun _ => rfl) (n+k+1) c (Hm_bij_homeo _ _ e he he' (n+k+1)).2 h1

theorem acts_vec {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (Z : Set W) (hZ : IsClosed Z) (f : C(W, W)) (hf : MapsTo f Zᶜ Zᶜ) (n : ℕ) (c : R)
    (h : Acts R Zᶜ f hf n c) (k : ℕ) (hk : Module.finrank ℝ V = k) :
    Acts R (slot V Z) (idProd V f) (mapsTo_idProd hf) (n+k) c := by
  let l : (Fin k → ℝ) ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by rw [hk, Module.finrank_fin_fun])
  let e : (Fin k → ℝ) × W ≃ₜ V × W := l.toHomeomorph.prodCongr (Homeomorph.refl W)
  have he : MapsTo (e : C((Fin k → ℝ) × W, V × W)) (slot (Fin k → ℝ) Z) (slot V Z) := by
    intro p hp
    refine mem_slot.2 fun h0 => ?_
    change l p.1 = 0 at h0
    exact mem_slot.1 hp (l.injective (h0.trans (map_zero l).symm))
  have he' : MapsTo (e.symm : C(V × W, (Fin k → ℝ) × W)) (slot V Z) (slot (Fin k → ℝ) Z) := by
    intro p hp
    refine mem_slot.2 fun h0 => ?_
    change l.symm p.1 = 0 at h0
    refine mem_slot.1 hp ?_
    have := congrArg l h0
    rwa [l.apply_symm_apply, map_zero] at this
  exact acts_push _ _ (idProd _ f) (idProd V f) (e : C((Fin k → ℝ) × W, V × W))
    (mapsTo_idProd hf) (mapsTo_idProd hf) he (fun _ => rfl) (n+k) c
    (Hm_bij_homeo _ _ e he he' (n+k)).2 (acts_pow Z hZ f hf n c h k)

end Vec

/-! ## The scalar by which a group element acts on the obstruction line -/

section Orientation

variable {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι) (S : Finset ι)

/-- Extension of an element of `Γ_S` to the whole group. -/
def gext (g : GA.Gamma L S) : GA.Gamma L Finset.univ :=
  GA.gammaExtend L (Finset.subset_univ S) g

theorem gext_in (g : GA.Gamma L S) (a : ↥(Finset.univ : Finset ι)) (h : a.val ∈ S) :
    gext L S g a = g ⟨a.val, h⟩ := by
  unfold gext GA.gammaExtend
  rw [dif_pos h]

theorem gext_out (g : GA.Gamma L S) (a : ↥(Finset.univ : Finset ι)) (h : a.val ∉ S) :
    gext L S g a = 1 := by
  unfold gext GA.gammaExtend
  rw [dif_neg h]

theorem gext_mul (g h : GA.Gamma L S) : gext L S (g * h) = gext L S g * gext L S h := by
  funext a
  rw [Pi.mul_apply]
  by_cases ha : a.val ∈ S
  · rw [gext_in L S _ a ha, gext_in L S _ a ha, gext_in L S _ a ha]
    rfl
  · rw [gext_out L S _ a ha, gext_out L S _ a ha, gext_out L S _ a ha, one_mul]

theorem gext_one : gext L S 1 = 1 := by
  funext a
  by_cases ha : a.val ∈ S
  · rw [gext_in L S _ a ha]
    rfl
  · rw [gext_out L S _ a ha]
    rfl

theorem rho_gext_cancel (g : GA.Gamma L S) (e : GA.E L Finset.univ) :
    GA.rhoI L Finset.univ (gext L S g) (GA.rhoI L Finset.univ (gext L S g⁻¹) e) = e := by
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, ← gext_mul, mul_inv_cancel, gext_one, map_one,
    ContinuousLinearMap.one_apply]

variable (R)

def obsE : (singularPair R ({0}ᶜ : Set (GA.E L S))).homology (GA.dimE L S) ≃ₗ[R] R :=
  Classical.choice (obsLine_free L S R)

/-- The action of `g` on the obstruction line. -/
def obsAct (g : GA.Gamma L S) :
    (singularPair R ({0}ᶜ : Set (GA.E L S))).homology (GA.dimE L S) →ₗ[R]
      (singularPair R ({0}ᶜ : Set (GA.E L S))).homology (GA.dimE L S) :=
  Hm R ({0}ᶜ : Set (GA.E L S)) ({0}ᶜ) (GA.rhoMap L S g) (GA.rhoMap_mapsTo L S g) (GA.dimE L S)

/-- The scalar by which `g` acts on the obstruction line. -/
def obsC (g : GA.Gamma L S) : R := obsE R L S (obsAct R L S g ((obsE R L S).symm 1))

variable {R}

theorem obsAct_eq (g : GA.Gamma L S) :
    Acts R ({0}ᶜ : Set (GA.E L S)) (GA.rhoMap L S g) (GA.rhoMap_mapsTo L S g) (GA.dimE L S)
      (obsC R L S g) := by
  intro x
  change obsAct R L S g x = obsC R L S g • x
  apply (obsE R L S).injective
  have h : x = obsE R L S x • (obsE R L S).symm 1 := by
    apply (obsE R L S).injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  conv_lhs => rw [h]
  rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact mul_comm _ _

theorem obsAct_inv (g : GA.Gamma L S)
    (x : (singularPair R ({0}ᶜ : Set (GA.E L S))).homology (GA.dimE L S)) :
    obsAct R L S g (obsAct R L S g⁻¹ x) = x := by
  unfold obsAct
  rw [Hm_comp]
  refine Hm_self _ _ _ (fun e => ?_) _ x
  show GA.rhoI L S g (GA.rhoI L S g⁻¹ e) = e
  rw [← ContinuousLinearMap.mul_apply, ← map_mul, mul_inv_cancel, map_one,
    ContinuousLinearMap.one_apply]

theorem obsC_inv (g : GA.Gamma L S) : obsC R L S g * obsC R L S g⁻¹ = 1 := by
  have h := obsAct_inv (R := R) L S g ((obsE R L S).symm 1)
  have e := fun (k : GA.Gamma L S)
    (x : (singularPair R ({0}ᶜ : Set (GA.E L S))).homology (GA.dimE L S)) =>
      (show obsAct R L S k x = obsC R L S k • x from obsAct_eq (R := R) L S k x)
  rw [e, e, smul_smul] at h
  have h' := congrArg (obsE R L S) h
  rwa [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one] at h'

/-- Splitting the total obstruction space along `S`. -/
def splitE : GA.E L Finset.univ ≃ₜ GA.E L (Finset.univ \ S) × GA.E L S where
  toFun e := (fun a => e ⟨a.val, Finset.mem_univ _⟩, fun a => e ⟨a.val, Finset.mem_univ _⟩)
  invFun q a := if h : a.val ∈ S then q.2 ⟨a.val, h⟩
    else q.1 ⟨a.val, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩⟩
  left_inv e := by
    funext a
    by_cases h : a.val ∈ S
    · simp only [dif_pos h]
    · simp only [dif_neg h]
  right_inv q := by
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · show dite _ _ _ = q.1 a
      rw [dif_neg (Finset.mem_sdiff.1 a.2).2]
    · show dite _ _ _ = q.2 a
      rw [dif_pos a.2]
  continuous_toFun :=
    (continuous_pi fun _ => continuous_apply _).prod_mk (continuous_pi fun _ => continuous_apply _)
  continuous_invFun := by
    refine continuous_pi fun a => ?_
    by_cases h : a.val ∈ S
    · simp only [dif_pos h]
      exact (continuous_apply _).comp continuous_snd
    · simp only [dif_neg h]
      exact (continuous_apply _).comp continuous_fst

theorem splitE_symm_rho (g : GA.Gamma L S) (p : GA.E L (Finset.univ \ S) × GA.E L S) :
    (splitE L S).symm (p.1, GA.rhoI L S g p.2) =
      GA.rhoI L Finset.univ (gext L S g) ((splitE L S).symm p) := by
  funext a
  show dite _ _ _ = L.ρ a.val (gext L S g a) (dite _ _ _)
  by_cases h : a.val ∈ S
  · rw [dif_pos h, dif_pos h, gext_in L S g a h]
    rfl
  · rw [dif_neg h, dif_neg h, gext_out L S g a h, map_one, ContinuousLinearMap.one_apply]

theorem splitE_symm_mem (p : GA.E L (Finset.univ \ S) × GA.E L S) :
    (splitE L S).symm p ∈ ({0}ᶜ : Set (GA.E L Finset.univ)) ↔
      p ∈ slot (GA.E L (Finset.univ \ S)) ({0} : Set (GA.E L S)) := by
  have h0 : (splitE L S).symm 0 = 0 := by
    have h : (splitE L S) 0 = 0 := rfl
    rw [← h, Homeomorph.symm_apply_apply]
  have e : (splitE L S).symm p = 0 ↔ p = 0 := by
    constructor
    · intro hp
      exact (splitE L S).symm.injective (hp.trans h0.symm)
    · intro hp
      rw [hp, h0]
  rw [mem_slot, mem_compl_iff, mem_singleton_iff, e, mem_singleton_iff]
  constructor
  · intro hp h1 h2
    exact hp (Prod.ext h1 h2)
  · intro hp h
    exact hp (by rw [h]; rfl) (by rw [h]; rfl)

/-- The action of `Γ_S` on the total local homology of the obstruction space. -/
theorem obs_univ (g : GA.Gamma L S) :
    Acts R ({0}ᶜ : Set (GA.E L Finset.univ)) (GA.rhoMap L Finset.univ (gext L S g))
      (GA.rhoMap_mapsTo L Finset.univ (gext L S g)) (GA.dimE L Finset.univ) (obsC R L S g) := by
  have base := obsAct_eq (R := R) L S g
  have h1 : Acts R (slot (GA.E L (Finset.univ \ S)) ({0} : Set (GA.E L S)))
      (idProd (GA.E L (Finset.univ \ S)) (GA.rhoMap L S g))
      (mapsTo_idProd (GA.rhoMap_mapsTo L S g))
      (GA.dimE L S + GA.dimE L (Finset.univ \ S)) (obsC R L S g) :=
    acts_vec ({0} : Set (GA.E L S)) isClosed_singleton (GA.rhoMap L S g)
      (GA.rhoMap_mapsTo L S g) (GA.dimE L S) (obsC R L S g) base
      (GA.dimE L (Finset.univ \ S)) (by
        rw [Module.finrank_pi_fintype ℝ]
        exact Finset.sum_coe_sort (Finset.univ \ S) (fun a => L.dim a))
  have hd : GA.dimE L S + GA.dimE L (Finset.univ \ S) = GA.dimE L Finset.univ := by
    rw [add_comm]
    exact Finset.sum_sdiff (Finset.subset_univ S)
  rw [hd] at h1
  exact acts_homeo _ _ _ _ (splitE L S).symm _ (GA.rhoMap_mapsTo L Finset.univ (gext L S g))
    (splitE_symm_mem L S) (splitE_symm_rho L S g) _ _ h1

end Orientation

end ImplicitAtlas.Impl.Full.VA.PartialOrientationStalk.Off
