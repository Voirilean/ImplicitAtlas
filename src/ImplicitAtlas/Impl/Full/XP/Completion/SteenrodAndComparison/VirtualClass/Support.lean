import ImplicitAtlas.Specs.Full.SA.DerivedVirtualClass
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass.Lifting
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.DerivedModels.Shifts.Result
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SignsAndCones.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass
import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Impl.Full.SA.RigidKCech.Descent

/-!
# Auxiliary facts for the derived virtual class

Vanishing of the obstruction homology above degree zero, the truncation `τ_{≤0}` used to read
the pushforward, translation of K-projective complexes, and coefficient isomorphisms.
-/

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass

open ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Vanishing of the obstruction homology -/

section Vanish
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional
open ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClassImpl

variable (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι)

theorem vectorChains_vanish (hu : GA.UnitsAt L R) (I : Finset ι) (n : ℕ) (hn : n ≠ GA.dimE L I)
    (x : (VA.vectorChains R L I).homology n) : x = 0 := by
  classical
  obtain ⟨e⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R L I
  let u : GA.ObsLine L I R := e (1 : R)
  let φ : Module.Dual R (GA.ObsLine L I R) := e.symm.toLinearMap
  have hφ : ∀ t : GA.ObsLine L I R, φ t • u = t := by
    intro t
    change e.symm t • e (1 : R) = t
    rw [← map_smul, smul_eq_mul, mul_one, e.apply_symm_apply]
  have hcard := card_unit R L I hu
  let c : R := ((hcard.unit⁻¹ : Rˣ) : R)
  have hc : c * (Fintype.card (GA.Gamma L I) : R) = 1 := hcard.val_inv_mul
  have hfin : Module.finrank ℝ (GA.E L I) = GA.dimE L I := by
    rw [Module.finrank_pi_fintype]
    exact Finset.sum_coe_sort I (fun a => L.dim a)
  have hC : Subsingleton ((VA.vectorPair R L I).homology n) :=
    local_vanish R (GA.dimE L I) hfin n hn
  obtain ⟨z, rfl⟩ := exists_rep R (VA.vectorChains R L I) n x
  have hcl : ((VA.vectorPair R L I).homologyπ n).hom
      ((HomologicalComplex.cyclesMap (VA.vectorEval R L I u) n).hom z) = 0 :=
    Subsingleton.elim _ _
  obtain ⟨b, hb⟩ := exists_bound R (VA.vectorPair R L I) n _ hcl
  rw [map_cycle] at hb
  exact fixed_vanish R L I (VA.vectorPair R L I) (VA.vectorAction R L I) c hc
    (VA.vectorAction_mul R L I) u φ hφ n z b hb

end Vanish

theorem homology_zero_of_isZero {R : Type} [CommRing R] (V : DR.Cochains R) (q : ℤ)
    (hz : IsZero (V.X q)) (x : V.homology q) : x = 0 := by
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (V.homologyπ q)) x
  have h : z = 0 := by
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (V.iCycles q))
    have e : 𝟙 (V.X q) = 0 := hz.eq_of_src _ _
    have o : ∀ y : V.X q, y = 0 := fun y => congrArg (fun f : V.X q ⟶ V.X q => f y) e
    exact (o _).trans (o _).symm
  rw [h, map_zero]

theorem vectorMinus_vanish (R : Type) [CommRing R] {ι : Type} (L : GA.Labels.{0,0} ι)
    (hu : GA.UnitsAt L R) (I : Finset ι) (q : ℤ) (hq : 0 < q)
    (x : (VA.vectorMinus R L I).homology q) : x = 0 := by
  by_cases h : q ≤ GA.dimE L I
  · have hj : (chainIndex (GA.dimE L I : ℤ)).f ((GA.dimE L I : ℤ) - q).toNat = q := by
      change (GA.dimE L I : ℤ) - ((((GA.dimE L I : ℤ) - q).toNat : ℕ) : ℤ) = q
      omega
    let e := (VA.vectorChains R L I).extendHomologyIso (chainIndex (GA.dimE L I : ℤ)) hj
    have h0 := vectorChains_vanish R L hu I _
      (by omega : ((GA.dimE L I : ℤ) - q).toNat ≠ GA.dimE L I) (e.hom x)
    have e1 : e.inv (e.hom x) = x := congrArg (fun f => f x) e.hom_inv_id
    rw [h0, map_zero] at e1
    exact e1.symm
  · exact homology_zero_of_isZero _ q (VA.vectorMinus_zero R L I q (by omega)) x

/-! ## The truncation `τ_{≤0}` -/

section Trunc
variable {R : Type} [CommRing R] (V : DR.Cochains R)

def trSub (i : ℤ) : Submodule R (V.X i) where
  carrier := {x | (0 ≤ i → V.d i (i+1) x = 0) ∧ (0 < i → x = 0)}
  add_mem' := fun ha hb => ⟨fun h => by rw [map_add, ha.1 h, hb.1 h, add_zero],
    fun h => by rw [ha.2 h, hb.2 h, add_zero]⟩
  zero_mem' := ⟨fun _ => map_zero _, fun _ => rfl⟩
  smul_mem' := fun r _ hx => ⟨fun h => by rw [map_smul, hx.1 h, smul_zero],
    fun h => by rw [hx.2 h, smul_zero]⟩

theorem d_d_apply (i j k : ℤ) (x : V.X i) : V.d j k (V.d i j x) = 0 :=
  congrArg (fun f : V.X i ⟶ V.X k => f x) (V.d_comp_d i j k)

theorem trSub_d (i j : ℤ) (x : V.X i) (hx : x ∈ trSub V i) : V.d i j x ∈ trSub V j := by
  by_cases hij : i + 1 = j
  · subst hij
    exact ⟨fun _ => d_d_apply V _ _ _ _, fun h => hx.1 (by omega)⟩
  · rw [V.shape i j (by simpa only [ComplexShape.up_Rel] using hij)]
    exact (trSub V j).zero_mem

def truncD (i j : ℤ) : trSub V i →ₗ[R] trSub V j :=
  ((V.d i j).hom.comp (trSub V i).subtype).codRestrict (trSub V j)
    (fun x => trSub_d V i j x.1 x.2)

def trunc : DR.Cochains R where
  X i := ModuleCat.of R (trSub V i)
  d i j := ModuleCat.ofHom (truncD V i j)
  shape i j h := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change V.d i j x.1 = 0
    rw [V.shape i j h]
    rfl
  d_comp_d' i j k _ _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact d_d_apply V i j k x.1

def truncIncl : trunc V ⟶ V where
  f i := ModuleCat.ofHom (trSub V i).subtype
  comm' _ _ _ := rfl

theorem truncIncl_quasi (hV : ∀ q : ℤ, 0 < q → ∀ x : V.homology q, x = 0) :
    HA.isQuasiIso (truncIncl V) := by
  refine (HA.quasi_iff_cycle_criteria _).mpr ⟨?_, ?_⟩
  · intro n a _ hb
    obtain ⟨b, hb⟩ := hb
    change trSub V n at a
    change V.d (n-1) n b = a.1 at hb
    by_cases hn : 0 < n
    · have z : a = 0 := Subtype.ext (a.2.2 hn)
      exact ⟨0, by rw [map_zero, z]⟩
    · have m : b ∈ trSub V (n-1) := ⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
      exact ⟨(⟨b, m⟩ : trSub V (n-1)), Subtype.ext hb⟩
  · intro n b hb
    by_cases hn : 0 < n
    · obtain ⟨z, hz⟩ := DR.HomProduct.lift_exists V n b hb
      obtain ⟨b', hb'⟩ := (DR.HomProduct.kernel_iff V n z).mp (hV n hn (V.homologyπ n z))
      refine ⟨(0 : trSub V n), map_zero _, b', ?_⟩
      change (0 : V.X n) + V.d (n-1) n b' = b
      rw [zero_add, hb', hz]
    · have m : b ∈ trSub V n := ⟨fun _ => hb, fun h => absurd h hn⟩
      refine ⟨(⟨b, m⟩ : trSub V n), Subtype.ext hb, 0, ?_⟩
      change b + V.d (n-1) n 0 = b
      rw [map_zero, add_zero]

end Trunc

/-! ## Index casts and translation -/

section Casts
variable {R : Type} [CommRing R] {K L : DR.Cochains R}

theorem f_cast (φ : K ⟶ L) {p q : ℤ} (h : p = q) (x : K.X p) :
    (L.XIsoOfEq h).hom (φ.f p x) = φ.f q ((K.XIsoOfEq h).hom x) := by
  subst h
  rfl

theorem d_cast (K : DR.Cochains R) {p q p' q' : ℤ} (h : p = p') (h' : q = q') (x : K.X p) :
    K.d p' q' ((K.XIsoOfEq h).hom x) = (K.XIsoOfEq h').hom (K.d p q x) := by
  subst h h'
  rfl

theorem cast_cast (K : DR.Cochains R) {p q : ℤ} (h : p = q) (h' : q = p) (x : K.X p) :
    (K.XIsoOfEq h').hom ((K.XIsoOfEq h).hom x) = x := by
  subst h
  rfl

def signAt (R : Type) [CommRing R] (d i : ℤ) : R := if Even i then 1 else HA.shiftSign R d

theorem shiftSign_sq_one (R : Type) [CommRing R] (d : ℤ) :
    HA.shiftSign R d * HA.shiftSign R d = 1 := by
  unfold HA.shiftSign
  split <;> simp

theorem signAt_succ (R : Type) [CommRing R] (d i : ℤ) :
    signAt R d (i+1) = signAt R d i * HA.shiftSign R d := by
  unfold signAt
  by_cases h : Even i
  · rw [if_neg (by rw [Int.even_add_one]; exact not_not_intro h), if_pos h, one_mul]
  · rw [if_pos (Int.even_add_one.mpr h), if_neg h, shiftSign_sq_one]

theorem signAt_sq (R : Type) [CommRing R] (d i : ℤ) : signAt R d i * signAt R d i = 1 := by
  unfold signAt
  split
  · rw [one_mul]
  · exact shiftSign_sq_one R d

/-- The differential of the translate carries no sign; rescaling removes the sign of the shift. -/
def translateIso (P : DR.Cochains R) (d : ℤ) : HA.shiftComplex P d ≅ VA.Offset.translate d P where
  hom :=
    { f := fun i => ModuleCat.ofHom (signAt R d i • (P.XIsoOfEq (add_comm i d)).hom.hom)
      comm' := by
        intro i j h
        rw [ComplexShape.up_Rel] at h
        subst h
        rw [HA.shiftComplex_d]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change P.d (d+i) (d+(i+1)) (signAt R d i • (P.XIsoOfEq (add_comm i d)).hom x) =
          signAt R d (i+1) • (P.XIsoOfEq (add_comm (i+1) d)).hom
            (HA.shiftSign R d • P.d (i+d) (i+1+d) x)
        rw [map_smul, map_smul, smul_smul, d_cast P (add_comm i d) (add_comm (i+1) d),
          signAt_succ, mul_assoc, shiftSign_sq_one, mul_one] }
  inv :=
    { f := fun i => ModuleCat.ofHom (signAt R d i • (P.XIsoOfEq (add_comm i d)).inv.hom)
      comm' := by
        intro i j h
        rw [ComplexShape.up_Rel] at h
        subst h
        rw [HA.shiftComplex_d]
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        change HA.shiftSign R d • P.d (i+d) (i+1+d)
            (signAt R d i • (P.XIsoOfEq (add_comm i d).symm).hom x) =
          signAt R d (i+1) • (P.XIsoOfEq (add_comm (i+1) d).symm).hom (P.d (d+i) (d+(i+1)) x)
        rw [map_smul, smul_smul, d_cast P (add_comm i d).symm (add_comm (i+1) d).symm,
          signAt_succ, mul_comm] }
  hom_inv_id := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change signAt R d i • (P.XIsoOfEq (add_comm i d).symm).hom
      (signAt R d i • (P.XIsoOfEq (add_comm i d)).hom x) = x
    rw [map_smul, smul_smul, signAt_sq, one_smul, cast_cast]
  inv_hom_id := by
    apply HomologicalComplex.hom_ext
    intro i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change signAt R d i • (P.XIsoOfEq (add_comm i d)).hom
      (signAt R d i • (P.XIsoOfEq (add_comm i d).symm).hom x) = x
    rw [map_smul, smul_smul, signAt_sq, one_smul, cast_cast]

theorem kProjective_translate (P : DR.Cochains R) (d : ℤ) (hP : DR.isKProjective P) :
    DR.isKProjective (VA.Offset.translate d P) := by
  intro D hD f
  have h := DR.Shifts.shiftKProjective P d hP D hD ((translateIso P d).hom ≫ f)
  have h2 := DR.nullChain_comp_left (translateIso P d).inv h
  rwa [Iso.inv_hom_id_assoc] at h2

private theorem homology_cast (K : DR.Cochains R) {m n : ℤ} (h : m = n) (z : K.cycles m) :
    ∃ z' : K.cycles n, K.iCycles n z' = (K.XIsoOfEq h).hom (K.iCycles m z) ∧
      (eqToIso (congrArg (fun k => K.homology k) h)).hom (K.homologyπ m z) = K.homologyπ n z' := by
  subst h
  exact ⟨z, rfl, rfl⟩

theorem translateHomologyIso_cycle (K : DR.Cochains R) (d : ℤ)
    (a : (VA.Offset.translate d K).cycles 0) (b : K.cycles d)
    (h : K.iCycles d b = (K.XIsoOfEq (add_zero d)).hom ((VA.Offset.translate d K).iCycles 0 a)) :
    (VA.translateHomologyIso K d).hom ((VA.Offset.translate d K).homologyπ 0 a) =
      K.homologyπ d b := by
  have h1 := congrArg (fun f => f a)
    ((VA.Offset.translate d K).π_homologyIsoSc'_hom (-1) 0 1 (by simp) (by simp))
  let y := ((VA.Offset.translate d K).cyclesIsoSc' (-1) 0 1 (by simp) (by simp)).hom a
  have h2 := congrArg (fun f => f y)
    (K.π_homologyIsoSc'_inv (d + -1) (d + 0) (d + 1) (by simp [sub_eq_add_neg]) (by simp))
  let w := (K.cyclesIsoSc' (d + -1) (d + 0) (d + 1) (by simp [sub_eq_add_neg]) (by simp)).inv y
  have hw : K.iCycles (d+0) w = (VA.Offset.translate d K).iCycles 0 a := by
    have e1 := congrArg (fun f => f y)
      (K.cyclesIsoSc'_inv_iCycles (d + -1) (d + 0) (d + 1) (by simp [sub_eq_add_neg]) (by simp))
    have e2 := congrArg (fun f => f a)
      ((VA.Offset.translate d K).cyclesIsoSc'_hom_iCycles (-1) 0 1 (by simp) (by simp))
    exact e1.trans e2
  obtain ⟨z', hz', hπ⟩ := homology_cast K (add_zero d) w
  have hb : z' = b := by
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (K.iCycles d))
    rw [hz', hw, h]
  rw [← hb]
  refine Eq.trans ?_ hπ
  unfold VA.translateHomologyIso
  simp only [Iso.trans_hom, Iso.symm_hom, ModuleCat.comp_apply]
  refine congrArg _ ?_
  exact (congrArg _ h1).trans h2

end Casts

/-! ## Reading a functional on the degree `d` cochains -/

section Read
variable {R : Type} [CommRing R] {P : DR.Cochains R} (M : ModuleCat.{0} R) (d : ℤ)

def writeDeg : M →ₗ[R] (DR.placed M d).X d :=
  (DR.HomProduct.move (DR.coefficientZero M) (show (0:ℤ) = d + -d by omega)).comp
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom

theorem degreeRead_write (m : M) : DR.degreeRead M d (writeDeg M d m) = m := by
  change (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom.hom
    (DR.HomProduct.move (DR.coefficientZero M) (show d + -d = (0:ℤ) by omega)
      (DR.HomProduct.move (DR.coefficientZero M) (show (0:ℤ) = d + -d by omega)
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv.hom m))) = m
  rw [DR.HomProduct.move_move]
  exact congrArg (fun f : M ⟶ M => f m)
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv_hom_id

variable {M d}

/-- A closed functional in degree `d` as a chain map to `M[-d]`. -/
def ofRead (u : P.X d →ₗ[R] M) (hu : ∀ w : P.X (d-1), u (P.d (d-1) d w) = 0) :
    P ⟶ DR.placed M d where
  f i := if h : i = d then
      (P.XIsoOfEq h).hom ≫ ModuleCat.ofHom ((writeDeg M d).comp u) ≫
        ((DR.placed M d).XIsoOfEq h).inv
    else 0
  comm' i j h := by
    rw [ComplexShape.up_Rel] at h
    rw [DR.placed_d M d i j h, comp_zero]
    by_cases hj : j = d
    · subst hj
      have hi : i = j - 1 := by omega
      subst hi
      dsimp only
      rw [dif_pos rfl]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro w
      change 0 = writeDeg M j (u (P.d (j-1) j w))
      rw [hu w, map_zero]
    · dsimp only
      rw [dif_neg hj, comp_zero]

theorem readForm_ofRead (u : P.X d →ₗ[R] M) (hu : ∀ w : P.X (d-1), u (P.d (d-1) d w) = 0)
    (z : P.X d) : DR.readForm (ofRead u hu) z = u z := by
  have h : (ofRead u hu).f d z = writeDeg M d (u z) := by
    change (ofRead u hu).f d z = _
    unfold ofRead
    dsimp only
    rw [dif_pos rfl]
    rfl
  change DR.degreeRead M d ((ofRead u hu).f d z) = u z
  rw [h, degreeRead_write]

theorem exists_cycle_lift (V : DR.Cochains R) (T : DR.Cochains R) (g : T ⟶ V)
    (hg0 : g.f 0 ≫ V.d 0 1 = 0) :
    ∃ k : T.X 0 ⟶ V.cycles 0, ∀ x, V.iCycles 0 (k x) = g.f 0 x :=
  ⟨V.liftCycles (g.f 0) 1 (by simp) hg0, fun x =>
    congrArg (fun f => f x) (V.liftCycles_i (g.f 0) 1 (by simp) hg0)⟩

theorem class_of_boundary (V T : DR.Cochains R) (g : T ⟶ V) (k : T.X 0 ⟶ V.cycles 0)
    (hk : ∀ x, V.iCycles 0 (k x) = g.f 0 x) (w : T.X (-1)) :
    V.homologyπ 0 (k (T.d (-1) 0 w)) = 0 := by
  have e2 : k (T.d (-1) 0 w) = V.toCycles (-1) 0 (g.f (-1) w) := by
    apply (ModuleCat.mono_iff_injective _).mp (inferInstance : Mono (V.iCycles 0))
    rw [hk]
    have a : V.d (-1) 0 (g.f (-1) w) = g.f 0 (T.d (-1) 0 w) :=
      congrArg (fun f => f w) (g.comm (-1) 0)
    have b : V.iCycles 0 (V.toCycles (-1) 0 (g.f (-1) w)) = V.d (-1) 0 (g.f (-1) w) :=
      congrArg (fun f => f (g.f (-1) w)) (V.toCycles_i (-1) 0)
    exact (b.trans a).symm
  rw [e2]
  exact congrArg (fun f => f (g.f (-1) w)) (V.toCycles_comp_homologyπ (-1) 0)

theorem translate_d_cast (P : DR.Cochains R) (d : ℤ) (w : P.X (d-1)) :
    (P.XIsoOfEq (add_zero d).symm).hom (P.d (d-1) d w) =
      (VA.Offset.translate d P).d (-1) 0
        ((P.XIsoOfEq (show d - 1 = d + -1 by omega)).hom w) := by
  change (P.XIsoOfEq (add_zero d).symm).hom (P.d (d-1) d w) =
    P.d (d + -1) (d + 0) ((P.XIsoOfEq (show d - 1 = d + -1 by omega)).hom w)
  exact (d_cast P (show d - 1 = d + -1 by omega) (add_zero d).symm w).symm

theorem exists_cycle_read (V : DR.Cochains R) (τ : V.homology 0 →ₗ[R] R) (P : DR.Cochains R)
    (d : ℤ) (g : VA.Offset.translate d P ⟶ V) (hg0 : g.f 0 ≫ V.d 0 1 = 0) :
    ∃ y : P ⟶ DR.placed (ModuleCat.of R R) d,
      ∀ z : P.X d, ∃ c : V.cycles 0,
        V.iCycles 0 c = g.f 0 ((P.XIsoOfEq (add_zero d).symm).hom z) ∧
          DR.readForm y z = τ (V.homologyπ 0 c) := by
  obtain ⟨k, hk⟩ := exists_cycle_lift V (VA.Offset.translate d P) g hg0
  obtain ⟨u, hux⟩ : ∃ u : P.X d →ₗ[R] (ModuleCat.of R R : ModuleCat.{0} R), ∀ z, (u z : R) =
      τ (V.homologyπ 0 (k ((P.XIsoOfEq (add_zero d).symm).hom z))) :=
    ⟨τ.comp ((V.homologyπ 0).hom.comp (k.hom.comp (P.XIsoOfEq (add_zero d).symm).hom.hom)),
      fun _ => rfl⟩
  have hu : ∀ w : P.X (d-1), u (P.d (d-1) d w) = 0 := by
    intro w
    have h : (u (P.d (d-1) d w) : R) = 0 := by
      rw [hux, translate_d_cast P d w,
        class_of_boundary V (VA.Offset.translate d P) g k hk, map_zero]
    exact h
  refine ⟨ofRead u hu, fun z => ⟨k ((P.XIsoOfEq (add_zero d).symm).hom z), hk _, ?_⟩⟩
  exact Eq.trans (readForm_ofRead u hu z) (hux z)

end Read

/-! ## Coefficient isomorphisms -/

section Coeff
variable {R X : Type} [CommRing R] [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {F G H : HA.KComplex R X}

theorem faceMap_comp_total {J : Type} [LinearOrder J] (u : HA.KArrow F G) (v : HA.KArrow G H)
    (φ : Finset J → KSet X) (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1) :
    (faceMap u φ hφ).total ≫ (faceMap v φ hφ).total = (faceMap (u.comp v) φ hφ).total := by
  rw [← FaceSystem.Hom.total_comp]
  exact congrArg _ (faceHom_ext _ _ fun _ => rfl)

theorem faceMap_id_total {J : Type} [LinearOrder J] (φ : Finset J → KSet X)
    (hφ : ∀ S T : Finset J, S ⊆ T → (φ T).1 ⊆ (φ S).1) :
    (faceMap (HA.KArrow.id F) φ hφ).total = 𝟙 _ := by
  rw [← FaceSystem.Hom.total_id]
  exact congrArg _ (faceHom_ext _ _ fun _ => rfl)

theorem kMap_comp_eq (u : HA.KArrow F G) (v : HA.KArrow G H) :
    kMap u ≫ kMap v = kMap (u.comp v) := by
  refine colimit.hom_ext fun V => ?_
  change RigidCech.kCechIn F V ≫ kMap u ≫ kMap v = RigidCech.kCechIn F V ≫ kMap (u.comp v)
  rw [← Category.assoc, kCechIn_kMap, Category.assoc, kCechIn_kMap, ← Category.assoc,
    faceMap_comp_total, kCechIn_kMap]

theorem kMap_id_eq : kMap (HA.KArrow.id F) = 𝟙 _ := by
  refine colimit.hom_ext fun V => ?_
  change RigidCech.kCechIn F V ≫ kMap (HA.KArrow.id F) = RigidCech.kCechIn F V ≫ 𝟙 _
  rw [kCechIn_kMap, faceMap_id_total, Category.id_comp, Category.comp_id]

theorem kMap_isIso (j : HA.KArrow F G) (h : ∀ K, IsIso (j.app K)) : IsIso (kMap j) := by
  let i : HA.KArrow G F :=
    { app := fun K => inv (j.app K)
      naturality := fun K L hKL => by
        rw [IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
        exact (j.naturality K L hKL).symm }
  have h1 : j.comp i = HA.KArrow.id F := by
    have : ∀ (a b : HA.KArrow F F), (∀ K, a.app K = b.app K) → a = b := by
      intro a b e
      cases a
      cases b
      congr 1
      exact funext e
    exact this _ _ fun K => IsIso.hom_inv_id (j.app K)
  have h2 : i.comp j = HA.KArrow.id G := by
    have : ∀ (a b : HA.KArrow G G), (∀ K, a.app K = b.app K) → a = b := by
      intro a b e
      cases a
      cases b
      congr 1
      exact funext e
    exact this _ _ fun K => IsIso.inv_hom_id (j.app K)
  exact ⟨kMap i, by rw [kMap_comp_eq, h1, kMap_id_eq], by rw [kMap_comp_eq, h2, kMap_id_eq]⟩

theorem single_isIso {M N : ModuleCat.{0} R}
    (f : (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj M ⟶
      (CochainComplex.singleFunctor (ModuleCat.{0} R) 0).obj N)
    (h : Function.Bijective
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫ f.f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom)) : IsIso f := by
  have : ∀ i, IsIso (f.f i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      have h0 : IsIso ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫ f.f 0 ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom) :=
        (ConcreteCategory.isIso_iff_bijective _).mpr h
      have e : f.f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).hom ≫
          ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 M).inv ≫ f.f 0 ≫
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).hom) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 N).inv := by
        simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
      rw [e]
      infer_instance
    · have a := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M i hi
      have b := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 N i hi
      exact ⟨0, a.eq_of_src _ _, b.eq_of_src _ _⟩
  exact HomologicalComplex.Hom.isIso_of_components f

end Coeff

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.VirtualClass
