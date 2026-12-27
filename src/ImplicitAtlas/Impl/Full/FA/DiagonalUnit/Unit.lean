import Mathlib
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Strata
import ImplicitAtlas.Impl.Full.FA.DiagonalUnit.Section
import ImplicitAtlas.Impl.Full.FA.RegularMatrixCoefficient.Reduce.Main

/-!
Pardon, *Implicit atlases and integral virtual fundamental classes*, arXiv:1309.2370v6, §7.7
(the local count used in Proposition 7.7.4 and Lemma 7.7.5): the diagonal twisted coefficient of
a resolution simplex over a degenerate edge is a unit.

The diagonal flow space has a single stratum, so the boundary terms vanish and the coherent
orientation generates `H⁰` of the relative virtual cochains, through `coneIso` and `pair_class`.
A closed chain at the vertex `I = J = ∅` is pushed by `s_*` exactly to the fundamental cycle.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.FA.DiagonalUnit

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.FA.AugmentedFlow
  ImplicitAtlas.Full.FA.RegularMatrixCoefficient

/-! ### Homological algebra -/

section Homology

variable {R : Type} [CommRing R]

theorem exists_cycleAt (C : HA.ComplexOf R) (i : ℤ) (x : C.X i)
    (hx : (C.d i (i + 1)).hom x = 0) : ∃ c : C.cycles i, (C.iCycles i).hom c = x := by
  let k : ModuleCat.of R R ⟶ C.X i := ModuleCat.ofHom (LinearMap.toSpanSingleton R (C.X i) x)
  have hk : k ≫ C.d i (i + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    show (C.d i (i + 1)).hom ((1 : R) • x) = 0
    rw [one_smul]
    exact hx
  refine ⟨(C.liftCycles k (i + 1) (by simp) hk).hom (1 : R), ?_⟩
  refine (congrArg (fun m => m.hom (1 : R)) (C.liftCycles_i k (i + 1) (by simp) hk)).trans ?_
  show (1 : R) • x = x
  exact one_smul _ _

theorem boundary_at (C : HA.ComplexOf R) (i : ℤ) (c : C.cycles i) (h : (C.homologyπ i).hom c = 0) :
    ∃ u : C.X (i - 1), (C.d (i - 1) i).hom u = (C.iCycles i).hom c := by
  have hex : (ShortComplex.mk (C.toCycles (i - 1) i) (C.homologyπ i)
      (C.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel (i - 1) i (by simp))
  obtain ⟨u, hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp hex c h
  refine ⟨u, ?_⟩
  rw [← hu]
  exact (congrArg (fun m => m.hom u) (C.toCycles_i (i - 1) i)).symm

/-- A cone on a vanishing source: if the class of `λ` generates the homology of the cone, then
`λ` generates the closed elements of the target modulo boundaries. -/
theorem cone_generates {K L : HA.ComplexOf R} (φ : K ⟶ L)
    (hK : ∀ n, Subsingleton (K.X n)) (i : ℤ) (lam : L.X i)
    {M : ModuleCat.{0} R} (e : (CochainComplex.mappingCone φ).homology i ≅ M)
    (zl : (CochainComplex.mappingCone φ).cycles i)
    (hzl : ((CochainComplex.mappingCone φ).iCycles i).hom zl =
      ((CochainComplex.mappingCone.inr φ).f i).hom lam)
    (hgen : ∀ m : M, ∃ r : R,
      m = r • e.hom.hom (((CochainComplex.mappingCone φ).homologyπ i).hom zl))
    (z₀ : L.X i) (hz₀ : (L.d i (i + 1)).hom z₀ = 0) :
    ∃ (r : R) (b : L.X (i - 1)), z₀ = r • lam + (L.d (i - 1) i).hom b := by
  have hcl : ((CochainComplex.mappingCone φ).d i (i + 1)).hom (((CochainComplex.mappingCone.inr φ).f i).hom z₀) = 0 := by
    rw [comm_apply (CochainComplex.mappingCone.inr φ), hz₀, map_zero]
  obtain ⟨c0, hc0⟩ := exists_cycleAt (CochainComplex.mappingCone φ) i _ hcl
  obtain ⟨r, hr⟩ := hgen (e.hom.hom (((CochainComplex.mappingCone φ).homologyπ i).hom c0))
  have hinj : Function.Injective e.hom.hom :=
    (ModuleCat.mono_iff_injective e.hom).mp inferInstance
  have hπ : ((CochainComplex.mappingCone φ).homologyπ i).hom (c0 - r • zl) = 0 := by
    rw [map_sub, map_smul, sub_eq_zero]
    apply hinj
    rw [map_smul]
    exact hr
  obtain ⟨u, hu⟩ := boundary_at (CochainComplex.mappingCone φ) i _ hπ
  rw [map_sub, map_smul, hc0, hzl] at hu
  have hdec : u = ((CochainComplex.mappingCone.inr φ).f (i - 1)).hom
      (((CochainComplex.mappingCone.snd φ).v (i - 1) (i - 1) (add_zero _)).hom u) := by
    have h := congrArg (fun m => m.hom u)
      (CochainComplex.mappingCone.id_X φ (i - 1) (i - 1 + 1) rfl)
    change ((CochainComplex.mappingCone.inl φ).v (i - 1 + 1) (i - 1) (by omega)).hom
        (((CochainComplex.mappingCone.fst φ).1.v (i - 1) (i - 1 + 1) rfl).hom u) +
      ((CochainComplex.mappingCone.inr φ).f (i - 1)).hom
        (((CochainComplex.mappingCone.snd φ).v (i - 1) (i - 1) (add_zero _)).hom u) = u at h
    have h0 : ((CochainComplex.mappingCone.fst φ).1.v (i - 1) (i - 1 + 1) rfl).hom u = 0 :=
      (hK _).elim _ _
    rw [h0, map_zero, zero_add] at h
    exact h.symm
  refine ⟨r, ((CochainComplex.mappingCone.snd φ).v (i - 1) (i - 1) (add_zero _)).hom u, ?_⟩
  generalize ((CochainComplex.mappingCone.snd φ).v (i - 1) (i - 1) (add_zero _)).hom u = b at hdec ⊢
  rw [hdec, comm_apply (CochainComplex.mappingCone.inr φ)] at hu
  have hzero : ((CochainComplex.mappingCone.inr φ).f i).hom ((L.d (i - 1) i).hom b - (z₀ - r • lam)) = 0 := by
    rw [map_sub, map_sub, map_smul, hu, sub_self]
  have hsnd : ∀ y : L.X i,
      ((CochainComplex.mappingCone.snd φ).v i i (add_zero _)).hom (((CochainComplex.mappingCone.inr φ).f i).hom y) = y :=
    fun y => congrArg (fun m => m.hom y) (CochainComplex.mappingCone.inr_f_snd_v φ i)
  have h := congrArg ((CochainComplex.mappingCone.snd φ).v i i (add_zero _)).hom hzero
  rw [hsnd, map_zero, sub_eq_zero] at h
  rw [h]
  abel

theorem subsingleton_of_cxIso {C D : HA.ComplexOf R} (φ : C ≅ D) (n : ℤ)
    (h : Subsingleton (D.X n)) : Subsingleton (C.X n) := by
  have e : ∀ x : C.X n, (φ.inv.f n).hom ((φ.hom.f n).hom x) = x :=
    fun x => congrArg (fun m => (m.f n).hom x) φ.hom_inv_id
  refine ⟨fun a b => ?_⟩
  rw [← e a, ← e b, h.elim ((φ.hom.f n).hom a) ((φ.hom.f n).hom b)]

theorem xiso_d (C : HA.ComplexOf R) {i i' j j' : ℤ} (hi : i = i') (hj : j = j') (x : C.X i) :
    (C.d i' j').hom ((C.XIsoOfEq hi).hom.hom x) = (C.XIsoOfEq hj).hom.hom ((C.d i j).hom x) := by
  subst hi hj
  rfl

theorem xiso_xiso (C : HA.ComplexOf R) {i j : ℤ} (h : i = j) (h' : j = i) (x : C.X i) :
    (C.XIsoOfEq h').hom.hom ((C.XIsoOfEq h).hom.hom x) = x := by
  subst h
  rfl

theorem castX_heq (C : HA.ComplexOf R) {a b : ℤ} (e : a = b) (x : C.X a) :
    HEq (HA.castX C e x) x := by
  subst e
  exact heq_of_eq rfl

theorem totalUnshift_vertexIncl {S : Type} [PartialOrder S] [Fintype S] (k : ℤ)
    (G : HA.Diagram R S) (s : S) (x : (G.obj s s le_rfl).X (0 - k)) :
    ((totalUnshift k G).f 0).hom (((HA.vertexIncl G s).f (0 - k)).hom x) =
      ((HA.vertexIncl (shiftDiagram k G) s).f 0).hom x := by
  change VA.StratumTotal.flagShift G (shiftDiagram k G) k
      (fun a b h m m' e => HA.castX (G.obj a b h) (show m = m' - k by omega)) (0 - k) 0 (by omega)
      (HA.flagSumIn G 0 (0 - k) (HA.flagIn G 0 (0 - k + ((0 : ℕ) : ℤ)) (HA.vertexFlag s)
        (HA.castX (HA.flagValue G (HA.vertexFlag s)) (by simp) x))) =
    HA.flagSumIn (shiftDiagram k G) 0 0 (HA.flagIn (shiftDiagram k G) 0 (0 + ((0 : ℕ) : ℤ))
      (HA.vertexFlag s)
      (HA.castX (HA.flagValue (shiftDiagram k G) (HA.vertexFlag s)) (by simp) x))
  rw [VA.StratumTotal.flagShift_in]
  refine congrArg (fun z => HA.flagSumIn (shiftDiagram k G) 0 0
    (HA.flagIn (shiftDiagram k G) 0 (0 + ((0 : ℕ) : ℤ)) (HA.vertexFlag s) z)) (eq_of_heq ?_)
  exact (castX_heq _ _ _).trans ((castX_heq _ _ _).trans
    (castX_heq (HA.flagValue (shiftDiagram k G) (HA.vertexFlag s)) _ x).symm)

theorem unit_of_fundamental {C W Q K : HA.ComplexOf R} (S : C ⟶ W) (π : Q ⟶ W) (μ : Q ⟶ K)
    (i : ℤ) (hi : i = 0) (lam : C.X i) (lt : Q.X i) (z0 : C.X 0) (Ef : W.X 0)
    (hz0 : (C.d 0 1).hom z0 = 0)
    (gen : ∀ z : C.X i, (C.d i (i + 1)).hom z = 0 →
      ∃ (r : R) (b : C.X (i - 1)), z = r • lam + (C.d (i - 1) i).hom b)
    (hsz : (S.f 0).hom z0 = Ef) (hEf : (W.d 0 1).hom Ef = 0)
    (hpil : (π.f i).hom lt = (S.f i).hom lam) (hlt : (Q.d i (i + 1)).hom lt = 0)
    (hqis : ∀ j, Function.Bijective (HomologicalComplex.homologyMap π j).hom)
    (hsurj : ∀ j, Function.Surjective (π.f j).hom)
    (e : R ≃ₗ[R] K.X 0) (hK : ∀ k : ℤ, k ≠ 0 → Subsingleton (K.X k))
    (h1 : ∀ w : Q.X 0, (Q.d 0 1).hom w = 0 → (π.f 0).hom w = Ef → (μ.f 0).hom w = e 1) :
    IsUnit (e.symm ((μ.f 0).hom ((Q.XIsoOfEq hi).hom.hom lt))) := by
  subst hi
  change IsUnit (e.symm ((μ.f 0).hom lt))
  have hlt' : (Q.d 0 1).hom lt = 0 := hlt
  obtain ⟨r, b, hrb⟩ := gen z0 hz0
  have hEfeq : Ef = r • (π.f 0).hom lt + (W.d (0 - 1) 0).hom ((S.f (0 - 1)).hom b) := by
    rw [← hsz, hrb, map_add, map_smul, hpil, comm_apply S]
  obtain ⟨cE, hcE⟩ := exists_cycle0 W Ef hEf
  obtain ⟨a, ha⟩ := (hqis 0).2 ((W.homologyπ 0).hom cE)
  obtain ⟨cw, rfl⟩ := homologyπ_surj Q 0 a
  rw [homologyMap_class] at ha
  have h0 : (W.homologyπ 0).hom ((HomologicalComplex.cyclesMap π 0).hom cw - cE) = 0 := by
    rw [map_sub, ha, sub_self]
  obtain ⟨u1, hu1⟩ := boundary_of_class_zero _ _ h0
  obtain ⟨b1, hb1⟩ := hsurj (-1) u1
  obtain ⟨w', hw'⟩ : ∃ w' : Q.X 0, w' = (Q.iCycles 0).hom cw - (Q.d (-1) 0).hom b1 := ⟨_, rfl⟩
  have hπw : (π.f 0).hom w' = Ef := by
    rw [hw', map_sub, ← comm_apply, hb1, hu1, map_sub, iCycles_cyclesMap, hcE]
    abel
  have hdw' : (Q.d 0 1).hom w' = 0 := by
    rw [hw', map_sub, d_iCycles0, d_d_apply, sub_zero]
  obtain ⟨b2, hb2⟩ := hsurj (0 - 1) ((S.f (0 - 1)).hom b)
  obtain ⟨vv, hvv⟩ : ∃ vv : Q.X 0, vv = r • lt - w' + (Q.d (0 - 1) 0).hom b2 := ⟨_, rfl⟩
  have hdv : (Q.d 0 1).hom vv = 0 := by
    rw [hvv, map_add, map_sub, map_smul, hlt', hdw', d_d_apply, smul_zero, sub_zero, add_zero]
  have hπv : (π.f 0).hom vv = 0 := by
    rw [hvv, map_add, map_sub, map_smul, hπw, ← comm_apply, hb2, hEfeq]
    abel
  obtain ⟨cv, hcv⟩ := exists_cycle0 Q vv hdv
  have hcls : (Q.homologyπ 0).hom cv = 0 := by
    apply (hqis 0).1
    rw [map_zero, homologyMap_class]
    have : (HomologicalComplex.cyclesMap π 0).hom cv = 0 := by
      apply (ModuleCat.mono_iff_injective (W.iCycles 0)).mp inferInstance
      rw [iCycles_cyclesMap, hcv, hπv, map_zero]
    rw [this, map_zero]
  obtain ⟨u2, hu2⟩ := boundary_of_class_zero _ _ hcls
  rw [hcv] at hu2
  have hμd : ∀ k : ℤ, k ≠ 0 → ∀ u : Q.X k, (μ.f 0).hom ((Q.d k 0).hom u) = 0 := by
    intro k hk u
    rw [← comm_apply]
    have := hK k hk
    rw [Subsingleton.elim ((μ.f k).hom u) 0, map_zero]
  have hμw := h1 w' hdw' hπw
  have hμl : r • (μ.f 0).hom lt = e 1 := by
    have h := congrArg (μ.f 0).hom hu2
    rw [hμd (-1) (by omega), hvv, map_add, map_sub, map_smul, hμd (0 - 1) (by omega),
      add_zero, hμw] at h
    exact sub_eq_zero.mp h.symm
  have hc : r * e.symm ((μ.f 0).hom lt) = 1 := by
    have h := congrArg e.symm hμl
    rwa [map_smul, LinearEquiv.symm_apply_apply, smul_eq_mul] at h
  exact isUnit_of_mul_eq_one _ r (by rw [mul_comm]; exact hc)

theorem tensor_generates {G : Type} [AddCommGroup G] (s₀ : G) (h : ∀ g : G, ∃ n : ℤ, g = n • s₀)
    (y : R ⊗[ℤ] G) : ∃ r : R, y = r • ((1 : R) ⊗ₜ[ℤ] s₀) := by
  have e : ∀ r : R, r • ((1 : R) ⊗ₜ[ℤ] s₀) = r ⊗ₜ[ℤ] s₀ := fun r => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [e]
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
  | tmul a g =>
    obtain ⟨n, rfl⟩ := h g
    exact ⟨n • a, (TensorProduct.smul_tmul n a s₀).symm⟩
  | add a b ha hb =>
    obtain ⟨r, hr⟩ := ha
    obtain ⟨s, hs⟩ := hb
    exact ⟨r + s, by rw [TensorProduct.add_tmul, hr, hs]⟩

end Homology

/-! ### Sections of an orientation system over a point -/

theorem sections_generated {Y : Type} [TopologicalSpace Y] [Subsingleton Y] [Nonempty Y]
    (O : GA.OrientationSystem Y ℤ) (s : ∀ y : ↥((⊤ : Opens Y).1), O.fiber y.val)
    (hs : GA.IsSection O (⊤ : Opens Y).1 s)
    (hgen : ∀ y : ↥((⊤ : Opens Y).1),
      ∃ φ : ↥(O.fiber y.val) ≃ₗ[ℤ] ℤ, φ (s y) = 1)
    (g : ↥((HA.sheafifyOpen O.openModule).obj ⊤)) :
    ∃ n : ℤ, g = n • (GA.sectionToSheafification O ⊤ s hs :
      ↥((HA.sheafifyOpen O.openModule).obj ⊤)) := by
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  let x0 : ↥((⊤ : Opens Y).1) := ⟨y0, trivial⟩
  obtain ⟨φ, hφ⟩ := hgen x0
  change ↥(HA.germSections O.openModule ⊤) at g
  refine ⟨φ (g.val x0), ?_⟩
  apply Subtype.ext
  funext x
  have hx : x = x0 := Subtype.ext (Subsingleton.elim _ _)
  subst hx
  change g.val x0 = φ (g.val x0) • s x0
  apply φ.injective
  rw [map_zsmul, hφ, smul_eq_mul, mul_one]

/-- Over a point, the sections of `o ⊗ R` are the multiples of the orientation section. -/
theorem coeffSections_generated {Y : Type} [TopologicalSpace Y] [Subsingleton Y] [Nonempty Y]
    (O : GA.OrientationSystem Y ℤ) (R : Type) [CommRing R] (s : ∀ y : Y, O.fiber y)
    (hs : GA.IsSection O Set.univ (fun y => s y.val))
    (hgen : ∀ y : Y, ∃ φ : ↥(O.fiber y) ≃ₗ[ℤ] ℤ, φ (s y) = 1)
    (m : GA.coeffSections O R) : ∃ r : R, m = r • GA.oneSection O R s hs := by
  obtain ⟨y0⟩ := (inferInstance : Nonempty Y)
  obtain ⟨φ, hφ⟩ := hgen y0
  have gen : ∀ g : O.fiber y0, ∃ n : ℤ, g = n • s y0 := fun g =>
    ⟨φ g, φ.injective (by rw [map_zsmul, hφ, smul_eq_mul, mul_one])⟩
  obtain ⟨r, hr⟩ := tensor_generates (R := R) (s y0) gen (m.1 y0)
  refine ⟨r, Subtype.ext (funext fun y => ?_)⟩
  obtain rfl : y = y0 := Subsingleton.elim _ _
  exact hr

/-! ### The diagonal coefficient -/

section Main

variable {X : SimpBase.{0}} {P : Generators.{0, 0} X.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram X.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {ω : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]
  (ρ : ResolutionData E A ω R 1) (v : X.cell 0)
  (hf : ρ.toSemiMap.toHom.app (topStdSimplex 1) = degenerateSimplex X v 1)
  (hreg : DegenerateDiagonalRegular E A ω)

include hf hreg in
theorem lam_zero (T : FlowTriple (Generators.pullback ρ.toSemiMap.toHom P))
    (h : (Generators.pullback ρ.toSemiMap.toHom P).action _ T.q <
      (Generators.pullback ρ.toSemiMap.toHom P).action _ T.p) :
    ρ.lamSystem.chain T = 0 := by
  refine element_zero_of_not_supp ρ ρ.replacement.Q T (fun hQ => ?_) _ _
  have hX : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp T :=
    ρ.obstruction_supp T ((ρ.replacement.supp T).mp hQ)
  have hne := FModule.nonempty_of_supp _ T hX
  rw [ρ.pullback_fmodule] at hne
  change Nonempty (E.X.obj (T.along ρ.toSemiMap.toHom)) at hne
  have h1 := app_vertex ρ.toSemiMap.toHom v hf ((SemiBase.stdSimplex 1).vertex T.σ)
  have h2 := app_vertex ρ.toSemiMap.toHom v hf ((SemiBase.stdSimplex 1).lastVertex T.σ)
  have h3 := action_le_of_flow hreg v (T.along ρ.toSemiMap.toHom)
    (cast (congrArg P.gen h1) T.p) (cast (congrArg P.gen h2) T.q)
    (app_deg ρ.toSemiMap.toHom v hf T.σ)
    ((cast_heq _ _ : HEq (T.along ρ.toSemiMap.toHom).p T.p).trans (cast_heq _ _).symm)
    ((cast_heq _ _ : HEq (T.along ρ.toSemiMap.toHom).q T.q).trans (cast_heq _ _).symm) hne
  have e1 := action_cast (P := P) h1 T.p
  have e2 := action_cast (P := P) h2 T.q
  have h4 := e1 ▸ e2 ▸ h3
  exact absurd h (not_lt.mpr h4)

variable (p : (Generators.pullback ρ.toSemiMap.toHom P).gen
    ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)))
  (q : (Generators.pullback ρ.toSemiMap.toHom P).gen
    ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)))
  (hpq : HEq p q)

include hf hpq in
theorem action_diag :
    (Generators.pullback ρ.toSemiMap.toHom P).action _ p =
      (Generators.pullback ρ.toSemiMap.toHom P).action _ q := by
  have hvtx := app_vertex ρ.toSemiMap.toHom v hf
  have hp' := action_cast (P := P) (hvtx ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1))) p
  have hq' := action_cast (P := P) (hvtx ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1))) q
  refine hp'.symm.trans (Eq.trans ?_ hq')
  exact congrArg (P.action v) (eq_of_heq ((cast_heq _ _).trans (hpq.trans (cast_heq _ _).symm)))

include hf hreg hpq in
theorem lam_closed_diag :
    ((ρ.replacement.Q.obj (diagT ρ.toSemiMap.toHom p q)).d
      (FreeResolution.cochainDegree (diagT ρ.toSemiMap.toHom p q))
      (FreeResolution.cochainDegree (diagT ρ.toSemiMap.toHom p q) + 1)).hom
        (ρ.lamSystem.chain (diagT ρ.toSemiMap.toHom p q)) = 0 := by
  set t := diagT ρ.toSemiMap.toHom p q with htdef
  have hd := FreeResolution.cochainDegree_homogeneous
    (P := Generators.pullback ρ.toSemiMap.toHom P)
  have hpqa := action_diag ρ v hf p q hpq
  have hfaces : ∀ k ∈ Finset.Ico 1 t.n, ρ.lamSystem.faces t k = 0 := by
    intro k hk
    obtain ⟨h0, hn⟩ := Finset.mem_Ico.mp hk
    change k < 1 at hn
    omega
  have hprods : ∀ k, (ρ.lamSystem.products t k).sum (fun _ x => x) = 0 := by
    intro k
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨hk, q'⟩ := i
    have hmid := ρ.lamSystem.products_mem t k _ hi
    have h := ρ.lamSystem.products_eq hd t ⟨k, hk⟩ q' hmid.1 hmid.2
    change ρ.lamSystem.products t k ⟨hk, q'⟩ = 0
    rw [h]
    have hk2 : k < 2 := hk
    have hzero : ρ.lamSystem.chain (t.left ⟨k, hk⟩ q' hmid.1) = 0 ∨
        ρ.lamSystem.chain (t.right ⟨k, hk⟩ q' hmid.2) = 0 := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk2 with h1 | h1
      · have hk0 : k = 0 := by omega
        refine Or.inr (lam_zero ρ v hf hreg _ ?_)
        have ep := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (FlowTriple.right_p_total t ⟨k, hk⟩ q' hmid.2)
        have eq := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (FlowTriple.right_q_total t ⟨k, hk⟩ q' hmid.2)
        rcases hmid.1 with h2 | h2
        · change 0 < k at h2
          omega
        refine lt_of_eq_of_lt eq (lt_of_lt_of_eq (lt_of_eq_of_lt ?_ h2) ep.symm)
        exact hpqa.symm
      · refine Or.inl (lam_zero ρ v hf hreg _ ?_)
        have ep := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (FlowTriple.left_p_total t ⟨k, hk⟩ q' hmid.1)
        have eq := congrArg (fun z : (Generators.pullback ρ.toSemiMap.toHom P).total =>
          (Generators.pullback ρ.toSemiMap.toHom P).action z.1 z.2)
          (FlowTriple.left_q_total t ⟨k, hk⟩ q' hmid.1)
        rcases hmid.2 with h2 | h2
        · change k < 1 at h2
          omega
        refine lt_of_eq_of_lt eq (lt_of_lt_of_eq (lt_of_lt_of_eq h2 ?_) ep.symm)
        exact hpqa.symm
    rcases hzero with hz | hz
    · rw [hz]
      unfold FreeResolution.tensorElem
      rw [TensorProduct.zero_tmul, map_zero, map_zero]
    · rw [hz]
      unfold FreeResolution.tensorElem
      rw [TensorProduct.tmul_zero, map_zero, map_zero]
  rw [ρ.lamSystem.boundary t]
  unfold Resolution.systemBoundaryR
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, sub_zero]
  · intro k hk
    rw [hfaces k hk, smul_zero]
  · intro k _
    rw [hprods k, smul_zero]

theorem grade_cast {A' B' : X.toSemiBase.cell 0} (h : A' = B') (x : P.gen A') :
    P.grade B' (cast (congrArg P.gen h) x) = P.grade A' x := by
  subst h; rfl

include hf hpq in
theorem vdim_diag : (diagT ρ.toSemiMap.toHom p q).vdim = 0 := by
  rw [← vdim_along ρ.toSemiMap.toHom, along_diag ρ.toSemiMap.toHom v hf p q hpq]
  unfold FlowTriple.vdim diagTriple
  dsimp only
  rw [grade_cast (P := P) (degenerateSimplex_vertex X v 1).symm,
    grade_cast (P := P) (degenerateSimplex_lastVertex X v 1).symm]
  push_cast
  ring

include hf hreg hpq in
/-- The diagonal twisted coefficient over a degenerate edge is a unit. -/
theorem isUnit_diag : IsUnit (twistedCoefficient ρ (diagT ρ.toSemiMap.toHom p q)) := by
  set dt := diagT ρ.toSemiMap.toHom p q with hdt
  have hW : ρ.pullbackDiagram.toFlowCategoryDiagram.X =
      E.toFlowCategoryDiagram.X.pullback ρ.toSemiMap.toHom := ρ.pullback_fmodule
  have hstr : Subsingleton (FModule.Strata ρ.pullbackDiagram.toFlowCategoryDiagram.X dt) :=
    subsingleton_strata ρ.toSemiMap.toHom v hf p q hreg _ hW hpq
  have hr : dt.along ρ.toSemiMap.toHom = diagTriple v (p₀ ρ.toSemiMap.toHom v hf p) := along_diag ρ.toSemiMap.toHom v hf p q hpq
  have hEne : Nonempty (E.X.obj (dt.along ρ.toSemiMap.toHom)) := obj_nonempty hreg v _ _ hr
  have hEsub : Subsingleton (E.X.obj (dt.along ρ.toSemiMap.toHom)) := obj_subsingleton hreg v _ _ hr
  have hobj : ρ.pullbackDiagram.toFlowCategoryDiagram.X.obj dt =
      E.toFlowCategoryDiagram.X.obj (dt.along ρ.toSemiMap.toHom) := by rw [hW]; rfl
  have hne : Nonempty (ρ.pullbackDiagram.toFlowCategoryDiagram.X.obj dt) := by
    rw [hobj]; exact hEne
  have hsub : Subsingleton (ρ.pullbackDiagram.toFlowCategoryDiagram.X.obj dt) := by
    rw [hobj]; exact hEsub
  have hs : ρ.pullbackDiagram.toFlowCategoryDiagram.X.Supp dt := by
    refine FModule.Supp.nonzero dt (fun hI => ?_)
    obtain ⟨hI⟩ := hI
    obtain ⟨x⟩ := hne
    exact ((hI.to (TopCat.of PEmpty)) x : PEmpty).elim
  letI : ∀ t, Finite (ρ.subAtlasB.index t) :=
    Resolution.subAtlasBFinite ρ.B_finite ρ.subAtlasB_index
  set top := FModule.Strata.top ρ.pullbackDiagram.toFlowCategoryDiagram.X dt hs with htopdef
  have htop : ∀ s : FModule.Strata ρ.pullbackDiagram.toFlowCategoryDiagram.X dt, s = top :=
    fun s => hstr.elim _ _
  have hcod : ∀ s : FModule.Strata ρ.pullbackDiagram.toFlowCategoryDiagram.X dt, s.codim = 0 :=
    fun s => by
      rw [htop s]
      exact (FModule.Strata.codim_eq_zero_iff _ dt hs top).mpr rfl
  have hv0 : dt.vdim = 0 := vdim_diag ρ v hf p q hpq
  have hdeg : FreeResolution.cochainDegree dt = 0 := by
    unfold FreeResolution.cochainDegree; omega
  -- the boundary terms vanish
  have hbdAug : ∀ n, Subsingleton ((augBd (ρ.augCoh dt)).X n) := by
    intro n
    refine subsingleton_flagSum (bdDiag (ρ.augCoh dt)) (fun a b hab m => ?_) n
    change Subsingleton ((bdTerm ρ.augData dt hab).X m)
    rw [bdTerm_top ρ.augData dt hab ⟨hcod a, hcod b⟩]
    refine subsingleton_virtualBd (closedA ρ.augData dt hab) R (ρ.augData.units dt b)
      (fun J => ?_) m
    refine Set.eq_empty_of_forall_not_mem fun y hy => ?_
    have hy' : (ρ.subAtlasB.atlas dt b).chartLevel J y.val <
        (⟨a, hab⟩ : {x // x ≤ b}) := hy
    exact absurd (Subtype.ext (hstr.elim _ _)) (ne_of_lt hy')
  have hbd : ∀ n, Subsingleton ((ρ.bdFModule.obj dt).X n) := fun n =>
    subsingleton_of_cxIso (ρ.bdIso dt) n (hbdAug (n - -dt.vdim))
  set lam := ρ.chainSystem.chain dt with hlam
  have hmu : ρ.mu dt = 0 := (hbd _).elim _ _
  -- the orientation generates the fibres
  have hgenO : ∀ x : CornerSpace ρ.pullbackDiagram.toFlowCategoryDiagram dt top,
      ∃ φ : ↥((ρ.pullbackOrientation.O dt top).fiber x) ≃ₗ[ℤ] ℤ,
        φ (ρ.pullbackOrientation.ω dt hs x) = 1 := by
    intro x
    obtain ⟨Φ⟩ := ρ.pullback_pinned
    have hE : E.X.Supp (dt.along ρ.toSemiMap.toHom) := by
      refine FModule.Supp.nonzero _ (fun hI => ?_)
      obtain ⟨hI⟩ := hI
      obtain ⟨y⟩ := hEne
      exact ((hI.to (TopCat.of PEmpty)) y : PEmpty).elim
    have hsubE : Subsingleton (E.X.Strata (dt.along ρ.toSemiMap.toHom)) :=
      ⟨fun a b => (Φ.κ dt).symm.injective (hstr.elim _ _)⟩
    have hκ : Φ.κ dt top = FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE := hsubE.elim _ _
    have key : ∀ (s' : E.X.Strata (dt.along ρ.toSemiMap.toHom)),
        s' = FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE →
        ∀ (y : CornerSpace E.toFlowCategoryDiagram (dt.along ρ.toSemiMap.toHom) s')
          (θ : ↥((ρ.pullbackOrientation.O dt top).fiber x) ≃ₗ[ℤ]
            ↥((ω.O (dt.along ρ.toSemiMap.toHom) s').fiber y)),
          (∀ x' : CornerSpace E.toFlowCategoryDiagram (dt.along ρ.toSemiMap.toHom)
              (FModule.Strata.top E.X (dt.along ρ.toSemiMap.toHom) hE),
            HEq (θ (ρ.pullbackOrientation.ω dt hs x)) (ω.ω (dt.along ρ.toSemiMap.toHom) hE x')) →
          ∃ φ : ↥((ρ.pullbackOrientation.O dt top).fiber x) ≃ₗ[ℤ] ℤ,
            φ (ρ.pullbackOrientation.ω dt hs x) = 1 := by
      intro s' hs' y θ hθ
      subst hs'
      obtain ⟨φ, hφ⟩ := omega_generates hreg v _ _ hr hE y
      exact ⟨θ.trans φ, by rw [LinearEquiv.trans_apply, eq_of_heq (hθ y), hφ]⟩
    refine key (Φ.κ dt top) hκ (Φ.e dt top x) (Φ.θ dt top x) (fun x' => ?_)
    refine Φ.θ_ω dt hs hE x x' ?_
    have heq : ∀ {α β : Type} (_ : α = β) [Subsingleton β] (a : α) (b : β), HEq a b := by
      intro α β h _ a b
      subst h
      exact heq_of_eq (Subsingleton.elim _ _)
    exact @heq _ _ (congrArg (fun T : TopCat => ↥T) hobj) hEsub x.val x'.val
  -- the orientation generates `H⁰`
  have gen : ∀ z₀ : (ρ.relFModule.obj dt).X (FreeResolution.cochainDegree dt),
      ((ρ.relFModule.obj dt).d (FreeResolution.cochainDegree dt)
        (FreeResolution.cochainDegree dt + 1)).hom z₀ = 0 →
      ∃ (r : R) (b : (ρ.relFModule.obj dt).X (FreeResolution.cochainDegree dt - 1)),
        z₀ = r • lam + ((ρ.relFModule.obj dt).d (FreeResolution.cochainDegree dt - 1)
          (FreeResolution.cochainDegree dt)).hom b := by
    intro z₀ hz₀
    obtain ⟨zl, hzl1, hzl2⟩ := ρ.pair_class dt hs
    rw [hmu, neg_zero, map_zero, zero_add] at hzl1
    refine cone_generates (ρ.bdArrow.app dt) hbd _ lam (ρ.coneIso dt hs) zl hzl1
      (fun m => ?_) z₀ hz₀
    have hsign : ((dt.vdim.negOnePow : ℤˣ) : ℤ) = 1 := by
      rw [hv0, Int.negOnePow_zero, Units.val_one]
    rw [hzl2, hsign, one_smul]
    haveI : Subsingleton (CornerSpace ρ.pullbackDiagram.toFlowCategoryDiagram dt top) :=
      ⟨fun a b => Subtype.ext (hsub.elim _ _)⟩
    haveI : Nonempty (CornerSpace ρ.pullbackDiagram.toFlowCategoryDiagram dt top) := by
      obtain ⟨x⟩ := hne
      exact ⟨⟨x, le_of_eq (htop _)⟩⟩
    exact coeffSections_generated (ρ.pullbackOrientation.O dt top) R
      (ρ.pullbackOrientation.ω dt hs) (ρ.pullbackOrientation.ω_section dt hs) hgenO m
  -- a closed chain at the vertex `∅` with `s_*` equal to the fundamental cycle
  have hpull : ∀ J (y : (ρ.pullbackAtlas.atlas dt top).atlas.charts.space J),
      y ∈ (ρ.pullbackAtlas.atlas dt top).atlas.charts.reg J := by
    intro J y
    obtain ⟨Φ⟩ := ρ.pullback_pinned
    exact ((Φ.h_restriction dt top).2.2.2.2.2.1 J y).mpr
      (all_reg hreg v _ (dt.along ρ.toSemiMap.toHom) hr (Φ.κ dt top) _ _)
  have hsubreg : ∀ J (y : (ρ.subAtlasB.atlas dt top).atlas.charts.space J),
      y ∈ (ρ.subAtlasB.atlas dt top).atlas.charts.reg J := fun J y =>
    ((ρ.subAtlasB_isRestriction dt top).2.2.2.2.2.1 J y).mpr (hpull _ _)
  set B := closedA ρ.augData dt (le_refl top) with hB
  have hcorner : CornerSpace ρ.pullbackDiagram.toFlowCategoryDiagram dt top := by
    exact ⟨Classical.choice hne, le_of_eq (htop _)⟩
  have hbase : ↥(closedStratum (ρ.subAtlasB.atlas dt top).baseStrata
      (⟨top, le_refl top⟩ : {x // x ≤ top})) :=
    ⟨hcorner, le_of_eq (Subtype.ext (hstr.elim _ _))⟩
  set x₀ : B.charts.space ∅ := B.base hbase with hx₀def
  have hx₀ : x₀ ∈ B.charts.reg ∅ := hsubreg ∅ x₀.val
  set V := ρ.topVectorCycle dt hs with hV
  obtain ⟨z, hz, hpz⟩ := exists_virtual_lift B R (ρ.augData.units dt top) x₀ hx₀ V.val V.closed
  have hdim : (ρ.subAtlasB.atlas dt top).baseStrata.dim ⟨top, le_refl top⟩ =
      dt.vdim - (top.codim : ℤ) := by
    rw [ρ.subAtlasB.baseStrata_eq]
    exact ρ.pullbackDiagram.toFlowCategoryDiagram.stratification_dim dt top
  have e1 : (ρ.subAtlasB.atlas dt top).baseStrata.dim ⟨top, le_refl top⟩ + 0 =
      0 - -dt.vdim - (top.codim : ℤ) := by rw [hdim]; ring
  have e2 : (ρ.subAtlasB.atlas dt top).baseStrata.dim ⟨top, le_refl top⟩ + 1 =
      1 - -dt.vdim - (top.codim : ℤ) := by rw [hdim]; ring
  set x : (relV ρ.augData dt (le_refl top)).X (0 - -dt.vdim - (top.codim : ℤ)) :=
    ((relV ρ.augData dt (le_refl top)).XIsoOfEq e1).hom.hom z with hx
  set w : (augRel (ρ.augCoh dt)).X (0 - -dt.vdim) :=
    ((HA.vertexIncl (relDiag (ρ.augCoh dt)) top).f (0 - -dt.vdim)).hom x with hw
  have hdx : ((relV ρ.augData dt (le_refl top)).d (0 - -dt.vdim - (top.codim : ℤ))
      (1 - -dt.vdim - (top.codim : ℤ))).hom x = 0 := by
    have h := xiso_d (relV ρ.augData dt (le_refl top)) e1 e2 z
    refine h.trans ?_
    have hz' : ((relV ρ.augData dt (le_refl top)).d
        ((ρ.subAtlasB.atlas dt top).baseStrata.dim ⟨top, le_refl top⟩ + 0)
        ((ρ.subAtlasB.atlas dt top).baseStrata.dim ⟨top, le_refl top⟩ + 1)).hom z = 0 := hz
    rw [hz', map_zero]
  have hdw : ((augRel (ρ.augCoh dt)).d (0 - -dt.vdim) (1 - -dt.vdim)).hom w = 0 := by
    have h : ((augRel (ρ.augCoh dt)).d (0 - -dt.vdim) (1 - -dt.vdim)).hom w =
        ((HA.vertexIncl (relDiag (ρ.augCoh dt)) top).f (1 - -dt.vdim)).hom
          (((relV ρ.augData dt (le_refl top)).d (0 - -dt.vdim - (top.codim : ℤ))
            (1 - -dt.vdim - (top.codim : ℤ))).hom x) :=
      congrArg (fun m => m.hom x)
        ((HA.vertexIncl (relDiag (ρ.augCoh dt)) top).comm (0 - -dt.vdim) (1 - -dt.vdim))
    rw [h, hdx, map_zero]
  set z0 : (ρ.relFModule.obj dt).X 0 := ((ρ.relIso dt).inv.f 0).hom w with hz0def
  have hz0 : ((ρ.relFModule.obj dt).d 0 1).hom z0 = 0 := by
    have h : ((ρ.relFModule.obj dt).d 0 1).hom z0 =
        ((ρ.relIso dt).inv.f 1).hom
          (((augRel (ρ.augCoh dt)).d (0 - -dt.vdim) (1 - -dt.vdim)).hom w) :=
      comm_apply (ρ.relIso dt).inv 0 1 w
    rw [h, hdw, map_zero]
  have hsz : ((ρ.sStarData.app dt).f 0).hom z0 = ρ.fundamentalCycle dt := by
    have hobsinj : Function.Injective ((ρ.obsIso dt).hom.f 0).hom := by
      intro a b hab
      have e : ∀ u : (ρ.obstruction.obj dt).X 0,
          ((ρ.obsIso dt).inv.f 0).hom (((ρ.obsIso dt).hom.f 0).hom u) = u :=
        fun u => congrArg (fun m => (m.f 0).hom u) (ρ.obsIso dt).hom_inv_id
      rw [← e a, ← e b, hab]
    apply hobsinj
    have h1 : ((ρ.obsIso dt).hom.f 0).hom (((ρ.sStarData.app dt).f 0).hom z0) =
        ((Resolution.sStarB (ρ.augPushCoh dt) (ρ.augCoh dt) (ρ.augObsCoh dt)).f 0).hom
          (((ρ.relIso dt).hom.f 0).hom z0) :=
      congrArg (fun m => (m.f 0).hom z0) (ρ.sStarData_eq dt)
    have h2 : ((ρ.relIso dt).hom.f 0).hom z0 = w :=
      congrArg (fun m => (m.f 0).hom w) (ρ.relIso dt).inv_hom_id
    have h3 : ((Resolution.sStarB (ρ.augPushCoh dt) (ρ.augCoh dt) (ρ.augObsCoh dt)).f 0).hom w =
        ((HA.totalMap (pushHomDiag (ρ.augPushCoh dt) (ρ.augCoh dt) (ρ.augObsCoh dt))).f 0).hom
          (((totalUnshift (-dt.vdim) (relDiag (ρ.augCoh dt))).f 0).hom w) := rfl
    have h4 : ((totalUnshift (-dt.vdim) (relDiag (ρ.augCoh dt))).f 0).hom w =
        ((HA.vertexIncl (shiftDiagram (-dt.vdim) (relDiag (ρ.augCoh dt))) top).f 0).hom x :=
      totalUnshift_vertexIncl (-dt.vdim) (relDiag (ρ.augCoh dt)) top x
    have h5 : ((HA.totalMap (pushHomDiag (ρ.augPushCoh dt) (ρ.augCoh dt) (ρ.augObsCoh dt))).f 0).hom
        (((HA.vertexIncl (shiftDiagram (-dt.vdim) (relDiag (ρ.augCoh dt))) top).f 0).hom x) =
        ((HA.vertexIncl (obsDiag (ρ.augObsCoh dt)) top).f 0).hom
          (((pushApp ρ.augData dt (le_refl top)).f 0).hom x) :=
      congrArg (fun m => (m.f 0).hom x) (vertexIncl_totalMap
        (pushHomDiag (ρ.augPushCoh dt) (ρ.augCoh dt) (ρ.augObsCoh dt)) top)
    have h6 : ((pushApp ρ.augData dt (le_refl top)).f 0).hom x = V.val := by
      have h : ((pushApp ρ.augData dt (le_refl top)).f 0).hom x =
          ((VA.virtualPush B R (ρ.augData.units dt top)).f 0).hom
            (((relV ρ.augData dt (le_refl top)).XIsoOfEq e1.symm).hom.hom x) := rfl
      rw [h, hx, xiso_xiso]
      exact hpz
    rw [h1, h2, h3, h4, h5, h6]
    exact (ρ.fundamentalCycle_eq dt hs).symm
  -- `[E] = r s_*λ`
  have hqis : ∀ i, Function.Bijective
      (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i).hom := by
    intro i
    have : IsIso (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i) :=
      ρ.replacement.qis dt i
    exact ConcreteCategory.bijective_of_isIso
      (HomologicalComplex.homologyMap (ρ.replacement.π.app dt) i)
  unfold twistedCoefficient
  rw [dif_pos hv0]
  exact unit_of_fundamental (ρ.sStarData.app dt) (ρ.replacement.π.app dt)
    (ρ.fundamentalMap.app dt) (FreeResolution.cochainDegree dt) hdeg lam (ρ.lamTilde dt) z0
    (ρ.fundamentalCycle dt) hz0 gen hsz (ρ.fundamentalCycle_closed dt) (ρ.pi_lamTilde dt)
    (lam_closed_diag ρ v hf hreg p q hpq) hqis (fun i => ρ.replacement.surj dt i)
    (ρ.constIso dt) (fun k hk => ρ.const_vanish dt k hk)
    (fun w hw hπ => ρ.fundamental_to_one dt hs w hw hπ)

end Main

end ImplicitAtlas.Full.FA.DiagonalUnit

end

