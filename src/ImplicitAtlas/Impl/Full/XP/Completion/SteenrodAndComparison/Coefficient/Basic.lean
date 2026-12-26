import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Hocolim.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.VectorClass

/-!
# Change of coefficients for virtual cochains and obstruction traces

The comparison map is the base change isomorphism of the relative virtual cochains.  It
commutes with the obstruction pushforward, and base change of the fundamental class of the
obstruction spaces is again a fundamental class, so the two obstruction traces agree.
-/

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
open ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.SA
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient

set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 1000000

section Cochain
variable {R : Type} [CommRing R] (K : CochainComplex (ModuleCat.{0} R) ℤ)

theorem iCycles_inj (n : ℤ) : Function.Injective (K.iCycles n).hom :=
  (ModuleCat.mono_iff_injective (K.iCycles n)).mp inferInstance

theorem exists_cycle (x : K.X 0) (hx : (K.d 0 1).hom x = 0) :
    ∃ z : K.cycles 0, (K.iCycles 0).hom z = x := by
  let g : ModuleCat.of R R ⟶ K.X 0 := ModuleCat.ofHom (LinearMap.toSpanSingleton R (K.X 0) x)
  have hg : g ≫ K.d 0 1 = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun r => ?_)
    change (K.d 0 1).hom (r • x) = 0
    rw [map_smul, hx, smul_zero]
  refine ⟨(K.liftCycles g 1 (by simp) hg).hom (1 : R), ?_⟩
  have h := ConcreteCategory.congr_hom (K.liftCycles_i g 1 (by simp) hg) (1 : R)
  change (K.iCycles 0).hom ((K.liftCycles g 1 (by simp) hg).hom (1 : R)) = (1 : R) • x at h
  rwa [one_smul] at h

theorem class_zero (z : K.cycles 0) (b : K.X (-1))
    (h : (K.d (-1) 0).hom b = (K.iCycles 0).hom z) : (K.homologyπ 0).hom z = 0 := by
  have hz : (K.toCycles (-1) 0).hom b = z := by
    apply iCycles_inj K 0
    rw [← h]
    exact ConcreteCategory.congr_hom (K.toCycles_i (-1) 0) b
  rw [← hz]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (-1) 0) b

theorem exists_bound (z : K.cycles 0) (h : (K.homologyπ 0).hom z = 0) :
    ∃ b : K.X (-1), (K.d (-1) 0).hom b = (K.iCycles 0).hom z := by
  let S := ShortComplex.mk (K.toCycles (-1) 0) (K.homologyπ 0)
    (K.toCycles_comp_homologyπ (-1) 0)
  have hS : S.Exact := ShortComplex.exact_of_g_is_cokernel S
    (K.homologyIsCokernel (-1) 0 (by simp))
  obtain ⟨b, hb⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS z h
  refine ⟨b, ?_⟩
  change (K.toCycles (-1) 0).hom b = z at hb
  rw [← hb]
  exact (ConcreteCategory.congr_hom (K.toCycles_i (-1) 0) b).symm

/-- Cycles of a complex and of its index translation, on the same element. -/
theorem translate_rep (d : ℤ) (z : K.cycles d) :
    ∃ w : (Offset.translate d K).cycles 0,
      HEq (((Offset.translate d K).iCycles 0).hom w) ((K.iCycles d).hom z) ∧
      (translateHomologyIso K d).inv.hom ((K.homologyπ d).hom z) =
        ((Offset.translate d K).homologyπ 0).hom w := by
  have key : ∀ n : ℤ, n = d → ∃ z1 : K.cycles n,
      HEq ((K.iCycles n).hom z1) ((K.iCycles d).hom z) ∧
      ∀ hn : n = d, (eqToHom (congrArg (fun m => K.homology m) hn)).hom
        ((K.homologyπ n).hom z1) = (K.homologyπ d).hom z := by
    rintro n rfl
    exact ⟨z, HEq.rfl, fun _ => rfl⟩
  obtain ⟨z1, h1, h2⟩ := key (d + 0) (add_zero d)
  have e1 : (ComplexShape.up ℤ).prev 0 = -1 := by simp
  have e2 : (ComplexShape.up ℤ).next 0 = 1 := by simp
  have f1 : (ComplexShape.up ℤ).prev (d + 0) = d + -1 := by simp [sub_eq_add_neg]
  have f2 : (ComplexShape.up ℤ).next (d + 0) = d + 1 := by simp
  let c : (K.sc' (d + -1) (d + 0) (d + 1)).cycles :=
    (K.cyclesIsoSc' (d + -1) (d + 0) (d + 1) f1 f2).hom.hom z1
  let w : (Offset.translate d K).cycles 0 :=
    ((Offset.translate d K).cyclesIsoSc' (-1) 0 1 e1 e2).inv.hom c
  have hw : ((Offset.translate d K).iCycles 0).hom w = (K.iCycles (d + 0)).hom z1 := by
    have a := ConcreteCategory.congr_hom
      ((Offset.translate d K).cyclesIsoSc'_inv_iCycles (-1) 0 1 e1 e2) c
    have b := ConcreteCategory.congr_hom
      (K.cyclesIsoSc'_hom_iCycles (d + -1) (d + 0) (d + 1) f1 f2) z1
    exact a.trans b
  refine ⟨w, (heq_of_eq hw).trans h1, ?_⟩
  have hc : ((Offset.translate d K).cyclesIsoSc' (-1) 0 1 e1 e2).hom.hom w = c :=
    ConcreteCategory.congr_hom
      ((Offset.translate d K).cyclesIsoSc' (-1) 0 1 e1 e2).inv_hom_id c
  have p1 : ((Offset.translate d K).homologyIsoSc' (-1) 0 1 e1 e2).hom.hom
      (((Offset.translate d K).homologyπ 0).hom w) =
        (K.sc' (d + -1) (d + 0) (d + 1)).homologyπ.hom c := by
    have a := ConcreteCategory.congr_hom
      ((Offset.translate d K).π_homologyIsoSc'_hom (-1) 0 1 e1 e2) w
    refine a.trans ?_
    exact congrArg (fun y => (K.sc' (d + -1) (d + 0) (d + 1)).homologyπ.hom y) hc
  have p2 : (K.homologyIsoSc' (d + -1) (d + 0) (d + 1) f1 f2).hom.hom
      ((K.homologyπ (d + 0)).hom z1) = (K.sc' (d + -1) (d + 0) (d + 1)).homologyπ.hom c :=
    ConcreteCategory.congr_hom (K.π_homologyIsoSc'_hom (d + -1) (d + 0) (d + 1) f1 f2) z1
  have p3 : (translateHomologyIso K d).hom.hom
      (((Offset.translate d K).homologyπ 0).hom w) = (K.homologyπ d).hom z := by
    change (eqToHom (congrArg (fun m => K.homology m) (add_zero d))).hom
      ((K.homologyIsoSc' (d + -1) (d + 0) (d + 1) f1 f2).inv.hom
        (((Offset.translate d K).homologyIsoSc' (-1) 0 1 e1 e2).hom.hom
          (((Offset.translate d K).homologyπ 0).hom w))) = _
    rw [p1, ← p2]
    have q : (K.homologyIsoSc' (d + -1) (d + 0) (d + 1) f1 f2).inv.hom
        ((K.homologyIsoSc' (d + -1) (d + 0) (d + 1) f1 f2).hom.hom
          ((K.homologyπ (d + 0)).hom z1)) = (K.homologyπ (d + 0)).hom z1 :=
      ConcreteCategory.congr_hom
        (K.homologyIsoSc' (d + -1) (d + 0) (d + 1) f1 f2).hom_inv_id _
    rw [q]
    exact h2 (add_zero d)
  rw [← p3]
  exact ConcreteCategory.congr_hom (translateHomologyIso K d).hom_inv_id _

end Cochain

section Transport
variable {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra R T]

theorem scalarImage_heq {K : HA.ComplexOf R} {K' : HA.ComplexOf T}
    (g : DR.extendComplex T K ⟶ K') {m n : ℤ} (hmn : m = n) (x : K.X m) (y : K.X n)
    (h : HEq x y) : HEq (scalarImage g m x) (scalarImage g n y) := by
  subst hmn
  rw [eq_of_heq h]

theorem scalarImage_d {K : HA.ComplexOf R} {K' : HA.ComplexOf T}
    (g : DR.extendComplex T K ⟶ K') (i j : ℤ) (x : K.X i) :
    (K'.d i j).hom (scalarImage g i x) = scalarImage g j ((K.d i j).hom x) := by
  have a := ConcreteCategory.congr_hom (g.comm i j) (DR.coefficientMap T K i x)
  change (K'.d i j).hom (scalarImage g i x) =
    (g.f j).hom (((DR.extendComplex T K).d i j).hom (DR.coefficientMap T K i x)) at a
  rw [a]
  exact congrArg (g.f j).hom (DR.coefficientMap_d T K i j x)

theorem exists_image {M : HA.ComplexOf R} {M' : HA.ComplexOf T}
    (g : DR.extendComplex T M ⟶ M') (y : M.cycles 0) :
    ∃ y' : M'.cycles 0, (M'.iCycles 0).hom y' = scalarImage g 0 ((M.iCycles 0).hom y) := by
  refine exists_cycle M' _ ?_
  have h : (M.d 0 1).hom ((M.iCycles 0).hom y) = 0 :=
    ConcreteCategory.congr_hom (M.iCycles_d 0 1) y
  rw [scalarImage_d, h]
  exact XPBaseChangeHocolim.scalarImage_zero g 1

/-- Base change of cycles respects homology classes, semilinearly. -/
theorem class_transport {M : HA.ComplexOf R} {M' : HA.ComplexOf T}
    (g : DR.extendComplex T M ⟶ M') (y z : M.cycles 0) (y' z' : M'.cycles 0) (r : R)
    (hy : (M'.iCycles 0).hom y' = scalarImage g 0 ((M.iCycles 0).hom y))
    (hz : (M'.iCycles 0).hom z' = scalarImage g 0 ((M.iCycles 0).hom z))
    (hyz : (M.homologyπ 0).hom y = r • (M.homologyπ 0).hom z) :
    (M'.homologyπ 0).hom y' = algebraMap R T r • (M'.homologyπ 0).hom z' := by
  have hc : (M.homologyπ 0).hom (y - r • z) = 0 := by
    rw [map_sub, map_smul, hyz, sub_self]
  obtain ⟨u, hu⟩ := exists_bound M _ hc
  have hi : (M.iCycles 0).hom y = (M.d (-1) 0).hom u + r • (M.iCycles 0).hom z := by
    rw [hu, map_sub, map_smul, sub_add_cancel]
  have hc' : (M'.homologyπ 0).hom (y' - algebraMap R T r • z') = 0 := by
    refine class_zero M' _ (scalarImage g (-1) u) ?_
    rw [scalarImage_d, map_sub, map_smul, hy, hz, hi, XPBaseChangeHocolim.scalarImage_add,
      XPBaseChangeHocolim.scalarImage_smul, add_sub_cancel_right]
  rw [map_sub, map_smul, sub_eq_zero] at hc'
  exact hc'

theorem transport_degree {K : ChainComplex (ModuleCat.{0} R) ℕ}
    {K' : ChainComplex (ModuleCat.{0} T) ℕ} (e : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ))
    (n : ℕ) (g : DR.extendComplex T (K.extend e) ⟶ K'.extend e) (h0 : e.f n = 0)
    (k : ℤ) (h1 : e.f n = k) (hk : k = 0) (x : K.X n) :
    (K'.extendXIso e h1).hom.hom (scalarImage g k ((K.extendXIso e h1).inv.hom x)) =
      (K'.extendXIso e h0).hom.hom (scalarImage g 0 ((K.extendXIso e h0).inv.hom x)) := by
  subst hk
  rfl

end Transport

section Trace
variable {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] [Fintype ι]
  (L : GA.Labels.{0,0} ι) (I : Finset ι)

/-- Evaluation of a twisted chain is linear in the vector of the orientation line. -/
theorem vectorEval_smul (a : R) (v : GA.ObsLine L I R) (n : ℕ)
    (z : (vectorChains R L I).X n) :
    ((vectorEval R L I (a • v)).f n).hom z = a • ((vectorEval R L I v).f n).hom z := by
  rw [vectorEval_apply, vectorEval_apply, map_smul, TensorProduct.map_smul_right,
    LinearMap.smul_apply, map_smul]

variable (T : Type) [CommRing T] [Algebra R T]

theorem eval_coeff (o : OrientationCoeff L I R T) (v : GA.ObsLine L I R) (n : ℕ)
    (t : (vectorPair R L I).X n ⊗[R] Module.Dual R (GA.ObsLine L I R)) :
    TensorProduct.rid T ((vectorPair T L I).X n)
        (TensorProduct.map LinearMap.id (Module.Dual.eval T (GA.ObsLine L I T) (o.obs v))
          (tensorCoeff R T (relCoeff R T ({0}ᶜ : Set (GA.E L I)) n)
            (relCoeff_smul R T ({0}ᶜ : Set (GA.E L I)) n) o.dual o.dual_smul t)) =
      relCoeff R T ({0}ᶜ : Set (GA.E L I)) n
        (TensorProduct.rid R ((vectorPair R L I).X n)
          (TensorProduct.map LinearMap.id (Module.Dual.eval R (GA.ObsLine L I R) v) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul m φ =>
    rw [tensorCoeff_tmul]
    change (o.dual φ (o.obs v)) • relCoeff R T ({0}ᶜ : Set (GA.E L I)) n m =
      relCoeff R T ({0}ᶜ : Set (GA.E L I)) n ((φ v) • m)
    rw [o.dual_obs, relCoeff_smul]
  | add a b ha hb => simp only [map_add, ha, hb]

/-- The base change of a fundamental cycle of the obstruction space is fundamental. -/
theorem fundamental_transport (o : OrientationCoeff L I R T)
    (c0 : (vectorChains R L I).cycles (GA.dimE L I))
    (c1 : (vectorChains T L I).cycles (GA.dimE L I))
    (hc : IsTwistedCoeff ({0}ᶜ : Set (GA.E L I)) o (vectorAction R L I) (vectorAction T L I)
      (GA.dimE L I) (((vectorChains R L I).iCycles (GA.dimE L I)).hom c0)
      (((vectorChains T L I).iCycles (GA.dimE L I)).hom c1))
    (hx : IsVectorFundamental R L I
      (((vectorChains R L I).homologyπ (GA.dimE L I)).hom c0)) :
    IsVectorFundamental T L I (((vectorChains T L I).homologyπ (GA.dimE L I)).hom c1) := by
  have mapπ : ∀ (S : Type) [CommRing S] (w : GA.ObsLine L I S)
      (c : (vectorChains S L I).cycles (GA.dimE L I)),
      (HomologicalComplex.homologyMap (vectorEval S L I w) (GA.dimE L I)).hom
          (((vectorChains S L I).homologyπ (GA.dimE L I)).hom c) =
        ((vectorPair S L I).homologyπ (GA.dimE L I)).hom
          ((HomologicalComplex.cyclesMap (vectorEval S L I w) (GA.dimE L I)).hom c) := by
    intro S _ w c
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (vectorEval S L I w) (GA.dimE L I)) c
  have mapi : ∀ (S : Type) [CommRing S] (w : GA.ObsLine L I S)
      (c : (vectorChains S L I).cycles (GA.dimE L I)),
      ((vectorPair S L I).iCycles (GA.dimE L I)).hom
          ((HomologicalComplex.cyclesMap (vectorEval S L I w) (GA.dimE L I)).hom c) =
        ((vectorEval S L I w).f (GA.dimE L I)).hom
          (((vectorChains S L I).iCycles (GA.dimE L I)).hom c) := by
    intro S _ w c
    exact ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (vectorEval S L I w) (GA.dimE L I)) c
  have step : ∀ v : GA.ObsLine L I R,
      (HomologicalComplex.homologyMap (vectorEval T L I (o.obs v)) (GA.dimE L I)).hom
          (((vectorChains T L I).homologyπ (GA.dimE L I)).hom c1) = o.obs v := by
    intro v
    let a := (HomologicalComplex.cyclesMap (vectorEval R L I v) (GA.dimE L I)).hom c0
    let a' := (HomologicalComplex.cyclesMap (vectorEval T L I (o.obs v)) (GA.dimE L I)).hom c1
    have h : ((vectorPair T L I).iCycles (GA.dimE L I)).hom a' =
        relCoeff R T ({0}ᶜ : Set (GA.E L I)) (GA.dimE L I)
          (((vectorPair R L I).iCycles (GA.dimE L I)).hom a) := by
      rw [mapi T, mapi R, vectorEval_apply, vectorEval_apply, hc]
      exact eval_coeff L I T o v _ _
    have k := o.obs_class a a' h
    have k0 : ((vectorPair R L I).homologyπ (GA.dimE L I)).hom a = v := by
      have := hx v
      rw [mapπ R] at this
      exact this
    rw [mapπ T]
    exact k.symm.trans (congrArg o.obs k0)
  intro v'
  obtain ⟨e⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank R L I
  obtain ⟨e'⟩ := ImplicitAtlas.Full.GA.Impl.LineRank.obs_rank T L I
  have h1 : o.dual e.symm.toLinearMap (o.obs (e 1)) = 1 := by
    rw [o.dual_obs]
    change algebraMap R T (e.symm (e 1)) = 1
    rw [e.symm_apply_apply, map_one]
  have hbase : ∀ w : GA.ObsLine L I T, e'.symm w • e' 1 = w := by
    intro w
    rw [← map_smul, smul_eq_mul, mul_one, e'.apply_symm_apply]
  have h2 : e'.symm (o.obs (e 1)) * o.dual e.symm.toLinearMap (e' 1) = 1 := by
    have h3 := congrArg (o.dual e.symm.toLinearMap) (hbase (o.obs (e 1)))
    rw [map_smul, smul_eq_mul, h1] at h3
    exact h3
  have hv' : (e'.symm v' * o.dual e.symm.toLinearMap (e' 1)) • o.obs (e 1) = v' := by
    conv_rhs => rw [← hbase v']
    conv_lhs => rw [← hbase (o.obs (e 1))]
    rw [smul_smul, mul_assoc, mul_comm (o.dual e.symm.toLinearMap (e' 1)), h2, mul_one]
  set t := e'.symm v' * o.dual e.symm.toLinearMap (e' 1)
  have hlin : (HomologicalComplex.homologyMap (vectorEval T L I (t • o.obs (e 1)))
        (GA.dimE L I)).hom (((vectorChains T L I).homologyπ (GA.dimE L I)).hom c1) =
      t • (HomologicalComplex.homologyMap (vectorEval T L I (o.obs (e 1)))
        (GA.dimE L I)).hom (((vectorChains T L I).homologyπ (GA.dimE L I)).hom c1) := by
    rw [mapπ T, mapπ T]
    have hcyc : (HomologicalComplex.cyclesMap (vectorEval T L I (t • o.obs (e 1)))
          (GA.dimE L I)).hom c1 =
        t • (HomologicalComplex.cyclesMap (vectorEval T L I (o.obs (e 1)))
          (GA.dimE L I)).hom c1 := by
      apply (ModuleCat.mono_iff_injective ((vectorPair T L I).iCycles (GA.dimE L I))).mp
        inferInstance
      rw [map_smul, mapi T, mapi T]
      exact vectorEval_smul L I t (o.obs (e 1)) _ _
    rw [hcyc, map_smul]
  have final : (HomologicalComplex.homologyMap (vectorEval T L I (t • o.obs (e 1)))
        (GA.dimE L I)).hom (((vectorChains T L I).homologyπ (GA.dimE L I)).hom c1) =
      t • o.obs (e 1) :=
    hlin.trans (congrArg (fun y => t • y) (step (e 1)))
  rw [hv'] at final
  exact final

end Trace

/-- Base change identifies the obstruction traces. -/
theorem trace_transport {R : Type} [CommRing R] {T : Type} [CommRing T] [Algebra R T]
    {ι : Type} [DecidableEq ι] [Fintype ι] (L : GA.Labels.{0,0} ι) (hu : GA.UnitsAt L R)
    (o : OrientationCoeff L Finset.univ R T)
    (g : DR.extendComplex T (vectorMinus R L Finset.univ) ⟶ vectorMinus T L Finset.univ)
    (hg : ∀ (n : ℕ) (z : (vectorChains R L Finset.univ).X n),
      IsTwistedCoeff ({0}ᶜ : Set (GA.E L Finset.univ)) o (vectorAction R L Finset.univ)
        (vectorAction T L Finset.univ) n z
        ((vectorMinusIso T L Finset.univ n).hom
          (scalarImage g _ ((vectorMinusIso R L Finset.univ n).inv z))))
    {τ : (vectorMinus R L Finset.univ).homology 0 →ₗ[R] R}
    {τ' : (vectorMinus T L Finset.univ).homology 0 →ₗ[T] T}
    (hτ : IsObstructionTrace R L τ) (hτ' : IsObstructionTrace T L τ')
    (y : (vectorMinus R L Finset.univ).cycles 0) (y' : (vectorMinus T L Finset.univ).cycles 0)
    (hy : ((vectorMinus T L Finset.univ).iCycles 0).hom y' =
      scalarImage g 0 (((vectorMinus R L Finset.univ).iCycles 0).hom y)) :
    τ' (((vectorMinus T L Finset.univ).homologyπ 0).hom y') =
      algebraMap R T (τ (((vectorMinus R L Finset.univ).homologyπ 0).hom y)) := by
  have hv := (ImplicitAtlas.Impl.Full.XP.Completion.UniversalFunctional.vectorClass
    R ι L Finset.univ) hu
  obtain ⟨x0, hx0, -⟩ := hv.1
  obtain ⟨c0, hc0⟩ : ∃ c0 : (vectorChains R L Finset.univ).cycles (GA.dimE L Finset.univ),
      ((vectorChains R L Finset.univ).homologyπ (GA.dimE L Finset.univ)).hom c0 = x0 :=
    (ModuleCat.epi_iff_surjective
      ((vectorChains R L Finset.univ).homologyπ (GA.dimE L Finset.univ))).mp inferInstance x0
  have h0 := vector_top_index L
  let y0 : (vectorMinus R L Finset.univ).cycles 0 :=
    ((vectorChains R L Finset.univ).extendCyclesIso
      (chainIndex (GA.dimE L Finset.univ : ℤ)) h0).inv.hom c0
  have hy0top : vectorTop R L x0 = ((vectorMinus R L Finset.univ).homologyπ 0).hom y0 := by
    rw [← hc0]
    exact ConcreteCategory.congr_hom
      ((vectorChains R L Finset.univ).homologyπ_extendHomologyIso_inv
        (chainIndex (GA.dimE L Finset.univ : ℤ)) h0) c0
  have hy0i : ((vectorMinus R L Finset.univ).iCycles 0).hom y0 =
      ((vectorChains R L Finset.univ).extendXIso
        (chainIndex (GA.dimE L Finset.univ : ℤ)) h0).inv.hom
        (((vectorChains R L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom c0) :=
    ConcreteCategory.congr_hom
      ((vectorChains R L Finset.univ).extendCyclesIso_inv_iCycles
        (chainIndex (GA.dimE L Finset.univ : ℤ)) h0) c0
  obtain ⟨y0', hy0'⟩ := exists_image g y0
  let c1 : (vectorChains T L Finset.univ).cycles (GA.dimE L Finset.univ) :=
    ((vectorChains T L Finset.univ).extendCyclesIso
      (chainIndex (GA.dimE L Finset.univ : ℤ)) h0).hom.hom y0'
  have hc1i : ((vectorChains T L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom c1 =
      ((vectorChains T L Finset.univ).extendXIso
        (chainIndex (GA.dimE L Finset.univ : ℤ)) h0).hom.hom
        (((vectorMinus T L Finset.univ).iCycles 0).hom y0') :=
    ConcreteCategory.congr_hom
      ((vectorChains T L Finset.univ).extendCyclesIso_hom_iCycles
        (chainIndex (GA.dimE L Finset.univ : ℤ)) h0) y0'
  have htw : IsTwistedCoeff ({0}ᶜ : Set (GA.E L Finset.univ)) o (vectorAction R L Finset.univ)
      (vectorAction T L Finset.univ) (GA.dimE L Finset.univ)
      (((vectorChains R L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom c0)
      (((vectorChains T L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom c1) := by
    have h := hg (GA.dimE L Finset.univ)
      (((vectorChains R L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom c0)
    have key : (vectorMinusIso T L Finset.univ (GA.dimE L Finset.univ)).hom.hom
          (scalarImage g _
            ((vectorMinusIso R L Finset.univ (GA.dimE L Finset.univ)).inv.hom
              (((vectorChains R L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom c0))) =
        ((vectorChains T L Finset.univ).iCycles (GA.dimE L Finset.univ)).hom c1 := by
      rw [hc1i, hy0', hy0i]
      exact transport_degree (chainIndex (GA.dimE L Finset.univ : ℤ)) (GA.dimE L Finset.univ)
        g h0 ((GA.dimE L Finset.univ : ℤ) - (GA.dimE L Finset.univ : ℤ)) rfl (sub_self _) _
    rw [← key]
    exact h
  have hfund : IsVectorFundamental T L Finset.univ
      (((vectorChains T L Finset.univ).homologyπ (GA.dimE L Finset.univ)).hom c1) := by
    refine fundamental_transport L Finset.univ T o c0 c1 htw ?_
    rw [hc0]
    exact hx0
  have hy0top' : vectorTop T L
        (((vectorChains T L Finset.univ).homologyπ (GA.dimE L Finset.univ)).hom c1) =
      ((vectorMinus T L Finset.univ).homologyπ 0).hom y0' := by
    have a := ConcreteCategory.congr_hom
      ((vectorChains T L Finset.univ).homologyπ_extendHomologyIso_inv
        (chainIndex (GA.dimE L Finset.univ : ℤ)) h0) c1
    refine a.trans (congrArg ((vectorMinus T L Finset.univ).homologyπ 0).hom ?_)
    exact ConcreteCategory.congr_hom
      ((vectorChains T L Finset.univ).extendCyclesIso
        (chainIndex (GA.dimE L Finset.univ : ℤ)) h0).hom_inv_id y0'
  have hsur : Function.Surjective (vectorTop R L) :=
    (((vectorChains R L Finset.univ).extendHomologyIso
      (chainIndex (GA.dimE L Finset.univ : ℤ)) h0).symm.toLinearEquiv).surjective
  obtain ⟨x, hx⟩ := hsur (((vectorMinus R L Finset.univ).homologyπ 0).hom y)
  obtain ⟨r, hr⟩ := (hv.2.1 x0 hx0).2 x
  have hyr : ((vectorMinus R L Finset.univ).homologyπ 0).hom y =
      r • ((vectorMinus R L Finset.univ).homologyπ 0).hom y0 := by
    rw [← hx, ← hr, map_smul, hy0top]
  have hyr' := class_transport g y y0 y' y0' r hy hy0' hyr
  have one : τ (((vectorMinus R L Finset.univ).homologyπ 0).hom y0) = 1 := by
    rw [← hy0top]
    exact hτ x0 hx0
  have one' : τ' (((vectorMinus T L Finset.univ).homologyπ 0).hom y0') = 1 := by
    rw [← hy0top']
    exact hτ' _ hfund
  rw [hyr', hyr, map_smul, map_smul, one, one']
  simp only [smul_eq_mul, mul_one]

theorem proved : ∀ (R : Type) [CommRing R] {X : Type} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
    (h : GA.UnitsAt A.lab R) (R' : Type) [CommRing R'] [Algebra R R'],
    CoefficientChangeStatement A R h R' := by
  intro R _ X _ _ _ ι _ _ d A h R' _ _ h' τ τ' hτ hτ'
  obtain ⟨p⟩ := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Partial.proved
    A R h R'
  obtain ⟨b, -⟩ := ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Total.BaseChange.Hocolim.proved
    A R h R' p
  refine ⟨(b.virtRel (fullSupport X)).hom, ?_, ?_⟩
  · intro q
    exact ((HomologicalComplex.homologyFunctor (ModuleCat.{0} R') (ComplexShape.up ℤ) q).mapIso
      (b.virtRel (fullSupport X))).toLinearEquiv.bijective
  · intro z z' hz
    obtain ⟨w, hw, hπ⟩ := translate_rep ((virtualRel A R h).obj (fullSupport X)) d z
    obtain ⟨w', hw', hπ'⟩ := translate_rep ((virtualRel A R' h').obj (fullSupport X)) d z'
    let y := (HomologicalComplex.cyclesMap (ImplicitAtlas.Full.VA.virtualPush A R h) 0).hom w
    let y' := (HomologicalComplex.cyclesMap (ImplicitAtlas.Full.VA.virtualPush A R' h') 0).hom w'
    have hcls : virtualPushClass A R h
          ((((virtualRel A R h).obj (fullSupport X)).homologyπ d).hom z) =
        ((vectorMinus R A.lab Finset.univ).homologyπ 0).hom y := by
      change (HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush A R h) 0).hom
        ((translateHomologyIso _ d).inv.hom _) = _
      rw [hπ]
      exact ConcreteCategory.congr_hom
        (HomologicalComplex.homologyπ_naturality (ImplicitAtlas.Full.VA.virtualPush A R h) 0) w
    have hcls' : virtualPushClass A R' h'
          ((((virtualRel A R' h').obj (fullSupport X)).homologyπ d).hom z') =
        ((vectorMinus R' A.lab Finset.univ).homologyπ 0).hom y' := by
      change (HomologicalComplex.homologyMap (ImplicitAtlas.Full.VA.virtualPush A R' h') 0).hom
        ((translateHomologyIso _ d).inv.hom _) = _
      rw [hπ']
      exact ConcreteCategory.congr_hom
        (HomologicalComplex.homologyπ_naturality (ImplicitAtlas.Full.VA.virtualPush A R' h') 0) w'
    have hy : ((vectorMinus R A.lab Finset.univ).iCycles 0).hom y =
        ((ImplicitAtlas.Full.VA.virtualPush A R h).f 0).hom
          (((Offset.translate d ((virtualRel A R h).obj (fullSupport X))).iCycles 0).hom w) :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (ImplicitAtlas.Full.VA.virtualPush A R h) 0) w
    have hy' : ((vectorMinus R' A.lab Finset.univ).iCycles 0).hom y' =
        ((ImplicitAtlas.Full.VA.virtualPush A R' h').f 0).hom
          (((Offset.translate d ((virtualRel A R' h').obj (fullSupport X))).iCycles 0).hom w') :=
      ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (ImplicitAtlas.Full.VA.virtualPush A R' h') 0) w'
    have hww : ((Offset.translate d ((virtualRel A R' h').obj (fullSupport X))).iCycles 0).hom w' =
        scalarImage (b.virtRel (fullSupport X)).hom (d + 0)
          (((Offset.translate d ((virtualRel A R h).obj (fullSupport X))).iCycles 0).hom w) := by
      have h2 : (((virtualRel A R' h').obj (fullSupport X)).iCycles d).hom z' =
          scalarImage (b.virtRel (fullSupport X)).hom d
            ((((virtualRel A R h).obj (fullSupport X)).iCycles d).hom z) := hz
      exact eq_of_heq (hw'.trans ((heq_of_eq h2).trans
        (scalarImage_heq (b.virtRel (fullSupport X)).hom (add_zero d).symm _ _ hw.symm)))
    have htr : ((vectorMinus R' A.lab Finset.univ).iCycles 0).hom y' =
        scalarImage (b.obsIso Finset.univ).hom 0
          (((vectorMinus R A.lab Finset.univ).iCycles 0).hom y) := by
      rw [hy, hy', hww]
      exact (b.virtual_push 0 _).symm
    rw [hcls, hcls']
    exact trace_transport A.lab h (b.orient Finset.univ) (b.obsIso Finset.univ).hom
      (b.obsIso_formula Finset.univ) hτ hτ' y y' htr

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.Coefficient
end
