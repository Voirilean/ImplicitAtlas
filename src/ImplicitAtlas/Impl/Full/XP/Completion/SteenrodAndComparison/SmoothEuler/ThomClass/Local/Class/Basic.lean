import ImplicitAtlas.Specs.Full.SA.ThomLocal
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Det
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class.Chi

/-!
# Pardon, Definition 5.3.2: the local computation of the Thom class

Restriction along a chart is injective, and the pullback of the tautological class along one
trivialization gives the tautological class along every other one.  The second statement is
proved by one cocycle on the union of two covers: the value is the stable count `chiZ` of a
perturbed origin in the simplex of the points attached to the members.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology
noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

/-! ## Classes of pair covers -/

section Classes
variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {F : HA.OpenModule R X} {G : HA.OpenModule R Y} {p : ℕ}

theorem relClass_congr {A : Opens X} (V : PairCover X A) (c c' : HA.CechCochains F V.cover p)
    (h : c = c') (hc : c ∈ relCocycles F V p) (hc' : c' ∈ relCocycles F V p) :
    relClass F A p V c hc = relClass F A p V c' hc' := by
  subst h
  rfl

theorem relClass_pull_id {A : Opens X} (V W : PairCover X A)
    (m : PairCoverMap (ContinuousMap.id X) V W) (c : HA.CechCochains F V.cover p)
    (hc : c ∈ relCocycles F V p) :
    relClass F A p W (m.pull (idCoeff F) p c) (m.pull_cocycles (idCoeff F) p c hc) =
      relClass F A p V c hc := by
  refine (Submodule.Quotient.eq _).2 ?_
  change relIn F A p W (m.pull (idCoeff F) p c) - relIn F A p V c ∈ relB F A p
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨V, W, m, c, hc, rfl⟩)

theorem relPull_relClass (f : C(X, Y)) {A : Opens X} {A' : Opens Y} (hf : ∀ x ∈ A, f x ∈ A')
    (φ : G.Hom (HA.directOpen f F)) (V : PairCover Y A') (c : HA.CechCochains G V.cover p)
    (hc : c ∈ relCocycles G V p) :
    relPull f hf φ p (relClass G A' p V c hc) =
      relClass F A p (PairCover.comap f hf V) ((PairCover.comapMap f hf V).pull φ p c)
        ((PairCover.comapMap f hf V).pull_cocycles φ p c hc) := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact relPullAmbient_in f hf φ p V c

theorem relCechH_induction {A : Opens X} {P : RelCechH F A p → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hc : ∀ (V : PairCover X A) (c : HA.CechCochains F V.cover p) (h : c ∈ relCocycles F V p),
      P (relClass F A p V c h)) (x : RelCechH F A p) : P x := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have key : ∃ h : z ∈ relZ F A p, P (Submodule.Quotient.mk ⟨z, h⟩) := by
    refine Submodule.iSup_induction
      (fun V => Submodule.map (relIn F A p V) (relCocycles F V p))
      (C := fun z => ∃ h : z ∈ relZ F A p, P (Submodule.Quotient.mk ⟨z, h⟩)) hz ?_ ?_ ?_
    · rintro V _ ⟨c, hcc, rfl⟩
      exact ⟨Submodule.mem_iSup_of_mem V ⟨c, hcc, rfl⟩, hc V c hcc⟩
    · exact ⟨zero_mem _, h0⟩
    · rintro x y ⟨hx, px⟩ ⟨hy, py⟩
      exact ⟨add_mem hx hy, hadd _ _ px py⟩
  exact key.2

/-- Pullback along a map of pairs which has an inverse on coefficients. -/
theorem relPull_leftInverse (k : C(X, Y)) (h : C(Y, X)) {A : Opens X} {A' : Opens Y}
    (hk : ∀ x ∈ A, k x ∈ A') (hh : ∀ y ∈ A', h y ∈ A) (hkh : ∀ y, k (h y) = y)
    (φ : G.Hom (HA.directOpen k F)) (ψ : F.Hom (HA.directOpen h G))
    (hψφ : ∀ (O : Opens Y) (s : G.obj O),
      (G.res O (preOpen h (preOpen k O)) (fun y hy => by
        change y ∈ O
        rw [← hkh y]
        exact hy)).hom s = (ψ.app (op (preOpen k O))).hom ((φ.app (op O)).hom s))
    (x : RelCechH G A' p) : relPull h hh ψ p (relPull k hk φ p x) = x := by
  refine relCechH_induction (P := fun x => relPull h hh ψ p (relPull k hk φ p x) = x)
    ?_ ?_ (fun V c hc => ?_) x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  dsimp only
  rw [relPull_relClass, relPull_relClass]
  let m1 := PairCover.comapMap k hk V
  let m2 := PairCover.comapMap h hh (PairCover.comap k hk V)
  let m : PairCoverMap (ContinuousMap.id Y) V (PairCover.comap h hh (PairCover.comap k hk V)) :=
    { toFun := fun b => m1.toFun (m2.toFun b)
      le := fun b y hy => by
        change y ∈ V.cover.set (m1.toFun (m2.toFun b))
        rw [← hkh y]
        exact m1.le _ (m2.le b hy)
      maps_sub := fun b hb => m1.maps_sub _ (m2.maps_sub b hb) }
  have e : m.pull (idCoeff G) p c = m2.pull ψ p (m1.pull φ p c) := by
    funext t
    change (G.res _ _ _).hom (c (fun i => m1.toFun (m2.toFun (t i)))) =
      (G.res _ _ _).hom ((ψ.app _).hom ((F.res _ _ _).hom
        ((φ.app _).hom (c (fun i => m1.toFun (m2.toFun (t i)))))))
    rw [coeff_res h ψ]
    exact Eq.symm ((congrArg (G.res _ _ _).hom
      ((congrArg (G.res _ _ _).hom (hψφ _ _).symm).trans (G.res_res_apply _ _ _))).trans
      (G.res_res_apply _ _ _))
  rw [← relClass_congr _ _ _ e (m.pull_cocycles (idCoeff G) p c hc)]
  exact relClass_pull_id V _ m c hc

end Classes

/-! ## The chart and its inverse -/

section Geometry
variable (R : Type) [CommRing R] (r : ℕ)
variable {B : Type} [TopologicalSpace B] {E : B → Type} [∀ b, AddCommGroup (E b)]
  [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

/-- The determinant of the coordinate change. -/
def changeDet (e e' : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] (b : B) : ℝ :=
  LinearMap.det ((e.coordChangeL ℝ e' b : VFC.Rn r →L[ℝ] VFC.Rn r) :
    VFC.Rn r →ₗ[ℝ] VFC.Rn r)

theorem changeDet_ne_zero
    (e e' : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] (b : B) :
    changeDet r e e' b ≠ 0 :=
  (LinearEquiv.isUnit_det' (e.coordChangeL ℝ e' b).toLinearEquiv).ne_zero

theorem transport_transport
    (e e' : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] [MemTrivializationAtlas e'] (b : B) (h : b ∈ e.baseSet)
    (h' : b ∈ e'.baseSet) (v : modelOrientation R r) :
    (fibreTransport R r e' b h').hom
        ((orientationMap R r (e.continuousLinearEquivAt ℝ b h).symm).hom v) =
      sgn R (changeDet r e e' b) • v := by
  have c := ConcreteCategory.congr_hom (orientationMap_trans R r
    (e.continuousLinearEquivAt ℝ b h).symm (e'.continuousLinearEquivAt ℝ b h')) v
  refine c.trans ((orientationMap_det R r _ v).trans ?_)
  refine congrArg (fun a : ℝ => sgn R a • v) (congrArg LinearMap.det (LinearMap.ext fun w => ?_))
  exact (Trivialization.coordChangeL_apply e e' ⟨h, h'⟩ w).symm

variable (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
  [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet)

/-- The inverse of the chart. -/
def chartOut : C(↥(bundleOpen r (E := E) U), ↥U × VFC.Rn r) :=
  ⟨fun x => (⟨x.1.proj, x.2⟩, (e x.1).2), by
    refine Continuous.prod_mk ?_ ?_
    · exact ((bundleProj r (E := E)).continuous.comp continuous_subtype_val).subtype_mk _
    · exact continuous_snd.comp (e.continuousOn.comp_continuous continuous_subtype_val
        fun x => e.mem_source.2 (hU x.2))⟩

theorem chartIn_chartOut (x : ↥(bundleOpen r (E := E) U)) :
    chartIn r e U hU (chartOut r e U hU x) = x := by
  refine Subtype.ext ?_
  exact congrArg (TotalSpace.mk x.1.proj)
    (e.symm_apply_apply_mk (show x.1.proj ∈ e.baseSet from hU x.2) x.1.2)

theorem chartOut_chartIn (y : ↥U × VFC.Rn r) :
    chartOut r e U hU (chartIn r e U hU y) = y := by
  refine Prod.ext (Subtype.ext rfl) ?_
  change (e ⟨y.1.1, e.symm y.1.1 y.2⟩).2 = y.2
  rw [e.apply_mk_symm (hU y.1.2)]

theorem chartOut_maps : ∀ x ∈ preOpen (opensVal (bundleOpen r (E := E) U)) (zeroComplement r),
    chartOut r e U hU x ∈ chartPunctured r U := by
  intro x hx h
  have hb : x.1.proj ∈ e.baseSet := hU x.2
  exact hx ((e.continuousLinearEquivAt ℝ x.1.proj hb).map_eq_zero_iff.1 h)

/-- The coefficient map along the inverse chart. -/
def coeffOut : (locallyConstantOpen (↥U × VFC.Rn r) (modelOrientation R r)).Hom
    (HA.directOpen (chartOut r e U hU) (orientationAlong R r (E := E)
      ((bundleProj r (E := E)).comp (opensVal (bundleOpen r (E := E) U))))) where
  app V := ModuleCat.ofHom
    { toFun := fun f => ⟨fun x =>
        (orientationMap R r (e.continuousLinearEquivAt ℝ x.1.1.proj (hU x.1.2)).symm).hom
          (f.1 ⟨chartOut r e U hU x.1, x.2⟩), by
        intro e' _ x₀ hx₀
        change x₀.1.1.proj ∈ e'.baseSet at hx₀
        refine ⟨sgn R (changeDet r e e' x₀.1.1.proj) •
          f.1 ⟨chartOut r e U hU x₀.1, x₀.2⟩, ?_⟩
        have hβ : Continuous fun x : (preOpen (chartOut r e U hU) V.unop) => x.1.1.proj :=
          (bundleProj r (E := E)).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)
        have hopen : e.baseSet ∩ e'.baseSet ∈ 𝓝 x₀.1.1.proj :=
          (e.open_baseSet.inter e'.open_baseSet).mem_nhds ⟨hU x₀.1.2, hx₀⟩
        have hd : ContinuousAt (changeDet r e e') x₀.1.1.proj :=
          ContinuousLinearMap.continuous_det.continuousAt.comp
            ((continuousOn_coordChange ℝ e e').continuousAt hopen)
        have hsg : ∀ᶠ b in 𝓝 x₀.1.1.proj,
            sgn R (changeDet r e e' b) = sgn R (changeDet r e e' x₀.1.1.proj) := by
          rcases lt_or_gt_of_ne (changeDet_ne_zero r e e' x₀.1.1.proj) with h | h
          · filter_upwards [hd.eventually (gt_mem_nhds h)] with b hb
            unfold sgn
            rw [if_neg (not_lt.2 hb.le), if_neg (not_lt.2 h.le)]
          · filter_upwards [hd.eventually (lt_mem_nhds h)] with b hb
            unfold sgn
            rw [if_pos hb, if_pos h]
        have h1 : ∀ᶠ x : (preOpen (chartOut r e U hU) V.unop) in 𝓝 x₀,
            sgn R (changeDet r e e' x.1.1.proj) = sgn R (changeDet r e e' x₀.1.1.proj) :=
          (hβ.continuousAt (x := x₀)).eventually hsg
        have h2 : ∀ᶠ x in 𝓝 x₀, f.1 ⟨chartOut r e U hU x.1, x.2⟩ =
            f.1 ⟨chartOut r e U hU x₀.1, x₀.2⟩ := by
          have hc : Continuous fun x : (preOpen (chartOut r e U hU) V.unop) =>
              (⟨chartOut r e U hU x.1, x.2⟩ : V.unop) :=
            ((chartOut r e U hU).continuous.comp continuous_subtype_val).subtype_mk _
          exact hc.continuousAt.eventually
            (IsLocallyConstant.iff_eventually_eq _ |>.1 f.2 ⟨chartOut r e U hU x₀.1, x₀.2⟩)
        filter_upwards [h1, h2] with x a b h
        refine (transport_transport R r e e' x.1.1.proj (hU x.1.2) h _).trans ?_
        rw [a, b]⟩
      map_add' := fun f f' => by
        apply Subtype.ext
        funext x
        exact map_add (orientationMap R r
          (e.continuousLinearEquivAt ℝ x.1.1.proj (hU x.1.2)).symm).hom _ _
      map_smul' := fun a f => by
        apply Subtype.ext
        funext x
        exact map_smul (orientationMap R r
          (e.continuousLinearEquivAt ℝ x.1.1.proj (hU x.1.2)).symm).hom a _ }
  naturality _ _ _ := rfl

/-- Restriction of a class back from the chart. -/
def chartPush : RelCechH (locallyConstantOpen (↥U × VFC.Rn r) (modelOrientation R r))
      (chartPunctured r U) r →ₗ[R]
    OrientedH R r (E := E) (bundleProj r) (zeroComplement r) r (bundleOpen r (E := E) U) :=
  relPull (chartOut r e U hU)
    (A := preOpen (opensVal (bundleOpen r (E := E) U)) (zeroComplement r))
    (A' := chartPunctured r U) (chartOut_maps r e U hU) (coeffOut R r e U hU) r

theorem chartPush_chartPull
    (x : OrientedH R r (E := E) (bundleProj r) (zeroComplement r) r (bundleOpen r (E := E) U)) :
    chartPush R r e U hU (chartPull R r (E := E) e U hU x) = x := by
  refine relPull_leftInverse (chartIn r e U hU) (chartOut r e U hU) _ (chartOut_maps r e U hU)
    (chartIn_chartOut r e U hU) _ (coeffOut R r e U hU) (fun O s => ?_) x
  apply Subtype.ext
  funext x
  have key : ∀ (w : E x.1.1.proj) (_ : w = x.1.1.2)
      (hm : (⟨⟨x.1.1.proj, w⟩, x.1.2⟩ : ↥(bundleOpen r (E := E) U)) ∈ O)
      (hm' : x.1 ∈ O), s.1 ⟨⟨⟨x.1.1.proj, w⟩, x.1.2⟩, hm⟩ = s.1 ⟨x.1, hm'⟩ := by
    intro w hw hm hm'
    subst hw
    rfl
  have hw : e.symm x.1.1.proj (e x.1.1).2 = x.1.1.2 := e.symm_apply_apply_mk (hU x.1.2) x.1.1.2
  have hm' : x.1 ∈ O := by
    have h : chartIn r e U hU (chartOut r e U hU x.1) ∈ O := x.2
    rwa [chartIn_chartOut] at h
  change s.1 ⟨x.1, hm'⟩ = (orientationMap R r
      (e.continuousLinearEquivAt ℝ x.1.1.proj (hU x.1.2)).symm).hom
    ((orientationMap R r (e.continuousLinearEquivAt ℝ x.1.1.proj (hU x.1.2))).hom
      (s.1 ⟨⟨⟨x.1.1.proj, e.symm x.1.1.proj (e x.1.1).2⟩, x.1.2⟩, x.2⟩))
  rw [key _ hw x.2 hm']
  exact (orientationMap_cancel R r _ _).symm

theorem chartPull_chartPush
    (x : RelCechH (locallyConstantOpen (↥U × VFC.Rn r) (modelOrientation R r))
      (chartPunctured r U) r) :
    chartPull R r (E := E) e U hU (chartPush R r e U hU x) = x := by
  refine relPull_leftInverse (chartOut r e U hU) (chartIn r e U hU) (chartOut_maps r e U hU) _
    (chartOut_chartIn r e U hU) (coeffOut R r e U hU) _ (fun O f => ?_) x
  apply Subtype.ext
  funext y
  have hm : y.1 ∈ O := by
    have h : chartOut r e U hU (chartIn r e U hU y.1) ∈ O := y.2
    rwa [chartOut_chartIn] at h
  change f.1 ⟨y.1, hm⟩ = (orientationMap R r
      (e.continuousLinearEquivAt ℝ y.1.1.1 (hU y.1.1.2))).hom
    ((orientationMap R r (e.continuousLinearEquivAt ℝ y.1.1.1 (hU y.1.1.2)).symm).hom
      (f.1 ⟨chartOut r e U hU (chartIn r e U hU y.1), y.2⟩))
  rw [orientationMap_cancel']
  exact congrArg f.1 (Subtype.ext (chartOut_chartIn r e U hU y.1).symm)

end Geometry

/-! ## The transposed coordinate change -/

/-- The matrix of the transpose of an endomorphism. -/
def transposeMat (r : ℕ) (C : VFC.Rn r →L[ℝ] VFC.Rn r) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => C (EuclideanSpace.single i 1) j

theorem pairing_transposeMat (r : ℕ) (C : VFC.Rn r →L[ℝ] VFC.Rn r) (v q : VFC.Rn r) :
    ∑ k, v k * matMap r (transposeMat r C) q k = ∑ k, C v k * q k := by
  have hv : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
    have h := (EuclideanSpace.basisFun (Fin r) ℝ).sum_repr v
    simp only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] at h
    exact h.symm
  have hC : ∀ j, C v j = ∑ k, v k * C (EuclideanSpace.single k 1) j := by
    intro j
    conv_lhs => rw [hv]
    change EuclideanSpace.proj (𝕜 := ℝ) j (C (∑ k, v k • EuclideanSpace.single k (1 : ℝ))) = _
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, map_smul]
      rfl
  simp only [matMap_apply, transposeMat, Matrix.of_apply, Finset.mul_sum, hC, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

theorem det_transposeMat (r : ℕ) (C : VFC.Rn r →L[ℝ] VFC.Rn r) :
    (transposeMat r C).det = LinearMap.det (C : VFC.Rn r →ₗ[ℝ] VFC.Rn r) := by
  set b := PiLp.basisFun 2 ℝ (Fin r) with hb
  have h : transposeMat r C =
      (LinearMap.toMatrix b b (C : VFC.Rn r →ₗ[ℝ] VFC.Rn r)).transpose := by
    ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, hb, PiLp.basisFun_apply]
    rfl
  rw [h, Matrix.det_transpose, LinearMap.det_toMatrix]

theorem det_matMap (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    LinearMap.det (matMap r M : VFC.Rn r →ₗ[ℝ] VFC.Rn r) = M.det := by
  have e : (matMap r M : VFC.Rn r →ₗ[ℝ] VFC.Rn r) = Matrix.toEuclideanLin M :=
    LinearMap.ext fun _ => rfl
  rw [e, Matrix.toEuclideanLin_eq_toLin, LinearMap.det_toLin]

theorem pos_of_mem_halfSpace (r : ℕ) (v : VFC.Rn r) (a : Option (Fin r × Bool))
    (h : v ∈ (halfSpaceCover r).cover.set a) (ha : a ≠ none) :
    0 < ∑ k, v k * labelPt r a k := by
  have hs : ∀ i : Fin r, ∑ k, v k * EuclideanSpace.single i (1 : ℝ) k = v i := by
    intro i
    simp [EuclideanSpace.single_apply]
  rcases a with _ | ⟨i, b⟩
  · exact absurd rfl ha
  cases b
  · have e : ∑ k, v k * labelPt r (some (i, false)) k = -(v i) := by
      rw [← hs i, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ => by
        change v k * -(EuclideanSpace.single i (1 : ℝ) k) = _
        rw [mul_neg]
    rw [e]
    exact neg_pos.2 h
  · change 0 < ∑ k, v k * EuclideanSpace.single i (1 : ℝ) k
    rw [hs]
    exact h

theorem noOpp_of_mem (r : ℕ) (v : VFC.Rn r) (k : Fin (r + 1) → Option (Fin r × Bool))
    (h : ∀ j, v ∈ (halfSpaceCover r).cover.set (k j)) : NoOpp r k := by
  intro a b i ha hb
  have h1 := h a
  have h2 := h b
  rw [ha] at h1
  rw [hb] at h2
  exact lt_asymm (show v i < 0 from h1) (show 0 < v i from h2)

/-! ## The comparison of two trivializations -/

theorem compare (R : Type) [CommRing R] (r : ℕ) {B : Type} [TopologicalSpace B] {E : B → Type}
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ b, TopologicalSpace (E b)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet)
    (e' : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e'] (U' : Opens B) (hU' : (U' : Set B) ⊆ e'.baseSet) (h : U' ≤ U) :
    chartPull R r (E := E) e' U' hU'
        (orientedRes R r (E := E) (bundleProj r) (zeroComplement r) r
          (show bundleOpen r (E := E) U' ≤ bundleOpen r (E := E) U from fun _ hx => h hx)
          (chartPush R r e U hU (chartTautological R r U))) =
      chartTautological R r U' := by
  classical
  obtain ⟨δ, hδ, hrad⟩ := exists_radius r
  let g := standardGenerator R r
  let c0 := halfSpaceCochain R r g
  have hc0m := halfSpaceCochain_mem R r g
  unfold chartTautological tautologicalClass halfSpaceClass chartPush orientedRes chartPull
  rw [relPull_relClass, relPull_relClass, relPull_relClass, relPull_relClass, relPull_relClass]
  let m1 := PairCover.comapMap (⟨Prod.snd, continuous_snd⟩ : C(↥U × VFC.Rn r, VFC.Rn r))
    (A := chartPunctured r U) (A' := punctured r) (fun _ hy => hy) (halfSpaceCover r)
  let m2 := PairCover.comapMap (chartOut r e U hU)
    (A := preOpen (opensVal (bundleOpen r (E := E) U)) (zeroComplement r))
    (A' := chartPunctured r U) (chartOut_maps r e U hU)
    (PairCover.comap (⟨Prod.snd, continuous_snd⟩ : C(↥U × VFC.Rn r, VFC.Rn r))
      (A := chartPunctured r U) (A' := punctured r) (fun _ hy => hy) (halfSpaceCover r))
  let W2 := PairCover.comap (chartOut r e U hU)
    (A := preOpen (opensVal (bundleOpen r (E := E) U)) (zeroComplement r))
    (A' := chartPunctured r U) (chartOut_maps r e U hU)
    (PairCover.comap (⟨Prod.snd, continuous_snd⟩ : C(↥U × VFC.Rn r, VFC.Rn r))
      (A := chartPunctured r U) (A' := punctured r) (fun _ hy => hy) (halfSpaceCover r))
  have hle : bundleOpen r (E := E) U' ≤ bundleOpen r (E := E) U := fun _ hx => h hx
  let m3 := PairCover.comapMap (opensIncl (bundleOpen r (E := E) U') (bundleOpen r (E := E) U) hle)
    (A := preOpen (opensVal (bundleOpen r (E := E) U')) (zeroComplement r))
    (A' := preOpen (opensVal (bundleOpen r (E := E) U)) (zeroComplement r))
    (fun _ hx => hx) W2
  let W3 := PairCover.comap
    (opensIncl (bundleOpen r (E := E) U') (bundleOpen r (E := E) U) hle)
    (A := preOpen (opensVal (bundleOpen r (E := E) U')) (zeroComplement r))
    (A' := preOpen (opensVal (bundleOpen r (E := E) U)) (zeroComplement r))
    (fun _ hx => hx) W2
  let m4 := PairCover.comapMap (chartIn r e' U' hU') (A := chartPunctured r U')
    (A' := preOpen (opensVal (bundleOpen r (E := E) U')) (zeroComplement r))
    (fun y hy => trivialChart_maps r e' U' hU' y hy) W3
  let W4 := PairCover.comap (chartIn r e' U' hU') (A := chartPunctured r U')
    (A' := preOpen (opensVal (bundleOpen r (E := E) U')) (zeroComplement r))
    (fun y hy => trivialChart_maps r e' U' hU' y hy) W3
  let m0 := PairCover.comapMap (⟨Prod.snd, continuous_snd⟩ : C(↥U' × VFC.Rn r, VFC.Rn r))
    (A := chartPunctured r U') (A' := punctured r) (fun _ hy => hy) (halfSpaceCover r)
  let W := PairCover.comap (⟨Prod.snd, continuous_snd⟩ : C(↥U' × VFC.Rn r, VFC.Rn r))
    (A := chartPunctured r U') (A' := punctured r) (fun _ hy => hy) (halfSpaceCover r)
  -- the coordinate change and its transpose
  let C : ↥U' → VFC.Rn r →L[ℝ] VFC.Rn r :=
    fun b => (e'.coordChangeL ℝ e b.1 : VFC.Rn r →L[ℝ] VFC.Rn r)
  have hmemC : ∀ b : ↥U', b.1 ∈ e'.baseSet ∩ e.baseSet := fun b => ⟨hU' b.2, hU (h b.2)⟩
  have hCcont : Continuous C := by
    refine (continuousOn_coordChange ℝ e' e).comp_continuous continuous_subtype_val hmemC
  let T : ↥U' → Matrix (Fin r) (Fin r) ℝ := fun b => transposeMat r (C b)
  have hTdet : ∀ b, (T b).det = changeDet r e' e b.1 := fun b => det_transposeMat r (C b)
  have hT0 : ∀ b, (T b).det ≠ 0 := fun b => by
    rw [hTdet]
    exact changeDet_ne_zero r e' e b.1
  have hTcont : Continuous T := by
    refine continuous_matrix fun i j => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
      (hCcont.clm_apply continuous_const)
  let Pm : ↥U' → ↥U' → VFC.Rn r → VFC.Rn r :=
    fun α b q => matMap r (T b)⁻¹ (matMap r (T α) q)
  have hPcont : ∀ α q, Continuous fun b => Pm α b q := by
    intro α q
    have hinv : Continuous fun b => (T b)⁻¹ := by
      have e1 : (fun b => (T b)⁻¹) = fun b => ((T b).det)⁻¹ • (T b).adjugate := by
        funext b
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
      rw [e1]
      exact (hTcont.matrix_det.inv₀ hT0).smul hTcont.matrix_adjugate
    exact ((continuous_matMap r).comp hinv).clm_apply continuous_const
  have hcancel : ∀ b q, matMap r (T b) (matMap r (T b)⁻¹ q) = q := by
    intro b q
    have h1 := congrArg (fun f => f q) (matMap_mul r (T b) (T b)⁻¹)
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hT0 b)), matMap_one] at h1
    exact h1.symm
  have hself : ∀ α q, Pm α α q = q := by
    intro α q
    have h1 := congrArg (fun f => f q) (matMap_mul r (T α)⁻¹ (T α))
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hT0 α)), matMap_one] at h1
    exact h1.symm
  let N : ↥U' → Set ↥U' :=
    fun α => ⋂ a : Option (Fin r × Bool), {b | dist (Pm α b (labelPt r a)) (labelPt r a) < δ}
  have hNopen : ∀ α, IsOpen (N α) := fun α => isOpen_iInter_of_finite fun a =>
    isOpen_lt ((hPcont α _).dist continuous_const) continuous_const
  have hNself : ∀ α, α ∈ N α := fun α => Set.mem_iInter.2 fun a => by
    change dist (Pm α α (labelPt r a)) (labelPt r a) < δ
    rw [hself, dist_self]
    exact hδ
  let Ω : ↥U' → Option (Fin r × Bool) → Opens (↥U' × VFC.Rn r) := fun α a =>
    ⟨{y | y.1 ∈ N α ∧ (a ≠ none → 0 < ∑ k, y.2 k * matMap r (T α) (labelPt r a) k)}, by
      have hop : IsOpen {y : ↥U' × VFC.Rn r | a ≠ none →
          0 < ∑ k, y.2 k * matMap r (T α) (labelPt r a) k} := by
        by_cases ha : a = none
        · have e1 : {y : ↥U' × VFC.Rn r | a ≠ none →
              0 < ∑ k, y.2 k * matMap r (T α) (labelPt r a) k} = Set.univ :=
            Set.eq_univ_of_forall fun _ h' => absurd ha h'
          exact e1 ▸ isOpen_univ
        · have e1 : {y : ↥U' × VFC.Rn r | a ≠ none →
              0 < ∑ k, y.2 k * matMap r (T α) (labelPt r a) k} =
              {y | 0 < ∑ k, y.2 k * matMap r (T α) (labelPt r a) k} := by
            ext y
            exact ⟨fun h' => h' ha, fun h' _ => h'⟩
          exact e1 ▸ isOpen_lt continuous_const (continuous_finset_sum _ fun k _ =>
            ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd).mul
              continuous_const)
      exact IsOpen.inter ((hNopen α).preimage continuous_fst) hop⟩
  -- the composite label of a member of the pulled back cover
  let lab : W4.cover.ι → Option (Fin r × Bool) :=
    fun a => m1.toFun (m2.toFun (m3.toFun (m4.toFun a)))
  have hlabmem : ∀ a (y : ↥U' × VFC.Rn r), y ∈ W4.cover.set a →
      C y.1 y.2 ∈ (halfSpaceCover r).cover.set (lab a) := by
    intro a y hy
    have h1 := m1.le _ (m2.le _ (m3.le _ (m4.le a hy)))
    have e1 : C y.1 y.2 = (e ⟨y.1.1, e'.symm y.1.1 y.2⟩).2 :=
      Trivialization.coordChangeL_apply e' e (hmemC y.1) y.2
    rw [e1]
    exact h1
  have hlabsub : ∀ a ∈ W4.sub, lab a ≠ none := by
    intro a ha hn
    have h1 := m1.maps_sub _ (m2.maps_sub _ (m3.maps_sub _ (m4.maps_sub a ha)))
    change lab a ∈ Set.range some at h1
    rw [hn] at h1
    obtain ⟨x, hx⟩ := h1
    exact Option.some_ne_none x hx
  have hlabpos : ∀ a (y : ↥U' × VFC.Rn r), y ∈ W4.cover.set a → lab a ≠ none →
      ∀ α : ↥U', α = y.1 → 0 < ∑ k, y.2 k * matMap r (T α) (labelPt r (lab a)) k := by
    intro a y hy ha α hα
    rw [hα, pairing_transposeMat]
    exact pos_of_mem_halfSpace r _ _ (hlabmem a y hy) ha
  have hΩself : ∀ a (y : ↥U' × VFC.Rn r), y ∈ W4.cover.set a → y ∈ Ω y.1 (lab a) :=
    fun a y hy => ⟨hNself y.1, fun ha => hlabpos a y hy ha y.1 rfl⟩
  -- the refinement of the pulled back cover, and the union cover
  let W5 : PairCover (↥U' × VFC.Rn r) (chartPunctured r U') :=
    { cover :=
        { ι := W4.cover.ι × ↥U'
          set := fun q => W4.cover.set q.1 ⊓ Ω q.2 (lab q.1)
          covers := fun y => by
            obtain ⟨a, ha⟩ := W4.cover.covers y
            exact ⟨(a, y.1), ha, hΩself a y ha⟩ }
      sub := {q | q.1 ∈ W4.sub}
      sub_le := fun q hq => inf_le_left.trans (W4.sub_le q.1 hq)
      sub_covers := fun y hy => by
        obtain ⟨a, ha, hya⟩ := W4.sub_covers y hy
        exact ⟨(a, y.1), ha, hya, hΩself a y hya⟩ }
  let Z : PairCover (↥U' × VFC.Rn r) (chartPunctured r U') :=
    { cover :=
        { ι := W.cover.ι ⊕ (W4.cover.ι × ↥U')
          set := Sum.elim W.cover.set W5.cover.set
          covers := fun y => by
            obtain ⟨a, ha⟩ := W.cover.covers y
            exact ⟨Sum.inl a, ha⟩ }
      sub := {z | Sum.elim (fun a => a ∈ W.sub) (fun q => q.1 ∈ W4.sub) z}
      sub_le := by
        rintro (a | q) hz
        · exact W.sub_le a hz
        · exact W5.sub_le q hz
      sub_covers := fun y hy => by
        obtain ⟨a, ha, hya⟩ := W.sub_covers y hy
        exact ⟨Sum.inl a, ha, hya⟩ }
  let mW : PairCoverMap (ContinuousMap.id (↥U' × VFC.Rn r)) Z W :=
    { toFun := Sum.inl, le := fun _ _ hy => hy, maps_sub := fun _ ha => ha }
  let mZ : PairCoverMap (ContinuousMap.id (↥U' × VFC.Rn r)) Z W5 :=
    { toFun := Sum.inr, le := fun _ _ hy => hy, maps_sub := fun _ ha => ha }
  let m5 : PairCoverMap (ContinuousMap.id (↥U' × VFC.Rn r)) W4 W5 :=
    { toFun := Prod.fst, le := fun _ _ hy => hy.1, maps_sub := fun _ ha => ha }
  let pt : Z.cover.ι → VFC.Rn r :=
    Sum.elim (fun a => labelPt r (m0.toFun a))
      (fun q => matMap r (T q.2) (labelPt r (lab q.1)))
  let cZ : HA.CechCochains (locallyConstantOpen (↥U' × VFC.Rn r) (modelOrientation R r))
      Z.cover r :=
    fun t => ⟨fun _ => chiZ r (fun j => pt (t j)) • g, IsLocallyConstant.const _⟩
  have hcZm : cZ ∈ relCocycles (locallyConstantOpen (↥U' × VFC.Rn r) (modelOrientation R r))
      Z r := by
    refine ⟨⟨⟨fun t ht => ?_, fun σ t => ?_⟩, ?_⟩, fun t ht => ?_⟩
    · apply Subtype.ext
      funext y
      change chiZ r (fun j => pt (t j)) • g = 0
      rw [chiZ_not_injective r (fun j => pt (t j))
        (fun h' => ht (Function.Injective.of_comp (f := pt) h')), zero_smul]
    · apply Subtype.ext
      funext y
      change chiZ r (fun j => pt (t (σ j))) • g =
        ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • (chiZ r (fun j => pt (t j)) • g)
      rw [chiZ_perm r (fun j => pt (t j)) σ, mul_smul]
    · change HA.cechD _ _ r cZ = 0
      funext t
      apply Subtype.ext
      funext y
      have hsum : ∀ (s : Fin (r + 2) → locallyConstantSections (modelOrientation R r)
          (HA.cechPatch Z.cover t)), (∑ i, s i).1 y = ∑ i, (s i).1 y := by
        intro s
        rw [AddSubmonoidClass.coe_finset_sum, Finset.sum_apply]
      refine (hsum _).trans ?_
      change ∑ i : Fin (r + 2), ((-1 : ℤ) ^ (i : ℕ)) •
        (chiZ r (fun j => pt (t (i.succAbove j))) • g) = 0
      simp only [smul_smul]
      rw [← Finset.sum_smul, chiZ_gale r (fun j => pt (t j)), zero_smul]
    · apply Subtype.ext
      funext y
      change chiZ r (fun j => pt (t j)) • g = 0
      have hpos : ∀ j, 0 < ∑ k, y.1.2 k * pt (t j) k := by
        intro j
        have hy : y.1 ∈ Z.cover.set (t j) := y.2 j
        have hs : t j ∈ Z.sub := ht j
        revert hy hs
        generalize t j = z
        rcases z with a | q
        · intro hy hs
          refine pos_of_mem_halfSpace r _ _ (m0.le a hy) fun hn => ?_
          have h1 := m0.maps_sub a hs
          change m0.toFun a ∈ Set.range some at h1
          rw [hn] at h1
          obtain ⟨x, hx⟩ := h1
          exact Option.some_ne_none x hx
        · intro hy hs
          exact hy.2.2 (hlabsub q.1 hs)
      rw [chiZ_of_pos r _ y.1.2 hpos, zero_smul]
  -- restriction to the standard cover
  have e1 : mW.pull (idCoeff _) r cZ =
      m0.pull (locallyConstantPull (modelOrientation R r) ⟨Prod.snd, continuous_snd⟩) r c0 := by
    funext t
    apply Subtype.ext
    funext y
    change chiZ r (fun j => labelPt r (m0.toFun (t j))) • g =
      (halfSpaceMatrix r (fun j => m0.toFun (t j))).det • g
    rw [chiZ_labels r _ (noOpp_of_mem r y.1.2 _ fun j => m0.le (t j) (y.2 j))]
  -- restriction to the pulled back cover
  let c4 := m4.pull (trivializationCoeff R r e' ((bundleProj r).comp
        (opensVal (bundleOpen r (E := E) U'))) (chartIn r e' U' hU') (fun y => hU' y.1.2)) r
      (m3.pull (resCoeff R r (E := E) (bundleProj r) hle) r
        (m2.pull (coeffOut R r e U hU) r
          (m1.pull (locallyConstantPull (modelOrientation R r) ⟨Prod.snd, continuous_snd⟩) r
            c0)))
  have hc4m : c4 ∈ relCocycles (locallyConstantOpen (↥U' × VFC.Rn r) (modelOrientation R r))
      W4 r :=
    m4.pull_cocycles _ r _ (m3.pull_cocycles _ r _ (m2.pull_cocycles _ r _
      (m1.pull_cocycles _ r _ hc0m)))
  have e2 : mZ.pull (idCoeff _) r cZ = m5.pull (idCoeff _) r c4 := by
    funext t
    apply Subtype.ext
    funext y
    let b : ↥U' := y.1.1
    have hmem : ∀ j, y.1 ∈ W4.cover.set (t j).1 ∧ y.1 ∈ Ω (t j).2 (lab (t j).1) :=
      fun j => y.2 j
    change chiZ r (fun j => matMap r (T (t j).2) (labelPt r (lab (t j).1))) • g =
      (fibreTransport R r e' b.1 (hU' b.2)).hom
        ((orientationMap R r (e.continuousLinearEquivAt ℝ b.1 (hU (h b.2))).symm).hom
          ((halfSpaceMatrix r (fun j => lab (t j).1)).det • g))
    rw [transport_transport R r e e' b.1 (hU (h b.2)) (hU' b.2)]
    have hk : NoOpp r (fun j => lab (t j).1) :=
      noOpp_of_mem r (C b y.1.2) _ fun j => hlabmem _ _ (hmem j).1
    let M : VFC.Rn r ≃ₗ[ℝ] VFC.Rn r :=
      (toEquiv r (matMap r (T b)) (matMap_injective r _ (hT0 b))).toLinearEquiv
    have hMq : ∀ q, M q = matMap r (T b) q := fun _ => rfl
    have hq : ∀ j, dist (Pm (t j).2 b (labelPt r (lab (t j).1))) (labelPt r (lab (t j).1)) < δ :=
      fun j => Set.mem_iInter.1 (hmem j).2.1 (lab (t j).1)
    have hnear := chiZ_near r δ hδ hrad _ hk M
      (fun j => Pm (t j).2 b (labelPt r (lab (t j).1))) hq
    have hpts : (fun j => M (Pm (t j).2 b (labelPt r (lab (t j).1)))) =
        fun j => matMap r (T (t j).2) (labelPt r (lab (t j).1)) := by
      funext j
      rw [hMq]
      exact hcancel b _
    rw [hpts] at hnear
    have hMdet : LinearMap.det (M : VFC.Rn r →ₗ[ℝ] VFC.Rn r) = changeDet r e' e b.1 := by
      have e3 : (M : VFC.Rn r →ₗ[ℝ] VFC.Rn r) =
          (matMap r (T b) : VFC.Rn r →ₗ[ℝ] VFC.Rn r) := LinearMap.ext fun _ => rfl
      rw [e3, det_matMap, hTdet]
    have hinv : changeDet r e e' b.1 * changeDet r e' e b.1 = 1 := by
      unfold changeDet
      rw [← LinearMap.det_comp]
      have e3 : ((e.coordChangeL ℝ e' b.1 : VFC.Rn r →L[ℝ] VFC.Rn r) :
            VFC.Rn r →ₗ[ℝ] VFC.Rn r).comp
          ((e'.coordChangeL ℝ e b.1 : VFC.Rn r →L[ℝ] VFC.Rn r) : VFC.Rn r →ₗ[ℝ] VFC.Rn r) =
          LinearMap.id := by
        refine LinearMap.ext fun w => ?_
        have h1 : (e'.coordChangeL ℝ e b.1).symm = e.coordChangeL ℝ e' b.1 := by
          refine ContinuousLinearEquiv.toLinearEquiv_injective ?_
          rw [ContinuousLinearEquiv.symm_toLinearEquiv,
            Trivialization.coe_coordChangeL' e' e (hmemC b),
            Trivialization.coe_coordChangeL' e e' ⟨hU (h b.2), hU' b.2⟩]
          rfl
        change e.coordChangeL ℝ e' b.1 (e'.coordChangeL ℝ e b.1 w) = w
        rw [← h1, ContinuousLinearEquiv.symm_apply_apply]
      rw [e3, LinearMap.det_id]
    have hsg : ((SignType.sign (changeDet r e' e b.1) : ℤ) : R) =
        sgn R (changeDet r e e' b.1) := by
      rcases lt_or_gt_of_ne (changeDet_ne_zero r e' e b.1) with hn | hn
      · have hn' : changeDet r e e' b.1 < 0 :=
          neg_of_mul_pos_left (by rw [hinv]; exact one_pos) hn.le
        rw [sign_neg hn, sgn, if_neg (not_lt.2 hn'.le)]
        simp
      · have hn' : 0 < changeDet r e e' b.1 :=
          pos_of_mul_pos_left (by rw [hinv]; exact one_pos) hn.le
        rw [sign_pos hn, sgn, if_pos hn']
        simp
    rw [hnear, hMdet, mul_smul, ← hsg, Int.cast_smul_eq_zsmul R]
  have s1 := relClass_pull_id (F := locallyConstantOpen (↥U' × VFC.Rn r) (modelOrientation R r))
    W4 W5 m5 c4 hc4m
  have s2 := relClass_pull_id (F := locallyConstantOpen (↥U' × VFC.Rn r) (modelOrientation R r))
    Z W5 mZ cZ hcZm
  have s3 := relClass_pull_id (F := locallyConstantOpen (↥U' × VFC.Rn r) (modelOrientation R r))
    Z W mW cZ hcZm
  refine s1.symm.trans ((relClass_congr W5 _ _ e2.symm _ _).trans (s2.trans (s3.symm.trans ?_)))
  exact relClass_congr W _ _ e1 _ _

/-- The last two assertions of the local computation of the Thom class. -/
theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [MetrizableSpace B]
    (e : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
    [MemTrivializationAtlas e] (U : Opens B) (hU : (U : Set B) ⊆ e.baseSet),
    Function.Injective (chartPull R r (E := E) e U hU) ∧
    ∃ σ : OrientedH R r (E := E) (bundleProj r) (zeroComplement r) r (bundleOpen r (E := E) U),
      ∀ (e' : Trivialization (VFC.Rn r) (TotalSpace.proj : TotalSpace (VFC.Rn r) E → B))
        [MemTrivializationAtlas e'] (U' : Opens B) (hU' : (U' : Set B) ⊆ e'.baseSet)
        (h : U' ≤ U),
        chartPull R r (E := E) e' U' hU'
            (orientedRes R r (E := E) (bundleProj r) (zeroComplement r) r
              (show bundleOpen r (E := E) U' ≤ bundleOpen r (E := E) U from fun _ hx => h hx) σ) =
          chartTautological R r U' := by
  intro R _ B _ r E _ _ _ _ _ _ _ e _ U hU
  refine ⟨Function.LeftInverse.injective (chartPush_chartPull R r e U hU),
    chartPush R r e U hU (chartTautological R r U), fun e' _ U' hU' h => ?_⟩
  exact compare R r e U hU e' U' hU' h

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.ThomClass.Local.Class
end
