import ImplicitAtlas.Impl.Full.VA.VirtualFunctional.Basic
import ImplicitAtlas.Impl.Full.GA.Restriction.Subset
import ImplicitAtlas.Impl.Full.GA.BoundaryExact.EdgeExtension
import ImplicitAtlas.Impl.Full.GA.LineRank.Basic
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Lines
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Comparison
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonModel
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.ComparisonComp
import ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Model

/-!
# Restriction of a compatible orientation identification to a subatlas

Pardon 5.2.1 and Definitions 4.1.1–4.1.3: local orientability and the compatibility of an
orientation identification are inherited by the subatlas indexed by `S`, with the frames
`restrictFrames`.
-/

open CategoryTheory TopologicalSpace
open scoped TensorProduct
noncomputable section

namespace ImplicitAtlas.Full.GA.UniversalIdent

set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000

open ImplicitAtlas.Full ImplicitAtlas.Full.GA

/-! ## Transport along equalities of degrees -/

section Casts
variable {R : Type} [CommRing R]

theorem heq_eqToHom {L L' : ModuleCat.{0} R} (h : L = L') (v : L) :
    HEq ((eqToHom h).hom v) v := by
  subst h
  rfl

theorem pointMap_congr {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (x : X) (y : Y)
    (n : ℕ) {f g : C(X, Y)} (h : f = g) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (hg : Set.MapsTo g {x}ᶜ {y}ᶜ) (a : HA.pointH R x n) :
    HA.pointMap R x y n f hf a = HA.pointMap R x y n g hg a := by
  subst h
  rfl

theorem heq_pointMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x x' : X} {y y' : Y}
    (hx : x = x') (hy : y = y') (f : C(X, Y)) (hf : Set.MapsTo f {x}ᶜ {y}ᶜ)
    (hf' : Set.MapsTo f {x'}ᶜ {y'}ᶜ) {n m : ℕ} (h : n = m) {v : HA.pointH R x n}
    {v' : HA.pointH R x' m} (hv : HEq v v') :
    HEq (HA.pointMap R x y n f hf v) (HA.pointMap R x' y' m f hf' v') := by
  subst hx hy h
  obtain rfl := eq_of_heq hv
  rfl

theorem heq_homologyMap {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) {n m : ℕ}
    (h : n = m) {v : P.homology n} {v' : P.homology m} (hv : HEq v v') :
    HEq ((HomologicalComplex.homologyMap f n).hom v)
      ((HomologicalComplex.homologyMap f m).hom v') := by
  subst h
  obtain rfl := eq_of_heq hv
  rfl

theorem heq_f {P Q : ChainComplex (ModuleCat.{0} R) ℕ} (f : P ⟶ Q) {n m : ℕ}
    (h : n = m) {v : P.X n} {v' : P.X m} (hv : HEq v v') :
    HEq ((f.f n).hom v) ((f.f m).hom v') := by
  subst h
  obtain rfl := eq_of_heq hv
  rfl

def castL {X : Type} [TopologicalSpace X] (x : X) {n m : ℕ} (h : n = m) :
    HA.pointH R x n ≃ₗ[R] HA.pointH R x m := by
  subst h
  exact LinearEquiv.refl _ _

theorem castL_heq {X : Type} [TopologicalSpace X] (x : X) {n m : ℕ} (h : n = m)
    (v : HA.pointH R x n) : HEq (castL x h v) v := by
  subst h
  rfl

theorem isClassOf_congr (P : ChainComplex (ModuleCat.{0} R) ℕ) {n m : ℕ} (h : n = m)
    {b : P.X n} {b' : P.X m} (hb : HEq b b') {v : P.homology n} {v' : P.homology m}
    (hv : HEq v v') : IsClassOf P n b v ↔ IsClassOf P m b' v' := by
  subst h
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hv
  rfl

theorem cycle_cast_core (P Q : ChainComplex (ModuleCat.{0} R) ℕ) (f : P ⟶ Q) {n m : ℕ}
    (h : n = m) (b : P.X (n - 1)) (c : Q.X n) (b' : P.X (m - 1)) (c' : Q.X m) (hb : HEq b b')
    (hc : HEq c c') (h1 : P.d (n - 1) ((ComplexShape.down ℕ).next (n - 1)) b = 0)
    (h2 : Q.d n (n - 1) c = -((f.f (n - 1)) b)) :
    P.d (m - 1) ((ComplexShape.down ℕ).next (m - 1)) b' = 0 ∧
      Q.d m (m - 1) c' = -((f.f (m - 1)) b') := by
  subst h
  obtain rfl := eq_of_heq hb
  obtain rfl := eq_of_heq hc
  exact ⟨h1, h2⟩

end Casts

/-! ## Point transport and point products -/

section Point
variable {R : Type} [CommRing R]

theorem pointTransport_incl {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    [T2Space Y] (h : HA.PointExcision R) (e : PartialHomeomorph X Y) (x : X) (hx : x ∈ e.source)
    (n : ℕ) (a : HA.pointH R (⟨x, hx⟩ : e.source) n) :
    HA.pointTransport R h e x hx n (HA.pointInclusion R e.source x hx n a) =
      HA.pointInclusion R e.target (e x) (e.map_source hx) n
        (HA.pointHomeomorph R e.toHomeomorphSourceTarget ⟨x, hx⟩ n a) := by
  unfold HA.pointTransport
  simp only [LinearEquiv.trans_apply]
  rw [show (LinearEquiv.ofBijective _ (h X e.source e.open_source x hx n)).symm
      (HA.pointInclusion R e.source x hx n a) = a from
    (LinearEquiv.ofBijective _ (h X e.source e.open_source x hx n)).symm_apply_apply a]
  rfl

theorem pointTransport_homeo {Z Y₁ Y₂ : Type} [TopologicalSpace Z] [TopologicalSpace Y₁]
    [TopologicalSpace Y₂] [T2Space Z] [T2Space Y₁] [T2Space Y₂] (h₁ h₂ : HA.PointExcision R)
    (e₁ : PartialHomeomorph Z Y₁) (e₂ : PartialHomeomorph Z Y₂) (k : Y₁ ≃ₜ Y₂)
    (hs : ∀ w, w ∈ e₂.source ↔ w ∈ e₁.source) (hk : ∀ w ∈ e₁.source, e₂ w = k (e₁ w))
    (z : Z) (hz₁ : z ∈ e₁.source) (hz₂ : z ∈ e₂.source) (n : ℕ)
    (hm : Set.MapsTo (⟨k, k.continuous⟩ : C(Y₁, Y₂)) {e₁ z}ᶜ {e₂ z}ᶜ) (t : HA.pointH R z n) :
    HA.pointTransport R h₂ e₂ z hz₂ n t =
      HA.pointMap R (e₁ z) (e₂ z) n ⟨k, k.continuous⟩ hm
        (HA.pointTransport R h₁ e₁ z hz₁ n t) := by
  obtain ⟨a, rfl⟩ := (h₁ Z e₁.source e₁.open_source z hz₁ n).2 t
  let j : C(e₁.source, e₂.source) :=
    ⟨fun w => ⟨w.1, (hs w.1).2 w.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hj : Set.MapsTo j {(⟨z, hz₁⟩ : e₁.source)}ᶜ {(⟨z, hz₂⟩ : e₂.source)}ᶜ :=
    fun w hw he => hw (Subtype.ext (congrArg (fun u : e₂.source => u.1) he))
  have e2 : HA.pointInclusion R e₁.source z hz₁ n a =
      HA.pointInclusion R e₂.source z hz₂ n
        (HA.pointMap R (⟨z, hz₁⟩ : e₁.source) (⟨z, hz₂⟩ : e₂.source) n j hj a) := by
    unfold HA.pointInclusion
    rw [← HA.Impl.LocalCross.pointMap_comp]
    exact pointMap_congr _ _ _ (ContinuousMap.ext fun _ => rfl) _ _ _
  conv_lhs => rw [e2]
  rw [pointTransport_incl, pointTransport_incl]
  unfold HA.pointInclusion
  change HA.pointMap R _ _ n _ _ (HA.pointMap R _ _ n _ _ (HA.pointMap R _ _ n _ _ a)) =
    HA.pointMap R _ _ n _ _ (HA.pointMap R _ _ n _ _ (HA.pointMap R _ _ n _ _ a))
  rw [← HA.Impl.LocalCross.pointMap_comp, ← HA.Impl.LocalCross.pointMap_comp,
    ← HA.Impl.LocalCross.pointMap_comp, ← HA.Impl.LocalCross.pointMap_comp]
  exact pointMap_congr _ _ _ (ContinuousMap.ext fun w => hk w.1 w.2) _ _ _

theorem inverseCross_eq_iff (l : HA.RelativeShuffleLeibniz R) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (w : U × V) (x : U) (v : V) (hw : w = (x, v)) (r m n : ℕ) (hr : r = m + n)
    (hb : Function.Bijective (HA.pointCross R l x v m n)) (t : HA.pointH R w r)
    (s : HA.pointH R x m ⊗[R] HA.pointH R v n) :
    NormalProduct.inverseCross R l w x v hw r m n hr hb t = s ↔
      HEq (HA.pointCross R l x v m n s) t := by
  subst hw hr
  change (LinearEquiv.ofBijective _ hb).symm t = s ↔ HEq (HA.pointCross R l x v m n s) t
  rw [LinearEquiv.symm_apply_eq, heq_iff_eq]
  exact ⟨fun h => h.symm, fun h => h.symm⟩

theorem inverseCross_symm_heq (l : HA.RelativeShuffleLeibniz R) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (w : U × V) (x : U) (v : V) (hw : w = (x, v)) (r m n : ℕ) (hr : r = m + n)
    (hb : Function.Bijective (HA.pointCross R l x v m n))
    (s : HA.pointH R x m ⊗[R] HA.pointH R v n) :
    HEq ((NormalProduct.inverseCross R l w x v hw r m n hr hb).symm s)
      (HA.pointCross R l x v m n s) := by
  subst hw hr
  rfl

theorem obsAbstract (l : HA.RelativeShuffleLeibniz R) {U V W U' V' W' : Type}
    [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W] [TopologicalSpace U']
    [TopologicalSpace V'] [TopologicalSpace W']
    (cB : W ≃ₜ U × V) (cA : W' ≃ₜ U' × V') (rW : W ≃ₜ W') (rU : U ≃ₜ U') (rV : V ≃ₜ V')
    (hc : ∀ w, cA (rW w) = (rU (cB w).1, rV (cB w).2))
    (w0 : W) (u0 : U) (v0 : V) (w0' : W') (u0' : U') (v0' : V') (hw : cB w0 = (u0, v0))
    (hw' : cA w0' = (u0', v0')) (hW : rW w0 = w0') (hU : rU u0 = u0') (hV : rV v0 = v0')
    (r m n r' m' n' : ℕ) (hr : r = m + n) (hr' : r' = m' + n') (er : r = r') (em : m = m')
    (en : n = n')
    (hbB : Function.Bijective (HA.pointCross R l u0 v0 m n))
    (hbA : Function.Bijective (HA.pointCross R l u0' v0' m' n'))
    (fW : HA.pointH R w0 r →ₗ[R] HA.pointH R w0' r')
    (fU : HA.pointH R u0 m →ₗ[R] HA.pointH R u0' m')
    (fV : HA.pointH R v0 n →ₗ[R] HA.pointH R v0' n')
    (hmW : Set.MapsTo (⟨rW, rW.continuous⟩ : C(W, W')) {w0}ᶜ {w0'}ᶜ)
    (hmU : Set.MapsTo (⟨rU, rU.continuous⟩ : C(U, U')) {u0}ᶜ {u0'}ᶜ)
    (hmV : Set.MapsTo (⟨rV, rV.continuous⟩ : C(V, V')) {v0}ᶜ {v0'}ᶜ)
    (hfW : ∀ a, HEq (fW a) (HA.pointMap R w0 w0' r ⟨rW, rW.continuous⟩ hmW a))
    (hfU : ∀ a, HEq (fU a) (HA.pointMap R u0 u0' m ⟨rU, rU.continuous⟩ hmU a))
    (hfV : ∀ a, HEq (fV a) (HA.pointMap R v0 v0' n ⟨rV, rV.continuous⟩ hmV a))
    (t : HA.pointH R w0 r) :
    NormalProduct.inverseCross R l (cA w0') u0' v0' hw' r' m' n' hr' hbA
        (HA.pointHomeomorph R cA w0' r' (fW t)) =
      TensorProduct.map fU fV (NormalProduct.inverseCross R l (cB w0) u0 v0 hw r m n hr hbB
        (HA.pointHomeomorph R cB w0 r t)) := by
  subst em en er hr hW hU hV
  generalize hs : NormalProduct.inverseCross R l (cB w0) u0 v0 hw (m + n) m n rfl hbB
    (HA.pointHomeomorph R cB w0 (m + n) t) = s
  have hsB := (inverseCross_eq_iff l _ _ _ hw _ _ _ rfl hbB _ s).1 hs
  rw [inverseCross_eq_iff]
  let pr : C(U × V, U' × V') :=
    ContinuousMap.prodMap ⟨rU, rU.continuous⟩ ⟨rV, rV.continuous⟩
  have hpr : Function.Injective pr := by
    intro a b h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (rU.injective h1) (rV.injective h2)
  have hmp : Set.MapsTo pr {(u0, v0)}ᶜ {(rU u0, rV v0)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured pr hpr _ _ rfl
  have hnat : ∀ q : HA.pointH R u0 m ⊗[R] HA.pointH R v0 n,
      HA.pointCross R l (rU u0) (rV v0) m n (TensorProduct.map fU fV q) =
        HA.pointMap R (u0, v0) (rU u0, rV v0) (m + n) pr hmp (HA.pointCross R l u0 v0 m n q) := by
    intro q
    induction q using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [TensorProduct.map_tmul, eq_of_heq (hfU a), eq_of_heq (hfV b)]
      exact (HA.Impl.LocalCross.pointCross_natural R l u0 v0 (rU u0) (rV v0)
        ⟨rU, rU.continuous⟩ ⟨rV, rV.continuous⟩ hmU hmV hmp m n a b).symm
  refine (heq_of_eq (hnat s)).trans ?_
  have hy : (rU u0, rV v0) = cA (rW w0) := by rw [hc, hw]
  have hmp' : Set.MapsTo pr {cB w0}ᶜ {cA (rW w0)}ᶜ := by
    rw [← hy, hw]
    exact hmp
  have e1 : HA.pointHomeomorph R cA (rW w0) (m + n) (fW t) =
      HA.pointMap R (cB w0) (cA (rW w0)) (m + n) pr hmp'
        (HA.pointHomeomorph R cB w0 (m + n) t) := by
    rw [eq_of_heq (hfW t)]
    have hmA : Set.MapsTo (⟨cA, cA.continuous⟩ : C(W', U' × V')) {rW w0}ᶜ {cA (rW w0)}ᶜ :=
      HA.Impl.LocalCross.mapsTo_punctured _ cA.injective _ _ rfl
    have hmB : Set.MapsTo (⟨cB, cB.continuous⟩ : C(W, U × V)) {w0}ᶜ {cB w0}ᶜ :=
      HA.Impl.LocalCross.mapsTo_punctured _ cB.injective _ _ rfl
    change HA.pointMap R (rW w0) (cA (rW w0)) (m + n) ⟨cA, cA.continuous⟩ hmA
        (HA.pointMap R w0 (rW w0) (m + n) ⟨rW, rW.continuous⟩ hmW t) =
      HA.pointMap R (cB w0) (cA (rW w0)) (m + n) pr hmp'
        (HA.pointMap R w0 (cB w0) (m + n) ⟨cB, cB.continuous⟩ hmB t)
    rw [← HA.Impl.LocalCross.pointMap_comp, ← HA.Impl.LocalCross.pointMap_comp]
    exact pointMap_congr _ _ _ (ContinuousMap.ext fun w => hc w) _ _ _
  rw [e1]
  exact heq_pointMap hw.symm hy pr hmp hmp' rfl hsB

theorem chartAbstract (l : HA.RelativeShuffleLeibniz R) (exA exB : HA.PointExcision R)
    {Z U V V' : Type} [TopologicalSpace Z] [TopologicalSpace U] [TopologicalSpace V]
    [TopologicalSpace V'] [T2Space Z] [T2Space U] [T2Space V] [T2Space V'] (rV : V ≃ₜ V')
    (eB : PartialHomeomorph Z (U × V)) (eA : PartialHomeomorph Z (U × V'))
    (hs : ∀ w, w ∈ eA.source ↔ w ∈ eB.source)
    (hv : ∀ w ∈ eB.source, eA w = ((eB w).1, rV (eB w).2))
    (z : Z) (hzB : z ∈ eB.source) (hzA : z ∈ eA.source) (y : U) (v0 : V) (v0' : V')
    (hV : rV v0 = v0') (hB : eB z = (y, v0)) (hA : eA z = (y, v0'))
    (r m n r' m' n' : ℕ) (hr : r = m + n) (hr' : r' = m' + n') (er : r = r') (em : m = m')
    (en : n = n')
    (hbB : Function.Bijective (HA.pointCross R l y v0 m n))
    (hbA : Function.Bijective (HA.pointCross R l y v0' m' n'))
    (hmV : Set.MapsTo (⟨rV, rV.continuous⟩ : C(V, V')) {v0}ᶜ {v0'}ᶜ)
    (a : HA.pointH R y m) (a' : HA.pointH R y m') (ha : HEq a' a)
    (b : HA.pointH R v0 n) (b' : HA.pointH R v0' n')
    (hb : HEq b' (HA.pointMap R v0 v0' n ⟨rV, rV.continuous⟩ hmV b)) :
    HEq ((HA.pointTransport R exB eB z hzB r).symm
          ((NormalProduct.inverseCross R l (eB z) y v0 hB r m n hr hbB).symm (a ⊗ₜ[R] b)))
      ((HA.pointTransport R exA eA z hzA r').symm
          ((NormalProduct.inverseCross R l (eA z) y v0' hA r' m' n' hr' hbA).symm
            (a' ⊗ₜ[R] b'))) := by
  subst em en er hr hV
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  refine heq_of_eq ?_
  symm
  rw [LinearEquiv.symm_apply_eq]
  let k : (U × V) ≃ₜ (U × V') := Homeomorph.prodCongr (Homeomorph.refl U) rV
  have hk : ∀ w ∈ eB.source, eA w = k (eB w) := fun w hw => hv w hw
  have hm : Set.MapsTo (⟨k, k.continuous⟩ : C(U × V, U × V')) {eB z}ᶜ {eA z}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured _ k.injective _ _ (hk z hzB).symm
  rw [pointTransport_homeo exB exA eB eA k hs hk z hzB hzA (m + n) hm,
    LinearEquiv.apply_symm_apply]
  refine eq_of_heq ((inverseCross_symm_heq l _ _ _ hA _ _ _ hr' hbA _).trans ?_)
  have hid : Set.MapsTo (ContinuousMap.id U) {y}ᶜ {y}ᶜ := fun _ h => h
  have hy : (y, rV v0) = eA z := hA.symm
  have hm2 : Set.MapsTo (⟨k, k.continuous⟩ : C(U × V, U × V')) {(y, v0)}ᶜ {(y, rV v0)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured _ k.injective _ _ rfl
  have hnat := HA.Impl.LocalCross.pointCross_natural R l y v0 y (rV v0) (ContinuousMap.id U)
    ⟨rV, rV.continuous⟩ hid hmV hm2 m n a' b
  have hida : HA.pointMap R y y m (ContinuousMap.id U) hid a' = a' := by
    have h0 : HA.pairMap R ({y}ᶜ : Set U) {y}ᶜ (ContinuousMap.id U) hid = 𝟙 _ :=
      HA.pairMap_id R ({y}ᶜ : Set U) hid
    unfold HA.pointMap
    rw [h0, HomologicalComplex.homologyMap_id]
    rfl
  rw [hida] at hnat
  refine (heq_of_eq hnat.symm).trans ?_
  exact heq_pointMap hB.symm hy ⟨k, k.continuous⟩ hm2 hm rfl
    (inverseCross_symm_heq l _ _ _ hB _ _ _ rfl hbB _).symm

end Point

/-! ## The restricted atlas -/

section Restrict
variable {ι : Type} [DecidableEq ι] {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {d : ℤ} {A : Atlas X ι d} {S : Set ι} (hv : RestrictionValid A S)
  {R : Type} [CommRing R] (O : OrientationSystem X R)

theorem regDim_r (I : Finset ↥S) : regDim (A.restrict S hv) I = regDim A (upSet S I) :=
  ImplicitAtlas.Full.VA.regDim_restrict A S hv I

def kap (I : Finset ↥S) (y : (A.restrict S hv).Regular I) :
    chartLine (A.restrict S hv) I y R ≃ₗ[R] chartLine A (upSet S I) y R :=
  (eqToIso (ImplicitAtlas.Full.VA.chartLine_restrict A S hv R I y)).toLinearEquiv

theorem kap_heq (I : Finset ↥S) (y : (A.restrict S hv).Regular I)
    (v : chartLine (A.restrict S hv) I y R) : HEq (kap hv I y v) v :=
  heq_eqToHom (ImplicitAtlas.Full.VA.chartLine_restrict A S hv R I y) v

theorem kap_symm_heq (I : Finset ↥S) (y : (A.restrict S hv).Regular I)
    (v : chartLine A (upSet S I) y R) : HEq ((kap hv I y).symm v) v := by
  have h := kap_heq hv I y ((kap hv I y).symm v)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h.symm

theorem frames_apply (e : OrientationIdentification A R O) (I : Finset ↥S) (x : X)
    (y : (A.restrict S hv).Regular I)
    (p : Foot (A.restrict S hv).transitions ∅ I y.val ((A.restrict S hv).base x))
    (v : O.fiber x) (w : ObsLine (A.lab.restrict S) I R) :
    ImplicitAtlas.Full.VA.restrictFrames A S hv R O e I x y p v w =
      (kap hv I y).symm (e (upSet S I) x y (ImplicitAtlas.Full.VA.restrict_foot A S hv p) v
        (ImplicitAtlas.Full.VA.obsReindex A.lab S I R w)) := rfl

theorem rho_heq (I : Finset ↥S) (w : ObsLine (A.lab.restrict S) I R) :
    HEq (ImplicitAtlas.Full.VA.obsReindex A.lab S I R w)
      (HA.pointMap R (0 : E (A.lab.restrict S) I) (0 : E A.lab (upSet S I))
        (dimE (A.lab.restrict S) I) (ImplicitAtlas.Full.VA.reindexMap A.lab S I)
        (ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab S I) w) :=
  heq_eqToHom (congrArg (fun n => (HA.singularPair R ({0}ᶜ : Set (E A.lab (upSet S I)))).homology n)
      (ImplicitAtlas.Full.VA.dimE_restrict A.lab S I))
    (HA.pointMap R (0 : E (A.lab.restrict S) I) (0 : E A.lab (upSet S I))
      (dimE (A.lab.restrict S) I) (ImplicitAtlas.Full.VA.reindexMap A.lab S I)
      (ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab S I) w)

theorem rho_action (I : Finset ↥S) (g : Gamma (A.lab.restrict S) I)
    (w : ObsLine (A.lab.restrict S) I R) :
    ImplicitAtlas.Full.VA.obsReindex A.lab S I R
        ((obsLineAction (A.lab.restrict S) I g).hom w) =
      (obsLineAction A.lab (upSet S I) (gammaUp g)).hom
        (ImplicitAtlas.Full.VA.obsReindex A.lab S I R w) := by
  have hg0 : rhoMap (A.lab.restrict S) I g 0 = 0 := map_zero (rhoI (A.lab.restrict S) I g)
  have hg0' : rhoMap A.lab (upSet S I) (gammaUp g) 0 = 0 :=
    map_zero (rhoI A.lab (upSet S I) (gammaUp g))
  have hmB : Set.MapsTo (rhoMap (A.lab.restrict S) I g) {(0 : E (A.lab.restrict S) I)}ᶜ {0}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured _ (rhoMap_injective _ I g) _ _ hg0
  have hmA : Set.MapsTo (rhoMap A.lab (upSet S I) (gammaUp g))
      {(0 : E A.lab (upSet S I))}ᶜ {0}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured _ (rhoMap_injective _ _ _) _ _ hg0'
  have hcomm : HA.pointMap R (0 : E (A.lab.restrict S) I) (0 : E A.lab (upSet S I))
        (dimE (A.lab.restrict S) I) (ImplicitAtlas.Full.VA.reindexMap A.lab S I)
        (ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab S I)
        (HA.pointMap R (0 : E (A.lab.restrict S) I) 0 (dimE (A.lab.restrict S) I)
          (rhoMap (A.lab.restrict S) I g) hmB w) =
      HA.pointMap R (0 : E A.lab (upSet S I)) 0 (dimE (A.lab.restrict S) I)
        (rhoMap A.lab (upSet S I) (gammaUp g)) hmA
        (HA.pointMap R (0 : E (A.lab.restrict S) I) (0 : E A.lab (upSet S I))
          (dimE (A.lab.restrict S) I) (ImplicitAtlas.Full.VA.reindexMap A.lab S I)
          (ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab S I) w) := by
    rw [← HA.Impl.LocalCross.pointMap_comp, ← HA.Impl.LocalCross.pointMap_comp]
    exact pointMap_congr _ _ _ (ContinuousMap.ext fun x => rfl) _ _ _
  apply eq_of_heq
  refine (rho_heq (A := A) I _).trans ((heq_of_eq hcomm).trans ?_)
  exact heq_homologyMap _ (ImplicitAtlas.Full.VA.dimE_restrict A.lab S I)
    (rho_heq (A := A) I w).symm

theorem kap_transport (I : Finset ↥S) (y : (A.restrict S hv).Regular I)
    (g : Gamma (A.restrict S hv).lab I) (v : chartLine (A.restrict S hv) I y R) :
    kap hv I ((A.restrict S hv).regularAct I g y) (chartTransport (A.restrict S hv) R I y g v) =
      chartTransport A R (upSet S I) y (gammaUp g) (kap hv I y v) := by
  apply eq_of_heq
  refine (kap_heq hv I _ _).trans ?_
  by_cases hy : y.val ∈ (A.restrict S hv).charts.bd I
  · have hy' : y.val ∈ A.charts.bd (upSet S I) := hy
    rw [chartTransport_of_bd (A.restrict S hv) R I y hy g,
      chartTransport_of_bd A R (upSet S I) y hy' (gammaUp g)]
    simp only [LinearMap.comp_apply]
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    refine heq_pointMap rfl rfl _ _ _ (by rw [regDim_r]) ?_
    exact (heq_eqToHom _ _).trans ((kap_heq hv I y v).symm.trans (heq_eqToHom _ _).symm)
  · have hy' : y.val ∉ A.charts.bd (upSet S I) := hy
    rw [chartTransport_of_not_bd (A.restrict S hv) R I y hy g,
      chartTransport_of_not_bd A R (upSet S I) y hy' (gammaUp g)]
    simp only [LinearMap.comp_apply]
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    refine heq_pointMap rfl rfl _ _ _ (regDim_r hv I) ?_
    exact (heq_eqToHom _ _).trans ((kap_heq hv I y v).symm.trans (heq_eqToHom _ _).symm)

theorem kap_action (I : Finset ↥S) (y : (A.restrict S hv).Regular I)
    (g : Gamma (A.restrict S hv).lab I) (h : (A.restrict S hv).charts.act I g y.val = y.val)
    (v : chartLine (A.restrict S hv) I y R) :
    kap hv I y ((chartLineAction (A.restrict S hv) I y g h).hom v) =
      (chartLineAction A (upSet S I) y (gammaUp g) h).hom (kap hv I y v) := by
  apply eq_of_heq
  refine (kap_heq hv I _ _).trans ?_
  unfold chartLineAction
  by_cases hy : y.val ∈ (A.restrict S hv).charts.bd I
  · have hy' : y.val ∈ A.charts.bd (upSet S I) := hy
    rw [dif_pos hy, dif_pos hy']
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    refine heq_homologyMap _ (by rw [regDim_r]) ?_
    exact (heq_eqToHom _ _).trans ((kap_heq hv I y v).symm.trans (heq_eqToHom _ _).symm)
  · have hy' : y.val ∉ A.charts.bd (upSet S I) := hy
    rw [dif_neg hy, dif_neg hy']
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    refine heq_homologyMap _ (regDim_r hv I) ?_
    exact (heq_eqToHom _ _).trans ((kap_heq hv I y v).symm.trans (heq_eqToHom _ _).symm)

theorem locallyOrientableOver_restrict (R : Type) [CommRing R] (hlo : LocallyOrientableOver A R) :
    LocallyOrientableOver (A.restrict S hv) R := by
  intro I x hx g h f
  have hx' : x.val ∈ extraZero A.charts ∅ (upSet S I) := by
    have hx2 : x.val ∈ extraZero (A.charts.restrict S) ∅ I := hx
    rw [extraZero_restrict] at hx2
    exact hx2
  let f' : ObsLine A.lab (upSet S I) R ⟶ chartLine A (upSet S I) x R :=
    ModuleCat.ofHom ((kap (R := R) hv I x).toLinearMap ∘ₗ f.hom ∘ₗ
      (ImplicitAtlas.Full.VA.obsReindex A.lab S I R).symm.toLinearMap)
  have key := hlo (upSet S I) x hx' (gammaUp g) h f'
  have hf' : ∀ w : ObsLine (A.lab.restrict S) I R,
      f'.hom (ImplicitAtlas.Full.VA.obsReindex A.lab S I R w) = kap hv I x (f.hom w) := by
    intro w
    change kap hv I x (f.hom ((ImplicitAtlas.Full.VA.obsReindex A.lab S I R).symm
      (ImplicitAtlas.Full.VA.obsReindex A.lab S I R w))) = _
    rw [LinearEquiv.symm_apply_apply]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro w
  have k := congrArg (fun m => m.hom (ImplicitAtlas.Full.VA.obsReindex A.lab S I R w)) key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at k
  rw [← rho_action (A := A) I g w, hf', hf'] at k
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  apply (kap (R := R) hv I x).injective
  rw [kap_action hv I x g h]
  exact k

theorem locallyOrientable_restrict (hlo : LocallyOrientable A) :
    LocallyOrientable (A.restrict S hv) :=
  locallyOrientableOver_restrict hv ℤ hlo

theorem equivariant_restrict (e : OrientationIdentification A R O)
    (he : EquivariantIdentification A R O e) :
    EquivariantIdentification (A.restrict S hv) R O
      (ImplicitAtlas.Full.VA.restrictFrames A S hv R O e) := by
  constructor
  · intro I x y p g p' v w
    rw [frames_apply, frames_apply]
    erw [rho_action (A := A) I g w]
    apply (kap hv I _).injective
    rw [kap_transport hv I y g, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact he.1 (upSet S I) x y (ImplicitAtlas.Full.VA.restrict_foot A S hv p) (gammaUp g)
      (ImplicitAtlas.Full.VA.restrict_foot A S hv p') v _
  · intro I x y p g h v w
    rw [frames_apply, frames_apply]
    erw [rho_action (A := A) I g w]
    apply (kap hv I _).injective
    rw [kap_action hv I y g h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    exact he.2 (upSet S I) x y (ImplicitAtlas.Full.VA.restrict_foot A S hv p) (gammaUp g) h v _

/-! ### The comparison along footprints -/

def restrictModel {I J : Finset ↥S} {y : (A.restrict S hv).Regular I}
    {z : (A.restrict S hv).Regular J} (cA : NormalModel A (upSet S I) (upSet S J) y z) :
    NormalModel (A.restrict S hv) I J y z where
  projection := localProjection_restrict (C := A.charts) z.val cA.projection
  chart := cA.chart.transHomeomorph
    (Homeomorph.prodCongr (Homeomorph.refl _) (eDown A.lab I J).symm)
  atSource := by
    have h := cA.atSource
    simpa using h
  atPoint := by
    show ((cA.chart z).1, (eDown A.lab I J).symm (cA.chart z).2) = (y, 0)
    rw [cA.atPoint]
    exact Prod.ext rfl (funext fun _ => rfl)
  normal w hw := by
    have h := cA.normal w (by simpa using hw)
    show (eDown A.lab I J).symm (cA.chart w).2 = _
    rw [h]
    rfl
  slice w hw hz := by
    have hz' : w.val ∈ extraZero A.charts (upSet S I) (upSet S J) := by
      have hz2 : w.val ∈ extraZero (A.charts.restrict S) I J := hz
      rw [extraZero_restrict] at hz2
      exact hz2
    exact (foot_restrict_iff A.transitions I J _ _).2 (cA.slice w (by simpa using hw) hz')
  boundary w hw := cA.boundary w (by simpa using hw)

theorem upSet_sdiff' (I J : Finset ↥S) : upSet S (J \ I) = upSet S J \ upSet S I := by
  ext b
  rw [mem_upSet, mem_upSet_sdiff]

theorem dimE_sdiff' (I J : Finset ↥S) :
    dimE (A.lab.restrict S) (J \ I) = dimE A.lab (upSet S J \ upSet S I) := by
  rw [ImplicitAtlas.Full.VA.dimE_restrict, upSet_sdiff']

def rhoN (I J : Finset ↥S) : ObsLine (A.lab.restrict S) (J \ I) R ≃ₗ[R]
    ObsLine A.lab (upSet S J \ upSet S I) R :=
  LinearEquiv.trans
    (show HA.pointH R (0 : E (A.lab.restrict S) (J \ I)) (dimE (A.lab.restrict S) (J \ I)) ≃ₗ[R]
        HA.pointH R (0 : E A.lab (upSet S J \ upSet S I)) (dimE (A.lab.restrict S) (J \ I)) from
      HA.pointHomeomorph R (eDown A.lab I J) 0 (dimE (A.lab.restrict S) (J \ I)))
    (castL (0 : E A.lab (upSet S J \ upSet S I)) (dimE_sdiff' (A := A) I J))

theorem eDown_mapsTo (I J : Finset ↥S) :
    Set.MapsTo (⟨eDown A.lab I J, (eDown A.lab I J).continuous⟩ :
        C(E (A.lab.restrict S) (J \ I), E A.lab (upSet S J \ upSet S I)))
      {(0 : E (A.lab.restrict S) (J \ I))}ᶜ {0}ᶜ :=
  HA.Impl.LocalCross.mapsTo_punctured _ (eDown A.lab I J).injective _ _ (funext fun _ => rfl)

theorem rhoN_heq (I J : Finset ↥S) (b : ObsLine (A.lab.restrict S) (J \ I) R) :
    HEq (rhoN (A := A) (R := R) I J b)
      (HA.pointMap R (0 : E (A.lab.restrict S) (J \ I)) (0 : E A.lab (upSet S J \ upSet S I))
        (dimE (A.lab.restrict S) (J \ I))
        ⟨eDown A.lab I J, (eDown A.lab I J).continuous⟩ (eDown_mapsTo I J) b) := by
  refine (castL_heq _ _ _).trans (heq_of_eq ?_)
  exact pointMap_congr _ _ _ rfl _ _ _

theorem obs_natural (uA : NormalProductLaws A R) (uB : NormalProductLaws (A.restrict S hv) R)
    (I J : Finset ↥S) (h : I ⊆ J) (o : ObsLine (A.lab.restrict S) J R) :
    obsDecomposition A R uA (upSet S I) (upSet S J) (upSet_subset h)
        (ImplicitAtlas.Full.VA.obsReindex A.lab S J R o) =
      TensorProduct.map (ImplicitAtlas.Full.VA.obsReindex A.lab S I R).toLinearMap
        (rhoN (A := A) (R := R) I J).toLinearMap
        (obsDecomposition (A.restrict S hv) R uB I J h o) := by
  unfold obsDecomposition
  simp only [LinearEquiv.trans_apply]
  exact obsAbstract (R := R) uA.leibniz
    (NormalProduct.coordinates (A.lab.restrict S) h)
    (NormalProduct.coordinates A.lab (upSet_subset h))
    (ImplicitAtlas.Full.VA.reindex A.lab S J) (ImplicitAtlas.Full.VA.reindex A.lab S I)
    (eDown A.lab I J) (fun _ => rfl) 0 0 0 0 0 0
    (NormalProduct.coordinates_zero _ h) (NormalProduct.coordinates_zero _ (upSet_subset h))
    (funext fun _ => rfl) (funext fun _ => rfl) (funext fun _ => rfl)
    (dimE (A.lab.restrict S) J) (dimE (A.lab.restrict S) I) (dimE (A.lab.restrict S) (J \ I))
    (dimE A.lab (upSet S J)) (dimE A.lab (upSet S I)) (dimE A.lab (upSet S J \ upSet S I))
    (NormalProduct.sum_dim _ h) (NormalProduct.sum_dim _ (upSet_subset h))
    (ImplicitAtlas.Full.VA.dimE_restrict A.lab S J)
    (ImplicitAtlas.Full.VA.dimE_restrict A.lab S I) (dimE_sdiff' (A := A) I J)
    (uB.obs I J h) (uA.obs _ _ (upSet_subset h))
    (ImplicitAtlas.Full.VA.obsReindex A.lab S J R).toLinearMap
    (ImplicitAtlas.Full.VA.obsReindex A.lab S I R).toLinearMap
    (rhoN (A := A) (R := R) I J).toLinearMap
    (ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab S J)
    (ImplicitAtlas.Full.VA.reindexMap_mapsTo A.lab S I) (eDown_mapsTo I J)
    (rho_heq (A := A) J) (rho_heq (A := A) I) (rhoN_heq (A := A) I J) o

theorem chart_natural (uA : NormalProductLaws A R) (uB : NormalProductLaws (A.restrict S hv) R)
    (I J : Finset ↥S) (h : I ⊆ J) (y : (A.restrict S hv).Regular I)
    (z : (A.restrict S hv).Regular J)
    (pB : Foot (A.restrict S hv).transitions I J z.val y.val)
    (pA : Foot A.transitions (upSet S I) (upSet S J) z.val y.val)
    (cA : NormalModel A (upSet S I) (upSet S J) y z)
    (a : chartLine (A.restrict S hv) I y R) (b : ObsLine (A.lab.restrict S) (J \ I) R) :
    kap hv J z ((chartDecomposition (A.restrict S hv) R uB I J h y z pB
          (restrictModel hv cA)).symm (a ⊗ₜ[R] b)) =
      (chartDecomposition A R uA (upSet S I) (upSet S J) (upSet_subset h) y z pA cA).symm
        (kap hv I y a ⊗ₜ[R] rhoN (A := A) (R := R) I J b) := by
  apply eq_of_heq
  refine (kap_heq hv J z _).trans ?_
  have hbd := cA.boundary z cA.atSource
  rw [cA.atPoint] at hbd
  change z.val ∈ A.charts.bd (upSet S J) ↔ y.val ∈ A.charts.bd (upSet S I) at hbd
  by_cases hy : y.val ∈ A.charts.bd (upSet S I)
  · have hz : z.val ∈ A.charts.bd (upSet S J) := hbd.2 hy
    have heA : (⟨z, hz⟩ : BoundaryRegular A (upSet S J)) ∈ (cA.edgeAt hz).source :=
      (cA.edgeAtSource hz _).2 cA.atSource
    have hqA : (cA.edgeAt hz) ⟨z, hz⟩ =
        ((⟨y, hy⟩ : BoundaryRegular A (upSet S I)), (0 : E A.lab (upSet S J \ upSet S I))) := by
      have eq := (cA.edgeAtEq hz _ heA).trans cA.atPoint
      obtain ⟨h1, h2⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext h1) h2
    let c0 := restrictModel hv cA
    have hzB : z.val ∈ (A.restrict S hv).charts.bd J := hz
    have hyB : y.val ∈ (A.restrict S hv).charts.bd I := hy
    have heB : (⟨z, hzB⟩ : BoundaryRegular (A.restrict S hv) J) ∈ (c0.edgeAt hzB).source :=
      (c0.edgeAtSource hzB _).2 c0.atSource
    have hqB : (c0.edgeAt hzB) ⟨z, hzB⟩ =
        ((⟨y, hyB⟩ : BoundaryRegular (A.restrict S hv) I),
          (0 : E (A.restrict S hv).lab (J \ I))) := by
      have eq := (c0.edgeAtEq hzB _ heB).trans c0.atPoint
      obtain ⟨h1, h2⟩ := Prod.mk.inj eq
      exact Prod.ext (Subtype.ext h1) h2
    rw [Impl.BoundaryExact.chartDecomposition_symm_boundary (A.restrict S hv) R uB I J h y z pB
        c0 hyB hzB heB hqB (Impl.BoundaryExact.regDim_split_boundary _ I J h y hyB),
      Impl.BoundaryExact.chartDecomposition_symm_boundary A R uA _ _ _ y z pA cA hy hz heA hqA
        (Impl.BoundaryExact.regDim_split_boundary _ _ _ (upSet_subset h) y hy)]
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    have hsrc : ∀ w : BoundaryRegular A (upSet S J),
        w ∈ (cA.edgeAt hz).source ↔ w ∈ (c0.edgeAt hzB).source := by
      intro w
      refine (cA.edgeAtSource hz w).trans (Iff.trans ?_ (c0.edgeAtSource hzB w).symm)
      show w.val ∈ cA.chart.source ↔ w.val ∈ (restrictModel hv cA).chart.source
      simp [restrictModel]
    exact chartAbstract (R := R) (Z := BoundaryRegular A (upSet S J))
      (U := BoundaryRegular A (upSet S I)) (V := E (A.lab.restrict S) (J \ I))
      (V' := E A.lab (upSet S J \ upSet S I)) uA.leibniz uA.excision uB.excision
      (eDown A.lab I J) (c0.edgeAt hzB) (cA.edgeAt hz) hsrc
      (fun w hw => by
        have h1 := cA.edgeAtEq hz w ((hsrc w).2 hw)
        have h2 := c0.edgeAtEq hzB w hw
        have h3 : (((c0.edgeAt hzB) w).1.val, ((c0.edgeAt hzB) w).2) =
            ((cA.chart w.val).1, (eDown A.lab I J).symm (cA.chart w.val).2) := h2
        obtain ⟨h31, h32⟩ := Prod.mk.inj h3
        obtain ⟨h11, h12⟩ := Prod.mk.inj (h1.trans (rfl : cA.chart w.val =
          ((cA.chart w.val).1, (cA.chart w.val).2)))
        refine Prod.ext (Subtype.ext (h11.trans h31.symm)) (h12.trans ?_)
        rw [h32, Homeomorph.apply_symm_apply]
        try rfl)
      ⟨z, hz⟩ heB heA ⟨y, hy⟩ 0 0 (funext fun _ => rfl) hqB hqA
      (regDim (A.restrict S hv) J - 1) (regDim (A.restrict S hv) I - 1)
      (dimE (A.lab.restrict S) (J \ I)) (regDim A (upSet S J) - 1) (regDim A (upSet S I) - 1)
      (dimE A.lab (upSet S J \ upSet S I))
      (Impl.BoundaryExact.regDim_split_boundary _ I J h y hyB)
      (Impl.BoundaryExact.regDim_split_boundary _ _ _ (upSet_subset h) y hy)
      (by rw [regDim_r]) (by rw [regDim_r]) (dimE_sdiff' (A := A) I J)
      (uB.boundary I J h y z pB c0 hyB) (uA.boundary _ _ (upSet_subset h) y z pA cA hy) (eDown_mapsTo I J)
      _ _ ((heq_eqToHom _ _).trans ((kap_heq hv I y a).trans (heq_eqToHom _ _).symm))
      b _ (rhoN_heq (A := A) I J b)
  · have hz : z.val ∉ A.charts.bd (upSet S J) := fun hz => hy (hbd.1 hz)
    let c0 := restrictModel hv cA
    have hzB : z.val ∉ (A.restrict S hv).charts.bd J := hz
    have hyB : y.val ∉ (A.restrict S hv).charts.bd I := hy
    rw [Impl.BoundaryExact.chartDecomposition_symm_interior (A.restrict S hv) R uB I J h y z pB
        c0 hyB hzB (Impl.BoundaryExact.regDim_split _ I J h y),
      Impl.BoundaryExact.chartDecomposition_symm_interior A R uA _ _ _ y z pA cA hy hz
        (Impl.BoundaryExact.regDim_split _ _ _ (upSet_subset h) y)]
    refine (heq_eqToHom _ _).trans (HEq.trans ?_ (heq_eqToHom _ _).symm)
    have hsrc : ∀ w : A.Regular (upSet S J), w ∈ cA.chart.source ↔ w ∈ c0.chart.source := by
      intro w
      show w ∈ cA.chart.source ↔ w ∈ (restrictModel hv cA).chart.source
      simp [restrictModel]
    exact chartAbstract (R := R) (Z := A.Regular (upSet S J))
      (U := A.Regular (upSet S I)) (V := E (A.lab.restrict S) (J \ I))
      (V' := E A.lab (upSet S J \ upSet S I)) uA.leibniz uA.excision uB.excision
      (eDown A.lab I J) c0.chart cA.chart hsrc
      (fun w _ => by
        have h3 : c0.chart w =
            ((cA.chart w).1, (eDown A.lab I J).symm (cA.chart w).2) := rfl
        rw [h3, Homeomorph.apply_symm_apply])
      z c0.atSource cA.atSource y 0 0 (funext fun _ => rfl) c0.atPoint cA.atPoint
      (regDim (A.restrict S hv) J) (regDim (A.restrict S hv) I) (dimE (A.lab.restrict S) (J \ I))
      (regDim A (upSet S J)) (regDim A (upSet S I)) (dimE A.lab (upSet S J \ upSet S I))
      (Impl.BoundaryExact.regDim_split _ I J h y)
      (Impl.BoundaryExact.regDim_split _ _ _ (upSet_subset h) y)
      (regDim_r hv J) (regDim_r hv I) (dimE_sdiff' (A := A) I J)
      (uB.interior I J h y z pB c0 hyB) (uA.interior _ _ (upSet_subset h) y z pA cA hy) (eDown_mapsTo I J)
      _ _ ((heq_eqToHom _ _).trans ((kap_heq hv I y a).trans (heq_eqToHom _ _).symm))
      b _ (rhoN_heq (A := A) I J b)

theorem normalCompatible_restrict (e : OrientationIdentification A R O)
    (he : NormalCompatible A R O e) :
    NormalCompatible (A.restrict S hv) R O
      (ImplicitAtlas.Full.VA.restrictFrames A S hv R O e) := by
  obtain ⟨uA, _, _, _, _, _, compat⟩ := he
  let uB : NormalComparisonLaws (A.restrict S hv) R :=
    ⟨ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.normalProductLaws
        (↥S) X d (A.restrict S hv) R,
      ImplicitAtlas.Full.GA.Impl.Comparison.extension_bijective_of_rankOne (A.restrict S hv) R _
        (ImplicitAtlas.Full.GA.Impl.LineRank.lineRanks (↥S) X d (A.restrict S hv) R).1⟩
  refine ⟨uB, ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence
      (A.restrict S hv),
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent (A.restrict S hv) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_equivariant (A.restrict S hv) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonComp.cc_comp (A.restrict S hv) R,
    ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_identity (A.restrict S hv) R, ?_⟩
  intro I J h y z x pI pJI c v
  have pJI' : Foot A.transitions (upSet S I) (upSet S J) z.val y.val :=
    (foot_restrict_iff A.transitions I J _ _).1 pJI
  obtain ⟨cA⟩ := ImplicitAtlas.Full.GA.Impl.OrientationExistence.normalModelExistence A
    (upSet S I) (upSet S J) (upSet_subset h) y z pJI'
  rw [ImplicitAtlas.Full.GA.Impl.ComparisonModel.cm_independent (A.restrict S hv) R uB I J h y z
    pJI c (restrictModel hv cA)]
  have pJ := ((A.restrict S hv).compatible.2.1 ∅ I J (Finset.empty_subset I) h z.val
    ((A.restrict S hv).base x)).mpr ⟨y.val, pJI, pI⟩
  have key : normalExtension (A.restrict S hv) R uB.toNormalProductLaws I J h y z pJI
      (restrictModel hv cA) (ImplicitAtlas.Full.VA.restrictFrames A S hv R O e I x y pI v) =
      ImplicitAtlas.Full.VA.restrictFrames A S hv R O e J x z pJ v := by
    apply LinearMap.ext
    intro o
    have hA := compat (upSet S I) (upSet S J) (upSet_subset h) y z x
      (ImplicitAtlas.Full.VA.restrict_foot A S hv pI) pJI' cA v
    have hA' : normalExtension A R uA.toNormalProductLaws (upSet S I) (upSet S J)
        (upSet_subset h) y z pJI' cA
        (e (upSet S I) x y (ImplicitAtlas.Full.VA.restrict_foot A S hv pI) v) =
        e (upSet S J) x z (ImplicitAtlas.Full.VA.restrict_foot A S hv pJ) v := by
      rw [hA]
      exact (LinearEquiv.ofBijective _ (uA.extension_bijective _ _ _ y z pJI' cA)).apply_symm_apply
        _
    have hA'' := LinearMap.congr_fun hA' (ImplicitAtlas.Full.VA.obsReindex A.lab S J R o)
    rw [ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply,
      obs_natural hv uA.toNormalProductLaws uB.toNormalProductLaws I J h o] at hA''
    rw [ImplicitAtlas.Full.GA.Impl.Comparison.normalExtension_apply, frames_apply]
    apply (kap hv J z).injective
    rw [LinearEquiv.apply_symm_apply, ← hA'']
    generalize obsDecomposition (A.restrict S hv) R uB.toNormalProductLaws I J h o = t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul w n =>
      simp only [TensorProduct.map_tmul, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
      erw [chart_natural hv uA.toNormalProductLaws uB.toNormalProductLaws I J h y z pJI pJI' cA]
      rw [frames_apply]
      erw [LinearEquiv.apply_symm_apply]
      try rfl
  rw [← key]
  exact ((LinearEquiv.ofBijective _ (uB.extension_bijective I J h y z pJI
    (restrictModel hv cA))).symm_apply_apply _).symm

/-! ### The sheaf condition -/

def zeroHomeo (I : Finset ↥S) :
    RegularZero (A.restrict S hv) I ≃ₜ RegularZero A (upSet S I) where
  toFun z := ⟨z.base, z.chart, ImplicitAtlas.Full.VA.restrict_foot A S hv z.foot⟩
  invFun z := ⟨z.base, z.chart,
    (foot_restrict_iff A.transitions ∅ I z.chart.val (A.base z.base)).2 z.foot⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    apply continuous_induced_rng.2
    exact RegularZero.continuous_toProd (A.restrict S hv) I
  continuous_invFun := by
    apply continuous_induced_rng.2
    exact RegularZero.continuous_toProd A (upSet S I)

def castCycle (I : Finset ↥S) (K : KSet ((A.restrict S hv).Regular I))
    (c : ReliefCycle A (upSet S I) R K) : ReliefCycle (A.restrict S hv) I R K := by
  have h : regDim A (upSet S I) = regDim (A.restrict S hv) I := (regDim_r hv I).symm
  let P := HA.singularPair R (reliefBdSet A (upSet S I) K)ᶜ
  let Q := HA.singularPair R K.1ᶜ
  let b' : ↥(P.X (regDim (A.restrict S hv) I - 1)) :=
    cast (congrArg (fun m => ↥(P.X (m - 1))) h) c.bdChain
  let c' : ↥(Q.X (regDim (A.restrict S hv) I)) :=
    cast (congrArg (fun m => ↥(Q.X m)) h) c.chain
  have core := cycle_cast_core (R := R) P Q (HA.pairMap R (reliefBdSet A (upSet S I) K)ᶜ K.1ᶜ
    (bdSetIncl A (upSet S I)) (fun _ hy => hy)) h c.bdChain c.chain b' c' (cast_heq _ _).symm
    (cast_heq _ _).symm c.bd_closed c.boundary_eq
  exact
    { bdChain := b'
      chain := c'
      bd_closed := core.1
      boundary_eq := core.2 }

theorem castCycle_bd (I : Finset ↥S) (K : KSet ((A.restrict S hv).Regular I))
    (c : ReliefCycle A (upSet S I) R K) : HEq c.bdChain (castCycle hv I K c).bdChain :=
  (cast_heq _ _).symm

theorem castCycle_chain (I : Finset ↥S) (K : KSet ((A.restrict S hv).Regular I))
    (c : ReliefCycle A (upSet S I) R K) : HEq c.chain (castCycle hv I K c).chain :=
  (cast_heq _ _).symm

def uncastCycle (I : Finset ↥S) (K : KSet ((A.restrict S hv).Regular I))
    (c : ReliefCycle (A.restrict S hv) I R K) : ReliefCycle A (upSet S I) R K := by
  have h : regDim (A.restrict S hv) I = regDim A (upSet S I) := regDim_r hv I
  let P := HA.singularPair R (reliefBdSet A (upSet S I) K)ᶜ
  let Q := HA.singularPair R K.1ᶜ
  let b0 : ↥(P.X (regDim (A.restrict S hv) I - 1)) := c.bdChain
  let c0 : ↥(Q.X (regDim (A.restrict S hv) I)) := c.chain
  let b' : ↥(P.X (regDim A (upSet S I) - 1)) := cast (congrArg (fun m => ↥(P.X (m - 1))) h) b0
  let c' : ↥(Q.X (regDim A (upSet S I))) := cast (congrArg (fun m => ↥(Q.X m)) h) c0
  have core := cycle_cast_core (R := R) P Q (HA.pairMap R (reliefBdSet A (upSet S I) K)ᶜ K.1ᶜ
    (bdSetIncl A (upSet S I)) (fun _ hy => hy)) h b0 c0 b' c' (cast_heq _ _).symm
    (cast_heq _ _).symm c.bd_closed c.boundary_eq
  exact
    { bdChain := b'
      chain := c'
      bd_closed := core.1
      boundary_eq := core.2 }

theorem uncastCycle_bd (I : Finset ↥S) (K : KSet ((A.restrict S hv).Regular I))
    (c : ReliefCycle (A.restrict S hv) I R K) : HEq (uncastCycle hv I K c).bdChain c.bdChain :=
  cast_heq _ _

theorem uncastCycle_chain (I : Finset ↥S) (K : KSet ((A.restrict S hv).Regular I))
    (c : ReliefCycle (A.restrict S hv) I R K) : HEq (uncastCycle hv I K c).chain c.chain :=
  cast_heq _ _

theorem represents_transfer (I : Finset ↥S) (K : KSet ((A.restrict S hv).Regular I))
    (c : ReliefCycle A (upSet S I) R K) (c' : ReliefCycle (A.restrict S hv) I R K)
    (hb : HEq c.bdChain c'.bdChain) (hc : HEq c.chain c'.chain)
    (z : (A.restrict S hv).Regular I) (hz : z ∈ K.1) (v : chartLine A (upSet S I) z R)
    (v' : chartLine (A.restrict S hv) I z R) (hvv : HEq v v') :
    ReliefCycle.Represents (A := A) (I := upSet S I) c z hz v ↔
      ReliefCycle.Represents (A := A.restrict S hv) (I := I) c' z hz v' := by
  unfold ReliefCycle.Represents
  by_cases hbd : z.val ∈ A.charts.bd (upSet S I)
  · have hbd' : z.val ∈ (A.restrict S hv).charts.bd I := hbd
    rw [dif_pos hbd, dif_pos hbd']
    refine isClassOf_congr (R := R) _ (by rw [regDim_r]) ?_
      ((heq_eqToHom _ _).trans (hvv.trans (heq_eqToHom _ _).symm))
    exact heq_f _ (by rw [regDim_r]) hb
  · have hbd' : z.val ∉ (A.restrict S hv).charts.bd I := hbd
    rw [dif_neg hbd, dif_neg hbd']
    refine isClassOf_congr (R := R) _ (regDim_r hv I).symm ?_
      ((heq_eqToHom _ _).trans (hvv.trans (heq_eqToHom _ _).symm))
    exact heq_f _ (regDim_r hv I).symm hc

theorem sheaf_restrict (e : OrientationIdentification A R O) (he : SheafIdentification A R O e) :
    SheafIdentification (A.restrict S hv) R O
      (ImplicitAtlas.Full.VA.restrictFrames A S hv R O e) := by
  intro I S0 hS0
  let φ := zeroHomeo hv I
  let S1 : Set (RegularZero A (upSet S I)) := φ '' S0
  have hS1 : IsOpen S1 := φ.isOpenMap _ hS0
  have mem : ∀ z : S1, φ.symm z.1 ∈ S0 := by
    rintro ⟨_, w, hw, rfl⟩
    rw [φ.symm_apply_apply]
    exact hw
  let ψ' : C(S1, S0) := ⟨fun z => ⟨φ.symm z.1, mem z⟩,
    (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let ψ : C(S0, S1) := ⟨fun z => ⟨φ z.1, ⟨z.1, z.2, rfl⟩⟩,
    (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨h1, h2⟩ := he (upSet S I) S1 hS1
  refine ⟨?_, ?_⟩
  · intro s hs
    have hs' : IsPulledBackSection O (fun z : S1 => z.1.base) (fun z => s (ψ' z)) :=
      IsPulledBackSection.comap O hs ψ' ψ'.continuous
    have hr := h1 _ hs'
    intro z0
    obtain ⟨K, hK, H⟩ := hr (ψ z0)
    refine ⟨K, hK, fun w => ?_⟩
    obtain ⟨c, hc⟩ := H (ImplicitAtlas.Full.VA.obsReindex A.lab S I R w)
    refine ⟨castCycle hv I K c, fun z hz => ?_⟩
    exact (represents_transfer hv I K c (castCycle hv I K c) (castCycle_bd hv I K c)
      (castCycle_chain hv I K c) z.1.chart hz _ _ (kap_symm_heq hv I _ _).symm).1 (hc (ψ z) hz)
  · intro t ht
    let t' : ∀ z : S1, ObsLine A.lab (upSet S I) R →ₗ[R] chartLine A (upSet S I) z.1.chart R :=
      fun z => (kap hv I z.1.chart).toLinearMap ∘ₗ t (ψ' z) ∘ₗ
        (ImplicitAtlas.Full.VA.obsReindex A.lab S I R).symm.toLinearMap
    have ht' : IsRegularSection A (upSet S I) R S1 t' := by
      intro z0
      obtain ⟨K, hK, H⟩ := ht (ψ' z0)
      refine ⟨K, hK, fun w => ?_⟩
      obtain ⟨c, hc⟩ := H ((ImplicitAtlas.Full.VA.obsReindex A.lab S I R).symm w)
      refine ⟨uncastCycle hv I K c, fun z hz => ?_⟩
      exact (represents_transfer hv I K (uncastCycle hv I K c) c (uncastCycle_bd hv I K c)
        (uncastCycle_chain hv I K c) z.1.chart hz _ _ (kap_heq hv I _ _)).2 (hc (ψ' z) hz)
    exact IsPulledBackSection.comap O (h2 t' ht') ψ ψ.continuous

theorem compatible_restrict (e : OrientationIdentification A R O)
    (he : CompatibleIdentification A R O e) :
    CompatibleIdentification (A.restrict S hv) R O
      (ImplicitAtlas.Full.VA.restrictFrames A S hv R O e) :=
  ⟨sheaf_restrict hv O e he.1, equivariant_restrict hv O e he.2.1,
    normalCompatible_restrict hv O e he.2.2⟩

end Restrict

end ImplicitAtlas.Full.GA.UniversalIdent
