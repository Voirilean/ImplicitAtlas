import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.Product
import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.Exchange

/-!
Single point computations for the change of product chart: obstruction coordinates, values of
the identifications, chart transport of the product germ (Pardon, arXiv:1309.2370v6, Def. 4.1.3).
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Full.GA.Impl.BoundaryExact (castPt)
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross (exists_model_at)
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 3200000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

/-! ## Signs -/

theorem paritySign_add (x y : ℤ) : paritySign (x + y) = paritySign x * paritySign y := by
  unfold paritySign
  split_ifs <;> omega

theorem paritySign_sq (x : ℤ) : paritySign x * paritySign x = 1 := by
  unfold paritySign
  split_ifs <;> rfl

theorem paritySign_nat (n : ℕ) : paritySign (n : ℤ) = (-1) ^ n := by
  unfold paritySign
  rcases Nat.even_or_odd n with h | h
  · rw [h.neg_one_pow, if_pos (by obtain ⟨k, hk⟩ := h; omega)]
  · rw [h.neg_one_pow, if_neg (by obtain ⟨k, hk⟩ := h; omega)]

theorem paritySign_congr (x y k : ℤ) (h : x = y + 2 * k) : paritySign x = paritySign y := by
  unfold paritySign
  rw [h, Int.add_mul_emod_self_left]

/-! ## Obstruction coordinates and values -/

section Obs

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  {A : GA.Atlas X ι d} (R : Type) [CommRing R]

theorem inverseCross_iff (l : RelativeShuffleLeibniz R) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (w : U × V) (x : U) (v : V) (hw : w = (x, v)) (r m n : ℕ) (hr : r = m + n)
    (hb : Function.Bijective (pointCross R l x v m n)) (Z : pointH R w r)
    (t : pointH R x m ⊗[R] pointH R v n) :
    GA.NormalProduct.inverseCross R l w x v hw r m n hr hb Z = t ↔
      HEq Z (pointCross R l x v m n t) := by
  subst hw
  subst hr
  change (LinearEquiv.ofBijective _ hb).symm Z = t ↔ _
  rw [LinearEquiv.symm_apply_eq, heq_iff_eq]
  rfl

theorem obsDec_iff (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (w' : ObsLine A.lab J R) (t : ObsLine A.lab I R ⊗[R] ObsLine A.lab (J \ I) R) :
    obsDecomposition A R u I J h w' = t ↔
      HEq (pointHomeomorph R (GA.NormalProduct.coordinates A.lab h) 0 (dimE A.lab J) w')
        (pointCross R u.leibniz (0 : E A.lab I) (0 : E A.lab (J \ I)) (dimE A.lab I)
          (dimE A.lab (J \ I)) t) := by
  unfold obsDecomposition
  rw [LinearEquiv.trans_apply]
  exact inverseCross_iff R _ _ _ _ _ _ _ _ _ _ _ _

/-- The orientation of `E_J` with `E_I`-component `w` and normal component `η`. -/
def extW (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J) (η : ObsLine A.lab (J \ I) R)
    (w : ObsLine A.lab I R) : ObsLine A.lab J R :=
  (obsDecomposition A R u I J h).symm (w ⊗ₜ[R] η)

theorem extW_surj (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (η : ObsLine A.lab (J \ I) R) (hη : Function.Bijective fun r : R => r • η) :
    Function.Surjective (extW R u I J h η) := by
  intro w'
  obtain ⟨m, hm⟩ := exists_eq_tmul R η hη (obsDecomposition A R u I J h w')
  exact ⟨m, by unfold extW; rw [← hm, LinearEquiv.symm_apply_apply]⟩

theorem extW_coords (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (η : ObsLine A.lab (J \ I) R) (w : ObsLine A.lab I R) :
    HEq (pointHomeomorph R (GA.NormalProduct.coordinates A.lab h) 0 (dimE A.lab J)
        (extW R u I J h η w))
      (pointCrossBilinear R u.leibniz (0 : E A.lab I) (0 : E A.lab (J \ I)) (dimE A.lab I)
        (dimE A.lab (J \ I)) w η) :=
  (obsDec_iff R u I J h _ (w ⊗ₜ[R] η)).mp (LinearEquiv.apply_symm_apply _ _)

theorem eq_extW (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (η : ObsLine A.lab (J \ I) R) (w : ObsLine A.lab I R) (w' : ObsLine A.lab J R)
    (H : HEq (pointHomeomorph R (GA.NormalProduct.coordinates A.lab h) 0 (dimE A.lab J) w')
      (pointCrossBilinear R u.leibniz (0 : E A.lab I) (0 : E A.lab (J \ I)) (dimE A.lab I)
        (dimE A.lab (J \ I)) w η)) :
    w' = extW R u I J h η w := by
  have e := (obsDec_iff R u I J h w' (w ⊗ₜ[R] η)).mpr H
  unfold extW
  rw [← e, LinearEquiv.symm_apply_apply]

theorem value_extW {O : OrientationSystem X R} {e : OrientationIdentification A R O}
    (he : CompatibleIdentification A R O e) :
    ∃ u : NormalComparisonLaws A R, NormalModelExistence A ∧
      ∀ (I J : Finset ι) (h : I ⊆ J) (y : A.Regular I) (z : A.Regular J) (x : X)
        (pz : GA.Foot A.transitions ∅ J z.val (A.base x))
        (p : GA.Foot A.transitions I J z.val y.val)
        (py : GA.Foot A.transitions ∅ I y.val (A.base x)) (c : NormalModel A I J y z)
        (v : O.fiber x) (η : ObsLine A.lab (J \ I) R) (w : ObsLine A.lab I R),
        e J x z pz v (extW R u.toNormalProductLaws I J h η w) =
          (chartDecomposition A R u.toNormalProductLaws I J h y z p c).symm
            (e I x y py v w ⊗ₜ[R] η) := by
  obtain ⟨u, ex, -, -, -, -, cmp⟩ := he.2.2
  refine ⟨u, ex, fun I J h y z x pz p py c v η w => ?_⟩
  have H := cmp I J h y z x py p c v
  have K : e J x z pz v = normalExtension A R u.toNormalProductLaws I J h y z p c (e I x y py v) := by
    rw [H]
    exact ((LinearEquiv.ofBijective _ (u.extension_bijective I J h y z p c)).apply_symm_apply _).symm
  rw [K]
  change (chartDecomposition A R u.toNormalProductLaws I J h y z p c).symm
    (TensorProduct.map (e I x y py v) LinearMap.id
      (obsDecomposition A R u.toNormalProductLaws I J h
        (extW R u.toNormalProductLaws I J h η w))) = _
  unfold extW
  rw [LinearEquiv.apply_symm_apply, TensorProduct.map_tmul]
  rfl

/-- The value formula of a crossed cycle at a point with chart coordinates `(q, t)`. -/
theorem cross_at (u : NormalProductLaws A R) (I J : Finset ι) (h : I ⊆ J)
    (y0 : A.Regular I) (z0 : A.Regular J) (c : NormalModel A I J y0 z0)
    (K : ImplicitAtlas.KSet (A.Regular I)) (K' : ImplicitAtlas.KSet (A.Regular J))
    (e : singularChain R (E A.lab (J \ I)) (dimE A.lab (J \ I)))
    (cyc : ReliefCycle A I R K) (cyc' : ReliefCycle A J R K')
    (hint : ∀ (w : A.Regular J) (hw : w ∈ K'.1) (hs : w ∈ c.chart.source)
      (bw : w.val ∉ A.charts.bd J) (hqK : (c.chart w).1 ∈ K.1)
      (bq : (c.chart w).1.val ∉ A.charts.bd I) (α : pointH R (c.chart w).1 (regDim A I)),
      cyc.Represents (c.chart w).1 hqK
          ((eqToHom (chartLine_of_not_bd A I (c.chart w).1 bq R).symm).hom α) →
        ∃ V : pointH R w (regDim A J),
          cyc'.Represents w hw ((eqToHom (chartLine_of_not_bd A J w bw R).symm).hom V) ∧
          ∀ hn : regDim A J = regDim A I + dimE A.lab (J \ I),
            pointTransport R u.excision c.chart w hs (regDim A J) V =
              castPt R (c.chart w) hn.symm
                (pointCross R u.leibniz (c.chart w).1 (c.chart w).2 (regDim A I)
                  (dimE A.lab (J \ I))
                  (α ⊗ₜ[R] cl R ({(c.chart w).2}ᶜ) (dimE A.lab (J \ I)) e)))
    (hn : regDim A J = regDim A I + dimE A.lab (J \ I))
    (w : A.Regular J) (hw : w ∈ K'.1) (hs : w ∈ c.chart.source) (bw : w.val ∉ A.charts.bd J)
    (q : A.Regular I) (t : E A.lab (J \ I)) (hwqt : c.chart w = (q, t)) (hqK : q ∈ K.1)
    (bq : q.val ∉ A.charts.bd I) (a : chartLine A I q R) (ha : cyc.Represents q hqK a) :
    ∃ V : pointH R w (regDim A J),
      cyc'.Represents w hw ((eqToHom (chartLine_of_not_bd A J w bw R).symm).hom V) ∧
      HEq (pointTransport R u.excision c.chart w hs (regDim A J) V)
        (pointCrossBilinear R u.leibniz q t (regDim A I) (dimE A.lab (J \ I))
          ((eqToHom (chartLine_of_not_bd A I q bq R)).hom a)
          (cl R ({t}ᶜ) (dimE A.lab (J \ I)) e)) := by
  obtain ⟨rfl, rfl⟩ : q = (c.chart w).1 ∧ t = (c.chart w).2 := by
    rw [hwqt]
    exact ⟨rfl, rfl⟩
  have ha' : cyc.Represents (c.chart w).1 hqK
      ((eqToHom (chartLine_of_not_bd A I (c.chart w).1 bq R).symm).hom
        ((eqToHom (chartLine_of_not_bd A I (c.chart w).1 bq R)).hom a)) := by
    rw [eqToHom_hh]
    exact ha
  obtain ⟨V, hV, hf⟩ := hint w hw hs bw hqK bq _ ha'
  refine ⟨V, hV, ?_⟩
  rw [hf hn]
  have cast_heq : ∀ {Y : Type} [TopologicalSpace Y] (y : Y) {k' k : ℕ} (hk : k' = k)
      (v : pointH R y k'), HEq (castPt R y hk v) v := by
    intro Y _ y k' k hk v
    subst hk
    rfl
  exact cast_heq _ _ _

/-- Injectivity of the product with a normal generator. -/
theorem inj_of_generator (l : RelativeShuffleLeibniz R) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (x : U) (y : V) (n m n' m' : ℕ) (hn : n' = n) (hm : m' = m)
    (hb : Function.Bijective (pointCross R l x y n m)) (θ : pointH R y m) (θ' : pointH R y m')
    (hθ : HEq θ' θ) (hgen : Function.Bijective fun r : R => r • θ) :
    Function.Injective fun Z : pointH R x n' => pointCrossBilinear R l x y n' m' Z θ' := by
  subst hn hm
  obtain rfl := eq_of_heq hθ
  intro Z1 Z2 h
  have h1 : pointCross R l x y n' m' ((Z1 - Z2) ⊗ₜ[R] θ') = 0 := by
    rw [TensorProduct.sub_tmul, map_sub]
    exact sub_eq_zero.mpr h
  have h2 := hb.1 (h1.trans (map_zero _).symm)
  exact sub_eq_zero.mp (tmul_generator_eq_zero R θ' hgen _ h2)

end Obs

theorem cross_zsmul_left (l : RelativeShuffleLeibniz ℤ) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (x : U) (y : V) (p q : ℕ) (k : ℤ) (a : pointH ℤ x p) (b : pointH ℤ y q) :
    pointCrossBilinear ℤ l x y p q (k • a) b = k • pointCrossBilinear ℤ l x y p q a b :=
  map_zsmul (AddMonoidHom.mk' (fun a => pointCrossBilinear ℤ l x y p q a b) (fun a a' => by
    change (pointCrossBilinear ℤ l x y p q (a + a')) b = _
    rw [map_add]
    rfl)) k a

theorem cross_zsmul_right (l : RelativeShuffleLeibniz ℤ) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (x : U) (y : V) (p q : ℕ) (k : ℤ) (a : pointH ℤ x p) (b : pointH ℤ y q) :
    pointCrossBilinear ℤ l x y p q a (k • b) = k • pointCrossBilinear ℤ l x y p q a b :=
  map_zsmul (AddMonoidHom.mk' (fun b => pointCrossBilinear ℤ l x y p q a b)
    (fun b b' => map_add _ b b')) k b

theorem zsmul_point_heq {Z : Type} [TopologicalSpace Z] {y y' : Z} (h : y = y') (n : ℕ) (k : ℤ)
    (a : pointH ℤ y n) (b : pointH ℤ y' n) (hab : HEq a b) : HEq (k • a) (k • b) := by
  subst h
  obtain rfl := eq_of_heq hab
  rfl

/-! ## The product germ at one point -/

section Core

variable (hexc : PointExcision ℤ) (l : RelativeShuffleLeibniz ℤ)

theorem negPow_smul_eq {Z : Type} [AddCommGroup Z] (k : ℕ) (x : Z) :
    negPow k x = paritySign (k : ℤ) • x := by
  unfold negPow
  rw [paritySign_nat]

theorem core_left {U₁ U₁' E U₂ U₃ U₃' F : Type} [TopologicalSpace U₁] [TopologicalSpace U₁']
    [TopologicalSpace E] [TopologicalSpace U₂] [TopologicalSpace U₃] [TopologicalSpace U₃']
    [TopologicalSpace F] [T2Space U₁'] [T2Space U₁] [T2Space E] [T2Space U₃'] [T2Space U₃]
    [T2Space F]
    (c : PartialHomeomorph U₁' (U₁ × E)) (c₃ : PartialHomeomorph U₃' (U₃ × F))
    (r : C(U₁ × U₂, U₃)) (r' : C(U₁' × U₂, U₃')) (ψ : C(E, F))
    (hr : ∀ u w, u ∈ c.source → r' (u, w) ∈ c₃.source)
    (hM : ∀ u ∈ c.source, ∀ w, c₃ (r' (u, w)) = (r ((c u).1, w), ψ (c u).2))
    (rinj : Function.Injective r) (r'inj : Function.Injective r') (ψinj : Function.Injective ψ)
    (u : U₁') (hu : u ∈ c.source) (w : U₂) (q : U₁) (t : E) (hq : c u = (q, t))
    (a m b : ℕ) (V₁ : pointH ℤ u (a + m)) (β : pointH ℤ w b) (V₃ : pointH ℤ (r' (u, w)) (a + b + m))
    (α : pointH ℤ q a) (γ : pointH ℤ (r (q, w)) (a + b)) (η : pointH ℤ t m)
    (θ : pointH ℤ (ψ t) m) (s σ : ℤ) (hs : s * s = 1)
    (T1 : HEq (pointTransport ℤ hexc c u hu (a + m) V₁) (pointCrossBilinear ℤ l q t a m α η))
    (T3 : HEq (pointTransport ℤ hexc c₃ (r' (u, w)) (hr u w hu) (a + b + m) V₃)
      (pointCrossBilinear ℤ l (r (q, w)) (ψ t) (a + b) m γ θ))
    (hg : Set.MapsTo ψ {t}ᶜ {ψ t}ᶜ) (Θ : negPow (m * b) (pointMap ℤ t (ψ t) m ψ hg η) = s • θ)
    (hf : Set.MapsTo r {(q, w)}ᶜ {r (q, w)}ᶜ) (hf' : Set.MapsTo r' {(u, w)}ᶜ {r' (u, w)}ᶜ)
    (X : pointH ℤ (r (q, w)) (a + b))
    (hX : X = pointMap ℤ (q, w) (r (q, w)) (a + b) r hf (pointCrossBilinear ℤ l q w a b α β)) :
    (X = σ • γ → HEq (pointMap ℤ (u, w) (r' (u, w)) (a + m + b) r' hf'
        (pointCrossBilinear ℤ l u w (a + m) b V₁ β)) ((s * σ) • V₃)) ∧
    (Function.Injective (fun Z : pointH ℤ (r (q, w)) (a + b) =>
        pointCrossBilinear ℤ l (r (q, w)) (ψ t) (a + b) m Z θ) →
      HEq (pointMap ℤ (u, w) (r' (u, w)) (a + m + b) r' hf'
        (pointCrossBilinear ℤ l u w (a + m) b V₁ β)) ((s * σ) • V₃) → X = σ • γ) := by
  obtain ⟨M, hMdef⟩ : ∃ M : C((U₁ × E) × U₂, U₃ × F), ∀ x, M x = (r (x.1.1, x.2), ψ x.1.2) :=
    ⟨⟨fun x => (r (x.1.1, x.2), ψ x.1.2),
      (r.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)).prod_mk
        (ψ.continuous.comp (continuous_snd.comp continuous_fst))⟩, fun _ => rfl⟩
  have Minj : Function.Injective M := by
    intro x y h
    rw [hMdef, hMdef] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj (rinj h1)
    exact Prod.ext (Prod.ext h3 (ψinj h2)) h4
  have hMm : Set.MapsTo M {((q, t), w)}ᶜ {(r (q, w), ψ t)}ᶜ := by
    intro x hx h
    apply hx
    apply Minj
    rw [hMdef ((q, t), w)]
    exact h
  obtain ⟨A', hA'⟩ : ∃ A' : pointH ℤ (q, t) (a + m), A' = pointCrossBilinear ℤ l q t a m α η :=
    ⟨_, rfl⟩
  have TA : HEq (pointTransport ℤ hexc c u hu (a + m) V₁) A' := by
    rw [hA']
    exact T1
  have E1 := transport_left ℤ hexc l c c₃ r' hr M
    (fun x hx y => by rw [hM x hx y, hMdef]) u hu w (a + m) b V₁ β (q, t) hq (r (q, w), ψ t)
    (by rw [hMdef]) (r' (u, w)) rfl hf' hMm (hr u w hu) A' TA
  rw [hA'] at E1
  have X1 := exchange_left l r ψ M hMdef q t w (r (q, w)) (ψ t) hf hg hMm a m b α η β
  rw [← hX, Θ] at X1
  have E2 := E1.trans X1
  have E3 : HEq (pointTransport ℤ hexc c₃ (r' (u, w)) (hr u w hu) (a + b + m) ((s * σ) • V₃))
      (pointCrossBilinear ℤ l (r (q, w)) (ψ t) (a + b) m (s • (σ • γ)) θ) := by
    have hpt : c₃ (r' (u, w)) = (r (q, w), ψ t) := by rw [hM u hu w, hq]
    rw [map_zsmul, cross_zsmul_left, cross_zsmul_left, mul_smul]
    exact zsmul_point_heq hpt _ s _ _ (zsmul_point_heq hpt _ σ _ _ T3)
  have E4 : pointCrossBilinear ℤ l (r (q, w)) (ψ t) (a + b) m X (s • θ) =
      pointCrossBilinear ℤ l (r (q, w)) (ψ t) (a + b) m (s • X) θ := by
    rw [cross_zsmul_right, cross_zsmul_left]
  rw [E4] at E2
  have hdeg : a + m + b = a + b + m := by omega
  refine ⟨fun h => ?_, fun hinj h => ?_⟩
  · rw [h] at E2
    exact transport_heq_inj ℤ hexc c₃ (r' (u, w)) (hr u w hu) hdeg _ _ (E2.trans E3.symm)
  · have T := transport_heq ℤ hexc c₃ (r' (u, w)) (hr u w hu) hdeg _ _ h
    have key := eq_of_heq ((E2.symm.trans T).trans E3)
    have k2 := hinj key
    have k3 := congrArg (fun z => s • z) k2
    simpa only [smul_smul, hs, one_smul, ← mul_assoc, one_mul] using k3

theorem core_right {U₁ U₂ U₂' E U₃ U₃' F : Type} [TopologicalSpace U₁] [TopologicalSpace U₂]
    [TopologicalSpace U₂'] [TopologicalSpace E] [TopologicalSpace U₃] [TopologicalSpace U₃']
    [TopologicalSpace F] [T2Space U₂'] [T2Space U₂] [T2Space E] [T2Space U₃'] [T2Space U₃]
    [T2Space F]
    (c : PartialHomeomorph U₂' (U₂ × E)) (c₃ : PartialHomeomorph U₃' (U₃ × F))
    (r : C(U₁ × U₂, U₃)) (r' : C(U₁ × U₂', U₃')) (ψ : C(E, F))
    (hr : ∀ w u, u ∈ c.source → r' (w, u) ∈ c₃.source)
    (hM : ∀ u ∈ c.source, ∀ w, c₃ (r' (w, u)) = (r (w, (c u).1), ψ (c u).2))
    (rinj : Function.Injective r) (r'inj : Function.Injective r') (ψinj : Function.Injective ψ)
    (u : U₂') (hu : u ∈ c.source) (w : U₁) (q : U₂) (t : E) (hq : c u = (q, t))
    (a b m : ℕ) (α : pointH ℤ w a) (V₂ : pointH ℤ u (b + m)) (V₃ : pointH ℤ (r' (w, u)) (a + b + m))
    (β : pointH ℤ q b) (γ : pointH ℤ (r (w, q)) (a + b)) (η : pointH ℤ t m)
    (θ : pointH ℤ (ψ t) m) (s σ : ℤ) (hs : s * s = 1)
    (T2 : HEq (pointTransport ℤ hexc c u hu (b + m) V₂) (pointCrossBilinear ℤ l q t b m β η))
    (T3 : HEq (pointTransport ℤ hexc c₃ (r' (w, u)) (hr w u hu) (a + b + m) V₃)
      (pointCrossBilinear ℤ l (r (w, q)) (ψ t) (a + b) m γ θ))
    (hg : Set.MapsTo ψ {t}ᶜ {ψ t}ᶜ) (Θ : pointMap ℤ t (ψ t) m ψ hg η = s • θ)
    (hf : Set.MapsTo r {(w, q)}ᶜ {r (w, q)}ᶜ) (hf' : Set.MapsTo r' {(w, u)}ᶜ {r' (w, u)}ᶜ)
    (X : pointH ℤ (r (w, q)) (a + b))
    (hX : X = pointMap ℤ (w, q) (r (w, q)) (a + b) r hf (pointCrossBilinear ℤ l w q a b α β)) :
    (X = σ • γ → HEq (pointMap ℤ (w, u) (r' (w, u)) (a + (b + m)) r' hf'
        (pointCrossBilinear ℤ l w u a (b + m) α V₂)) ((s * σ) • V₃)) ∧
    (Function.Injective (fun Z : pointH ℤ (r (w, q)) (a + b) =>
        pointCrossBilinear ℤ l (r (w, q)) (ψ t) (a + b) m Z θ) →
      HEq (pointMap ℤ (w, u) (r' (w, u)) (a + (b + m)) r' hf'
        (pointCrossBilinear ℤ l w u a (b + m) α V₂)) ((s * σ) • V₃) → X = σ • γ) := by
  obtain ⟨M, hMdef⟩ : ∃ M : C(U₁ × (U₂ × E), U₃ × F), ∀ x, M x = (r (x.1, x.2.1), ψ x.2.2) :=
    ⟨⟨fun x => (r (x.1, x.2.1), ψ x.2.2),
      (r.continuous.comp (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).prod_mk
        (ψ.continuous.comp (continuous_snd.comp continuous_snd))⟩, fun _ => rfl⟩
  have Minj : Function.Injective M := by
    intro x y h
    rw [hMdef, hMdef] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj (rinj h1)
    exact Prod.ext h3 (Prod.ext h4 (ψinj h2))
  have hMm : Set.MapsTo M {(w, (q, t))}ᶜ {(r (w, q), ψ t)}ᶜ := by
    intro x hx h
    apply hx
    apply Minj
    rw [hMdef (w, (q, t))]
    exact h
  obtain ⟨A', hA'⟩ : ∃ A' : pointH ℤ (q, t) (b + m), A' = pointCrossBilinear ℤ l q t b m β η :=
    ⟨_, rfl⟩
  have TA : HEq (pointTransport ℤ hexc c u hu (b + m) V₂) A' := by
    rw [hA']
    exact T2
  have E1 := transport_right ℤ hexc l c c₃ r' hr M
    (fun x hx y => by rw [hM x hx y, hMdef]) u hu w a (b + m) α V₂ (q, t) hq (r (w, q), ψ t)
    (by rw [hMdef]) (r' (w, u)) rfl hf' hMm (hr w u hu) A' TA
  rw [hA'] at E1
  have X1 := exchange_right l r ψ M hMdef w q t (r (w, q)) (ψ t) hf hg hMm a b m α β η
  rw [← hX, Θ] at X1
  have E2 := E1.trans X1
  have E3 : HEq (pointTransport ℤ hexc c₃ (r' (w, u)) (hr w u hu) (a + b + m) ((s * σ) • V₃))
      (pointCrossBilinear ℤ l (r (w, q)) (ψ t) (a + b) m (s • (σ • γ)) θ) := by
    have hpt : c₃ (r' (w, u)) = (r (w, q), ψ t) := by rw [hM u hu w, hq]
    rw [map_zsmul, cross_zsmul_left, cross_zsmul_left, mul_smul]
    exact zsmul_point_heq hpt _ s _ _ (zsmul_point_heq hpt _ σ _ _ T3)
  have E4 : pointCrossBilinear ℤ l (r (w, q)) (ψ t) (a + b) m X (s • θ) =
      pointCrossBilinear ℤ l (r (w, q)) (ψ t) (a + b) m (s • X) θ := by
    rw [cross_zsmul_right, cross_zsmul_left]
  rw [E4] at E2
  have hdeg : a + (b + m) = a + b + m := by omega
  refine ⟨fun h => ?_, fun hinj h => ?_⟩
  · rw [h] at E2
    exact transport_heq_inj ℤ hexc c₃ (r' (w, u)) (hr w u hu) hdeg _ _ (E2.trans E3.symm)
  · have T := transport_heq ℤ hexc c₃ (r' (w, u)) (hr w u hu) hdeg _ _ h
    have key := eq_of_heq ((E2.symm.trans T).trans E3)
    have k2 := hinj key
    have k3 := congrArg (fun z => s • z) k2
    simpa only [smul_smul, hs, one_smul, ← mul_assoc, one_mul] using k3

end Core

/-! ## The obstruction identities -/

theorem obs_exchange_left (l : RelativeShuffleLeibniz ℤ) {E1' E1 N E2 E3' E3 N' : Type}
    [TopologicalSpace E1'] [TopologicalSpace E1] [TopologicalSpace N] [TopologicalSpace E2]
    [TopologicalSpace E3'] [TopologicalSpace E3] [TopologicalSpace N']
    (κ₁ : E1' ≃ₜ E1 × N) (κ₃ : E3' ≃ₜ E3 × N') (φ : C(E1 × E2, E3)) (φ' : C(E1' × E2, E3'))
    (ψ : C(N, N')) (h : ∀ a t b, κ₃ (φ' (κ₁.symm (a, t), b)) = (φ (a, b), ψ t))
    (o1' : E1') (o1 : E1) (oN : N) (o2 : E2) (o3' : E3') (o3 : E3) (oN' : N')
    (h1 : κ₁ o1' = (o1, oN))
    (hφ' : Set.MapsTo φ' {(o1', o2)}ᶜ {o3'}ᶜ) (hφ : Set.MapsTo φ {(o1, o2)}ᶜ {o3}ᶜ)
    (hψ : Set.MapsTo ψ {oN}ᶜ {oN'}ᶜ)
    (a m b : ℕ) (w' : pointH ℤ o1' (a + m)) (w : pointH ℤ o1 a) (η : pointH ℤ oN m)
    (w2 : pointH ℤ o2 b)
    (hk₁ : Set.MapsTo (⟨κ₁, κ₁.continuous⟩ : C(E1', E1 × N)) {o1'}ᶜ {(o1, oN)}ᶜ)
    (hk₃ : Set.MapsTo (⟨κ₃, κ₃.continuous⟩ : C(E3', E3 × N')) {o3'}ᶜ {(o3, oN')}ᶜ)
    (hA : HEq (pointMap ℤ o1' (o1, oN) (a + m) ⟨κ₁, κ₁.continuous⟩ hk₁ w')
      (pointCrossBilinear ℤ l o1 oN a m w η)) :
    HEq (pointMap ℤ o3' (o3, oN') (a + m + b) ⟨κ₃, κ₃.continuous⟩ hk₃
        (pointMap ℤ (o1', o2) o3' (a + m + b) φ' hφ'
          (pointCrossBilinear ℤ l o1' o2 (a + m) b w' w2)))
      (pointCrossBilinear ℤ l o3 oN' (a + b) m
        (pointMap ℤ (o1, o2) o3 (a + b) φ hφ (pointCrossBilinear ℤ l o1 o2 a b w w2))
        (negPow (m * b) (pointMap ℤ oN oN' m ψ hψ η))) := by
  obtain ⟨k, hk⟩ : ∃ k : C(E1 × N, E1'), ∀ x, k x = κ₁.symm x :=
    ⟨⟨κ₁.symm, κ₁.symm.continuous⟩, fun _ => rfl⟩
  have hkm : Set.MapsTo k {(o1, oN)}ᶜ {o1'}ᶜ := by
    intro x hx e
    apply hx
    rw [Set.mem_singleton_iff, hk] at e
    rw [Set.mem_singleton_iff, ← h1, ← e, κ₁.apply_symm_apply]
  obtain ⟨M, hMdef⟩ : ∃ M : C((E1 × N) × E2, E3 × N'), ∀ x, M x = (φ (x.1.1, x.2), ψ x.1.2) :=
    ⟨⟨fun x => (φ (x.1.1, x.2), ψ x.1.2),
      (φ.continuous.comp ((continuous_fst.comp continuous_fst).prod_mk continuous_snd)).prod_mk
        (ψ.continuous.comp (continuous_snd.comp continuous_fst))⟩, fun _ => rfl⟩
  have hkid : Set.MapsTo (k.prodMap (ContinuousMap.id E2)) {((o1, oN), o2)}ᶜ {(o1', o2)}ᶜ := by
    intro x hx e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp e)
    apply hx
    change k x.1 = o1' at e1
    refine Prod.ext ?_ e2
    rw [hk] at e1
    rw [← h1, ← e1, κ₁.apply_symm_apply]
  have hcomp : ∀ x, M x = (⟨κ₃, κ₃.continuous⟩ : C(E3', E3 × N'))
      (φ' (k.prodMap (ContinuousMap.id E2) x)) := by
    rintro ⟨⟨x1, x2⟩, x3⟩
    rw [hMdef]
    change _ = κ₃ (φ' (k (x1, x2), x3))
    rw [hk, h]
  have hMm : Set.MapsTo M {((o1, oN), o2)}ᶜ {(o3, oN')}ᶜ := by
    intro x hx e
    rw [Set.mem_singleton_iff, hcomp] at e
    exact hk₃ (hφ' (hkid hx)) e
  obtain ⟨A, hAdef⟩ : ∃ A : pointH ℤ (o1, oN) (a + m),
      A = pointMap ℤ o1' (o1, oN) (a + m) ⟨κ₁, κ₁.continuous⟩ hk₁ w' := ⟨_, rfl⟩
  have hw' : w' = pointMap ℤ (o1, oN) o1' (a + m) k hkm A := by
    rw [hAdef, point_map_map ℤ o1' (o1, oN) o1' _ k hk₁ hkm (ContinuousMap.id E1')
      (fun x => by
        change x = k (κ₁ x)
        rw [hk, κ₁.symm_apply_apply]) (fun _ h => h)]
    exact (point_map_id ℤ o1' _ (fun _ => rfl) _ _ w').symm
  have F1 : pointCrossBilinear ℤ l o1' o2 (a + m) b w' w2 =
      pointMap ℤ ((o1, oN), o2) (o1', o2) (a + m + b) (k.prodMap (ContinuousMap.id E2)) hkid
        (pointCrossBilinear ℤ l (o1, oN) o2 (a + m) b A w2) := by
    rw [cross_natural ℤ l (o1, oN) o2 o1' o2 k (ContinuousMap.id E2) hkm (fun _ h => h)
      (k.prodMap (ContinuousMap.id E2)) (fun _ => rfl) hkid (a + m) b A w2,
      point_map_id ℤ o2 (ContinuousMap.id E2) (fun _ => rfl), ← hw']
  have F2 : pointMap ℤ o3' (o3, oN') (a + m + b) ⟨κ₃, κ₃.continuous⟩ hk₃
      (pointMap ℤ (o1', o2) o3' (a + m + b) φ' hφ'
        (pointCrossBilinear ℤ l o1' o2 (a + m) b w' w2)) =
      pointMap ℤ ((o1, oN), o2) (o3, oN') (a + m + b) M hMm
        (pointCrossBilinear ℤ l (o1, oN) o2 (a + m) b A w2) := by
    rw [F1, point_map_map ℤ ((o1, oN), o2) (o1', o2) o3' _ φ' hkid hφ'
      (φ'.comp (k.prodMap (ContinuousMap.id E2))) (fun _ => rfl) (hφ'.comp hkid),
      point_map_map ℤ ((o1, oN), o2) o3' (o3, oN') _ _ (hφ'.comp hkid) hk₃ M hcomp hMm]
  rw [F2]
  have hA2 : A = pointCrossBilinear ℤ l o1 oN a m w η := eq_of_heq (by rw [hAdef]; exact hA)
  rw [hA2]
  exact exchange_left l φ ψ M hMdef o1 oN o2 o3 oN' hφ hψ hMm a m b w η w2

theorem obs_exchange_right (l : RelativeShuffleLeibniz ℤ) {E1 E2' E2 N E3' E3 N' : Type}
    [TopologicalSpace E1] [TopologicalSpace E2'] [TopologicalSpace E2] [TopologicalSpace N]
    [TopologicalSpace E3'] [TopologicalSpace E3] [TopologicalSpace N']
    (κ₂ : E2' ≃ₜ E2 × N) (κ₃ : E3' ≃ₜ E3 × N') (φ : C(E1 × E2, E3)) (φ' : C(E1 × E2', E3'))
    (ψ : C(N, N')) (h : ∀ a b t, κ₃ (φ' (a, κ₂.symm (b, t))) = (φ (a, b), ψ t))
    (o1 : E1) (o2' : E2') (o2 : E2) (oN : N) (o3' : E3') (o3 : E3) (oN' : N')
    (h2 : κ₂ o2' = (o2, oN))
    (hφ' : Set.MapsTo φ' {(o1, o2')}ᶜ {o3'}ᶜ) (hφ : Set.MapsTo φ {(o1, o2)}ᶜ {o3}ᶜ)
    (hψ : Set.MapsTo ψ {oN}ᶜ {oN'}ᶜ)
    (a b m : ℕ) (w1 : pointH ℤ o1 a) (w' : pointH ℤ o2' (b + m)) (w : pointH ℤ o2 b)
    (η : pointH ℤ oN m)
    (hk₂ : Set.MapsTo (⟨κ₂, κ₂.continuous⟩ : C(E2', E2 × N)) {o2'}ᶜ {(o2, oN)}ᶜ)
    (hk₃ : Set.MapsTo (⟨κ₃, κ₃.continuous⟩ : C(E3', E3 × N')) {o3'}ᶜ {(o3, oN')}ᶜ)
    (hA : HEq (pointMap ℤ o2' (o2, oN) (b + m) ⟨κ₂, κ₂.continuous⟩ hk₂ w')
      (pointCrossBilinear ℤ l o2 oN b m w η)) :
    HEq (pointMap ℤ o3' (o3, oN') (a + (b + m)) ⟨κ₃, κ₃.continuous⟩ hk₃
        (pointMap ℤ (o1, o2') o3' (a + (b + m)) φ' hφ'
          (pointCrossBilinear ℤ l o1 o2' a (b + m) w1 w')))
      (pointCrossBilinear ℤ l o3 oN' (a + b) m
        (pointMap ℤ (o1, o2) o3 (a + b) φ hφ (pointCrossBilinear ℤ l o1 o2 a b w1 w))
        (pointMap ℤ oN oN' m ψ hψ η)) := by
  obtain ⟨k, hk⟩ : ∃ k : C(E2 × N, E2'), ∀ x, k x = κ₂.symm x :=
    ⟨⟨κ₂.symm, κ₂.symm.continuous⟩, fun _ => rfl⟩
  have hkm : Set.MapsTo k {(o2, oN)}ᶜ {o2'}ᶜ := by
    intro x hx e
    apply hx
    rw [Set.mem_singleton_iff, hk] at e
    rw [Set.mem_singleton_iff, ← h2, ← e, κ₂.apply_symm_apply]
  obtain ⟨M, hMdef⟩ : ∃ M : C(E1 × (E2 × N), E3 × N'), ∀ x, M x = (φ (x.1, x.2.1), ψ x.2.2) :=
    ⟨⟨fun x => (φ (x.1, x.2.1), ψ x.2.2),
      (φ.continuous.comp (continuous_fst.prod_mk (continuous_fst.comp continuous_snd))).prod_mk
        (ψ.continuous.comp (continuous_snd.comp continuous_snd))⟩, fun _ => rfl⟩
  have hkid : Set.MapsTo ((ContinuousMap.id E1).prodMap k) {(o1, (o2, oN))}ᶜ {(o1, o2')}ᶜ := by
    intro x hx e
    obtain ⟨e1, e2⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp e)
    apply hx
    change k x.2 = o2' at e2
    refine Prod.ext e1 ?_
    rw [hk] at e2
    rw [← h2, ← e2, κ₂.apply_symm_apply]
  have hcomp : ∀ x, M x = (⟨κ₃, κ₃.continuous⟩ : C(E3', E3 × N'))
      (φ' ((ContinuousMap.id E1).prodMap k x)) := by
    rintro ⟨x1, ⟨x2, x3⟩⟩
    rw [hMdef]
    change _ = κ₃ (φ' (x1, k (x2, x3)))
    rw [hk, h]
  have hMm : Set.MapsTo M {(o1, (o2, oN))}ᶜ {(o3, oN')}ᶜ := by
    intro x hx e
    rw [Set.mem_singleton_iff, hcomp] at e
    exact hk₃ (hφ' (hkid hx)) e
  obtain ⟨A, hAdef⟩ : ∃ A : pointH ℤ (o2, oN) (b + m),
      A = pointMap ℤ o2' (o2, oN) (b + m) ⟨κ₂, κ₂.continuous⟩ hk₂ w' := ⟨_, rfl⟩
  have hw' : w' = pointMap ℤ (o2, oN) o2' (b + m) k hkm A := by
    rw [hAdef, point_map_map ℤ o2' (o2, oN) o2' _ k hk₂ hkm (ContinuousMap.id E2')
      (fun x => by
        change x = k (κ₂ x)
        rw [hk, κ₂.symm_apply_apply]) (fun _ h => h)]
    exact (point_map_id ℤ o2' _ (fun _ => rfl) _ _ w').symm
  have F1 : pointCrossBilinear ℤ l o1 o2' a (b + m) w1 w' =
      pointMap ℤ (o1, (o2, oN)) (o1, o2') (a + (b + m)) ((ContinuousMap.id E1).prodMap k) hkid
        (pointCrossBilinear ℤ l o1 (o2, oN) a (b + m) w1 A) := by
    rw [cross_natural ℤ l o1 (o2, oN) o1 o2' (ContinuousMap.id E1) k (fun _ h => h) hkm
      ((ContinuousMap.id E1).prodMap k) (fun _ => rfl) hkid a (b + m) w1 A,
      point_map_id ℤ o1 (ContinuousMap.id E1) (fun _ => rfl), ← hw']
  have F2 : pointMap ℤ o3' (o3, oN') (a + (b + m)) ⟨κ₃, κ₃.continuous⟩ hk₃
      (pointMap ℤ (o1, o2') o3' (a + (b + m)) φ' hφ'
        (pointCrossBilinear ℤ l o1 o2' a (b + m) w1 w')) =
      pointMap ℤ (o1, (o2, oN)) (o3, oN') (a + (b + m)) M hMm
        (pointCrossBilinear ℤ l o1 (o2, oN) a (b + m) w1 A) := by
    rw [F1, point_map_map ℤ (o1, (o2, oN)) (o1, o2') o3' _ φ' hkid hφ'
      (φ'.comp ((ContinuousMap.id E1).prodMap k)) (fun _ => rfl) (hφ'.comp hkid),
      point_map_map ℤ (o1, (o2, oN)) o3' (o3, oN') _ _ (hφ'.comp hkid) hk₃ M hcomp hMm]
  rw [F2]
  have hA2 : A = pointCrossBilinear ℤ l o2 oN b m w η := eq_of_heq (by rw [hAdef]; exact hA)
  rw [hA2]
  exact exchange_right l φ ψ M hMdef o1 o2 oN o3 oN' hφ hψ hMm a b m w1 w η

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

end
