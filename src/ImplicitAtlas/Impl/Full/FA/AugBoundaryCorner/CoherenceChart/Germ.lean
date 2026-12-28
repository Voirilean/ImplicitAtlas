import ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart.Cross
import ImplicitAtlas.Impl.Full.FA.AugmentedCoherence.OddOmega.Unique
import ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.Basic
import ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.SameIndex

/-!
Germs of relief cycles: a cycle representing a value at a point determines the values nearby,
so the product relation `GermProd` may be checked on one choice of cycles.  Also the exchange of
the last two factors of a triple point cross product.
-/

open CategoryTheory TopologicalSpace Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.GA.Impl.ReliefStalk hiding Rel
open ImplicitAtlas.Full.GA.Impl.ReliefStalk renaming Rel → RelC
open ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafCross
open ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy (castChain)
open scoped TensorProduct

noncomputable section

set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 2000000

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

/-! ## Germs of relief cycles -/

theorem eqToHom_inj {R : Type} [CommRing R] {M N : ModuleCat.{0} R} (h : M = N) (a b : M)
    (e : (eqToHom h).hom a = (eqToHom h).hom b) : a = b := by
  subst h
  exact e

section Cycles

variable {X ι : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [DecidableEq ι] {d : ℤ}
  {A : GA.Atlas X ι d} {I : Finset ι}

theorem represents_unique {K : ImplicitAtlas.KSet (A.Regular I)} (c : GA.ReliefCycle A I ℤ K)
    (y : A.Regular I) (hy : y ∈ K.1) (a b : GA.chartLine A I y ℤ) (ha : c.Represents y hy a)
    (hb : c.Represents y hy b) : a = b := by
  unfold GA.ReliefCycle.Represents at ha hb
  by_cases h : y.val ∈ A.charts.bd I
  · rw [dif_pos h] at ha hb
    obtain ⟨h1, e1⟩ := ha
    obtain ⟨h2, e2⟩ := hb
    exact eqToHom_inj _ a b (e1.trans e2.symm)
  · rw [dif_neg h] at ha hb
    obtain ⟨h1, e1⟩ := ha
    obtain ⟨h2, e2⟩ := hb
    exact eqToHom_inj _ a b (e1.trans e2.symm)

theorem exists_value {K : ImplicitAtlas.KSet (A.Regular I)} (c : GA.ReliefCycle A I ℤ K)
    (z : A.Regular I) (hz : z ∈ K.1) : ∃ a, c.Represents z hz a := by
  obtain ⟨Φ, -, hcyc⟩ := stalkByRelief ι X d A ℤ I
  obtain ⟨U, hKU, a, ha⟩ := hcyc K c
  exact ⟨_, ha z hz⟩

theorem exists_cycle (y : A.Regular I) (v : GA.chartLine A I y ℤ) :
    ∃ K : ImplicitAtlas.KSet (A.Regular I), ∃ h : y ∈ interior K.1,
      ∃ c : GA.ReliefCycle A I ℤ K, c.Represents y (interior_subset h) v := by
  obtain ⟨Φ, hsec, -⟩ := stalkByRelief ι X d A ℤ I
  obtain ⟨U, hy, a, ha⟩ := germ_surj (GA.regularOrientation A I ℤ) y ((Φ y).inv v)
  have e : (Φ y).hom (HA.openGerm (GA.regularOrientation A I ℤ) U y hy a) = v := by
    rw [ha]
    exact (Φ y).inv_hom_id_apply v
  obtain ⟨K, hK, hKU, c, hc⟩ := hsec U a y hy
  refine ⟨K, hK, c, ?_⟩
  have h := hc y (interior_subset hK)
  rwa [e] at h

/-- Two cycles representing the same value at `y` represent the same values near `y`. -/
theorem cycles_agree {K K' : ImplicitAtlas.KSet (A.Regular I)} (c : GA.ReliefCycle A I ℤ K)
    (c' : GA.ReliefCycle A I ℤ K') (y : A.Regular I) (hy : y ∈ interior K.1)
    (hy' : y ∈ interior K'.1) (v : GA.chartLine A I y ℤ)
    (r : c.Represents y (interior_subset hy) v) (r' : c'.Represents y (interior_subset hy') v) :
    ∀ᶠ z in nhds y, ∀ (m : z ∈ K.1) (m' : z ∈ K'.1) (a a' : GA.chartLine A I z ℤ),
      c.Represents z m a → c'.Represents z m' a' → a = a' := by
  obtain ⟨Φ, -, hcyc⟩ := stalkByRelief ι X d A ℤ I
  obtain ⟨U, hKU, a, ha⟩ := hcyc K c
  obtain ⟨U', hKU', a', ha'⟩ := hcyc K' c'
  have hyK : y ∈ K.1 := interior_subset hy
  have hyK' : y ∈ K'.1 := interior_subset hy'
  have e1 : (Φ y).hom (HA.openGerm (GA.regularOrientation A I ℤ) U y (hKU hyK) a) = v :=
    represents_unique c y hyK _ _ (ha y hyK) r
  have e2 : (Φ y).hom (HA.openGerm (GA.regularOrientation A I ℤ) U' y (hKU' hyK') a') = v :=
    represents_unique c' y hyK' _ _ (ha' y hyK') r'
  have eg : HA.openGerm (GA.regularOrientation A I ℤ) U y (hKU hyK) a =
      HA.openGerm (GA.regularOrientation A I ℤ) U' y (hKU' hyK') a' :=
    (Φ y).toLinearEquiv.injective (e1.trans e2.symm)
  obtain ⟨V, hyV, hVU, hVU', e⟩ :=
    ImplicitAtlas.Impl.Full.XP.TerminalAtlas.OrientationExistence.Glue.SheafLocal.exists_res_eq_of_germ_eq
      ℤ (GA.regularOrientation A I ℤ) U U' y (hKU hyK) (hKU' hyK') a a' eg
  filter_upwards [V.2.mem_nhds hyV] with z hz
  intro m m' b b' hb hb'
  have gz : HA.openGerm (GA.regularOrientation A I ℤ) U z (hKU m) a =
      HA.openGerm (GA.regularOrientation A I ℤ) U' z (hKU' m') a' := by
    rw [← HA.openGerm_res (GA.regularOrientation A I ℤ) hVU z hz a, e,
      HA.openGerm_res (GA.regularOrientation A I ℤ) hVU' z hz a']
  have h1 := represents_unique c z m _ _ hb (ha z m)
  have h2 := represents_unique c' z m' _ _ hb' (ha' z m')
  rw [h1, h2, gz]

end Cycles

section Product

variable {X₁ X₂ X₃ ι₁ ι₂ ι₃ : Type} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
  [TopologicalSpace X₂] [CompactSpace X₂] [T2Space X₂] [TopologicalSpace X₃] [CompactSpace X₃]
  [T2Space X₃] [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃] {d₁ d₂ d₃ : ℤ}
  {A₁ : GA.Atlas X₁ ι₁ d₁} {A₂ : GA.Atlas X₂ ι₂ d₂} {A₃ : GA.Atlas X₃ ι₃ d₃}
  {I₁ : Finset ι₁} {I₂ : Finset ι₂} {I₃ : Finset ι₃}

/-- `GermProd` may be checked on one triple of cycles representing the three values. -/
theorem germProd_of_cycles (l : HA.RelativeShuffleLeibniz ℤ)
    (f : C(A₁.Regular I₁ × A₂.Regular I₂, A₃.Regular I₃))
    (y : A₁.Regular I₁) (y' : A₂.Regular I₂) (sgn : ℤ)
    (v₁ : GA.chartLine A₁ I₁ y ℤ) (v₂ : GA.chartLine A₂ I₂ y' ℤ)
    (v₃ : GA.chartLine A₃ I₃ (f (y, y')) ℤ)
    {K₁ : ImplicitAtlas.KSet (A₁.Regular I₁)} (h₁ : y ∈ interior K₁.1)
    (c₁ : GA.ReliefCycle A₁ I₁ ℤ K₁) (r₁ : c₁.Represents y (interior_subset h₁) v₁)
    {K₂ : ImplicitAtlas.KSet (A₂.Regular I₂)} (h₂ : y' ∈ interior K₂.1)
    (c₂ : GA.ReliefCycle A₂ I₂ ℤ K₂) (r₂ : c₂.Represents y' (interior_subset h₂) v₂)
    {K₃ : ImplicitAtlas.KSet (A₃.Regular I₃)} (h₃ : f (y, y') ∈ interior K₃.1)
    (c₃ : GA.ReliefCycle A₃ I₃ ℤ K₃) (r₃ : c₃.Represents (f (y, y')) (interior_subset h₃) v₃)
    (H : ∀ᶠ p in nhds (y, y'), ∀ (m₁ : p.1 ∈ K₁.1) (m₂ : p.2 ∈ K₂.1) (m₃ : f p ∈ K₃.1)
      (b₁ : p.1.val ∉ A₁.charts.bd I₁) (b₂ : p.2.val ∉ A₂.charts.bd I₂)
      (b₃ : (f p).val ∉ A₃.charts.bd I₃)
      (a₁ : GA.chartLine A₁ I₁ p.1 ℤ) (a₂ : GA.chartLine A₂ I₂ p.2 ℤ)
      (a₃ : GA.chartLine A₃ I₃ (f p) ℤ),
      c₁.Represents p.1 m₁ a₁ → c₂.Represents p.2 m₂ a₂ → c₃.Represents (f p) m₃ a₃ →
      PushesTo f p (f p)
        (HA.pointCrossBilinear ℤ l p.1 p.2 (GA.regDim A₁ I₁) (GA.regDim A₂ I₂)
          (intPart p.1 b₁ a₁) (intPart p.2 b₂ a₂))
        (sgn • intPart (f p) b₃ a₃)) :
    GermProd l f y y' sgn v₁ v₂ v₃ := by
  intro K₁' h₁' d₁ s₁ K₂' h₂' d₂ s₂ K₃' h₃' d₃ s₃
  have A1 := cycles_agree d₁ c₁ y h₁' h₁ v₁ s₁ r₁
  have A2 := cycles_agree d₂ c₂ y' h₂' h₂ v₂ s₂ r₂
  have A3 := cycles_agree d₃ c₃ (f (y, y')) h₃' h₃ v₃ s₃ r₃
  have i1 : ∀ᶠ z in nhds y, z ∈ interior K₁.1 := isOpen_interior.mem_nhds h₁
  have i2 : ∀ᶠ z in nhds y', z ∈ interior K₂.1 := isOpen_interior.mem_nhds h₂
  have i3 : ∀ᶠ z in nhds (f (y, y')), z ∈ interior K₃.1 := isOpen_interior.mem_nhds h₃
  have t1 := (continuous_fst.tendsto (y, y')).eventually (A1.and i1)
  have t2 := (continuous_snd.tendsto (y, y')).eventually (A2.and i2)
  have t3 := (f.continuous.tendsto (y, y')).eventually (A3.and i3)
  filter_upwards [H, t1, t2, t3] with p hp q1 q2 q3
  intro m₁' m₂' m₃' b₁ b₂ b₃ a₁ a₂ a₃ ha₁ ha₂ ha₃
  have m₁ : p.1 ∈ K₁.1 := interior_subset q1.2
  have m₂ : p.2 ∈ K₂.1 := interior_subset q2.2
  have m₃ : f p ∈ K₃.1 := interior_subset q3.2
  obtain ⟨a₁', ha₁'⟩ := exists_value c₁ p.1 m₁
  obtain ⟨a₂', ha₂'⟩ := exists_value c₂ p.2 m₂
  obtain ⟨a₃', ha₃'⟩ := exists_value c₃ (f p) m₃
  obtain rfl := q1.1 m₁' m₁ a₁ a₁' ha₁ ha₁'
  obtain rfl := q2.1 m₂' m₂ a₂ a₂' ha₂ ha₂'
  obtain rfl := q3.1 m₃' m₃ a₃ a₃' ha₃ ha₃'
  exact hp m₁ m₂ m₃ b₁ b₂ b₃ a₁ a₂ a₃ ha₁' ha₂' ha₃'

end Product

/-! ## Exchange of the last two factors of a triple cross product -/

theorem push_injective {V W : Type} [TopologicalSpace V] [TopologicalSpace W] (n : ℕ)
    (f : C(V, W)) (hf : Function.Injective f) : Function.Injective (push ℤ n f) := by
  have e : ∀ c : singularChain ℤ V n, push ℤ n f c =
      (Finsupp.mapDomain (fun σ : C(Pt n, V) => f.comp σ) (c : C(Pt n, V) →₀ ℤ) :
        C(Pt n, W) →₀ ℤ) := by
    refine chain_induction ℤ n ?_ ?_ ?_
    · rw [map_zero]
      exact Finsupp.mapDomain_zero.symm
    · intro x y hx hy
      rw [map_add, hx, hy]
      exact Finsupp.mapDomain_add.symm
    · intro σ a
      rw [push_single]
      exact Finsupp.mapDomain_single.symm
  intro x y h
  rw [e x, e y] at h
  exact Finsupp.mapDomain_injective (fun σ τ h => ContinuousMap.ext fun x =>
    hf (congrArg (fun k : C(Pt n, W) => k x) h)) h

theorem push_inj_heq {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {n n' : ℕ}
    (h : n = n') (f : C(V, W)) (hf : Function.Injective f) (c : singularChain ℤ V n)
    (c' : singularChain ℤ V n') (e : HEq (push ℤ n f c) (push ℤ n' f c')) : HEq c c' := by
  subst h
  exact heq_of_eq (push_injective n f hf (eq_of_heq e))

theorem castChain_heq (W : Type) [TopologicalSpace W] {m n : ℕ} (h : m = n)
    (c : singularChain ℤ W m) : HEq (castChain ℤ W h c) c := by
  subst h
  rfl

theorem push_heq {V W : Type} [TopologicalSpace V] [TopologicalSpace W] {m n : ℕ} (h : m = n)
    (f : C(V, W)) {c : singularChain ℤ V m} {c' : singularChain ℤ V n} (hc : HEq c c') :
    HEq (push ℤ m f c) (push ℤ n f c') := by
  subst h
  obtain rfl := eq_of_heq hc
  rfl

theorem shuf_heq {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {p p' q q' : ℕ}
    (hp : p = p') (hq : q = q') {a : singularChain ℤ U p} {a' : singularChain ℤ U p'}
    {b : singularChain ℤ V q} {b' : singularChain ℤ V q'} (ha : HEq a a') (hb : HEq b b') :
    HEq (HA.shuffleChain ℤ p q a b) (HA.shuffleChain ℤ p' q' a' b') := by
  subst hp hq
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hb
  rfl

theorem smul_heq' {W : Type} [TopologicalSpace W] {m n : ℕ} (h : m = n) (r : ℤ)
    {c : singularChain ℤ W m} {c' : singularChain ℤ W n} (hc : HEq c c') :
    HEq (r • c) (r • c') := by
  subst h
  obtain rfl := eq_of_heq hc
  rfl

theorem push_shuf {U U' V V' : Type} [TopologicalSpace U] [TopologicalSpace U']
    [TopologicalSpace V] [TopologicalSpace V'] (f : C(U, U')) (g : C(V, V')) (p q : ℕ)
    (a : singularChain ℤ U p) (b : singularChain ℤ V q) :
    push ℤ (p + q) (f.prodMap g) (HA.shuffleChain ℤ p q a b) =
      HA.shuffleChain ℤ p q (push ℤ p f a) (push ℤ q g b) := by
  have h := push_sh ℤ f g p q (p + q) rfl a b
  rw [sh_apply, sh_apply, map_smul] at h
  have h' := congrArg (fun z => ((-1 : ℤ) ^ (p * q)) • z) h
  have e : ((-1 : ℤ) ^ (p * q)) * ((-1) ^ (p * q)) = 1 := by
    rw [← mul_pow]
    simp
  simpa only [smul_smul, e, one_smul] using h'

/-- The chain identity behind the exchange: `(a × c) × b ↦ (-1)^{|c||b|} (a × b) × c`. -/
theorem shuf_middle {Q T P : Type} [TopologicalSpace Q] [TopologicalSpace T]
    [TopologicalSpace P] (a m b : ℕ) (c₁ : singularChain ℤ Q a) (c₂ : singularChain ℤ T m)
    (c₃ : singularChain ℤ P b) (τ : C((Q × T) × P, (Q × P) × T))
    (hτ : ∀ w, τ w = ((w.1.1, w.2), w.1.2)) :
    HEq (push ℤ (a + m + b) τ
        (HA.shuffleChain ℤ (a + m) b (HA.shuffleChain ℤ a m c₁ c₂) c₃))
      (((-1 : ℤ) ^ (m * b)) •
        HA.shuffleChain ℤ (a + b) m (HA.shuffleChain ℤ a b c₁ c₃) c₂) := by
  classical
  obtain ⟨α₁, hα₁⟩ : ∃ α : C((Q × T) × P, Q × (T × P)),
      α = ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.assocMap Q T P := ⟨_, rfl⟩
  obtain ⟨α₂, hα₂⟩ : ∃ α : C((Q × P) × T, Q × (P × T)),
      α = ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.assocMap Q P T := ⟨_, rfl⟩
  have α₂i : Function.Injective α₂ := by
    rintro ⟨⟨x1, x2⟩, x3⟩ ⟨⟨y1, y2⟩, y3⟩ h
    rw [hα₂] at h
    change (x1, (x2, x3)) = (y1, (y2, y3)) at h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have comm : α₂.comp τ =
      ((ContinuousMap.id Q).prodMap (FA.CycleProduct.swapC T P)).comp α₁ := by
    refine ContinuousMap.ext fun w => ?_
    rw [ContinuousMap.comp_apply, hτ, hα₁, hα₂]
    rfl
  have hX : push ℤ (a + m + b) α₁
      (HA.shuffleChain ℤ (a + m) b (HA.shuffleChain ℤ a m c₁ c₂) c₃) =
      castChain ℤ (Q × (T × P)) (Nat.add_assoc a m b).symm
        (HA.shuffleChain ℤ a (m + b) c₁ (HA.shuffleChain ℤ m b c₂ c₃)) := by
    rw [hα₁]
    exact ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.push_assoc_shuffle ℤ a m b c₁ c₂ c₃
  have hY : push ℤ (a + b + m) α₂
      (HA.shuffleChain ℤ (a + b) m (HA.shuffleChain ℤ a b c₁ c₃) c₂) =
      castChain ℤ (Q × (P × T)) (Nat.add_assoc a b m).symm
        (HA.shuffleChain ℤ a (b + m) c₁ (HA.shuffleChain ℤ b m c₃ c₂)) := by
    rw [hα₂]
    exact ImplicitAtlas.Impl.Full.HA.CrossAssoc.Homotopy.push_assoc_shuffle ℤ a b m c₁ c₃ c₂
  have hswap := ImplicitAtlas.Impl.Full.EQ.CanonicalLaws.Enumeration.shuffleChain_swap
    m b c₂ c₃
  obtain ⟨X, hXd⟩ : ∃ X, X = HA.shuffleChain ℤ (a + m) b (HA.shuffleChain ℤ a m c₁ c₂) c₃ :=
    ⟨_, rfl⟩
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = HA.shuffleChain ℤ (a + b) m (HA.shuffleChain ℤ a b c₁ c₃) c₂ :=
    ⟨_, rfl⟩
  rw [← hXd, ← hYd]
  rw [← hXd] at hX
  rw [← hYd] at hY
  have hdeg : a + m + b = a + b + m := by omega
  have key : HEq (push ℤ (a + m + b) α₂ (push ℤ (a + m + b) τ X))
      (((-1 : ℤ) ^ (m * b)) • push ℤ (a + b + m) α₂ Y) := by
    rw [← push_comp, comm, push_comp, hX]
    refine (push_heq (show a + m + b = a + (m + b) by omega) _
      (castChain_heq _ _ _)).trans ?_
    rw [push_shuf, push_id, hswap, map_smul]
    refine (smul_heq' (W := Q × (P × T)) (show a + (m + b) = a + b + m by omega)
      ((-1 : ℤ) ^ (m * b)) ?_)
    rw [hY]
    refine (shuf_heq (ha := HEq.rfl) rfl (Nat.add_comm m b) (castChain_heq _ _ _)).trans ?_
    exact (castChain_heq _ _ _).symm
  have key' : HEq (push ℤ (a + m + b) α₂ (push ℤ (a + m + b) τ X))
      (push ℤ (a + b + m) α₂ (((-1 : ℤ) ^ (m * b)) • Y)) := by
    rw [map_smul]
    exact key
  exact push_inj_heq hdeg α₂ α₂i _ _ key'

theorem cl_heq {Z : Type} [TopologicalSpace Z] (B : Set Z) {k k' : ℕ} (h : k = k')
    {c : singularChain ℤ Z k} {c' : singularChain ℤ Z k'} (hc : HEq c c') :
    HEq (cl ℤ B k c) (cl ℤ B k' c') := by
  subst h
  obtain rfl := eq_of_heq hc
  rfl

/-- Multiplication by `(-1)^k`, through the additive group only. -/
def negPow {M : Type} [AddCommGroup M] (k : ℕ) (x : M) : M := ((-1 : ℤ) ^ k) • x

theorem bilinear_cl (l : HA.RelativeShuffleLeibniz ℤ) {U V : Type} [TopologicalSpace U]
    [TopologicalSpace V] (u : U) (v : V) (a b : ℕ) (c₁ : singularChain ℤ U a)
    (c₂ : singularChain ℤ V b) (h₁ : RelC ℤ ({u}ᶜ : Set U) a c₁)
    (h₂ : RelC ℤ ({v}ᶜ : Set V) b c₂) :
    RelC ℤ ({(u, v)}ᶜ : Set (U × V)) (a + b) (sh ℤ a b (a + b) rfl c₁ c₂) ∧
      HA.pointCrossBilinear ℤ l u v a b (cl ℤ ({u}ᶜ) a c₁) (cl ℤ ({v}ᶜ) b c₂) =
        cl ℤ ({(u, v)}ᶜ : Set (U × V)) (a + b) (sh ℤ a b (a + b) rfl c₁ c₂) := by
  have A := pointCross_cl ℤ l u v a b c₁ c₂ h₁ h₂
  refine ⟨A.1, ?_⟩
  exact A.2

/-- `(α × η) × β ↦ (-1)^{|η||β|} (α × β) × η` under the exchange of the last two factors. -/
theorem pointCross_middle (l : HA.RelativeShuffleLeibniz ℤ) {Q T P : Type} [TopologicalSpace Q]
    [TopologicalSpace T] [TopologicalSpace P] (q : Q) (t : T) (p : P) (a m b : ℕ)
    (α : HA.pointH ℤ q a) (η : HA.pointH ℤ t m) (β : HA.pointH ℤ p b)
    (τ : C((Q × T) × P, (Q × P) × T)) (hτ : ∀ w, τ w = ((w.1.1, w.2), w.1.2))
    (hm : Set.MapsTo τ {((q, t), p)}ᶜ {((q, p), t)}ᶜ) :
    HEq (HA.pointMap ℤ ((q, t), p) ((q, p), t) (a + m + b) τ hm
        (HA.pointCrossBilinear ℤ l (q, t) p (a + m) b
          (HA.pointCrossBilinear ℤ l q t a m α η) β))
      (negPow (m * b) (HA.pointCrossBilinear ℤ l (q, p) t (a + b) m
        (HA.pointCrossBilinear ℤ l q p a b α β) η)) := by
  obtain ⟨c₁, h1, rfl⟩ := cl_surj (R := ℤ) ({q}ᶜ : Set Q) a α
  obtain ⟨c₂, h2, rfl⟩ := cl_surj (R := ℤ) ({t}ᶜ : Set T) m η
  obtain ⟨c₃, h3, rfl⟩ := cl_surj (R := ℤ) ({p}ᶜ : Set P) b β
  have A := bilinear_cl l q t a m c₁ c₂ h1 h2
  rw [A.2]
  have B := bilinear_cl l (q, t) p (a + m) b _ c₃ A.1 h3
  rw [B.2]
  have C := bilinear_cl l q p a b c₁ c₃ h1 h3
  rw [C.2]
  have D := bilinear_cl l (q, p) t (a + b) m _ c₂ C.1 h2
  rw [D.2]
  have E : HA.pointMap ℤ ((q, t), p) ((q, p), t) (a + m + b) τ hm
      (cl ℤ ({((q, t), p)}ᶜ) (a + m + b)
        (sh ℤ (a + m) b (a + m + b) rfl (sh ℤ a m (a + m) rfl c₁ c₂) c₃)) =
      cl ℤ ({((q, p), t)}ᶜ) (a + m + b) (push ℤ (a + m + b) τ
        (sh ℤ (a + m) b (a + m + b) rfl (sh ℤ a m (a + m) rfl c₁ c₂) c₃)) :=
    (pm_cl (R := ℤ) τ hm B.1).2
  have F : negPow (m * b) (cl ℤ ({((q, p), t)}ᶜ : Set ((Q × P) × T)) (a + b + m)
        (sh ℤ (a + b) m (a + b + m) rfl (sh ℤ a b (a + b) rfl c₁ c₃) c₂)) =
      cl ℤ ({((q, p), t)}ᶜ) (a + b + m) (((-1 : ℤ) ^ (m * b)) •
        sh ℤ (a + b) m (a + b + m) rfl (sh ℤ a b (a + b) rfl c₁ c₃) c₂) := by
    unfold negPow
    rw [cl_smul (R := ℤ) _ D.1]
    exact (int_smul_eq_zsmul _ _ _).symm
  rw [E, F]
  refine cl_heq _ (show a + m + b = a + b + m by omega) ?_
  have S := shuf_middle a m b c₁ c₂ c₃ τ hτ
  rw [sh_apply, sh_apply, sh_apply, sh_apply]
  simp only [map_smul, LinearMap.smul_apply]
  have hn : a + m + b = a + b + m := by omega
  refine (smul_heq' hn _ (smul_heq' hn _ S)).trans (heq_of_eq ?_)
  simp only [smul_smul]
  congr 1
  simp only [← pow_add]
  rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
  refine if_congr ?_ rfl rfl
  simp only [Nat.even_add, Nat.even_mul]
  tauto

end ImplicitAtlas.Impl.Full.FA.AugBoundaryCorner.CoherenceChart

end
