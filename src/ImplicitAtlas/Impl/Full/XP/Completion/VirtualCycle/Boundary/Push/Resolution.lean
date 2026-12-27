import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.Proof
import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.SheafImages.SheafEquivalence
import ImplicitAtlas.Impl.Full.HA.AroundKernel.Main

/-!
# The resolution of a sheaf by germs of discontinuous sections

For a family of modules `M y` let `Germs R M K` be all families modulo those vanishing near `K`.
These K-presheaves glue and restrict surjectively.  Iterating "families modulo continuous ones"
starting from the stalks of a sheaf gives a resolution by such K-presheaves.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter
open ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open ImplicitAtlas.Full.HA.CompactCech.SelfProof
open scoped Topology Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push

set_option synthInstance.maxHeartbeats 400000

variable {R : Type} [CommRing R] {Y : Type} [TopologicalSpace Y]

/-! ## Germs of families near a set -/

section Germs
variable (M : Y → Type) [∀ y, AddCommGroup (M y)] [∀ y, Module R (M y)]

/-- Families vanishing near `K`. -/
def zeroNear (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y] (M : Y → Type)
    [∀ y, AddCommGroup (M y)] [∀ y, Module R (M y)] (K : Set Y) : Submodule R (∀ y, M y) where
  carrier := {s | ∀ᶠ y in 𝓝ˢ K, s y = 0}
  zero_mem' := by
    show ∀ᶠ y in 𝓝ˢ K, (0 : M y) = 0
    exact Eventually.of_forall fun _ => rfl
  add_mem' {a b} ha hb := by
    show ∀ᶠ y in 𝓝ˢ K, a y + b y = 0
    filter_upwards [show ∀ᶠ y in 𝓝ˢ K, a y = 0 from ha,
      show ∀ᶠ y in 𝓝ˢ K, b y = 0 from hb] with y h h'
    rw [h, h', add_zero]
  smul_mem' c a ha := by
    show ∀ᶠ y in 𝓝ˢ K, c • a y = 0
    filter_upwards [show ∀ᶠ y in 𝓝ˢ K, a y = 0 from ha] with y h
    rw [h, smul_zero]

abbrev Germs (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y] (M : Y → Type)
    [∀ y, AddCommGroup (M y)] [∀ y, Module R (M y)] (K : Set Y) : Type := (∀ y, M y) ⧸ zeroNear R M K

def germOf (R : Type) [CommRing R] {Y : Type} [TopologicalSpace Y] (M : Y → Type)
    [∀ y, AddCommGroup (M y)] [∀ y, Module R (M y)] (K : Set Y) : (∀ y, M y) →ₗ[R] Germs R M K := (zeroNear R M K).mkQ

variable {M}

theorem germOf_surj (K : Set Y) : Function.Surjective (germOf R M K) :=
  Submodule.mkQ_surjective _

theorem germOf_eq_zero {K : Set Y} {s : ∀ y, M y} :
    germOf R M K s = 0 ↔ ∀ᶠ y in 𝓝ˢ K, s y = 0 :=
  Submodule.Quotient.mk_eq_zero _

theorem germOf_eq {K : Set Y} {s t : ∀ y, M y} :
    germOf R M K s = germOf R M K t ↔ ∀ᶠ y in 𝓝ˢ K, s y = t y := by
  refine (Submodule.Quotient.eq (zeroNear R M K)).trans ?_
  show (∀ᶠ y in 𝓝ˢ K, s y - t y = 0) ↔ _
  simp only [sub_eq_zero]

def germRes {K L : Set Y} (h : L ⊆ K) : Germs R M K →ₗ[R] Germs R M L :=
  (zeroNear R M K).liftQ (germOf R M L) (fun _ hs =>
    LinearMap.mem_ker.2 (germOf_eq_zero.2 (Filter.Eventually.filter_mono (nhdsSet_mono h) hs)))

theorem germRes_of {K L : Set Y} (h : L ⊆ K) (s : ∀ y, M y) :
    germRes h (germOf R M K s) = germOf R M L s := rfl

theorem germ_glue [T2Space Y] {A B : Set Y} (hA : IsCompact A) (hB : IsCompact B)
    (a b : ∀ y, M y) (h : germOf R M (A ∩ B) a = germOf R M (A ∩ B) b) :
    ∃ z : ∀ y, M y, germOf R M A z = germOf R M A a ∧ germOf R M B z = germOf R M B b := by
  obtain ⟨W, hW, hAB, hab⟩ := eventually_nhdsSet_iff_exists.1 (germOf_eq.1 h)
  have hd : Disjoint (A \ W) (B \ W) :=
    Set.disjoint_left.2 fun y hy hy' => hy.2 (hAB ⟨hy.1, hy'.1⟩)
  obtain ⟨P, Q, hP, hQ, hAP, hBQ, hPQ⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hA.diff hW) (hB.diff hW) hd
  refine ⟨fun y => if y ∈ Q then b y else a y, ?_, ?_⟩
  · refine germOf_eq.2 (eventually_nhdsSet_iff_exists.2 ⟨W ∪ P, hW.union hP, fun y hy => ?_,
      fun y hy => ?_⟩)
    · by_cases h' : y ∈ W
      · exact Or.inl h'
      · exact Or.inr (hAP ⟨hy, h'⟩)
    · by_cases hq : y ∈ Q
      · rw [if_pos hq]
        exact (hab y (hy.resolve_right fun hp => Set.disjoint_left.1 hPQ hp hq)).symm
      · rw [if_neg hq]
  · refine germOf_eq.2 (eventually_nhdsSet_iff_exists.2 ⟨W ∪ Q, hW.union hQ, fun y hy => ?_,
      fun y hy => ?_⟩)
    · by_cases h' : y ∈ W
      · exact Or.inl h'
      · exact Or.inr (hBQ ⟨hy, h'⟩)
    · by_cases hq : y ∈ Q
      · rw [if_pos hq]
      · rw [if_neg hq]
        exact hab y (hy.resolve_right hq)

end Germs

/-! ## Levels of the resolution -/

variable (R Y) in
/-- Stalks `M y` together with the families regarded as continuous at each point. -/
structure Level where
  M : Y → Type
  [acg : ∀ y, AddCommGroup (M y)]
  [mdl : ∀ y, Module R (M y)]
  S : Y → Submodule R (∀ y, M y)
  vanish : ∀ x : Y, zeroNear R M {x} ≤ S x

attribute [instance] Level.acg Level.mdl

abbrev Level.nextM (L : Level R Y) (x : Y) : Type := (∀ y, L.M y) ⧸ L.S x

/-- The classes of one global family, pointwise. -/
def Level.project (L : Level R Y) : (∀ y, L.M y) →ₗ[R] (∀ y, L.nextM y) :=
  LinearMap.pi fun y => (L.S y).mkQ

/-- Families of classes which near `x` come from one global family. -/
def Level.nextS (L : Level R Y) (x : Y) : Submodule R (∀ y, L.nextM y) :=
  (LinearMap.range (germOf R L.nextM {x} ∘ₗ L.project)).comap (germOf R L.nextM {x})

/-- The quotient of discontinuous families by continuous ones. -/
def Level.next (L : Level R Y) : Level R Y where
  M := L.nextM
  S := L.nextS
  vanish x t ht := by
    show germOf R L.nextM {x} t ∈ LinearMap.range _
    rw [(germOf_eq_zero (R := R)).2 ht]
    exact zero_mem _

theorem Level.mem_next_S (L : Level R Y) (x : Y) (t : ∀ y, L.nextM y) :
    t ∈ L.nextS x ↔ ∃ s : ∀ y, L.M y, ∀ᶠ y in 𝓝 x, L.project s y = t y := by
  show germOf R L.nextM {x} t ∈ LinearMap.range _ ↔ _
  refine exists_congr fun s => ?_
  rw [LinearMap.comp_apply, germOf_eq, nhdsSet_singleton]

def Level.diff (L : Level R Y) (K : Set Y) : Germs R L.M K →ₗ[R] Germs R L.next.M K :=
  (zeroNear R L.M K).liftQ (germOf R L.nextM K ∘ₗ L.project) (by
    intro s hs
    show germOf R L.nextM K (L.project s) = 0
    refine (germOf_eq_zero (R := R)).2 ?_
    obtain ⟨U, hU, hKU, h⟩ :=
      eventually_nhdsSet_iff_exists.1 (show ∀ᶠ y in 𝓝ˢ K, s y = 0 from hs)
    refine eventually_nhdsSet_iff_exists.2 ⟨U, hU, hKU, fun y hy => ?_⟩
    refine (Submodule.Quotient.mk_eq_zero (L.S y)).2 (L.vanish y ?_)
    show ∀ᶠ z in 𝓝ˢ {y}, s z = 0
    rw [nhdsSet_singleton]
    exact Filter.eventually_of_mem (hU.mem_nhds hy) h)

theorem Level.diff_of (L : Level R Y) (K : Set Y) (s : ∀ y, L.M y) :
    L.diff K (germOf R L.M K s) = germOf R L.nextM K (L.project s) := rfl

theorem Level.diff_diff (L : Level R Y) (K : Set Y) (x : Germs R L.M K) :
    L.next.diff K (L.diff K x) = 0 := by
  obtain ⟨s, rfl⟩ := germOf_surj (R := R) K x
  show germOf R L.next.nextM K (L.next.project (L.project s)) = 0
  refine (germOf_eq_zero (R := R)).2 (Eventually.of_forall fun y => ?_)
  exact (Submodule.Quotient.mk_eq_zero (L.nextS y)).2
    ((L.mem_next_S y _).2 ⟨s, Eventually.of_forall fun _ => rfl⟩)

theorem Level.cocycle_rep (L : Level R Y) (p : Y) (x : Germs R L.M {p}) (h : L.diff {p} x = 0) :
    ∃ s ∈ L.S p, germOf R L.M {p} s = x := by
  obtain ⟨s, rfl⟩ := germOf_surj (R := R) _ x
  have h' : ∀ᶠ y in 𝓝ˢ {p}, L.project s y = 0 := (germOf_eq_zero (R := R)).1 h
  rw [nhdsSet_singleton] at h'
  exact ⟨s, (Submodule.Quotient.mk_eq_zero (L.S p)).1 h'.self_of_nhds, rfl⟩

theorem Level.exact_next (L : Level R Y) (p : Y) (x : Germs R L.next.M {p})
    (h : L.next.diff {p} x = 0) : ∃ w : Germs R L.M {p}, L.diff {p} w = x := by
  obtain ⟨t, ht, rfl⟩ := L.next.cocycle_rep p x h
  obtain ⟨s, hs⟩ := (L.mem_next_S p t).1 ht
  refine ⟨germOf R L.M {p} s, ?_⟩
  show germOf R L.nextM {p} (L.project s) = germOf R L.nextM {p} t
  refine (germOf_eq (R := R)).2 ?_
  rw [nhdsSet_singleton]
  exact hs

def lv (L₀ : Level R Y) : ℕ → Level R Y
  | 0 => L₀
  | n+1 => (lv L₀ n).next

/-! ## The complex of K-presheaves -/

section Complex
variable (L₀ : Level R Y)

def obX (K : Set Y) : ℤ → ModuleCat.{0} R
  | .ofNat n => ModuleCat.of R (Germs R (lv L₀ n).M K)
  | .negSucc _ => ModuleCat.of R PUnit

def obd (K : Set Y) : ∀ i : ℤ, obX L₀ K i ⟶ obX L₀ K (i+1)
  | .ofNat n => ModuleCat.ofHom ((lv L₀ n).diff K)
  | .negSucc _ => 0

theorem obd_obd (K : Set Y) : ∀ i : ℤ, obd L₀ K i ≫ obd L₀ K (i+1) = 0
  | .ofNat n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact (lv L₀ n).diff_diff K x
  | .negSucc _ => zero_comp

def cpx (K : Set Y) : CochainComplex (ModuleCat.{0} R) ℤ :=
  CochainComplex.of (obX L₀ K) (obd L₀ K) (obd_obd L₀ K)

theorem cpx_d (K : Set Y) (i : ℤ) : (cpx L₀ K).d i (i+1) = obd L₀ K i :=
  CochainComplex.of_d _ _ _ _

def resX {K K' : Set Y} (h : K' ⊆ K) : ∀ i : ℤ, obX L₀ K i ⟶ obX L₀ K' i
  | .ofNat _ => ModuleCat.ofHom (germRes h)
  | .negSucc _ => 0

theorem resX_comm {K K' : Set Y} (h : K' ⊆ K) :
    ∀ i : ℤ, resX L₀ h i ≫ obd L₀ K' i = obd L₀ K i ≫ resX L₀ h (i+1)
  | .ofNat n => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨s, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) K x
      rfl
  | .negSucc _ => by simp only [resX, obd, zero_comp]

theorem obX_neg (K : Set Y) (i : ℤ) (hi : i < 0) : Subsingleton (obX L₀ K i) := by
  cases i with
  | ofNat n => exact absurd hi (not_lt.2 (Int.ofNat_nonneg n))
  | negSucc n => exact inferInstanceAs (Subsingleton PUnit)

def germComplex : KComplex R Y where
  obj K := cpx L₀ K.1
  res K K' h := CochainComplex.ofHom (obX L₀ K.1) (obd L₀ K.1) (obd_obd L₀ K.1)
    (obX L₀ K'.1) (obd L₀ K'.1) (obd_obd L₀ K'.1) (resX L₀ h) (resX_comm L₀ h)
  res_id K := HomologicalComplex.hom_ext _ _ fun i => by
    show resX L₀ _ i = 𝟙 (obX L₀ K.1 i)
    cases i with
    | ofNat n =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨s, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) K.1 x
      rfl
    | negSucc n =>
      haveI := obX_neg L₀ K.1 (Int.negSucc n) (Int.negSucc_lt_zero n)
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim _ _
  res_comp K K' K'' h g := HomologicalComplex.hom_ext _ _ fun i => by
    show resX L₀ h i ≫ resX L₀ g i = resX L₀ (g.trans h) i
    cases i with
    | ofNat n =>
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      obtain ⟨s, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) K.1 x
      rfl
    | negSucc n =>
      haveI := obX_neg L₀ K''.1 (Int.negSucc n) (Int.negSucc_lt_zero n)
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact Subsingleton.elim _ _

theorem germComplex_res_surj (K K' : KSet Y) (h : K'.1 ⊆ K.1) (i : ℤ) :
    Function.Surjective (((germComplex L₀).res K K' h).f i) := by
  show Function.Surjective (resX L₀ h i)
  cases i with
  | ofNat n =>
    intro y
    obtain ⟨s, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) K'.1 y
    exact ⟨germOf R _ K.1 s, rfl⟩
  | negSucc n =>
    haveI := obX_neg L₀ K'.1 (Int.negSucc n) (Int.negSucc_lt_zero n)
    exact fun y => ⟨0, Subsingleton.elim _ _⟩

end Complex

/-! ## Element-level criteria for the descent conditions -/

theorem comm_apply' {K L : CochainComplex (ModuleCat.{0} R) ℤ} (f : K ⟶ L) (i j : ℤ)
    (x : K.X i) : L.d i j (f.f i x) = f.f j (K.d i j x) :=
  congrArg (fun g : K.X i ⟶ L.X j => g.hom x) (f.comm i j)

theorem res_res' (G : KComplex R Y) (K K' K'' : KSet Y) (h : K'.1 ⊆ K.1) (g : K''.1 ⊆ K'.1)
    (i : ℤ) (x : (G.obj K).X i) :
    (G.res K' K'' g).f i ((G.res K K' h).f i x) = (G.res K K'' (g.trans h)).f i x :=
  congrArg (fun φ : G.obj K ⟶ G.obj K'' => φ.f i x) (G.res_comp K K' K'' h g)

theorem homology_subsingleton (C : CochainComplex (ModuleCat.{0} R) ℤ) (i : ℤ)
    [Subsingleton (C.X i)] : Subsingleton (C.homology i) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a', rfl⟩ := homologyπ_surj i a
  obtain ⟨b', rfl⟩ := homologyπ_surj i b
  rw [iCycles_inj i (Subsingleton.elim ((C.iCycles i).hom a') ((C.iCycles i).hom b'))]

/-- Continuity and vanishing conditions on elements of a complex of K-presheaves. -/
structure Nice (G : KComplex R Y) : Prop where
  empty : ∀ i : ℤ, Subsingleton ((G.obj ⟨∅, isCompact_empty⟩).X i)
  low : ∀ (K : KSet Y) (i : ℤ), i < 0 → Subsingleton ((G.obj K).X i)
  surj : ∀ (K : KSet Y) (i : ℤ) (a : (G.obj K).X i), ∃ L : KSet Y, ∃ (_ : K.1 ⊆ interior L.1)
    (h : K.1 ⊆ L.1) (b : (G.obj L).X i), (G.res L K h).f i b = a
  inj : ∀ (K L : KSet Y), K.1 ⊆ interior L.1 → ∀ (h : K.1 ⊆ L.1) (i : ℤ) (b : (G.obj L).X i),
    (G.res L K h).f i b = 0 → ∃ N : KSet Y, ∃ (_ : K.1 ⊆ interior N.1) (g : N.1 ⊆ L.1),
      (G.res L N g).f i b = 0

theorem Nice.emptyDescent {G : KComplex R Y} (hG : Nice G) : emptyDescent G := by
  intro q z _
  haveI := hG.empty q
  exact ⟨0, Subsingleton.elim _ _⟩

theorem Nice.lowerVanishing {G : KComplex R Y} (hG : Nice G) : lowerVanishing G := by
  refine ⟨0, fun K i hi => ?_⟩
  haveI := hG.low K i hi
  exact homology_subsingleton _ _

theorem Nice.compactContinuity [T2Space Y] {G : KComplex R Y} (hG : Nice G) :
    compactContinuity G := by
  intro K i
  constructor
  · intro a
    obtain ⟨z, hz, rfl⟩ := exists_mkCyc i (i+1) rfl a
    obtain ⟨L, hKL, hsub, b, hb⟩ := hG.surj K i z
    have hdb : (G.res L K hsub).f (i+1) ((G.obj L).d i (i+1) b) = 0 := by
      rw [← comm_apply', hb, hz]
    obtain ⟨N, hKN, hNL, hN⟩ := hG.inj K L hKL hsub (i+1) _ hdb
    have hKNs : K.1 ⊆ N.1 := hKN.trans interior_subset
    have hc : (G.obj N).d i (i+1) ((G.res L N hNL).f i b) = 0 := by
      rw [comm_apply', hN]
    refine ⟨N, hKN, hKNs, (G.obj N).homologyπ i (mkCyc i (i+1) rfl _ hc), ?_⟩
    show HomologicalComplex.homologyMap (G.res N K hKNs) i _ = _
    refine (homologyMap_mkCyc _ i (i+1) rfl _ hc).trans ?_
    congr 1
    apply iCycles_inj i
    rw [iCycles_mkCyc, iCycles_mkCyc, res_res']
    exact hb
  · intro L hKL h b hb
    obtain ⟨y, hy, rfl⟩ := exists_mkCyc i (i+1) rfl b
    have hb' := (homologyMap_mkCyc (G.res L K h) i (i+1) rfl y hy).symm.trans hb
    rw [homologyπ_eq_zero_iff (i-1) i (by ring)] at hb'
    obtain ⟨c, hc⟩ := hb'
    rw [iCycles_mkCyc] at hc
    obtain ⟨N, hKN, hsubN, c', hc'⟩ := hG.surj K (i-1) c
    let P : KSet Y := ⟨L.1 ∩ N.1, L.2.inter N.2⟩
    have hKP : K.1 ⊆ interior P.1 := by
      show K.1 ⊆ interior (L.1 ∩ N.1)
      rw [interior_inter]
      exact Set.subset_inter hKL hKN
    have hKPs : K.1 ⊆ P.1 := hKP.trans interior_subset
    have hPL : P.1 ⊆ L.1 := Set.inter_subset_left
    have hPN : P.1 ⊆ N.1 := Set.inter_subset_right
    have he : (G.res P K hKPs).f i ((G.res L P hPL).f i y
        - (G.obj P).d (i-1) i ((G.res N P hPN).f (i-1) c')) = 0 := by
      rw [map_sub, ← comm_apply', res_res', res_res', hc', ← hc, sub_self]
    obtain ⟨Q, hKQ, hQP, hQ⟩ := hG.inj K P hKP hKPs i _ he
    refine ⟨Q, hKQ, hQP.trans hPL, ?_⟩
    show HomologicalComplex.homologyMap (G.res L Q _) i _ = 0
    refine (homologyMap_mkCyc _ i (i+1) rfl y hy).trans ?_
    rw [homologyπ_eq_zero_iff (i-1) i (by ring)]
    refine ⟨(G.res N Q (hQP.trans hPN)).f (i-1) c', ?_⟩
    rw [iCycles_mkCyc]
    rw [map_sub, ← comm_apply', res_res', res_res', sub_eq_zero] at hQ
    exact hQ

theorem mvDescent_of_elements (G : KComplex R Y)
    (surj : ∀ (K L : KSet Y) (h : L.1 ⊆ K.1) (i : ℤ), Function.Surjective ((G.res K L h).f i))
    (glue : ∀ (A B U I : KSet Y) (_ : U.1 = A.1 ∪ B.1) (_ : I.1 = A.1 ∩ B.1)
      (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (ia : I.1 ⊆ A.1) (ib : I.1 ⊆ B.1) (i : ℤ)
      (a : (G.obj A).X i) (b : (G.obj B).X i), (G.res A I ia).f i a = (G.res B I ib).f i b →
      ∃ y : (G.obj U).X i, (G.res U A ha).f i y = a ∧ (G.res U B hb).f i y = b)
    (uniq : ∀ (A B U : KSet Y) (_ : U.1 = A.1 ∪ B.1) (ha : A.1 ⊆ U.1) (hb : B.1 ⊆ U.1) (i : ℤ)
      (y y' : (G.obj U).X i), (G.res U A ha).f i y = (G.res U A ha).f i y' →
      (G.res U B hb).f i y = (G.res U B hb).f i y' → y = y') : mvDescent G := by
  intro A B U I hU hI ha hb ia ib n z a b t _ haz hbz ht
  obtain ⟨u, hu⟩ := surj A I ia (n-2) t
  have hab : (G.res A I ia).f (n-1) (a + (G.obj A).d (n-2) (n-1) u)
      = (G.res B I ib).f (n-1) b := by
    rw [map_add, ← comm_apply', hu, ← sub_eq_zero, ← ht]
    abel
  obtain ⟨y, hyA, hyB⟩ := glue A B U I hU hI ha hb ia ib (n-1) _ _ hab
  have hdd : (G.obj A).d (n-1) n ((G.obj A).d (n-2) (n-1) u) = 0 :=
    congrArg (fun g : (G.obj A).X (n-2) ⟶ (G.obj A).X n => g.hom u)
      ((G.obj A).d_comp_d (n-2) (n-1) n)
  have hdy : (G.obj U).d (n-1) n y = z := by
    refine uniq A B U hU ha hb n _ _ ?_ ?_
    · rw [← comm_apply', hyA, map_add, hdd, add_zero, haz]
    · rw [← comm_apply', hyB, hbz]
  refine ⟨y, u, 0, 0, hdy, ?_, ?_, ?_⟩
  · rw [hyA]
    exact add_sub_cancel_right _ _
  · rw [hyB, map_zero, sub_zero]
  · rw [hu, map_zero, map_zero, sub_zero, add_zero]

/-! ## The germ complex satisfies the descent conditions -/

section GermDescent
variable (L₀ : Level R Y)

theorem germComplex_nice [T2Space Y] [CompactSpace Y] : Nice (germComplex L₀) where
  empty i := by
    cases i with
    | ofNat n =>
      show Subsingleton (Germs R (lv L₀ n).M (∅ : Set Y))
      refine ⟨fun a b => ?_⟩
      obtain ⟨s, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) (∅ : Set Y) a
      obtain ⟨t, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) (∅ : Set Y) b
      refine germOf_eq.2 ?_
      rw [nhdsSet_empty]
      exact Filter.eventually_bot
    | negSucc n => exact obX_neg L₀ _ _ (Int.negSucc_lt_zero n)
  low K i hi := obX_neg L₀ K.1 i hi
  surj K i a := by
    have h : K.1 ⊆ Set.univ := Set.subset_univ _
    obtain ⟨b, hb⟩ := germComplex_res_surj L₀ ⟨Set.univ, isCompact_univ⟩ K h i a
    exact ⟨⟨Set.univ, isCompact_univ⟩, by simp only [interior_univ, Set.subset_univ], h, b, hb⟩
  inj K L hKL h i b hb := by
    cases i with
    | ofNat n =>
      obtain ⟨s, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) L.1 b
      have hs : germOf R (lv L₀ n).M K.1 s = 0 := hb
      obtain ⟨V, hV, hKV, h0⟩ := eventually_nhdsSet_iff_exists.1 (germOf_eq_zero.1 hs)
      obtain ⟨N, hN, hKN, hNV⟩ := exists_compact_between K.2 (hV.inter isOpen_interior)
        (Set.subset_inter hKV hKL)
      refine ⟨⟨N, hN⟩, hKN, fun y hy => interior_subset (hNV hy).2, ?_⟩
      show germOf R (lv L₀ n).M N s = 0
      exact germOf_eq_zero.2 (eventually_nhdsSet_iff_exists.2
        ⟨V, hV, fun y hy => (hNV hy).1, h0⟩)
    | negSucc n =>
      haveI := obX_neg L₀ L.1 (Int.negSucc n) (Int.negSucc_lt_zero n)
      refine ⟨L, hKL, subset_rfl, ?_⟩
      have : b = 0 := Subsingleton.elim (α := obX L₀ L.1 (Int.negSucc n)) _ _
      rw [this, map_zero]

theorem germComplex_mv [T2Space Y] : mvDescent (germComplex L₀) := by
  refine mvDescent_of_elements _ (germComplex_res_surj L₀) ?_ ?_
  · intro A B U I _ hI ha hb ia ib i a b hab
    cases i with
    | ofNat n =>
      obtain ⟨s, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) A.1 a
      obtain ⟨t, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) B.1 b
      have h : germOf R (lv L₀ n).M I.1 s = germOf R (lv L₀ n).M I.1 t := hab
      rw [hI] at h
      obtain ⟨z, hzA, hzB⟩ := germ_glue A.2 B.2 s t h
      exact ⟨germOf R (lv L₀ n).M U.1 z, hzA, hzB⟩
    | negSucc n =>
      haveI := obX_neg L₀ A.1 (Int.negSucc n) (Int.negSucc_lt_zero n)
      haveI := obX_neg L₀ B.1 (Int.negSucc n) (Int.negSucc_lt_zero n)
      exact ⟨0, Subsingleton.elim (α := obX L₀ A.1 (Int.negSucc n)) _ _,
        Subsingleton.elim (α := obX L₀ B.1 (Int.negSucc n)) _ _⟩
  · intro A B U hU ha hb i y y' hA hB
    cases i with
    | ofNat n =>
      obtain ⟨s, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) U.1 y
      obtain ⟨t, rfl⟩ := germOf_surj (R := R) (M := (lv L₀ n).M) U.1 y'
      have h1 : germOf R (lv L₀ n).M A.1 s = germOf R (lv L₀ n).M A.1 t := hA
      have h2 : germOf R (lv L₀ n).M B.1 s = germOf R (lv L₀ n).M B.1 t := hB
      show germOf R (lv L₀ n).M U.1 s = germOf R (lv L₀ n).M U.1 t
      refine germOf_eq.2 ?_
      rw [hU, nhdsSet_union]
      exact Filter.eventually_sup.2 ⟨germOf_eq.1 h1, germOf_eq.1 h2⟩
    | negSucc n =>
      haveI := obX_neg L₀ U.1 (Int.negSucc n) (Int.negSucc_lt_zero n)
      exact Subsingleton.elim (α := obX L₀ U.1 (Int.negSucc n)) _ _

end GermDescent

/-! ## The sheaf placed in degree zero -/

theorem module_nice [T2Space Y] [CompactSpace Y] (G : CompactModule R Y) (h0 : shKOne G)
    (hs : ∀ (K : KSet Y) (a : G.obj K), ∃ L : KSet Y, ∃ (_ : K.1 ⊆ interior L.1)
      (h : K.1 ⊆ L.1) (b : G.obj L), G.res L K h b = a)
    (hi : ∀ (K L : KSet Y), K.1 ⊆ interior L.1 → ∀ (h : K.1 ⊆ L.1) (b : G.obj L),
      G.res L K h b = 0 → ∃ N : KSet Y, ∃ (_ : K.1 ⊆ interior N.1) (g : N.1 ⊆ L.1),
        G.res L N g b = 0) : Nice (moduleKComplex G) := by
  have zero : ∀ (K : KSet Y) (i : ℤ), i ≠ 0 → Subsingleton (((moduleKComplex G).obj K).X i) := by
    intro K i hi'
    refine ⟨fun a b => ?_⟩
    rw [NormLongExact.single_eq_zero G K i hi' a, NormLongExact.single_eq_zero G K i hi' b]
  let e : ∀ K : KSet Y, ((moduleKComplex G).obj K).X 0 ≅ G.obj K := fun K =>
    HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (G.obj K)
  have res0 : ∀ (K L : KSet Y) (h : L.1 ⊆ K.1) (b : ((moduleKComplex G).obj K).X 0),
      ((moduleKComplex G).res K L h).f 0 b = (e L).inv (G.res K L h ((e K).hom b)) := by
    intro K L h b
    have := HomologicalComplex.single_map_f_self (c := ComplexShape.up ℤ) (j := (0 : ℤ))
      (G.res K L h)
    exact congrArg (fun φ => φ.hom b) this
  have hom_inv : ∀ (K : KSet Y) (a : G.obj K), (e K).hom ((e K).inv a) = a := fun K a =>
    congrArg (fun φ => φ.hom a) (e K).inv_hom_id
  have inv_hom : ∀ (K : KSet Y) (a : ((moduleKComplex G).obj K).X 0), (e K).inv ((e K).hom a) = a :=
    fun K a => congrArg (fun φ => φ.hom a) (e K).hom_inv_id
  refine ⟨?_, fun K i hi' => zero K i (ne_of_lt hi'), ?_, ?_⟩
  · intro i
    by_cases h : i = 0
    · subst h
      haveI : Subsingleton (G.obj ⟨∅, isCompact_empty⟩) := h0
      refine ⟨fun a b => ?_⟩
      rw [← inv_hom _ a, ← inv_hom _ b, Subsingleton.elim ((e _).hom a) ((e _).hom b)]
    · exact zero _ _ h
  · intro K i a
    by_cases h : i = 0
    · subst h
      obtain ⟨L, hKL, hsub, b, hb⟩ := hs K ((e K).hom a)
      refine ⟨L, hKL, hsub, (e L).inv b, ?_⟩
      rw [res0, hom_inv, hb, inv_hom]
    · haveI := zero K i h
      have huniv : K.1 ⊆ Set.univ := Set.subset_univ _
      exact ⟨⟨Set.univ, isCompact_univ⟩, by simp only [interior_univ, Set.subset_univ],
        huniv, 0, Subsingleton.elim _ _⟩
  · intro K L hKL hsub i b hb
    by_cases h : i = 0
    · subst h
      rw [res0] at hb
      have hb' : G.res L K hsub ((e L).hom b) = 0 := by
        have := congrArg (e K).hom hb
        rwa [hom_inv, map_zero] at this
      obtain ⟨N, hKN, hNL, hN⟩ := hi K L hKL hsub _ hb'
      refine ⟨N, hKN, hNL, ?_⟩
      rw [res0, hN, map_zero]
    · haveI := zero L i h
      refine ⟨L, hKL, subset_rfl, ?_⟩
      rw [Subsingleton.elim b 0, map_zero]

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Boundary.Push
end
