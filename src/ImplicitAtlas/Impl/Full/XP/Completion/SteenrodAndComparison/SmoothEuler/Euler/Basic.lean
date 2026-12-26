import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Homotopy.Basic

/-!
# Pardon, Remark 5.3.3: independence of the section and compactly supported homotopies

The Euler class does not depend on the section, and a homotopy of sections with compact zero track
does not change the compactly supported Euler class.  Both follow from the homotopy invariance of
relative Čech cohomology, the composition law for pullbacks, and the compatibility of the two
support-forgetting maps with shrinking the open subset.
-/

open CategoryTheory TopologicalSpace Opposite Bundle
open scoped Manifold ContDiff Topology

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.SA

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000

/-! ## Classes of pair covers -/

section Classes
variable {R : Type} [CommRing R] {W X Y : Type} [TopologicalSpace W] [TopologicalSpace X]
  [TopologicalSpace Y]
variable {F : HA.OpenModule R W} {G : HA.OpenModule R X} {K : HA.OpenModule R Y} {p : ℕ}

theorem relClass_pull_id {Z : Type} [TopologicalSpace Z] {M : HA.OpenModule R Z} {A : Opens Z}
    (V U : PairCover Z A) (m : PairCoverMap (ContinuousMap.id Z) V U)
    (c : HA.CechCochains M V.cover p) (hc : c ∈ relCocycles M V p) :
    relClass M A p U (m.pull (idCoeff M) p c) (m.pull_cocycles (idCoeff M) p c hc) =
      relClass M A p V c hc := by
  refine (Submodule.Quotient.eq _).2 ?_
  change relIn M A p U (m.pull (idCoeff M) p c) - relIn M A p V c ∈ relB M A p
  exact Submodule.mem_sup_right (Submodule.subset_span ⟨V, U, m, c, hc, rfl⟩)

theorem relClass_congr_aux {Z : Type} [TopologicalSpace Z] {M : HA.OpenModule R Z} {A : Opens Z}
    (V : PairCover Z A) (c c' : HA.CechCochains M V.cover p) (h : c = c')
    (hc : c ∈ relCocycles M V p) (hc' : c' ∈ relCocycles M V p) :
    relClass M A p V c hc = relClass M A p V c' hc' := by
  subst h
  rfl

theorem relPull_relClass (f : C(W, X)) {A : Opens W} {A' : Opens X} (hf : ∀ x ∈ A, f x ∈ A')
    (φ : G.Hom (HA.directOpen f F)) (V : PairCover X A') (c : HA.CechCochains G V.cover p)
    (hc : c ∈ relCocycles G V p) :
    relPull f hf φ p (relClass G A' p V c hc) =
      relClass F A p (PairCover.comap f hf V) ((PairCover.comapMap f hf V).pull φ p c)
        ((PairCover.comapMap f hf V).pull_cocycles φ p c hc) := by
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  exact relPullAmbient_in f hf φ p V c

theorem relCechH_induction {A : Opens W} {P : RelCechH F A p → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y))
    (hc : ∀ (V : PairCover W A) (c : HA.CechCochains F V.cover p) (h : c ∈ relCocycles F V p),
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

/-- Composition of pullbacks. -/
theorem relPull_relPull (g : C(X, Y)) {A : Opens X} {A' : Opens Y} (hg : ∀ x ∈ A, g x ∈ A')
    (ψ : K.Hom (HA.directOpen g G)) (f : C(W, X)) {A0 : Opens W} (hf : ∀ x ∈ A0, f x ∈ A)
    (φ : G.Hom (HA.directOpen f F)) (h : ∀ x ∈ A0, g.comp f x ∈ A')
    (χ : K.Hom (HA.directOpen (g.comp f) F))
    (hχ : ∀ (O : Opens Y) (s : K.obj O),
      (χ.app (op O)).hom s = (φ.app (op (preOpen g O))).hom ((ψ.app (op O)).hom s))
    (x : RelCechH K A' p) :
    relPull f hf φ p (relPull g hg ψ p x) = relPull (g.comp f) h χ p x := by
  refine relCechH_induction
    (P := fun x => relPull f hf φ p (relPull g hg ψ p x) = relPull (g.comp f) h χ p x)
    ?_ ?_ (fun V c hc => ?_) x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  change relPull f hf φ p (relPull g hg ψ p (relClass K A' p V c hc)) =
    relPull (g.comp f) h χ p (relClass K A' p V c hc)
  rw [relPull_relClass, relPull_relClass, relPull_relClass]
  let m1 := PairCover.comapMap g hg V
  let m2 := PairCover.comapMap f hf (PairCover.comap g hg V)
  let V1 := PairCover.comap (g.comp f) h V
  let V2 := PairCover.comap f hf (PairCover.comap g hg V)
  let m3 := PairCover.comapMap (g.comp f) h V
  have hsub : ∀ b ∈ V2.sub, m1.toFun (m2.toFun b) ∈ V.sub := fun b hb =>
    m1.maps_sub _ (m2.maps_sub b hb)
  have hle : ∀ b, V2.cover.set b ≤ preOpen (g.comp f) (V.cover.set (m1.toFun (m2.toFun b))) :=
    fun b y hy => m1.le _ (m2.le b hy)
  classical
  let tf : V2.cover.ι → V1.cover.ι := fun b => if hb : b ∈ V2.sub then
    Sum.inr ⟨m1.toFun (m2.toFun b), hsub b hb⟩ else Sum.inl (m1.toFun (m2.toFun b))
  have tfp : ∀ b (hb : b ∈ V2.sub), tf b = Sum.inr ⟨m1.toFun (m2.toFun b), hsub b hb⟩ :=
    fun b hb => dif_pos hb
  have tfn : ∀ b, b ∉ V2.sub → tf b = Sum.inl (m1.toFun (m2.toFun b)) := fun b hb => dif_neg hb
  let n : PairCoverMap (ContinuousMap.id W) V1 V2 :=
    { toFun := tf
      le := fun b y hy => by
        change y ∈ V1.cover.set (tf b)
        by_cases hb : b ∈ V2.sub
        · rw [tfp b hb]
          exact ⟨hle b hy, V2.sub_le b hb hy⟩
        · rw [tfn b hb]
          exact hle b hy
      maps_sub := fun b hb => by
        rw [tfp b hb]
        exact ⟨_, rfl⟩ }
  have hn : ∀ b, m3.toFun (n.toFun b) = m1.toFun (m2.toFun b) := by
    intro b
    change m3.toFun (tf b) = _
    by_cases hb : b ∈ V2.sub
    · rw [tfp b hb]
      rfl
    · rw [tfn b hb]
      rfl
  have e : n.pull (idCoeff F) p (m3.pull χ p c) = m2.pull φ p (m1.pull ψ p c) := by
    funext t
    change (F.res _ _ _).hom ((F.res _ _ _).hom ((χ.app _).hom
        (c (fun i => m3.toFun (n.toFun (t i)))))) =
      (F.res _ _ _).hom ((φ.app _).hom ((G.res _ _ _).hom
        ((ψ.app _).hom (c (fun i => m1.toFun (m2.toFun (t i)))))))
    rw [coeff_res f φ, hχ]
    refine (F.res_res_apply _ _ _).trans (Eq.trans ?_ (F.res_res_apply _ _ _).symm)
    have hidx : (fun i => m3.toFun (n.toFun (t i))) = fun i => m1.toFun (m2.toFun (t i)) :=
      funext fun i => hn (t i)
    have key : ∀ (a : Fin (p + 1) → V.cover.ι) (_ : a = fun i => m1.toFun (m2.toFun (t i)))
        (O : Opens W) (ha : O ≤ preOpen f (preOpen g (HA.cechPatch V.cover a)))
        (hb : O ≤ preOpen f (preOpen g (HA.cechPatch V.cover
          (fun i => m1.toFun (m2.toFun (t i)))))),
        (F.res (preOpen f (preOpen g (HA.cechPatch V.cover a))) O ha).hom ((φ.app (op (preOpen g (HA.cechPatch V.cover a)))).hom
            ((ψ.app (op (HA.cechPatch V.cover a))).hom (c a))) =
          (F.res (preOpen f (preOpen g (HA.cechPatch V.cover
              (fun i => m1.toFun (m2.toFun (t i)))))) O hb).hom ((φ.app (op (preOpen g (HA.cechPatch V.cover
              (fun i => m1.toFun (m2.toFun (t i))))))).hom
            ((ψ.app (op (HA.cechPatch V.cover (fun i => m1.toFun (m2.toFun (t i)))))).hom
              (c (fun i => m1.toFun (m2.toFun (t i)))))) := by
      rintro a rfl O ha hb
      rfl
    exact key _ hidx _ _ _
  rw [← relClass_congr_aux _ _ _ e (n.pull_cocycles (idCoeff F) p _ (m3.pull_cocycles χ p c hc))]
  exact relClass_pull_id V1 V2 n _ _

/-- Shrinking the open subset does not change the class after forgetting the relative
condition. -/
theorem toOpenCechH_relPull_id {A A' : Opens W} (h : ∀ x ∈ A, ContinuousMap.id W x ∈ A')
    (x : RelCechH F A' p) :
    toOpenCechH F A p (relPull (ContinuousMap.id W) h (idCoeff F) p x) =
      toOpenCechH F A' p x := by
  refine relCechH_induction
    (P := fun x => toOpenCechH F A p (relPull (ContinuousMap.id W) h (idCoeff F) p x) =
      toOpenCechH F A' p x) ?_ ?_ (fun V c hc => ?_) x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  change toOpenCechH F A p (relPull (ContinuousMap.id W) h (idCoeff F) p
    (relClass F A' p V c hc)) = toOpenCechH F A' p (relClass F A' p V c hc)
  rw [relPull_relClass]
  set m := PairCover.comapMap (ContinuousMap.id W) h V with hm
  refine (Submodule.Quotient.eq _).2 ?_
  change toOpenAmbient F A p (relIn F A p _ (m.pull (idCoeff F) p c)) -
      toOpenAmbient F A' p (relIn F A' p V c) ∈ HA.cechRel Set.univ F p
  rw [toOpenAmbient_in, toOpenAmbient_in]
  refine Submodule.mem_sup_right (Submodule.subset_span
    ⟨V.cover, (PairCover.comap (ContinuousMap.id W) h V).cover, Set.mem_univ _, Set.mem_univ _,
      ⟨m.toFun, fun b => m.le b⟩, c, hc.1, ?_⟩)
  rfl

/-- Enlarging the compact set does not change the compactly supported class. -/
theorem toCompactH_relPull_id [T2Space W] {K K' : KSet W} (hK : K.1 ⊆ K'.1)
    (h : ∀ x ∈ compactCompl K', ContinuousMap.id W x ∈ compactCompl K)
    (x : RelCechH F (compactCompl K) p) :
    toCompactH F p K' (relPull (ContinuousMap.id W) h (idCoeff F) p x) = toCompactH F p K x := by
  refine relCechH_induction
    (P := fun x => toCompactH F p K' (relPull (ContinuousMap.id W) h (idCoeff F) p x) =
      toCompactH F p K x) ?_ ?_ (fun V c hc => ?_) x
  · simp only [map_zero]
  · intro a b ha hb
    simp only [map_add, ha, hb]
  change toCompactH F p K' (relPull (ContinuousMap.id W) h (idCoeff F) p
    (relClass F _ p V c hc)) = toCompactH F p K (relClass F _ p V c hc)
  rw [relPull_relClass]
  set m := PairCover.comapMap (ContinuousMap.id W) h V with hm
  refine (Submodule.Quotient.eq _).2 ?_
  change toCompactAmbient F p K' (relIn F _ p _ (m.pull (idCoeff F) p c)) -
      toCompactAmbient F p K (relIn F _ p V c) ∈ compactB F p
  rw [toCompactAmbient_in, toCompactAmbient_in]
  exact Submodule.mem_sup_right (Submodule.subset_span
    ⟨⟨K, V⟩, ⟨K', PairCover.comap (ContinuousMap.id W) h V⟩, hK, m, c, hc, rfl⟩)

end Classes

/-! ## Homotopies of sections -/

section Sections
variable (R : Type) [CommRing R] {B : Type} [TopologicalSpace B] (r : ℕ) {E : B → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]

/-- The pullback of a class along a section, relative to an open set on which it has no zero. -/
def sectionClass (τ : ThomGroup R r E) (s : BundleSection r E) (A : Opens B)
    (hA : ∀ x ∈ A, s.toMap r x ∈ zeroComplement r (E := E)) :
    RelCechH (orientationSheaf R r E) A r :=
  relPull (s.toMap r) (A := A) (A' := zeroComplement r (E := E)) hA
    (orientationPull R r (bundleProj r) (s.toMap r)) r τ

theorem relPull_id_eulerSupported (τ : ThomGroup R r E) (s : BundleSection r E) (A : Opens B)
    (hA : ∀ x ∈ A, s.toMap r x ∈ zeroComplement r (E := E))
    (h : ∀ x ∈ A, ContinuousMap.id B x ∈ s.nonzeroOpen r) :
    relPull (ContinuousMap.id B) h (idCoeff (orientationSheaf R r E)) r
        (eulerSupported R r τ s) = sectionClass R r τ s A hA := by
  exact relPull_relPull (s.toMap r) (A := s.nonzeroOpen r) (A' := zeroComplement r (E := E))
    (fun _ hx => hx) (orientationPull R r (bundleProj r) (s.toMap r)) (ContinuousMap.id B)
    (A0 := A) h (idCoeff (orientationSheaf R r E)) hA
    (orientationPull R r (bundleProj r) (s.toMap r)) (fun _ _ => rfl) τ

/-- Homotopy invariance of the pullback along the sections of a homotopy. -/
theorem sectionClass_homotopy [MetrizableSpace B] (τ : ThomGroup R r E)
    (H : SectionHomotopy r E) (A : Opens B)
    (hA : ∀ x ∈ A, ∀ t ∈ Set.Icc (0 : ℝ) 1, H.toMap r (x, t) ∈ zeroComplement r (E := E))
    (h0 : ∀ x ∈ A, (H.slice r 0).toMap r x ∈ zeroComplement r (E := E))
    (h1 : ∀ x ∈ A, (H.slice r 1).toMap r x ∈ zeroComplement r (E := E)) :
    sectionClass R r τ (H.slice r 0) A h0 = sectionClass R r τ (H.slice r 1) A h1 := by
  let A' : Opens (B × ℝ) := preOpen (H.toMap r) (zeroComplement r (E := E))
  let τ' := relPull (H.toMap r) (A := A') (A' := zeroComplement r (E := E)) (fun _ h => h)
    (orientationPull R r (bundleProj r) (H.toMap r)) r τ
  have hom := Homotopy.proved R B r E B (ContinuousMap.id B) A A' hA r τ'
  have key : ∀ (t : ℝ) (hi : ∀ x ∈ A, (x, t) ∈ A')
      (ht : ∀ x ∈ A, (H.slice r t).toMap r x ∈ zeroComplement r (E := E)),
      relPull (⟨fun x => (x, t), continuous_id.prod_mk continuous_const⟩ : C(B, B × ℝ))
          (A := A) (A' := A') hi (orientationPull R r (E := E)
          ((ContinuousMap.id B).comp (⟨Prod.fst, continuous_fst⟩ : C(B × ℝ, B)))
          (⟨fun x => (x, t), continuous_id.prod_mk continuous_const⟩ : C(B, B × ℝ))) r τ' =
        sectionClass R r τ (H.slice r t) A ht := by
    intro t hi ht
    exact relPull_relPull (p := r) (H.toMap r) (A := A') (A' := zeroComplement r (E := E))
      (fun _ h => h) (orientationPull R r (bundleProj r) (H.toMap r))
      (⟨fun x => (x, t), continuous_id.prod_mk continuous_const⟩ : C(B, B × ℝ)) (A0 := A) hi
      (orientationPull R r (E := E)
        ((ContinuousMap.id B).comp (⟨Prod.fst, continuous_fst⟩ : C(B × ℝ, B)))
        (⟨fun x => (x, t), continuous_id.prod_mk continuous_const⟩ : C(B, B × ℝ)))
      ht (orientationPull R r (bundleProj r) ((H.toMap r).comp
        (⟨fun x => (x, t), continuous_id.prod_mk continuous_const⟩ : C(B, B × ℝ))))
      (fun _ _ => rfl) τ
  have k0 := key 0 (fun x hx => hA x hx 0 ⟨le_rfl, zero_le_one⟩) h0
  have k1 := key 1 (fun x hx => hA x hx 1 ⟨zero_le_one, le_rfl⟩) h1
  exact k0.symm.trans (hom.trans k1)

theorem section_ext {s t : BundleSection r E} (h : s.val = t.val) : s = t := by
  cases s
  cases t
  subst h
  rfl

/-- The straight line homotopy between two sections. -/
def lineHomotopy (s s' : BundleSection r E) : SectionHomotopy r E where
  val y := (1 - y.2) • s.val y.1 + y.2 • s'.val y.1
  continuous_total := by
    rw [continuous_iff_continuousAt]
    intro y₀
    set e := trivializationAt (VFC.Rn r) E y₀.1 with he
    rw [FiberBundle.continuousAt_totalSpace]
    refine ⟨continuous_fst.continuousAt, ?_⟩
    have hmem : y₀.1 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' y₀.1
    have hs : ∀ u : BundleSection r E,
        ContinuousAt (fun y : B × ℝ => (e ⟨y.1, u.val y.1⟩).2) y₀ := by
      intro u
      have h := (FiberBundle.continuousAt_totalSpace (F := VFC.Rn r) (E := E)
        (fun b => (⟨b, u.val b⟩ : TotalSpace (VFC.Rn r) E)) (x₀ := y₀.1)).1
        u.continuous_total.continuousAt
      exact h.2.comp (x := y₀) continuous_fst.continuousAt
    have hlin : ∀ᶠ y : B × ℝ in 𝓝 y₀,
        (e ⟨y.1, (1 - y.2) • s.val y.1 + y.2 • s'.val y.1⟩).2 =
          (1 - y.2) • (e ⟨y.1, s.val y.1⟩).2 + y.2 • (e ⟨y.1, s'.val y.1⟩).2 := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (e.open_baseSet.mem_nhds hmem)] with y hy
      have l := e.linear ℝ hy
      exact (l.map_add _ _).trans (congrArg₂ (· + ·) (l.map_smul _ _) (l.map_smul _ _))
    refine ContinuousAt.congr ?_ (Filter.EventuallyEq.symm hlin)
    exact ((continuousAt_const.sub continuous_snd.continuousAt).smul (hs s)).add
      (continuous_snd.continuousAt.smul (hs s'))

theorem lineHomotopy_zero (s s' : BundleSection r E) : (lineHomotopy r s s').slice r 0 = s := by
  refine section_ext r (funext fun b => ?_)
  change (1 - (0 : ℝ)) • s.val b + (0 : ℝ) • s'.val b = s.val b
  rw [sub_zero, one_smul, zero_smul, add_zero]

theorem lineHomotopy_one (s s' : BundleSection r E) : (lineHomotopy r s s').slice r 1 = s' := by
  refine section_ext r (funext fun b => ?_)
  change (1 - (1 : ℝ)) • s.val b + (1 : ℝ) • s'.val b = s'.val b
  rw [sub_self, zero_smul, one_smul, zero_add]

theorem eulerClass_eq_bot (τ : ThomGroup R r E) (s : BundleSection r E) :
    eulerClass R r τ s = toOpenCechH (orientationSheaf R r E) ⊥ r
      (sectionClass R r τ s ⊥ (fun _ h => h.elim)) := by
  have h : ∀ x ∈ (⊥ : Opens B), ContinuousMap.id B x ∈ s.nonzeroOpen r := fun _ h => h.elim
  rw [← relPull_id_eulerSupported R r τ s ⊥ (fun _ h => h.elim) h]
  exact (toOpenCechH_relPull_id h _).symm

theorem independence [MetrizableSpace B] : EulerIndependenceStatement R r E := by
  intro τ _ s s'
  have key : ∀ H : SectionHomotopy r E,
      eulerClass R r τ (H.slice r 0) = eulerClass R r τ (H.slice r 1) := by
    intro H
    rw [eulerClass_eq_bot, eulerClass_eq_bot]
    exact congrArg _ (sectionClass_homotopy R r τ H ⊥ (fun _ h => h.elim) _ _)
  have h := key (lineHomotopy r s s')
  rwa [lineHomotopy_zero, lineHomotopy_one] at h

theorem compactHomotopy [MetrizableSpace B] : CompactEulerHomotopyStatement R r E := by
  intro τ _ H hH
  let K : KSet B := ⟨Prod.fst '' {y : B × ℝ | y.2 ∈ Set.Icc (0 : ℝ) 1 ∧
    H.toMap r y ∈ zeroSectionSet r (E := E)}, hH.image continuous_fst⟩
  have hA : ∀ x ∈ compactCompl K, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      H.toMap r (x, t) ∈ zeroComplement r (E := E) := by
    intro x hx t ht hz
    exact hx ⟨(x, t), ⟨ht, hz⟩, rfl⟩
  have key : ∀ (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1)
      (hc : IsCompact ((H.slice r t).zeroSet r)),
      compactEulerClass R r τ (H.slice r t) hc =
        toCompactH (orientationSheaf R r E) r K
          (sectionClass R r τ (H.slice r t) (compactCompl K)
            (fun x hx => hA x hx t ht)) := by
    intro t ht hc
    have hK : (H.slice r t).zeroSet r ⊆ K.1 := fun b hb => ⟨(b, t), ⟨ht, hb⟩, rfl⟩
    have h : ∀ x ∈ compactCompl K, ContinuousMap.id B x ∈ (H.slice r t).nonzeroOpen r :=
      fun x hx hb => hx (hK hb)
    rw [← relPull_id_eulerSupported R r τ (H.slice r t) (compactCompl K)
      (fun x hx => hA x hx t ht) h]
    exact (toCompactH_relPull_id (F := orientationSheaf R r E) (K := ⟨_, hc⟩) (K' := K) hK h _).symm
  rw [key 0 ⟨le_rfl, zero_le_one⟩, key 1 ⟨zero_le_one, le_rfl⟩]
  exact congrArg _ (sectionClass_homotopy R r τ H (compactCompl K) hA _ _)

end Sections

/-- The last two assertions of the Euler class statement. -/
theorem proved : ∀ (R : Type) [CommRing R] (B : Type) [TopologicalSpace B] (r : ℕ) (E : B → Type)
    [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace (VFC.Rn r) E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle (VFC.Rn r) E] [VectorBundle ℝ (VFC.Rn r) E]
    [MetrizableSpace B],
    EulerIndependenceStatement R r E ∧ CompactEulerHomotopyStatement R r E := by
  intro R _ B _ r E _ _ _ _ _ _ _
  exact ⟨independence R r, compactHomotopy R r⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.SmoothEuler.Euler
end
