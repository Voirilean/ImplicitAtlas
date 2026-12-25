import ImplicitAtlas.Specs.Full.XP.Completion.PureComparisonParts
import ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PCPurityMV.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PCPurityHigh.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.PCPurityEuclid.Basic
import ImplicitAtlas.Impl.Full.HA.ReliefConvention.OrientationInterior.Prism
import ImplicitAtlas.Impl.Full.GA.ReliefStalk.Chains

/-!
# Purity of the partial virtual cochains

Pardon, arXiv:1309.2370, the second half of Lemma 4.3.1 and the hypotheses checked in
Proposition 4.3.3.  The regular footprints `V_I` form a cover with the two closure properties,
the partial virtual cochains are pure, their degree zero stalks vanish outside `V_I ∩ V_J`,
and the structure maps are bijective on the stalks where both ends are supported.

The local input is the product chart of the deformation space near the support over `x`
(one open set, a chart at every level `Q` with `x ∈ V_Q`).  Homotopy invariance identifies the
relative homology of each level with that of `(ℝⁿ, ℝⁿ ∖ 0)`, Mayer–Vietoris over the levels
and excision identify it with that of the whole deformation space.
-/

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000

noncomputable section
open CategoryTheory CategoryTheory.Limits
open scoped Topology
open Set Topology

namespace ImplicitAtlas.Impl.Full.XP.Completion.PCPurity

open ImplicitAtlas ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.HA.Impl.LocalExcision ImplicitAtlas.Full.HA.PointHomology
open ImplicitAtlas.Full.GA.Impl.ReliefStalk
open ImplicitAtlas.Full.HA.Impl.ReliefConvention (chain_homotopy)
open ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts (foot_inj foot_comp)

/-! ## Relative homology -/

theorem supp_univ {Y : Type} [TopologicalSpace Y] (n : ℕ) (c : singularChain ℚ Y n) :
    c ∈ supp ℚ (univ : Set Y) n :=
  (Finsupp.mem_supported ℚ (c : C(Pt n, Y) →₀ ℚ)).mpr fun _ _ => subset_univ _

theorem eq_zero_of_isZero {M : ModuleCat.{0} ℚ} (h : IsZero M) (x : M) : x = 0 := by
  have e : 𝟙 M = 0 := h.eq_of_src _ _
  have := ConcreteCategory.congr_hom e x
  simpa using this

theorem isZero_of_classes {Y : Type} [TopologicalSpace Y] (A : Set Y) (q : ℕ)
    (h : ∀ x : (singularPair ℚ A).homology q, x = 0) :
    IsZero ((singularPair ℚ A).homology q) := by
  haveI : Subsingleton ((singularPair ℚ A).homology q) := ⟨fun a b => by rw [h a, h b]⟩
  exact ModuleCat.isZero_of_subsingleton _

/-- The homology of a pair whose support is empty vanishes. -/
theorem isZero_of_support_empty {Y : Type} [TopologicalSpace Y] (S : Set Y) (hS : S = ∅)
    (q : ℕ) : IsZero ((singularPair ℚ Sᶜ).homology q) := by
  subst hS
  rw [compl_empty]
  refine isZero_of_classes _ _ fun x => ?_
  obtain ⟨c, hc, rfl⟩ := cl_surj (univ : Set Y) q x
  rw [cl_eq_zero_iff hc]
  exact ⟨0, by rw [map_zero, sub_zero]; exact supp_univ _ _⟩

theorem isZero_of_bij_tgt {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {A : Set Y}
    {B : Set Z} {f : C(Y, Z)} {hf : MapsTo f A B} {q : ℕ}
    (h : Function.Bijective (pm (R := ℚ) A B f hf q))
    (hz : IsZero ((singularPair ℚ B).homology q)) : IsZero ((singularPair ℚ A).homology q) :=
  isZero_of_classes _ _ fun x => h.1 (by rw [map_zero]; exact eq_zero_of_isZero hz _)

theorem isZero_of_bij_src {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] {A : Set Y}
    {B : Set Z} {f : C(Y, Z)} {hf : MapsTo f A B} {q : ℕ}
    (h : Function.Bijective (pm (R := ℚ) A B f hf q))
    (hz : IsZero ((singularPair ℚ A).homology q)) : IsZero ((singularPair ℚ B).homology q) :=
  isZero_of_classes _ _ fun y => by
    obtain ⟨x, rfl⟩ := h.2 y
    rw [eq_zero_of_isZero hz x, map_zero]

/-- An idempotent map of pairs homotopic to the identity through maps of pairs acts as the
identity on relative homology. -/
theorem pm_retraction {P : Type} [TopologicalSpace P] (A : Set P) (g : C(P, P))
    (hg : MapsTo g A A) (hgg : g.comp g = g) (H : C(P × unitInterval, P))
    (h0 : ∀ z, H (z, 0) = z) (h1 : ∀ z, H (z, 1) = g z) (hA : ∀ z ∈ A, ∀ u, H (z, u) ∈ A)
    (k : ℕ) (x : (singularPair ℚ A).homology k) : pm (R := ℚ) A A g hg k x = x := by
  obtain ⟨c, hc, rfl⟩ := cl_surj A k x
  obtain ⟨hgc, e⟩ := pm_cl (R := ℚ) g hg hc
  rw [e]
  obtain ⟨δ, hδ⟩ : ∃ δ : singularChain ℚ P k, δ = push ℚ k g c - c := ⟨_, rfl⟩
  have hrδ : Rel ℚ A k δ := by
    have : δ = push ℚ k g c + (-1 : ℚ) • c := by rw [hδ, neg_smul, one_smul, sub_eq_add_neg]
    rw [this]
    exact rel_add hgc (rel_smul _ hc)
  have hsum : push ℚ k g c = δ + c := by rw [hδ, sub_add_cancel]
  have key : cl ℚ A k δ = 0 := by
    rw [cl_eq_zero_iff hrδ]
    cases k with
    | zero =>
      obtain ⟨w, hw⟩ := chain_homotopy ℚ H (ContinuousMap.id P) g (fun z => (h0 z).symm)
        (fun z => (h1 z).symm) 0 c (rel_zero _ _)
      refine ⟨w, ?_⟩
      rw [hw, push_id, ← hδ, sub_self]
      exact zero_mem _
    | succ m =>
      have hz : bd ℚ m c ∈ supp ℚ A m := (rel_succ _ _ _).1 hc
      let i : C(↥A, P) := ⟨Subtype.val, continuous_subtype_val⟩
      have himg : i '' (univ : Set ↥A) = A := by
        rw [image_univ]
        exact Subtype.range_coe
      obtain ⟨c0, _, hc0⟩ := lift_supp (R := ℚ) i IsEmbedding.subtypeVal univ m (bd ℚ m c)
        (by rw [himg]; exact hz)
      have hc0rel : Rel ℚ (∅ : Set ↥A) m c0 := by
        cases m with
        | zero => exact rel_zero _ _
        | succ m' =>
          rw [rel_succ]
          have : bd ℚ m' c0 = 0 := by
            apply push_inj (R := ℚ) i Subtype.val_injective m'
            rw [map_zero, ← push_bd, hc0, bd_bd]
          rw [this]
          exact zero_mem _
      let HA : C(↥A × unitInterval, ↥A) :=
        ⟨fun p => ⟨H (p.1.val, p.2), hA _ p.1.2 _⟩,
          (H.continuous.comp ((continuous_subtype_val.comp continuous_fst).prod_mk
            continuous_snd)).subtype_mk _⟩
      let gA : C(↥A, ↥A) :=
        ⟨fun a => ⟨g a.val, hg a.2⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
      obtain ⟨w0, hw0⟩ := chain_homotopy ℚ HA (ContinuousMap.id ↥A) gA
        (fun a => Subtype.ext (h0 a.val).symm) (fun a => Subtype.ext (h1 a.val).symm) m c0 hc0rel
      obtain ⟨w1, hw1⟩ : ∃ w1 : singularChain ℚ P (m+1), w1 = push ℚ (m+1) i w0 := ⟨_, rfl⟩
      have hw1A : w1 ∈ supp ℚ A (m+1) := by
        rw [hw1]
        exact push_supp (R := ℚ) i (A := univ) (B := A) (fun a _ => a.2) (supp_univ _ _)
      have hbw1 : bd ℚ m w1 = push ℚ m g (bd ℚ m c) - bd ℚ m c := by
        have ecomp : i.comp gA = g.comp i := ContinuousMap.ext fun _ => rfl
        rw [hw1, push_bd, hw0, push_id, map_sub, ← push_comp, ecomp, push_comp, hc0]
      have hc' : Rel ℚ (∅ : Set P) (m+1) (δ - w1) := by
        rw [rel_succ]
        have : bd ℚ m (δ - w1) = 0 := by
          rw [map_sub, hbw1, hδ, map_sub, push_bd, sub_self]
        rw [this]
        exact zero_mem _
      obtain ⟨w2, hw2⟩ := chain_homotopy ℚ H (ContinuousMap.id P) g (fun z => (h0 z).symm)
        (fun z => (h1 z).symm) (m+1) (δ - w1) hc'
      refine ⟨-w2, ?_⟩
      have hgδ : push ℚ (m+1) g δ = 0 := by
        rw [hδ, map_sub, ← push_comp, hgg, sub_self]
      have efin : δ - bd ℚ (m+1) (-w2) = w1 - push ℚ (m+1) g w1 := by
        rw [map_neg, sub_neg_eq_add, hw2, push_id, map_sub, hgδ]
        abel
      rw [efin]
      exact sub_mem hw1A (push_supp (R := ℚ) g hg hw1A)
  rw [hsum, cl_add hrδ hc, key, zero_add]

/-- A deformation retraction of pairs induces bijections on relative homology. -/
theorem retract_bij {P Y : Type} [TopologicalSpace P] [TopologicalSpace Y] (A : Set P)
    (B : Set Y) (p : C(P, Y)) (s : C(Y, P)) (hp : MapsTo p A B) (hs : MapsTo s B A)
    (hps : ∀ y, p (s y) = y) (H : C(P × unitInterval, P)) (h0 : ∀ z, H (z, 0) = z)
    (h1 : ∀ z, H (z, 1) = s (p z)) (hA : ∀ z ∈ A, ∀ u, H (z, u) ∈ A) (k : ℕ) :
    Function.Bijective (pm (R := ℚ) A B p hp k) := by
  have e1 : ∀ y, pm (R := ℚ) A B p hp k (pm (R := ℚ) B A s hs k y) = y := by
    intro y
    obtain ⟨c, hc, rfl⟩ := cl_surj B k y
    have a := pm_cl (R := ℚ) s hs hc
    have b := pm_cl (R := ℚ) p hp a.1
    have hid : p.comp s = ContinuousMap.id Y := ContinuousMap.ext hps
    rw [a.2, b.2, ← push_comp, hid, push_id]
  have e2 : ∀ x, pm (R := ℚ) B A s hs k (pm (R := ℚ) A B p hp k x) = x := by
    intro x
    rw [pm_comp]
    exact pm_retraction A (s.comp p) (hs.comp hp)
      (ContinuousMap.ext fun z => congrArg s (hps (p z))) H h0 h1 hA k x
  exact ⟨fun x y hxy => by rw [← e2 x, ← e2 y, hxy], fun y => ⟨_, e1 y⟩⟩

/-! ## Commuting triangles and squares -/

section Triangle

variable {P Q T : Type} [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace T]
  {A : Set P} {B : Set Q} {C' : Set T} {f : C(P, Q)} {hf : MapsTo f A B} {g : C(Q, T)}
  {hg : MapsTo g B C'} {h : C(P, T)} {hh : MapsTo h A C'} {k : ℕ}

theorem pm_triangle (e : ∀ p, g (f p) = h p) :
    (pm (R := ℚ) A C' h hh k : _ → _) = pm (R := ℚ) B C' g hg k ∘ pm (R := ℚ) A B f hf k := by
  funext y
  rw [Function.comp_apply, pm_comp]
  exact pm_congr _ _ _ _ (ContinuousMap.ext fun p => (e p).symm) _ _

theorem tri_first (bg : Function.Bijective (pm (R := ℚ) B C' g hg k))
    (bh : Function.Bijective (pm (R := ℚ) A C' h hh k)) (e : ∀ p, g (f p) = h p) :
    Function.Bijective (pm (R := ℚ) A B f hf k) := by
  rw [pm_triangle (hf := hf) (hg := hg) e] at bh
  exact (Function.Bijective.of_comp_iff' bg _).1 bh

theorem tri_second (bf : Function.Bijective (pm (R := ℚ) A B f hf k))
    (bh : Function.Bijective (pm (R := ℚ) A C' h hh k)) (e : ∀ p, g (f p) = h p) :
    Function.Bijective (pm (R := ℚ) B C' g hg k) := by
  rw [pm_triangle (hf := hf) (hg := hg) e] at bh
  exact (Function.Bijective.of_comp_iff _ bf).1 bh

theorem tri_comp (bf : Function.Bijective (pm (R := ℚ) A B f hf k))
    (bg : Function.Bijective (pm (R := ℚ) B C' g hg k)) (e : ∀ p, g (f p) = h p) :
    Function.Bijective (pm (R := ℚ) A C' h hh k) := by
  rw [pm_triangle (hf := hf) (hg := hg) e]
  exact bg.comp bf

end Triangle

/-- Bijectivity passes through a commuting square whose sides are homeomorphisms of pairs. -/
theorem bij_of_homeo_square {X1 Y1 X2 Y2 : Type} [TopologicalSpace X1] [TopologicalSpace Y1]
    [TopologicalSpace X2] [TopologicalSpace Y2] {A1 : Set X1} {B1 : Set Y1} {A2 : Set X2}
    {B2 : Set Y2} {g : C(X1, Y1)} {hg : MapsTo g A1 B1} {j : C(X2, Y2)} {hj : MapsTo j A2 B2}
    (e1 : X1 ≃ₜ X2) (e2 : Y1 ≃ₜ Y2) {k : ℕ}
    (bj : Function.Bijective (pm (R := ℚ) A2 B2 j hj k)) (he1 : ∀ x, x ∈ A1 ↔ e1 x ∈ A2)
    (he2 : ∀ y, y ∈ B1 ↔ e2 y ∈ B2) (hc : ∀ x, e2 (g x) = j (e1 x)) :
    Function.Bijective (pm (R := ℚ) A1 B1 g hg k) := by
  have me1 : MapsTo (⟨e1, e1.continuous⟩ : C(X1, X2)) A1 A2 := fun x hx => (he1 x).1 hx
  have me2 : MapsTo (⟨e2, e2.continuous⟩ : C(Y1, Y2)) B1 B2 := fun y hy => (he2 y).1 hy
  have b1 := homeo_bij (R := ℚ) e1 A1 A2 he1 me1 k
  have b2 := homeo_bij (R := ℚ) e2 B1 B2 he2 me2 k
  have bh : Function.Bijective (pm (R := ℚ) A1 B2 (j.comp ⟨e1, e1.continuous⟩) (hj.comp me1) k) :=
    tri_comp (hf := me1) (hg := hj) b1 bj (fun _ => rfl)
  exact tri_first (g := ⟨e2, e2.continuous⟩) (hg := me2) b2 bh hc

/-! ## Regrading -/

/-- Cochain degree `i` of the regraded complex vanishes if the matching chain homology does. -/
theorem vanishes_regrade (m : ℤ) (K : ChainComplex (ModuleCat.{0} ℚ) ℕ) (i : ℤ)
    (H : ∀ q : ℕ, m - (q : ℤ) = i → IsZero (K.homology q)) :
    ∀ z : ((chainRegrade m).obj K).X i, ((chainRegrade m).obj K).d i (i+1) z = 0 →
      ∃ y : ((chainRegrade m).obj K).X (i-1), ((chainRegrade m).obj K).d (i-1) i y = z := by
  have hex : (K.extend (chainIndex m)).ExactAt i := by
    by_cases h : ∃ q : ℕ, m - (q : ℤ) = i
    · obtain ⟨q, hq⟩ := h
      rw [HomologicalComplex.exactAt_iff_isZero_homology]
      exact (H q hq).of_iso (K.extendHomologyIso (chainIndex m) (j := q) (j' := i) hq)
    · exact K.extend_exactAt (chainIndex m) i (fun q hq => h ⟨q, hq⟩)
  rw [HomologicalComplex.exactAt_iff' _ (i-1) i (i+1) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hex
  exact hex

/-! ## The regular footprints -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : Atlas X ι d)

theorem isOpen_V (I : Finset ι) : IsOpen (PhaseOne.regularFoot A I) := by
  have h : (∅ : Finset ι) ⊆ I := Finset.empty_subset I
  have ho : IsOpen (A.transitions.psi ∅ I h '' (Subtype.val ⁻¹' A.charts.reg I)) :=
    (A.transitions.psi ∅ I h).isOpenMap _ ((A.valid.2.1 I).preimage continuous_subtype_val)
  have ho' : IsOpen (Subtype.val ''
      (A.transitions.psi ∅ I h '' (Subtype.val ⁻¹' A.charts.reg I))) :=
    (A.charts.isOpen_footprint ∅ I h).isOpenMap_subtype_val _ ho
  have e : PhaseOne.regularFoot A I = A.base ⁻¹' (Subtype.val ''
      (A.transitions.psi ∅ I h '' (Subtype.val ⁻¹' A.charts.reg I))) := by
    ext x
    constructor
    · rintro ⟨y, hy, _, z, hz⟩
      exact ⟨A.transitions.psi ∅ I h ⟨y, z⟩, ⟨⟨y, z⟩, hy, rfl⟩, hz⟩
    · rintro ⟨w, ⟨v, hv, rfl⟩, hw⟩
      exact ⟨v.1, hv, h, v.2, hw⟩
  rw [e]
  exact ho'.preimage A.base.continuous

theorem cover (x : X) : ∃ I, x ∈ PhaseOne.regularFoot A I := by
  obtain ⟨I, y, hy, hf⟩ := A.valid.2.2.2 (A.base x)
  exact ⟨I, y, hy, hf⟩

theorem sandwich {I J K : Finset ι} (h1 : I ⊆ J) (h2 : J ⊆ K) {x : X}
    (hI : x ∈ PhaseOne.regularFoot A I) (hK : x ∈ PhaseOne.regularFoot A K) :
    x ∈ PhaseOne.regularFoot A J := by
  obtain ⟨yI, hyI, fI⟩ := hI
  obtain ⟨yK, _, fK⟩ := hK
  obtain ⟨yJ, _, fJ⟩ := foot_comp A (Finset.empty_subset J) h2 fK
  obtain ⟨w, fIJ, fw⟩ := foot_comp A (Finset.empty_subset I) h1 fJ
  rw [foot_inj A fw fI] at fIJ
  exact ⟨yJ, (A.valid.2.2.1 I J yJ yI fIJ hyI).1, fJ⟩

theorem union_mem {I J : Finset ι} {x : X} (hI : x ∈ PhaseOne.regularFoot A I)
    (hJ : x ∈ PhaseOne.regularFoot A J) : x ∈ PhaseOne.regularFoot A (I ∪ J) := by
  obtain ⟨yI, hyI, hIe, zI, fI⟩ := hI
  obtain ⟨yJ, _, hJe, zJ, fJ⟩ := hJ
  have mI : A.base x ∈ A.charts.footprint ∅ I := by
    rw [← fI]
    exact (A.transitions.psi ∅ I hIe ⟨yI, zI⟩).2
  have mJ : A.base x ∈ A.charts.footprint ∅ J := by
    rw [← fJ]
    exact (A.transitions.psi ∅ J hJe ⟨yJ, zJ⟩).2
  have mU : A.base x ∈ A.charts.footprint ∅ (I ∪ J) := by
    rw [← A.valid.1.2.2.2.2.1 ∅ I J (Finset.empty_subset I) (Finset.empty_subset J)]
    exact ⟨mI, mJ⟩
  have h : (∅ : Finset ι) ⊆ I ∪ J := Finset.empty_subset _
  obtain ⟨v, hv⟩ : ∃ v, v = (A.transitions.psi ∅ (I ∪ J) h).symm ⟨A.base x, mU⟩ := ⟨_, rfl⟩
  have fU : Foot A.charts A.transitions ∅ (I ∪ J) v.val (A.base x) := by
    refine ⟨h, v.2, ?_⟩
    show (A.transitions.psi ∅ (I ∪ J) h v).val = A.base x
    rw [hv, Homeomorph.apply_symm_apply]
  obtain ⟨w, f1, f2⟩ := foot_comp A (Finset.empty_subset I) Finset.subset_union_left fU
  rw [foot_inj A f2 ⟨hIe, zI, fI⟩] at f1
  exact ⟨v.val, (A.valid.2.2.1 I (I ∪ J) v.val yI f1 hyI).1, fU⟩

/-! ## The support over a point -/

theorem supp_foot {I J : Finset ι} {x : X} {p : ↥(deformation A I J)}
    (hp : p ∈ deformationSupport A I J ⟨{x}, isCompact_singleton⟩) :
    Foot A.charts A.transitions ∅ J p.val.2.2 (A.base x) := by
  obtain ⟨_, x', hx', hf⟩ := hp
  rw [Set.mem_singleton_iff.mp hx'] at hf
  exact hf

theorem supp_positive {I J : Finset ι} {x : X} {p : ↥(deformation A I J)}
    (hp : p ∈ deformationSupport A I J ⟨{x}, isCompact_singleton⟩) :
    x ∈ PhaseOne.regularFoot A (positiveIndex p.val.2.1) := by
  have hf := supp_foot A hp
  obtain ⟨y', hy', hf'⟩ := p.property.2.2.2.2.2
  obtain ⟨w, h1, h2⟩ := foot_comp A (Finset.empty_subset _)
    ((deformation_positive_subset p).trans p.property.1) hf
  rw [foot_unique h1 hf'] at h2
  exact ⟨y', hy', h2⟩

theorem supp_feet {I J : Finset ι} {x : X} {p : ↥(deformation A I J)}
    (hp : p ∈ deformationSupport A I J ⟨{x}, isCompact_singleton⟩) :
    x ∈ PhaseOne.regularFoot A I ∧ x ∈ PhaseOne.regularFoot A J := by
  have hJ : x ∈ PhaseOne.regularFoot A J := ⟨p.val.2.2, p.property.2.1, supp_foot A hp⟩
  exact ⟨sandwich A (deformation_positive_subset p) p.property.1 (supp_positive A hp) hJ, hJ⟩

/-! ## Levels and charts -/

/-- The part of the deformation space where the parameters in `Q` are positive. -/
def posSet (I J Q : Finset ι) : Set ↥(deformation A I J) := {p | ∀ a ∈ Q, 0 < p.val.2.1 a}

/-- The set of parameters of level `Q`, times the normal directions. -/
def paramSet (I Q : Finset ι) (n : ℕ) : Set ((Fin n → ℝ) × (ι → ℝ)) :=
  {z | (∀ a, 0 ≤ z.2 a) ∧ (∀ a ∉ I, z.2 a = 0) ∧ ∀ a ∈ Q, 0 < z.2 a}

theorem isOpen_posSet (I J Q : Finset ι) : IsOpen (posSet A I J Q) := by
  have e : posSet A I J Q = ⋂ a ∈ Q, {p : ↥(deformation A I J) | 0 < p.val.2.1 a} := by
    ext p
    simp [posSet]
  rw [e]
  refine isOpen_biInter_finset fun a _ => isOpen_lt continuous_const ?_
  exact (continuous_apply a).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

/-- The two properties of a chart: it keeps the parameters and straightens the support. -/
def ChartOK (I J : Finset ι) (x : X) {n : ℕ} {W : Set ↥(deformation A I J)} {Q : Finset ι}
    {O : Set ((Fin n → ℝ) × (ι → ℝ))}
    (h : ↥(W ∩ posSet A I J Q) ≃ₜ ↥(O ∩ paramSet I Q n)) : Prop :=
  ∀ w, (h w).val.2 = w.val.val.2.1 ∧
    (w.val ∈ deformationSupport A I J ⟨{x}, isCompact_singleton⟩ ↔ (h w).val.1 = 0)

/-- There is a product chart at level `Q` inside `W`. -/
def HasChart (I J : Finset ι) (x : X) (n : ℕ) (W : Set ↥(deformation A I J))
    (Q : Finset ι) : Prop :=
  ∃ O : Set ((Fin n → ℝ) × (ι → ℝ)), IsOpen O ∧
    (∀ t : ι → ℝ, (∀ a, 0 ≤ t a) → (∀ a ∉ I, t a = 0) → (∀ a ∈ Q, 0 < t a) →
      ((0 : Fin n → ℝ), t) ∈ O) ∧
    ∃ h : ↥(W ∩ posSet A I J Q) ≃ₜ ↥(O ∩ paramSet I Q n), ChartOK A I J x h

/-- The normal coordinate on the level `Q'` read in the chart of level `Q ⊆ Q'`. -/
def normalMap {I J Q Q' : Finset ι} (hQ : Q ⊆ Q') {n : ℕ} {W : Set ↥(deformation A I J)}
    {O : Set ((Fin n → ℝ) × (ι → ℝ))}
    (h : ↥(W ∩ posSet A I J Q) ≃ₜ ↥(O ∩ paramSet I Q n)) :
    C(↥(W ∩ posSet A I J Q'), Fin n → ℝ) :=
  ⟨fun w => (h ⟨w.val, w.2.1, fun a ha => w.2.2 a (hQ ha)⟩).val.1,
    continuous_fst.comp (continuous_subtype_val.comp (h.continuous.comp
      (continuous_subtype_val.subtype_mk _)))⟩

theorem normalMap_mapsTo {I J Q Q' : Finset ι} (hQ : Q ⊆ Q') {x : X} {n : ℕ}
    {W : Set ↥(deformation A I J)} {O : Set ((Fin n → ℝ) × (ι → ℝ))}
    (h : ↥(W ∩ posSet A I J Q) ≃ₜ ↥(O ∩ paramSet I Q n)) (hh : ChartOK A I J x h) :
    MapsTo (normalMap A (Q' := Q') hQ h)
      (Subtype.val ⁻¹' (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ)
      ({0}ᶜ : Set (Fin n → ℝ)) :=
  fun _ hw h0 => hw ((hh _).2.2 h0)

/-- The normal coordinate induces bijections on relative homology. -/
theorem normalMap_bij {I J Q Q' : Finset ι} (hQ : Q ⊆ Q') (hQ' : Q' ⊆ I) {x : X} {n : ℕ}
    {W : Set ↥(deformation A I J)} {O : Set ((Fin n → ℝ) × (ι → ℝ))} (hO : IsOpen O)
    (hO0 : ∀ t : ι → ℝ, (∀ a, 0 ≤ t a) → (∀ a ∉ I, t a = 0) → (∀ a ∈ Q, 0 < t a) →
      ((0 : Fin n → ℝ), t) ∈ O)
    (h : ↥(W ∩ posSet A I J Q) ≃ₜ ↥(O ∩ paramSet I Q n)) (hh : ChartOK A I J x h) (k : ℕ) :
    Function.Bijective (pm (R := ℚ)
      (Subtype.val ⁻¹' (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ)
      ({0}ᶜ : Set (Fin n → ℝ)) (normalMap A (Q' := Q') hQ h) (normalMap_mapsTo A hQ h hh) k) := by
  -- the chart restricted to the level `Q'`
  let e : ↥(W ∩ posSet A I J Q') ≃ₜ ↥(O ∩ paramSet I Q' n) :=
    { toFun := fun w =>
        ⟨(h ⟨w.val, w.2.1, fun a ha => w.2.2 a (hQ ha)⟩).val,
          (h _).2.1, (h _).2.2.1, (h _).2.2.2.1, fun a ha => by
            rw [(hh _).1]
            exact w.2.2 a ha⟩
      invFun := fun z =>
        ⟨(h.symm ⟨z.val, z.2.1, z.2.2.1, z.2.2.2.1, fun a ha => z.2.2.2.2 a (hQ ha)⟩).val,
          (h.symm _).2.1, fun a ha => by
            have ht := (hh (h.symm ⟨z.val, z.2.1, z.2.2.1, z.2.2.2.1,
              fun a ha => z.2.2.2.2 a (hQ ha)⟩)).1
            rw [h.apply_symm_apply] at ht
            rw [← ht]
            exact z.2.2.2.2 a ha⟩
      left_inv := fun w => by
        refine Subtype.ext ?_
        have this := congrArg Subtype.val
          (h.symm_apply_apply ⟨w.val, w.2.1, fun a ha => w.2.2 a (hQ ha)⟩)
        exact this
      right_inv := fun z => by
        refine Subtype.ext ?_
        have this := congrArg Subtype.val (h.apply_symm_apply
          ⟨z.val, z.2.1, z.2.2.1, z.2.2.2.1, fun a ha => z.2.2.2.2 a (hQ ha)⟩)
        exact this
      continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (h.continuous.comp (continuous_subtype_val.subtype_mk _))) _
      continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp
        (h.symm.continuous.comp (continuous_subtype_val.subtype_mk _))) _ }
  let j : C(↥(O ∩ paramSet I Q' n), ↥(paramSet I Q' n)) :=
    ⟨fun z => ⟨z.val, z.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  have hj : IsOpenEmbedding j := by
    refine ⟨IsEmbedding.of_comp j.continuous continuous_subtype_val IsEmbedding.subtypeVal, ?_⟩
    have : range j = Subtype.val ⁻¹' O := by
      ext z
      constructor
      · rintro ⟨w, rfl⟩
        exact w.2.1
      · intro hz
        exact ⟨⟨z.val, hz, z.2⟩, rfl⟩
    rw [this]
    exact hO.preimage continuous_subtype_val
  let K : Set ↥(paramSet I Q' n) := {z | z.val.1 = 0}
  have hK : IsClosed K :=
    isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const
  have hKr : K ⊆ range j := by
    intro z hz
    have hz' : z.val = ((0 : Fin n → ℝ), z.val.2) := Prod.ext hz rfl
    have hmem : z.val ∈ O := by
      rw [hz']
      exact hO0 _ z.2.1 z.2.2.1 (fun a ha => z.2.2.2 a (hQ ha))
    exact ⟨⟨z.val, hmem, z.2⟩, rfl⟩
  let t0 : ι → ℝ := fun a => if a ∈ Q' then 1 else 0
  have ht0 : ∀ v : Fin n → ℝ, (v, t0) ∈ paramSet I Q' n := by
    intro v
    refine ⟨fun a => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · show (0 : ℝ) ≤ t0 a
      simp only [t0]
      split <;> norm_num
    · exact if_neg fun h => ha (hQ' h)
    · show (0 : ℝ) < t0 a
      simp only [t0, if_pos ha]
      norm_num
  let p : C(↥(paramSet I Q' n), Fin n → ℝ) :=
    ⟨fun z => z.val.1, continuous_fst.comp continuous_subtype_val⟩
  let s : C(Fin n → ℝ, ↥(paramSet I Q' n)) :=
    ⟨fun v => ⟨(v, t0), ht0 v⟩, (continuous_id.prod_mk continuous_const).subtype_mk _⟩
  have hHmem : ∀ q : ↥(paramSet I Q' n) × unitInterval,
      (q.1.val.1, fun a => (1 - (q.2 : ℝ)) * q.1.val.2 a + (q.2 : ℝ) * t0 a) ∈
        paramSet I Q' n := by
    intro q
    have hu0 : (0 : ℝ) ≤ q.2 := q.2.2.1
    have hu1 : (q.2 : ℝ) ≤ 1 := q.2.2.2
    have htn : ∀ a, 0 ≤ t0 a := fun a => (ht0 0).1 a
    refine ⟨fun a => ?_, fun a ha => ?_, fun a ha => ?_⟩
    · exact add_nonneg (mul_nonneg (by linarith) (q.1.2.1 a)) (mul_nonneg hu0 (htn a))
    · have h1 : q.1.val.2 a = 0 := q.1.2.2.1 a ha
      have h2 : t0 a = 0 := (ht0 0).2.1 a ha
      show (1 - (q.2 : ℝ)) * q.1.val.2 a + (q.2 : ℝ) * t0 a = 0
      rw [h1, h2]
      ring
    · show 0 < (1 - (q.2 : ℝ)) * q.1.val.2 a + (q.2 : ℝ) * t0 a
      have h2 : t0 a = 1 := if_pos ha
      rw [h2, mul_one]
      rcases eq_or_lt_of_le hu0 with h0 | h0
      · rw [← h0]
        simpa using q.1.2.2.2 a ha
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (q.1.2.1 a)) h0
  let H : C(↥(paramSet I Q' n) × unitInterval, ↥(paramSet I Q' n)) :=
    ⟨fun q => ⟨_, hHmem q⟩, by
      refine Continuous.subtype_mk (Continuous.prod_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))
        (continuous_pi fun a => ?_)) _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_apply a).comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_fst)))).add
        ((continuous_subtype_val.comp continuous_snd).mul continuous_const)⟩
  have hH0 : ∀ z, H (z, 0) = z := fun z =>
    Subtype.ext (Prod.ext rfl (funext fun a => by
      show (1 - ((0 : unitInterval) : ℝ)) * z.val.2 a + ((0 : unitInterval) : ℝ) * t0 a = z.val.2 a
      simp))
  have hH1 : ∀ z, H (z, 1) = s (p z) := fun z =>
    Subtype.ext (Prod.ext rfl (funext fun a => by
      show (1 - ((1 : unitInterval) : ℝ)) * z.val.2 a + ((1 : unitInterval) : ℝ) * t0 a = t0 a
      simp))
  have hp : MapsTo p Kᶜ ({0}ᶜ : Set (Fin n → ℝ)) := fun _ hz => hz
  have hs : MapsTo s ({0}ᶜ : Set (Fin n → ℝ)) Kᶜ := fun _ hz => hz
  have bp : Function.Bijective (pm (R := ℚ) Kᶜ ({0}ᶜ : Set (Fin n → ℝ)) p hp k) :=
    retract_bij Kᶜ _ p s hp hs (fun _ => rfl) H hH0 hH1 (fun _ hz _ => hz) k
  have hjm : MapsTo j (j ⁻¹' Kᶜ) Kᶜ := fun _ hz => hz
  have bj : Function.Bijective (pm (R := ℚ) (j ⁻¹' Kᶜ) Kᶜ j hjm k) :=
    emb_bij (R := ℚ) j hj K hK hKr _ rfl hjm k
  have he : MapsTo (⟨e, e.continuous⟩ : C(_, _))
      (Subtype.val ⁻¹' (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ) (j ⁻¹' Kᶜ) :=
    fun w hw h0 => hw ((hh _).2.2 h0)
  have be := homeo_bij (R := ℚ) e
    (Subtype.val ⁻¹' (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ) (j ⁻¹' Kᶜ)
    (fun w => not_congr (hh ⟨w.val, w.2.1, fun a ha => w.2.2 a (hQ ha)⟩).2) he k
  have key : (pm (R := ℚ)
      (Subtype.val ⁻¹' (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ)
      ({0}ᶜ : Set (Fin n → ℝ)) (normalMap A (Q' := Q') hQ h) (normalMap_mapsTo A hQ h hh) k :
        _ → _) =
      pm (R := ℚ) Kᶜ ({0}ᶜ : Set (Fin n → ℝ)) p hp k ∘
        (pm (R := ℚ) (j ⁻¹' Kᶜ) Kᶜ j hjm k ∘ pm (R := ℚ) _ (j ⁻¹' Kᶜ) ⟨e, e.continuous⟩ he k) := by
    funext y
    simp only [Function.comp_apply]
    rw [pm_comp, pm_comp]
    exact pm_congr _ _ _ _ (ContinuousMap.ext fun _ => rfl) _ _
  rw [key]
  exact bp.comp (bj.comp be)

/-! ## Localisation -/

/-- Passing to a level with fewer positivity conditions. -/
def levelMap {I J Q Q' : Finset ι} (hQ : Q ⊆ Q') (W : Set ↥(deformation A I J)) :
    C(↥(W ∩ posSet A I J Q'), ↥(W ∩ posSet A I J Q)) :=
  ⟨fun w => ⟨w.val, w.2.1, fun a ha => w.2.2 a (hQ ha)⟩, continuous_subtype_val.subtype_mk _⟩

/-- Every level of the chart datum has the relative homology of the whole deformation space. -/
theorem level_incl_bij {I J : Finset ι} {x : X} (hxI : x ∈ PhaseOne.regularFoot A I) {n : ℕ}
    {W : Set ↥(deformation A I J)} (hW : IsOpen W)
    (hS : deformationSupport A I J ⟨{x}, isCompact_singleton⟩ ⊆ W)
    (hch : ∀ Q : Finset ι, Q ⊆ I → x ∈ PhaseOne.regularFoot A Q → HasChart A I J x n W Q)
    (Q : Finset ι) (hQ : Q ⊆ I) (hxQ : x ∈ PhaseOne.regularFoot A Q) (k : ℕ) :
    Function.Bijective (pm (R := ℚ)
      (Subtype.val ⁻¹' (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ :
        Set ↥(W ∩ posSet A I J Q))
      (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ
      ⟨Subtype.val, continuous_subtype_val⟩ (fun _ h => h) k) := by
  classical
  obtain ⟨S, hSdef⟩ : ∃ S : Set ↥(deformation A I J),
      S = deformationSupport A I J ⟨{x}, isCompact_singleton⟩ := ⟨_, rfl⟩
  have hSc : IsClosed S := by
    rw [hSdef]
    exact ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.isClosed_support A I J _
  rw [← hSdef] at hS
  have hlevel : ∀ (Q1 : Finset ι) (h1 : Q1 ⊆ I), x ∈ PhaseOne.regularFoot A Q1 → ∀ k : ℕ,
      Function.Bijective (pm (R := ℚ) (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J I))
        (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J Q1)) (levelMap A h1 W) (fun _ h => h) k) := by
    intro Q1 h1 hx1 k
    obtain ⟨O, hO, hO0, h, hh⟩ := hch Q1 h1 hx1
    subst hSdef
    exact tri_first
      (normalMap_bij A (Finset.Subset.refl Q1) h1 hO hO0 h hh k)
      (normalMap_bij A h1 (Finset.Subset.refl I) hO hO0 h hh k) (fun _ => rfl)
  obtain ⟨s, hsdef⟩ : ∃ s : Finset (Finset ι),
      s = I.powerset.filter (fun Q => x ∈ PhaseOne.regularFoot A Q) := ⟨_, rfl⟩
  have hs : ∀ Q, Q ∈ s ↔ Q ⊆ I ∧ x ∈ PhaseOne.regularFoot A Q := by
    intro Q
    rw [hsdef, Finset.mem_filter, Finset.mem_powerset]
  obtain ⟨W', hW'def⟩ : ∃ W' : Set ↥(deformation A I J),
      W' = ⋃ k : ↥s, W ∩ posSet A I J k.val := ⟨_, rfl⟩
  have hW' : IsOpen W' := by
    rw [hW'def]
    exact isOpen_iUnion fun k => hW.inter (isOpen_posSet A I J k.val)
  have hmemW' : ∀ p, p ∈ W' ↔ ∃ k : ↥s, p ∈ W ∩ posSet A I J k.val := by
    intro p
    rw [hW'def, mem_iUnion]
  have hSW' : S ⊆ W' := by
    intro p hp
    have hp' : p ∈ deformationSupport A I J ⟨{x}, isCompact_singleton⟩ := hSdef ▸ hp
    have hP : positiveIndex p.val.2.1 ∈ s :=
      (hs _).2 ⟨deformation_positive_subset p, supp_positive A hp'⟩
    exact (hmemW' p).2 ⟨⟨_, hP⟩, hS hp, fun a ha => mem_positiveIndex.mp ha⟩
  have hIs : I ∈ s := (hs I).2 ⟨Finset.Subset.refl _, hxI⟩
  let f : C(↥(W ∩ posSet A I J I), ↥W') :=
    ⟨fun w => ⟨w.val, (hmemW' _).2 ⟨⟨I, hIs⟩, w.2⟩⟩, continuous_subtype_val.subtype_mk _⟩
  have bf : ∀ k : ℕ, Function.Bijective
      (pm (R := ℚ) (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J I))
        (Subtype.val ⁻¹' Sᶜ : Set ↥W') f (fun _ h => h) k) := by
    refine ImplicitAtlas.Impl.Full.XP.Completion.PCPurityMV.proved _ _ f
      (Subtype.val ⁻¹' Sᶜ) (Subtype.val ⁻¹' Sᶜ) (fun _ h => h) ↥s
      (fun k => Subtype.val ⁻¹' (W ∩ posSet A I J k.val))
      (fun k => (hW.inter (isOpen_posSet A I J k.val)).preimage continuous_subtype_val)
      (eq_univ_of_forall fun w => mem_iUnion.2 ((hmemW' _).1 w.2)) ?_
    intro F hF k
    obtain ⟨U, hUdef⟩ : ∃ U : Finset ι, U = F.sup (fun k => k.val) := ⟨_, rfl⟩
    have hU : U ⊆ I ∧ x ∈ PhaseOne.regularFoot A U := by
      rw [hUdef, ← Finset.sup'_eq_sup hF]
      exact Finset.sup'_induction (p := fun Q => Q ⊆ I ∧ x ∈ PhaseOne.regularFoot A Q) hF
        (fun k => k.val)
        (fun a ha b hb => ⟨Finset.union_subset ha.1 hb.1, union_mem A ha.2 hb.2⟩)
        (fun k _ => (hs _).1 k.2)
    have hmem : ∀ w : ↥W', w ∈ (⋂ k ∈ F, Subtype.val ⁻¹' (W ∩ posSet A I J k.val) : Set ↥W') ↔
        w.val ∈ W ∩ posSet A I J U := by
      intro w
      simp only [mem_iInter, mem_preimage]
      constructor
      · intro hw
        obtain ⟨k0, hk0⟩ := hF
        refine ⟨(hw k0 hk0).1, fun a ha => ?_⟩
        rw [hUdef] at ha
        obtain ⟨k, hk, hak⟩ := Finset.mem_sup.1 ha
        exact (hw k hk).2 a hak
      · intro hw k hk
        refine ⟨hw.1, fun a ha => hw.2 a ?_⟩
        rw [hUdef]
        exact Finset.mem_sup.2 ⟨k, hk, ha⟩
    have hUs : U ∈ s := (hs U).2 hU
    let V : Set ↥W' := ⋂ k ∈ F, Subtype.val ⁻¹' (W ∩ posSet A I J k.val)
    let e2 : ↥V ≃ₜ ↥(W ∩ posSet A I J U) :=
      { toFun := fun z => ⟨z.val.val, (hmem z.val).1 z.2⟩
        invFun := fun v => ⟨⟨v.val, (hmemW' _).2 ⟨⟨U, hUs⟩, v.2⟩⟩, (hmem _).2 v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun :=
          (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    let e1 : ↥(f ⁻¹' V) ≃ₜ ↥(W ∩ posSet A I J I) :=
      { toFun := fun z => z.val
        invFun := fun v => ⟨v, (hmem (f v)).2 ⟨v.2.1, fun a ha => v.2.2 a (hU.1 ha)⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val
        continuous_invFun := continuous_id.subtype_mk _ }
    let g : C(↥(f ⁻¹' V), ↥V) :=
      ⟨MapsTo.restrict f (f ⁻¹' V) V (mapsTo_preimage _ _),
        f.continuous.restrict (mapsTo_preimage _ _)⟩
    have hg : MapsTo g (Subtype.val ⁻¹' (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J I)))
        (Subtype.val ⁻¹' (Subtype.val ⁻¹' Sᶜ : Set ↥W')) := fun _ h => h
    show Function.Bijective (pm (R := ℚ)
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J I)))
      (Subtype.val ⁻¹' (Subtype.val ⁻¹' Sᶜ : Set ↥W')) g hg k)
    exact bij_of_homeo_square
      (A2 := (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J I)))
      (B2 := (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J U)))
      (j := levelMap A hU.1 W) (hj := fun _ h => h) e1 e2 (hlevel U hU.1 hU.2 k)
      (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => rfl)
  let j : C(↥W', ↥(deformation A I J)) := ⟨Subtype.val, continuous_subtype_val⟩
  have hjm : MapsTo j (Subtype.val ⁻¹' Sᶜ) Sᶜ := fun _ h => h
  have bj : Function.Bijective (pm (R := ℚ) (Subtype.val ⁻¹' Sᶜ : Set ↥W') Sᶜ j hjm k) :=
    emb_bij (R := ℚ) j hW'.isOpenEmbedding_subtypeVal S hSc
      (by
        intro p hp
        exact ⟨⟨p, hSW' hp⟩, rfl⟩)
      _ rfl hjm k
  have mf : MapsTo f (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J I))
      (Subtype.val ⁻¹' Sᶜ : Set ↥W') := fun _ h => h
  have hcomp : Function.Bijective (pm (R := ℚ)
      (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J I)) Sᶜ (j.comp f) (hjm.comp mf) k) :=
    tri_comp (hf := mf) (hg := hjm) (bf k) bj (fun _ => rfl)
  have mQ : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(W ∩ posSet A I J Q), ↥(deformation A I J)))
      (Subtype.val ⁻¹' Sᶜ) Sᶜ := fun _ h => h
  have fin : Function.Bijective (pm (R := ℚ) (Subtype.val ⁻¹' Sᶜ : Set ↥(W ∩ posSet A I J Q)) Sᶜ
      ⟨Subtype.val, continuous_subtype_val⟩ mQ k) :=
    tri_second (hlevel Q hQ hxQ k) hcomp (fun _ => rfl)
  subst hSdef
  exact fin

/-! ## Stalks -/

theorem stalk_zero {I J : Finset ι} (hIJ : I ⊆ J) (x : X) (q : ℕ)
    (hq : (q : ℤ) ≠ d + ∑ a : ι, (A.charts.dim a : ℤ)) :
    IsZero ((singularPair ℚ
      (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ).homology q) := by
  by_cases hx : x ∈ PhaseOne.regularFoot A I ∧ x ∈ PhaseOne.regularFoot A J
  · obtain ⟨n, W, hn, hW, hS, hch⟩ :=
      (ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts.proved A I J hIJ).2 x hx.1 hx.2
    have hqn : q ≠ n := fun e => hq (by rw [e, hn])
    have b1 := level_incl_bij A hx.1 hW hS hch I (Finset.Subset.refl _) hx.1 q
    obtain ⟨O, hO, hO0, h, hh⟩ := hch I (Finset.Subset.refl _) hx.1
    have b2 := normalMap_bij A (Finset.Subset.refl I) (Finset.Subset.refl I) hO hO0 h hh q
    have z0 : IsZero ((singularPair ℚ ({0}ᶜ : Set (Fin n → ℝ))).homology q) :=
      ImplicitAtlas.Impl.Full.XP.Completion.PCPurityEuclid.proved n q hqn
    exact isZero_of_bij_src b1 (isZero_of_bij_tgt b2 z0)
  · exact isZero_of_support_empty _ (eq_empty_of_forall_not_mem fun p hp => hx (supp_feet A hp)) q

theorem pure {I J : Finset ι} (hIJ : I ⊆ J) : (partialVirtual A I J).isPure := by
  refine ⟨ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.proved A I J hIJ,
    fun x i hi => ?_, fun x => ?_⟩
  · exact vanishes_regrade (d + ∑ a : ι, (A.charts.dim a : ℤ))
      (singularPair ℚ (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ) i
      (fun q hq => stalk_zero A hIJ x q (by omega))
  · obtain ⟨n, hn⟩ :=
      (ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts.proved A I J hIJ).1
    haveI := A.charts.haus J
    refine ⟨univ, d + (∑ a : ι, (A.charts.dim a : ℤ)) - ((2 * n + 2 : ℕ) : ℤ), isOpen_univ,
      mem_univ _, fun K _ i hi => ?_⟩
    exact vanishes_regrade (d + ∑ a : ι, (A.charts.dim a : ℤ))
      (singularPair ℚ (deformationSupport A I J K)ᶜ) i
      (fun q hq => ImplicitAtlas.Impl.Full.XP.Completion.PCPurityHigh.proved n
        ↥(deformation A I J) hn _
        (ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.isClosed_support A I J K) q (by omega))

/-! ## Enlarging the set of parameters -/

theorem face_val {a b c : Finset ι} (hac : a ⊆ c) (hcb : c ⊆ b) (p : ↥(deformation A a b)) :
    (deformationMap A hac hcb (Finset.Subset.refl b) p).val = p.val := by
  have e : (deformationMap A hac hcb (Finset.Subset.refl b) p).val.2.2 = p.val.2.2 :=
    (A.valid.1.1 b _ p.val.2.2).1 (deformationMap_foot A hac hcb (Finset.Subset.refl b) p)
  exact Prod.ext rfl (Prod.ext rfl e)

/-- A point of the face, seen in `X_{c,b}`. -/
def faceUp {a b c Q : Finset ι} (hac : a ⊆ c) (hcb : c ⊆ b) {W : Set ↥(deformation A c b)}
    (w : ↥((deformationMap A hac hcb (Finset.Subset.refl b)) ⁻¹' W ∩ posSet A a b Q)) :
    ↥(W ∩ posSet A c b Q) :=
  ⟨deformationMap A hac hcb (Finset.Subset.refl b) w.val, w.2.1, fun α hα => by
    rw [face_val]
    exact w.2.2 α hα⟩

theorem continuous_faceUp {a b c Q : Finset ι} (hac : a ⊆ c) (hcb : c ⊆ b)
    {W : Set ↥(deformation A c b)} : Continuous (faceUp A (Q := Q) (W := W) hac hcb) :=
  Continuous.subtype_mk
    ((deformationMap A hac hcb (Finset.Subset.refl b)).continuous.comp continuous_subtype_val) _

/-- A chart of `X_{c,b}` restricts to a chart of the face `X_{a,b}`. -/
def faceChart {a b c Q : Finset ι} (hac : a ⊆ c) (hcb : c ⊆ b) {n : ℕ}
    {W : Set ↥(deformation A c b)} {O : Set ((Fin n → ℝ) × (ι → ℝ))}
    (h : ↥(W ∩ posSet A c b Q) ≃ₜ ↥(O ∩ paramSet c Q n))
    (hh : ∀ w, (h w).val.2 = w.val.val.2.1) :
    ↥((deformationMap A hac hcb (Finset.Subset.refl b)) ⁻¹' W ∩ posSet A a b Q) ≃ₜ
      ↥(O ∩ paramSet a Q n) := by
  let up : ↥((deformationMap A hac hcb (Finset.Subset.refl b)) ⁻¹' W ∩ posSet A a b Q) →
      ↥(W ∩ posSet A c b Q) := faceUp A hac hcb
  have hup : Continuous up := continuous_faceUp A hac hcb
  let big : ↥(O ∩ paramSet a Q n) → ↥(O ∩ paramSet c Q n) := fun z =>
    ⟨z.val, z.2.1, z.2.2.1, fun α hα => z.2.2.2.1 α (fun h => hα (hac h)), z.2.2.2.2⟩
  have hbig : Continuous big := continuous_subtype_val.subtype_mk _
  have ht : ∀ z, (h.symm (big z)).val.val.2.1 = z.val.2 := by
    intro z
    rw [← hh, h.apply_symm_apply]
  have hmem : ∀ z, (h.symm (big z)).val.val ∈ deformation A a b := by
    intro z
    have hv := (h.symm (big z)).val.property
    refine ⟨hac.trans hcb, hv.2.1, hv.2.2.1, fun α hα => ?_, hv.2.2.2.2.1, hv.2.2.2.2.2⟩
    rw [ht]
    exact z.2.2.2.1 α hα
  have hback : ∀ z, deformationMap A hac hcb (Finset.Subset.refl b) ⟨_, hmem z⟩ =
      (h.symm (big z)).val := fun z => Subtype.ext (face_val A hac hcb _)
  let down : ↥(O ∩ paramSet a Q n) →
      ↥((deformationMap A hac hcb (Finset.Subset.refl b)) ⁻¹' W ∩ posSet A a b Q) := fun z =>
    ⟨⟨_, hmem z⟩, by
      show deformationMap A hac hcb (Finset.Subset.refl b) ⟨_, hmem z⟩ ∈ W
      rw [hback]
      exact (h.symm (big z)).2.1, (h.symm (big z)).2.2⟩
  have hdown : Continuous down := Continuous.subtype_mk (Continuous.subtype_mk
    (continuous_subtype_val.comp (continuous_subtype_val.comp
      (h.symm.continuous.comp hbig))) _) _
  refine
    { toFun := fun w =>
        ⟨(h (up w)).val, (h (up w)).2.1, (h (up w)).2.2.1, fun α hα => ?_, (h (up w)).2.2.2.2⟩
      invFun := down
      left_inv := fun w => ?_
      right_inv := fun z => ?_
      continuous_toFun := Continuous.subtype_mk
        (continuous_subtype_val.comp (h.continuous.comp hup)) _
      continuous_invFun := hdown }
  · rw [hh]
    show (deformationMap A hac hcb (Finset.Subset.refl b) w.val).val.2.1 α = 0
    rw [face_val]
    exact w.val.property.2.2.2.1 α hα
  · have e : h.symm (big ⟨(h (up w)).val, (h (up w)).2.1, (h (up w)).2.2.1, by
        intro α hα
        rw [hh]
        show (deformationMap A hac hcb (Finset.Subset.refl b) w.val).val.2.1 α = 0
        rw [face_val]
        exact w.val.property.2.2.2.1 α hα, (h (up w)).2.2.2.2⟩) = up w :=
      h.symm_apply_apply (up w)
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (fun u => u.val.val) e).trans (face_val A hac hcb w.val)
  · have e : up (down z) = h.symm (big z) := Subtype.ext (hback z)
    apply Subtype.ext
    show (h (up (down z))).val = z.val
    rw [e, h.apply_symm_apply]

theorem face_bij {a b c : Finset ι} (hac : a ⊆ c) (hcb : c ⊆ b) {x : X}
    (hxa : x ∈ PhaseOne.regularFoot A a) (hxc : x ∈ PhaseOne.regularFoot A c)
    (hxb : x ∈ PhaseOne.regularFoot A b)
    (hf : MapsTo (deformationMap A hac hcb (Finset.Subset.refl b))
      (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ
      (deformationSupport A c b ⟨{x}, isCompact_singleton⟩)ᶜ) (k : ℕ) :
    Function.Bijective (pm (R := ℚ) _ _
      (deformationMap A hac hcb (Finset.Subset.refl b)) hf k) := by
  obtain ⟨n, W, _, hW, hS, hch⟩ :=
    (ImplicitAtlas.Impl.Full.XP.Completion.PCPurityCharts.proved A c b hcb).2 x hxc hxb
  let ι' := deformationMap A hac hcb (Finset.Subset.refl b)
  have hsupp : ∀ p, ι' p ∈ deformationSupport A c b ⟨{x}, isCompact_singleton⟩ ↔
      p ∈ deformationSupport A a b ⟨{x}, isCompact_singleton⟩ := fun p =>
    deformationMap_support A hac hcb (Finset.Subset.refl b) _ p
  have hW' : IsOpen (ι' ⁻¹' W) := hW.preimage ι'.continuous
  have hS' : deformationSupport A a b ⟨{x}, isCompact_singleton⟩ ⊆ ι' ⁻¹' W :=
    fun p hp => hS ((hsupp p).2 hp)
  have hch' : ∀ Q : Finset ι, Q ⊆ a → x ∈ PhaseOne.regularFoot A Q →
      HasChart A a b x n (ι' ⁻¹' W) Q := by
    intro Q hQ hxQ
    obtain ⟨O, hO, hO0, h, hh⟩ := hch Q (hQ.trans hac) hxQ
    refine ⟨O, hO, fun t h1 h2 h3 => hO0 t h1 (fun α hα => h2 α fun h => hα (hac h)) h3,
      faceChart A hac hcb h (fun w => (hh w).1), fun w => ⟨?_, ?_⟩⟩
    · exact ((hh (faceUp A hac hcb w)).1).trans
        (congrArg (fun z => z.2.1) (face_val A hac hcb w.val))
    · exact (hsupp w.val).symm.trans (hh (faceUp A hac hcb w)).2
  obtain ⟨O, hO, hO0, h, hh⟩ := hch a hac hxa
  have hO0' : ∀ t : ι → ℝ, (∀ α, 0 ≤ t α) → (∀ α ∉ a, t α = 0) → (∀ α ∈ a, 0 < t α) →
      ((0 : Fin n → ℝ), t) ∈ O :=
    fun t h1 h2 h3 => hO0 t h1 (fun α hα => h2 α fun h => hα (hac h)) h3
  have hh' : ChartOK A a b x (faceChart A hac hcb h (fun w => (hh w).1)) := fun w =>
    ⟨((hh (faceUp A hac hcb w)).1).trans
        (congrArg (fun z => z.2.1) (face_val A hac hcb w.val)),
      (hsupp w.val).symm.trans (hh (faceUp A hac hcb w)).2⟩
  have bW' := level_incl_bij A hxa hW' hS' hch' a (Finset.Subset.refl a) hxa k
  have bW := level_incl_bij A hxc hW hS hch a hac hxa k
  have c1 := normalMap_bij A (Finset.Subset.refl a) (Finset.Subset.refl a) hO hO0' _ hh' k
  have c2 := normalMap_bij A (Finset.Subset.refl a) hac hO hO0 h hh k
  let ιW : C(↥(ι' ⁻¹' W ∩ posSet A a b a), ↥(W ∩ posSet A c b a)) :=
    ⟨faceUp A hac hcb, continuous_faceUp A hac hcb⟩
  have hιW : MapsTo ιW
      (Subtype.val ⁻¹' (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ)
      (Subtype.val ⁻¹' (deformationSupport A c b ⟨{x}, isCompact_singleton⟩)ᶜ) :=
    fun w hw h0 => hw ((hsupp w.val).1 h0)
  have bιW : Function.Bijective (pm (R := ℚ) _ _ ιW hιW k) := by
    exact tri_first (hf := hιW) c2 c1 (fun _ => rfl)
  have m1 : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(ι' ⁻¹' W ∩ posSet A a b a), ↥(deformation A a b)))
      (Subtype.val ⁻¹' (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ)
      (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ := fun _ h => h
  have m2 : MapsTo (⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(W ∩ posSet A c b a), ↥(deformation A c b)))
      (Subtype.val ⁻¹' (deformationSupport A c b ⟨{x}, isCompact_singleton⟩)ᶜ)
      (deformationSupport A c b ⟨{x}, isCompact_singleton⟩)ᶜ := fun _ h => h
  have hcomp : Function.Bijective (pm (R := ℚ)
      (Subtype.val ⁻¹' (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ)
      (deformationSupport A c b ⟨{x}, isCompact_singleton⟩)ᶜ
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(↥(W ∩ posSet A c b a), ↥(deformation A c b))).comp ιW) (m2.comp hιW) k) :=
    tri_comp (hf := hιW) (hg := m2) bιW bW (fun _ => rfl)
  exact tri_second (f := ⟨Subtype.val, continuous_subtype_val⟩) (hf := m1) (g := ι') (hg := hf)
    bW' hcomp (fun _ => rfl)

/-! ## Projecting the chart point -/

/-- The projection `X_{c,b} → X_{c,d'}` is a homeomorphism onto the part of `X_{c,d'}` whose
chart point lies in the footprint of `b`. -/
def projHomeo {c d' b : Finset ι} (i : c ⊆ d') (r : d' ⊆ b) :
    ↥(deformation A c b) ≃ₜ
      ↥{p : ↥(deformation A c d') | p.val.2.2 ∈ A.charts.footprint d' b} := by
  let R : Set ↥(deformation A c d') := {p | p.val.2.2 ∈ A.charts.footprint d' b}
  let lift : ↥R → A.charts.space b := fun p =>
    ((A.transitions.psi d' b r).symm ⟨p.val.val.2.2, p.2⟩).val
  have hlift : ∀ p : ↥R, Foot A.charts A.transitions d' b (lift p) p.val.val.2.2 := by
    intro p
    refine ⟨r, ((A.transitions.psi d' b r).symm ⟨p.val.val.2.2, p.2⟩).2, ?_⟩
    exact congrArg Subtype.val
      ((A.transitions.psi d' b r).apply_symm_apply ⟨p.val.val.2.2, p.2⟩)
  have hmem : ∀ p : ↥R, (p.val.val.1, p.val.val.2.1, lift p) ∈ deformation A c b := by
    intro p
    obtain ⟨y', hy', hf'⟩ := p.val.property.2.2.2.2.2
    have hP : positiveIndex p.val.val.2.1 ⊆ d' := (deformation_positive_subset p.val).trans i
    have hf'' : Foot A.charts A.transitions (positiveIndex p.val.val.2.1) b (lift p) y' :=
      (A.valid.1.2.1 _ d' b hP r (lift p) y').2 ⟨_, hlift p, hf'⟩
    refine ⟨i.trans r, (A.valid.2.2.1 _ b _ y' hf'' hy').1, p.val.property.2.2.1,
      p.val.property.2.2.2.1, fun a => ?_, y', hy', hf''⟩
    by_cases ha : a.val ∈ d'
    · have := A.valid.1.2.2.1 d' b r (lift p) p.val.val.2.2 (hlift p) ⟨a.val, ha⟩
      exact this.symm.trans (p.val.property.2.2.2.2.1 ⟨a.val, ha⟩)
    · have h0 : A.charts.coord b a (lift p) = 0 :=
        ((A.transitions.psi d' b r).symm ⟨p.val.val.2.2, p.2⟩).2 a ha
      have ht : p.val.val.2.1 a.val = 0 := p.val.property.2.2.2.1 a.val (fun h => ha (i h))
      show A.charts.coord b a (lift p) = p.val.val.2.1 a.val • p.val.val.1 a.val
      rw [h0, ht, zero_smul]
  have hfR : ∀ q : ↥(deformation A c b),
      deformationMap A (Finset.Subset.refl c) i r q ∈ R := fun q =>
    (A.transitions.psi d' b r ⟨q.val.2.2,
      deformation_extraZero_of_subset A (Finset.Subset.refl c) i q⟩).property
  have hlc : Continuous lift := continuous_subtype_val.comp
    ((A.transitions.psi d' b r).symm.continuous.comp (Continuous.subtype_mk
      (continuous_snd.comp (continuous_snd.comp
        (continuous_subtype_val.comp continuous_subtype_val))) _))
  refine
    { toFun := fun q => ⟨deformationMap A (Finset.Subset.refl c) i r q, hfR q⟩
      invFun := fun p => ⟨_, hmem p⟩
      left_inv := fun q => ?_
      right_inv := fun p => ?_
      continuous_toFun := Continuous.subtype_mk
        (deformationMap A (Finset.Subset.refl c) i r).continuous _
      continuous_invFun := Continuous.subtype_mk (Continuous.prod_mk
        (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))
        (Continuous.prod_mk (continuous_fst.comp (continuous_snd.comp
          (continuous_subtype_val.comp continuous_subtype_val))) hlc)) _ }
  · exact Subtype.ext (Prod.ext rfl (Prod.ext rfl (congrArg Subtype.val
      ((A.transitions.psi d' b r).symm_apply_apply ⟨q.val.2.2,
        deformation_extraZero_of_subset A (Finset.Subset.refl c) i q⟩))))
  · exact Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (congrArg Subtype.val
      ((A.transitions.psi d' b r).apply_symm_apply ⟨p.val.val.2.2, p.2⟩)))))

theorem proj_bij {c d' b : Finset ι} (i : c ⊆ d') (r : d' ⊆ b) {x : X}
    (hxb : x ∈ PhaseOne.regularFoot A b)
    (hf : MapsTo (deformationMap A (Finset.Subset.refl c) i r)
      (deformationSupport A c b ⟨{x}, isCompact_singleton⟩)ᶜ
      (deformationSupport A c d' ⟨{x}, isCompact_singleton⟩)ᶜ) (k : ℕ) :
    Function.Bijective (pm (R := ℚ) _ _
      (deformationMap A (Finset.Subset.refl c) i r) hf k) := by
  have hR : IsOpen {p : ↥(deformation A c d') | p.val.2.2 ∈ A.charts.footprint d' b} :=
    (A.charts.isOpen_footprint d' b r).preimage
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  have hemb : IsOpenEmbedding (deformationMap A (Finset.Subset.refl c) i r) :=
    hR.isOpenEmbedding_subtypeVal.comp (projHomeo A i r).isOpenEmbedding
  refine emb_bij (R := ℚ) _ hemb (deformationSupport A c d' ⟨{x}, isCompact_singleton⟩)
    (ImplicitAtlas.Impl.Full.XP.Completion.PCSheaf.isClosed_support A c d' _) ?_ _ ?_ hf k
  · intro p hp
    obtain ⟨yb, _, fb⟩ := hxb
    obtain ⟨w, h1, h2⟩ := foot_comp A (Finset.empty_subset d') r fb
    rw [foot_inj A h2 (supp_foot A hp)] at h1
    have hpR : p.val.2.2 ∈ A.charts.footprint d' b := by
      obtain ⟨_, z, hz⟩ := h1
      rw [← hz]
      exact (A.transitions.psi d' b _ ⟨yb, z⟩).property
    exact ⟨(projHomeo A i r).symm ⟨p, hpR⟩,
      congrArg Subtype.val ((projHomeo A i r).apply_symm_apply ⟨p, hpR⟩)⟩
  · ext p
    exact not_congr (deformationMap_support A (Finset.Subset.refl c) i r _ p).symm

/-! ## The structure maps on stalks -/

theorem transition_bij {a b c d' : Finset ι} (l : a ⊆ c) (i : c ⊆ d') (r : d' ⊆ b) {x : X}
    (hab : x ∈ PhaseOne.regularFoot A a ∧ x ∈ PhaseOne.regularFoot A b)
    (hcd : x ∈ PhaseOne.regularFoot A c ∧ x ∈ PhaseOne.regularFoot A d')
    (hf : MapsTo (deformationMap A l i r)
      (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ
      (deformationSupport A c d' ⟨{x}, isCompact_singleton⟩)ᶜ) (k : ℕ) :
    Function.Bijective (pm (R := ℚ) _ _ (deformationMap A l i r) hf k) := by
  have h1 : MapsTo (deformationMap A l (i.trans r) (Finset.Subset.refl b))
      (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ
      (deformationSupport A c b ⟨{x}, isCompact_singleton⟩)ᶜ := fun p hp h =>
    hp ((deformationMap_support A l (i.trans r) (Finset.Subset.refl b) _ p).1 h)
  have h2 : MapsTo (deformationMap A (Finset.Subset.refl c) i r)
      (deformationSupport A c b ⟨{x}, isCompact_singleton⟩)ᶜ
      (deformationSupport A c d' ⟨{x}, isCompact_singleton⟩)ᶜ := fun p hp h =>
    hp ((deformationMap_support A (Finset.Subset.refl c) i r _ p).1 h)
  have b1 := face_bij A l (i.trans r) hab.1 hcd.1 hab.2 h1 k
  have b2 := proj_bij A i r hab.2 h2 k
  exact tri_comp (hf := h1) (hg := h2) b1 b2 (fun p => DFunLike.congr_fun
    (deformationMap_comp A l (i.trans r) (Finset.Subset.refl b) (Finset.Subset.refl c) i r) p)

theorem transition_stalk {a b c d' : Finset ι} (l : a ⊆ c) (i : c ⊆ d') (r : d' ⊆ b) {x : X}
    (hab : x ∈ PhaseOne.regularFoot A a ∧ x ∈ PhaseOne.regularFoot A b)
    (hcd : x ∈ PhaseOne.regularFoot A c ∧ x ∈ PhaseOne.regularFoot A d') :
    Function.Bijective (HomologicalComplex.homologyMap
      (partialTransition A l i r ⟨{x}, isCompact_singleton⟩) 0) := by
  have hf : MapsTo (deformationMap A l i r)
      (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ
      (deformationSupport A c d' ⟨{x}, isCompact_singleton⟩)ᶜ := fun p hp h =>
    hp ((deformationMap_support A l i r _ p).1 h)
  obtain ⟨φ, hφ⟩ : ∃ φ : singularPair ℚ
        (deformationSupport A a b ⟨{x}, isCompact_singleton⟩)ᶜ ⟶
      singularPair ℚ (deformationSupport A c d' ⟨{x}, isCompact_singleton⟩)ᶜ,
      φ = pairMap ℚ _ _ (deformationMap A l i r) hf := ⟨_, rfl⟩
  have hq : QuasiIso φ := ⟨fun q =>
    (quasiIsoAt_iff_isIso_homologyMap φ q).2 ((ConcreteCategory.isIso_iff_bijective _).2 (by
      rw [hφ]
      exact transition_bij A l i r hab hcd hf q))⟩
  have he : QuasiIso (HomologicalComplex.extendMap φ
      (chainIndex (d + ∑ a : ι, (A.charts.dim a : ℤ)))) :=
    (HomologicalComplex.quasiIso_extendMap_iff (φ := φ)
      (e := chainIndex (d + ∑ a : ι, (A.charts.dim a : ℤ)))).2 hq
  have h0 : IsIso (HomologicalComplex.homologyMap (HomologicalComplex.extendMap φ
      (chainIndex (d + ∑ a : ι, (A.charts.dim a : ℤ)))) 0) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 0).1 (he.quasiIsoAt 0)
  have h1 := (ConcreteCategory.isIso_iff_bijective _).1 h0
  subst hφ
  exact h1

/-! ## The theorem -/

theorem proved : ImplicitAtlas.Full.XP.PureComparisonParts.PartialPurityStatement := by
  intro X _ _ _ ι _ _ d A
  refine ⟨isOpen_V A, cover A, fun I J K h1 h2 x hx => sandwich A h1 h2 hx.1 hx.2,
    fun I J x hx => union_mem A hx.1 hx.2, fun I J h => pure A h, ?_, ?_⟩
  · intro x I J _ hx
    exact vanishes_regrade (d + ∑ a : ι, (A.charts.dim a : ℤ))
      (singularPair ℚ (deformationSupport A I J ⟨{x}, isCompact_singleton⟩)ᶜ) 0
      (fun q _ => isZero_of_support_empty _
        (eq_empty_of_forall_not_mem fun p hp => hx (supp_feet A hp)) q)
  · intro x a b c d' l i r hab hcd
    exact transition_stalk A l i r hab hcd

end ImplicitAtlas.Impl.Full.XP.Completion.PCPurity
end
