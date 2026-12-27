import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout.Cells

/-!
# The piecewise linear pushout

Both complexes are cut by one arrangement of hyperplanes of `ℝⁿ`, containing the facets and the
equations of the images of the faces of `F₁` and of `H`, and both are subdivided using the same
representative points in `ℝⁿ`.  The cells over the common part are identified.
-/

noncomputable section

open Finset
open scoped Classical

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout

open ImplicitAtlas.Specs.Full.XP.TrfFitting

variable {n : ℕ} {T : Type} [Fintype T]

/-- The `i`-th coordinate of `ℝⁿ`. -/
def coordL (i : Fin n) : VFC.Rn n →ₗ[ℝ] ℝ where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Linear parts of the inverse coordinates, the residual and the total mass of a face. -/
def gLam (q : T → VFC.Rn n) (L : VFC.Rn n →ₗ[ℝ] (T → ℝ)) :
    T ⊕ Fin n ⊕ Unit → (VFC.Rn n →ₗ[ℝ] ℝ) :=
  Sum.elim (fun v => (LinearMap.proj v).comp L)
    (Sum.elim (fun i => coordL i - (coordL i).comp ((linQ q).comp L))
      fun _ => (∑ v, LinearMap.proj v : (T → ℝ) →ₗ[ℝ] ℝ).comp L)

/-- Constant parts of these functionals. -/
def gKap (q : T → VFC.Rn n) (m : T → ℝ) : T ⊕ Fin n ⊕ Unit → ℝ :=
  Sum.elim (fun v => m v) (Sum.elim (fun i => -(linQ q m) i) fun _ => ∑ v, m v - 1)

theorem g_res (q : T → VFC.Rn n) (L : VFC.Rn n →ₗ[ℝ] (T → ℝ)) (m : T → ℝ) (i : Fin n)
    (z : VFC.Rn n) :
    gLam q L (.inr (.inl i)) z + gKap q m (.inr (.inl i)) = (z - lin q (L z + m)) i := by
  have e : (z - lin q (L z + m)) i = z i - ((linQ q (L z)) i + (linQ q m) i) := by
    rw [← linQ_apply, map_add]
    rfl
  rw [e]
  show z i - (linQ q (L z)) i + -(linQ q m) i = _
  ring

theorem g_total (q : T → VFC.Rn n) (L : VFC.Rn n →ₗ[ℝ] (T → ℝ)) (m : T → ℝ) (z : VFC.Rn n) :
    gLam q L (.inr (.inr ())) z + gKap q m (.inr (.inr ())) = ∑ v, (L z + m) v - 1 := by
  show (∑ v, LinearMap.proj v : (T → ℝ) →ₗ[ℝ] ℝ) (L z) + (∑ v, m v - 1) = _
  rw [LinearMap.sum_apply]
  simp only [LinearMap.proj_apply, Pi.add_apply, sum_add_distrib]
  ring

theorem proved : PLPushout := by
  intro n V U _ _ F F₁ p H r hF hF₁ hsub hH hinj hinjH
  have inj1 : ∀ a : F₁, Set.InjOn (lin p) (face a.1) := fun a =>
    hinj.mono fun x hx => mem_real.2 ⟨a.1, a.2, hx⟩
  have inj2 : ∀ a : H, Set.InjOn (lin r) (face a.1) := fun a =>
    hinjH.mono fun x hx => mem_real.2 ⟨a.1, a.2, hx⟩
  choose L1 m1 h1 using fun a : F₁ => exists_leftInv p a.1 (inj1 a)
  choose L2 m2 h2 using fun a : H => exists_leftInv r a.1 (inj2 a)
  set lam : (F₁ × (V ⊕ Fin n ⊕ Unit)) ⊕ (H × (U ⊕ Fin n ⊕ Unit)) → (VFC.Rn n →ₗ[ℝ] ℝ) :=
    Sum.elim (fun x => gLam p (L1 x.1) x.2) (fun x => gLam r (L2 x.1) x.2) with hlam
  set kap : (F₁ × (V ⊕ Fin n ⊕ Unit)) ⊕ (H × (U ⊕ Fin n ⊕ Unit)) → ℝ :=
    Sum.elim (fun x => gKap p (m1 x.1) x.2) (fun x => gKap r (m2 x.1) x.2) with hkap
  set h : (F₁ × (V ⊕ Fin n ⊕ Unit)) ⊕ (H × (U ⊕ Fin n ⊕ Unit)) → VFC.Rn n → ℝ :=
    fun m z => lam m z + kap m with hhdef
  have hh : ∀ m z, h m z = lam m z + kap m := fun _ _ => rfl
  set g1 : Finset V → VFC.Rn n → V → ℝ :=
    fun a z => if ha : a ∈ F₁ then L1 ⟨a, ha⟩ z + m1 ⟨a, ha⟩ else 0 with hg1
  set g2 : Finset U → VFC.Rn n → U → ℝ :=
    fun a z => if ha : a ∈ H then L2 ⟨a, ha⟩ z + m2 ⟨a, ha⟩ else 0 with hg2
  have eg1 : ∀ (a : Finset V) (ha : a ∈ F₁) z, g1 a z = L1 ⟨a, ha⟩ z + m1 ⟨a, ha⟩ :=
    fun a ha z => dif_pos ha
  have eg2 : ∀ (a : Finset U) (ha : a ∈ H) z, g2 a z = L2 ⟨a, ha⟩ z + m2 ⟨a, ha⟩ :=
    fun a ha z => dif_pos ha
  let S1 : Side n _ h V p :=
    { C := F
      A := F₁
      hC := hF
      hA := hF₁
      g := g1
      left := fun a ha w hw hw0 => by
        rw [eg1 a ha]
        exact h1 ⟨a, ha⟩ w hw hw0
      k := fun a ha x => .inl (⟨a, ha⟩, x)
      coord := fun a ha v z => by
        rw [eg1 a ha]
        rfl
      res := fun a ha i z => by
        rw [eg1 a ha]
        exact g_res p _ _ i z
      total := fun a ha z => by
        rw [eg1 a ha]
        exact g_total p _ _ z }
  let S2 : Side n _ h U r :=
    { C := H
      A := H
      hC := hH
      hA := hH
      g := g2
      left := fun a ha w hw hw0 => by
        rw [eg2 a ha]
        exact h2 ⟨a, ha⟩ w hw hw0
      k := fun a ha x => .inr (⟨a, ha⟩, x)
      coord := fun a ha v z => by
        rw [eg2 a ha]
        rfl
      res := fun a ha i z => by
        rw [eg2 a ha]
        exact g_res r _ _ i z
      total := fun a ha z => by
        rw [eg2 a ha]
        exact g_total r _ _ z }
  set c : (((F₁ × (V ⊕ Fin n ⊕ Unit)) ⊕ (H × (U ⊕ Fin n ⊕ Unit))) → SignType) → VFC.Rn n :=
    fun τ => if h' : ∃ z, sgM h z = τ then h'.choose else 0 with hcdef
  have hc : ∀ z, sgM h (c (sgM h z)) = sgM h z := by
    intro z
    have h' : ∃ z', sgM h z' = sgM h z := ⟨z, rfl⟩
    have e : c (sgM h z) = h'.choose := dif_pos h'
    rw [e]
    exact h'.choose_spec
  have s2A : ∀ t : Cell lam kap S2, supp t.1 ∈ S2.A := fun t =>
    (cellPt_face lam kap S2 c hh hc t).2
  set Rel : Cell lam kap S1 → Cell lam kap S2 → Prop :=
    fun s t => supp s.1 ∈ F₁ ∧ mpart s.1 = mpart t.1 with hRel
  have real1 : ∀ s : Cell lam kap S1, supp s.1 ∈ F₁ → cellPt lam kap S1 c s ∈ real F₁ :=
    fun s hs => mem_real.2 ⟨_, hs, (cellPt_face lam kap S1 c hh hc s).1⟩
  have uniqS : ∀ s s' t, Rel s t → Rel s' t → s = s' := by
    intro s s' t hs hs'
    have e1 : lin p (cellPt lam kap S1 c s) = lin p (cellPt lam kap S1 c s') := by
      rw [(cellPt_canon lam kap S1 c hh hc s hs.1).1,
        (cellPt_canon lam kap S1 c hh hc s' hs'.1).1, hs.2, hs'.2]
    have e2 := hinj (real1 s hs.1) (real1 s' hs'.1) e1
    refine Subtype.ext ?_
    rw [← (cellPt_spec lam kap S1 c hh hc s).2, ← (cellPt_spec lam kap S1 c hh hc s').2, e2]
  have uniqT : ∀ s t t', Rel s t → Rel s t' → t = t' := by
    intro s t t' ht ht'
    have e1 : lin r (cellPt lam kap S2 c t) = lin r (cellPt lam kap S2 c t') := by
      rw [(cellPt_canon lam kap S2 c hh hc t (s2A t)).1,
        (cellPt_canon lam kap S2 c hh hc t' (s2A t')).1, ← ht.2, ← ht'.2]
    have e2 := hinjH (cellPt_spec lam kap S2 c hh hc t).1 (cellPt_spec lam kap S2 c hh hc t').1 e1
    refine Subtype.ext ?_
    rw [← (cellPt_spec lam kap S2 c hh hc t).2, ← (cellPt_spec lam kap S2 c hh hc t').2, e2]
  set W := Cell lam kap S1 ⊕ {t : Cell lam kap S2 // ¬∃ s, Rel s t} with hW
  set j1 : Cell lam kap S1 → W := Sum.inl with hj1
  set j2 : Cell lam kap S2 → W :=
    fun t => if ht : ∃ s, Rel s t then Sum.inl ht.choose else Sum.inr ⟨t, ht⟩ with hj2
  have j1inj : Function.Injective j1 := Sum.inl_injective
  have j2rel : ∀ s t, Rel s t → j2 t = j1 s := by
    intro s t hr
    have ht : ∃ s, Rel s t := ⟨s, hr⟩
    have e : j2 t = Sum.inl ht.choose := dif_pos ht
    rw [e, uniqS _ _ _ ht.choose_spec hr]
  have j2inl : ∀ s t, j2 t = j1 s → Rel s t := by
    intro s t e
    by_cases ht : ∃ s, Rel s t
    · have e' : j2 t = Sum.inl ht.choose := dif_pos ht
      rw [e'] at e
      rw [← Sum.inl_injective e]
      exact ht.choose_spec
    · have e' : j2 t = Sum.inr ⟨t, ht⟩ := dif_neg ht
      rw [e'] at e
      cases e
  have j2inj : Function.Injective j2 := by
    intro t t' e
    by_cases ht : ∃ s, Rel s t
    · obtain ⟨s, hs⟩ := ht
      exact uniqT s t t' hs (j2inl s t' (e.symm.trans (j2rel s t hs)))
    · have e1 : j2 t = Sum.inr ⟨t, ht⟩ := dif_neg ht
      by_cases ht' : ∃ s, Rel s t'
      · obtain ⟨s, hs⟩ := ht'
        exact absurd ⟨s, j2inl s t (e.trans (j2rel s t' hs))⟩ ht
      · have e2 : j2 t' = Sum.inr ⟨t', ht'⟩ := dif_neg ht'
        rw [e1, e2] at e
        exact congrArg Subtype.val (Sum.inr_injective e)
  set a : W → V → ℝ := Sum.elim (cellPt lam kap S1 c) (fun _ => 0) with ha
  set b : W → U → ℝ := Sum.elim
    (fun s => if ht : ∃ t, Rel s t then cellPt lam kap S2 c ht.choose else 0)
    (fun t => cellPt lam kap S2 c t.1) with hb
  have aj : ∀ s, a (j1 s) = cellPt lam kap S1 c s := fun _ => rfl
  have bj : ∀ t, b (j2 t) = cellPt lam kap S2 c t := by
    intro t
    by_cases ht : ∃ s, Rel s t
    · obtain ⟨s, hs⟩ := ht
      rw [j2rel s t hs]
      have h' : ∃ t, Rel s t := ⟨t, hs⟩
      have e : b (j1 s) = cellPt lam kap S2 c h'.choose := dif_pos h'
      rw [e, uniqT _ _ _ h'.choose_spec hs]
    · have e : j2 t = Sum.inr ⟨t, ht⟩ := dif_neg ht
      rw [e]
      rfl
  have lina : ∀ z : W → ℝ, lin p (lin a z) = ∑ w, z w • lin p (a w) := by
    intro z
    rw [← linQ_apply]
    show linQ p (∑ w, z w • a w) = _
    rw [map_sum]
    exact sum_congr rfl fun w _ => by rw [map_smul, linQ_apply]
  have linb : ∀ z : W → ℝ, lin r (lin b z) = ∑ w, z w • lin r (b w) := by
    intro z
    rw [← linQ_apply]
    show linQ r (∑ w, z w • b w) = _
    rw [map_sum]
    exact sum_congr rfl fun w _ => by rw [map_smul, linQ_apply]
  have bij1 := cplx_bijOn lam kap S1 c hh hc j1inj a aj
  have bij2 := cplx_bijOn lam kap S2 c hh hc j2inj b bj
  refine ⟨W, inferInstance, cplx lam kap S1 c j1, cplx lam kap S2 c j2, a, b,
    cplx_isComplex lam kap S1 c j1, cplx_isComplex lam kap S2 c j2, bij1, bij2,
    cplx_face lam kap S1 c j1 a aj, cplx_face lam kap S2 c j2 b bj, ?_⟩
  intro z hz z' hz'
  obtain ⟨u1, hu1, ez⟩ := exists_extend lam kap S1 c j1inj hz
  obtain ⟨u2, hu2, ez'⟩ := exists_extend lam kap S2 c j2inj hz'
  have hx : lin a z = ∑ s, u1 s • cellPt lam kap S1 c s := by
    rw [ez]
    exact lin_extend lam kap S1 c j1inj a aj u1
  have hy : lin b z' = ∑ t, u2 t • cellPt lam kap S2 c t := by
    rw [ez']
    exact lin_extend lam kap S2 c j2inj b bj u2
  obtain ⟨top, htop0, htop, hPtop⟩ := rep_face lam kap S1 c hh hc hu1
  constructor
  · intro e
    subst e
    have key : ∀ s, u1 s ≠ 0 → ∃ t, Rel s t := by
      intro s hs
      have h3 : z (j1 s) = u1 s := by rw [ez, j1inj.extend_apply]
      have h4 : Function.extend j2 u2 0 (j1 s) ≠ 0 := by
        rw [← ez', h3]
        exact hs
      obtain ⟨t, ht, -⟩ := extend_ne_zero j2inj h4
      exact ⟨t, j2inl s t ht⟩
    have htopF : supp top.1 ∈ F₁ := (key top htop0.ne').choose_spec.1
    refine ⟨?_, ?_⟩
    · rw [hx]
      exact mem_real.2 ⟨_, htopF, hPtop⟩
    · rw [lina, linb]
      refine sum_congr rfl fun w _ => ?_
      by_cases hw : z w = 0
      · rw [hw, zero_smul, zero_smul]
      have hw' : Function.extend j1 u1 0 w ≠ 0 := by rwa [← ez]
      obtain ⟨s, rfl, hs⟩ := extend_ne_zero j1inj hw'
      obtain ⟨t, ht⟩ := key s hs
      have eb : b (j1 s) = cellPt lam kap S2 c t := by rw [← j2rel s t ht, bj]
      rw [aj, eb, (cellPt_canon lam kap S1 c hh hc s ht.1).1,
        (cellPt_canon lam kap S2 c hh hc t (s2A t)).1, ht.2]
  · rintro ⟨hxF, hxy⟩
    have hyH : lin b z' ∈ real H := bij2.mapsTo hz'
    obtain ⟨A0, hA0, hxA0⟩ := mem_real.1 hxF
    obtain ⟨B0, hB0, hyB0⟩ := mem_real.1 hyH
    have hsx : sg (cellL lam p) (cellC kap) (lin a z) = top.1 := by
      rw [hx]
      exact sg_P (cellL lam p) (cellC kap) (real S1.C) (cellReps lam kap S1 c hh hc) hu1 top htop0
        htop
    have hsupp : ∀ s, u1 s ≠ 0 → supp s.1 ∈ F₁ := by
      intro s hs
      refine hF₁ A0 hA0 _ fun v hv => ?_
      have h3 := supp_mono (htop s hs) hv
      have h4 := (mem_filter.1 h3).2
      rw [← hsx, sg_coord] at h4
      exact hxA0.2.2 v fun e => h4 (sign_eq_zero_iff.2 e)
    set y : Cell lam kap S1 → U → ℝ := fun s => g2 B0 (c (mpart s.1)) with hydef
    have hy1 : ∀ s, u1 s ≠ 0 → y s ∈ face B0 ∧ lin r (y s) = c (mpart s.1) ∧
        sgM h (c (mpart s.1)) = mpart s.1 := by
      intro s hs
      have hcs := (cellPt_canon lam kap S1 c hh hc s (hsupp s hs)).2
      have hz0 : ∀ m, Ok (h m (c (mpart s.1)))
          (SignType.sign (h m (lin r (lin b z')))) := by
        intro m
        have e1 : SignType.sign (h m (c (mpart s.1))) = s.1 (.inr (.inr m)) := congrFun hcs m
        have e2 : SignType.sign (h m (lin r (lin b z'))) = top.1 (.inr (.inr m)) := by
          rw [← hsx, sg_pull, ← hh, hxy]
        unfold Ok
        rw [e1, e2]
        exact htop s hs (.inr (.inr m))
      obtain ⟨k1, k2⟩ := S2.transfer (a := B0) hB0 hyB0 hz0
      exact ⟨k1, k2, hcs⟩
    have hyreal : ∀ s, u1 s ≠ 0 → y s ∈ real H := fun s hs =>
      mem_real.2 ⟨B0, hB0, (hy1 s hs).1⟩
    have hsum : ∑ s ∈ univ.filter (fun s => u1 s ≠ 0), u1 s = 1 := by
      rw [← hu1.2.1]
      exact sum_subset (subset_univ _) fun s _ hs =>
        by_contra fun e => hs (mem_filter.2 ⟨mem_univ _, e⟩)
    let f : {s // u1 s ≠ 0} → Cell lam kap S2 := fun s =>
      ⟨sg (cellL lam r) (cellC kap) (y s.1),
        mem_R _ _ _ (hyreal s.1 s.2)⟩
    have hfm : ∀ s, mpart (f s).1 = mpart s.1.1 := by
      intro s
      funext m
      show sg (cellL lam r) (cellC kap) (y s.1) (.inr (.inr m)) = _
      rw [sg_pull, ← hh, (hy1 s.1 s.2).2.1]
      exact congrFun (hy1 s.1 s.2).2.2 m
    have hfr : ∀ s, Rel s.1 (f s) := fun s => ⟨hsupp s.1 s.2, (hfm s).symm⟩
    have hfpt : ∀ s, cellPt lam kap S2 c (f s) = y s.1 := by
      intro s
      refine hinjH (cellPt_spec lam kap S2 c hh hc (f s)).1 (hyreal s.1 s.2) ?_
      rw [(cellPt_canon lam kap S2 c hh hc (f s) (s2A _)).1, hfm, (hy1 s.1 s.2).2.1]
    have finj : Function.Injective f := by
      intro s s' e
      exact Subtype.ext (uniqS _ _ (f s) (hfr s) (e ▸ hfr s'))
    have hfle : ∀ s s', Le s.1.1 s'.1.1 → Le (f s).1 (f s').1 := by
      intro s s' hle k
      show sg (cellL lam r) (cellC kap) (y s.1) k = 0 ∨
        sg (cellL lam r) (cellC kap) (y s.1) k = sg (cellL lam r) (cellC kap) (y s'.1) k
      rcases k with v | u | m
      · have e : ∀ t : {s // u1 s ≠ 0},
            sg (cellL lam r) (cellC kap) (y t.1) (.inl v) =
              t.1.1 (.inr (.inr (S2.k B0 hB0 (.inl v)))) := by
          intro t
          rw [sg_coord]
          have h3 := congrFun (hy1 t.1 t.2).2.2 (S2.k B0 hB0 (.inl v))
          unfold sgM at h3
          rw [S2.coord B0 hB0] at h3
          exact h3
        rw [e, e]
        exact hle _
      · right
        cases u
        rw [sg_total, sg_total, (hy1 s.1 s.2).1.2.1, (hy1 s'.1 s'.2).1.2.1]
      · have e : ∀ t : {s // u1 s ≠ 0},
            sg (cellL lam r) (cellC kap) (y t.1) (.inr (.inr m)) = t.1.1 (.inr (.inr m)) :=
          fun t => congrFun (hfm t) m
        rw [e, e]
        exact hle _
    set u3 : Cell lam kap S2 → ℝ := Function.extend f (fun s => u1 s.1) 0 with hu3def
    have hsub1 : ∀ φ : Cell lam kap S1 → VFC.Rn n,
        ∑ s : {s // u1 s ≠ 0}, u1 s.1 • φ s.1 = ∑ s, u1 s • φ s := by
      intro φ
      rw [← sum_subtype (univ.filter fun s => u1 s ≠ 0) (fun s => by simp)
        (fun s => u1 s • φ s)]
      refine sum_subset (subset_univ _) fun s _ hs => ?_
      have h0 : u1 s = 0 := by_contra fun e => hs (mem_filter.2 ⟨mem_univ _, e⟩)
      rw [h0, zero_smul]
    have hu3 : IsRep (cellL lam r) (cellC kap) (real S2.C) u3 := by
      refine ⟨fun t => ?_, ?_, fun t t' ht ht' => ?_⟩
      · by_cases hf : ∃ s, f s = t
        · obtain ⟨s, rfl⟩ := hf
          rw [hu3def, finj.extend_apply]
          exact hu1.1 _
        · rw [hu3def, Function.extend_apply' _ _ _ hf]
          exact le_rfl
      · refine (sum_extend finj (fun s => u1 s.1) (fun _ x => x) fun _ => rfl).trans ?_
        rw [← hsum]
        exact (sum_subtype (univ.filter fun s => u1 s ≠ 0) (fun s => by simp) u1).symm
      · obtain ⟨s, rfl, hs⟩ := extend_ne_zero finj ht
        obtain ⟨s', rfl, hs'⟩ := extend_ne_zero finj ht'
        exact (hu1.2.2 s.1 s'.1 hs hs').imp (hfle s s') (hfle s' s)
    have hP3 : (∑ t, u3 t • cellPt lam kap S2 c t) = lin b z' := by
      have h3 : (∑ t, u3 t • cellPt lam kap S2 c t) ∈ real H := by
        obtain ⟨t, -, -, hP⟩ := rep_face lam kap S2 c hh hc hu3
        exact mem_real.2 ⟨_, (cellPt_face lam kap S2 c hh hc t).2, hP⟩
      refine hinjH h3 hyH ?_
      rw [← hxy, hx, ← linQ_apply, ← linQ_apply, map_sum, map_sum]
      have e3 : ∑ t, linQ r (u3 t • cellPt lam kap S2 c t) =
          ∑ s : {s // u1 s ≠ 0}, u1 s.1 • c (mpart s.1.1) := by
        refine (sum_extend finj (fun s => u1 s.1)
          (fun t x => linQ r (x • cellPt lam kap S2 c t)) fun t => by simp).trans (sum_congr rfl fun s _ => ?_)
        rw [map_smul, linQ_apply, hfpt, (hy1 s.1 s.2).2.1]
      rw [e3, hsub1 fun s => c (mpart s.1)]
      refine sum_congr rfl fun s _ => ?_
      by_cases hs : u1 s = 0
      · rw [hs, zero_smul, zero_smul, map_zero]
      rw [map_smul, linQ_apply, (cellPt_canon lam kap S1 c hh hc s (hsupp s hs)).1]
    have eu : u3 = u2 :=
      rep_unique (cellL lam r) (cellC kap) (real S2.C) (cellReps lam kap S2 c hh hc) u3 u2 hu3
        hu2 (hP3.trans hy)
    have ez3 : z' = Function.extend j2 u3 0 := by rw [eu, ← ez']
    funext w
    have val : ∀ s (hs : u1 s ≠ 0), z' (j1 s) = u1 s := by
      intro s hs
      rw [ez3, ← j2rel s (f ⟨s, hs⟩) (hfr ⟨s, hs⟩), j2inj.extend_apply, hu3def,
        finj.extend_apply]
    by_cases hw : z w = 0
    · rw [hw]
      symm
      by_contra hw'
      have h4 : Function.extend j2 u3 0 w ≠ 0 := by rwa [← ez3]
      obtain ⟨t, rfl, ht⟩ := extend_ne_zero j2inj h4
      obtain ⟨s, rfl, hs⟩ := extend_ne_zero finj ht
      apply hs
      rw [j2rel s.1 (f s) (hfr s), ez, j1inj.extend_apply] at hw
      exact hw
    · have hw' : Function.extend j1 u1 0 w ≠ 0 := by rwa [← ez]
      obtain ⟨s, rfl, hs⟩ := extend_ne_zero j1inj hw'
      rw [val s hs, ez, j1inj.extend_apply]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Cofinal.TriangFromTube.Glue.Main.Fit.Assembly.Pushout
end
