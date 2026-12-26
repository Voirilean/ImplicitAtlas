import ImplicitAtlas.Specs.Full.VA.VirtualCycleStatement

/-!
# Pardon Theorem 4.3.4: the virtual cone and the boundary long exact sequence

* `Split`: a degreewise splitting `H ≃ F[1] ⊕ G` of a diagram, in which the differential and
  the transition maps are those of the mapping cone of `u : F ⟶ G`.  Then the total complex of
  `H` is the mapping cone of the total map of `u`; in column `p` the isomorphism is
  `(x, y) ↦ ((-1)^p x, y)`.
* The long exact sequence of a mapping cone, on elements.
* Application to the diagram `absDiagram` of the cones `partialAbs`.
-/

open CategoryTheory TopologicalSpace
open scoped Classical DirectSum
noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact

open ImplicitAtlas ImplicitAtlas.Full ImplicitAtlas.Full.VA ImplicitAtlas.Full.HA

set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 1000000

/-! ## Elementwise homology -/

section Homology

variable {R : Type} [CommRing R] {C D : CochainComplex (ModuleCat.{0} R) ℤ}

theorem exists_cycle (i j : ℤ) (h : i + 1 = j) (z : C.X i) (hz : C.d i j z = 0) :
    ∃ c : C.cycles i, C.iCycles i c = z := by
  subst h
  have hz' : (C.sc i).g z = 0 := by
    have e : (ComplexShape.up ℤ).next i = i + 1 := by simp
    show C.d i ((ComplexShape.up ℤ).next i) z = 0
    rw [e]
    exact hz
  refine ⟨(C.sc i).moduleCatCyclesIso.inv ⟨z, hz'⟩, ?_⟩
  exact congrArg (fun f => f ⟨z, hz'⟩) (C.sc i).moduleCatCyclesIso_inv_iCycles

theorem d_iCycles_apply (i j : ℤ) (c : C.cycles i) : C.d i j (C.iCycles i c) = 0 := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.iCycles_d]
  rfl

theorem iCycles_injective (i : ℤ) : Function.Injective (C.iCycles i) :=
  (ModuleCat.mono_iff_injective (C.iCycles i)).1 inferInstance

theorem π_eq_zero_iff (i j : ℤ) (h : i + 1 = j) (c : C.cycles j) :
    C.homologyπ j c = 0 ↔ ∃ y : C.X i, C.d i j y = C.iCycles j c := by
  have hprev : (ComplexShape.up ℤ).prev j = i := by
    subst h
    simp
  have hex : (ShortComplex.mk (C.toCycles i j) (C.homologyπ j)
      (C.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (C.homologyIsCokernel i j hprev)
  have key : ∀ y : C.X i, C.iCycles j (C.toCycles i j y) = C.d i j y := by
    intro y
    rw [← ModuleCat.comp_apply, HomologicalComplex.toCycles_i]
  constructor
  · intro h0
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c h0
    exact ⟨y, (key y).symm.trans (congrArg _ hy)⟩
  · rintro ⟨y, hy⟩
    have hc : C.toCycles i j y = c := iCycles_injective j ((key y).trans hy)
    rw [← hc, ← ModuleCat.comp_apply, HomologicalComplex.toCycles_comp_homologyπ]
    rfl

theorem π_surjective (i : ℤ) : Function.Surjective (C.homologyπ i) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem map_π (f : C ⟶ D) (i : ℤ) (c : C.cycles i) :
    HomologicalComplex.homologyMap f i (C.homologyπ i c) =
      D.homologyπ i (HomologicalComplex.cyclesMap f i c) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.homologyπ_naturality]
  rfl

theorem iCycles_map (f : C ⟶ D) (i : ℤ) (c : C.cycles i) :
    D.iCycles i (HomologicalComplex.cyclesMap f i c) = f.f i (C.iCycles i c) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.cyclesMap_i]
  rfl

theorem map_inv_hom (e : C ≅ D) (i : ℤ) (x : C.homology i) :
    HomologicalComplex.homologyMap e.inv i (HomologicalComplex.homologyMap e.hom i x) = x := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.homologyMap_comp, e.hom_inv_id,
    HomologicalComplex.homologyMap_id]
  rfl

theorem map_comp_apply' {E : CochainComplex (ModuleCat.{0} R) ℤ} (f : C ⟶ D) (g : D ⟶ E)
    (i : ℤ) (x : C.homology i) :
    HomologicalComplex.homologyMap g i (HomologicalComplex.homologyMap f i x) =
      HomologicalComplex.homologyMap (f ≫ g) i x := by
  rw [HomologicalComplex.homologyMap_comp, ModuleCat.comp_apply]

end Homology

/-! ## The long exact sequence of a mapping cone -/

section ConeSequence

variable {R : Type} [CommRing R] {A B D : CochainComplex (ModuleCat.{0} R) ℤ}
  (u : A ⟶ B) (e : D ≅ cone u) (i : B ⟶ D) (hi : i ≫ e.hom = coneIncl u)

theorem sdiff (p : ℤ) (a : A.X (p + 1)) :
    (shiftComplex A 1).d p (p + 1) a = -(A.d (p + 1) (p + 1 + 1) a) := by
  rw [shiftComplex_d, ModuleCat.comp_apply]
  show shiftSign R 1 • A.d (p + 1) (p + 1 + 1) a = _
  rw [shiftSign_one, neg_one_smul]

theorem cdiff (p : ℤ) (a : A.X (p + 1)) (b : B.X p) :
    (cone u).d p (p + 1) ((a, b) : ↥(A.X (p + 1)) × ↥(B.X p)) =
      ((-(A.d (p + 1) (p + 1 + 1) a), u.f (p + 1) a + B.d p (p + 1) b) :
        ↥(A.X (p + 1 + 1)) × ↥(B.X (p + 1))) := by
  rw [cone_d]
  refine (coneD_apply u p a b).trans ?_
  rw [shiftSign_one, neg_one_smul]

theorem u_d (p q : ℤ) (a : A.X p) : B.d p q (u.f p a) = u.f q (A.d p q a) := by
  rw [← ModuleCat.comp_apply, HomologicalComplex.Hom.comm, ModuleCat.comp_apply]

include hi

theorem incl_hom (q : ℤ) (w : B.homology q) :
    HomologicalComplex.homologyMap e.hom q (HomologicalComplex.homologyMap i q w) =
      HomologicalComplex.homologyMap (coneIncl u) q w := by
  rw [map_comp_apply', hi]

theorem cone_exact_mid (q : ℤ) :
    Function.Exact (HomologicalComplex.homologyMap i q).hom
      (HomologicalComplex.homologyMap (e.hom ≫ coneProj u) q).hom := by
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  intro y
  constructor
  · intro hy
    obtain ⟨c, rfl⟩ := π_surjective (p + 1) y
    obtain ⟨d, hd⟩ : ∃ d, d = HomologicalComplex.cyclesMap e.hom (p + 1) c := ⟨_, rfl⟩
    have hy' : (shiftComplex A 1).homologyπ (p + 1)
        (HomologicalComplex.cyclesMap (coneProj u) (p + 1) d) = 0 := by
      rw [hd, ← map_π, ← map_π, map_comp_apply']
      exact hy
    obtain ⟨a', ha'⟩ := (π_eq_zero_iff p (p + 1) rfl _).1 hy'
    rw [iCycles_map] at ha'
    obtain ⟨z, hz⟩ : ∃ z : ↥(A.X (p + 1 + 1)) × ↥(B.X (p + 1)),
        z = (cone u).iCycles (p + 1) d := ⟨_, rfl⟩
    change ↥(A.X (p + 1)) at a'
    have h1 : -(A.d (p + 1) (p + 1 + 1) a') = z.1 := by
      rw [hz, ← sdiff]
      exact ha'
    have hz0 : (cone u).d (p + 1) (p + 1 + 1) z = 0 := by
      rw [hz]
      exact d_iCycles_apply _ _ _
    obtain ⟨z1, z2⟩ := z
    have hz0' := (cdiff u (p + 1) z1 z2).symm.trans hz0
    have hz2 : u.f (p + 1 + 1) z1 + B.d (p + 1) (p + 1 + 1) z2 = 0 := congrArg Prod.snd hz0'
    change -(A.d (p + 1) (p + 1 + 1) a') = z1 at h1
    have hb : B.d (p + 1) (p + 1 + 1) (z2 - u.f (p + 1) a') = 0 := by
      rw [map_sub, u_d, sub_eq_zero]
      have h3 : u.f (p + 1 + 1) z1 = -(u.f (p + 1 + 1) (A.d (p + 1) (p + 1 + 1) a')) := by
        rw [← h1, map_neg]
      rw [h3] at hz2
      exact (neg_add_eq_zero.1 hz2).symm
    obtain ⟨r, hr⟩ := exists_cycle (C := B) (p + 1) (p + 1 + 1) rfl _ hb
    refine ⟨B.homologyπ (p + 1) r, ?_⟩
    have key : HomologicalComplex.homologyMap (coneIncl u) (p + 1) (B.homologyπ (p + 1) r) =
        (cone u).homologyπ (p + 1) d := by
      rw [map_π, eq_comm, ← sub_eq_zero, ← map_sub, π_eq_zero_iff p (p + 1) rfl]
      refine ⟨((a', 0) : ↥(A.X (p + 1)) × ↥(B.X p)), ?_⟩
      rw [map_sub, iCycles_map, hr, ← hz]
      refine (cdiff u p a' 0).trans ?_
      show ((-(A.d (p + 1) (p + 1 + 1) a'), u.f (p + 1) a' + B.d p (p + 1) 0) :
          ↥(A.X (p + 1 + 1)) × ↥(B.X (p + 1))) =
        (z1, z2) - (0, z2 - u.f (p + 1) a')
      rw [Prod.mk_sub_mk, sub_zero, map_zero, add_zero, sub_sub_cancel, h1]
    have h4 := (incl_hom u e i hi (p + 1) (B.homologyπ (p + 1) r)).trans
      (key.trans (by rw [hd, ← map_π]))
    have h5 := congrArg (HomologicalComplex.homologyMap e.inv (p + 1)) h4
    rwa [map_inv_hom, map_inv_hom] at h5
  · rintro ⟨w, rfl⟩
    change HomologicalComplex.homologyMap (e.hom ≫ coneProj u) (p + 1)
      (HomologicalComplex.homologyMap i (p + 1) w) = 0
    rw [map_comp_apply', ← Category.assoc, hi, coneIncl_comp_coneProj,
      HomologicalComplex.homologyMap_zero]
    rfl

theorem cone_exact_incl (q : ℤ) (z : B.homology (q + 1)) :
    HomologicalComplex.homologyMap i (q + 1) z = 0 ↔
      ∃ (x : (shiftComplex A 1).cycles q) (x' : A.X (q + 1)) (r : B.cycles (q + 1)),
        HEq (((shiftComplex A 1).iCycles q).hom x) x' ∧
        (B.iCycles (q + 1)).hom r = (u.f (q + 1)).hom x' ∧
        (B.homologyπ (q + 1)).hom r = z := by
  have hzero : HomologicalComplex.homologyMap i (q + 1) z = 0 ↔
      HomologicalComplex.homologyMap (coneIncl u) (q + 1) z = 0 := by
    rw [← incl_hom u e i hi]
    constructor
    · intro h
      rw [h, map_zero]
    · intro h
      have := congrArg (HomologicalComplex.homologyMap e.inv (q + 1)) h
      rwa [map_inv_hom, map_zero] at this
  rw [hzero]
  constructor
  · intro h
    obtain ⟨r, rfl⟩ := π_surjective (q + 1) z
    rw [map_π, π_eq_zero_iff q (q + 1) rfl] at h
    obtain ⟨y, hy⟩ := h
    rw [iCycles_map] at hy
    change ↥(A.X (q + 1)) × ↥(B.X q) at y
    obtain ⟨a, b⟩ := y
    have hy' := (cdiff u q a b).symm.trans hy
    have h1 : -(A.d (q + 1) (q + 1 + 1) a) = 0 := congrArg Prod.fst hy'
    have h2 : u.f (q + 1) a + B.d q (q + 1) b = B.iCycles (q + 1) r := congrArg Prod.snd hy'
    have h1' : A.d (q + 1) (q + 1 + 1) a = 0 := neg_eq_zero.1 h1
    obtain ⟨x, hx⟩ := exists_cycle (C := shiftComplex A 1) q (q + 1) rfl a
      ((sdiff q a).trans h1)
    have hua : B.d (q + 1) (q + 1 + 1) (u.f (q + 1) a) = 0 := by
      rw [u_d, h1', map_zero]
    obtain ⟨r', hr'⟩ := exists_cycle (C := B) (q + 1) (q + 1 + 1) rfl _ hua
    refine ⟨x, a, r', heq_of_eq hx, hr', ?_⟩
    change B.homologyπ (q + 1) r' = B.homologyπ (q + 1) r
    rw [eq_comm, ← sub_eq_zero, ← map_sub, π_eq_zero_iff q (q + 1) rfl]
    refine ⟨b, ?_⟩
    rw [map_sub, hr', ← h2, add_sub_cancel_left]
  · rintro ⟨x, x', r, hx, hr, rfl⟩
    have hx' : (shiftComplex A 1).iCycles q x = x' := eq_of_heq hx
    change ↥(A.X (q + 1)) at x'
    have h1 : A.d (q + 1) (q + 1 + 1) x' = 0 := by
      have h0 := d_iCycles_apply (C := shiftComplex A 1) q (q + 1) x
      rw [hx'] at h0
      exact neg_eq_zero.1 ((sdiff q x').symm.trans h0)
    change HomologicalComplex.homologyMap (coneIncl u) (q + 1) (B.homologyπ (q + 1) r) = 0
    rw [map_π, π_eq_zero_iff q (q + 1) rfl]
    refine ⟨((x', 0) : ↥(A.X (q + 1)) × ↥(B.X q)), ?_⟩
    rw [iCycles_map]
    refine (cdiff u q x' 0).trans ?_
    show ((-(A.d (q + 1) (q + 1 + 1) x'), u.f (q + 1) x' + B.d q (q + 1) 0) :
        ↥(A.X (q + 1 + 1)) × ↥(B.X (q + 1))) = (0, B.iCycles (q + 1) r)
    rw [h1, neg_zero, map_zero, add_zero]
    exact congrArg (Prod.mk 0) hr.symm

omit hi in
theorem cone_exact_boundary (q : ℤ) (x : (shiftComplex A 1).cycles q) (x' : A.X (q + 1))
    (r : B.cycles (q + 1)) (hx : HEq (((shiftComplex A 1).iCycles q).hom x) x')
    (hr : (B.iCycles (q + 1)).hom r = (u.f (q + 1)).hom x') :
    (B.homologyπ (q + 1)).hom r = 0 ↔
      ∃ z : D.homology q, HomologicalComplex.homologyMap (e.hom ≫ coneProj u) q z =
        ((shiftComplex A 1).homologyπ q).hom x := by
  have hx' : (shiftComplex A 1).iCycles q x = x' := eq_of_heq hx
  change B.iCycles (q + 1) r = u.f (q + 1) x' at hr
  change B.homologyπ (q + 1) r = 0 ↔
    ∃ z : D.homology q, HomologicalComplex.homologyMap (e.hom ≫ coneProj u) q z =
      (shiftComplex A 1).homologyπ q x
  have h1 : A.d (q + 1) (q + 1 + 1) x' = 0 := by
    have h0 := d_iCycles_apply (C := shiftComplex A 1) q (q + 1) x
    rw [hx'] at h0
    exact neg_eq_zero.1 ((sdiff q x').symm.trans h0)
  rw [π_eq_zero_iff q (q + 1) rfl, hr]
  constructor
  · rintro ⟨b, hb⟩
    have hc : (cone u).d q (q + 1) ((x', -b) : ↥(A.X (q + 1)) × ↥(B.X q)) = 0 := by
      refine (cdiff u q x' (-b)).trans ?_
      rw [h1, neg_zero, map_neg, hb, add_neg_cancel]
      rfl
    obtain ⟨c, hc'⟩ := exists_cycle (C := cone u) q (q + 1) rfl _ hc
    refine ⟨HomologicalComplex.homologyMap e.inv q ((cone u).homologyπ q c), ?_⟩
    rw [map_comp_apply', ← Category.assoc, e.inv_hom_id, Category.id_comp, map_π]
    have : HomologicalComplex.cyclesMap (coneProj u) q c = x := by
      apply iCycles_injective (C := shiftComplex A 1) q
      rw [iCycles_map, hc', hx']
      rfl
    rw [this]
  · rintro ⟨z, hz⟩
    obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
    obtain ⟨w, hw⟩ := π_surjective (C := cone u) (p + 1)
      (HomologicalComplex.homologyMap e.hom (p + 1) z)
    have hz' : (shiftComplex A 1).homologyπ (p + 1)
        (x - HomologicalComplex.cyclesMap (coneProj u) (p + 1) w) = 0 := by
      rw [map_sub, ← map_π, hw, map_comp_apply', hz, sub_self]
    obtain ⟨y, hy⟩ := (π_eq_zero_iff p (p + 1) rfl _).1 hz'
    rw [map_sub, iCycles_map, hx'] at hy
    change ↥(A.X (p + 1)) at y
    obtain ⟨v, hv⟩ : ∃ v : ↥(A.X (p + 1 + 1)) × ↥(B.X (p + 1)),
        v = (cone u).iCycles (p + 1) w := ⟨_, rfl⟩
    have hv0 : (cone u).d (p + 1) (p + 1 + 1) v = 0 := by
      rw [hv]
      exact d_iCycles_apply _ _ _
    rw [← hv] at hy
    obtain ⟨a, b⟩ := v
    have hv0' := (cdiff u (p + 1) a b).symm.trans hv0
    have hv2 : u.f (p + 1 + 1) a + B.d (p + 1) (p + 1 + 1) b = 0 := congrArg Prod.snd hv0'
    have h2 : -(A.d (p + 1) (p + 1 + 1) y) = x' - a := (sdiff p y).symm.trans hy
    have h3 : x' = a - A.d (p + 1) (p + 1 + 1) y := by
      rw [sub_eq_add_neg, h2]
      abel
    refine ⟨-b - u.f (p + 1) y, ?_⟩
    rw [h3, map_sub, map_sub, map_neg, u_d, eq_neg_of_add_eq_zero_left hv2]

end ConeSequence

/-! ## The total complex of a diagram of cones -/

section Total

variable {R : Type} [CommRing R] {S : Type} [PartialOrder S] [Fintype S]

theorem castX_self (C : ComplexOf R) {a : ℤ} (h : a = a) (x : C.X a) : castX C h x = x := by
  simp [castX]

theorem flagSum_ext {F : Diagram R S} {q : ℤ} {N : Type} [AddCommGroup N] [Module R N]
    {f g : flagSum F q →ₗ[R] N}
    (h : ∀ (p : ℕ) (σ : BarFlag S p) (x : (flagValue F σ).X (q + (p : ℤ))),
      f (flagSumIn F p q (flagIn F p _ σ x)) = g (flagSumIn F p q (flagIn F p _ σ x))) : f = g := by
  refine DirectSum.linearMap_ext R fun p => ?_
  refine DirectSum.linearMap_ext R fun σ => ?_
  exact LinearMap.ext fun x => h p σ x

theorem flagHStep_in (F : Diagram R S) (p : ℕ) {a b : ℤ} (e : a = b) (σ : BarFlag S (p + 1))
    (x : (flagValue F σ).X a) :
    flagHStep F p e (flagIn F (p + 1) a σ x) =
      ∑ i : Fin (p + 2), ((-1 : R) ^ i.val) •
        flagIn F p b (flagFace σ i)
          (castX (flagValue F (flagFace σ i)) e ((flagFaceMap F σ i).f a x)) := by
  subst e
  simp only [castX_self]
  exact flagHorizontal_in F p a σ x

/-- A degreewise splitting of `H` as the diagram of mapping cones of `u : F ⟶ G`. -/
structure Split (F G H : Diagram R S) (u : DiagramHom F G) where
  α : ∀ (a b : S) (h : a ≤ b) (m n : ℤ), m + 1 = n → (H.obj a b h).X m →ₗ[R] (F.obj a b h).X n
  β : ∀ (a b : S) (h : a ≤ b) (m : ℤ), (H.obj a b h).X m →ₗ[R] (G.obj a b h).X m
  γ : ∀ (a b : S) (h : a ≤ b) (m n : ℤ), m + 1 = n → (F.obj a b h).X n →ₗ[R] (H.obj a b h).X m
  δ : ∀ (a b : S) (h : a ≤ b) (m : ℤ), (G.obj a b h).X m →ₗ[R] (H.obj a b h).X m
  αγ : ∀ a b h m n e x, α a b h m n e (γ a b h m n e x) = x
  αδ : ∀ a b h m n e y, α a b h m n e (δ a b h m y) = 0
  βγ : ∀ a b h m n e x, β a b h m (γ a b h m n e x) = 0
  βδ : ∀ a b h m y, β a b h m (δ a b h m y) = y
  total : ∀ a b h m n e z, γ a b h m n e (α a b h m n e z) + δ a b h m (β a b h m z) = z
  αd : ∀ a b h (m m' n n' : ℤ) (e : m + 1 = n) (e' : m' + 1 = n') (_ : m + 1 = m') z,
    α a b h m' n' e' ((H.obj a b h).d m m' z) = -((F.obj a b h).d n n' (α a b h m n e z))
  βd : ∀ a b h (m m' : ℤ) (e : m + 1 = m') z,
    β a b h m' ((H.obj a b h).d m m' z) =
      (u.app a b h).f m' (α a b h m m' e z) + (G.obj a b h).d m m' (β a b h m z)
  αmap : ∀ a b c d (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) m n e z,
    α c d i m n e ((H.map h i l r).f m z) = (F.map h i l r).f n (α a b h m n e z)
  βmap : ∀ a b c d (h : a ≤ b) (i : c ≤ d) (l : a ≤ c) (r : d ≤ b) m z,
    β c d i m ((H.map h i l r).f m z) = (G.map h i l r).f m (β a b h m z)

namespace Split

variable {F G H : Diagram R S} {u : DiagramHom F G} (s : Split F G H u)

theorem α_castX (a b : S) (h : a ≤ b) (m m' n : ℤ) (e : m = m') (e' : m' + 1 = n)
    (z : (H.obj a b h).X m) :
    s.α a b h m' n e' (castX (H.obj a b h) e z) = s.α a b h m n (e.symm ▸ e') z := by
  subst e
  rw [castX_self]

theorem castX_α (a b : S) (h : a ≤ b) (m n n' : ℤ) (e : m + 1 = n) (e' : n = n')
    (z : (H.obj a b h).X m) :
    castX (F.obj a b h) e' (s.α a b h m n e z) = s.α a b h m n' (e.trans e') z := by
  subst e'
  rw [castX_self]

theorem β_castX (a b : S) (h : a ≤ b) (m m' : ℤ) (e : m = m') (z : (H.obj a b h).X m) :
    s.β a b h m' (castX (H.obj a b h) e z) = castX (G.obj a b h) e (s.β a b h m z) := by
  subst e
  rw [castX_self, castX_self]

def fwd₁ (m : ℤ) : flagSum H m →ₗ[R] flagSum F (m + 1) :=
  DirectSum.toModule R ℕ _ fun p =>
    DirectSum.toModule R (BarFlag S p) _ fun σ =>
      ((-1 : R) ^ p) • ((flagSumIn F p (m + 1)).comp ((flagIn F p (m + 1 + (p : ℤ)) σ).comp
        (s.α _ _ _ (m + (p : ℤ)) (m + 1 + (p : ℤ)) (by omega))))

def fwd₂ (m : ℤ) : flagSum H m →ₗ[R] flagSum G m :=
  DirectSum.toModule R ℕ _ fun p =>
    DirectSum.toModule R (BarFlag S p) _ fun σ =>
      (flagSumIn G p m).comp ((flagIn G p (m + (p : ℤ)) σ).comp (s.β _ _ _ (m + (p : ℤ))))

def bwd₁ (m : ℤ) : flagSum F (m + 1) →ₗ[R] flagSum H m :=
  DirectSum.toModule R ℕ _ fun p =>
    DirectSum.toModule R (BarFlag S p) _ fun σ =>
      ((-1 : R) ^ p) • ((flagSumIn H p m).comp ((flagIn H p (m + (p : ℤ)) σ).comp
        (s.γ _ _ _ (m + (p : ℤ)) (m + 1 + (p : ℤ)) (by omega))))

def bwd₂ (m : ℤ) : flagSum G m →ₗ[R] flagSum H m :=
  DirectSum.toModule R ℕ _ fun p =>
    DirectSum.toModule R (BarFlag S p) _ fun σ =>
      (flagSumIn H p m).comp ((flagIn H p (m + (p : ℤ)) σ).comp (s.δ _ _ _ (m + (p : ℤ))))

theorem fwd₁_in (m : ℤ) (p : ℕ) (σ : BarFlag S p) (w : (flagValue H σ).X (m + (p : ℤ))) :
    s.fwd₁ m (flagSumIn H p m (flagIn H p _ σ w)) =
      ((-1 : R) ^ p) • flagSumIn F p (m + 1) (flagIn F p (m + 1 + (p : ℤ)) σ
        (s.α _ _ _ (m + (p : ℤ)) (m + 1 + (p : ℤ)) (by omega) w)) := by
  simp only [fwd₁, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.smul_apply,
    LinearMap.comp_apply]
  all_goals rfl

theorem fwd₂_in (m : ℤ) (p : ℕ) (σ : BarFlag S p) (w : (flagValue H σ).X (m + (p : ℤ))) :
    s.fwd₂ m (flagSumIn H p m (flagIn H p _ σ w)) =
      flagSumIn G p m (flagIn G p (m + (p : ℤ)) σ (s.β _ _ _ (m + (p : ℤ)) w)) := by
  simp only [fwd₂, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  all_goals rfl

theorem bwd₁_in (m : ℤ) (p : ℕ) (σ : BarFlag S p) (x : (flagValue F σ).X (m + 1 + (p : ℤ))) :
    s.bwd₁ m (flagSumIn F p (m + 1) (flagIn F p _ σ x)) =
      ((-1 : R) ^ p) • flagSumIn H p m (flagIn H p (m + (p : ℤ)) σ
        (s.γ _ _ _ (m + (p : ℤ)) (m + 1 + (p : ℤ)) (by omega) x)) := by
  simp only [bwd₁, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.smul_apply,
    LinearMap.comp_apply]
  all_goals rfl

theorem bwd₂_in (m : ℤ) (p : ℕ) (σ : BarFlag S p) (y : (flagValue G σ).X (m + (p : ℤ))) :
    s.bwd₂ m (flagSumIn G p m (flagIn G p _ σ y)) =
      flagSumIn H p m (flagIn H p (m + (p : ℤ)) σ (s.δ _ _ _ (m + (p : ℤ)) y)) := by
  simp only [bwd₂, flagSumIn, flagIn, DirectSum.toModule_lof, LinearMap.comp_apply]
  all_goals rfl

theorem neg_one_pow_sq (p : ℕ) : ((-1 : R) ^ p) * ((-1 : R) ^ p) = 1 := by
  rw [← mul_pow, neg_mul_neg, one_mul, one_pow]

def equiv (m : ℤ) : flagSum H m ≃ₗ[R] flagSum F (m + 1) × flagSum G m :=
  LinearEquiv.ofLinear ((s.fwd₁ m).prod (s.fwd₂ m)) ((s.bwd₁ m).coprod (s.bwd₂ m))
    (by
      apply LinearMap.prod_ext
      · refine flagSum_ext fun p σ x => ?_
        simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.coprod_apply, map_zero,
          add_zero, LinearMap.prod_apply, Pi.prod, LinearMap.id_apply]
        rw [bwd₁_in, map_smul, map_smul, fwd₁_in, fwd₂_in, s.αγ, s.βγ]
        refine Prod.ext ?_ ?_
        · show _ • _ • _ = _
          rw [smul_smul, neg_one_pow_sq, one_smul]
        · show _ • _ = _
          rw [map_zero, map_zero, smul_zero]
      · refine flagSum_ext fun p σ y => ?_
        simp only [LinearMap.comp_apply, LinearMap.inr_apply, LinearMap.coprod_apply, map_zero,
          zero_add, LinearMap.prod_apply, Pi.prod, LinearMap.id_apply]
        rw [bwd₂_in, fwd₁_in, fwd₂_in, s.αδ, s.βδ]
        refine Prod.ext ?_ rfl
        show _ • _ = _
        rw [map_zero, map_zero, smul_zero])
    (by
      refine flagSum_ext fun p σ w => ?_
      simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply, Pi.prod,
        LinearMap.id_apply]
      rw [fwd₁_in, fwd₂_in, map_smul, bwd₁_in, bwd₂_in, smul_smul, neg_one_pow_sq, one_smul,
        ← map_add, ← map_add, s.total])

theorem comm₁ (m : ℤ) (z : flagSum H m) :
    s.fwd₁ (m + 1) (flagD H m z) = -(flagD F (m + 1) (s.fwd₁ m z)) := by
  have key : (s.fwd₁ (m + 1)).comp (flagD H m) = -((flagD F (m + 1)).comp (s.fwd₁ m)) := by
    refine flagSum_ext fun p σ w => ?_
    simp only [LinearMap.comp_apply, LinearMap.neg_apply]
    cases p with
    | zero =>
      rw [flagD_zero_in, flagInternal_in, s.fwd₁_in (m + 1), s.fwd₁_in m]
      simp only [pow_zero, one_smul]
      rw [flagD_zero_in, flagInternal_in, ← map_neg, ← map_neg]
      exact congrArg _ (congrArg _ (s.αd _ _ _ _ _ _ _ _ _ (by omega) w))
    | succ p =>
      rw [flagD_succ_in, flagInternal_in, flagHStep_in, s.fwd₁_in m]
      simp only [map_add, map_smul, map_sum, s.fwd₁_in (m + 1)]
      rw [flagD_succ_in, flagInternal_in, flagHStep_in]
      simp only [map_sum, map_smul, smul_add, Finset.smul_sum, smul_smul, neg_add,
        ← Finset.sum_neg_distrib]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
      · have e : s.α _ _ _ (m + 1 + (p : ℤ)) (m + 1 + 1 + (p : ℤ)) (by omega)
            (castX (flagValue H (flagFace σ i)) (flag_succ_eq m p)
              ((flagFaceMap H σ i).f _ w)) =
            (flagFaceMap F σ i).f _ (s.α _ _ _ (m + ((p + 1 : ℕ) : ℤ)) (m + 1 + 1 + (p : ℤ))
              (by omega) w) :=
          (s.α_castX _ _ _ _ _ _ _ _ _).trans (s.αmap _ _ _ _ _ _ _ _ _ _ _ _)
        have e' : castX (flagValue F (flagFace σ i)) (flag_succ_eq (m + 1) p)
            ((flagFaceMap F σ i).f _ (s.α _ _ _ (m + ((p + 1 : ℕ) : ℤ))
              (m + 1 + ((p + 1 : ℕ) : ℤ)) (by omega) w)) =
            (flagFaceMap F σ i).f _ (s.α _ _ _ (m + ((p + 1 : ℕ) : ℤ)) (m + 1 + 1 + (p : ℤ))
              (by omega) w) := by
          have h1 : ∀ (C D : ComplexOf R) (f : C ⟶ D) (a b : ℤ) (h : a = b) (x : C.X a),
              castX D h (f.f a x) = f.f b (castX C h x) := by
            intro C D f a b h x
            subst h
            rw [castX_self, castX_self]
          exact (h1 _ _ _ _ _ _ _).trans (congrArg _ (s.castX_α _ _ _ _ _ _ _ _ _))
        rw [← neg_smul]
        refine congrArg₂ (· • ·) (by rw [pow_succ]; ring) ?_
        exact congrArg _ (congrArg _ (e.trans e'.symm))
      · rw [neg_one_pow_sq, one_smul, one_smul, ← map_neg, ← map_neg]
        exact congrArg _ (congrArg _ (s.αd _ _ _ _ _ _ _ _ _ (by omega) w))
  exact LinearMap.congr_fun key z

theorem comm₂ (m : ℤ) (z : flagSum H m) :
    s.fwd₂ (m + 1) (flagD H m z) =
      flagSumMap u (m + 1) (s.fwd₁ m z) + flagD G m (s.fwd₂ m z) := by
  have key : (s.fwd₂ (m + 1)).comp (flagD H m) =
      (flagSumMap u (m + 1)).comp (s.fwd₁ m) + (flagD G m).comp (s.fwd₂ m) := by
    refine flagSum_ext fun p σ w => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply]
    cases p with
    | zero =>
      rw [fwd₁_in, fwd₂_in, flagD_zero_in, flagD_zero_in, flagInternal_in, flagInternal_in,
        fwd₂_in, pow_zero, one_smul, flagSumMap_in, flagColumnMap_in, ← map_add, ← map_add]
      exact congrArg _ (congrArg _ (s.βd _ _ _ _ _ (by omega) w))
    | succ p =>
      rw [fwd₁_in, fwd₂_in, flagD_succ_in, flagD_succ_in, flagInternal_in, flagInternal_in,
        flagHStep_in, flagHStep_in, map_smul, flagSumMap_in, flagColumnMap_in]
      simp only [map_add, map_smul, map_sum]
      have ha : m + ((p + 1 : ℕ) : ℤ) + 1 = m + 1 + ((p + 1 : ℕ) : ℤ) := by omega
      have h2 : s.β (σ 0) (σ (Fin.last (p + 1))) (σ.monotone (Fin.zero_le _))
          (m + 1 + ((p + 1 : ℕ) : ℤ))
          ((flagValue H σ).d (m + ((p + 1 : ℕ) : ℤ)) (m + 1 + ((p + 1 : ℕ) : ℤ)) w) =
          @id ((flagValue G σ).X (m + 1 + ((p + 1 : ℕ) : ℤ)))
            ((u.app (σ 0) (σ (Fin.last (p + 1))) (σ.monotone (Fin.zero_le _))).f
              (m + 1 + ((p + 1 : ℕ) : ℤ))
              (s.α (σ 0) (σ (Fin.last (p + 1))) (σ.monotone (Fin.zero_le _))
                (m + ((p + 1 : ℕ) : ℤ)) (m + 1 + ((p + 1 : ℕ) : ℤ)) ha w)) +
            (flagValue G σ).d (m + ((p + 1 : ℕ) : ℤ)) (m + 1 + ((p + 1 : ℕ) : ℤ))
              (s.β (σ 0) (σ (Fin.last (p + 1))) (σ.monotone (Fin.zero_le _))
                (m + ((p + 1 : ℕ) : ℤ)) w) :=
        s.βd _ _ _ _ _ ha w
      have h3 : ∀ i : Fin (p + 2), s.β _ _ _ (m + 1 + (p : ℤ))
          (castX (flagValue H (flagFace σ i)) (flag_succ_eq m p) ((flagFaceMap H σ i).f _ w)) =
          castX (flagValue G (flagFace σ i)) (flag_succ_eq m p)
            ((flagFaceMap G σ i).f _ (s.β _ _ _ (m + ((p + 1 : ℕ) : ℤ)) w)) := fun i =>
        (s.β_castX _ _ _ _ _ _ _).trans (congrArg _ (s.βmap _ _ _ _ _ _ _ _ _ _))
      simp only [fwd₂_in, h2, h3, map_add, smul_add, id_eq]
      abel
  exact LinearMap.congr_fun key z

def iso : totalDiagram H ≅ cone (totalMap u) :=
  HomologicalComplex.Hom.isoOfComponents (fun m => (s.equiv m).toModuleIso) (by
    intro i j hij
    rw [ComplexShape.up_Rel] at hij
    subst hij
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    rw [cone_d, totalDiagram_d]
    show coneD (totalMap u) i ((s.fwd₁ i z, s.fwd₂ i z) : flagSum F (i + 1) × flagSum G i) =
      ((s.fwd₁ (i + 1) (flagD H i z), s.fwd₂ (i + 1) (flagD H i z)) :
        flagSum F (i + 1 + 1) × flagSum G (i + 1))
    refine (coneD_apply (totalMap u) i _ _).trans (Prod.ext ?_ ?_)
    · show shiftSign R 1 • (totalDiagram F).d (i + 1) (i + 1 + 1) (s.fwd₁ i z) =
        s.fwd₁ (i + 1) (flagD H i z)
      rw [totalDiagram_d, shiftSign_one, neg_one_smul]
      exact (s.comm₁ i z).symm
    · show (totalMap u).f (i + 1) (s.fwd₁ i z) + (totalDiagram G).d i (i + 1) (s.fwd₂ i z) =
        s.fwd₂ (i + 1) (flagD H i z)
      rw [totalDiagram_d]
      exact (s.comm₂ i z).symm)

theorem iso_hom_f (m : ℤ) (z : flagSum H m) :
    (s.iso.hom.f m).hom z =
      ((s.fwd₁ m z, s.fwd₂ m z) : flagSum F (m + 1) × flagSum G m) := rfl

theorem incl (ι : DiagramHom G H) (hι : ∀ a b h m y, (ι.app a b h).f m y = s.δ a b h m y) :
    totalMap ι ≫ s.iso.hom = coneIncl (totalMap u) := by
  apply HomologicalComplex.hom_ext
  intro m
  apply ModuleCat.hom_ext
  have key : ((s.fwd₁ m).prod (s.fwd₂ m)).comp (flagSumMap ι m) =
      LinearMap.inr R (flagSum F (m + 1)) (flagSum G m) := by
    refine flagSum_ext fun p σ y => ?_
    have h0 : flagSumMap ι m (flagSumIn G p m (flagIn G p _ σ y)) =
        flagSumIn H p m (flagIn H p (m + (p : ℤ)) σ (s.δ _ _ _ (m + (p : ℤ)) y)) := by
      rw [flagSumMap_in, flagColumnMap_in, hι]
    rw [LinearMap.comp_apply, h0]
    refine Prod.ext ?_ ?_
    · show s.fwd₁ m _ = 0
      rw [fwd₁_in, s.αδ, map_zero, map_zero, smul_zero]
    · show s.fwd₂ m _ = _
      rw [fwd₂_in, s.βδ]
      rfl
  exact key

theorem vertex (v : S) (q : ℤ) (z : (H.obj v v le_rfl).X q) :
    (s.iso.hom.f q).hom (((vertexIncl H v).f q).hom z) =
      ((((vertexIncl F v).f (q + 1)).hom (s.α v v le_rfl q (q + 1) rfl z),
        ((vertexIncl G v).f q).hom (s.β v v le_rfl q z)) :
        flagSum F (q + 1) × flagSum G q) := by
  refine Prod.ext ?_ ?_
  · show s.fwd₁ q (vertexInclAux H v q z) =
      vertexInclAux F v (q + 1) (s.α v v le_rfl q (q + 1) rfl z)
    simp only [vertexInclAux, LinearMap.comp_apply]
    have e : s.α _ _ _ (q + ((0 : ℕ) : ℤ)) (q + 1 + ((0 : ℕ) : ℤ)) (by omega)
        (castX (flagValue H (vertexFlag v)) (by simp : q = q + ((0 : ℕ) : ℤ)) z) =
        castX (flagValue F (vertexFlag v)) (by simp : q + 1 = q + 1 + ((0 : ℕ) : ℤ))
          (s.α v v le_rfl q (q + 1) rfl z) :=
      (s.α_castX _ _ _ _ _ _ _ _ _).trans (s.castX_α _ _ _ _ _ _ _ _ _).symm
    refine (s.fwd₁_in q 0 (vertexFlag v) _).trans ?_
    rw [pow_zero, one_smul]
    exact congrArg _ (congrArg _ e)
  · show s.fwd₂ q (vertexInclAux H v q z) = vertexInclAux G v q (s.β v v le_rfl q z)
    simp only [vertexInclAux, LinearMap.comp_apply]
    refine (s.fwd₂_in q 0 (vertexFlag v) _).trans ?_
    exact congrArg _ (congrArg _ (s.β_castX _ _ _ _ _ _ _))

theorem natural {F' G' H' : Diagram R S} {u' : DiagramHom F' G'} (s' : Split F' G' H' u')
    (rF : DiagramHom F F') (rG : DiagramHom G G') (rH : DiagramHom H H')
    (hα : ∀ a b h m n e z, s'.α a b h m n e ((rH.app a b h).f m z) =
      (rF.app a b h).f n (s.α a b h m n e z))
    (hβ : ∀ a b h m z, s'.β a b h m ((rH.app a b h).f m z) =
      (rG.app a b h).f m (s.β a b h m z))
    (m : ℤ) (z : flagSum H m) :
    s'.fwd₁ m (flagSumMap rH m z) = flagSumMap rF (m + 1) (s.fwd₁ m z) ∧
      s'.fwd₂ m (flagSumMap rH m z) = flagSumMap rG m (s.fwd₂ m z) := by
  have k₁ : (s'.fwd₁ m).comp (flagSumMap rH m) = (flagSumMap rF (m + 1)).comp (s.fwd₁ m) := by
    refine flagSum_ext fun p σ w => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, flagSumMap_in, flagColumnMap_in, fwd₁_in,
      fwd₁_in, map_smul, flagSumMap_in, flagColumnMap_in, hα]
  have k₂ : (s'.fwd₂ m).comp (flagSumMap rH m) = (flagSumMap rG m).comp (s.fwd₂ m) := by
    refine flagSum_ext fun p σ w => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, flagSumMap_in, flagColumnMap_in, fwd₂_in,
      fwd₂_in, flagSumMap_in, flagColumnMap_in, hβ]
  exact ⟨LinearMap.congr_fun k₁ z, LinearMap.congr_fun k₂ z⟩

end Split

end Total

/-! ## The virtual cochains -/

section Virtual

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type} [DecidableEq ι] [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d)
  (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R)

def split (K : KSet X) :
    Split (bdDiagram A R h K) (relDiagram A R h K) (absDiagram A R h K)
      (bdDiagramArrow A R h K) where
  α a b _ m n e := (castX ((boundaryK A R a b).obj K) e).comp
    (LinearMap.fst R (((boundaryK A R a b).obj K).X (m + 1)) (((partialRel A R a b).obj K).X m))
  β a b _ m :=
    LinearMap.snd R (((boundaryK A R a b).obj K).X (m + 1)) (((partialRel A R a b).obj K).X m)
  γ a b _ m n e := (LinearMap.inl R (((boundaryK A R a b).obj K).X (m + 1))
    (((partialRel A R a b).obj K).X m)).comp (castX ((boundaryK A R a b).obj K) e.symm)
  δ a b _ m :=
    LinearMap.inr R (((boundaryK A R a b).obj K).X (m + 1)) (((partialRel A R a b).obj K).X m)
  αγ a b _ m n e x := by
    subst e
    change castX ((boundaryK A R a b).obj K) (rfl : m + 1 = m + 1)
      (castX ((boundaryK A R a b).obj K) (rfl : m + 1 = m + 1) x) = x
    rw [castX_self (R := R), castX_self (R := R)]
  αδ a b _ m n e y := (castX ((boundaryK A R a b).obj K) e).map_zero
  βγ a b _ m n e x := rfl
  βδ a b _ m y := rfl
  total a b _ m n e z := by
    subst e
    refine Prod.ext ?_ ?_
    · change castX ((boundaryK A R a b).obj K) (rfl : m + 1 = m + 1)
          (castX ((boundaryK A R a b).obj K) (rfl : m + 1 = m + 1)
            (@Prod.fst (((boundaryK A R a b).obj K).X (m + 1)) (((partialRel A R a b).obj K).X m) z)) + 0 =
        @Prod.fst (((boundaryK A R a b).obj K).X (m + 1)) (((partialRel A R a b).obj K).X m) z
      rw [add_zero, castX_self (R := R), castX_self (R := R)]
    · exact zero_add _
  αd a b _ m m' n n' e e' e'' z := by
    subst e e' e''
    obtain ⟨x, y⟩ := z
    show castX _ rfl (((HA.cone ((boundaryArrow A R a b).app K)).d m (m + 1)
        ((x, y) : ((boundaryK A R a b).obj K).X (m + 1) × ((partialRel A R a b).obj K).X m)).1) =
      -(((boundaryK A R a b).obj K).d (m + 1) (m + 1 + 1) (castX _ rfl x))
    rw [castX_self, castX_self]
    exact congrArg Prod.fst (cdiff _ m x y)
  βd a b _ m m' e z := by
    subst e
    obtain ⟨x, y⟩ := z
    show (((HA.cone ((boundaryArrow A R a b).app K)).d m (m + 1)
        ((x, y) : ((boundaryK A R a b).obj K).X (m + 1) × ((partialRel A R a b).obj K).X m)).2) =
      ((boundaryArrow A R a b).app K).f (m + 1) (castX _ rfl x) +
        ((partialRel A R a b).obj K).d m (m + 1) y
    rw [castX_self]
    exact congrArg Prod.snd (cdiff _ m x y)
  αmap a b c d' _ _ _ _ m n e z := by
    subst e
    change castX ((boundaryK A R c d').obj K) (rfl : m + 1 = m + 1)
        (@Prod.fst (((boundaryK A R c d').obj K).X (m + 1)) (((partialRel A R c d').obj K).X m)
          (((absDiagram A R h K).map _ _ _ _).f m z)) =
      ((bdDiagram A R h K).map _ _ _ _).f (m + 1)
        (castX ((boundaryK A R a b).obj K) (rfl : m + 1 = m + 1)
          (@Prod.fst (((boundaryK A R a b).obj K).X (m + 1)) (((partialRel A R a b).obj K).X m) z))
    rw [castX_self (R := R), castX_self (R := R)]
    exact rfl
  βmap a b c d' _ _ _ _ m z := rfl

theorem split_α (K : KSet X) (I : Finset ι) (q : ℤ)
    (x : ((boundaryK A R I I).obj K).X (q + 1)) (y : ((partialRel A R I I).obj K).X q) :
    (split A R h K).α I I le_rfl q (q + 1) rfl
      (((x, y) : ((boundaryK A R I I).obj K).X (q + 1) × ((partialRel A R I I).obj K).X q) :
        ((partialAbs A R I I).obj K).X q) = x := by
  change castX ((boundaryK A R I I).obj K) (rfl : q + 1 = q + 1) x = x
  exact castX_self (R := R) _ _ _

def cone_data : VirtualCone A R h where
  iso K := (split A R h K).iso
  natural K L hKL := by
    apply HomologicalComplex.hom_ext
    intro m
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    have key := (split A R h K).natural (split A R h L) (bdDiagramRes A R h K L hKL)
      (relDiagramRes A R h K L hKL) (absDiagramRes A R h K L hKL)
      (fun a b _ m n e w => by
        subst e
        change castX ((boundaryK A R a b).obj L) (rfl : m + 1 = m + 1)
            (@Prod.fst (((boundaryK A R a b).obj L).X (m + 1)) (((partialRel A R a b).obj L).X m)
              (((absDiagramRes A R h K L hKL).app a b _).f m w)) =
          ((bdDiagramRes A R h K L hKL).app a b _).f (m + 1)
            (castX ((boundaryK A R a b).obj K) (rfl : m + 1 = m + 1)
              (@Prod.fst (((boundaryK A R a b).obj K).X (m + 1)) (((partialRel A R a b).obj K).X m) w))
        rw [castX_self (R := R), castX_self (R := R)]
        exact rfl)
      (fun a b _ m w => rfl) m z
    exact Prod.ext key.1 key.2
  incl K := by
    exact (split A R h K).incl (inclDiagramHom A R h K) (fun a b _ m y => rfl)
  vertex I K q x y := by
    refine ((split A R h K).vertex I q _).trans ?_
    rw [split_α]
    rfl

theorem long_exact (φ : VirtualCone A R h) :
    VirtualLongExactStatement (A := A) (R := R) (h := h) (φ := φ) := by
  intro q K
  refine ⟨?_, ?_, ?_⟩
  · exact cone_exact_mid ((virtualBoundaryArrow A R h).app K) (φ.iso K)
      ((virtualIncl A R h).app K) (φ.incl K) q
  · exact cone_exact_incl ((virtualBoundaryArrow A R h).app K) (φ.iso K)
      ((virtualIncl A R h).app K) (φ.incl K) q
  · exact cone_exact_boundary ((virtualBoundaryArrow A R h).app K) (φ.iso K) q

end Virtual

/-- **Pardon, Theorem 4.3.4** (conjunct 5 of the virtual cycle statement). -/
theorem proved :
    ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] {ι : Type} [DecidableEq ι]
      [Fintype ι] {d : ℤ} (A : GA.Atlas X ι d) (R : Type) [CommRing R] (h : GA.UnitsAt A.lab R),
      Nonempty (VirtualCone A R h) ∧
      ∀ φ : VirtualCone A R h, VirtualLongExactStatement (A := A) (R := R) (h := h) (φ := φ) :=
  fun A R _ h => ⟨⟨cone_data A R h⟩, fun φ => long_exact A R h φ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Cone.LongExact
end
