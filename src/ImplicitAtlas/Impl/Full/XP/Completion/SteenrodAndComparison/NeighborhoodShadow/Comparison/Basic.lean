import ImplicitAtlas.Specs.Full.SA.SteenrodAndComparisonStatement
import ImplicitAtlas.Impl.Full.SA.NerveBoundaryMap
import ImplicitAtlas.Impl.Full.SA.NerveMapComposition
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Limit
import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison.Dual

/-!
Steenrod homology of a finite polyhedron is its singular homology
(Pardon, arXiv:1309.2370, (5.0.1)–(5.0.2), A.9.9–11).

Both sides are compared in the homology of every closed-cover nerve. The nerves of the dual cell
partitions of a triangulation compute singular homology, a compactness argument over the whole
inverse system compares them with all partitions, and level finiteness gives the lifting to the
derived limit.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

open CategoryTheory Finset
open ImplicitAtlas.Full ImplicitAtlas.Full.SA ImplicitAtlas.Full.HA
open ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains
  (small_iff exists_small lab nu nu_single)

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

local instance (priority := high) mainOrder {X : Type} [TopologicalSpace X] (Q : Pieces X) :
    LinearOrder ↥Q.parts := nerveOrder Q

local instance (priority := high) mainDecEq {X : Type} [TopologicalSpace X] (Q : Pieces X) :
    DecidableEq ↥Q.parts := (nerveOrder Q).decidableEq

local instance (priority := high) mainPreorder {X : Type} [TopologicalSpace X] (Q : Pieces X) :
    Preorder ↥Q.parts := (nerveOrder Q).toPreorder

variable {X : Type} [TopologicalSpace X]

/-! ### The system of nerves -/

instance finite_faces (P : Pieces X) (p : ℕ) : Finite (nerveFaces P p) := by
  unfold nerveFaces
  infer_instance

instance finite_level (P : Pieces X) (i : ℤ) :
    FiniteDimensional ℚ (((nerveSystem ℚ X).obj P).X i) := by
  change FiniteDimensional ℚ (NerveChains.obj ℚ P i)
  match i with
  | .ofNat 0 =>
    change FiniteDimensional ℚ (nerveFaces P 0 →₀ ℚ)
    infer_instance
  | .ofNat (_+1) =>
    change FiniteDimensional ℚ (Fin 0 → ℚ)
    infer_instance
  | .negSucc p =>
    change FiniteDimensional ℚ (nerveFaces P (p+1) →₀ ℚ)
    infer_instance

instance directed_pieces : IsDirected (Pieces X) (· ≤ ·) :=
  ⟨fun P Q => Pieces.exists_commonRefinement P Q⟩

instance nonempty_pieces : Nonempty (Pieces X) :=
  ⟨⟨{Set.univ}, by
    intro E hE F hF h
    rw [Finset.mem_singleton] at hE hF
    exact absurd (hE.trans hF.symm) h,
    fun x => ⟨Set.univ, Finset.mem_singleton_self _, Set.mem_univ x⟩⟩⟩

/-- Homology of the nerve, as chains modulo boundaries. -/
abbrev Qt (P : Pieces X) (d : ℕ) :=
  NerveGroup ℚ P d ⧸ LinearMap.range (nerveBoundary ℚ P d)

def qm (P : Pieces X) (d : ℕ) : NerveGroup ℚ P d →ₗ[ℚ] Qt P d :=
  (LinearMap.range (nerveBoundary ℚ P d)).mkQ

theorem qm_eq {P : Pieces X} {d : ℕ} {a b : NerveGroup ℚ P d} :
    qm P d a = qm P d b ↔ ∃ e, a - b = nerveBoundary ℚ P d e := by
  change Submodule.Quotient.mk a = Submodule.Quotient.mk b ↔ _
  rw [Submodule.Quotient.eq, LinearMap.mem_range]
  exact exists_congr fun e => eq_comm

theorem qm_boundary (P : Pieces X) (d : ℕ) (e : NerveGroup ℚ P (d+1)) :
    qm P d (nerveBoundary ℚ P d e) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (LinearMap.mem_range_self _ e)

def Qmap {P Q : Pieces X} (a : NerveArrow P Q) (d : ℕ) : Qt P d →ₗ[ℚ] Qt Q d :=
  Submodule.mapQ _ _ (nerveMap ℚ a d) (by
    rintro _ ⟨e, rfl⟩
    exact ⟨nerveMap ℚ a (d+1) e, nerveMap_boundary ℚ a d e⟩)

theorem Qmap_qm {P Q : Pieces X} (a : NerveArrow P Q) (d : ℕ) (c : NerveGroup ℚ P d) :
    Qmap a d (qm P d c) = qm Q d (nerveMap ℚ a d c) := rfl

theorem Qmap_comp {P Q R : Pieces X} (a : NerveArrow P Q) (b : NerveArrow Q R) (d : ℕ)
    (z : Qt P d) : Qmap (a.comp b) d z = Qmap b d (Qmap a d z) := by
  obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change qm R d (nerveMap ℚ (a.comp b) d c) = qm R d (nerveMap ℚ b d (nerveMap ℚ a d c))
  rw [nerveMap_comp]
  rfl

theorem Qmap_contiguous {P Q : Pieces X} (a b : NerveArrow P Q)
    (hab : ∀ S : Set ↥P.parts, Phi P S → Phi Q (a.vertex '' S ∪ b.vertex '' S)) (d : ℕ)
    (c : NerveGroup ℚ P d) (hc : c ∈ cyc P d) : Qmap a d (qm P d c) = Qmap b d (qm P d c) := by
  rw [Qmap_qm, Qmap_qm, eq_comm, qm_eq]
  obtain ⟨e, he⟩ := contiguous P a b hab d c hc
  exact ⟨e, he.symm⟩

/-! ### Degrees -/

theorem bdry_of_d (P : Pieces X) (d : ℕ) (m : ℤ) (hm : m + 1 = -(d:ℤ))
    (x : (nerveComplex ℚ P).X m) :
    ∃ e, nerveCoordinates ℚ P d (((nerveComplex ℚ P).d m (-(d:ℤ))).hom x) =
      nerveBoundary ℚ P d e := by
  have h : m = -((d+1 : ℕ) : ℤ) := by push_cast; omega
  subst h
  exact ⟨_, nerveCoordinates_d ℚ P d x⟩

theorem d_of_bdry (P : Pieces X) (d : ℕ) (m : ℤ) (hm : m + 1 = -(d:ℤ))
    (r : (nerveComplex ℚ P).X (-(d:ℤ)))
    (h : ∃ e, nerveCoordinates ℚ P d r = nerveBoundary ℚ P d e) :
    ∃ x : (nerveComplex ℚ P).X m, r = ((nerveComplex ℚ P).d m (-(d:ℤ))).hom x := by
  have h' : m = -((d+1 : ℕ) : ℤ) := by push_cast; omega
  subst h'
  obtain ⟨e, he⟩ := h
  refine ⟨(nerveCoordinates ℚ P (d+1)).symm e, (nerveCoordinates ℚ P d).injective ?_⟩
  rw [he]
  refine Eq.symm ((nerveCoordinates_d ℚ P d _).trans ?_)
  rw [LinearEquiv.apply_symm_apply]

theorem cyc_of_closed (P : Pieces X) (d : ℕ) (j : ℤ) (hj : -(d:ℤ) + 1 = j)
    (r : (nerveComplex ℚ P).X (-(d:ℤ)))
    (h : ((nerveComplex ℚ P).d (-(d:ℤ)) j).hom r = 0) :
    nerveCoordinates ℚ P d r ∈ cyc P d := by
  cases d with
  | zero => exact Submodule.mem_top
  | succ k =>
    have e : j = -(k:ℤ) := by rw [← hj]; push_cast; ring
    subst e
    change _ ∈ LinearMap.ker (nerveBoundary ℚ P k)
    rw [LinearMap.mem_ker, ← nerveCoordinates_d ℚ P k r]
    exact (congrArg (nerveCoordinates ℚ P k) h).trans (map_zero _)

theorem closed_of_cyc (P : Pieces X) (d : ℕ) (j : ℤ) (hj : -(d:ℤ) + 1 = j)
    (r : (nerveComplex ℚ P).X (-(d:ℤ))) (h : nerveCoordinates ℚ P d r ∈ cyc P d) :
    ((nerveComplex ℚ P).d (-(d:ℤ)) j).hom r = 0 := by
  cases d with
  | zero =>
    haveI : Subsingleton ((nerveComplex ℚ P).X j) :=
      nerveComplex_positive ℚ P j (by rw [← hj]; simp)
    exact Subsingleton.elim _ _
  | succ k =>
    have e : j = -(k:ℤ) := by rw [← hj]; push_cast; ring
    subst e
    apply (nerveCoordinates ℚ P k).injective
    rw [map_zero, nerveCoordinates_d ℚ P k r]
    exact LinearMap.mem_ker.1 h

/-! ### The derived limit -/

local notation "F𝒩" => nerveSystem ℚ X

theorem x0L_d (n : ℤ) (y : (nerveSystem ℚ X).Total n) (P : Pieces X) :
    x0L (nerveSystem ℚ X) (n+1) P ((nerveSystem ℚ X).totalD n y) =
      (((nerveSystem ℚ X).obj P).d n (n+1)).hom (x0L (nerveSystem ℚ X) n P y) := by
  refine sg_injective (nerveSystem ℚ X) P (n+1) ?_
  have h := hat_totalD (nerveSystem ℚ X) n y 0 (OrderHom.const (Fin 1) P)
  rw [DD_zero] at h
  change hat (nerveSystem ℚ X) (n+1) _ 0 (OrderHom.const (Fin 1) P) =
    dh (nerveSystem ℚ X) P (hat (nerveSystem ℚ X) n y 0 (OrderHom.const (Fin 1) P)) at h
  rw [hat_const, hat_const, dh_sg (nerveSystem ℚ X) rfl] at h
  exact h

theorem dK (n : ℤ) (c : (derivedLimit (nerveSystem ℚ X)).X n) :
    ((derivedLimit (nerveSystem ℚ X)).d n (n+1)).hom c = (nerveSystem ℚ X).totalD n c := by
  unfold derivedLimit
  rw [CochainComplex.of_d]
  rfl

theorem x0L_dK (m n : ℤ) (h : m + 1 = n) (c : (derivedLimit (nerveSystem ℚ X)).X m)
    (P : Pieces X) :
    x0L (nerveSystem ℚ X) n P (((derivedLimit (nerveSystem ℚ X)).d m n).hom c) =
      (((nerveSystem ℚ X).obj P).d m n).hom (x0L (nerveSystem ℚ X) m P c) := by
  subst h
  rw [dK]
  exact x0L_d m c P

/-- Cycles with the same class differ by a coboundary. -/
theorem cycle_diff (n : ℤ) (b b' : (derivedLimit (nerveSystem ℚ X)).cycles n)
    (h : (derivedLimit (nerveSystem ℚ X)).homologyπ n b =
      (derivedLimit (nerveSystem ℚ X)).homologyπ n b') :
    ∃ c : (derivedLimit (nerveSystem ℚ X)).X (n-1),
      (derivedLimit (nerveSystem ℚ X)).iCycles n b -
        (derivedLimit (nerveSystem ℚ X)).iCycles n b' =
        ((derivedLimit (nerveSystem ℚ X)).d (n-1) n).hom c := by
  have ex : (ShortComplex.mk ((derivedLimit (nerveSystem ℚ X)).toCycles (n-1) n) ((derivedLimit (nerveSystem ℚ X)).homologyπ n)
      ((derivedLimit (nerveSystem ℚ X)).toCycles_comp_homologyπ (n-1) n)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _
      ((derivedLimit (nerveSystem ℚ X)).homologyIsCokernel (n-1) n (CochainComplex.prev ℤ n))
  obtain ⟨c, hc⟩ := (ShortComplex.moduleCat_exact_iff _).1 ex (b - b')
    (show (derivedLimit (nerveSystem ℚ X)).homologyπ n (b - b') = 0 by rw [map_sub, h, sub_self])
  replace hc : (derivedLimit (nerveSystem ℚ X)).toCycles (n-1) n c = b - b' := hc
  refine ⟨c, ?_⟩
  rw [← map_sub, ← hc]
  exact ConcreteCategory.congr_hom ((derivedLimit (nerveSystem ℚ X)).toCycles_i (n-1) n) c

theorem iCycles_closed (n j : ℤ) (b : (derivedLimit (nerveSystem ℚ X)).cycles n) (P : Pieces X)
    (hj : n + 1 = j) :
    (((nerveSystem ℚ X).obj P).d n j).hom
      (x0L (nerveSystem ℚ X) n P ((derivedLimit (nerveSystem ℚ X)).iCycles n b)) = 0 := by
  subst hj
  rw [← x0L_dK n (n+1) rfl]
  have h : ((derivedLimit (nerveSystem ℚ X)).d n (n+1)).hom
      ((derivedLimit (nerveSystem ℚ X)).iCycles n b) = 0 :=
    ConcreteCategory.congr_hom ((derivedLimit (nerveSystem ℚ X)).iCycles_d n (n+1)) b
  rw [h, map_zero]

/-- A family of zeroth components that bound forces the class to vanish. -/
theorem lim_zero (n m : ℤ) (h : m + 1 = n) (b : (derivedLimit (nerveSystem ℚ X)).cycles n)
    (hb : ∀ P : Pieces X, ∃ e : ((nerveSystem ℚ X).obj P).X m,
      x0L (nerveSystem ℚ X) n P ((derivedLimit (nerveSystem ℚ X)).iCycles n b) =
        (((nerveSystem ℚ X).obj P).d m n).hom e) :
    (derivedLimit (nerveSystem ℚ X)).homologyπ n b = 0 := by
  subst h
  have hd := dK (X := X) m
  have hx : (nerveSystem ℚ X).totalD (m+1) ((derivedLimit (nerveSystem ℚ X)).iCycles (m+1) b) = 0 := by
    have h1 : ((derivedLimit (nerveSystem ℚ X)).d (m+1) (m+1+1)).hom ((derivedLimit (nerveSystem ℚ X)).iCycles (m+1) b) = 0 :=
      ConcreteCategory.congr_hom ((derivedLimit (nerveSystem ℚ X)).iCycles_d (m+1) (m+1+1)) b
    have h2 := dK (X := X) (m+1)
    exact (h2 _).symm.trans h1
  obtain ⟨y, hy⟩ := exists_primitive (nerveSystem ℚ X) m _ hx hb
  have h3 : (derivedLimit (nerveSystem ℚ X)).toCycles m (m+1) y = b := by
    apply (ModuleCat.mono_iff_injective ((derivedLimit (nerveSystem ℚ X)).iCycles (m+1))).1 inferInstance
    exact (ConcreteCategory.congr_hom ((derivedLimit (nerveSystem ℚ X)).toCycles_i m (m+1)) y).trans ((hd y).trans hy)
  rw [← h3]
  exact ConcreteCategory.congr_hom ((derivedLimit (nerveSystem ℚ X)).toCycles_comp_homologyπ m (m+1)) y

/-- A compatible family of closed zeroth components lifts to a class of the limit. -/
theorem lim_lift (n : ℤ) (r : ∀ P : Pieces X, ((nerveSystem ℚ X).obj P).X n)
    (hr : ∀ P, (((nerveSystem ℚ X).obj P).d n (n+1)).hom (r P) = 0)
    (hc : ∀ (P Q : Pieces X) (h : P ≤ Q), ∃ w : ((nerveSystem ℚ X).obj P).X (n-1),
      (((nerveSystem ℚ X).step h).f n).hom (r Q) - r P =
        (((nerveSystem ℚ X).obj P).d (n-1) n).hom w) :
    ∃ b : (derivedLimit (nerveSystem ℚ X)).cycles n, ∀ P,
      ∃ w : ((nerveSystem ℚ X).obj P).X (n-1),
        x0L (nerveSystem ℚ X) n P ((derivedLimit (nerveSystem ℚ X)).iCycles n b) - r P =
          (((nerveSystem ℚ X).obj P).d (n-1) n).hom w := by
  obtain ⟨x, hx, h⟩ := exists_cocycle (nerveSystem ℚ X) n r hr hc
  have hd : ((derivedLimit (nerveSystem ℚ X)).d n (n+1)).hom x = 0 := by
    have h2 := dK (X := X) n
    exact (h2 _).trans hx
  obtain ⟨b, hb⟩ : ∃ b : (derivedLimit (nerveSystem ℚ X)).cycles n, (derivedLimit (nerveSystem ℚ X)).iCycles n b = x :=
    ⟨(derivedLimit (nerveSystem ℚ X)).cyclesMk x (n+1) (CochainComplex.next ℤ n) hd, (derivedLimit (nerveSystem ℚ X)).i_cyclesMk _ _ _ _⟩
  refine ⟨b, fun P => ?_⟩
  rw [hb]
  exact h P

/-! ### The two maps into nerve homology -/

theorem small_add (P : Pieces X) (d : ℕ) (a b : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small P d a) (hb : Shadow.Small P d b) : Shadow.Small P d (a + b) := by
  rw [ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.small_iff, map_add]
  exact add_mem ((ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.small_iff P d a).1 ha) ((ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.small_iff P d b).1 hb)

theorem small_smul (P : Pieces X) (d : ℕ) (r : ℚ) (a : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small P d a) : Shadow.Small P d (r • a) := by
  rw [ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.small_iff, map_smul]
  exact Submodule.smul_mem _ _ ((ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.small_iff P d a).1 ha)

theorem nerveImage_eq_nu (P : Pieces X) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d) :
    Shadow.nerveImage P d a = nu P d ((singularChainComplex ℚ X).iCycles d a) := rfl

def rep (P : Pieces X) (d : ℕ) (y : VFC.HQ d X) : (singularChainComplex ℚ X).cycles d :=
  (exists_small P d y).choose

theorem rep_class (P : Pieces X) (d : ℕ) (y : VFC.HQ d X) :
    (singularChainComplex ℚ X).homologyπ d (rep P d y) = y := (exists_small P d y).choose_spec.1

theorem rep_small (P : Pieces X) (d : ℕ) (y : VFC.HQ d X) : Shadow.Small P d (rep P d y) :=
  (exists_small P d y).choose_spec.2

theorem same_class (P : Pieces X) (d : ℕ) (a a' : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small P d a) (ha' : Shadow.Small P d a')
    (h : (singularChainComplex ℚ X).homologyπ d a = (singularChainComplex ℚ X).homologyπ d a') :
    qm P d (Shadow.nerveImage P d a) = qm P d (Shadow.nerveImage P d a') :=
  qm_eq.2 (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.compare
    P d a a' ha ha' h)

def nuH (P : Pieces X) (d : ℕ) : VFC.HQ d X →ₗ[ℚ] Qt P d where
  toFun y := qm P d (Shadow.nerveImage P d (rep P d y))
  map_add' y y' := by
    have h := same_class P d (rep P d (y + y')) (rep P d y + rep P d y') (rep_small _ _ _)
      (small_add P d _ _ (rep_small _ _ _) (rep_small _ _ _))
      (by rw [map_add, rep_class, rep_class, rep_class])
    refine h.trans ?_
    simp only [nerveImage_eq_nu, map_add]
  map_smul' r y := by
    have h := same_class P d (rep P d (r • y)) (r • rep P d y) (rep_small _ _ _)
      (small_smul P d r _ (rep_small _ _ _))
      (by rw [map_smul, rep_class, rep_class])
    refine h.trans ?_
    simp only [nerveImage_eq_nu, map_smul, RingHom.id_apply]

theorem nuH_eq (P : Pieces X) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small P d a) :
    nuH P d ((singularChainComplex ℚ X).homologyπ d a) = qm P d (Shadow.nerveImage P d a) :=
  same_class P d _ a (rep_small _ _ _) ha (rep_class _ _ _)

theorem image_cyc (P : Pieces X) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small P d a) : Shadow.nerveImage P d a ∈ cyc P d := by
  cases d with
  | zero => exact Submodule.mem_top
  | succ k =>
    exact LinearMap.mem_ker.2
      (ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.cycle
        P k a ha)

theorem projection_eq (P : Pieces X) (d : ℕ)
    (b : (derivedLimit (nerveSystem ℚ X)).cycles (-(d:ℤ))) :
    Shadow.projection P d b = nerveCoordinates ℚ P d
      (x0L (nerveSystem ℚ X) (-(d:ℤ)) P
        ((derivedLimit (nerveSystem ℚ X)).iCycles (-(d:ℤ)) b)) := by
  have key : ∀ (i j : ℤ) (h : j = i) (a : ((nerveSystem ℚ X).obj P).X j),
      HEq (sg (nerveSystem ℚ X) P j a i) a := by
    intro i j h a
    subst h
    exact heq_of_eq (sg_same (nerveSystem ℚ X) P j a)
  unfold Shadow.projection
  change nerveCoordinates ℚ P d _ = _
  refine congrArg (nerveCoordinates ℚ P d) (eq_of_heq ?_)
  refine HEq.trans ?_ (HEq.symm (key (-(d:ℤ)) (-(d:ℤ) - ((0:ℕ):ℤ)) (by simp)
    ((derivedLimit (nerveSystem ℚ X)).iCycles (-(d:ℤ)) b 0 (OrderHom.const (Fin 1) P))))
  first
    | exact cast_heq _ _
    | exact eqRec_heq _ _
    | simp

/-- The class of the zeroth component of a representative. -/
def piRaw (P : Pieces X) (d : ℕ) (b : (derivedLimit (nerveSystem ℚ X)).cycles (-(d:ℤ))) :
    Qt P d := qm P d (Shadow.projection P d b)

theorem piRaw_add (P : Pieces X) (d : ℕ)
    (b b' : (derivedLimit (nerveSystem ℚ X)).cycles (-(d:ℤ))) :
    piRaw P d (b + b') = piRaw P d b + piRaw P d b' := by
  simp only [piRaw, projection_eq, map_add]

theorem piRaw_smul (P : Pieces X) (d : ℕ) (r : ℚ)
    (b : (derivedLimit (nerveSystem ℚ X)).cycles (-(d:ℤ))) :
    piRaw P d (r • b) = r • piRaw P d b := by
  simp only [piRaw, projection_eq, map_smul]

theorem piRaw_congr (P : Pieces X) (d : ℕ)
    (b b' : (derivedLimit (nerveSystem ℚ X)).cycles (-(d:ℤ)))
    (h : (derivedLimit (nerveSystem ℚ X)).homologyπ (-(d:ℤ)) b =
      (derivedLimit (nerveSystem ℚ X)).homologyπ (-(d:ℤ)) b') :
    piRaw P d b = piRaw P d b' := by
  obtain ⟨c, hc⟩ := cycle_diff _ b b' h
  refine qm_eq.2 ?_
  rw [projection_eq, projection_eq, ← map_sub]
  have e : x0L (nerveSystem ℚ X) (-(d:ℤ)) P
        ((derivedLimit (nerveSystem ℚ X)).iCycles (-(d:ℤ)) b) -
      x0L (nerveSystem ℚ X) (-(d:ℤ)) P
        ((derivedLimit (nerveSystem ℚ X)).iCycles (-(d:ℤ)) b') =
      (((nerveSystem ℚ X).obj P).d (-(d:ℤ)-1) (-(d:ℤ))).hom
        (x0L (nerveSystem ℚ X) (-(d:ℤ)-1) P c) := by
    rw [← x0L_dK _ _ (by ring), ← hc]
    exact (map_sub _ _ _).symm
  refine Exists.imp (fun e' he' => (congrArg (nerveCoordinates ℚ P d) e).trans he')
    (bdry_of_d P d _ (by ring) _)

def srep (d : ℕ) (z : SteenrodH ℚ X d) : (derivedLimit (nerveSystem ℚ X)).cycles (-(d:ℤ)) :=
  ((ModuleCat.epi_iff_surjective
    ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d:ℤ)))).1 inferInstance z).choose

theorem srep_class (d : ℕ) (z : SteenrodH ℚ X d) :
    (derivedLimit (nerveSystem ℚ X)).homologyπ (-(d:ℤ)) (srep d z) = z :=
  ((ModuleCat.epi_iff_surjective
    ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d:ℤ)))).1 inferInstance z).choose_spec

def piH (P : Pieces X) (d : ℕ) : SteenrodH ℚ X d →ₗ[ℚ] Qt P d where
  toFun z := piRaw P d (srep d z)
  map_add' z z' := by
    rw [← piRaw_add]
    refine piRaw_congr P d _ _ ?_
    rw [map_add, srep_class, srep_class, srep_class]
  map_smul' r z := by
    rw [RingHom.id_apply, ← piRaw_smul]
    refine piRaw_congr P d _ _ ?_
    rw [map_smul, srep_class, srep_class]

theorem piH_eq (P : Pieces X) (d : ℕ) (b : (derivedLimit (nerveSystem ℚ X)).cycles (-(d:ℤ))) :
    piH P d ((derivedLimit (nerveSystem ℚ X)).homologyπ (-(d:ℤ)) b) = piRaw P d b :=
  piRaw_congr P d _ b (srep_class _ _)

theorem matches_iff (d : ℕ) (z : SteenrodH ℚ X d) (y : VFC.HQ d X) :
    Shadow.Matches d z y ↔ ∀ P : Pieces X, piH P d z = nuH P d y := by
  constructor
  · intro h P
    obtain ⟨⟨a, ha, hs⟩, hall⟩ := h P
    obtain ⟨e, he⟩ := hall a ha hs (srep d z) (srep_class d z)
    rw [← ha, nuH_eq P d a hs]
    exact qm_eq.2 ⟨e, he⟩
  · intro h P
    obtain ⟨a, ha, hs⟩ := exists_small P d y
    refine ⟨⟨a, ha, hs⟩, fun a ha hs b hb => qm_eq.1 ?_⟩
    change piRaw P d b = qm P d (Shadow.nerveImage P d a)
    rw [← piH_eq, hb, h P, ← ha, nuH_eq P d a hs]

/-! ### Refinement -/

theorem piH_refine {P Q : Pieces X} (h : P ≤ Q) (d : ℕ) (z : SteenrodH ℚ X d) :
    Qmap (NerveArrow.refine h) d (piH Q d z) = piH P d z := by
  set b := srep d z with hb
  change Qmap (NerveArrow.refine h) d (qm Q d (Shadow.projection Q d b)) =
    qm P d (Shadow.projection P d b)
  rw [Qmap_qm]
  refine qm_eq.2 ?_
  set x := (derivedLimit (nerveSystem ℚ X)).iCycles (-(d:ℤ)) b with hx
  have hcl : (nerveSystem ℚ X).totalD (-(d:ℤ)) x = 0 := by
    have h1 : ((derivedLimit (nerveSystem ℚ X)).d (-(d:ℤ)) (-(d:ℤ)+1)).hom x = 0 :=
      ConcreteCategory.congr_hom
        ((derivedLimit (nerveSystem ℚ X)).iCycles_d (-(d:ℤ)) (-(d:ℤ)+1)) b
    have h2 := dK (X := X) (-(d:ℤ))
    exact (h2 _).symm.trans h1
  obtain ⟨w, hw⟩ := x0_compat (nerveSystem ℚ X) (-(d:ℤ)) x hcl h
  have e : nerveMap ℚ (NerveArrow.refine h) d (Shadow.projection Q d b) =
      nerveCoordinates ℚ P d ((((nerveSystem ℚ X).step h).f (-(d:ℤ))).hom
        (x0L (nerveSystem ℚ X) (-(d:ℤ)) Q x)) := by
    rw [projection_eq]
    exact (nerveBasis_step ℚ h d _).symm
  rw [e, projection_eq, ← hx, ← map_sub, hw]
  exact bdry_of_d P d _ (by ring) _

/-- The ordered chain of labels of a singular chain. -/
def labMap (Q : Pieces X) (d : ℕ) : singularChain ℚ X d →ₗ[ℚ] Ord ↥Q.parts d :=
  Finsupp.lmapDomain ℚ ℚ (fun σ : C(Pt d, X) => lab Q d σ)

theorem labMap_single (Q : Pieces X) {d : ℕ} (σ : C(Pt d, X)) :
    labMap Q d (single ℚ σ 1) = Finsupp.single (lab Q d σ) 1 := by
  unfold labMap
  exact (Finsupp.lmapDomain_apply ℚ ℚ _ _).trans Finsupp.mapDomain_single

theorem labMap_bd (Q : Pieces X) (d : ℕ) (a : singularChain ℚ X (d+1)) :
    labMap Q d (bd ℚ d a) = ob d (labMap Q (d+1) a) := by
  refine chain_induction ℚ (d+1) (P := fun a => labMap Q d (bd ℚ d a) = ob d (labMap Q (d+1) a))
    (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy]) (fun σ r => ?_) a
  dsimp only
  rw [single_eq_smul, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [bd_single, labMap_single, ob_single, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, labMap_single]
  congr 2
  congr 1
  funext j
  change Shadow.label Q (σ (coface d i (Shadow.vertex d j))) =
    Shadow.label Q (σ (Shadow.vertex (d+1) (i.succAbove j)))
  rw [ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.SmallChains.coface_vertex]

theorem nu_labMap (Q : Pieces X) (d : ℕ) (a : singularChain ℚ X d) :
    nu Q d a = alt Q d (labMap Q d a) := by
  refine chain_induction ℚ d (P := fun a => nu Q d a = alt Q d (labMap Q d a))
    (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy]) (fun σ r => ?_) a
  dsimp only
  rw [single_eq_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [nu_single, simplexImage_alt1, labMap_single, alt_single]

theorem labMap_InF (Q : Pieces X) (d : ℕ) (a : (singularChainComplex ℚ X).cycles d)
    (ha : Shadow.Small Q d a) :
    labMap Q d ((singularChainComplex ℚ X).iCycles d a) ∈ InF (Phi Q) d := by
  set c : C(Pt d, X) →₀ ℚ := (singularChainComplex ℚ X).iCycles d a with hc
  have h : c ∈ Finsupp.supported ℚ ℚ {σ : C(Pt d, X) | Phi Q (Set.range (lab Q d σ))} := by
    refine (Finsupp.mem_supported ℚ _).2 fun σ hσ => ?_
    obtain ⟨x, hx⟩ := ha σ hσ
    refine ⟨x, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hx _
  have h2 : Finsupp.supported ℚ ℚ {σ : C(Pt d, X) | Phi Q (Set.range (lab Q d σ))} ≤
      (InF (Phi Q) d).comap (labMap Q d) := by
    rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩
    change labMap Q d (single ℚ σ 1) ∈ InF (Phi Q) d
    rw [labMap_single]
    exact single_mem_InF hσ _
  exact h2 h

theorem coarse_label {P Q : Pieces X} (h : P ≤ Q) (x : X) :
    Pieces.coarseOf h (Shadow.label Q x) = Shadow.label P x := by
  refine Subtype.ext ?_
  by_contra hne
  have h1 : x ∈ (Pieces.coarseOf h (Shadow.label Q x)).val :=
    Pieces.subset_coarseOf h _ (Q.covers x).choose_spec.2
  have h2 : x ∈ (Shadow.label P x).val := (P.covers x).choose_spec.2
  exact Set.disjoint_left.1
    (P.pairwiseDisjoint (Pieces.coarseOf h (Shadow.label Q x)).2 (Shadow.label P x).2 hne) h1 h2

theorem small_of_refine {P Q : Pieces X} (h : P ≤ Q) (d : ℕ)
    (a : (singularChainComplex ℚ X).cycles d) (ha : Shadow.Small Q d a) : Shadow.Small P d a := by
  intro σ hσ
  obtain ⟨x, hx⟩ := ha σ hσ
  refine ⟨x, fun t => ?_⟩
  rw [← coarse_label h (σ t)]
  exact closure_mono (Pieces.subset_coarseOf h _) (hx t)

theorem nerveImage_refine {P Q : Pieces X} (h : P ≤ Q) (d : ℕ)
    (a : (singularChainComplex ℚ X).cycles d) (ha : Shadow.Small Q d a) :
    qm P d (nerveMap ℚ (NerveArrow.refine h) d (Shadow.nerveImage Q d a)) =
      qm P d (Shadow.nerveImage P d a) := by
  set c := (singularChainComplex ℚ X).iCycles d a with hc
  set w := labMap Q d c with hw
  have hwm : w ∈ InF (Phi Q) d := labMap_InF Q d a ha
  have hPw : labMap P d c = omap (Pieces.coarseOf h) d w := by
    rw [hw]
    refine chain_induction ℚ d
      (P := fun c => labMap P d c = omap (Pieces.coarseOf h) d (labMap Q d c))
      (by simp only [map_zero]) (fun x y hx hy => by simp only [map_add, hx, hy])
      (fun σ r => ?_) c
    dsimp only
    rw [single_eq_smul, map_smul, map_smul, map_smul]
    congr 1
    rw [labMap_single, labMap_single, omap_single]
    congr 1
    funext i
    exact (coarse_label h _).symm
  have hcyc : ∀ k (e : d = k+1), ob k (e ▸ w) = 0 := by
    intro k e
    subst e
    change ob k w = 0
    rw [hw, ← labMap_bd]
    have : bd ℚ k c = 0 :=
      ConcreteCategory.congr_hom ((singularChainComplex ℚ X).iCycles_d (k+1) k) a
    rw [this, map_zero]
  obtain ⟨u, hu, hob⟩ := sorted_homotopy Q d w hwm (by
    cases d with
    | zero => trivial
    | succ k => exact hcyc k rfl)
  have hum : omap (Pieces.coarseOf h) (d+1) u ∈ InF (Phi P) (d+1) := by
    refine omap_InF _ (fun d g hg => ?_) _ hu
    obtain ⟨x, hx⟩ := hg
    refine ⟨x, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact closure_mono (Pieces.subset_coarseOf h _) (hx _ (Set.mem_range_self i))
  rw [nerveImage_eq_nu, nerveImage_eq_nu, ← hc, nu_labMap Q, nu_labMap P, ← hw, hPw,
    nerveMap_alt, eq_comm, qm_eq]
  refine ⟨alt P (d+1) (omap (Pieces.coarseOf h) (d+1) u), ?_⟩
  rw [← alt_bd P d hum, ob_omap, hob, map_sub, map_sub]
  rfl

theorem nuH_refine {P Q : Pieces X} (h : P ≤ Q) (d : ℕ) (y : VFC.HQ d X) :
    Qmap (NerveArrow.refine h) d (nuH Q d y) = nuH P d y := by
  obtain ⟨a, ha, hs⟩ := exists_small Q d y
  rw [← ha, nuH_eq Q d a hs, nuH_eq P d a (small_of_refine h d a hs), Qmap_qm]
  exact nerveImage_refine h d a hs

/-! ### Comparison with the dual partitions -/

theorem lebesgue (T0 : Tri X) (S : Finset (Set X)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : X,
      (∀ E ∈ S, ∃ x' ∈ closure E, dist (lam T0 x) (lam T0 x') ≤ δ) →
      ∃ y : X, ∀ E ∈ S, y ∈ closure E := by
  haveI := T0.compactSpace
  by_cases hcom : ∃ y : X, ∀ E ∈ S, y ∈ closure E
  · exact ⟨1, one_pos, fun _ _ => hcom⟩
  by_cases hne : ∀ E ∈ S, (closure E).Nonempty
  swap
  · push_neg at hne
    obtain ⟨E, hE, he⟩ := hne
    refine ⟨1, one_pos, fun x h => ?_⟩
    obtain ⟨x', hx', _⟩ := h E hE
    rw [he] at hx'
    exact absurd hx' (Set.not_mem_empty _)
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨1, one_pos, fun x _ => (hX.false x).elim⟩
  set f : X → ℝ := fun x => ∑ E ∈ S, Metric.infDist (lam T0 x) (lam T0 '' closure E) with hf
  have hfc : Continuous f := continuous_finset_sum _ fun E _ =>
    (Metric.continuous_infDist_pt _).comp (continuous_lam T0)
  obtain ⟨x0, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hfc.continuousOn
  have hinj : Function.Injective (lam T0) := fun a b h =>
    T0.e.injective (Subtype.ext h)
  have hpos : 0 < f x0 := by
    have h0 : 0 ≤ f x0 := sum_nonneg fun _ _ => Metric.infDist_nonneg
    refine lt_of_le_of_ne h0 fun h => hcom ⟨x0, fun E hE => ?_⟩
    have h1 : Metric.infDist (lam T0 x0) (lam T0 '' closure E) = 0 :=
      (sum_eq_zero_iff_of_nonneg (fun _ _ => Metric.infDist_nonneg)).1 h.symm E hE
    have hcl : IsClosed (lam T0 '' closure E) :=
      (isClosed_closure.isCompact.image (continuous_lam T0)).isClosed
    have h2 : lam T0 x0 ∈ lam T0 '' closure E :=
      (hcl.mem_iff_infDist_zero ((hne E hE).image _)).2 h1
    exact hinj.mem_set_image.1 h2
  have hc : (0:ℝ) < S.card + 1 := by positivity
  refine ⟨f x0 / (S.card + 1), div_pos hpos hc, fun x h => ?_⟩
  exfalso
  have h1 : f x ≤ S.card * (f x0 / (S.card + 1)) := by
    rw [← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun E hE => ?_
    obtain ⟨x', hx', hd⟩ := h E hE
    exact (Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem _ hx')).trans hd
  have h2 : f x0 ≤ f x := hmin (Set.mem_univ x)
  have h3 : (S.card : ℝ) * (f x0 / (S.card + 1)) < f x0 := by
    rw [mul_div_assoc', div_lt_iff₀ hc]
    nlinarith
  linarith

theorem uniform_lebesgue (T0 : Tri X) (P : Pieces X) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ S ⊆ P.parts, ∀ x : X,
      (∀ E ∈ S, ∃ x' ∈ closure E, dist (lam T0 x) (lam T0 x') ≤ δ) →
      ∃ y : X, ∀ E ∈ S, y ∈ closure E := by
  classical
  choose δ hδ h using fun S : Finset (Set X) => lebesgue T0 S
  have hne : (P.parts.powerset.image δ).Nonempty :=
    Finset.Nonempty.image ⟨∅, Finset.empty_mem_powerset _⟩ _
  refine ⟨(P.parts.powerset.image δ).min' hne, ?_, fun S hS x hx => ?_⟩
  · obtain ⟨S, _, hS⟩ := mem_image.1 ((P.parts.powerset.image δ).min'_mem hne)
    rw [← hS]
    exact hδ S
  · refine h S x fun E hE => ?_
    obtain ⟨x', hx', hd⟩ := hx E hE
    refine ⟨x', hx', hd.trans (min'_le _ _ ?_)⟩
    exact mem_image_of_mem _ (mem_powerset.2 hS)

theorem nuH_dual_inj (T : Tri X) (d : ℕ) (y : VFC.HQ d X) (h : nuH (dual T) d y = 0) : y = 0 := by
  obtain ⟨a, ha, hs⟩ := exists_small (dual T) d y
  rw [← ha, nuH_eq (dual T) d a hs] at h
  have h' : qm (dual T) d (Shadow.nerveImage (dual T) d a) = qm (dual T) d 0 := by
    rw [h, map_zero]
  obtain ⟨e, he⟩ := qm_eq.1 h'
  rw [sub_zero] at he
  rw [← ha]
  exact dual_inj T d a hs ⟨e, he⟩

theorem nuH_dual_surj (T : Tri X) (d : ℕ) (c : NerveGroup ℚ (dual T) d)
    (hc : c ∈ cyc (dual T) d) : ∃ y : VFC.HQ d X, nuH (dual T) d y = qm (dual T) d c := by
  obtain ⟨a, hs, ha⟩ := dual_surj T d c hc
  exact ⟨(singularChainComplex ℚ X).homologyπ d a, by rw [nuH_eq (dual T) d a hs, ha]⟩

theorem proj_cyc (P : Pieces X) (d : ℕ)
    (b : (derivedLimit (nerveSystem ℚ X)).cycles (-(d:ℤ))) :
    Shadow.projection P d b ∈ cyc P d := by
  rw [projection_eq]
  exact cyc_of_closed P d _ rfl _ (iCycles_closed _ _ b P rfl)

theorem local_match (T0 : Tri X) (d : ℕ) (z : SteenrodH ℚ X d) (P : Pieces X) :
    ∃ y : VFC.HQ d X, piH P d z = nuH P d y := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨0, ?_⟩
    have hf : IsEmpty (nerveFaces P d) := by
      refine ⟨fun S => ?_⟩
      obtain ⟨x, _⟩ := S.2.2
      exact hX.false x
    have h : ∀ c : NerveGroup ℚ P d, c = 0 := fun c => Finsupp.ext fun S => (hf.false S).elim
    have hq : ∀ q : Qt P d, q = 0 := fun q => by
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [h c]
      rfl
    rw [hq (piH P d z), hq (nuH P d 0)]
  obtain ⟨δ, hδ, hleb⟩ := uniform_lebesgue T0 P
  obtain ⟨T, ε, N, hε, hfine⟩ := exists_fine T0 δ hδ
  obtain ⟨y, hy⟩ := nuH_dual_surj T d _ (proj_cyc (dual T) d (srep d z))
  change nuH (dual T) d y = piH (dual T) d z at hy
  refine ⟨y, ?_⟩
  classical
  -- a map from the fine dual nerve to the given nerve
  set vpt : T.V → X := fun v =>
    if h : ({v} : Finset T.V) ∈ T.F then
      pt T (bvec T {v}) (bvec_mem T h (singleton_nonempty v))
    else Classical.arbitrary X with hvpt
  set φv : ↥(dual T).parts → ↥P.parts := fun E => Shadow.label P (vpt (vt T E)) with hφv
  have hmem : ∀ E, vpt (vt T E) ∈ closure (φv E).val := fun E =>
    subset_closure (P.covers _).choose_spec.2
  have hclose : ∀ (E : ↥(dual T).parts) (x : X), x ∈ closure E.val →
      dist (lam T0 x) (lam T0 (vpt (vt T E))) ≤ δ := by
    intro E x hx
    set A := supp (lam T x) with hA
    have hvA : vt T E ∈ A := mem_supp.2 (lam_vt_pos T hx).ne'
    have hsub : ({vt T E} : Finset T.V) ⊆ A := singleton_subset_iff.2 hvA
    have hF : ({vt T E} : Finset T.V) ∈ T.F := T.down A (lam_supp T x) _ hsub
    refine le_trans (hfine.dist_le x (vpt (vt T E)) A (lam_supp T x) (fun v hv => ?_)
      (fun v hv => ?_)) hε
    · by_contra h
      exact hv (mem_supp.2 h)
    · have e : lam T (vpt (vt T E)) = bvec T {vt T E} := by
        simp only [hvpt, dif_pos hF]
        exact lam_pt T _ _
      rw [e]
      unfold bvec
      rw [if_neg]
      exact fun h => hv (hsub h)
  have hface : ∀ (S : Finset ↥P.parts) (x : X),
      (∀ E ∈ S, ∃ x' ∈ closure E.val, dist (lam T0 x) (lam T0 x') ≤ δ) →
      ∃ w : X, ∀ E ∈ S, w ∈ closure E.val := by
    intro S x h
    obtain ⟨w, hw⟩ := hleb (S.image Subtype.val) (fun E hE => by
      obtain ⟨F, _, rfl⟩ := mem_image.1 hE
      exact F.2) x (fun E hE => by
      obtain ⟨F, hF, rfl⟩ := mem_image.1 hE
      exact h F hF)
    exact ⟨w, fun E hE => hw _ (mem_image_of_mem _ hE)⟩
  let φ : NerveArrow (dual T) P := ⟨φv, fun {n} S => by
    obtain ⟨x, hx⟩ := S.2.2
    obtain ⟨w, hw⟩ := hface (S.val.image φv) x (fun E hE => by
      obtain ⟨F, hF, rfl⟩ := mem_image.1 hE
      exact ⟨_, hmem F, hclose F x (hx F hF)⟩)
    exact ⟨w, fun F hF => hw _ (mem_image_of_mem _ hF)⟩⟩
  set Q := (dual T).commonRefinement P with hQ
  have hD : dual T ≤ Q := Pieces.le_commonRefinement_left _ _
  have hP : P ≤ Q := Pieces.le_commonRefinement_right _ _
  set ρ := NerveArrow.refine hD with hρ
  set σ := NerveArrow.refine hP with hσ
  have hcont : ∀ S : Set ↥Q.parts, Phi Q S →
      Phi P (σ.vertex '' S ∪ (ρ.comp φ).vertex '' S) := by
    intro S hS
    obtain ⟨x, hx⟩ := hS
    have hfin : (σ.vertex '' S ∪ (ρ.comp φ).vertex '' S).Finite := Set.toFinite _
    obtain ⟨w, hw⟩ := hface hfin.toFinset x (fun E hE => by
      rcases hfin.mem_toFinset.1 hE with ⟨F, hF, rfl⟩ | ⟨F, hF, rfl⟩
      · refine ⟨x, closure_mono (Pieces.subset_coarseOf hP F) (hx F hF), ?_⟩
        rw [dist_self]
        exact hδ.le
      · refine ⟨_, hmem (ρ.vertex F), hclose (ρ.vertex F) x ?_⟩
        exact closure_mono (Pieces.subset_coarseOf hD F) (hx F hF))
    exact ⟨w, fun E hE => hw E (hfin.mem_toFinset.2 hE)⟩
  obtain ⟨a, ha, hs⟩ := exists_small Q d y
  have hcQ : Shadow.nerveImage Q d a ∈ cyc Q d := image_cyc Q d a hs
  have hnQ : nuH Q d y = qm Q d (Shadow.nerveImage Q d a) := by
    rw [← ha, nuH_eq Q d a hs]
  have key : Qmap σ d (nuH Q d y) = Qmap φ d (Qmap ρ d (nuH Q d y)) := by
    rw [← Qmap_comp, hnQ]
    exact Qmap_contiguous σ (ρ.comp φ) hcont d _ hcQ
  have hρπ : Qmap ρ d (piH Q d z) = Qmap ρ d (nuH Q d y) := by
    rw [hρ, piH_refine, nuH_refine, hy]
  have hπQ : Qmap σ d (piH Q d z) = Qmap φ d (Qmap ρ d (piH Q d z)) := by
    have hc : Shadow.projection Q d (srep d z) ∈ cyc Q d := proj_cyc Q d _
    rw [← Qmap_comp]
    exact Qmap_contiguous σ (ρ.comp φ) hcont d _ hc
  rw [← piH_refine hP, ← nuH_refine hP, ← hσ, hπQ, hρπ, ← key]

theorem exists_match (T0 : Tri X) (d : ℕ) (z : SteenrodH ℚ X d) :
    ∃ y : VFC.HQ d X, ∀ P : Pieces X, piH P d z = nuH P d y := by
  obtain ⟨y, hy⟩ := local_match T0 d z (dual T0)
  refine ⟨y, fun P => ?_⟩
  set Q := (dual T0).commonRefinement P with hQ
  have hD : dual T0 ≤ Q := Pieces.le_commonRefinement_left _ _
  have hP : P ≤ Q := Pieces.le_commonRefinement_right _ _
  obtain ⟨y', hy'⟩ := local_match T0 d z Q
  have h0 : nuH (dual T0) d (y' - y) = 0 := by
    rw [map_sub, ← hy, ← nuH_refine hD, ← hy', piH_refine, sub_self]
  have e : y' = y := sub_eq_zero.1 (nuH_dual_inj T0 d _ h0)
  rw [← piH_refine hP, ← nuH_refine hP, hy', e]

/-! ### Assembly -/

theorem tri_of (h : FinitePolyhedron X) : Nonempty (Tri X) := by
  classical
  obtain ⟨m, F, down, ⟨e⟩⟩ := h
  set F' : Finset (Finset (Fin m)) :=
    Finset.univ.filter fun A : Finset (Fin m) => (A : Set (Fin m)) ∈ F with hF'
  have hs : ∀ w : Fin m → ℝ, {i | w i ≠ 0} = ((supp w : Finset (Fin m)) : Set (Fin m)) := by
    intro w
    ext i
    simp [supp]
  have hset : {w : Fin m → ℝ | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ {i | w i ≠ 0} ∈ F} =
      realSet F' := by
    ext w
    refine and_congr_right' (and_congr_right' ?_)
    rw [hs w, hF', mem_filter]
    simp
  refine ⟨⟨Fin m, F', fun A hA B hB => ?_, e.trans (Homeomorph.setCongr hset)⟩⟩
  refine mem_filter.2 ⟨mem_univ _, down _ (mem_filter.1 hA).2 _ (coe_subset.2 hB)⟩

theorem proved :
    ∀ (X : Type) [TopologicalSpace X] (h : FinitePolyhedron X),
      CompactSpace X ∧ T2Space X ∧ ∀ d : ℕ,
        (∀ z : SteenrodH ℚ X d, ∃! y : VFC.HQ d X, Shadow.Matches d z y) ∧
        (∀ z y, Shadow.Matches d z y ↔ y = polyhedralImage X h d z) ∧
        ∃ e : SteenrodH ℚ X d ≃ₗ[ℚ] VFC.HQ d X, ∀ z, e z = polyhedralImage X h d z := by
  intro X _ h
  obtain ⟨T0⟩ := tri_of h
  refine ⟨T0.compactSpace, T0.t2Space, fun d => ?_⟩
  have uniq : ∀ (z : SteenrodH ℚ X d) (y y' : VFC.HQ d X),
      (∀ P : Pieces X, piH P d z = nuH P d y) → (∀ P : Pieces X, piH P d z = nuH P d y') →
      y = y' := by
    intro z y y' h1 h2
    refine sub_eq_zero.1 (nuH_dual_inj T0 d _ ?_)
    rw [map_sub, ← h1, ← h2, sub_self]
  have ex : ∀ z : SteenrodH ℚ X d, ∃! y : VFC.HQ d X, Shadow.Matches d z y := fun z => by
    obtain ⟨y, hy⟩ := exists_match T0 d z
    exact ⟨y, (matches_iff d z y).2 hy, fun y' hy' =>
      uniq z y' y ((matches_iff d z y').1 hy') hy⟩
  have graph : ∀ z y, Shadow.Matches d z y ↔ y = polyhedralImage X h d z := fun z y => by
    have hs : Shadow.Matches d z (polyhedralImage X h d z) := Classical.epsilon_spec (ex z).exists
    exact ⟨fun hy => (ex z).unique hy hs, fun e => e ▸ hs⟩
  refine ⟨ex, graph, ?_⟩
  have hp : ∀ (z : SteenrodH ℚ X d) (P : Pieces X),
      piH P d z = nuH P d (polyhedralImage X h d z) := fun z =>
    (matches_iff d z _).1 ((graph z _).2 rfl)
  let f : SteenrodH ℚ X d →ₗ[ℚ] VFC.HQ d X :=
    { toFun := polyhedralImage X h d
      map_add' := fun z z' => uniq (z+z') _ _ (hp _) (fun P => by
        rw [map_add, map_add, hp z P, hp z' P])
      map_smul' := fun r z => uniq (r • z) _ _ (hp _) (fun P => by
        rw [RingHom.id_apply, map_smul, map_smul, hp z P]) }
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun z hz => ?_
    have h0 : ∀ P : Pieces X, piH P d z = 0 := fun P => by
      rw [hp z P]
      change nuH P d (f z) = 0
      rw [hz, map_zero]
    rw [← srep_class d z]
    refine lim_zero (-(d:ℤ)) (-(d:ℤ)-1) (by ring) _ fun P => ?_
    have h1 : qm P d (Shadow.projection P d (srep d z)) = qm P d 0 := by
      rw [map_zero]
      exact h0 P
    obtain ⟨e, he⟩ := qm_eq.1 h1
    rw [sub_zero, projection_eq] at he
    exact d_of_bdry P d _ (by ring) _ ⟨e, he⟩
  have surj : Function.Surjective f := by
    intro y
    set r : ∀ P : Pieces X, ((nerveSystem ℚ X).obj P).X (-(d:ℤ)) := fun P =>
      (nerveCoordinates ℚ P d).symm (Shadow.nerveImage P d (rep P d y)) with hrdef
    have hrc : ∀ P : Pieces X, nerveCoordinates ℚ P d (r P) =
        Shadow.nerveImage P d (rep P d y) := fun P =>
      (nerveCoordinates ℚ P d).apply_symm_apply _
    have hr : ∀ P : Pieces X,
        (((nerveSystem ℚ X).obj P).d (-(d:ℤ)) (-(d:ℤ)+1)).hom (r P) = 0 := fun P => by
      refine closed_of_cyc P d _ rfl (r P) ?_
      rw [hrc]
      exact image_cyc P d _ (rep_small _ _ _)
    have hc : ∀ (P Q : Pieces X) (hPQ : P ≤ Q), ∃ w : ((nerveSystem ℚ X).obj P).X (-(d:ℤ)-1),
        (((nerveSystem ℚ X).step hPQ).f (-(d:ℤ))).hom (r Q) - r P =
          (((nerveSystem ℚ X).obj P).d (-(d:ℤ)-1) (-(d:ℤ))).hom w := by
      intro P Q hPQ
      have h1 : qm P d (nerveMap ℚ (NerveArrow.refine hPQ) d
            (Shadow.nerveImage Q d (rep Q d y))) =
          qm P d (Shadow.nerveImage P d (rep P d y)) := nuH_refine hPQ d y
      obtain ⟨e, he⟩ := qm_eq.1 h1
      have h3 : nerveCoordinates ℚ P d ((((nerveSystem ℚ X).step hPQ).f (-(d:ℤ))).hom (r Q)) =
          nerveMap ℚ (NerveArrow.refine hPQ) d (Shadow.nerveImage Q d (rep Q d y)) := by
        rw [← hrc Q]
        exact nerveBasis_step ℚ hPQ d (r Q)
      have h2 : nerveCoordinates ℚ P d
          ((((nerveSystem ℚ X).step hPQ).f (-(d:ℤ))).hom (r Q) - r P) =
          nerveBoundary ℚ P d e := by
        rw [map_sub, h3, hrc P, he]
      exact d_of_bdry P d _ (by ring) _ ⟨e, h2⟩
    obtain ⟨b, hb⟩ := lim_lift (-(d:ℤ)) r hr hc
    refine ⟨(derivedLimit (nerveSystem ℚ X)).homologyπ (-(d:ℤ)) b, ?_⟩
    refine uniq _ _ _ (hp _) fun P => ?_
    rw [piH_eq]
    change qm P d (Shadow.projection P d b) = qm P d (Shadow.nerveImage P d (rep P d y))
    obtain ⟨w, hw⟩ := hb P
    refine qm_eq.2 ?_
    rw [projection_eq]
    refine Exists.imp (fun e' he' => ?_) (bdry_of_d P d (-(d:ℤ)-1) (by ring) w)
    refine Eq.trans ?_ ((congrArg (nerveCoordinates ℚ P d) hw).trans he')
    rw [← hrc P]
    exact (map_sub _ _ _).symm
  exact ⟨LinearEquiv.ofBijective f ⟨inj, surj⟩, fun z => rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
