import ImplicitAtlas.Specs.Full.EQ.FlowFaceChains

/-!
# Pardon §8.7.3: homology of the relative augmented chains

We use the image of the actual pushforward. The two chain identities in the
statement suffice for descent, even with different orders on the two models.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFAugRelative

set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 2000000

/-- Keep the specified cycle submodules, so the homology quotients below
specialize definitionally to both versions of total homology. -/
structure Chains where
  M : ℕ → Type
  [grp : ∀ n, AddCommGroup (M n)]
  d : ∀ n, M (n + 1) →ₗ[ℤ] M n
  Z : ∀ n, Submodule ℤ (M n)
  z0 : Z 0 = ⊤
  zs : ∀ n, Z (n + 1) = LinearMap.ker (d n)
  sq : ∀ n, (d n).comp (d (n + 1)) = 0

attribute [instance] Chains.grp

namespace Chains

variable (C : Chains)

abbrev bd (n : ℕ) : Submodule ℤ (C.Z n) :=
  (LinearMap.range (C.d n)).comap (C.Z n).subtype

abbrev H (n : ℕ) := (C.Z n) ⧸ C.bd n

abbrev cl (n : ℕ) : C.Z n →ₗ[ℤ] C.H n := (C.bd n).mkQ

theorem cl_surj (n : ℕ) : Function.Surjective (C.cl n) :=
  (C.bd n).mkQ_surjective

theorem cl_zero (n : ℕ) (x : C.Z n) :
    C.cl n x = 0 ↔ ∃ u, C.d n u = x.val :=
  Submodule.Quotient.mk_eq_zero (C.bd n)

theorem cl_eq (n : ℕ) (x y : C.Z n) :
    C.cl n x = C.cl n y ↔ ∃ u, C.d n u = x.val - y.val := by
  rw [← sub_eq_zero, ← map_sub, C.cl_zero]
  rfl

theorem closed (n : ℕ) (x : C.M (n + 1)) :
    x ∈ C.Z (n + 1) ↔ C.d n x = 0 := by
  rw [C.zs, LinearMap.mem_ker]

theorem d_closed (n : ℕ) (u : C.M (n + 1)) : C.d n u ∈ C.Z n := by
  cases n with
  | zero => rw [C.z0]; exact Submodule.mem_top
  | succ n => exact (C.closed n _).2 (LinearMap.congr_fun (C.sq n) u)

end Chains

/-- A degree-preserving chain map. -/
structure Arrow (C Q : Chains) where
  f : ∀ n, C.M n →ₗ[ℤ] Q.M n
  comm : ∀ n x, Q.d n (f (n + 1) x) = f n (C.d n x)

namespace Arrow

variable {C Q : Chains} (p : Arrow C Q)

theorem sends (n : ℕ) (z : C.Z n) : p.f n z.val ∈ Q.Z n := by
  cases n with
  | zero => rw [Q.z0]; exact Submodule.mem_top
  | succ n =>
    apply (Q.closed n _).2
    rw [p.comm, (C.closed n _).1 z.property, map_zero]

def cycles (n : ℕ) : C.Z n →ₗ[ℤ] Q.Z n :=
  ((p.f n).comp (C.Z n).subtype).codRestrict _ (p.sends n)

def hom (n : ℕ) : C.H n →ₗ[ℤ] Q.H n :=
  Submodule.mapQ (C.bd n) (Q.bd n) (p.cycles n) (by
    intro z hz
    obtain ⟨x, hx⟩ : ∃ x, C.d n x = z.val := hz
    exact ⟨p.f (n + 1) x, (p.comm n x).trans (congrArg (p.f n) hx)⟩)

theorem hom_cl (n : ℕ) (z : C.Z n) :
    p.hom n (C.cl n z) = Q.cl n (p.cycles n z) := rfl

theorem formula (n : ℕ) (z : C.Z n) :
    ∃ w : Q.Z n, w.val = p.f n z.val ∧ p.hom n (C.cl n z) = Q.cl n w :=
  ⟨p.cycles n z, rfl, rfl⟩

end Arrow

/-- Degreewise hypotheses on the chain groups, before passing to homology. -/
structure Pair (B C Q : Chains) where
  i : Arrow B C
  p : Arrow C Q
  inj : ∀ n, Function.Injective (i.f n)
  surj : ∀ n, Function.Surjective (p.f n)
  ker : ∀ n x, p.f n x = 0 ↔ ∃ y, i.f n y = x

namespace Pair

variable {B C Q : Chains} (s : Pair B C Q)

theorem pi_zero (n : ℕ) (y : B.M n) : s.p.f n (s.i.f n y) = 0 :=
  (s.ker n _).2 ⟨y, rfl⟩

theorem reflects (n : ℕ) (y : B.M n) (hy : s.i.f n y ∈ C.Z n) : y ∈ B.Z n := by
  cases n with
  | zero => rw [B.z0]; exact Submodule.mem_top
  | succ n =>
    apply (B.closed n _).2
    apply s.inj n
    rw [map_zero, ← s.i.comm]
    exact (C.closed n _).1 hy

theorem lift_d (n : ℕ) (z : Q.Z (n + 1)) (x : C.M (n + 1))
    (hx : s.p.f (n + 1) x = z.val) :
    ∃ y : B.Z n, s.i.f n y.val = C.d n x := by
  have hz : s.p.f n (C.d n x) = 0 := by
    rw [← s.p.comm, hx]
    exact (Q.closed n _).1 z.property
  obtain ⟨y, hy⟩ := (s.ker n _).1 hz
  exact ⟨⟨y, s.reflects n y (hy.symm ▸ C.d_closed n x)⟩, hy⟩

/-- Any two lifts of a single cycle give homologous preimages. -/
theorem independent (n : ℕ) (x x' : C.M (n + 1)) (y y' : B.Z n)
    (he : s.p.f (n + 1) x = s.p.f (n + 1) x')
    (hy : s.i.f n y.val = C.d n x) (hy' : s.i.f n y'.val = C.d n x') :
    B.cl n y = B.cl n y' := by
  obtain ⟨u, hu⟩ := (s.ker (n + 1) (x - x')).1 (by rw [map_sub, he, sub_self])
  refine (B.cl_eq n _ _).2 ⟨u, s.inj n ?_⟩
  rw [← s.i.comm, hu, map_sub, map_sub, hy, hy']

/-- First give the value on cycles. A lift of a boundary can be chosen to
be a boundary, so the resulting linear map factors through homology. -/
theorem connecting (n : ℕ) :
    ∃ δ : Q.H (n + 1) →ₗ[ℤ] B.H n, ∀ (z : Q.Z (n + 1)) (x : C.M (n + 1)),
      s.p.f (n + 1) x = z.val → ∀ y : B.Z n, s.i.f n y.val = C.d n x →
        δ (Q.cl (n + 1) z) = B.cl n y := by
  have lifts : ∀ z : Q.Z (n + 1), ∃ (x : C.M (n + 1)) (y : B.Z n),
      s.p.f (n + 1) x = z.val ∧ s.i.f n y.val = C.d n x := by
    intro z
    obtain ⟨x, hx⟩ := s.surj (n + 1) z.val
    obtain ⟨y, hy⟩ := s.lift_d n z x hx
    exact ⟨x, y, hx, hy⟩
  choose a b hab using lifts
  have value : ∀ (z : Q.Z (n + 1)) (x : C.M (n + 1)), s.p.f (n + 1) x = z.val →
      ∀ y : B.Z n, s.i.f n y.val = C.d n x → B.cl n (b z) = B.cl n y := by
    intro z x hx y hy
    exact s.independent n (a z) x (b z) y ((hab z).1.trans hx.symm) (hab z).2 hy
  let F : Q.Z (n + 1) →ₗ[ℤ] B.H n :=
    { toFun := fun z => B.cl n (b z)
      map_add' := by
        intro z w
        rw [← map_add]
        apply value (z + w) (a z + a w) _ (b z + b w)
        · change s.i.f n ((b z).val + (b w).val) = _
          rw [map_add, (hab z).2, (hab w).2, map_add]
        · rw [map_add, (hab z).1, (hab w).1]; rfl
      map_smul' := by
        intro r z
        change B.cl n (b (r • z)) = r • B.cl n (b z)
        rw [← map_smul]
        apply value (r • z) (r • a z) _ (r • b z)
        · change s.i.f n (r • (b z).val) = _
          rw [map_smul, (hab z).2, map_smul]
        · rw [map_smul, (hab z).1]; rfl }
  have kill : Q.bd (n + 1) ≤ LinearMap.ker F := by
    intro z hz
    obtain ⟨v, hv⟩ : ∃ v, Q.d (n + 1) v = z.val := hz
    obtain ⟨u, hu⟩ := s.surj (n + 2) v
    apply LinearMap.mem_ker.mpr
    have hd : C.d n (C.d (n + 1) u) = 0 := LinearMap.congr_fun (C.sq n) u
    exact (value z (C.d (n + 1) u) (by rw [← s.p.comm, hu, hv]) 0
      ((map_zero (s.i.f n)).trans hd.symm)).trans (map_zero (B.cl n))
  exact ⟨(Q.bd (n + 1)).liftQ F kill, value⟩

theorem exact_middle (n : ℕ) :
    LinearMap.ker (s.p.hom n) = LinearMap.range (s.i.hom n) := by
  ext t
  constructor
  · obtain ⟨x, rfl⟩ := C.cl_surj n t
    rw [LinearMap.mem_ker, s.p.hom_cl, Q.cl_zero]
    rintro ⟨v, hv⟩
    obtain ⟨u, hu⟩ := s.surj (n + 1) v
    have hp : s.p.f n (x.val - C.d n u) = 0 := by
      rw [map_sub, ← s.p.comm, hu, hv]
      exact sub_self _
    obtain ⟨y, hy⟩ := (s.ker n _).1 hp
    have hcy : y ∈ B.Z n := by
      apply s.reflects n
      rw [hy]
      exact (C.Z n).sub_mem x.property (C.d_closed n u)
    refine ⟨B.cl n ⟨y, hcy⟩, ?_⟩
    rw [s.i.hom_cl, eq_comm, C.cl_eq]
    refine ⟨u, ?_⟩
    change C.d n u = x.val - s.i.f n y
    rw [hy, sub_sub_cancel]
  · rintro ⟨t, rfl⟩
    obtain ⟨y, rfl⟩ := B.cl_surj n t
    rw [LinearMap.mem_ker, s.i.hom_cl, s.p.hom_cl, Q.cl_zero]
    exact ⟨0, (map_zero _).trans (s.pi_zero n y.val).symm⟩

theorem exact_quotient (n : ℕ) (δ : Q.H (n + 1) →ₗ[ℤ] B.H n)
    (hδ : ∀ (z : Q.Z (n + 1)) (x : C.M (n + 1)), s.p.f (n + 1) x = z.val →
      ∀ y : B.Z n, s.i.f n y.val = C.d n x → δ (Q.cl (n + 1) z) = B.cl n y) :
    LinearMap.ker δ = LinearMap.range (s.p.hom (n + 1)) := by
  ext t
  constructor
  · obtain ⟨z, rfl⟩ := Q.cl_surj (n + 1) t
    obtain ⟨x, hx⟩ := s.surj (n + 1) z.val
    obtain ⟨y, hy⟩ := s.lift_d n z x hx
    rw [LinearMap.mem_ker, hδ z x hx y hy, B.cl_zero]
    rintro ⟨u, hu⟩
    have hc : x - s.i.f (n + 1) u ∈ C.Z (n + 1) := by
      rw [C.closed, map_sub, s.i.comm, hu, hy, sub_self]
    refine ⟨C.cl (n + 1) ⟨_, hc⟩, ?_⟩
    rw [s.p.hom_cl]
    apply congrArg (Q.cl (n + 1))
    apply Subtype.ext
    change s.p.f (n + 1) (x - s.i.f (n + 1) u) = _
    rw [map_sub, hx, s.pi_zero, sub_zero]
  · rintro ⟨t, rfl⟩
    obtain ⟨x, rfl⟩ := C.cl_surj (n + 1) t
    have hx := (C.closed n _).1 x.property
    rw [LinearMap.mem_ker, s.p.hom_cl]
    exact (hδ _ x.val rfl 0 ((map_zero _).trans hx.symm)).trans (map_zero _)

theorem exact_sub (n : ℕ) (δ : Q.H (n + 1) →ₗ[ℤ] B.H n)
    (hδ : ∀ (z : Q.Z (n + 1)) (x : C.M (n + 1)), s.p.f (n + 1) x = z.val →
      ∀ y : B.Z n, s.i.f n y.val = C.d n x → δ (Q.cl (n + 1) z) = B.cl n y) :
    LinearMap.ker (s.i.hom n) = LinearMap.range δ := by
  ext t
  constructor
  · obtain ⟨y, rfl⟩ := B.cl_surj n t
    rw [LinearMap.mem_ker, s.i.hom_cl, C.cl_zero]
    rintro ⟨x, hx⟩
    have hz : s.p.f (n + 1) x ∈ Q.Z (n + 1) := by
      rw [Q.closed, s.p.comm, hx]
      exact s.pi_zero n y.val
    exact ⟨Q.cl (n + 1) ⟨_, hz⟩, hδ _ x rfl y hx.symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨z, rfl⟩ := Q.cl_surj (n + 1) t
    obtain ⟨x, hx⟩ := s.surj (n + 1) z.val
    obtain ⟨y, hy⟩ := s.lift_d n z x hx
    rw [LinearMap.mem_ker, hδ z x hx y hy, s.i.hom_cl, C.cl_zero]
    exact ⟨x, hy.symm⟩

theorem endpoint : LinearMap.range (s.p.hom 0) = ⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro t
  obtain ⟨z, rfl⟩ := Q.cl_surj 0 t
  obtain ⟨x, hx⟩ := s.surj 0 z.val
  have hc : x ∈ C.Z 0 := by rw [C.z0]; exact Submodule.mem_top
  refine ⟨C.cl 0 ⟨x, hc⟩, ?_⟩
  rw [s.p.hom_cl]
  exact congrArg (Q.cl 0) (Subtype.ext hx)

end Pair

/-! ### Specialization to the actual total differentials and supported image -/

def absolute {I A X : Type} [TopologicalSpace X] {Y : MFSet I}
    (h : AugmentedHorizontal Y A X) : Chains where
  M := augmentedChain Y A X
  grp := fun _ => inferInstance
  d := augmentedTotalDiff h
  Z := augmentedTotalCycles h
  z0 := rfl
  zs := fun _ => rfl
  sq := h.totcomp

def relative {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A X : Type)
    [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex)
    (h : AugmentedHorizontal Y A X) (hr : AugmentedRelativeHorizontal Y Y' A X X' φ h) :
    Chains where
  M := augmentedRelativeChain Y Y' A X X' φ
  grp := fun _ => inferInstance
  d := augmentedRelativeTotalDiff Y Y' A X X' φ h hr
  Z := augmentedRelativeTotalCycles Y Y' A X X' φ h hr
  z0 := rfl
  zs := fun _ => rfl
  sq := hr.totcomp

/-- The relative sequence of Pardon §8.7.3, with a positive connecting
map computed by the total boundary of any lift. -/
theorem proved : AugmentedRelativeStatement := by
  intro I I' Y Y' _ _ A X inst X' φ h h' inc quot hinj hv he
  have sv : ∀ n, augmentedSupported Y Y' A X X' φ (n + 1) ≤
      (augmentedSupported Y Y' A X X' φ n).comap (augmentedDiff Y A X n) := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨augmentedDiff Y' A X' n x, (LinearMap.congr_fun (hv n) x).symm⟩
  have sh : ∀ n, augmentedSupported Y Y' A X X' φ (n + 1) ≤
      (augmentedSupported Y Y' A X X' φ n).comap (h.d n) := by
    rintro n _ ⟨x, rfl⟩
    exact ⟨h'.d n x, (LinearMap.congr_fun (he n) x).symm⟩
  let hr : AugmentedRelativeHorizontal Y Y' A X X' φ h :=
    { d := fun n => Submodule.mapQ _ _ (augmentedDiff Y A X n) (sv n)
      induced := fun _ _ => rfl
      e := fun n => Submodule.mapQ _ _ (h.d n) (sh n)
      inducedh := fun _ _ => rfl
      totcomp := by
        intro n
        refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
        exact congrArg (quot n) (LinearMap.congr_fun (h.totcomp n) x) }
  let s : Pair (absolute h') (absolute h) (relative Y Y' A X X' φ h hr) :=
    { i := { f := inc
             comm := by
               intro n x
               change augmentedDiff Y A X n (inc (n + 1) x) + h.d n (inc (n + 1) x) =
                 inc n (augmentedDiff Y' A X' n x + h'.d n x)
               rw [map_add]
               exact congrArg₂ (· + ·) (LinearMap.congr_fun (hv n) x) (LinearMap.congr_fun (he n) x) }
      p := { f := quot
             comm := by
               intro n x
               change hr.d n (quot (n + 1) x) + hr.e n (quot (n + 1) x) =
                 quot n (augmentedDiff Y A X n x + h.d n x)
               rw [map_add]
               exact congrArg₂ (· + ·) (hr.induced n x) (hr.inducedh n x) }
      inj := hinj
      surj := fun n => (augmentedSupported Y Y' A X X' φ n).mkQ_surjective
      ker := fun n _ => Submodule.Quotient.mk_eq_zero (augmentedSupported Y Y' A X X' φ n) }
  choose δ hδ using s.connecting
  refine ⟨hr, s.i.hom, s.p.hom, δ, s.i.formula, s.p.formula, ?_, s.exact_middle,
    fun n => s.exact_quotient n (δ n) (hδ n), fun n => s.exact_sub n (δ n) (hδ n),
    s.endpoint⟩
  intro n z x hx
  obtain ⟨y, hy⟩ := s.lift_d n z x hx
  exact ⟨y, hy, hδ n z x hx y hy⟩

end ImplicitAtlas.Full.EQ.MFAugRelative

end
