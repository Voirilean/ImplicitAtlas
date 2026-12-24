import Mathlib

/-!
# Spectral sequence terms of a filtered cochain complex

For a cochain complex of modules with a decreasing filtration by subcomplexes we define the
terms `Z`, `B`, `E` of page `k`, the differential of page `k`, the maps induced by filtered
chain maps, their invariance under filtered homotopy, and the filtration on cohomology.
-/

open CategoryTheory

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.HyperSS

/-- A cochain complex of modules with a decreasing filtration by subcomplexes. -/
structure FC (R : Type) [CommRing R] where
  K : CochainComplex (ModuleCat.{0} R) ℤ
  Fil : ℤ → (m : ℤ) → Submodule R (K.X m)
  anti : ∀ m, Antitone (fun s => Fil s m)
  d_mem : ∀ (s a b : ℤ) (x : K.X a), x ∈ Fil s a → (K.d a b).hom x ∈ Fil s b

namespace FC
variable {R : Type} [CommRing R] (A : FC R)

/-- The differential as a linear map. -/
def dd (a b : ℤ) : A.K.X a →ₗ[R] A.K.X b := (A.K.d a b).hom

theorem dd_dd (a b c : ℤ) (x : A.K.X a) : A.dd b c (A.dd a b x) = 0 :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (A.K.d_comp_d a b c)) x

theorem dd_shape (a b : ℤ) (h : a + 1 ≠ b) (x : A.K.X a) : A.dd a b x = 0 := by
  have : A.K.d a b = 0 := A.K.shape a b (by simpa using h)
  simp [dd, this]

theorem dd_mem (s a b : ℤ) (x : A.K.X a) (hx : x ∈ A.Fil s a) : A.dd a b x ∈ A.Fil s b :=
  A.d_mem s a b x hx

/-- Cycles of page `r`. -/
def Z (r s m : ℤ) : Submodule R (A.K.X m) :=
  A.Fil s m ⊓ ⨅ b, (A.Fil (s + r) b).comap (A.dd m b)

theorem mem_Z {r s m : ℤ} {x : A.K.X m} :
    x ∈ A.Z r s m ↔ x ∈ A.Fil s m ∧ ∀ b, A.dd m b x ∈ A.Fil (s + r) b := by
  simp [Z, Submodule.mem_iInf]

/-- Boundaries of page `k`. -/
def B (k s m : ℤ) : Submodule R (A.K.X m) :=
  A.Z (k - 1) (s + 1) m ⊔ (A.Z (k - 1) (s - k + 1) (m - 1)).map (A.dd (m - 1) m)

theorem mem_B {k s m : ℤ} {x : A.K.X m} :
    x ∈ A.B k s m ↔ ∃ a ∈ A.Z (k - 1) (s + 1) m, ∃ j : ℤ, j + 1 = m ∧
      ∃ b ∈ A.Z (k - 1) (s - k + 1) j, x = a + A.dd j m b := by
  constructor
  · intro hx
    rw [B, Submodule.mem_sup] at hx
    obtain ⟨a, ha, w, hw, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 hw
    exact ⟨a, ha, m - 1, by omega, b, hb, rfl⟩
  · rintro ⟨a, ha, j, hj, b, hb, rfl⟩
    obtain rfl : j = m - 1 := by omega
    exact Submodule.add_mem_sup ha (Submodule.mem_map.2 ⟨b, hb, rfl⟩)

/-- The term of page `k`. -/
abbrev Ek (k s m : ℤ) : Type := A.Z k s m ⧸ (A.B k s m).comap (A.Z k s m).subtype

def cl (k s m : ℤ) : A.Z k s m →ₗ[R] A.Ek k s m := Submodule.mkQ _

theorem cl_eq_zero {k s m : ℤ} (z : A.Z k s m) :
    A.cl k s m z = 0 ↔ (z : A.K.X m) ∈ A.B k s m := by
  exact Submodule.Quotient.mk_eq_zero _

theorem cl_surjective (k s m : ℤ) : Function.Surjective (A.cl k s m) :=
  Submodule.mkQ_surjective _

theorem cl_eq_cl {k s m : ℤ} (z w : A.Z k s m) :
    A.cl k s m z = A.cl k s m w ↔ (z : A.K.X m) - (w : A.K.X m) ∈ A.B k s m :=
  Submodule.Quotient.eq _

/-- The differential of page `k` on cycles. -/
def dmapZ (k s m s' m' : ℤ) (hs : s' = s + k) (_hm : m' = m + 1) :
    A.Z k s m →ₗ[R] A.Z k s' m' :=
  (A.dd m m').restrict (fun x hx => by
    rw [mem_Z] at hx ⊢
    subst hs
    refine ⟨hx.2 m', fun b => ?_⟩
    rw [dd_dd]
    exact zero_mem _)

/-- The differential of page `k`. -/
def dE (k s m s' m' : ℤ) (hs : s' = s + k) (hm : m' = m + 1) : A.Ek k s m →ₗ[R] A.Ek k s' m' :=
  Submodule.mapQ _ _ (A.dmapZ k s m s' m' hs hm) (fun z hz => by
    show A.dd m m' (z : A.K.X m) ∈ A.B k s' m'
    change (z : A.K.X m) ∈ A.B k s m at hz
    obtain ⟨a, ha, j, hj, b, hb, h⟩ := A.mem_B.1 hz
    rw [h, map_add, dd_dd, add_zero]
    refine A.mem_B.2 ⟨0, zero_mem _, m, by omega, a, ?_, (zero_add _).symm⟩
    rw [show s' - k + 1 = s + 1 by omega]
    exact ha)

theorem dE_cl (k s m s' m' : ℤ) (hs : s' = s + k) (hm : m' = m + 1) (z : A.Z k s m) :
    A.dE k s m s' m' hs hm (A.cl k s m z) = A.cl k s' m' (A.dmapZ k s m s' m' hs hm z) := rfl

theorem dE_dE (k s m s' m' s'' m'' : ℤ) (hs : s' = s + k) (hm : m' = m + 1)
    (hs' : s'' = s' + k) (hm' : m'' = m' + 1) (e : A.Ek k s m) :
    A.dE k s' m' s'' m'' hs' hm' (A.dE k s m s' m' hs hm e) = 0 := by
  obtain ⟨z, rfl⟩ := A.cl_surjective k s m e
  rw [dE_cl, dE_cl, cl_eq_zero]
  show A.dd m' m'' (A.dd m m' (z : A.K.X m)) ∈ _
  rw [dd_dd]
  exact zero_mem _

/-- A filtered chain map. -/
structure Mor (A A' : FC R) where
  f : A.K ⟶ A'.K
  fil : ∀ (s m : ℤ) (x : A.K.X m), x ∈ A.Fil s m → (f.f m).hom x ∈ A'.Fil s m

namespace Mor
variable {A} {A' : FC R} (φ : Mor A A')

def app (m : ℤ) : A.K.X m →ₗ[R] A'.K.X m := (φ.f.f m).hom

theorem app_d (a b : ℤ) (x : A.K.X a) : φ.app b (A.dd a b x) = A'.dd a b (φ.app a x) :=
  (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (φ.f.comm a b)) x).symm

def mapZ (r s m : ℤ) : A.Z r s m →ₗ[R] A'.Z r s m :=
  (φ.app m).restrict (fun x hx => by
    rw [mem_Z] at hx ⊢
    refine ⟨φ.fil _ _ _ hx.1, fun b => ?_⟩
    rw [← φ.app_d]
    exact φ.fil _ _ _ (hx.2 b))

theorem map_B (k s m : ℤ) (x : A.K.X m) (hx : x ∈ A.B k s m) : φ.app m x ∈ A'.B k s m := by
  obtain ⟨a, ha, j, hj, b, hb, rfl⟩ := A.mem_B.1 hx
  rw [map_add, φ.app_d]
  exact A'.mem_B.2 ⟨_, (φ.mapZ _ _ _ ⟨a, ha⟩).2, j, hj, _, (φ.mapZ _ _ _ ⟨b, hb⟩).2, rfl⟩

def mapE (k s m : ℤ) : A.Ek k s m →ₗ[R] A'.Ek k s m :=
  Submodule.mapQ _ _ (φ.mapZ k s m) (fun z hz => φ.map_B k s m _ hz)

theorem mapE_cl (k s m : ℤ) (z : A.Z k s m) :
    φ.mapE k s m (A.cl k s m z) = A'.cl k s m (φ.mapZ k s m z) := rfl

theorem mapE_dE (k s m s' m' : ℤ) (hs : s' = s + k) (hm : m' = m + 1) (e : A.Ek k s m) :
    φ.mapE k s' m' (A.dE k s m s' m' hs hm e) = A'.dE k s m s' m' hs hm (φ.mapE k s m e) := by
  obtain ⟨z, rfl⟩ := A.cl_surjective k s m e
  rw [dE_cl, mapE_cl, mapE_cl, dE_cl]
  congr 1
  exact Subtype.ext (φ.app_d _ _ _)

end Mor

/-- A homotopy of filtered chain maps which preserves the filtration. -/
structure Htp {A A' : FC R} (φ ψ : Mor A A') where
  h : ∀ a b : ℤ, A.K.X a →ₗ[R] A'.K.X b
  fil : ∀ (s a b : ℤ) (x : A.K.X a), x ∈ A.Fil s a → h a b x ∈ A'.Fil s b
  eq : ∀ a b c : ℤ, a + 1 = b → b + 1 = c → ∀ x : A.K.X b,
    ψ.app b x - φ.app b x = A'.dd a b (h b a x) + h c b (A.dd b c x)

variable {A}

/-- Filtered homotopic maps agree on every page `k ≥ 1`. -/
theorem Htp.mapE_eq {A' : FC R} {φ ψ : Mor A A'} (H : Htp φ ψ) {k : ℤ} (hk : 1 ≤ k) (s m : ℤ) :
    φ.mapE k s m = ψ.mapE k s m := by
  apply LinearMap.ext
  intro e
  obtain ⟨z, rfl⟩ := A.cl_surjective k s m e
  rw [Mor.mapE_cl, Mor.mapE_cl, eq_comm, ← sub_eq_zero, ← map_sub, cl_eq_zero]
  show ψ.app m (z : A.K.X m) - φ.app m (z : A.K.X m) ∈ A'.B k s m
  have hz := A.mem_Z.1 z.2
  have hE := H.eq (m - 1) m (m + 1) (by omega) rfl (z : A.K.X m)
  have ha : H.h (m + 1) m (A.dd m (m + 1) (z : A.K.X m)) ∈ A'.Fil (s + k) m :=
    H.fil _ _ _ _ (hz.2 _)
  refine A'.mem_B.2 ⟨H.h (m + 1) m (A.dd m (m + 1) (z : A.K.X m)), ?_, m - 1, by omega,
    H.h m (m - 1) (z : A.K.X m), ?_, by rw [hE, add_comm]⟩
  · rw [mem_Z]
    refine ⟨A'.anti m (by omega : s + 1 ≤ s + k) ha, fun b => ?_⟩
    rw [show s + 1 + (k - 1) = s + k by ring]
    by_cases hb : m + 1 = b
    · subst hb
      have : H.h (m + 1) m (A.dd m (m + 1) (z : A.K.X m)) =
          ψ.app m z - φ.app m z - A'.dd (m - 1) m (H.h m (m - 1) z) := by
        rw [hE]; abel
      rw [this, map_sub, map_sub, dd_dd, sub_zero, ← ψ.app_d, ← φ.app_d]
      exact sub_mem (ψ.fil _ _ _ (hz.2 _)) (φ.fil _ _ _ (hz.2 _))
    · rw [A'.dd_shape _ _ hb]
      exact zero_mem _
  · rw [mem_Z]
    have h1 : H.h m (m - 1) (z : A.K.X m) ∈ A'.Fil s (m - 1) := H.fil _ _ _ _ hz.1
    refine ⟨A'.anti _ (by omega : s - k + 1 ≤ s) h1, fun b => ?_⟩
    rw [show s - k + 1 + (k - 1) = s by ring]
    by_cases hb : m - 1 + 1 = b
    · obtain rfl : b = m := by omega
      have : A'.dd (b - 1) b (H.h b (b - 1) z) =
          ψ.app b z - φ.app b z - H.h (b + 1) b (A.dd b (b + 1) (z : A.K.X b)) := by
        rw [hE]; abel
      rw [this]
      exact sub_mem (sub_mem (ψ.fil _ _ _ hz.1) (φ.fil _ _ _ hz.1))
        (A'.anti _ (by omega : s ≤ s + k) ha)
    · rw [A'.dd_shape _ _ hb]
      exact zero_mem _

variable (A)

/-- Cocycles. -/
def Cyc (m : ℤ) : Submodule R (A.K.X m) := ⨅ b, LinearMap.ker (A.dd m b)

theorem mem_Cyc {m : ℤ} {x : A.K.X m} : x ∈ A.Cyc m ↔ ∀ b, A.dd m b x = 0 := by
  simp [Cyc, Submodule.mem_iInf]

def liftC (m : ℤ) : ModuleCat.of R (A.Cyc m) ⟶ A.K.cycles m :=
  A.K.liftCycles (ModuleCat.ofHom (A.Cyc m).subtype : ModuleCat.of R (A.Cyc m) ⟶ A.K.X m)
    (m + 1) (by simp) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact A.mem_Cyc.1 x.2 (m + 1))

/-- The class of a cocycle. -/
def cls (m : ℤ) : A.Cyc m →ₗ[R] A.K.homology m := (A.liftC m ≫ A.K.homologyπ m).hom

theorem i_liftC (m : ℤ) (x : A.Cyc m) :
    (A.K.iCycles m).hom ((A.liftC m).hom x) = (x : A.K.X m) := by
  have h : A.liftC m ≫ A.K.iCycles m = ModuleCat.ofHom (A.Cyc m).subtype :=
    A.K.liftCycles_i _ _ _ _
  have := congrArg (fun φ => φ.hom x) h
  simpa using this

theorem iCycles_injective (m : ℤ) : Function.Injective (A.K.iCycles m).hom :=
  (ModuleCat.mono_iff_injective (A.K.iCycles m)).1 inferInstance

theorem cls_surjective (m : ℤ) : Function.Surjective (A.cls m) := by
  intro h
  have hπ : Function.Surjective (A.K.homologyπ m).hom :=
    (ModuleCat.epi_iff_surjective (A.K.homologyπ m)).1 inferInstance
  obtain ⟨c, rfl⟩ := hπ h
  have hc : (A.K.iCycles m).hom c ∈ A.Cyc m := A.mem_Cyc.2 fun b =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (A.K.iCycles_d m b)) c
  refine ⟨⟨_, hc⟩, ?_⟩
  have : (A.liftC m).hom ⟨_, hc⟩ = c := A.iCycles_injective m (A.i_liftC m ⟨_, hc⟩)
  show (A.K.homologyπ m).hom ((A.liftC m).hom ⟨_, hc⟩) = _
  rw [this]

theorem cls_eq_zero (m : ℤ) (z : A.Cyc m) :
    A.cls m z = 0 ↔ ∃ y : A.K.X (m - 1), A.dd (m - 1) m y = z := by
  have hto : ∀ y : A.K.X (m - 1),
      (A.K.iCycles m).hom ((A.K.toCycles (m - 1) m).hom y) = A.dd (m - 1) m y :=
    fun y => LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (A.K.toCycles_i (m - 1) m)) y
  have hex : (ShortComplex.mk (A.K.toCycles (m - 1) m) (A.K.homologyπ m)
      (A.K.toCycles_comp_homologyπ _ _)).Exact :=
    ShortComplex.exact_of_g_is_cokernel _ (A.K.homologyIsCokernel (m - 1) m (by simp))
  rw [ShortComplex.moduleCat_exact_iff] at hex
  constructor
  · intro h
    obtain ⟨y, hy⟩ := hex ((A.liftC m).hom z) h
    refine ⟨y, ?_⟩
    rw [← hto, show (A.K.toCycles (m - 1) m).hom y = (A.liftC m).hom z from hy, A.i_liftC]
  · rintro ⟨y, hy⟩
    have : (A.liftC m).hom z = (A.K.toCycles (m - 1) m).hom y :=
      A.iCycles_injective m (by rw [A.i_liftC, hto, hy])
    show (A.K.homologyπ m).hom ((A.liftC m).hom z) = 0
    rw [this]
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (A.K.toCycles_comp_homologyπ (m - 1) m)) y

theorem cls_eq_of (m j : ℤ) (hj : j + 1 = m) (x y : A.Cyc m) (u : A.K.X j)
    (h : A.dd j m u = (x : A.K.X m) - y) : A.cls m x = A.cls m y := by
  obtain rfl : j = m - 1 := by omega
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]
  exact ⟨u, by rw [h, Submodule.coe_sub]⟩

variable {A}

def Mor.mapCyc {A' : FC R} (φ : Mor A A') (m : ℤ) : A.Cyc m →ₗ[R] A'.Cyc m :=
  (φ.app m).restrict (fun x hx => A'.mem_Cyc.2 fun b => by
    rw [← φ.app_d, A.mem_Cyc.1 hx b, map_zero])

theorem Mor.homologyMap_cls {A' : FC R} (φ : Mor A A') (m : ℤ) (z : A.Cyc m) :
    (HomologicalComplex.homologyMap φ.f m).hom (A.cls m z) = A'.cls m (φ.mapCyc m z) := by
  have h1 := congrArg (fun ψ => ψ.hom ((A.liftC m).hom z))
    (HomologicalComplex.homologyπ_naturality φ.f m)
  have h2 : (HomologicalComplex.cyclesMap φ.f m).hom ((A.liftC m).hom z) =
      (A'.liftC m).hom (φ.mapCyc m z) := by
    apply A'.iCycles_injective m
    have h3 := congrArg (fun ψ => ψ.hom ((A.liftC m).hom z))
      (HomologicalComplex.cyclesMap_i φ.f m)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h3
    rw [h3, A.i_liftC, A'.i_liftC]
    rfl
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h1
  rw [h2] at h1
  exact h1

theorem Htp.homologyMap_eq {A' : FC R} {φ ψ : Mor A A'} (H : Htp φ ψ) (m : ℤ) :
    (HomologicalComplex.homologyMap φ.f m).hom = (HomologicalComplex.homologyMap ψ.f m).hom := by
  apply LinearMap.ext
  intro e
  obtain ⟨z, rfl⟩ := A.cls_surjective m e
  rw [Mor.homologyMap_cls, Mor.homologyMap_cls, eq_comm, ← sub_eq_zero, ← map_sub, cls_eq_zero]
  refine ⟨H.h m (m - 1) (z : A.K.X m), ?_⟩
  have hE := H.eq (m - 1) m (m + 1) (by omega) rfl (z : A.K.X m)
  rw [A.mem_Cyc.1 z.2, map_zero, add_zero] at hE
  exact hE.symm

variable (A)

/-- The filtration on cohomology. -/
def FilH (s m : ℤ) : Submodule R (A.K.homology m) :=
  ((A.Fil s m).comap (A.Cyc m).subtype).map (A.cls m)

theorem mem_FilH {s m : ℤ} {h : A.K.homology m} :
    h ∈ A.FilH s m ↔ ∃ z : A.Cyc m, (z : A.K.X m) ∈ A.Fil s m ∧ A.cls m z = h := Iff.rfl

theorem FilH_anti (s m : ℤ) : A.FilH (s + 1) m ≤ A.FilH s m := by
  intro h hh
  obtain ⟨z, hz, rfl⟩ := A.mem_FilH.1 hh
  exact A.mem_FilH.2 ⟨z, A.anti m (by omega : s ≤ s + 1) hz, rfl⟩

theorem Mor.map_FilH {A A' : FC R} (φ : Mor A A') (s m : ℤ) (h : A.K.homology m)
    (hh : h ∈ A.FilH s m) : (HomologicalComplex.homologyMap φ.f m).hom h ∈ A'.FilH s m := by
  obtain ⟨z, hz, rfl⟩ := A.mem_FilH.1 hh
  exact A'.mem_FilH.2 ⟨φ.mapCyc m z, φ.fil _ _ _ hz, (φ.homologyMap_cls m z).symm⟩

/-! ## Bounded filtrations -/

theorem Ek_subsingleton_low {N : ℤ} (hN : ∀ s m, s ≤ N → A.Fil s m = ⊤) {k s m : ℤ} (hk : 1 ≤ k)
    (hs : s < N) : Subsingleton (A.Ek k s m) := by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  obtain ⟨z, rfl⟩ := A.cl_surjective k s m e
  rw [cl_eq_zero]
  have hz := A.mem_Z.1 z.2
  refine A.mem_B.2 ⟨z, A.mem_Z.2 ⟨by rw [hN _ _ (by omega)]; trivial, fun b => ?_⟩, m - 1,
    by omega, 0, zero_mem _, by rw [map_zero, add_zero]⟩
  rw [show s + 1 + (k - 1) = s + k by ring]
  exact hz.2 b

theorem Ek_subsingleton_high (hb : ∀ s m, m < s → A.Fil s m = ⊥) {k s m : ℤ} (hs : m < s) :
    Subsingleton (A.Ek k s m) := by
  refine subsingleton_of_forall_eq 0 fun e => ?_
  obtain ⟨z, rfl⟩ := A.cl_surjective k s m e
  have h0 : (z : A.K.X m) = 0 := by
    have := (A.mem_Z.1 z.2).1
    rw [hb _ _ hs] at this
    simpa using this
  have : z = 0 := Subtype.ext h0
  rw [this, map_zero]

theorem Z_le_Cyc (hb : ∀ s m, m < s → A.Fil s m = ⊥) {k s m : ℤ} (h : m + 1 < s + k) :
    A.Z k s m ≤ A.Cyc m := by
  intro z hz
  rw [mem_Cyc]
  intro b
  by_cases e : m + 1 = b
  · subst e
    have := (A.mem_Z.1 hz).2 (m + 1)
    rw [hb _ _ h] at this
    simpa using this
  · exact A.dd_shape _ _ e _

theorem cls_mem_FilH_of_mem_B (hb : ∀ s m, m < s → A.Fil s m = ⊥) {k p m : ℤ}
    (h : m + 2 ≤ p + k) (z : A.Cyc m) (hz : (z : A.K.X m) ∈ A.B k p m) :
    A.cls m z ∈ A.FilH (p + 1) m := by
  obtain ⟨a, ha, j, hj, u, _, he⟩ := A.mem_B.1 hz
  obtain rfl : j = m - 1 := by omega
  have hac : a ∈ A.Cyc m := A.Z_le_Cyc hb (by omega) ha
  have hwc : A.dd (m - 1) m u ∈ A.Cyc m := A.mem_Cyc.2 fun b => A.dd_dd _ _ _ _
  have : z = ⟨a, hac⟩ + ⟨_, hwc⟩ := Subtype.ext he
  rw [this, map_add, (A.cls_eq_zero m ⟨_, hwc⟩).2 ⟨u, rfl⟩, add_zero]
  exact A.mem_FilH.2 ⟨⟨a, hac⟩, (A.mem_Z.1 ha).1, rfl⟩

theorem mem_B_of_cls {N : ℤ} (hN : ∀ s m, s ≤ N → A.Fil s m = ⊤) {k p m : ℤ} (hk : p - k + 1 ≤ N)
    (z : A.Cyc m) (hzF : (z : A.K.X m) ∈ A.Fil p m) (h : A.cls m z ∈ A.FilH (p + 1) m) :
    (z : A.K.X m) ∈ A.B k p m := by
  obtain ⟨z', hz'F, hz'⟩ := A.mem_FilH.1 h
  have h0 : A.cls m (z - z') = 0 := by rw [map_sub, hz', sub_self]
  obtain ⟨u, hu⟩ := (A.cls_eq_zero m _).1 h0
  rw [Submodule.coe_sub] at hu
  refine A.mem_B.2 ⟨z', A.mem_Z.2 ⟨hz'F, fun b => ?_⟩, m - 1, by omega, u,
    A.mem_Z.2 ⟨by rw [hN _ _ hk]; trivial, fun b => ?_⟩, by rw [hu]; abel⟩
  · rw [A.mem_Cyc.1 z'.2 b]
    exact zero_mem _
  · rw [show p - k + 1 + (k - 1) = p by ring]
    by_cases e : m - 1 + 1 = b
    · obtain rfl : b = m := by omega
      rw [hu]
      exact sub_mem hzF (A.anti _ (by omega : p ≤ p + 1) hz'F)
    · rw [A.dd_shape _ _ e]
      exact zero_mem _

/-! ## Passing from page `k` to page `k + 1` -/

theorem mem_B_succ {k s m s₀ m₀ : ℤ} (hs : s₀ = s - k) (hm : m₀ + 1 = m)
    (z : A.K.X m) (hz : z ∈ A.Z (k + 1) s m) (w : A.K.X m₀) (hw : w ∈ A.Z k s₀ m₀)
    (h : z - A.dd m₀ m w ∈ A.B k s m) : z ∈ A.B (k + 1) s m := by
  obtain ⟨a, ha, j, hj, b, hb, he⟩ := A.mem_B.1 h
  obtain rfl : j = m₀ := by omega
  have hw' := A.mem_Z.1 hw
  have hb' := A.mem_Z.1 hb
  have hy : w + b ∈ A.Z k (s - k) j := by
    refine A.mem_Z.2 ⟨add_mem ?_ (A.anti _ (by omega : s - k ≤ s - k + 1) hb'.1), fun c => ?_⟩
    · rw [← hs]
      exact hw'.1
    · rw [map_add, show s - k + k = s by ring]
      refine add_mem ?_ ?_
      · rw [show s = s₀ + k by omega]
        exact hw'.2 c
      · have := hb'.2 c
        rwa [show s - k + 1 + (k - 1) = s by ring] at this
  have hza : z - A.dd j m (w + b) = a := by
    rw [map_add]
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    abel
  have ha' := A.mem_Z.1 ha
  refine A.mem_B.2 ⟨a, ?_, j, hj, w + b, ?_, by rw [← hza]; abel⟩
  · rw [show k + 1 - 1 = k by ring]
    refine A.mem_Z.2 ⟨ha'.1, fun c => ?_⟩
    rw [← hza, map_sub, dd_dd, sub_zero, show s + 1 + k = s + (k + 1) by ring]
    exact (A.mem_Z.1 hz).2 c
  · rw [show k + 1 - 1 = k by ring, show s - (k + 1) + 1 = s - k by ring]
    exact hy

theorem exists_Z_succ {k s m s₁ m₁ : ℤ} (hs : s₁ = s + k) (hm : m₁ = m + 1)
    (w : A.K.X m) (hw : w ∈ A.Z k s m) (h : A.dd m m₁ w ∈ A.B k s₁ m₁) :
    ∃ z ∈ A.Z (k + 1) s m, w - z ∈ A.B k s m := by
  obtain ⟨a, ha, j, hj, b, hb, he⟩ := A.mem_B.1 h
  obtain rfl : j = m := by omega
  have hb' := A.mem_Z.1 hb
  have hbF : b ∈ A.Fil (s + 1) j := by
    have := hb'.1
    rwa [show s₁ - k + 1 = s + 1 by omega] at this
  have hbd : ∀ c, A.dd j c b ∈ A.Fil (s + k) c := by
    intro c
    have := hb'.2 c
    rwa [show s₁ - k + 1 + (k - 1) = s + k by omega] at this
  have hw' := A.mem_Z.1 hw
  refine ⟨w - b, A.mem_Z.2 ⟨sub_mem hw'.1 (A.anti _ (by omega : s ≤ s + 1) hbF), fun c => ?_⟩, ?_⟩
  · rw [map_sub]
    by_cases e : j + 1 = c
    · obtain rfl : c = m₁ := by omega
      rw [he, add_sub_cancel_right]
      have := (A.mem_Z.1 ha).1
      rwa [show s₁ + 1 = s + (k + 1) by omega] at this
    · rw [A.dd_shape _ _ e, A.dd_shape _ _ e, sub_zero]
      exact zero_mem _
  · rw [sub_sub_cancel]
    refine A.mem_B.2 ⟨b, A.mem_Z.2 ⟨hbF, fun c => ?_⟩, j - 1, by omega, 0, zero_mem _,
      by rw [map_zero, add_zero]⟩
    rw [show s + 1 + (k - 1) = s + k by ring]
    exact hbd c

/-! ## The page `k + 1` as the homology of page `k` -/

theorem Z_succ_le (k s m : ℤ) : A.Z (k + 1) s m ≤ A.Z k s m := by
  intro z hz
  rw [mem_Z] at hz ⊢
  exact ⟨hz.1, fun b => A.anti b (by omega : s + k ≤ s + (k + 1)) (hz.2 b)⟩

/-- The class on page `k` of a cycle of page `k + 1`. -/
def rho (k s m : ℤ) : A.Z (k + 1) s m →ₗ[R] A.Ek k s m :=
  A.cl k s m ∘ₗ Submodule.inclusion (A.Z_succ_le k s m)

theorem rho_apply (k s m : ℤ) (z : A.Z (k + 1) s m) :
    A.rho k s m z = A.cl k s m ⟨z.1, A.Z_succ_le k s m z.2⟩ := rfl

section Homology
variable (k s₀ s s₁ m₀ m m₁ : ℤ) (hs : s = s₀ + k) (hs₁ : s₁ = s + k) (hm : m = m₀ + 1)
  (hm₁ : m₁ = m + 1)

theorem dE_rho (z : A.Z (k + 1) s m) : A.dE k s m s₁ m₁ hs₁ hm₁ (A.rho k s m z) = 0 := by
  rw [rho_apply, dE_cl, cl_eq_zero]
  show A.dd m m₁ z.1 ∈ A.B k s₁ m₁
  have hz := A.mem_Z.1 z.2
  refine A.mem_B.2 ⟨A.dd m m₁ z.1, A.mem_Z.2 ⟨?_, fun b => ?_⟩, m, by omega, 0, zero_mem _,
    by rw [map_zero, add_zero]⟩
  · rw [show s₁ + 1 = s + (k + 1) by omega]
    exact hz.2 m₁
  · rw [dd_dd]
    exact zero_mem _

theorem exists_dE_rho (z : A.Z (k + 1) s m) (hz : (z.1 : A.K.X m) ∈ A.B (k + 1) s m) :
    ∃ y, A.dE k s₀ m₀ s m hs hm y = A.rho k s m z := by
  obtain ⟨u, hu, j, hj, w, hw, he⟩ := A.mem_B.1 hz
  obtain rfl : j = m₀ := by omega
  rw [show k + 1 - 1 = k by ring] at hu hw
  rw [show s - (k + 1) + 1 = s₀ by omega] at hw
  refine ⟨A.cl k s₀ j ⟨w, hw⟩, ?_⟩
  rw [dE_cl, rho_apply, eq_comm, cl_eq_cl]
  show z.1 - A.dd j m w ∈ A.B k s m
  rw [he, add_sub_cancel_right]
  have hu' := A.mem_Z.1 hu
  exact A.mem_B.2 ⟨u, A.mem_Z.2 ⟨hu'.1, fun b =>
    A.anti b (by omega : s + 1 + (k - 1) ≤ s + 1 + k) (hu'.2 b)⟩,
    j, by omega, 0, zero_mem _, by rw [map_zero, add_zero]⟩

theorem cl_succ_of_rho (z : A.Z (k + 1) s m) (y : A.Ek k s₀ m₀)
    (h : A.dE k s₀ m₀ s m hs hm y = A.rho k s m z) : A.cl (k + 1) s m z = 0 := by
  obtain ⟨w, rfl⟩ := A.cl_surjective k s₀ m₀ y
  rw [dE_cl, rho_apply, eq_comm, cl_eq_cl] at h
  rw [cl_eq_zero]
  exact A.mem_B_succ (s₀ := s₀) (m₀ := m₀) (by omega) (by omega) z.1 z.2 w.1 w.2 h

theorem exists_rho (e : A.Ek k s m) (h : A.dE k s m s₁ m₁ hs₁ hm₁ e = 0) :
    ∃ z, A.rho k s m z = e := by
  obtain ⟨w, rfl⟩ := A.cl_surjective k s m e
  rw [dE_cl, cl_eq_zero] at h
  obtain ⟨z, hz, hzw⟩ := A.exists_Z_succ hs₁ hm₁ w.1 w.2 h
  refine ⟨⟨z, hz⟩, ?_⟩
  rw [rho_apply, eq_comm, cl_eq_cl]
  exact hzw

/-- Homology of page `k` at `(s, m)`. -/
abbrev HomQ : Type :=
  LinearMap.ker (A.dE k s m s₁ m₁ hs₁ hm₁) ⧸
    (LinearMap.range (A.dE k s₀ m₀ s m hs hm)).comap
      (LinearMap.ker (A.dE k s m s₁ m₁ hs₁ hm₁)).subtype

def pageCyc : A.Z (k + 1) s m →ₗ[R] LinearMap.ker (A.dE k s m s₁ m₁ hs₁ hm₁) :=
  LinearMap.codRestrict _ (A.rho k s m) (fun z => A.dE_rho k s s₁ m m₁ hs₁ hm₁ z)

def pageMap : A.Ek (k + 1) s m →ₗ[R] A.HomQ k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁ :=
  Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ A.pageCyc k s s₁ m m₁ hs₁ hm₁) (fun z hz => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact A.exists_dE_rho k s₀ s m₀ m hs hm z hz)

theorem pageMap_cl (z : A.Z (k + 1) s m) :
    A.pageMap k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁ (A.cl (k + 1) s m z) =
      Submodule.Quotient.mk (A.pageCyc k s s₁ m m₁ hs₁ hm₁ z) := rfl

theorem pageMap_bijective :
    Function.Bijective (A.pageMap k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z, rfl⟩ := A.cl_surjective (k + 1) s m x
    rw [pageMap_cl, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := hx
    exact A.cl_succ_of_rho k s₀ s m₀ m hs hm z y hy
  · intro q
    obtain ⟨⟨e, he⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, hz⟩ := A.exists_rho k s s₁ m m₁ hs₁ hm₁ e he
    refine ⟨A.cl (k + 1) s m z, ?_⟩
    rw [pageMap_cl]
    exact congrArg _ (Subtype.ext hz)

def pageEquiv : A.Ek (k + 1) s m ≃ₗ[R] A.HomQ k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁ :=
  LinearEquiv.ofBijective _ (A.pageMap_bijective k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁)

theorem pageEquiv_map {A' : FC R} (φ : Mor A A') (w : A.Ek (k + 1) s m)
    (z : LinearMap.ker (A.dE k s m s₁ m₁ hs₁ hm₁))
    (h : A.pageEquiv k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁ w = Submodule.Quotient.mk z)
    (hz : φ.mapE k s m z.1 ∈ LinearMap.ker (A'.dE k s m s₁ m₁ hs₁ hm₁)) :
    A'.pageEquiv k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁ (φ.mapE (k + 1) s m w) =
      Submodule.Quotient.mk ⟨φ.mapE k s m z.1, hz⟩ := by
  obtain ⟨u, rfl⟩ := A.cl_surjective (k + 1) s m w
  have h' : (Submodule.Quotient.mk (A.pageCyc k s s₁ m m₁ hs₁ hm₁ u) :
      A.HomQ k s₀ s s₁ m₀ m m₁ hs hs₁ hm hm₁) = Submodule.Quotient.mk z := h
  rw [Submodule.Quotient.eq] at h'
  obtain ⟨y, hy⟩ := h'
  have hy' : A.dE k s₀ m₀ s m hs hm y = A.rho k s m u - z.1 := hy
  show Submodule.Quotient.mk (A'.pageCyc k s s₁ m m₁ hs₁ hm₁ (φ.mapZ (k + 1) s m u)) = _
  rw [Submodule.Quotient.eq]
  refine ⟨φ.mapE k s₀ m₀ y, ?_⟩
  show A'.dE k s₀ m₀ s m hs hm (φ.mapE k s₀ m₀ y) =
    A'.rho k s m (φ.mapZ (k + 1) s m u) - φ.mapE k s m z.1
  have hr : A'.rho k s m (φ.mapZ (k + 1) s m u) = φ.mapE k s m (A.rho k s m u) := by
    rw [rho_apply, rho_apply, Mor.mapE_cl]
    rfl
  rw [← Mor.mapE_dE, hy', map_sub, hr]

end Homology

/-! ## The graded pieces of the cohomology -/

section Graded
variable {N : ℤ} (hN : ∀ s m, s ≤ N → A.Fil s m = ⊤) (hb : ∀ s m, m < s → A.Fil s m = ⊥)
  (k p m : ℤ) (h1 : m + 2 ≤ p + k) (h2 : p - k + 1 ≤ N)

abbrev GrH : Type := A.FilH p m ⧸ (A.FilH (p + 1) m).comap (A.FilH p m).subtype

include hb h1 in
theorem Z_cyc' : A.Z k p m ≤ A.Cyc m := A.Z_le_Cyc hb (by omega)

def grCyc : A.Z k p m →ₗ[R] A.FilH p m :=
  LinearMap.codRestrict _ (A.cls m ∘ₗ Submodule.inclusion (A.Z_cyc' hb k p m h1))
    (fun z => A.mem_FilH.2 ⟨Submodule.inclusion (A.Z_cyc' hb k p m h1) z,
      (A.mem_Z.1 z.2).1, rfl⟩)

def grMap : A.Ek k p m →ₗ[R] A.GrH p m :=
  Submodule.liftQ _ (Submodule.mkQ _ ∘ₗ A.grCyc hb k p m h1) (fun z hz => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact A.cls_mem_FilH_of_mem_B hb h1 (Submodule.inclusion (A.Z_cyc' hb k p m h1) z) hz)

theorem grMap_cl (z : A.Z k p m) :
    A.grMap hb k p m h1 (A.cl k p m z) = Submodule.Quotient.mk (A.grCyc hb k p m h1 z) := rfl

include hN h2 in
theorem grMap_bijective : Function.Bijective (A.grMap hb k p m h1) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨z, rfl⟩ := A.cl_surjective k p m x
    rw [grMap_cl, Submodule.Quotient.mk_eq_zero] at hx
    rw [cl_eq_zero]
    exact A.mem_B_of_cls hN h2 (Submodule.inclusion (A.Z_cyc' hb k p m h1) z)
      (A.mem_Z.1 z.2).1 hx
  · intro q
    obtain ⟨⟨h, hh⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨z, hz, rfl⟩ := A.mem_FilH.1 hh
    have hzZ : (z.1 : A.K.X m) ∈ A.Z k p m := by
      refine A.mem_Z.2 ⟨hz, fun b => ?_⟩
      rw [A.mem_Cyc.1 z.2 b]
      exact zero_mem _
    exact ⟨A.cl k p m ⟨z.1, hzZ⟩, rfl⟩

def grEquiv : A.Ek k p m ≃ₗ[R] A.GrH p m :=
  LinearEquiv.ofBijective _ (A.grMap_bijective hN hb k p m h1 h2)

end Graded

theorem grEquiv_map {A' : FC R} (φ : Mor A A') {N : ℤ} (hN : ∀ s m, s ≤ N → A.Fil s m = ⊤)
    (hb : ∀ s m, m < s → A.Fil s m = ⊥) (hN' : ∀ s m, s ≤ N → A'.Fil s m = ⊤)
    (hb' : ∀ s m, m < s → A'.Fil s m = ⊥) (k p m : ℤ) (h1 : m + 2 ≤ p + k) (h2 : p - k + 1 ≤ N)
    (w : A.Ek k p m) (z : A.FilH p m)
    (h : A.grEquiv hN hb k p m h1 h2 w = Submodule.Quotient.mk z)
    (hz : (HomologicalComplex.homologyMap φ.f m).hom z.1 ∈ A'.FilH p m) :
    A'.grEquiv hN' hb' k p m h1 h2 (φ.mapE k p m w) =
      Submodule.Quotient.mk ⟨(HomologicalComplex.homologyMap φ.f m).hom z.1, hz⟩ := by
  obtain ⟨u, rfl⟩ := A.cl_surjective k p m w
  have h' : (Submodule.Quotient.mk (A.grCyc hb k p m h1 u) : A.GrH p m) =
      Submodule.Quotient.mk z := h
  rw [Submodule.Quotient.eq] at h'
  have h'' : A.cls m (Submodule.inclusion (A.Z_cyc' hb k p m h1) u) - z.1 ∈ A.FilH (p + 1) m := h'
  show Submodule.Quotient.mk (A'.grCyc hb' k p m h1 (φ.mapZ k p m u)) = _
  rw [Submodule.Quotient.eq]
  show A'.cls m (Submodule.inclusion (A'.Z_cyc' hb' k p m h1) (φ.mapZ k p m u)) -
    (HomologicalComplex.homologyMap φ.f m).hom z.1 ∈ A'.FilH (p + 1) m
  have hr : A'.cls m (Submodule.inclusion (A'.Z_cyc' hb' k p m h1) (φ.mapZ k p m u)) =
      (HomologicalComplex.homologyMap φ.f m).hom
        (A.cls m (Submodule.inclusion (A.Z_cyc' hb k p m h1) u)) := by
    rw [Mor.homologyMap_cls]
    rfl
  rw [hr, ← map_sub]
  exact φ.map_FilH _ _ _ h''

end FC
end ImplicitAtlas.Full.HA.CompactCech.HyperSS
end
