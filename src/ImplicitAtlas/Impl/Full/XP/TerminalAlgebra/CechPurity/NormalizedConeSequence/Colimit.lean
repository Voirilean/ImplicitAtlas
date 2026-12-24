import Mathlib

/-!
# Directed colimits of modules along refinements

`Sys` is a family of modules indexed by `I`, with transition maps along a type of morphisms
`Hom i j`.  The transition map does not depend on the chosen morphism, composites and identities
are realised, and any two indices map to a common one.  The colimit is then directed: every
element comes from one index, and an element vanishes only if it vanishes further along.
-/

open scoped Classical DirectSum

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.NormConeSeq

/-- A directed system of modules, given up to the choice of morphism. -/
structure Sys (R : Type) [CommRing R] (I : Type) (Hom : I → I → Type) (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] where
  T : ∀ i j, Hom i j → V i →ₗ[R] V j
  ne : Nonempty I
  dir : ∀ i j : I, ∃ k, Nonempty (Hom i k) ∧ Nonempty (Hom j k)
  indep : ∀ i j (f g : Hom i j), T i j f = T i j g
  comp : ∀ i j k (f : Hom i j) (g : Hom j k), ∃ h : Hom i k, T i k h = T j k g ∘ₗ T i j f
  idn : ∀ i, ∃ e : Hom i i, T i i e = LinearMap.id

namespace Sys

variable {R : Type} [CommRing R] {I : Type} {Hom : I → I → Type} {V : I → Type}
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)] (S : Sys R I Hom V)

/-- The relations identifying an element with its images. -/
def rel : Submodule R (⨁ i, V i) :=
  Submodule.span R {v | ∃ (i j : I) (f : Hom i j) (x : V i),
    v = DirectSum.lof R I V i x - DirectSum.lof R I V j (S.T i j f x)}

/-- The colimit. -/
def Colim : Type := (⨁ i, V i) ⧸ S.rel

instance : AddCommGroup S.Colim := inferInstanceAs (AddCommGroup ((⨁ i, V i) ⧸ S.rel))

instance : Module R S.Colim := inferInstanceAs (Module R ((⨁ i, V i) ⧸ S.rel))

/-- The quotient map from the direct sum. -/
def mkC : (⨁ i, V i) →ₗ[R] S.Colim := S.rel.mkQ

/-- The canonical map from one index. -/
def ι (i : I) : V i →ₗ[R] S.Colim := S.mkC ∘ₗ DirectSum.lof R I V i

theorem ι_T {i j : I} (f : Hom i j) (x : V i) : S.ι j (S.T i j f x) = S.ι i x := by
  symm
  show Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  rw [Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨i, j, f, x, rfl⟩

theorem exists_rep (z : S.Colim) : ∃ i x, z = S.ι i x := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine DirectSum.induction_on w ?_ ?_ ?_
  · obtain ⟨i⟩ := S.ne
    exact ⟨i, 0, by rw [map_zero]; rfl⟩
  · intro i x
    exact ⟨i, x, rfl⟩
  · rintro a b ⟨i, x, hx⟩ ⟨j, y, hy⟩
    obtain ⟨k, ⟨f⟩, ⟨g⟩⟩ := S.dir i j
    refine ⟨k, S.T i k f x + S.T j k g y, ?_⟩
    rw [map_add, S.ι_T, S.ι_T, Submodule.Quotient.mk_add, hx, hy]

theorem exists_rep₂ (a b : S.Colim) : ∃ k x y, a = S.ι k x ∧ b = S.ι k y := by
  obtain ⟨i, x, rfl⟩ := S.exists_rep a
  obtain ⟨j, y, rfl⟩ := S.exists_rep b
  obtain ⟨k, ⟨f⟩, ⟨g⟩⟩ := S.dir i j
  exact ⟨k, S.T i k f x, S.T j k g y, (S.ι_T f x).symm, (S.ι_T g y).symm⟩

/-- The germ of an element: its images at all later indices. -/
def germ (i : I) : V i →ₗ[R] (∀ k, V k) :=
  LinearMap.pi fun k => if h : Nonempty (Hom i k) then S.T i k h.some else 0

/-- Families which vanish from some index on. -/
def eventuallyZero : Submodule R (∀ k, V k) where
  carrier := {φ | ∃ j, ∀ k, Nonempty (Hom j k) → φ k = 0}
  add_mem' := by
    rintro a b ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨l, ⟨f⟩, ⟨g⟩⟩ := S.dir i j
    refine ⟨l, fun k ⟨h⟩ => ?_⟩
    obtain ⟨u, _⟩ := S.comp _ _ _ f h
    obtain ⟨v, _⟩ := S.comp _ _ _ g h
    rw [Pi.add_apply, hi k ⟨u⟩, hj k ⟨v⟩, add_zero]
  zero_mem' := by
    obtain ⟨i⟩ := S.ne
    exact ⟨i, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c a ⟨i, hi⟩
    exact ⟨i, fun k hk => by rw [Pi.smul_apply, hi k hk, smul_zero]⟩

theorem zero_exact (i : I) (x : V i) (h : S.ι i x = 0) :
    ∃ j, ∃ f : Hom i j, S.T i j f x = 0 := by
  let Φ : (⨁ i, V i) →ₗ[R] (∀ k, V k) ⧸ S.eventuallyZero :=
    DirectSum.toModule R I _ fun i => S.eventuallyZero.mkQ ∘ₗ S.germ i
  have hΦ : S.rel ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, b, f, y, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, sub_eq_zero]
    simp only [Φ, DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    refine ⟨b, fun k ⟨g⟩ => ?_⟩
    obtain ⟨u, hu⟩ := S.comp _ _ _ f g
    have h1 : Nonempty (Hom a k) := ⟨u⟩
    have h2 : Nonempty (Hom b k) := ⟨g⟩
    simp only [germ, Pi.sub_apply, LinearMap.pi_apply, dif_pos h1, dif_pos h2]
    rw [S.indep a k h1.some u, hu, LinearMap.comp_apply, S.indep b k h2.some g, sub_self]
  have h0 : Φ (DirectSum.lof R I V i x) = 0 := by
    have : DirectSum.lof R I V i x ∈ S.rel := (Submodule.Quotient.mk_eq_zero _).1 h
    exact hΦ this
  simp only [Φ, DirectSum.toModule_lof, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨j, hj⟩ := h0
  obtain ⟨k, ⟨f⟩, ⟨g⟩⟩ := S.dir i j
  have h1 : Nonempty (Hom i k) := ⟨f⟩
  have := hj k ⟨g⟩
  simp only [germ, LinearMap.pi_apply, dif_pos h1] at this
  exact ⟨k, h1.some, this⟩

/-- Maps out of the colimit. -/
def lift {M : Type} [AddCommGroup M] [Module R M] (ψ : ∀ i, V i →ₗ[R] M)
    (hψ : ∀ i j f x, ψ j (S.T i j f x) = ψ i x) : S.Colim →ₗ[R] M :=
  S.rel.liftQ (DirectSum.toModule R I M ψ) (Submodule.span_le.2 (by
    rintro _ ⟨i, j, f, x, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, DirectSum.toModule_lof,
      DirectSum.toModule_lof, hψ, sub_self]))

@[simp] theorem lift_ι {M : Type} [AddCommGroup M] [Module R M] (ψ : ∀ i, V i →ₗ[R] M)
    (hψ : ∀ i j f x, ψ j (S.T i j f x) = ψ i x) (i : I) (x : V i) :
    S.lift ψ hψ (S.ι i x) = ψ i x := by
  show DirectSum.toModule R I M ψ (DirectSum.lof R I V i x) = _
  rw [DirectSum.toModule_lof]

/-- The map of colimits induced by a natural family. -/
def map {V' : I → Type} [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]
    (S' : Sys R I Hom V') (φ : ∀ i, V i →ₗ[R] V' i)
    (hφ : ∀ i j f x, S'.T i j f (φ i x) = φ j (S.T i j f x)) : S.Colim →ₗ[R] S'.Colim :=
  S.lift (fun i => S'.ι i ∘ₗ φ i) (fun i j f x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hφ, S'.ι_T])

@[simp] theorem map_ι {V' : I → Type} [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]
    (S' : Sys R I Hom V') (φ : ∀ i, V i →ₗ[R] V' i)
    (hφ : ∀ i j f x, S'.T i j f (φ i x) = φ j (S.T i j f x)) (i : I) (x : V i) :
    S.map S' φ hφ (S.ι i x) = S'.ι i (φ i x) := by
  simp [map]

/-- A natural family of isomorphisms induces an isomorphism of colimits. -/
def congr {V' : I → Type} [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]
    (S' : Sys R I Hom V') (e : ∀ i, V i ≃ₗ[R] V' i)
    (he : ∀ i j f x, S'.T i j f (e i x) = e j (S.T i j f x)) : S.Colim ≃ₗ[R] S'.Colim :=
  LinearEquiv.ofLinear (S.map S' (fun i => (e i).toLinearMap) he)
    (S'.map S (fun i => (e i).symm.toLinearMap) (fun i j f y => by
      apply (e j).injective
      simp only [LinearEquiv.coe_coe]
      rw [← he, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))
    (LinearMap.ext fun z => by
      obtain ⟨i, x, rfl⟩ := S'.exists_rep z
      simp)
    (LinearMap.ext fun z => by
      obtain ⟨i, x, rfl⟩ := S.exists_rep z
      simp)

theorem congr_ι {V' : I → Type} [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]
    (S' : Sys R I Hom V') (e : ∀ i, V i ≃ₗ[R] V' i)
    (he : ∀ i j f x, S'.T i j f (e i x) = e j (S.T i j f x)) (i : I) (x : V i) :
    S.congr S' e he (S.ι i x) = S'.ι i (e i x) := by
  simp [congr]

/-- The colimit of a compatible family of submodules. -/
def sub (P : ∀ i, Submodule R (V i))
    (hP : ∀ i j f x, x ∈ P i → S.T i j f x ∈ P j) : Submodule R S.Colim where
  carrier := {x | ∃ i h, h ∈ P i ∧ S.ι i h = x}
  add_mem' := by
    rintro a b ⟨i, x, hx, rfl⟩ ⟨j, y, hy, rfl⟩
    obtain ⟨k, ⟨f⟩, ⟨g⟩⟩ := S.dir i j
    exact ⟨k, S.T i k f x + S.T j k g y, add_mem (hP _ _ _ _ hx) (hP _ _ _ _ hy),
      by rw [map_add, S.ι_T, S.ι_T]⟩
  zero_mem' := by
    obtain ⟨i⟩ := S.ne
    exact ⟨i, 0, zero_mem _, map_zero _⟩
  smul_mem' := by
    rintro c a ⟨i, x, hx, rfl⟩
    exact ⟨i, c • x, Submodule.smul_mem _ _ hx, map_smul _ _ _⟩

theorem mem_sub {P : ∀ i, Submodule R (V i)}
    {hP : ∀ i j f x, x ∈ P i → S.T i j f x ∈ P j} {x : S.Colim} :
    x ∈ S.sub P hP ↔ ∃ i h, h ∈ P i ∧ S.ι i h = x := Iff.rfl

/-! ## Colimits of subquotients -/

/-- Directed colimits commute with subquotients. -/
def subquot {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module R (W i)]
    (S' : Sys R I Hom W) (P Q : ∀ i, Submodule R (V i))
    (hP : ∀ i j f x, x ∈ P i → S.T i j f x ∈ P j)
    (hQ : ∀ i j f x, x ∈ Q i → S.T i j f x ∈ Q j)
    (e : ∀ i, W i ≃ₗ[R] (P i ⧸ (Q i).comap (P i).subtype))
    (he : ∀ i j f w (z : P i), e i w = Submodule.Quotient.mk z →
      e j (S'.T i j f w) = Submodule.Quotient.mk ⟨S.T i j f z.1, hP i j f _ z.2⟩) :
    S'.Colim ≃ₗ[R] (S.sub P hP ⧸ (S.sub Q hQ).comap (S.sub P hP).subtype) := by
  let κ : ∀ i, (P i ⧸ (Q i).comap (P i).subtype) →ₗ[R]
      (S.sub P hP ⧸ (S.sub Q hQ).comap (S.sub P hP).subtype) := fun i =>
    Submodule.mapQ _ _ (LinearMap.codRestrict (S.sub P hP) (S.ι i ∘ₗ (P i).subtype)
      (fun z => ⟨i, z.1, z.2, rfl⟩)) (fun z hz => ⟨i, z.1, hz, rfl⟩)
  have κ_mk : ∀ i (z : P i), κ i (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ⟨S.ι i z.1, ⟨i, z.1, z.2, rfl⟩⟩ := fun i z => rfl
  let Ψ : S'.Colim →ₗ[R] (S.sub P hP ⧸ (S.sub Q hQ).comap (S.sub P hP).subtype) :=
    S'.lift (fun i => κ i ∘ₗ (e i).toLinearMap) (fun i j f w => by
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e i w)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [he i j f w z hz.symm, ← hz, κ_mk, κ_mk]
      exact congrArg _ (Subtype.ext (S.ι_T f z.1)))
  have Ψ_ι : ∀ i w, Ψ (S'.ι i w) = κ i (e i w) := fun i w => S'.lift_ι _ _ i w
  refine LinearEquiv.ofBijective Ψ ⟨?_, ?_⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨i, w, rfl⟩ := S'.exists_rep x
    obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (e i w)
    rw [Ψ_ι, ← hz, κ_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨b, q, hq, e1⟩ := hx
    have e2 : S.ι b q = S.ι i z.1 := e1
    obtain ⟨c, ⟨f⟩, ⟨g⟩⟩ := S.dir i b
    have h3 : S.ι c (S.T i c f z.1 - S.T b c g q) = 0 := by
      rw [map_sub, S.ι_T, S.ι_T, sub_eq_zero]
      exact e2.symm
    obtain ⟨d, u, hu⟩ := S.zero_exact _ _ h3
    rw [map_sub, sub_eq_zero] at hu
    obtain ⟨v, hv⟩ := S'.comp _ _ _ f u
    obtain ⟨v', hv'⟩ := S.comp _ _ _ f u
    have h4 := he c d u _ _ (he i c f w z hz.symm)
    have h5 : (⟨S.T c d u (S.T i c f z.1), hP _ _ _ _ (hP _ _ _ _ z.2)⟩ : P d) ∈
        (Q d).comap (P d).subtype := by
      show S.T c d u (S.T i c f z.1) ∈ Q d
      rw [hu]
      exact hQ _ _ _ _ (hQ _ _ _ _ hq)
    rw [(Submodule.Quotient.mk_eq_zero _).2 h5] at h4
    have h6 : S'.T c d u (S'.T i c f w) = 0 := (e d).injective (h4.trans (map_zero _).symm)
    rw [← S'.ι_T f w, ← S'.ι_T u, h6, map_zero]
  · intro q
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a, y, hy, rfl⟩ := hx
    refine ⟨S'.ι a ((e a).symm (Submodule.Quotient.mk ⟨y, hy⟩)), ?_⟩
    rw [Ψ_ι, LinearEquiv.apply_symm_apply, κ_mk]

theorem sub_ker {V' : I → Type} [∀ i, AddCommGroup (V' i)] [∀ i, Module R (V' i)]
    (S' : Sys R I Hom V') (φ : ∀ i, V i →ₗ[R] V' i)
    (hφ : ∀ i j f x, S'.T i j f (φ i x) = φ j (S.T i j f x))
    (hP : ∀ i j f x, x ∈ LinearMap.ker (φ i) → S.T i j f x ∈ LinearMap.ker (φ j)) :
    S.sub (fun i => LinearMap.ker (φ i)) hP = LinearMap.ker (S.map S' φ hφ) := by
  apply le_antisymm
  · rintro _ ⟨a, y, hy, rfl⟩
    rw [LinearMap.mem_ker, S.map_ι, LinearMap.mem_ker.1 hy, map_zero]
  · intro x hx
    obtain ⟨a, y, rfl⟩ := S.exists_rep x
    rw [LinearMap.mem_ker, S.map_ι] at hx
    obtain ⟨b, f, hf⟩ := S'.zero_exact _ _ hx
    rw [hφ] at hf
    exact ⟨b, S.T a b f y, hf, S.ι_T f y⟩

theorem sub_range {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module R (U i)]
    (S0 : Sys R I Hom U) (φ : ∀ i, U i →ₗ[R] V i)
    (hφ : ∀ i j f x, S.T i j f (φ i x) = φ j (S0.T i j f x))
    (hP : ∀ i j f x, x ∈ LinearMap.range (φ i) → S.T i j f x ∈ LinearMap.range (φ j)) :
    S.sub (fun i => LinearMap.range (φ i)) hP = LinearMap.range (S0.map S φ hφ) := by
  apply le_antisymm
  · rintro _ ⟨a, y, ⟨u, rfl⟩, rfl⟩
    exact ⟨S0.ι a u, S0.map_ι S φ hφ a u⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨a, u, rfl⟩ := S0.exists_rep x
    exact ⟨a, φ a u, ⟨u, rfl⟩, (S0.map_ι S φ hφ a u).symm⟩

end Sys
end ImplicitAtlas.Full.HA.CompactCech.NormConeSeq
end
