import ImplicitAtlas.Impl.Full.XP.TerminalAlgebra.CechPurity.NormalizedHyperSpectral.Spectral

/-!
# Convergence for uniformly bounded filtrations
-/

open CategoryTheory ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.CompactCech
open scoped Classical DirectSum

noncomputable section
namespace ImplicitAtlas.Full.HA.CompactCech.HyperSS

namespace FSys

attribute [local irreducible] Sys.ι Sys.lift Sys.map FC.cl FC.dE FC.Mor.mapE FSys.dSys

variable {R : Type} [CommRing R] {I : Type} {Hom : I → I → Type} (D : FSys R I Hom)

/-! ## Convergence -/

theorem colim_sub {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (S : Sys R I Hom V) (h : ∀ i, Subsingleton (V i)) : Subsingleton S.Colim := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨i, y, rfl⟩ := S.exists_rep x
  have := h i
  rw [Subsingleton.elim y 0, map_zero]

def filS (n s : ℤ) : Submodule R (D.HS n).Colim :=
  (D.HS n).sub (fun a => (D.A a).FilH s n) (fun a b f x hx => (D.φ a b f).map_FilH s n x hx)

/-- Transport of a graded piece along an isomorphism. -/
def comapQuot {M M' : Type} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    (e : M ≃ₗ[R] M') (P Q : Submodule R M') :
    (P.comap e.toLinearMap ⧸ (Q.comap e.toLinearMap).comap (P.comap e.toLinearMap).subtype) ≃ₗ[R]
      (P ⧸ Q.comap P.subtype) :=
  Submodule.Quotient.equiv _ _ (e.ofSubmodule' P) (by
    ext ⟨x, hx⟩
    constructor
    · rintro ⟨⟨y, hy⟩, hq, he⟩
      have h : e y = x := congrArg Subtype.val he
      show x ∈ Q
      rw [← h]
      exact hq
    · intro h
      have hx' : e (e.symm x) ∈ P := by rwa [e.apply_symm_apply]
      refine ⟨⟨e.symm x, hx'⟩, ?_, Subtype.ext (e.apply_symm_apply x)⟩
      show e (e.symm x) ∈ Q
      rw [e.apply_symm_apply]
      exact h)

section Conv
variable (H : ℤ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
  (eH : ∀ n, H n ≃ₗ[R] (D.HS n).Colim) {N : ℤ}
  (hN : ∀ (a : I) (s m : ℤ), s ≤ N → (D.A a).Fil s m = ⊤)
  (hb : ∀ (a : I) (s m : ℤ), m < s → (D.A a).Fil s m = ⊥)

def fil (n s : ℤ) : Submodule R (H n) := (D.filS n s).comap (eH n).toLinearMap

theorem fil_anti (n s : ℤ) : D.fil H eH n (s + 1) ≤ D.fil H eH n s := by
  refine Submodule.comap_mono fun x hx => ?_
  obtain ⟨a, h, hh, rfl⟩ := hx
  exact ⟨a, h, (D.A a).FilH_anti s n hh, rfl⟩

include hN in
theorem fil_eq_top (n s : ℤ) (h : s ≤ N) : D.fil H eH n s = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  show eH n x ∈ D.filS n s
  obtain ⟨a, y, hy⟩ := (D.HS n).exists_rep (eH n x)
  obtain ⟨z, rfl⟩ := (D.A a).cls_surjective n y
  refine ⟨a, _, (D.A a).mem_FilH.2 ⟨z, ?_, rfl⟩, hy.symm⟩
  rw [hN a s n h]
  trivial

include hb in
theorem fil_eq_bot (n s : ℤ) (h : n < s) : D.fil H eH n s = ⊥ := by
  refine eq_bot_iff.2 fun x hx => ?_
  have hx' : eH n x ∈ D.filS n s := hx
  obtain ⟨a, y, hy, e⟩ := hx'
  obtain ⟨z, hz, rfl⟩ := (D.A a).mem_FilH.1 hy
  rw [hb a s n h, Submodule.mem_bot] at hz
  have h0 : z = 0 := Subtype.ext hz
  rw [h0, map_zero, map_zero] at e
  rw [Submodule.mem_bot]
  exact (eH n).injective (by rw [← e, map_zero])

include hN hb in
theorem gr_equiv (p q : ℤ) (r : ℕ) (hq : q + 2 ≤ r) (hp : p - (r : ℤ) ≤ N) :
    Nonempty ((↥(D.fil H eH (p + q) p) ⧸
        (D.fil H eH (p + q) (p + 1)).comap (D.fil H eH (p + q) p).subtype) ≃ₗ[R]
      (D.ES ((r : ℤ) + 1) p (p + q) (by omega)).Colim) := by
  have h1 : p + q + 2 ≤ p + ((r : ℤ) + 1) := by omega
  have h2 : p - ((r : ℤ) + 1) + 1 ≤ N := by omega
  have e := (D.HS (p + q)).subquot (D.ES ((r : ℤ) + 1) p (p + q) (by omega))
    (fun a => (D.A a).FilH p (p + q)) (fun a => (D.A a).FilH (p + 1) (p + q))
    (fun a b f x hx => (D.φ a b f).map_FilH p (p + q) x hx)
    (fun a b f x hx => (D.φ a b f).map_FilH (p + 1) (p + q) x hx)
    (fun a => (D.A a).grEquiv (hN a) (hb a) ((r : ℤ) + 1) p (p + q) h1 h2)
    (fun a b f w z h => (D.A a).grEquiv_map (D.φ a b f) (hN a) (hb a) (hN b) (hb b)
      ((r : ℤ) + 1) p (p + q) h1 h2 w z h ((D.φ a b f).map_FilH p (p + q) z.1 z.2))
  exact ⟨(comapQuot (eH (p + q)) (D.filS (p + q) p) (D.filS (p + q) (p + 1))).trans e.symm⟩

end Conv

/-- Convergence of the spectral sequence for uniformly bounded filtrations. -/
theorem converges (H : ℤ → Type) [∀ n, AddCommGroup (H n)] [∀ n, Module R (H n)]
    (eH : ∀ n, H n ≃ₗ[R] (D.HS n).Colim) {N : ℤ}
    (hN : ∀ (a : I) (s m : ℤ), s ≤ N → (D.A a).Fil s m = ⊤)
    (hb : ∀ (a : I) (s m : ℤ), m < s → (D.A a).Fil s m = ⊥) : D.SS.ConvergesTo H := by
  refine ⟨D.fil H eH, D.fil_anti H eH, fun n => ⟨N, fun s hs => D.fil_eq_top H eH hN n s hs⟩,
    fun n => ⟨n + 1, fun s hs => D.fil_eq_bot H eH hb n s (by omega)⟩, fun p q => ?_⟩
  refine ⟨q.natAbs + (p - N).natAbs + 3, fun r hr => ⟨?_, ?_, ?_⟩⟩
  · intro p' q' h₁ h₂
    have hsub : Subsingleton (D.ES ((r : ℤ) + 1) p' (p' + q') (by omega)).Colim := by
      refine colim_sub _ fun a => ?_
      exact (D.A a).Ek_subsingleton_high (fun s m h => hb a s m h) (by omega)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact hsub.elim _ _
  · intro p₀ q₀ h₁ h₂
    have hsub : Subsingleton (D.ES ((r : ℤ) + 1) p₀ (p₀ + q₀) (by omega)).Colim := by
      refine colim_sub _ fun a => ?_
      exact (D.A a).Ek_subsingleton_low (fun s m h => hN a s m h) (by omega) (by omega)
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have h0 : x = 0 := hsub.elim x 0
    rw [h0, map_zero, map_zero]
  · exact D.gr_equiv H eH hN hb p q r (by omega) (by omega)

end FSys
end ImplicitAtlas.Full.HA.CompactCech.HyperSS
end
