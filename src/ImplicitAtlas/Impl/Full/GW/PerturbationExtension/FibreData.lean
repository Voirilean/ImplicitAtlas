import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.Basic

/-!
# Fibre identification geometry for Pardon Lemma 9.2.9

Packages the fibre identification hypothesis `(e, hl, m₁, ι, hφ)` into `FibreData` and proves
smoothness, verticality, immersion, regular-locus characterization, disjointness from
`markedLocus`, injectivity at regular points, and `j`-compatibility of `φ ∘ ν`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {J : TameJ W} {β : H₂ X} {g n r : ℕ}

/-- Bundled fibre identification data matching the hypothesis of Lemma 9.2.9. -/
structure FibreData (a : StableMap J β g n) (D : IncidenceDivisor V X)
    (F : ThickeningFamily g n r) (φ : a.domain.curve.C → F.C) where
  e : ↥(a.u ⁻¹' D.carrier) ≃ Fin r
  hl : legalMarks a.domain.curve.ν (Fin.append a.domain.mark fun i => (e.symm i).val)
  m₁ : F.M
  ι : MarkedCurve.Iso
    (MarkedCurve.mk (g := g) (n := n + r) a.domain.curve
      (Fin.append a.domain.mark fun i => (e.symm i).val) hl a.domain.genus_eq)
    (F.obj m₁).val
  hφ : ∀ x, φ x = (F.realise m₁ (ι.hom x)).val

namespace FibreData

variable {a : StableMap J β g n} {D : IncidenceDivisor V X}
  {F : ThickeningFamily g n r} {φ : a.domain.curve.C → F.C}
  (fd : FibreData a D F φ)

/-- The holomorphic diffeomorphism `a.domain.curve.N ≃ (F.geom.norm fd.m₁).surface.carrier`. -/
def ψ : a.domain.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ (F.geom.norm fd.m₁).surface.carrier :=
  fd.ι.lift.trans (F.norm fd.m₁)

/-- `φ ∘ ν` on the normalization `a.domain.curve.N`. -/
def liftMap (fd : FibreData a D F φ) : a.domain.curve.N → F.C :=
  fun z => ((F.geom.norm fd.m₁).ν (fd.ψ z)).val

theorem liftMap_eq (z : a.domain.curve.N) :
    fd.liftMap z = ((F.geom.norm fd.m₁).ν (fd.ψ z)).val := rfl

theorem liftMap_apply (z : a.domain.curve.N) :
    fd.liftMap z = φ (a.domain.curve.ν z) := by
  show ((F.geom.norm fd.m₁).ν (fd.ψ z)).val = φ (a.domain.curve.ν z)
  rw [fd.hφ, fd.ι.hom_ν]
  exact (congrArg Subtype.val (F.descent fd.m₁ (fd.ι.lift z))).symm

theorem liftMap_smooth :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) ∞ fd.liftMap := by
  have heq : fd.liftMap = fun z => ((F.geom.norm fd.m₁).ν (fd.ψ z)).val := funext fd.liftMap_eq
  rw [heq]
  exact (F.geom.norm fd.m₁).smooth.comp (contMDiff_real_of_complex fd.ψ.contMDiff)

theorem liftMap_deriv_vertical (z : a.domain.curve.N) (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z v ∈ F.vertical (fd.liftMap z) := by
  have heq : fd.liftMap = (fun q => ((F.geom.norm fd.m₁).ν q).val) ∘ fd.ψ := funext fd.liftMap_eq
  have haux : ∀ (f : a.domain.curve.N → F.C),
      f = (fun q => ((F.geom.norm fd.m₁).ν q).val) ∘ fd.ψ →
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) f z v ∈ F.vertical (f z) := by
    rintro _ rfl
    rw [mfderiv_comp z ((F.geom.norm fd.m₁).smooth.mdifferentiableAt (by simp))
      ((contMDiff_real_of_complex fd.ψ.contMDiff).mdifferentiableAt (by simp))]
    exact (F.geom.norm fd.m₁).vertical (fd.ψ z) _
  exact haux fd.liftMap heq

theorem liftMap_immersion (z : a.domain.curve.N) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z) := by
  have heq : fd.liftMap = (fun q => ((F.geom.norm fd.m₁).ν q).val) ∘ fd.ψ := funext fd.liftMap_eq
  rw [heq, mfderiv_comp z ((F.geom.norm fd.m₁).smooth.mdifferentiableAt (by simp))
    ((contMDiff_real_of_complex fd.ψ.contMDiff).mdifferentiableAt (by simp))]
  have hψ_inj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fd.ψ z) := by
    intro v₁ v₂ hv
    have hcomp := mfderiv_comp z
      ((contMDiff_real_of_complex fd.ψ.symm.contMDiff).mdifferentiableAt (by simp))
      ((contMDiff_real_of_complex fd.ψ.contMDiff).mdifferentiableAt (by simp))
    have hid : (fd.ψ.symm : _ → _) ∘ fd.ψ = id := funext fun q => fd.ψ.symm_apply_apply q
    rw [hid, mfderiv_id] at hcomp
    have h1 := congrArg (fun L => L v₁) hcomp
    have h2 := congrArg (fun L => L v₂) hcomp
    exact h1.trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fd.ψ.symm (fd.ψ z)) hv).trans h2.symm)
  exact ((F.geom.norm fd.m₁).immersion (fd.ψ z)).comp hψ_inj

theorem liftMap_mem_regular_iff (z : a.domain.curve.N) :
    fd.liftMap z ∈ F.regular ↔ a.domain.curve.ν z ∉ a.domain.curve.nodes := by
  constructor
  · intro hreg ⟨z₁, z₂, hne, h1, h2⟩
    have hνeq : (F.geom.norm fd.m₁).ν (fd.ψ z₁) = (F.geom.norm fd.m₁).ν (fd.ψ z₂) := by
      apply Subtype.ext
      rw [← fd.liftMap_eq, ← fd.liftMap_eq, fd.liftMap_apply, fd.liftMap_apply, h1, h2]
    have hreg1 : ((F.geom.norm fd.m₁).ν (fd.ψ z₁)).val ∈ F.regular := by
      rw [← fd.liftMap_eq, fd.liftMap_apply, h1, ← fd.liftMap_apply]
      exact hreg
    exact hne (fd.ψ.injective ((F.geom.norm fd.m₁).unique_lift _ _ hreg1 hνeq))
  · intro hnot
    by_contra hnr
    have hnr' : ((F.geom.norm fd.m₁).ν (fd.ψ z)).val ∉ F.regular := hnr
    obtain ⟨q₁, q₂, hne, hspec⟩ := (F.geom.norm fd.m₁).two_lifts _ hnr'
    have h1 := (hspec q₁).mpr (Or.inl rfl)
    have h2 := (hspec q₂).mpr (Or.inr rfl)
    have hinj : Function.Injective φ := by
      intro x y hxy
      rw [fd.hφ, fd.hφ] at hxy
      exact fd.ι.hom.injective ((F.realise fd.m₁).injective (Subtype.ext hxy))
    have hz1 : a.domain.curve.ν (fd.ψ.symm q₁) = a.domain.curve.ν z := by
      apply hinj
      rw [← fd.liftMap_apply, ← fd.liftMap_apply, fd.liftMap_eq, fd.liftMap_eq, fd.ψ.apply_symm_apply]
      exact congrArg Subtype.val h1
    have hz2 : a.domain.curve.ν (fd.ψ.symm q₂) = a.domain.curve.ν z := by
      apply hinj
      rw [← fd.liftMap_apply, ← fd.liftMap_apply, fd.liftMap_eq, fd.liftMap_eq, fd.ψ.apply_symm_apply]
      exact congrArg Subtype.val h2
    exact hnot ⟨fd.ψ.symm q₁, fd.ψ.symm q₂, fun h => hne (fd.ψ.symm.injective h), hz1, hz2⟩

theorem liftMap_not_mem_markedLocus {z : a.domain.curve.N}
    (hsp : a.domain.curve.ν z ∉ specialPoints a.domain)
    (hD : a.domain.curve.ν z ∉ a.u ⁻¹' D.carrier) :
    fd.liftMap z ∈ F.regular \ F.markedLocus := by
  refine ⟨(fd.liftMap_mem_regular_iff z).mpr fun hn => hsp (Or.inl hn), ?_⟩
  rintro ⟨m₂, k, hk⟩
  have hm : fd.m₁ = m₂ := by
    have h1 : F.F.proj (fd.liftMap z) = fd.m₁ := by
      rw [fd.liftMap_apply, fd.hφ]
      exact (F.realise fd.m₁ _).property
    have h2 : F.F.proj (F.realise m₂ ((F.obj m₂).val.mark k)).val = m₂ :=
      (F.realise m₂ _).property
    rw [← h1, ← h2, ← hk]
  subst hm
  have hval : (F.realise fd.m₁ (fd.ι.hom (a.domain.curve.ν z))).val =
      (F.realise fd.m₁ ((F.obj fd.m₁).val.mark k)).val := by
    rw [← fd.hφ, ← fd.liftMap_apply]; exact hk
  have heq : fd.ι.hom (a.domain.curve.ν z) = (F.obj fd.m₁).val.mark k :=
    (F.realise fd.m₁).injective (Subtype.ext hval)
  have hmark := fd.ι.hom_mark k
  have hcz : a.domain.curve.ν z =
      Fin.append a.domain.mark (fun i => (fd.e.symm i).val) k :=
    fd.ι.hom.injective (heq.trans hmark.symm)
  refine Fin.addCases (m := n) (n := r) ?_ ?_ k hcz
  · intro i hi
    rw [Fin.append_left] at hi
    exact hsp (Or.inr ⟨i, hi.symm⟩)
  · intro i hi
    rw [Fin.append_right] at hi
    rw [hi] at hD
    exact hD (fd.e.symm i).property

theorem liftMap_injective_at_regular {z₀ z : a.domain.curve.N}
    (hreg : fd.liftMap z₀ ∈ F.regular) (heq : fd.liftMap z = fd.liftMap z₀) : z = z₀ := by
  have hν : (F.geom.norm fd.m₁).ν (fd.ψ z₀) = (F.geom.norm fd.m₁).ν (fd.ψ z) := by
    apply Subtype.ext
    rw [← fd.liftMap_eq, ← fd.liftMap_eq, heq]
  have hreg' : ((F.geom.norm fd.m₁).ν (fd.ψ z₀)).val ∈ F.regular := by
    rw [← fd.liftMap_eq]; exact hreg
  exact (fd.ψ.injective ((F.geom.norm fd.m₁).unique_lift _ _ hreg' hν)).symm

theorem liftMap_j (z : a.domain.curve.N) (hc : fd.liftMap z ∈ F.regular)
    (v : TangentSpace 𝓘(ℝ, ℂ) z) :
    F.geom.j (fd.liftMap z) hc
      ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z v,
        fd.liftMap_deriv_vertical z v⟩ =
    ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) fd.liftMap z
        (a.domain.curve.surface.j z v),
      fd.liftMap_deriv_vertical z (a.domain.curve.surface.j z v)⟩ := by
  have heq : fd.liftMap = (fun q => ((F.geom.norm fd.m₁).ν q).val) ∘ fd.ψ := funext fd.liftMap_eq
  have haux : ∀ (f : a.domain.curve.N → F.C) (hf : f = (fun q => ((F.geom.norm fd.m₁).ν q).val) ∘ fd.ψ)
      (hreg : f z ∈ F.regular)
      (hv1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) f z v ∈ F.vertical (f z))
      (hv2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r)) f z (a.domain.curve.surface.j z v) ∈ F.vertical (f z)),
      F.geom.j (f z) hreg ⟨_, hv1⟩ = ⟨_, hv2⟩ := by
    rintro _ rfl hreg hv1 hv2
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, TotalModel g (n + r))) z
      ((F.geom.norm fd.m₁).smooth.mdifferentiableAt (by simp))
      ((contMDiff_real_of_complex fd.ψ.contMDiff).mdifferentiableAt (by simp))
    have h1 : (⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + r))
        ((fun q => ((F.geom.norm fd.m₁).ν q).val) ∘ fd.ψ) z v, hv1⟩ :
          F.vertical ((F.geom.norm fd.m₁).ν (fd.ψ z)).val) =
        (F.geom.norm fd.m₁).dν (fd.ψ z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fd.ψ z v) := by
      apply Subtype.ext
      exact congrArg (fun L => L v) hcomp
    rw [h1]
    dsimp only [Function.comp_apply]
    rw [F.geom.compatible fd.m₁ (fd.ψ z) hreg]
    apply Subtype.ext
    change ((F.geom.norm fd.m₁).dν (fd.ψ z)
      (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) fd.ψ z v))).val = _
    rw [← holo_mfderiv_j fd.ψ.contMDiff z v]
    exact (congrArg (fun L => L (a.domain.curve.surface.j z v)) hcomp).symm
  exact haux fd.liftMap heq hc _ _

end FibreData

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
