import ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary.InteriorPrism.Homology
import ImplicitAtlas.Impl.Full.HA.LocalCross.Basic

/-!
# Interior values of a relative cycle near a boundary point

Let `G : V × [0,1] → M` be a collar of an open set `V` of the boundary `B` of `M`. For a relative
cycle `(a, b)` near a boundary point `x`, with `∂b = -a`, the class of `b` at the interior point
`G(x, μ)` is `(-1)^m G_*([a]_x × [γ]_μ)`, where `m` is the dimension of the boundary
(Pardon A.6.2–A.6.4, using the rank-one description of the relief stalk at `x`).
-/

open CategoryTheory TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.HA ImplicitAtlas.Full.HA.SmallChains
open ImplicitAtlas.Full.GA.Impl.ReliefStalk ImplicitAtlas.Full.HA.Impl.LocalExcision
open ImplicitAtlas.Specs.Full.SA.CylinderTopComparison (gamma)
open scoped TensorProduct
noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary

variable (R : Type) [CommRing R]

/-- A push forward of chains supported in `S` is supported in any set containing `f '' S`. -/
theorem push_supp {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X,Y))
    {S : Set X} {T : Set Y} (h : Set.MapsTo f S T) (n : ℕ) {c : singularChain R X n}
    (hc : c ∈ supp R S n) : push R n f c ∈ supp R T n := by
  have hle : supp R S n ≤ (supp R T n).comap (push R n f) := by
    refine supp_le_of_single R _ fun σ hσ => ?_
    rw [Submodule.mem_comap, push_single]
    refine single_mem_supp R ?_ 1
    rintro _ ⟨u, rfl⟩
    exact h (hσ ⟨u, rfl⟩)
  exact hle hc

theorem mem_supp_univ {X : Type} [TopologicalSpace X] (n : ℕ) (c : singularChain R X n) :
    c ∈ supp R (Set.univ : Set X) n := by
  refine chain_induction R n (P := fun c => c ∈ supp R (Set.univ : Set X) n)
    (zero_mem _) (fun x y hx hy => add_mem hx hy) (fun σ r => ?_) c
  exact single_mem_supp R (Set.subset_univ _) r

variable {M : Type} [TopologicalSpace M] [T2Space M] {B : Set M}

/-- The class of a boundary cycle at a point of `V` is represented by a chain of `V`. -/
theorem exists_local_cycle (V : Set ↥B) (hV : IsOpen V) (x : ↥V) (m : ℕ)
    (a : singularChain R ↥B m) :
    ∃ aV : singularChain R ↥V m,
      ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x}ᶜ : Set ↥V) m aV ∧
      (ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x.1}ᶜ : Set ↥B) m a →
        cl R ({x.1}ᶜ : Set ↥B) m (push R m (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, ↥B)) aV) =
          cl R ({x.1}ᶜ : Set ↥B) m a) := by
  let ι : C(↥V, ↥B) := ⟨Subtype.val, continuous_subtype_val⟩
  have hm : Set.MapsTo ι {x}ᶜ {x.1}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured ι Subtype.val_injective x x.1 rfl
  have hbij := HA.Impl.LocalCross.pointMap_bijective R ι hV.isOpenEmbedding_subtypeVal
    x x.1 rfl m hm
  obtain ⟨α, hα⟩ := hbij.2 (show HA.pointH R x.1 m from cl R ({x.1}ᶜ : Set ↥B) m a)
  obtain ⟨z, hz⟩ := HA.LocalProduct.class_surjective (singularPair R ({x}ᶜ : Set ↥V)) m α
  obtain ⟨aV, haV⟩ := pr_surj (R := R) ({x}ᶜ : Set ↥V) m
    ((singularPair R ({x}ᶜ : Set ↥V)).iCycles m z)
  have hrel : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x}ᶜ : Set ↥V) m aV := by
    unfold ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel
    rw [haV]
    exact HA.LocalProduct.cycle_d _ _ _ z
  have hclaV : cl R ({x}ᶜ : Set ↥V) m aV = α := by
    rw [cl_of hrel, chainClass_eq _ _ _ _ z haV.symm]
    exact hz
  refine ⟨aV, hrel, fun _ => ?_⟩
  rw [(cl_push R ι hm m aV hrel).2, hclaV]
  exact hα

/-- The interior value of a relative cycle at `G(x, μ)` near the boundary point `x`. -/
theorem interior_value (hB : IsClosed B) (m : ℕ) (χ : PartialHomeomorph M (Half m))
    (hχ : ∀ z ∈ χ.source, z ∈ B ↔ (χ z).1.1 = 0)
    (V : Set ↥B) (x : ↥V) (hx : x.1.1 ∈ χ.source)
    (G : C(↥V × unitInterval, M)) (hG0 : ∀ w : ↥V, G (w, 0) = w.1.1)
    (σ : C(M, ℝ)) (τ₁ : ℝ) (hτ : 0 < τ₁) (hσG : ∀ w t, σ (G (w, t)) = τ₁ * t.1)
    (hσB : ∀ z ∈ B, σ z = 0) (hinj : Function.Injective G)
    (N₁ : Opens M) (hxN₁ : x.1.1 ∈ N₁)
    (a : singularChain R ↥B m) (b : singularChain R M (m+1))
    (hab : Data (B := B) (m+1) (N₁ : Set M) a b)
    (aV : singularChain R ↥V m)
    (haV : ImplicitAtlas.Full.GA.Impl.ReliefStalk.Rel R ({x}ᶜ : Set ↥V) m aV)
    (hcl : cl R ({x.1}ᶜ : Set ↥B) m (push R m (⟨Subtype.val, continuous_subtype_val⟩ : C(↥V, ↥B)) aV) =
      cl R ({x.1}ᶜ : Set ↥B) m a) :
    ∃ W : Opens M, x.1.1 ∈ W ∧ ∀ (μ : unitInterval), μ ≠ 0 → μ ≠ 1 → G (x, μ) ∈ W →
      ∃ hG : Set.MapsTo G {(x, μ)}ᶜ {G (x, μ)}ᶜ,
        cl R ({G (x, μ)}ᶜ : Set M) (m+1) b =
          (-1 : R)^m • HA.pointMap R (x, μ) (G (x, μ)) (m+1) G hG
            (HA.pointCross R (HA.Impl.ShuffleLeibniz.relativeShuffleLeibniz R) x μ m 1
              ((show HA.pointH R x m from cl R ({x}ᶜ : Set ↥V) m aV) ⊗ₜ[R]
                (show HA.pointH R μ 1 from cl R ({μ}ᶜ : Set unitInterval) 1 (gamma R)))) := by
  classical
  let ι : C(↥V, ↥B) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨C, hCs, hCc, hrelC⟩ := compact_rel haV
  let N₂ : Set M := {z | σ z < τ₁} ∩ (G '' (C ×ˢ Set.univ))ᶜ
  have hN₂ : IsOpen N₂ := (isOpen_lt σ.continuous continuous_const).inter
    ((hCc.prod isCompact_univ).image G.continuous).isClosed.isOpen_compl
  let N : Opens M := N₁ ⊓ ⟨N₂, hN₂⟩
  have hxN₂ : x.1.1 ∈ N₂ := by
    refine ⟨?_, ?_⟩
    · show σ x.1.1 < τ₁
      rw [hσB _ x.1.2]
      exact hτ
    · rintro ⟨⟨w, t⟩, ⟨hw, -⟩, h⟩
      have h1 : τ₁ * t.1 = 0 := by
        rw [← hσG, h, hσB _ x.1.2]
      have ht : t = 0 := Subtype.ext (by
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 (ne_of_gt hτ)
        · exact h2)
      rw [ht, hG0] at h
      have hwx : w = x := Subtype.ext (Subtype.ext h)
      exact hCs hw (hwx ▸ rfl)
  have hxN : x.1.1 ∈ N := ⟨hxN₁, hxN₂⟩
  have hNc : ∀ w ∈ C, (w.1.1 : M) ∉ (N : Set M) := by
    intro w hw h
    exact h.2.2 ⟨(w, 0), ⟨hw, Set.mem_univ _⟩, hG0 w⟩
  set b₀ : singularChain R M (m+1) := (-1 : R)^m • push R (m+1) G (prism R m aV) with hb₀def
  have hb₀ : Data (B := B) (m+1) (N : Set M) (push R m ι aV) b₀ := by
    refine ⟨?_, ?_⟩
    · have hmaps : Set.MapsTo ι C (Subtype.val ⁻¹' (N : Set M)ᶜ) := fun w hw => hNc w hw
      exact (cl_push R ι hmaps m aV hrelC).1
    · have hbd := bd_prism R C m aV hrelC
      set s : singularChain R (↥V × unitInterval) m := bd R m (prism R m aV) -
        (-1 : R)^m • (push R m (ins 1) aV - push R m (ins 0) aV) with hs
      have hsG : push R m G s ∈ supp R (N : Set M)ᶜ m := by
        refine push_supp R G ?_ m hbd
        rintro ⟨w, t⟩ h
        rcases h with h | h
        · intro hN
          exact hN.2.2 ⟨(w, t), ⟨h.1, Set.mem_univ _⟩, rfl⟩
        · exact absurd h.2 (Set.not_mem_empty _)
      have h1 : push R m G (push R m (ins 1) aV) ∈ supp R (N : Set M)ᶜ m := by
        rw [← push_comp]
        refine push_supp R (G.comp (ins 1)) ?_ m (mem_supp_univ R m aV)
        intro w _ hN
        have h2 : σ (G (w, 1)) < τ₁ := hN.2.1
        rw [hσG] at h2
        simp at h2
      have h0 : push R m G (push R m (ins 0) aV) = push R m (jB B) (push R m ι aV) := by
        rw [← push_comp, ← push_comp]
        have e : G.comp (ins 0) = (jB B).comp ι := ContinuousMap.ext fun w => hG0 w
        rw [e]
      have hbdp : bd R m (prism R m aV) =
          s + (-1 : R)^m • (push R m (ins 1) aV - push R m (ins 0) aV) := by
        rw [hs, sub_add_cancel]
      have hsq : (-1 : R)^m * (-1 : R)^m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hdd : bd R m b₀ = (-1 : R)^m • push R m G (bd R m (prism R m aV)) := by
        rw [hb₀def, map_smul, push_bd]
      have e : bd R m b₀ + push R m (jB B) (push R m ι aV) =
          (-1 : R)^m • push R m G s + push R m G (push R m (ins 1) aV) := by
        rw [hdd, hbdp]
        simp only [map_add, map_smul, map_sub, smul_add, smul_smul, hsq, one_smul, h0]
        abel
      change bd R m b₀ + push R m (jB B) (push R m ι aV) ∈ supp R (N : Set M)ᶜ m
      rw [e]
      exact add_mem (Submodule.smul_mem _ _ hsG) h1
  obtain ⟨D⟩ := exists_datum R hB m χ hχ x.1 hx N hxN
  have hDN : D.K ⊆ (N : Set M) := D.hKN
  obtain ⟨r₁, hint1, hbd1⟩ := D.main (N : Set M) a b
    (data_mono (fun z hz => hz.1) hab) hDN
  obtain ⟨r₂, hint2, hbd2⟩ := D.main (N : Set M) (push R m ι aV) b₀ hb₀ hDN
  have hxK : x.1.1 ∈ D.K := D.hWK D.hzW
  have hr : r₁ = r₂ := by
    have h1 := hbd1 x.1 hxK
    have h2 := hbd2 x.1 hxK
    have h3 : r₁ • cl R ({x.1}ᶜ : Set ↥B) m D.a = r₂ • cl R ({x.1}ᶜ : Set ↥B) m D.a :=
      h1.symm.trans (hcl.symm.trans h2)
    exact (D.genB x.1 D.hzW).1 h3
  refine ⟨D.W, D.hzW, fun μ hμ0 hμ1 hW => ?_⟩
  have hzσ : σ (G (x, μ)) = τ₁ * μ.1 := hσG _ _
  have hzB : G (x, μ) ∉ B := by
    intro h
    rw [hσB _ h] at hzσ
    rcases mul_eq_zero.1 hzσ.symm with h2 | h2
    · exact absurd h2 (ne_of_gt hτ)
    · exact hμ0 (Subtype.ext h2)
  have hG : Set.MapsTo G {(x, μ)}ᶜ {G (x, μ)}ᶜ :=
    HA.Impl.LocalCross.mapsTo_punctured G hinj (x, μ) (G (x, μ)) rfl
  refine ⟨hG, ?_⟩
  have hzK : G (x, μ) ∈ D.K := D.hWK hW
  rw [hint1 _ hzK hzB, hr, ← hint2 _ hzK hzB]
  obtain ⟨hrelP, hclP⟩ := cl_prism R x m aV haV μ hμ0 hμ1
  obtain ⟨hrelG, hclG⟩ := cl_push R G hG (m+1) (prism R m aV) hrelP
  rw [hb₀def, cl_smul _ hrelG, hclG, hclP]
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.EulerData.Homotopy.CylinderEnds.Top.Boundary
end
