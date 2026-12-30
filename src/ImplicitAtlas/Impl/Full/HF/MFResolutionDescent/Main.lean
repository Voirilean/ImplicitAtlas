import ImplicitAtlas.Impl.Full.HF.MFResolutionDescent.TwistedRelations

/-!
# MF resolution descent (Pardon §§8.7.4, 7.7)

Degenerate-edge identity and `HF08MFDescentStatement`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped Classical TensorProduct

set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 1000000

namespace ImplicitAtlas.Full.HF.MFResolutionDescent

open ImplicitAtlas ImplicitAtlas.Full
open ImplicitAtlas.Full.HF
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.FA
open ImplicitAtlas.Full.FA.DgModule
open ImplicitAtlas.Full.FA.AugmentedFlow
open ImplicitAtlas.Full.FA.DiagonalUnit
open ImplicitAtlas.Full.FA.DescentAlgebra
open ImplicitAtlas.Full.FA.TwistedRelations

section MFDescentMain

variable {Z : SimpBase.{0}} {P : Generators.{0, 0} Z.toSemiBase} {H : Type} [Group H]
  {E : EquivariantFlowCategoryDiagram Z.toSemiBase P H} {A : EquivariantCornerAtlas E}
  {orient : CornerAtlas.EquivariantCoherentOrientation E A} {R : Type} [CommRing R]

private lemma mf_loop_vertex (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) :
    k.toSemiMap.app 0 ((SemiBase.stdSimplex 1).vertex (topStdSimplex 1)) = v := by
  have h := k.toSemiMap.comm (topStdSimplex 1) (fun _ : Fin 1 => 0) (strictMono_fin_one _)
  refine h.trans ?_
  rw [hk]
  exact degenerateSimplex_vertex Z v 1

private lemma mf_loop_lastVertex (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) :
    k.toSemiMap.app 0 ((SemiBase.stdSimplex 1).lastVertex (topStdSimplex 1)) = v := by
  have h := k.toSemiMap.comm (topStdSimplex 1) (fun _ : Fin 1 => Fin.last 1) (strictMono_fin_one _)
  refine h.trans ?_
  rw [hk]
  exact degenerateSimplex_lastVertex Z v 1

private def mfLoopCoeff (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) (p q : P.gen v) : R :=
  mfCoefficientAt k (topStdSimplex 1)
    (cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p)
    (cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q)

private lemma mfLoopCoeff_eq (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) (p q : P.gen v) :
    mfLoopCoeff k v hk p q = mfCoefficient k
      ⟨1, topStdSimplex 1, cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p,
        cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ := by
  unfold mfLoopCoeff mfCoefficientAt
  rw [dif_pos (Or.inl Nat.one_pos)]

private lemma mfLoopCoeff_grade (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1) (p q : P.gen v)
    (h : mfLoopCoeff k v hk p q ≠ 0) : P.grade v q = P.grade v p := by
  rw [mfLoopCoeff_eq] at h
  set t : FlowTriple (Generators.pullback k.toSemiMap.toHom P) :=
    ⟨1, topStdSimplex 1, cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p,
      cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ with ht
  have hv : t.vdim = 0 := by
    by_contra hne
    apply h
    unfold mfCoefficient
    rw [dif_neg hne]
  have e : t.vdim = P.grade _ (cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q) -
      P.grade _ (cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p) + ((1 : ℕ) : ℤ) - 1 := rfl
  rw [e, grade_cast (mf_loop_lastVertex k v hk).symm, grade_cast (mf_loop_vertex k v hk).symm] at hv
  omega

private lemma mfLoopCoeff_flows (k : MFAugmentedResolutionCell E A orient R 1) (v : Z.cell 0)
    (hk : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1)
    (hdeg : ∀ p q : P.gen v, p ≠ q →
      IsEmpty (degenerateFlowSpace E (degenerateSimplex Z v) (degenerateSimplex_vertex Z v)
        (degenerateSimplex_lastVertex Z v) 0 p q) →
      ∀ i : ℕ, IsEmpty (degenerateFlowSpace E (degenerateSimplex Z v)
        (degenerateSimplex_vertex Z v) (degenerateSimplex_lastVertex Z v) i p q))
    (p q : P.gen v) (hpq : p ≠ q) (h : mfLoopCoeff k v hk p q ≠ 0) : Flows E v p q := by
  by_contra hne
  have h1 := hdeg p q hpq (not_nonempty_iff.mp hne) 1
  rw [degenerateFlowSpace_eq v 1 p q (Or.inl Nat.one_pos)] at h1
  apply h
  rw [mfLoopCoeff_eq]
  refine mfCoefficient_eq_zero_of_isEmpty k _ ?_
  set t : FlowTriple (Generators.pullback k.toSemiMap.toHom P) :=
    ⟨1, topStdSimplex 1, cast (congrArg P.gen (mf_loop_vertex k v hk).symm) p,
      cast (congrArg P.gen (mf_loop_lastVertex k v hk).symm) q, Or.inl Nat.one_pos⟩ with ht
  have e : t.along k.toSemiMap.toHom = vertexTriple v 1 p q (Or.inl Nat.one_pos) := by
    refine FlowTriple.ext_total ?_ ?_ ?_
    · exact congrArg (Sigma.mk (β := fun n => Z.cell n) 1) hk
    · refine total_of_heq (congrArg (fun σ : Z.cell 1 => Z.toSemiBase.vertex σ) hk) ?_
      exact ((cast_heq _ _).trans (cast_heq _ p)).trans (cast_heq _ p).symm
    · refine total_of_heq (congrArg (fun σ : Z.cell 1 => Z.toSemiBase.lastVertex σ) hk) ?_
      exact ((cast_heq _ _).trans (cast_heq _ q)).trans (cast_heq _ q).symm
  rw [k.toResolutionAtlasData.pullback_fmodule]
  show IsEmpty ↥(E.toFlowCategoryDiagram.X.obj (t.along k.toSemiMap.toHom))
  rw [e]
  exact h1

/-- Every loop of `mfResolutionSemiBase F` over a degenerate edge is chain homotopic to the
identity. -/
theorem mf_resolution_loop
    (F : MFResolutionFaceData (E := E) (A := A) (ω := orient) (R := R))
    (π : SemiMap (mfResolutionSemiBase F) Z.toSemiBase)
    (hπ : ∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    {S : Type} [Ring S] {G : GradedRingStr S}
    (Ht : DgNerveDiagram.{0, 1, 0} (mfResolutionSemiBase F) S G)
    (e : ∀ v : (mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (hres : IsMFResolutionDiagram Ht e)
    (hreg : DegenerateDiagonalRegular E A orient)
    (hlift : boundaryLifting π)
    (k : (mfResolutionSemiBase F).cell 1) (w : (mfResolutionSemiBase F).cell 0)
    (p : (mfResolutionSemiBase F).vertex k = w) (q : (mfResolutionSemiBase F).lastVertex k = w)
    (hk : ∃ v, π.app 1 k = degLoop Z v) :
    ChainHomotopic
      (edgeBetween Ht.toH0Diagram.obj Ht.toH0Diagram.edge k p q)
      (ChainMap.id (Ht.toH0Diagram.obj w)) := by
  obtain ⟨v, hv⟩ := hk
  have hsimp : k.toSemiMap.app 1 (topStdSimplex 1) = degenerateSimplex Z v 1 :=
    (hπ k).symm.trans hv
  set V := (mfResolutionSemiBase F).vertex (n := 1) k with hV
  set L := (mfResolutionSemiBase F).lastVertex (n := 1) k with hL
  have hVz : V.toSemiMap.app 0 (topStdSimplex 0) = v :=
    (F.base_face k (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (mf_loop_vertex k v hsimp)
  have hLz : L.toSemiMap.app 0 (topStdSimplex 0) = v :=
    (F.base_face k (fun _ => Fin.last 1) (strictMono_fin_one _) (topStdSimplex 0)).trans
      (mf_loop_lastVertex k v hsimp)
  have hbij : Function.Bijective (Ht.map k).toLinearMap := by
    refine bijective_of_coeff (P := P) (R := R) (v := v) hVz hLz (e V) (e L)
      (Ht.map k).toLinearMap
      (fun p' q' => mfCoefficientAt k (topStdSimplex 1)
        (cast (congrArg P.gen
          (F.base_face k (fun _ => 0) (strictMono_fin_one _) (topStdSimplex 0))) p')
        (cast (congrArg P.gen
          (F.base_face k (fun _ => Fin.last 1) (strictMono_fin_one _) (topStdSimplex 0))) q'))
      (fun x q' => hres k x q') (Flows E v) ?_ ?_ ?_ (fun _ _ _ => Flows.trans)
      (fun _ _ => Flows.action_lt) (flows_finite v)
    · intro p'
      simp only [cast_cast]
      have hloop : (mfResolutionSemiBase F).vertex (n := 1) k =
          (mfResolutionSemiBase F).lastVertex (n := 1) k := p.trans q.symm
      exact mf_degenerateDiagonalUnit F π hπ hlift hreg v k hloop hsimp _ _
        ((cast_heq _ p').trans (cast_heq _ p').symm)
    · intro p' q' hne h
      simp only [cast_cast] at h
      exact mfLoopCoeff_flows k v hsimp (hreg.1 v) p' q' hne h
    · intro p' q' h
      simp only [cast_cast] at h
      exact mfLoopCoeff_grade k v hsimp p' q' h
  set K := Ht.toH0Diagram with hK
  set f := edgeBetween K.obj K.edge k p q with hf
  have hfbij : Function.Bijective f.toHom.toLinearMap := by
    have he : (f.toHom.toLinearMap : (K.obj w).toGradedModule.carrier →
          (K.obj w).toGradedModule.carrier) =
        (fun y => cast (congrArg (fun u => (K.obj u).toGradedModule.carrier) q) y) ∘
          (Ht.map k).toLinearMap ∘
          (fun x => cast (congrArg (fun u => (K.obj u).toGradedModule.carrier) p.symm) x) := by
      funext x
      rw [hf, edgeBetween_apply]
      rfl
    rw [he]
    exact (Equiv.cast _).bijective.comp (hbij.comp (Equiv.cast _).bijective)
  have hidem : ChainHomotopic (f.comp f) f := by
    have hw : π.app 0 w = v := by
      rw [← p]
      refine (app_vertex π k).trans ?_
      rw [hv]
      exact vertex_degLoop Z v
    obtain ⟨σ, -, hfaces⟩ := lift2 hlift (degPoint Z v) ![k, k, k] ![w, w, w]
      (fun i => by
        rw [face2_degPoint]
        fin_cases i <;> exact hv)
      (fun i j => by
        fin_cases i <;> fin_cases j <;> first | exact p | exact q)
      (fun j => by
        rw [vertexAt_degPoint]
        fin_cases j <;> exact hw)
    exact triangle K σ (hfaces 0) (hfaces 1) (hfaces 2) p q p q p q
  exact homotopic_id_of_idem (isoOfBijective f hfbij) hidem

/-- **Degenerate-edge identity** (§8.7.4 with Proposition 7.7.4): on a trivial Kan augmented MF
resolution, every self-edge lying over a degenerate edge induces a map homotopic to the identity. -/
theorem mf_degenerate_edge_homotopic
    (F : MFResolutionFaceData (E := E) (A := A) (ω := orient) (R := R))
    (π : SemiMap (mfResolutionSemiBase F) Z.toSemiBase)
    (hπ : ∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    (hlift : boundaryLifting π)
    (hreg : DegenerateDiagonalRegular E A orient)
    {S : Type} [Ring S] {G : GradedRingStr S}
    (Ht : DgNerveDiagram.{0, 1, 0} (mfResolutionSemiBase F) S G)
    (carrierEquiv : ∀ v : (mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ novikovSubmodule R
        (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (hres : IsMFResolutionDiagram Ht carrierEquiv)
    (e : (mfResolutionSemiBase F).cell 1)
    (h : (mfResolutionSemiBase F).vertex e = (mfResolutionSemiBase F).lastVertex e)
    (hdeg : IsDegenerate Z (π.app 1 e)) :
    ChainHomotopic
      ((ChainMap.cast (congrArg Ht.vertexDg h.symm)).comp (Ht.edgeChainMap e))
      (ChainMap.id (Ht.vertexDg ((mfResolutionSemiBase F).vertex e))) :=
  mf_resolution_loop F π hπ Ht carrierEquiv hres hreg hlift e _ rfl h.symm
    (eq_degLoop_of_isDegenerate Z hdeg)

/-- **Pardon §8.7.4 / §7.7**: Proof of `HF08MFDescentStatement` for any equivariant flow
category diagram, corner atlas, coherent orientation, and graded Novikov ring over `ℚ`. -/
theorem hf08MFDescentStatement_proved
    (E : EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (orient : CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : GradedActionGroup H) (G : GradedRingStr (NovikovRing ℚ Γ)) :
    HF08MFDescentStatement E A orient Γ G := by
  intro F π Ht e _hdeg hreg _hΓ hπ hres hlift _hhorn
  have hloop : ∀ (k : (mfResolutionSemiBase F).cell 1) (w : (mfResolutionSemiBase F).cell 0)
      (p : (mfResolutionSemiBase F).vertex k = w) (q : (mfResolutionSemiBase F).lastVertex k = w),
      (∃ v, π.app 1 k = degLoop Z v) →
      ChainHomotopic (edgeBetween Ht.toH0Diagram.obj Ht.toH0Diagram.edge k p q)
        (ChainMap.id (Ht.toH0Diagram.obj w)) :=
    fun k w p q hk => mf_resolution_loop F π hπ Ht e hres hreg hlift k w p q hk
  refine ⟨?_, fun H₁ H₂ c₁ c₂ => ?_⟩
  · obtain ⟨Hd, ⟨c⟩⟩ := exists_descent hlift hloop
    exact ⟨Hd, ⟨toDescent c⟩⟩
  · exact exists_unique_iso hlift (degTrivial_of_comparison hlift hloop (ofDescent c₁))
      (degTrivial_of_comparison hlift hloop (ofDescent c₂)) (ofDescent c₁) (ofDescent c₂)

/-- Companion to `hf08MFDescentStatement_proved`: any descended diagram of the MF resolution
automatically satisfies `FA.DegenerateEdgesTrivial`, as needed by continuation
invariance arguments. -/
theorem hf08MFDescent_degenerateEdgesTrivial
    (E : EquivariantFlowCategoryDiagram Z.toSemiBase P H)
    (A : EquivariantCornerAtlas E) (orient : CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : GradedActionGroup H) (G : GradedRingStr (NovikovRing ℚ Γ))
    (F : MFResolutionFaceData (E := E) (A := A) (ω := orient) (R := ℚ))
    (π : SemiMap (mfResolutionSemiBase F) Z.toSemiBase)
    (Ht : DgNerveDiagram.{0, 1, 0} (mfResolutionSemiBase F) (NovikovRing ℚ Γ) G)
    (e : ∀ v : (mfResolutionSemiBase F).cell 0,
      (Ht.obj v).carrier ≃ novikovSubmodule ℚ
        (P.grade (v.toSemiMap.app 0 (topStdSimplex 0)))
        (P.action (v.toSemiMap.app 0 (topStdSimplex 0))))
    (hreg : DegenerateDiagonalRegular E A orient)
    (hπ : ∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (topStdSimplex n))
    (hres : IsMFResolutionDiagram Ht e)
    (hlift : boundaryLifting π)
    (Hdiag : H0Diagram.{0, 0, 0} Z.toSemiBase (NovikovRing ℚ Γ) G)
    (c : DescentComparison π Ht Hdiag) :
    DegenerateEdgesTrivial Hdiag := by
  have hloop : ∀ (k : (mfResolutionSemiBase F).cell 1) (w : (mfResolutionSemiBase F).cell 0)
      (p : (mfResolutionSemiBase F).vertex k = w) (q : (mfResolutionSemiBase F).lastVertex k = w),
      (∃ v, π.app 1 k = degLoop Z v) →
      ChainHomotopic (edgeBetween Ht.toH0Diagram.obj Ht.toH0Diagram.edge k p q)
        (ChainMap.id (Ht.toH0Diagram.obj w)) :=
    fun k w p q hk => mf_resolution_loop F π hπ Ht e hres hreg hlift k w p q hk
  exact degenerateEdgesTrivial_of_degTrivial (degTrivial_of_comparison hlift hloop (ofDescent c))

end MFDescentMain

/-- Entry point of the card `HF_MF_RESOLUTION_DESCENT`. -/
theorem proved :
  (∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0,0} Z.toSemiBase) (H : Type) [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (A : FA.EquivariantCornerAtlas E)
    (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A) (R : Type) [CommRing R]
    (F : MFResolutionFaceData (E := E) (A := A) (ω := ω) (R := R))
    (π : FA.SemiMap (mfResolutionSemiBase F) Z.toSemiBase),
    (∀ {n : ℕ} (ρ : (mfResolutionSemiBase F).cell n),
      π.app n ρ = ρ.toSemiMap.app n (FA.topStdSimplex n)) →
    FA.boundaryLifting π →
    FA.DegenerateDiagonalRegular E A ω →
    ∀ (S : Type) [Ring S] (G : FA.GradedRingStr S)
      (Ht : FA.DgNerveDiagram.{0,1,0} (mfResolutionSemiBase F) S G)
      (carrierEquiv : ∀ v : (mfResolutionSemiBase F).cell 0,
        (Ht.obj v).carrier ≃ FA.novikovSubmodule R
          (P.grade (v.toSemiMap.app 0 (FA.topStdSimplex 0)))
          (P.action (v.toSemiMap.app 0 (FA.topStdSimplex 0)))),
      IsMFResolutionDiagram Ht carrierEquiv →
      ∀ (e : (mfResolutionSemiBase F).cell 1)
        (h : (mfResolutionSemiBase F).vertex e = (mfResolutionSemiBase F).lastVertex e),
        FA.IsDegenerate Z (π.app 1 e) →
        FA.DgModule.ChainHomotopic
          ((FA.DgModule.ChainMap.cast (congrArg Ht.vertexDg h.symm)).comp (Ht.edgeChainMap e))
          (FA.DgModule.ChainMap.id (Ht.vertexDg ((mfResolutionSemiBase F).vertex e)))) ∧
  (∀ (Z : FA.SimpBase.{0}) (P : FA.Generators.{0,0} Z.toSemiBase) (H : Type) [Group H]
    (E : FA.EquivariantFlowCategoryDiagram Z.toSemiBase P H) (A : FA.EquivariantCornerAtlas E)
    (ω : FA.CornerAtlas.EquivariantCoherentOrientation E A)
    (Γ : FA.GradedActionGroup H) (G : FA.GradedRingStr (FA.NovikovRing ℚ Γ)),
    HF08MFDescentStatement E A ω Γ G) := by
  refine ⟨?_, ?_⟩
  · intro Z P H _ E A ω R _ F π hπ hlift hreg S _ G Ht carrierEquiv hres e h hdeg
    exact mf_degenerate_edge_homotopic F π hπ hlift hreg Ht carrierEquiv hres e h hdeg
  · intro Z P H _ E A ω Γ G
    exact hf08MFDescentStatement_proved E A ω Γ G

end ImplicitAtlas.Full.HF.MFResolutionDescent
end
