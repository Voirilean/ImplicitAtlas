import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTrajAux

/-!
# Concatenation of smooth buildings (`ConcatTraj`)
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTree
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatLine

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTraj

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : AN.SymplecticStructure I M}

section ConcatBuilding

variable {m₀ m₁ n k₀ k₁ : ℕ}
  {e₀ : AN.FloerSimplex.Face m₀ n} {e₁ : AN.FloerSimplex.Face m₁ n}
  {τ₀ : AN.FloerHamiltonianSimplex symp m₀} {τ₁ : AN.FloerHamiltonianSimplex symp m₁}
  {σ : AN.FloerHamiltonianSimplex symp n}
  (h₀ : IsFaceOf e₀ τ₀ σ) (h₁ : IsFaceOf e₁ τ₁ σ)
  (he₀ : e₀ 0 = 0) (he₁ : e₁ (Fin.last m₁) = Fin.last n)
  (hmid : e₀ (Fin.last m₀) = e₁ 0)
  {γm₀ : τ₀.Orbit 0} {r₀ : τ₀.Orbit (Fin.last m₀)}
  {r₁ : τ₁.Orbit 0} {γp₁ : τ₁.Orbit (Fin.last m₁)}
  {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}

/-- Concatenation of two smooth buildings along `e₀`, `e₁`. -/
def concatBuilding (hr : HEq r₀ r₁) (hm : HEq γm₀ γm) (hp : HEq γp₁ γp)
    {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) :
    AN.FloerSmoothBuilding σ (concatTree T₀ T₁)
      (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁) γm γp where
  orbit := concatOrbit h₀ h₁ he₀ he₁ hmid u₀ u₁
  orbit_first := by
    apply eq_of_heq
    have h1 := cast_heq (congrArg σ.Orbit (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).first)
      (concatOrbit h₀ h₁ he₀ he₁ hmid u₀ u₁ 0)
    have h2 : HEq (concatOrbit h₀ h₁ he₀ he₁ hmid u₀ u₁ 0) (u₀.orbit 0) :=
      concatOrbit_A h₀ h₁ he₀ he₁ hmid u₀ u₁ 0
    have h3 : HEq (u₀.orbit 0) γm₀ :=
      (cast_heq (congrArg τ₀.Orbit p₀.first) (u₀.orbit 0)).symm.trans (heq_of_eq u₀.orbit_first)
    exact h1.trans (h2.trans (h3.trans hm))
  orbit_last := by
    apply eq_of_heq
    have h1 := cast_heq (congrArg σ.Orbit (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).last)
      (concatOrbit h₀ h₁ he₀ he₁ hmid u₀ u₁ (Fin.last (k₀ + k₁)))
    have hidx : Fin.last (k₀ + k₁) = (⟨k₀ + (Fin.last k₁).val, by simp⟩ : Fin (k₀ + k₁ + 1)) := by
      ext; simp
    have h2 : HEq (concatOrbit h₀ h₁ he₀ he₁ hmid u₀ u₁ (Fin.last (k₀ + k₁)))
        (u₁.orbit (Fin.last k₁)) := by
      rw [hidx]; exact concatOrbit_B h₀ h₁ he₀ he₁ hmid hr u₀ u₁ (Fin.last k₁)
    have h3 : HEq (u₁.orbit (Fin.last k₁)) γp₁ :=
      (cast_heq (congrArg τ₁.Orbit p₁.last) (u₁.orbit (Fin.last k₁))).symm.trans
        (heq_of_eq u₁.orbit_last)
    exact h1.trans (h2.trans (h3.trans hp))
  map := concatMap u₀ u₁
  map_smooth := by
    intro i c
    refine Fin.addCases (motive := fun i => (concatTree T₀ T₁).pieceOf c = i →
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (concatMap u₀ u₁ i c)
        (AN.cylinderDomain (concatTree T₀ T₁).main (concatTree T₀ T₁).negEnd
          (concatTree T₀ T₁).posEnd i c)) ?_ ?_ i
    · intro i₀ hpc₀
      rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
      · have hc₀ := Fin.castAdd_injective k₀ k₁ (by simpa [concatTree] using hpc₀)
        have hf : concatMap u₀ u₁ (Fin.castAdd k₁ i₀) (embA T₀ T₁ c₀) = u₀.map i₀ c₀ :=
          funext (concatMap_castAdd_embA u₀ u₁ i₀ c₀)
        simp only [concatTree, cylinderDomain_castAdd_embA, hf]
        exact u₀.map_smooth i₀ c₀ hc₀
      · exact absurd (by simpa [concatTree] using hpc₀.symm) (castAdd_ne_natAdd _ _)
    · intro i₁ hpc₁
      rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
      · exact absurd (by simpa [concatTree] using hpc₁) (castAdd_ne_natAdd _ _)
      · have hc₁ := natAdd_inj (by simpa [concatTree] using hpc₁)
        have hf : concatMap u₀ u₁ (Fin.natAdd k₀ i₁) (embB T₀ T₁ c₁) = u₁.map i₁ c₁ :=
          funext (concatMap_natAdd_embB u₀ u₁ i₁ c₁)
        simp only [concatTree, cylinderDomain_natAdd_embB, hf]
        exact u₁.map_smooth i₁ c₁ hc₁
  map_node := Fin.addCases
    (fun n₀ => by simp [concatTree, u₀.map_node n₀])
    (fun n₁ => by simp [concatTree, u₁.map_node n₁])
  asymptotic_neg := by
    refine Fin.addCases ?_ ?_
    · intro i₀; rw [mainCylinderMap_castAdd]
      have hidx : (Fin.castAdd k₁ i₀).castSucc = Fin.castLE (by omega) i₀.castSucc := Fin.ext rfl
      rw [hidx, orbit_angleLoop_of_heq (concatHam_A he₀ he₁ hmid h₀ i₀.castSucc)
        (concatOrbit_A h₀ h₁ he₀ he₁ hmid u₀ u₁ i₀.castSucc)]
      exact u₀.asymptotic_neg i₀
    · intro i₁; rw [mainCylinderMap_natAdd]
      have hidx : (Fin.natAdd k₀ i₁).castSucc = ⟨k₀ + i₁.castSucc.val, by simp; omega⟩ := by
        ext; simp
      rw [hidx, orbit_angleLoop_of_heq (concatHam_B he₀ he₁ hmid h₁ i₁.castSucc)
        (concatOrbit_B h₀ h₁ he₀ he₁ hmid hr u₀ u₁ i₁.castSucc)]
      exact u₁.asymptotic_neg i₁
  asymptotic_pos := by
    refine Fin.addCases ?_ ?_
    · intro i₀; rw [mainCylinderMap_castAdd]
      have hidx : (Fin.castAdd k₁ i₀).succ = Fin.castLE (by omega) i₀.succ := Fin.ext rfl
      rw [hidx, orbit_angleLoop_of_heq (concatHam_A he₀ he₁ hmid h₀ i₀.succ)
        (concatOrbit_A h₀ h₁ he₀ he₁ hmid u₀ u₁ i₀.succ)]
      exact u₀.asymptotic_pos i₀
    · intro i₁; rw [mainCylinderMap_natAdd]
      have hidx : (Fin.natAdd k₀ i₁).succ = ⟨k₀ + i₁.succ.val, by simp; omega⟩ := by
        ext; simp; omega
      rw [hidx, orbit_angleLoop_of_heq (concatHam_B he₀ he₁ hmid h₁ i₁.succ)
        (concatOrbit_B h₀ h₁ he₀ he₁ hmid hr u₀ u₁ i₁.succ)]
      exact u₁.asymptotic_pos i₁
  finite_energy := by
    refine Fin.addCases ?_ ?_
    · intro i₀; rw [mainCylinderMap_castAdd]
      have hE : AN.floerEnergy σ ((concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).line (Fin.castAdd k₁ i₀))
          (fun q : ℝ × ℝ => T₀.mainCylinderMap u₀.map i₀ ((q.1 : AN.AngleCircle), q.2)) =
          AN.floerEnergy τ₀ (p₀.line i₀)
          (fun q : ℝ × ℝ => T₀.mainCylinderMap u₀.map i₀ ((q.1 : AN.AngleCircle), q.2)) := by
        unfold AN.floerEnergy; congr 1; funext q
        have hl : (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).line (Fin.castAdd k₁ i₀) =
            fun r => AN.FloerSimplex.faceInclusion e₀ (p₀.line i₀ r) :=
          funext (concatLine_line_castAdd _ _ _ _ _ _ _ i₀)
        rw [hl]; exact congrArg ENNReal.ofReal (floerEnergyDensity_push h₀ (p₀.line i₀) _ q.1 q.2)
      rw [hE]; exact u₀.finite_energy i₀
    · intro i₁; rw [mainCylinderMap_natAdd]
      have hE : AN.floerEnergy σ ((concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).line (Fin.natAdd k₀ i₁))
          (fun q : ℝ × ℝ => T₁.mainCylinderMap u₁.map i₁ ((q.1 : AN.AngleCircle), q.2)) =
          AN.floerEnergy τ₁ (p₁.line i₁)
          (fun q : ℝ × ℝ => T₁.mainCylinderMap u₁.map i₁ ((q.1 : AN.AngleCircle), q.2)) := by
        unfold AN.floerEnergy; congr 1; funext q
        have hl : (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).line (Fin.natAdd k₀ i₁) =
            fun r => AN.FloerSimplex.faceInclusion e₁ (p₁.line i₁ r) :=
          funext (concatLine_line_natAdd _ _ _ _ _ _ _ i₁)
        rw [hl]; exact congrArg ENNReal.ofReal (floerEnergyDensity_push h₁ (p₁.line i₁) _ q.1 q.2)
      rw [hE]; exact u₁.finite_energy i₁
  homology := by
    refine Fin.addCases ?_ ?_
    · intro i₀ D₀ D₁ hD₀ hD₁
      have hidx1 : (Fin.castAdd k₁ i₀).castSucc = Fin.castLE (by omega) i₀.castSucc := Fin.ext rfl
      have hidx2 : (Fin.castAdd k₁ i₀).succ = Fin.castLE (by omega) i₀.succ := Fin.ext rfl
      have ha := concatOrbit_A h₀ h₁ he₀ he₁ hmid u₀ u₁ i₀.castSucc
      have hb := concatOrbit_A h₀ h₁ he₀ he₁ hmid u₀ u₁ i₀.succ
      have hHa := concatHam_A he₀ he₁ hmid h₀ (p₀ := p₀) (p₁ := p₁) i₀.castSucc
      have hHb := concatHam_A he₀ he₁ hmid h₀ (p₀ := p₀) (p₁ := p₁) i₀.succ
      rw [← hidx1] at ha hHa
      rw [← hidx2] at hb hHb
      rw [pieceChain_castAdd, orbit_angleLoop_of_heq hHa ha, orbit_angleLoop_of_heq hHb hb]
      exact homology_transfer hHa hHb ha hb _ (u₀.homology i₀) D₀ D₁ hD₀ hD₁
    · intro i₁ D₀ D₁ hD₀ hD₁
      have hidx1 : (Fin.natAdd k₀ i₁).castSucc = ⟨k₀ + i₁.castSucc.val, by simp; omega⟩ := by
        ext; simp
      have hidx2 : (Fin.natAdd k₀ i₁).succ = ⟨k₀ + i₁.succ.val, by simp; omega⟩ := by
        ext; simp; omega
      have ha := concatOrbit_B h₀ h₁ he₀ he₁ hmid hr u₀ u₁ i₁.castSucc
      have hb := concatOrbit_B h₀ h₁ he₀ he₁ hmid hr u₀ u₁ i₁.succ
      have hHa := concatHam_B he₀ he₁ hmid h₁ (p₀ := p₀) (p₁ := p₁) i₁.castSucc
      have hHb := concatHam_B he₀ he₁ hmid h₁ (p₀ := p₀) (p₁ := p₁) i₁.succ
      rw [← hidx1] at ha hHa
      rw [← hidx2] at hb hHb
      rw [pieceChain_natAdd, orbit_angleLoop_of_heq hHa ha, orbit_angleLoop_of_heq hHb hb]
      exact homology_transfer hHa hHb ha hb _ (u₁.homology i₁) D₀ D₁ hD₀ hD₁

end ConcatBuilding
end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTraj
end
