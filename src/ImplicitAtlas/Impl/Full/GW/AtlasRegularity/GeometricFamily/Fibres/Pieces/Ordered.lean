import ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage.EllipticBootstrapCore
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces.Words

noncomputable section
open scoped Manifold ContDiff ENNReal
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamilyFibresSpaces ImplicitAtlas.Full.GW.AtlasFamilyFibresPieces
open Set Topology Filter MeasureTheory AN EL DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000


open ImplicitAtlas.Impl.Full.XP.Completion.FredholmAnalysis.HoferLocal.PathIndependence.UnitaryLoop.UnitaryReplacement.SameStage (weakJet_deriv_step)
variable {ι : Type} [Fintype ι] {U : Set PlaneCoord} {k : ℕ}
    {f : Raw ι} {J : Jets ι}

def canonicalWord (ab : ℕ × ℕ) : List (Fin 2) :=
  List.replicate ab.1 0 ++ List.replicate ab.2 1

def degree : List (Fin 2) → ℕ × ℕ
  | [] => (0, 0)
  | d :: w => if d = 0 then ((degree w).1+1, (degree w).2)
                else ((degree w).1, (degree w).2+1)

lemma degree_length (w : List (Fin 2)) : (degree w).1 + (degree w).2 = w.length := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    simp only [degree, List.length_cons]
    split <;> simp only <;> omega

lemma degree_mem {w : List (Fin 2)} (hw : w.length ≤ k) :
    degree w ∈ chartMultiIndices k := by
  have := degree_length w
  simp only [chartMultiIndices, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

lemma component {w : List (Fin 2)} {F : Raw ι} (h : chartWeakCovWord U 0 w f F) (i : ι) :
    chartWeakDerivWord U (w.map planeDir) (fun x => f x i) (fun x => F x i) := by
  induction w generalizing F with
  | nil =>
    change f =ᵐ[volume.restrict U] F at h
    exact h.fun_comp (fun v => v i)
  | cons d w ih =>
    obtain ⟨a, ha, hd⟩ := h
    exact ⟨fun x => a x i, ih ha, derive_iff.mp hd i⟩

lemma canonicalJet (hJ : HasCovJet U 0 k f J) (i : ι)
    (h2 : ∀ w : List (Fin 2), w.length ≤ k →
      Memℒp (fun x => J w x i) 2 (volume.restrict U)) :
    HasChartWeakJet U k 2 (fun x => f x i) (fun ab x => J (canonicalWord ab) x i) := by
  intro ab hab
  have hw : (canonicalWord ab).length ≤ k := by
    simpa [canonicalWord] using (Finset.mem_filter.mp hab).2
  refine ⟨?_, h2 _ hw⟩
  simpa [chartWeakDerivMulti, chartDirectionWord, canonicalWord] using component (hJ _ hw) i

lemma orderedJet (ho : IsOpen U) {G : ι → ℕ × ℕ → PlaneCoord → ℝ}
    (hG : ∀ i, HasChartWeakJet U k 2 (fun x => f x i) (G i)) :
    HasCovJet U 0 k f (fun w x i => G i (degree w) x) := by
  intro w hw
  induction w with
  | nil =>
    have hh : ∀ᵐ x ∂volume.restrict U, ∀ i, f x i = G i (degree []) x :=
      ae_all_iff.mpr fun i => (hG i _ (degree_mem hw)).1
    exact hh.mono fun _ hx => funext hx
  | cons d w ih =>
    have hw' : w.length < k := hw
    refine ⟨fun x i => G i (degree w) x, ih hw'.le, derive_iff.mpr ?_⟩
    intro i
    cases k with
    | zero => omega
    | succ m =>
      have hstep := weakJet_deriv_step ho (hG i) (degree w).1 (degree w).2
        (by rw [degree_length]; omega)
      fin_cases d
      · exact hstep.1
      · exact hstep.2

lemma ordered_iff (ho : IsOpen U) :
    (∃ J, HasCovJet U 0 k f J ∧ ∀ w : List (Fin 2), w.length ≤ k → ∀ i,
        Memℒp (fun x => J w x i) 2 (volume.restrict U)) ↔
      ∀ i, IsChartSobolev U k 2 (fun x => f x i) := by
  constructor
  · rintro ⟨J,hJ,h2⟩ i
    exact ⟨_,canonicalJet hJ i (fun w hw => h2 w hw i)⟩
  · intro h
    unfold IsChartSobolev at h
    choose G hG using h
    exact ⟨_, orderedJet ho hG, fun _ hw i => (hG i _ (degree_mem hw)).2⟩
end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fibres.Pieces
