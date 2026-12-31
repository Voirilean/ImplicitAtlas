import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatLine

/-!
# Auxiliary lemmas for concatenating smooth buildings (`ConcatTrajAux`)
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

section OrbitHelpers

variable {m n : ℕ} {e : AN.FloerSimplex.Face m n}
  {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}

theorem hamiltonian_vertex_eq (h : IsFaceOf e τ σ) (v : Fin (m + 1)) :
    τ.hamiltonian (AN.FloerSimplex.vertex v) = σ.hamiltonian (AN.FloerSimplex.vertex (e v)) := by
  rw [h.1 (AN.FloerSimplex.vertex v), AN.FloerSimplex.faceInclusion_vertex]

theorem orbit_type_eq (h : IsFaceOf e τ σ) (v : Fin (m + 1)) :
    τ.Orbit v = σ.Orbit (e v) := by
  unfold AN.FloerHamiltonianSimplex.Orbit
  rw [hamiltonian_vertex_eq h v]

def castOrbit (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) : σ.Orbit (e v) :=
  cast (orbit_type_eq h v) γ

theorem castOrbit_heq (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) :
    HEq (castOrbit h v γ) γ := cast_heq (orbit_type_eq h v) γ

theorem orbit_angleLoop_of_heq {H₁ H₂ : M → AN.FloerTime → ℝ} (hH : H₁ = H₂)
    {a : AN.FloerCappedOrbit symp H₁} {b : AN.FloerCappedOrbit symp H₂}
    (hab : HEq a b) : a.angleLoop = b.angleLoop := by
  subst hH; cases eq_of_heq hab; rfl

theorem floerEnergyDensity_push (h : IsFaceOf e τ σ) (ℓ : ℝ → AN.FloerSimplex m)
    (u : ℝ × ℝ → M) (t s : ℝ) :
    AN.floerEnergyDensity σ (fun r => AN.FloerSimplex.faceInclusion e (ℓ r)) u t s =
      AN.floerEnergyDensity τ ℓ u t s := by
  unfold AN.floerEnergyDensity; rw [← h.1 (ℓ s), ← h.2 (ℓ s)]

theorem floerJ_push (h : IsFaceOf e τ σ) (sx : AN.FloerSimplex m) (t : AN.FloerTime) (x : M) :
    floerJ σ (AN.FloerSimplex.faceInclusion e sx) t x = floerJ τ sx t x := by
  unfold floerJ; rw [← h.1 sx, ← h.2 sx]

end OrbitHelpers

section ConcatBuildingAux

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

def concatMap {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) :
    Fin (k₀ + k₁) → (concatTree T₀ T₁).Branch → AN.RiemannSphere → M :=
  Fin.addCases
    (fun i => Fin.addCases (fun c x => u₀.map i c x) (fun _ _ => u₀.map i (T₀.main i) default))
    (fun i => Fin.addCases (fun _ _ => u₁.map i (T₁.main i) default) (fun c x => u₁.map i c x))

@[simp] theorem concatMap_castAdd_embA {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁)
    (i : Fin k₀) (c : T₀.Branch) (x : AN.RiemannSphere) :
    concatMap u₀ u₁ (Fin.castAdd k₁ i) (embA T₀ T₁ c) x = u₀.map i c x := by
  simp only [concatMap, embA, Fin.addCases_left]

@[simp] theorem concatMap_natAdd_embB {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁)
    (i : Fin k₁) (c : T₁.Branch) (x : AN.RiemannSphere) :
    concatMap u₀ u₁ (Fin.natAdd k₀ i) (embB T₀ T₁ c) x = u₁.map i c x := by
  simp only [concatMap, embB, Fin.addCases_right]

def concatOrbit {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁)
    (j : Fin (k₀ + k₁ + 1)) :
    σ.Orbit ((concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).vertex j) :=
  if h : j.val ≤ k₀ then
    cast (congrArg σ.Orbit (by simp [concatLine, concatVertex, h]))
      (castOrbit h₀ (p₀.vertex ⟨j.val, by omega⟩) (u₀.orbit ⟨j.val, by omega⟩))
  else
    cast (congrArg σ.Orbit (by simp [concatLine, concatVertex, h]))
      (castOrbit h₁ (p₁.vertex ⟨j.val - k₀, by omega⟩) (u₁.orbit ⟨j.val - k₀, by omega⟩))

theorem concatOrbit_A {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) (j : Fin (k₀ + 1)) :
    HEq (concatOrbit h₀ h₁ he₀ he₁ hmid u₀ u₁ (Fin.castLE (by omega) j)) (u₀.orbit j) := by
  unfold concatOrbit
  have hle : (Fin.castLE (by omega) j : Fin (k₀ + k₁ + 1)).val ≤ k₀ := by simp; omega
  rw [dif_pos hle]
  refine (cast_heq _ _).trans ((castOrbit_heq h₀ _ _).trans ?_)
  have hidx : (⟨(Fin.castLE (by omega) j : Fin (k₀ + k₁ + 1)).val, by omega⟩ : Fin (k₀ + 1)) = j :=
    Fin.ext rfl
  rw [hidx]

theorem concatOrbit_B (hr : HEq r₀ r₁)
    {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) (j : Fin (k₁ + 1)) :
    HEq (concatOrbit h₀ h₁ he₀ he₁ hmid u₀ u₁ ⟨k₀ + j.val, by have := j.isLt; omega⟩)
      (u₁.orbit j) := by
  unfold concatOrbit
  by_cases h0 : j.val = 0
  · have hle : (⟨k₀ + j.val, by have := j.isLt; omega⟩ : Fin (k₀ + k₁ + 1)).val ≤ k₀ := by simp [h0]
    rw [dif_pos hle]
    refine (cast_heq _ _).trans ((castOrbit_heq h₀ _ _).trans ?_)
    have hidx : (⟨k₀ + j.val, by omega⟩ : Fin (k₀ + 1)) = Fin.last k₀ := by ext; simp [h0]
    have hj0 : j = 0 := Fin.ext h0
    rw [hidx, hj0]
    have ha : HEq (u₀.orbit (Fin.last k₀)) r₀ :=
      (cast_heq (congrArg τ₀.Orbit p₀.last) (u₀.orbit (Fin.last k₀))).symm.trans
        (heq_of_eq u₀.orbit_last)
    have hb : HEq r₁ (u₁.orbit 0) :=
      (heq_of_eq u₁.orbit_first.symm).trans
        (cast_heq (congrArg τ₁.Orbit p₁.first) (u₁.orbit 0))
    exact ha.trans (hr.trans hb)
  · have hgt : ¬ (⟨k₀ + j.val, by have := j.isLt; omega⟩ : Fin (k₀ + k₁ + 1)).val ≤ k₀ := by
      simp; omega
    rw [dif_neg hgt]
    refine (cast_heq _ _).trans ((castOrbit_heq h₁ _ _).trans ?_)
    have hidx : (⟨k₀ + j.val - k₀, by omega⟩ : Fin (k₁ + 1)) = j := by ext; simp
    rw [hidx]

theorem concatHam_A (h₀ : IsFaceOf e₀ τ₀ σ)
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁} (j : Fin (k₀ + 1)) :
    σ.hamiltonian (AN.FloerSimplex.vertex
      ((concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).vertex (Fin.castLE (by omega) j))) =
    τ₀.hamiltonian (AN.FloerSimplex.vertex (p₀.vertex j)) := by
  have hle : (Fin.castLE (by omega) j : Fin (k₀ + k₁ + 1)).val ≤ k₀ := by simp; omega
  have hv : (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).vertex (Fin.castLE (by omega) j) =
      e₀ (p₀.vertex j) := by
    simp only [concatLine, concatVertex, dif_pos hle]
    congr 2
  rw [hv, ← hamiltonian_vertex_eq h₀]

theorem concatHam_B (h₁ : IsFaceOf e₁ τ₁ σ)
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁} (j : Fin (k₁ + 1)) :
    σ.hamiltonian (AN.FloerSimplex.vertex
      ((concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).vertex ⟨k₀ + j.val, by have := j.isLt; omega⟩)) =
    τ₁.hamiltonian (AN.FloerSimplex.vertex (p₁.vertex j)) := by
  have hv : (concatLine e₀ e₁ he₀ he₁ hmid p₀ p₁).vertex ⟨k₀ + j.val, by have := j.isLt; omega⟩ =
      e₁ (p₁.vertex j) := by
    simp only [concatLine, concatVertex]
    by_cases h0 : j.val = 0
    · rw [dif_pos (by omega)]
      have hidx : (⟨k₀ + j.val, by omega⟩ : Fin (k₀ + 1)) = Fin.last k₀ := by ext; simp [h0]
      have hj0 : j = 0 := Fin.ext h0
      rw [hidx, hj0, p₀.last, p₁.first, hmid]
    · rw [dif_neg (by omega)]
      congr 2; ext; simp
  rw [hv, ← hamiltonian_vertex_eq h₁]

theorem mainCylinderMap_castAdd {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) (i : Fin k₀) :
    (concatTree T₀ T₁).mainCylinderMap (concatMap u₀ u₁) (Fin.castAdd k₁ i) =
      T₀.mainCylinderMap u₀.map i := by
  funext z; unfold AN.FloerCylinderTree.mainCylinderMap
  have h1 : (concatTree T₀ T₁).cylinder (Fin.castAdd k₁ i)
      ((concatTree T₀ T₁).main (Fin.castAdd k₁ i)) ((T₀.mainEquiv i).symm z).1 = z := by
    simp only [concatTree, concatMain_castAdd, concatCylinder_castAdd_embA]
    exact (T₀.mainEquiv i).apply_symm_apply z
  have hmem : ((T₀.mainEquiv i).symm z).1 ≠ (concatTree T₀ T₁).negEnd (Fin.castAdd k₁ i) ∧
      ((T₀.mainEquiv i).symm z).1 ≠ (concatTree T₀ T₁).posEnd (Fin.castAdd k₁ i) := by
    simpa [concatTree] using ((T₀.mainEquiv i).symm z).2
  have h2 : (((concatTree T₀ T₁).mainEquiv (Fin.castAdd k₁ i)).symm z).1 =
      ((T₀.mainEquiv i).symm z).1 :=
    congrArg Subtype.val (((concatTree T₀ T₁).cylinder_main_bijective (Fin.castAdd k₁ i)).1
      (((concatTree T₀ T₁).mainEquiv (Fin.castAdd k₁ i)).apply_symm_apply z |>.trans h1.symm)
      (a₂ := ⟨((T₀.mainEquiv i).symm z).1, hmem⟩))
  rw [h2]; simp only [concatTree, concatMain_castAdd, concatMap_castAdd_embA]

theorem mainCylinderMap_natAdd {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) (i : Fin k₁) :
    (concatTree T₀ T₁).mainCylinderMap (concatMap u₀ u₁) (Fin.natAdd k₀ i) =
      T₁.mainCylinderMap u₁.map i := by
  funext z; unfold AN.FloerCylinderTree.mainCylinderMap
  have h1 : (concatTree T₀ T₁).cylinder (Fin.natAdd k₀ i)
      ((concatTree T₀ T₁).main (Fin.natAdd k₀ i)) ((T₁.mainEquiv i).symm z).1 = z := by
    simp only [concatTree, concatMain_natAdd, concatCylinder_natAdd_embB]
    exact (T₁.mainEquiv i).apply_symm_apply z
  have hmem : ((T₁.mainEquiv i).symm z).1 ≠ (concatTree T₀ T₁).negEnd (Fin.natAdd k₀ i) ∧
      ((T₁.mainEquiv i).symm z).1 ≠ (concatTree T₀ T₁).posEnd (Fin.natAdd k₀ i) := by
    simpa [concatTree] using ((T₁.mainEquiv i).symm z).2
  have h2 : (((concatTree T₀ T₁).mainEquiv (Fin.natAdd k₀ i)).symm z).1 =
      ((T₁.mainEquiv i).symm z).1 :=
    congrArg Subtype.val (((concatTree T₀ T₁).cylinder_main_bijective (Fin.natAdd k₀ i)).1
      (((concatTree T₀ T₁).mainEquiv (Fin.natAdd k₀ i)).apply_symm_apply z |>.trans h1.symm)
      (a₂ := ⟨((T₁.mainEquiv i).symm z).1, hmem⟩))
  rw [h2]; simp only [concatTree, concatMain_natAdd, concatMap_natAdd_embB]

theorem pieceChain_castAdd {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) (γ₀ γ₁ : AN.AngleCircle → M) (i : Fin k₀) :
    (concatTree T₀ T₁).pieceChain (concatMap u₀ u₁) γ₀ γ₁ (Fin.castAdd k₁ i) =
      T₀.pieceChain u₀.map γ₀ γ₁ i := by
  unfold AN.FloerCylinderTree.pieceChain; rw [mainCylinderMap_castAdd]; congr 1; symm
  refine Finset.sum_bij (fun c _ => embA T₀ T₁ c)
    (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
                    exact ⟨by simp [concatTree, hc.1],
                      fun h => hc.2 (embA_injective T₀ T₁ (by simpa [concatTree] using h))⟩)
    (fun _ _ _ _ h => embA_injective T₀ T₁ h) (fun c hc => ?_)
    (fun c _ => by congr 1; funext x; simp [concatMap_castAdd_embA])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
  · refine ⟨c₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Fin.castAdd_injective k₀ k₁ (by simpa [concatTree] using hc.1),
      fun h => hc.2 (by simp [concatTree, h])⟩, rfl⟩
  · exact absurd (by simpa [concatTree] using hc.1.symm) (castAdd_ne_natAdd _ _)

theorem pieceChain_natAdd {T₀ : AN.FloerCylinderTree k₀} {T₁ : AN.FloerCylinderTree k₁}
    {p₀ : AN.FloerMorsePath m₀ k₀} {p₁ : AN.FloerMorsePath m₁ k₁}
    (u₀ : AN.FloerSmoothBuilding τ₀ T₀ p₀ γm₀ r₀)
    (u₁ : AN.FloerSmoothBuilding τ₁ T₁ p₁ r₁ γp₁) (γ₀ γ₁ : AN.AngleCircle → M) (i : Fin k₁) :
    (concatTree T₀ T₁).pieceChain (concatMap u₀ u₁) γ₀ γ₁ (Fin.natAdd k₀ i) =
      T₁.pieceChain u₁.map γ₀ γ₁ i := by
  unfold AN.FloerCylinderTree.pieceChain; rw [mainCylinderMap_natAdd]; congr 1; symm
  refine Finset.sum_bij (fun c _ => embB T₀ T₁ c)
    (fun c hc => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
                    exact ⟨by simp [concatTree, hc.1],
                      fun h => hc.2 (embB_injective T₀ T₁ (by simpa [concatTree] using h))⟩)
    (fun _ _ _ _ h => embB_injective T₀ T₁ h) (fun c hc => ?_)
    (fun c _ => by congr 1; funext x; simp [concatMap_natAdd_embB])
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  rcases emb_covers T₀ T₁ c with ⟨c₀, rfl⟩ | ⟨c₁, rfl⟩
  · exact absurd (by simpa [concatTree] using hc.1) (castAdd_ne_natAdd _ _)
  · refine ⟨c₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      natAdd_inj (by simpa [concatTree] using hc.1),
      fun h => hc.2 (by simp [concatTree, h])⟩, rfl⟩

theorem homology_transfer {H₁ H₂ H₃ H₄ : M → AN.FloerTime → ℝ}
    (hH0 : H₁ = H₃) (hH1 : H₂ = H₄)
    {o₀ : AN.FloerCappedOrbit symp H₁} {o₁ : AN.FloerCappedOrbit symp H₂}
    {o₀' : AN.FloerCappedOrbit symp H₃} {o₁' : AN.FloerCappedOrbit symp H₄}
    (h0 : HEq o₀ o₀') (h1 : HEq o₁ o₁') (ch : AN.FloerCap.Chains M)
    (hmem : ∀ (D₀' : AN.FloerCap o₀'.loop) (D₁' : AN.FloerCap o₁'.loop),
      D₀'.toClass = o₀'.cap → D₁'.toClass = o₁'.cap →
      D₁'.chain - D₀'.chain - ch ∈ AN.FloerCap.boundaries M)
    (D₀ : AN.FloerCap o₀.loop) (D₁ : AN.FloerCap o₁.loop)
    (hD₀ : D₀.toClass = o₀.cap) (hD₁ : D₁.toClass = o₁.cap) :
    D₁.chain - D₀.chain - ch ∈ AN.FloerCap.boundaries M := by
  subst hH0; subst hH1; cases eq_of_heq h0; cases eq_of_heq h1; exact hmem D₀ D₁ hD₀ hD₁

end ConcatBuildingAux
end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajProduct.ConcatTraj
end
