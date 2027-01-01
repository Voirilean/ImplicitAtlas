import ImplicitAtlas.Specs.Full.HF.OrdinaryFloerGeometry
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Gromov
import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism

/-!
# Simplex face maps on Floer trajectory moduli spaces (Pardon Def. 10.2.3(iv))

Given an endpoint-preserving ordered face `e : AN.FloerSimplex.Face m n` with `IsFaceOf e τ σ`,
unconditionally constructs the pushforward `face : FloerModuli τ γm' γp' → FloerModuli σ γm γp`,
proves it realizes `FloerTrajectory.Match`, preserves `IsStable`, and is injective.
Conditionally on `hCT : HF08CompactTrajectoryGeometry M` and genus-0 pointed-universal-curve
topology uniqueness `hUniq`, proves continuity and closedness (`faceMapStatement_proved`).
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open Filter ImplicitAtlas.Full ImplicitAtlas.Full.HF

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.FaceMap

section SimplexFace

variable {m n : ℕ}

/-- The first index `r : Fin (m + 1)` with `n ≤ j + e r`, existing whenever `e (Fin.last m) = Fin.last n`. -/
def firstFaceIndex (e : AN.FloerSimplex.Face m n) (hel : e (Fin.last m) = Fin.last n)
    (j : Fin n) : Fin (m + 1) :=
  (Finset.univ.filter fun r : Fin (m + 1) => n ≤ j.val + (e r).val).min'
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hel]; simp⟩⟩

theorem firstFaceIndex_spec (e : AN.FloerSimplex.Face m n) (hel : e (Fin.last m) = Fin.last n)
    (j : Fin n) : n ≤ j.val + (e (firstFaceIndex e hel j)).val := by
  have hmem := Finset.min'_mem (Finset.univ.filter fun r : Fin (m + 1) => n ≤ j.val + (e r).val)
    ⟨Fin.last m, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hel]; simp⟩⟩
  exact (Finset.mem_filter.mp hmem).2

theorem firstFaceIndex_le (e : AN.FloerSimplex.Face m n) (hel : e (Fin.last m) = Fin.last n)
    (j : Fin n) {r : Fin (m + 1)} (hr : n ≤ j.val + (e r).val) :
    firstFaceIndex e hel j ≤ r :=
  Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)

/-- Each coordinate of `AN.FloerSimplex.faceInclusion e x` equals `tail x (firstFaceIndex e hel j)`,
so it is either constant `1` or a single coordinate projection of `x`. -/
theorem faceInclusion_apply_eq_tail (e : AN.FloerSimplex.Face m n)
    (hel : e (Fin.last m) = Fin.last n) (x : AN.FloerSimplex m) (j : Fin n) :
    (AN.FloerSimplex.faceInclusion e x).val j = AN.FloerSimplex.tail x (firstFaceIndex e hel j) := by
  change (AN.FloerSimplex.faceMap e x).val j = _
  simp only [AN.FloerSimplex.faceMap]
  apply le_antisymm
  · apply Finset.sup'_le
    intro r _
    dsimp only
    split_ifs with h
    · exact AN.FloerSimplex.tail_anti x (firstFaceIndex_le e hel j h)
    · exact (AN.FloerSimplex.tail_bounds x _).1
  · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (firstFaceIndex e hel j)))
    dsimp only
    rw [if_pos (firstFaceIndex_spec e hel j)]

theorem continuous_faceInclusion (e : AN.FloerSimplex.Face m n)
    (hel : e (Fin.last m) = Fin.last n) : Continuous (AN.FloerSimplex.faceInclusion e) := by
  refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
  change Continuous (fun x : AN.FloerSimplex m => (AN.FloerSimplex.faceInclusion e x).val j)
  have heq : (fun x : AN.FloerSimplex m => (AN.FloerSimplex.faceInclusion e x).val j) =
      fun x => AN.FloerSimplex.tail x (firstFaceIndex e hel j) :=
    funext fun x => faceInclusion_apply_eq_tail e hel x j
  rw [heq]
  unfold AN.FloerSimplex.tail
  split_ifs with h0
  · exact continuous_const
  · exact (continuous_apply _).comp continuous_subtype_val

/-- Pushforward of a broken Morse flow line along an endpoint-preserving simplex face. -/
def pushLine (e : AN.FloerSimplex.Face m n) (he0 : e 0 = 0)
    (hel : e (Fin.last m) = Fin.last n) {k : ℕ} (p : AN.FloerMorsePath m k) :
    AN.FloerMorsePath n k where
  positive := p.positive
  vertex j := e (p.vertex j)
  first := by dsimp only; rw [p.first, he0]
  last := by dsimp only; rw [p.last, hel]
  ordered := e.monotone.comp p.ordered
  line i s := AN.FloerSimplex.faceInclusion e (p.line i s)
  smooth i := by
    rw [contDiff_pi]
    intro j
    have heq : (fun s => (AN.FloerSimplex.faceInclusion e (p.line i s)).val j) =
        fun s => AN.FloerSimplex.tail (p.line i s) (firstFaceIndex e hel j) :=
      funext fun s => faceInclusion_apply_eq_tail e hel (p.line i s) j
    rw [heq]
    unfold AN.FloerSimplex.tail
    split_ifs with h0
    · exact contDiff_const
    · exact (contDiff_pi.mp (p.smooth i)) _
  flow i s j := by
    dsimp only
    have heq : (fun t => (AN.FloerSimplex.faceInclusion e (p.line i t)).val j) =
        fun t => AN.FloerSimplex.tail (p.line i t) (firstFaceIndex e hel j) :=
      funext fun t => faceInclusion_apply_eq_tail e hel (p.line i t) j
    rw [heq]
    unfold AN.FloerSimplex.tail
    split_ifs with h0
    · have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j = 0 := by
        unfold AN.FloerSimplex.velocity
        rw [faceInclusion_apply_eq_tail e hel (p.line i s) j, AN.FloerSimplex.tail, dif_pos h0,
          mul_one, Real.sin_pi, mul_zero]
      rw [hvel]
      exact hasDerivAt_const s (1 : ℝ)
    · have hvel : AN.FloerSimplex.velocity (AN.FloerSimplex.faceInclusion e (p.line i s)).val j =
          AN.FloerSimplex.velocity (p.line i s).val ⟨m - (firstFaceIndex e hel j).val, by omega⟩ := by
        unfold AN.FloerSimplex.velocity
        rw [faceInclusion_apply_eq_tail e hel (p.line i s) j, AN.FloerSimplex.tail, dif_neg h0]
      rw [hvel]
      exact p.flow i s ⟨m - (firstFaceIndex e hel j).val, by omega⟩
  leftLimit i := by
    have hc := ((continuous_faceInclusion e hel).tendsto _).comp (p.leftLimit i)
    rwa [AN.FloerSimplex.faceInclusion_vertex] at hc
  rightLimit i := by
    have hc := ((continuous_faceInclusion e hel).tendsto _).comp (p.rightLimit i)
    rwa [AN.FloerSimplex.faceInclusion_vertex] at hc

end SimplexFace

section PushTrajectory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {B : Type} [TopologicalSpace B] {I : ModelWithCorners ℝ E B}
  {M : Type} [TopologicalSpace M] [ChartedSpace B M]
  {symp : AN.SymplecticStructure I M} {m n : ℕ}

theorem orbit_type_eq {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) :
    τ.Orbit v = σ.Orbit (e v) := by
  unfold AN.FloerHamiltonianSimplex.Orbit
  have hH : τ.hamiltonian (AN.FloerSimplex.vertex v) =
      σ.hamiltonian (AN.FloerSimplex.vertex (e v)) := by
    rw [h.1 (AN.FloerSimplex.vertex v), AN.FloerSimplex.faceInclusion_vertex]
  rw [hH]

/-- Cast a capped orbit of `τ` at vertex `v` to a capped orbit of `σ` at `e v`. -/
def castOrbit {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) : σ.Orbit (e v) :=
  cast (orbit_type_eq h v) γ

theorem castOrbit_heq {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) :
    HEq (castOrbit h v γ) γ :=
  cast_heq (orbit_type_eq h v) γ

theorem castOrbit_loop {H₁ H₂ : M → AN.FloerTime → ℝ} (hH : H₁ = H₂)
    (γ : AN.FloerCappedOrbit symp H₁) :
    (cast (congrArg (AN.FloerCappedOrbit symp) hH) γ).loop = γ.loop := by
  subst hH; rfl

theorem castOrbit_cap {H₁ H₂ : M → AN.FloerTime → ℝ} (hH : H₁ = H₂)
    (γ : AN.FloerCappedOrbit symp H₁) :
    HEq (cast (congrArg (AN.FloerCappedOrbit symp) hH) γ).cap γ.cap := by
  subst hH; exact HEq.rfl

theorem castOrbit_loop_eq {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) :
    (castOrbit h v γ).loop = γ.loop := by
  have hH : τ.hamiltonian (AN.FloerSimplex.vertex v) =
      σ.hamiltonian (AN.FloerSimplex.vertex (e v)) := by
    rw [h.1 (AN.FloerSimplex.vertex v), AN.FloerSimplex.faceInclusion_vertex]
  exact castOrbit_loop hH γ

theorem castOrbit_angleLoop_eq {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) :
    (castOrbit h v γ).angleLoop = γ.angleLoop := by
  unfold AN.FloerCappedOrbit.angleLoop
  rw [castOrbit_loop_eq]

theorem castOrbit_cap_heq {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (v : Fin (m + 1)) (γ : τ.Orbit v) :
    HEq (castOrbit h v γ).cap γ.cap := by
  have hH : τ.hamiltonian (AN.FloerSimplex.vertex v) =
      σ.hamiltonian (AN.FloerSimplex.vertex (e v)) := by
    rw [h.1 (AN.FloerSimplex.vertex v), AN.FloerSimplex.faceInclusion_vertex]
  exact castOrbit_cap hH γ

theorem cast_floerCap_toClass {γ₁ γ₂ : AN.FloerTime → M} (hγ : γ₁ = γ₂)
    (D : AN.FloerCap γ₁) :
    HEq D.toClass (cast (congrArg AN.FloerCap hγ) D).toClass := by
  subst hγ; exact HEq.rfl

theorem cast_floerCap_chain {γ₁ γ₂ : AN.FloerTime → M} (hγ : γ₁ = γ₂)
    (D : AN.FloerCap γ₁) :
    (cast (congrArg AN.FloerCap hγ) D).chain = D.chain := by
  subst hγ; rfl

theorem floerEnergyDensity_push {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (ℓ : ℝ → AN.FloerSimplex m) (u : ℝ × ℝ → M) (t s : ℝ) :
    AN.floerEnergyDensity σ (fun r => AN.FloerSimplex.faceInclusion e (ℓ r)) u t s =
      AN.floerEnergyDensity τ ℓ u t s := by
  unfold AN.floerEnergyDensity
  rw [← h.1 (ℓ s), ← h.2 (ℓ s)]

theorem floerJ_push {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (sx : AN.FloerSimplex m) (t : AN.FloerTime) (x : M) :
    floerJ σ (AN.FloerSimplex.faceInclusion e sx) t x = floerJ τ sx t x := by
  unfold floerJ
  rw [← h.1 sx, ← h.2 sx]

/-- Pushforward of a `FloerSmoothBuilding` along a face `e` with `IsFaceOf e τ σ`. -/
def pushBuilding {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp)
    {k : ℕ} {T : AN.FloerCylinderTree k} {p : AN.FloerMorsePath m k}
    (u : AN.FloerSmoothBuilding τ T p γm' γp') :
    AN.FloerSmoothBuilding σ T (pushLine e he0 hel p) γm γp where
  orbit j := castOrbit h (p.vertex j) (u.orbit j)
  orbit_first := by
    apply eq_of_heq
    have h1 : HEq (cast (congrArg σ.Orbit (pushLine e he0 hel p).first)
        (castOrbit h (p.vertex 0) (u.orbit 0))) (castOrbit h (p.vertex 0) (u.orbit 0)) :=
      cast_heq _ _
    have h2 : HEq (castOrbit h (p.vertex 0) (u.orbit 0)) (u.orbit 0) :=
      castOrbit_heq h (p.vertex 0) (u.orbit 0)
    have h3 : HEq (u.orbit 0) (cast (congrArg τ.Orbit p.first) (u.orbit 0)) :=
      (cast_heq _ _).symm
    rw [u.orbit_first] at h3
    exact h1.trans (h2.trans (h3.trans hm))
  orbit_last := by
    apply eq_of_heq
    have h1 : HEq (cast (congrArg σ.Orbit (pushLine e he0 hel p).last)
        (castOrbit h (p.vertex (Fin.last k)) (u.orbit (Fin.last k))))
        (castOrbit h (p.vertex (Fin.last k)) (u.orbit (Fin.last k))) :=
      cast_heq _ _
    have h2 : HEq (castOrbit h (p.vertex (Fin.last k)) (u.orbit (Fin.last k)))
        (u.orbit (Fin.last k)) :=
      castOrbit_heq h (p.vertex (Fin.last k)) (u.orbit (Fin.last k))
    have h3 : HEq (u.orbit (Fin.last k)) (cast (congrArg τ.Orbit p.last) (u.orbit (Fin.last k))) :=
      (cast_heq _ _).symm
    rw [u.orbit_last] at h3
    exact h1.trans (h2.trans (h3.trans hp))
  map := u.map
  map_smooth := u.map_smooth
  map_node := u.map_node
  asymptotic_neg i := by
    rw [castOrbit_angleLoop_eq h]
    exact u.asymptotic_neg i
  asymptotic_pos i := by
    rw [castOrbit_angleLoop_eq h]
    exact u.asymptotic_pos i
  finite_energy i := by
    have hfe : AN.floerEnergy σ ((pushLine e he0 hel p).line i)
        (fun q : ℝ × ℝ => T.mainCylinderMap u.map i ((q.1 : AN.AngleCircle), q.2)) =
        AN.floerEnergy τ (p.line i)
        (fun q : ℝ × ℝ => T.mainCylinderMap u.map i ((q.1 : AN.AngleCircle), q.2)) := by
      unfold AN.floerEnergy
      congr 1
      funext q
      change ENNReal.ofReal (AN.floerEnergyDensity σ
        (fun r => AN.FloerSimplex.faceInclusion e (p.line i r)) _ q.1 q.2) = _
      rw [floerEnergyDensity_push h]
    rw [hfe]
    exact u.finite_energy i
  homology i D₀ D₁ hD₀ hD₁ := by
    have hloop0 : (castOrbit h (p.vertex i.castSucc) (u.orbit i.castSucc)).loop =
        (u.orbit i.castSucc).loop := castOrbit_loop_eq h _ _
    have hloop1 : (castOrbit h (p.vertex i.succ) (u.orbit i.succ)).loop =
        (u.orbit i.succ).loop := castOrbit_loop_eq h _ _
    let D₀' : AN.FloerCap (u.orbit i.castSucc).loop := cast (congrArg AN.FloerCap hloop0) D₀
    let D₁' : AN.FloerCap (u.orbit i.succ).loop := cast (congrArg AN.FloerCap hloop1) D₁
    have h0' : D₀'.toClass = (u.orbit i.castSucc).cap := by
      apply eq_of_heq
      have h1 := (cast_floerCap_toClass hloop0 D₀).symm
      have h2 : HEq D₀.toClass (castOrbit h (p.vertex i.castSucc) (u.orbit i.castSucc)).cap := by
        rw [hD₀]
      exact h1.trans (h2.trans (castOrbit_cap_heq h _ _))
    have h1' : D₁'.toClass = (u.orbit i.succ).cap := by
      apply eq_of_heq
      have h1 := (cast_floerCap_toClass hloop1 D₁).symm
      have h2 : HEq D₁.toClass (castOrbit h (p.vertex i.succ) (u.orbit i.succ)).cap := by
        rw [hD₁]
      exact h1.trans (h2.trans (castOrbit_cap_heq h _ _))
    have hhom := u.homology i D₀' D₁' h0' h1'
    rw [cast_floerCap_chain hloop0 D₀, cast_floerCap_chain hloop1 D₁] at hhom
    rw [castOrbit_angleLoop_eq h, castOrbit_angleLoop_eq h]
    exact hhom

/-- Pushforward of a solved `FloerTrajectory` along an endpoint-preserving face. -/
def pushTraj {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp)
    {k : ℕ} (a : FloerTrajectory τ γm' γp' k) :
    FloerTrajectory σ γm γp k where
  tree := a.tree
  line := pushLine e he0 hel a.line
  building := pushBuilding h he0 hel hm hp a.building
  equation := by
    intro i c hc x hx v
    change floerJ σ (AN.FloerSimplex.faceInclusion e (a.line.line i (a.tree.cylinder i c x).2)) _ _ _ = _
    rw [floerJ_push h]
    exact a.equation i c hc x hx v

/-- Canonical `FloerTrajectory.Match` between `a` and `pushTraj a`. -/
def pushTraj_match {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp)
    {k : ℕ} (a : FloerTrajectory τ γm' γp' k) :
    FloerTrajectory.Match (fun x y => y = AN.FloerSimplex.faceInclusion e x)
      (fun v w => w = e v) (fun x y => HEq x.2 y.2) a (pushTraj h he0 hel hm hp a) where
  branch := Equiv.refl _
  mob _ := Equiv.refl _
  shift _ := 0
  piece_eq _ := rfl
  main_eq _ := rfl
  mob_holomorphic _ := mdifferentiable_id
  mob_symm_holomorphic _ := mdifferentiable_id
  negEnd_eq _ := rfl
  posEnd_eq _ := rfl
  glue _ _ hrel := hrel
  glue_symm _ _ hrel := hrel
  cylinder_eq _ _ _ _ _ := by simp [pushTraj]
  line_rel _ _ := by simp [pushTraj, pushLine]
  vertex_rel _ := rfl
  map_eq _ _ _ _ _ := rfl
  orbit_rel j := (castOrbit_heq h (a.line.vertex j) (a.building.orbit j)).symm

/-- Pushing forward an isomorphism of `τ`-trajectories yields an isomorphism of `σ`-trajectories. -/
def pushIso {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp)
    {k : ℕ} {a b : FloerTrajectory τ γm' γp' k} (iso : FloerTrajectory.Iso a b) :
    FloerTrajectory.Iso (pushTraj h he0 hel hm hp a) (pushTraj h he0 hel hm hp b) where
  branch := iso.branch
  mob := iso.mob
  shift := iso.shift
  piece_eq := iso.piece_eq
  main_eq := iso.main_eq
  mob_holomorphic := iso.mob_holomorphic
  mob_symm_holomorphic := iso.mob_symm_holomorphic
  negEnd_eq := iso.negEnd_eq
  posEnd_eq := iso.posEnd_eq
  glue := iso.glue
  glue_symm := iso.glue_symm
  cylinder_eq := iso.cylinder_eq
  line_rel i s := congrArg (AN.FloerSimplex.faceInclusion e) (iso.line_rel i s)
  vertex_rel j := congrArg e (iso.vertex_rel j)
  map_eq := iso.map_eq
  orbit_rel j :=
    (castOrbit_heq h _ _).trans ((iso.orbit_rel j).trans (castOrbit_heq h _ _).symm)

/-- Pulling back an isomorphism of pushed-forward trajectories recovers an isomorphism of the
original `τ`-trajectories (using injectivity of `e` and `faceInclusion e`). -/
def pullIso {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp)
    {k : ℕ} {a b : FloerTrajectory τ γm' γp' k}
    (iso : FloerTrajectory.Iso (pushTraj h he0 hel hm hp a) (pushTraj h he0 hel hm hp b)) :
    FloerTrajectory.Iso a b where
  branch := iso.branch
  mob := iso.mob
  shift := iso.shift
  piece_eq := iso.piece_eq
  main_eq := iso.main_eq
  mob_holomorphic := iso.mob_holomorphic
  mob_symm_holomorphic := iso.mob_symm_holomorphic
  negEnd_eq := iso.negEnd_eq
  posEnd_eq := iso.posEnd_eq
  glue := iso.glue
  glue_symm := iso.glue_symm
  cylinder_eq := iso.cylinder_eq
  line_rel i s := (AN.FloerSimplex.faceInclusion e).injective (iso.line_rel i s)
  vertex_rel j := e.injective (iso.vertex_rel j)
  map_eq := iso.map_eq
  orbit_rel j :=
    (castOrbit_heq h _ _).symm.trans ((iso.orbit_rel j).trans (castOrbit_heq h _ _))

theorem pullIso_injective {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp)
    {k : ℕ} {a b : FloerTrajectory τ γm' γp' k} :
    Function.Injective (pullIso h he0 hel hm hp (a := a) (b := b)) := by
  intro i₁ i₂ heq
  cases i₁
  cases i₂
  simp only [pullIso, FloerTrajectory.Match.mk.injEq] at heq ⊢
  exact heq

theorem pushTraj_isStable {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp)
    {k : ℕ} {a : FloerTrajectory τ γm' γp' k} (ha : a.IsStable) :
    (pushTraj h he0 hel hm hp a).IsStable := by
  haveI : Finite (FloerTrajectory.Aut a) := ha
  exact Finite.of_injective (pullIso h he0 hel hm hp) (pullIso_injective h he0 hel hm hp)

/-- The face map on stable Floer trajectory moduli spaces. -/
def faceModuliMap {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp) :
    FloerModuli τ γm' γp' → FloerModuli σ γm γp :=
  Quot.lift
    (fun a => StableTrajectory.mk (pushTraj h he0 hel hm hp a.1.2)
      (pushTraj_isStable h he0 hel hm hp a.2))
    (by
      rintro ⟨⟨k, a⟩, ha⟩ ⟨⟨l, b⟩, hb⟩ ⟨hkl, ⟨iso⟩⟩
      dsimp only at hkl
      subst hkl
      exact Quot.sound ⟨rfl, ⟨pushIso h he0 hel hm hp iso⟩⟩)

theorem faceModuliMap_injective {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex symp m} {σ : AN.FloerHamiltonianSimplex symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp) :
    Function.Injective (faceModuliMap h he0 hel hm hp) := by
  intro x y hxy
  obtain ⟨⟨⟨k, a⟩, ha⟩, rfl⟩ := Quot.exists_rep x
  obtain ⟨⟨⟨l, b⟩, hb⟩, rfl⟩ := Quot.exists_rep y
  have hrel := Quot.eqvGen_exact hxy
  have hgen : ∀ u v : StableTrajectory σ γm γp,
      Relation.EqvGen (fun u v : StableTrajectory σ γm γp => TrajectoryIso σ γm γp u.1 v.1) u v →
      TrajectoryIso σ γm γp u.1 v.1 := by
    intro u v hgen
    have heqv := trajectoryIsoEquivalence σ γm γp
    induction hgen with
    | rel u v huv => exact huv
    | refl u => exact heqv.refl u.1
    | symm u v _ ih => exact heqv.symm ih
    | trans u v w _ _ ih₁ ih₂ => exact heqv.trans ih₁ ih₂
  obtain ⟨hkl, ⟨iso⟩⟩ := hgen _ _ hrel
  dsimp only at hkl
  subst hkl
  exact Quot.sound ⟨rfl, ⟨pullIso h he0 hel hm hp iso⟩⟩

end PushTrajectory

section Continuity

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}
  {m n : ℕ}

private theorem compactSpace_floerSimplex (d : ℕ) : CompactSpace (AN.FloerSimplex d) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hbox : IsCompact (Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsub : AN.floerSimplex d ⊆ Set.pi Set.univ (fun _ : Fin d => Set.Icc (0 : ℝ) 1) := by
    intro x hx i _
    exact hx.2 i
  have hclosed : IsClosed (AN.floerSimplex d) := by
    have heq : AN.floerSimplex d =
        (⋂ p : {p : Fin d × Fin d // p.1 ≤ p.2}, {x : Fin d → ℝ | x p.1.1 ≤ x p.1.2}) ∩
        (⋂ i : Fin d, {x : Fin d → ℝ | 0 ≤ x i} ∩ {x : Fin d → ℝ | x i ≤ 1}) := by
      ext x
      simp only [AN.floerSimplex, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
        Subtype.forall, Prod.forall, Monotone]
    rw [heq]
    refine IsClosed.inter (isClosed_iInter fun p => ?_) (isClosed_iInter fun i => ?_)
    · exact isClosed_le (continuous_apply p.1.1) (continuous_apply p.1.2)
    · exact (isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_le (continuous_apply i) continuous_const)
  exact hbox.of_isClosed_subset hclosed hsub

omit [FiniteDimensional ℝ E] in
private theorem compactSpace_graphSpace (M : GW.ClosedSymplectic E X) (d : ℕ) :
    CompactSpace (GraphSpace X d) := by
  let eA : AN.AngleCircle ≃ₜ Circle := AddCircle.homeomorphCircle (by positivity : (2 * Real.pi) ≠ 0)
  have hCA : CompactSpace AN.AngleCircle := eA.symm.compactSpace
  have hCS : CompactSpace (AN.FloerSimplex d) := compactSpace_floerSimplex d
  exact @instCompactSpaceProd X (AN.AngleCircle × AN.FloerSimplex d) _ _ M.compact
    (@instCompactSpaceProd AN.AngleCircle (AN.FloerSimplex d) _ _ hCA hCS)

private theorem metricSpace_t2 {Y : Type*} (m : MetricSpace Y) :
    @T2Space Y m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  letI := m
  infer_instance

private theorem image_closure_eq_closure_image_of_compact {Y Z : Type*}
    [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace Z] [T2Space Z]
    (f : Y → Z) (hf : Continuous f) (S : Set Y) :
    f '' closure S = closure (f '' S) := by
  apply Set.Subset.antisymm
  · exact image_closure_subset_closure_image hf
  · refine closure_minimal (Set.image_mono subset_closure) ?_
    exact (isClosed_closure.isCompact.image hf).isClosed

omit [FiniteDimensional ℝ E] in
/-- Continuity of `faceModuliMap` between any universal-topology `GraphMetric`s whose
`PointedClasses 0 (2 + r)` topologies agree. -/
theorem faceModuliMap_continuous {e : AN.FloerSimplex.Face m n}
    {τ : AN.FloerHamiltonianSimplex M.symp m} {σ : AN.FloerHamiltonianSimplex M.symp n}
    (h : IsFaceOf e τ σ) (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    {γm' : τ.Orbit 0} {γp' : τ.Orbit (Fin.last m)}
    {γm : σ.Orbit 0} {γp : σ.Orbit (Fin.last n)}
    (hm : HEq γm' γm) (hp : HEq γp' γp)
    (D₀ : GraphMetric (GraphSpace X m)) (D₁ : GraphMetric (GraphSpace X n))
    (hB₀ : BallsPresentGromov (σ := τ) (γm := γm') (γp := γp') D₀)
    (_hB₁ : BallsPresentGromov (σ := σ) (γm := γm) (γp := γp) D₁)
    (hpts : ∀ r : ℕ, 0 < r →
      (D₀.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        (D₁.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) :
    @Continuous _ _ (gromovTopology (σ := τ) (γm := γm') (γp := γp') D₀)
      (gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁)
      (faceModuliMap h he0 hel hm hp) := by
  letI : TopologicalSpace (FloerModuli τ γm' γp') :=
    gromovTopology (σ := τ) (γm := γm') (γp := γp') D₀
  letI : TopologicalSpace (FloerModuli σ γm γp) :=
    gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁
  refine continuous_def.mpr fun V hV => ?_
  rw [floerGromovOpen_iff] at hV ⊢
  intro a ha r L hL
  let a' : StableTrajectory σ γm γp :=
    ⟨⟨a.1.1, pushTraj h he0 hel hm hp a.1.2⟩, pushTraj_isStable h he0 hel hm hp a.2⟩
  have ha' : Quot.mk _ a' ∈ V := ha
  obtain ⟨ε, hε, hsub⟩ := hV a' ha' r L hL
  let Φ : GraphSpace X m → GraphSpace X n :=
    fun q => (q.1, q.2.1, AN.FloerSimplex.faceInclusion e q.2.2)
  let Ψ : GraphSpace X m × DM.PointedClasses 0 (2 + r) →
      GraphSpace X n × DM.PointedClasses 0 (2 + r) :=
    fun z => (Φ z.1, z.2)
  let m₀ := FloerAuxMarks.productMetric D₀.metric D₀.curves r
  let m₁ := FloerAuxMarks.productMetric D₁.metric D₁.curves r
  have hΦ_cont : Continuous Φ :=
    continuous_fst.prod_mk ((continuous_fst.comp continuous_snd).prod_mk
      ((continuous_faceInclusion e hel).comp (continuous_snd.comp continuous_snd)))
  have hΨ_cont : @Continuous _ _
      m₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      m₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace Ψ := by
    rw [FloerAuxMarks.productMetric_topology, FloerAuxMarks.productMetric_topology,
      D₀.compatible, D₁.compatible, hpts r L.positive]
    letI : TopologicalSpace (DM.PointedClasses 0 (2 + r)) :=
      (D₁.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact (hΦ_cont.comp continuous_fst).prod_mk continuous_snd
  have hcomp_m₀ : @CompactSpace _ m₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
    rw [FloerAuxMarks.productMetric_topology, D₀.compatible]
    have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; have := L.positive; omega
    obtain ⟨A₀, hA₀, _⟩ := hB₀.universal
    have hcompP : @CompactSpace (DM.PointedClasses 0 (2 + r))
        (D₀.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
      (hA₀ r hsr).2.2.1
    letI : TopologicalSpace (DM.PointedClasses 0 (2 + r)) :=
      (D₀.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    exact @instCompactSpaceProd (GraphSpace X m) (DM.PointedClasses 0 (2 + r))
      inferInstance _ (compactSpace_graphSpace M m) hcompP
  have hT2_m₁ : @T2Space _ m₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
    metricSpace_t2 m₁
  have hunif : @UniformContinuous _ _
      m₀.toPseudoMetricSpace.toUniformSpace m₁.toPseudoMetricSpace.toUniformSpace Ψ :=
    @CompactSpace.uniformContinuous_of_continuous _ _
      m₀.toPseudoMetricSpace.toUniformSpace m₁.toPseudoMetricSpace.toUniformSpace
      hcomp_m₀ Ψ hΨ_cont
  obtain ⟨δ, hδ, hdist⟩ :=
    (@Metric.uniformContinuous_iff _ _ m₀.toPseudoMetricSpace m₁.toPseudoMetricSpace Ψ).mp
      hunif ε hε
  -- Show `Ψ '' (b.wholeGraph D₀ K) = (pushTraj b).wholeGraph D₁ K` for any `b` and `K`.
  have himage : ∀ {l : ℕ} (b : FloerTrajectory τ γm' γp' l) (K : FloerAuxMarks b.tree r),
      Ψ '' (b.toData.wholeGraph D₀ K) = (pushTraj h he0 hel hm hp b).toData.wholeGraph D₁ K := by
    intro l b K
    let t₀ := m₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let t₁ := m₁.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let S₀ : Set (GraphSpace X m × DM.PointedClasses 0 (2 + r)) :=
      {z | ∃ q : b.tree.Preimage,
        q.2 ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd (b.tree.pieceOf q.1) q.1 ∧
        z = ((b.building.value q, (b.tree.cylinder (b.tree.pieceOf q.1) q.1 q.2).1,
          b.line.line (b.tree.pieceOf q.1) (b.tree.cylinder (b.tree.pieceOf q.1) q.1 q.2).2),
          K.point q)}
    let S₁ : Set (GraphSpace X n × DM.PointedClasses 0 (2 + r)) :=
      {z | ∃ q : b.tree.Preimage,
        q.2 ∈ AN.cylinderDomain b.tree.main b.tree.negEnd b.tree.posEnd (b.tree.pieceOf q.1) q.1 ∧
        z = ((b.building.value q, (b.tree.cylinder (b.tree.pieceOf q.1) q.1 q.2).1,
          AN.FloerSimplex.faceInclusion e
            (b.line.line (b.tree.pieceOf q.1) (b.tree.cylinder (b.tree.pieceOf q.1) q.1 q.2).2)),
          K.point q)}
    have hS : Ψ '' S₀ = S₁ := by
      ext z
      constructor
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    change Ψ '' (@closure _ t₀ S₀) = @closure _ t₁ S₁
    rw [← hS]
    exact @image_closure_eq_closure_image_of_compact _ _ t₀ hcomp_m₀ t₁ hT2_m₁ Ψ hΨ_cont S₀
  refine ⟨δ, hδ, ?_⟩
  rintro x ⟨b, hb, K, hKL, hLK⟩
  change faceModuliMap h he0 hel hm hp x ∈ V
  apply hsub
  refine ⟨⟨⟨b.1.1, pushTraj h he0 hel hm hp b.1.2⟩, pushTraj_isStable h he0 hel hm hp b.2⟩, ?_, K, ?_, ?_⟩
  · rw [← hb]; rfl
  · intro y hy
    rw [← himage b.1.2 K] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    obtain ⟨z₀, hz₀, hd⟩ := hKL y₀ hy₀
    refine ⟨Ψ z₀, ?_, hdist hd⟩
    rw [← himage a.1.2 L]
    exact ⟨z₀, hz₀, rfl⟩
  · intro z hz
    rw [← himage a.1.2 L] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    obtain ⟨y₀, hy₀, hd⟩ := hLK z₀ hz₀
    refine ⟨Ψ y₀, ?_, hdist hd⟩
    rw [← himage b.1.2 K]
    exact ⟨y₀, hy₀, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- Complete proof of `FaceMapStatement` given `HF08CompactTrajectoryGeometry M` and
topological uniqueness of `PointedClasses 0 (2 + r)`. -/
theorem faceMapStatement_proved
    (hCT : HF08CompactTrajectoryGeometry M)
    (hUniq : ∀ (C₁ C₂ : DM.CurveMetrics) (A₁ A₂ : DM.CurveCharts),
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C₁ (A₁ 0 (2 + r) h)) →
      (∀ (r : ℕ) (h : DM.stableRange 0 (2 + r)), DM.atlasComparison C₂ (A₂ 0 (2 + r) h)) →
      GW.ContinuousFibres C₁ → GW.ContinuousFibres C₂ →
      ∀ (r : ℕ), DM.stableRange 0 (2 + r) →
        (C₁.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (C₂.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (e : AN.FloerSimplex.Face m n) (τ : AN.FloerHamiltonianSimplex M.symp m)
    (σ : AN.FloerHamiltonianSimplex M.symp n) (h : IsFaceOf e τ σ)
    (he0 : e 0 = 0) (hel : e (Fin.last m) = Fin.last n)
    (γm' : τ.Orbit 0) (γp' : τ.Orbit (Fin.last m))
    (γm : σ.Orbit 0) (γp : σ.Orbit (Fin.last n)) (hm : HEq γm' γm) (hp : HEq γp' γp) :
    FaceMapStatement e τ σ h he0 hel γm' γp' γm γp hm hp := by
  refine ⟨faceModuliMap h he0 hel hm hp, ?_, faceModuliMap_injective h he0 hel hm hp, ?_⟩
  · intro k a ha
    exact ⟨pushTraj h he0 hel hm hp a, pushTraj_isStable h he0 hel hm hp ha, rfl,
      ⟨pushTraj_match h he0 hel hm hp a⟩⟩
  · intro D₀ D₁ hB₀ hB₁
    have hpts : ∀ r : ℕ, 0 < r →
        (D₀.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
          (D₁.curves.points 0 (2 + r)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
      intro r hr
      have hsr : DM.stableRange 0 (2 + r) := by unfold DM.stableRange; omega
      obtain ⟨A₀, hA₀, hFib₀⟩ := hB₀.universal
      obtain ⟨A₁, hA₁, hFib₁⟩ := hB₁.universal
      exact hUniq D₀.curves D₁.curves A₀ A₁ hA₀ hA₁ hFib₀ hFib₁ r hsr
    have hcont := faceModuliMap_continuous h he0 hel hm hp D₀ D₁ hB₀ hB₁ hpts
    refine ⟨hcont, ?_⟩
    obtain ⟨D₀c, _, huniq₀, hcomp₀, _⟩ := hCT m τ γm' γp'
    obtain ⟨D₁c, _, huniq₁, _, hT2₁⟩ := hCT n σ γm γp
    have htop₀ : gromovTopology (σ := τ) (γm := γm') (γp := γp') D₀ =
        gromovTopology (σ := τ) (γm := γm') (γp := γp') D₀c := huniq₀ D₀ hB₀
    have htop₁ : gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁ =
        gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁c := huniq₁ D₁ hB₁
    have hcompD₀ : @CompactSpace _ (gromovTopology (σ := τ) (γm := γm') (γp := γp') D₀) := by
      rw [htop₀]; exact hcomp₀
    have hT2D₁ : @T2Space _ (gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁) := by
      rw [htop₁]; exact hT2₁
    letI := gromovTopology (σ := τ) (γm := γm') (γp := γp') D₀
    letI := gromovTopology (σ := σ) (γm := γm) (γp := γp) D₁
    exact @Continuous.isClosedMap _ _ _ _ hcompD₀ hT2D₁ _ hcont

end Continuity

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Trajectories.FaceMap
end
