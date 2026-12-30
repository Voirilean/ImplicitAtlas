import ImplicitAtlas.Impl.Full.HF.StableTrajectories.Isomorphism
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.TrajectoryPath

set_option synthInstance.maxHeartbeats 200000

/-!
# Canonical orbit recapping and moduli-level recapping map

Transports the `sphereGroup` recapping action from `CoverStatement M` to every intermediate
asymptotic orbit along a Floer trajectory, proves canonical uniqueness of `Recapped a γ γ'`,
and lifts recapping to `actionModuliMap : FloerModuli σ γm γp → FloerModuli σ γm' γp'` preserving
`tree`, `line`, `map`, and stability.
-/

noncomputable section

open scoped Classical Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.HF ImplicitAtlas.Full.AN.SingHom
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.CappedGeometry.SphereTriangle.TriangleChart
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.ChainComparison
open ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.TrajectoryPath

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.Recapping

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {M : GW.ClosedSymplectic E X}

/-- Recapping an orbit by `a : capChangeGroup X` is uniquely determined. -/
theorem recapped_unique {H : X → AN.FloerTime → ℝ} {a : capChangeGroup X}
    {γ γ₁ γ₂ : AN.FloerCappedOrbit M.symp H}
    (h₁ : Recapped a γ γ₁) (h₂ : Recapped a γ γ₂) : γ₁ = γ₂ := by
  rcases γ with ⟨l, hs, ho, c⟩
  rcases γ₁ with ⟨l₁, hs₁, ho₁, c₁⟩
  rcases γ₂ with ⟨l₂, hs₂, ho₂, c₂⟩
  rcases h₁ with ⟨hl₁, D₁, D'₁, hD₁, hD'₁, hsub₁⟩
  rcases h₂ with ⟨hl₂, D₂, D'₂, hD₂, hD'₂, hsub₂⟩
  dsimp only at hl₁ hl₂ hD₁ hD'₁ hD₂ hD'₂
  subst hl₁
  subst hl₂
  have h12 : (QuotientAddGroup.mk D₁.chain :
      AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = QuotientAddGroup.mk D₂.chain :=
    QuotientAddGroup.eq_iff_sub_mem.mpr (AN.FloerCap.toClass_eq_iff D₁ D₂ |>.mp (hD₁.trans hD₂.symm))
  have h12' : (QuotientAddGroup.mk D'₁.chain :
      AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = QuotientAddGroup.mk D'₂.chain := by
    have hq : QuotientAddGroup.mk D'₁.chain - QuotientAddGroup.mk D₁.chain =
        QuotientAddGroup.mk D'₂.chain - QuotientAddGroup.mk D₂.chain :=
      hsub₁.trans hsub₂.symm
    rw [h12] at hq
    exact sub_left_inj.mp hq
  have hcap : c₁ = c₂ := by
    rw [← hD'₁, ← hD'₂]
    exact (AN.FloerCap.toClass_eq_iff D'₁ D'₂).mpr (QuotientAddGroup.eq_iff_sub_mem.mp h12')
  subst hcap
  rfl

private theorem floerCap_cast_chain {γ₁ γ₂ : AN.FloerTime → X} (h : γ₁ = γ₂)
    (D : AN.FloerCap γ₁) : (h ▸ D : AN.FloerCap γ₂).chain = D.chain := by
  subst h; rfl

/-- Given a reference recapping `hm : Recapped a γ₀ γ₀'`, any orbit `γ` in the same path component
as `γ₀.loop 0` admits a recapped orbit `γ'` with `Recapped a γ γ'`. -/
theorem exists_recapped_of_joined (hCov : CoverStatement M)
    {H₀ H : X → AN.FloerTime → ℝ} {a : capChangeGroup X}
    {γ₀ γ₀' : AN.FloerCappedOrbit M.symp H₀} (hm : Recapped a γ₀ γ₀')
    (γ : AN.FloerCappedOrbit M.symp H) (hjoin : Joined (γ₀.loop 0) (γ.loop 0)) :
    ∃ γ' : AN.FloerCappedOrbit M.symp H, Recapped a γ γ' := by
  let T : TriangleChart := canonicalTriangleChart
  let D : DiskChain := recapDiskChain T
  let x₀ : X := γ₀.loop 0
  have hTri : TriangleStatement X := triangleStatement_proved X
  obtain ⟨hLoop0, D₀, D₀', hD₀, hD₀', hsub₀⟩ := hm
  obtain ⟨Dγ, hDγ⟩ := γ.boundsDisk
  let l₀ : NullLoop M x₀ :=
    { loop := fun z => γ₀.loop (turn.symm z)
      smooth := by
        have h := γ₀.smooth
        convert h using 1
        funext s
        dsimp only
        rw [Homeomorph.symm_apply_apply]
      bounds := ⟨toCap T D₀⟩
      component := by
        simpa only [Homeomorph.symm_apply_apply] using Joined.refl x₀ }
  let u₀ : Cap l₀.loop := toCap T D₀
  let D₀'_cast : AN.FloerCap γ₀.loop := hLoop0 ▸ D₀'
  have hD₀'_chain : D₀'_cast.chain = D₀'.chain := floerCap_cast_chain hLoop0 D₀'
  let u₀' : Cap l₀.loop := toCap T D₀'_cast
  let p₀ : CappedLoop D M x₀ := ⟨l₀, capClass D u₀⟩
  let p₀' : CappedLoop D M x₀ := ⟨l₀, capClass D u₀'⟩
  obtain ⟨_, _, actCov, hRec, _, _, _, _, hTrans, _⟩ := hCov D x₀
  obtain ⟨g, hg, _⟩ := (hTrans p₀ p₀').mp rfl
  obtain ⟨l_eq, v₀, v₀', hp₀, hp₀', hg_eq⟩ := (hRec g p₀ p₀').mp hg
  have hbase_eq : l_eq = l₀ := congrArg CappedLoop.base hp₀.symm
  subst hbase_eq
  have hv₀_eq : capClass D v₀ = capClass D u₀ := by
    dsimp only [p₀] at hp₀
    injection hp₀ with _ h
    exact h.symm
  have hv₀'_eq : capClass D v₀' = capClass D u₀' := by
    dsimp only [p₀'] at hp₀'
    injection hp₀' with _ h
    exact h.symm
  have hglued_g : gluedClass D u₀' u₀ = g.val := by
    rw [← hg_eq]
    have h1 : gluedClass D v₀' u₀' = 0 := (sameCap_iff D v₀' u₀').mp hv₀'_eq
    have h2 : gluedClass D v₀ u₀ = 0 := (sameCap_iff D v₀ u₀).mp hv₀_eq
    have hadd : ∀ (a b c : Cap l₀.loop),
        gluedClass D a c = gluedClass D a b + gluedClass D b c := by
      intro a b c
      unfold gluedClass relClass
      rw [← Submodule.Quotient.mk_add]
      congr 1
      apply Subtype.ext
      change diskChain D a - diskChain D c =
        (diskChain D a - diskChain D b) + (diskChain D b - diskChain D c)
      abel
    have hsub_u : gluedClass D v₀' u₀ = gluedClass D v₀' v₀ + gluedClass D v₀ u₀ := hadd v₀' v₀ u₀
    have hsub_u' : gluedClass D v₀' u₀ = gluedClass D v₀' u₀' + gluedClass D u₀' u₀ := hadd v₀' u₀' u₀
    rw [h2, add_zero] at hsub_u
    rw [h1, zero_add] at hsub_u'
    exact hsub_u'.symm.trans hsub_u
  let lγ : NullLoop M x₀ :=
    { loop := fun z => γ.loop (turn.symm z)
      smooth := by
        have h := γ.smooth
        convert h using 1
        funext s
        dsimp only
        rw [Homeomorph.symm_apply_apply]
      bounds := ⟨toCap T Dγ⟩
      component := by
        simpa only [Homeomorph.symm_apply_apply] using hjoin }
  let uγ : Cap lγ.loop := toCap T Dγ
  let pγ : CappedLoop D M x₀ := ⟨lγ, capClass D uγ⟩
  obtain ⟨lγ', w, w', hpγ, _, hgw⟩ := (hRec g pγ (actCov g pγ)).mp rfl
  have hlγ_eq : lγ' = lγ := congrArg CappedLoop.base hpγ.symm
  subst hlγ_eq
  have hw_eq : capClass D w = capClass D uγ := by
    dsimp only [pγ] at hpγ
    injection hpγ with _ h
    exact h.symm
  have hglued_eq : gluedClass D w' w = gluedClass D u₀' u₀ := hgw.trans hglued_g.symm
  have hchain_eq := (gluedClass_eq_iff_floerCap_sub_eq T u₀ u₀' w w').mp hglued_eq
  have htri_u₀ : (triangleCap T u₀).chain = D₀.chain := triangleCap_toCap_chain T D₀
  have htri_u₀' : (triangleCap T u₀').chain = D₀'.chain :=
    (triangleCap_toCap_chain T D₀'_cast).trans hD₀'_chain
  rw [htri_u₀, htri_u₀', hsub₀] at hchain_eq
  have hloop_γ : (fun t : AN.FloerTime => lγ.loop (turn t)) = γ.loop := by
    funext t
    simp only [lγ, Homeomorph.symm_apply_apply]
  let Dw : AN.FloerCap γ.loop := hloop_γ ▸ (triangleCap T w)
  let Dw' : AN.FloerCap γ.loop := hloop_γ ▸ (triangleCap T w')
  have hDw_chain : Dw.chain = (triangleCap T w).chain :=
    floerCap_cast_chain hloop_γ (triangleCap T w)
  have hDw'_chain : Dw'.chain = (triangleCap T w').chain :=
    floerCap_cast_chain hloop_γ (triangleCap T w')
  have hDw_class : Dw.toClass = γ.cap := by
    rw [← hDγ]
    have hsame : gluedClass D w uγ = 0 := (sameCap_iff D w uγ).mp hw_eq
    have htc := (hTri.2 D lγ.loop w uγ T T).mpr hsame
    rw [AN.FloerCap.toClass_eq_iff] at htc ⊢
    rw [hDw_chain, ← triangleCap_toCap_chain T Dγ]
    exact htc
  refine ⟨⟨γ.loop, γ.smooth, γ.ode, Dw'.toClass⟩, rfl, Dw, Dw', hDw_class, rfl, ?_⟩
  rw [hDw_chain, hDw'_chain]
  exact hchain_eq

/-- Chosen recapped orbit for `γ` when `Joined (γ₀.loop 0) (γ.loop 0)`. -/
def recapOrbit (hCov : CoverStatement M)
    {H₀ H : X → AN.FloerTime → ℝ} {a : capChangeGroup X}
    {γ₀ γ₀' : AN.FloerCappedOrbit M.symp H₀} (hm : Recapped a γ₀ γ₀')
    (γ : AN.FloerCappedOrbit M.symp H) (hjoin : Joined (γ₀.loop 0) (γ.loop 0)) :
    AN.FloerCappedOrbit M.symp H :=
  Classical.choose (exists_recapped_of_joined hCov hm γ hjoin)

theorem recapOrbit_spec (hCov : CoverStatement M)
    {H₀ H : X → AN.FloerTime → ℝ} {a : capChangeGroup X}
    {γ₀ γ₀' : AN.FloerCappedOrbit M.symp H₀} (hm : Recapped a γ₀ γ₀')
    (γ : AN.FloerCappedOrbit M.symp H) (hjoin : Joined (γ₀.loop 0) (γ.loop 0)) :
    Recapped a γ (recapOrbit hCov hm γ hjoin) :=
  Classical.choose_spec (exists_recapped_of_joined hCov hm γ hjoin)

private theorem recapOrbit_heq (hCov : CoverStatement M)
    {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} (hm : Recapped a γm γm')
    {v₁ v₂ : Fin (n + 1)} (hv : v₁ = v₂)
    {γ₁ : σ.Orbit v₁} {γ₂ : σ.Orbit v₂} (hγ : HEq γ₁ γ₂)
    (hj₁ : Joined (γm.loop 0) (γ₁.loop 0)) (hj₂ : Joined (γm.loop 0) (γ₂.loop 0)) :
    HEq (recapOrbit hCov hm γ₁ hj₁) (recapOrbit hCov hm γ₂ hj₂) := by
  subst hv
  cases eq_of_heq hγ
  exact heq_of_eq (recapped_unique (recapOrbit_spec hCov hm γ₁ hj₁) (recapOrbit_spec hCov hm γ₁ hj₂))

private theorem cast_recapped_unique {n : ℕ} {σ : AN.FloerHamiltonianSimplex M.symp n}
    {a : capChangeGroup X} {v w : Fin (n + 1)} (h : v = w)
    {γ γ' : σ.Orbit v} {δ δ' : σ.Orbit w}
    (hγ : cast (congrArg σ.Orbit h) γ = δ)
    (h₁ : Recapped a γ γ') (h₂ : Recapped a δ δ') :
    cast (congrArg σ.Orbit h) γ' = δ' := by
  subst h
  subst hγ
  exact recapped_unique h₁ h₂

/-- Recapping every intermediate orbit of a Floer trajectory `t : FloerTrajectory σ γm γp k`
while keeping `tree`, `line`, and `map` completely unchanged. -/
def recapTraj (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    (t : FloerTrajectory σ γm γp k) : FloerTrajectory σ γm' γp' k where
  tree := t.tree
  line := t.line
  building :=
    { orbit := fun j => recapOrbit hCov hm (t.building.orbit j) (joined_orbit_of_trajectory t j)
      orbit_first := cast_recapped_unique t.line.first t.building.orbit_first
        (recapOrbit_spec hCov hm (t.building.orbit 0) (joined_orbit_of_trajectory t 0)) hm
      orbit_last := cast_recapped_unique t.line.last t.building.orbit_last
        (recapOrbit_spec hCov hm (t.building.orbit (Fin.last k))
          (joined_orbit_of_trajectory t (Fin.last k))) hp
      map := t.building.map
      map_smooth := t.building.map_smooth
      map_node := t.building.map_node
      asymptotic_neg := fun i => by
        have hloop : (recapOrbit hCov hm (t.building.orbit i.castSucc)
            (joined_orbit_of_trajectory t i.castSucc)).angleLoop =
            (t.building.orbit i.castSucc).angleLoop := by
          unfold AN.FloerCappedOrbit.angleLoop
          rw [(recapOrbit_spec hCov hm (t.building.orbit i.castSucc)
            (joined_orbit_of_trajectory t i.castSucc)).1]
        rw [hloop]
        exact t.building.asymptotic_neg i
      asymptotic_pos := fun i => by
        have hloop : (recapOrbit hCov hm (t.building.orbit i.succ)
            (joined_orbit_of_trajectory t i.succ)).angleLoop =
            (t.building.orbit i.succ).angleLoop := by
          unfold AN.FloerCappedOrbit.angleLoop
          rw [(recapOrbit_spec hCov hm (t.building.orbit i.succ)
            (joined_orbit_of_trajectory t i.succ)).1]
        rw [hloop]
        exact t.building.asymptotic_pos i
      finite_energy := t.building.finite_energy
      homology := fun i D₀' D₁' hD₀' hD₁' => by
        have hspec0 := recapOrbit_spec hCov hm (t.building.orbit i.castSucc)
          (joined_orbit_of_trajectory t i.castSucc)
        have hspec1 := recapOrbit_spec hCov hm (t.building.orbit i.succ)
          (joined_orbit_of_trajectory t i.succ)
        obtain ⟨hl0, D₀, E₀', hD₀, hE₀', hsub0⟩ := hspec0
        obtain ⟨hl1, D₁, E₁', hD₁, hE₁', hsub1⟩ := hspec1
        have hloop0 : (recapOrbit hCov hm (t.building.orbit i.castSucc)
            (joined_orbit_of_trajectory t i.castSucc)).angleLoop =
            (t.building.orbit i.castSucc).angleLoop := by
          unfold AN.FloerCappedOrbit.angleLoop; rw [hl0]
        have hloop1 : (recapOrbit hCov hm (t.building.orbit i.succ)
            (joined_orbit_of_trajectory t i.succ)).angleLoop =
            (t.building.orbit i.succ).angleLoop := by
          unfold AN.FloerCappedOrbit.angleLoop; rw [hl1]
        rw [hloop0, hloop1]
        have horig := t.building.homology i D₀ D₁ hD₀ hD₁
        have h0_eq : (QuotientAddGroup.mk D₀'.chain :
            AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = QuotientAddGroup.mk E₀'.chain :=
          QuotientAddGroup.eq_iff_sub_mem.mpr
            ((AN.FloerCap.toClass_eq_iff D₀' E₀').mp (hD₀'.trans hE₀'.symm))
        have h1_eq : (QuotientAddGroup.mk D₁'.chain :
            AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = QuotientAddGroup.mk E₁'.chain :=
          QuotientAddGroup.eq_iff_sub_mem.mpr
            ((AN.FloerCap.toClass_eq_iff D₁' E₁').mp (hD₁'.trans hE₁'.symm))
        rw [← QuotientAddGroup.eq_zero_iff]
        simp only [QuotientAddGroup.mk_sub]
        rw [h0_eq, h1_eq]
        have hdiff :
            (QuotientAddGroup.mk E₁'.chain - QuotientAddGroup.mk E₀'.chain -
              QuotientAddGroup.mk (t.tree.pieceChain t.building.map
                (t.building.orbit i.castSucc).angleLoop (t.building.orbit i.succ).angleLoop i) :
              AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) =
            (QuotientAddGroup.mk E₁'.chain - QuotientAddGroup.mk D₁.chain) -
              (QuotientAddGroup.mk E₀'.chain - QuotientAddGroup.mk D₀.chain) +
              (QuotientAddGroup.mk D₁.chain - QuotientAddGroup.mk D₀.chain -
                QuotientAddGroup.mk (t.tree.pieceChain t.building.map
                  (t.building.orbit i.castSucc).angleLoop (t.building.orbit i.succ).angleLoop i)) := by
          abel
        rw [hdiff, hsub1, hsub0, sub_self, zero_add]
        have horig_q : (QuotientAddGroup.mk (D₁.chain - D₀.chain -
            t.tree.pieceChain t.building.map (t.building.orbit i.castSucc).angleLoop
              (t.building.orbit i.succ).angleLoop i) :
            AN.FloerCap.Chains X ⧸ AN.FloerCap.boundaries X) = 0 :=
          (QuotientAddGroup.eq_zero_iff _).mpr horig
        simpa only [QuotientAddGroup.mk_sub] using horig_q }
  equation := t.equation

def recapTraj_match (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    (t : FloerTrajectory σ γm γp k) :
    FloerTrajectory.Match (σ := σ) (σ' := σ) (· = ·) (· = ·)
      (fun x y => ∃ h : x.1 = y.1, Recapped a x.2 (h ▸ y.2))
      t (recapTraj hCov hm hp t) where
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
  cylinder_eq _ _ _ _ _ := by simp [recapTraj]
  line_rel _ _ := by simp [recapTraj]
  vertex_rel _ := rfl
  map_eq _ _ _ _ _ := rfl
  orbit_rel j := ⟨rfl, recapOrbit_spec hCov hm (t.building.orbit j) (joined_orbit_of_trajectory t j)⟩

private def recapIso (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    {t₁ t₂ : FloerTrajectory σ γm γp k} (iso : FloerTrajectory.Iso t₁ t₂) :
    FloerTrajectory.Iso (recapTraj hCov hm hp t₁) (recapTraj hCov hm hp t₂) where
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
  line_rel := iso.line_rel
  vertex_rel := iso.vertex_rel
  map_eq := iso.map_eq
  orbit_rel j := recapOrbit_heq hCov hm (iso.vertex_rel j) (iso.orbit_rel j)
    (joined_orbit_of_trajectory t₁ j) (joined_orbit_of_trajectory t₂ j)

private def unrecapAut (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    {t : FloerTrajectory σ γm γp k}
    (iso : FloerTrajectory.Aut (recapTraj hCov hm hp t)) : FloerTrajectory.Aut t where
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
  line_rel := iso.line_rel
  vertex_rel := iso.vertex_rel
  map_eq := iso.map_eq
  orbit_rel _ := HEq.rfl

theorem recapTraj_isStable (hCov : CoverStatement M) {n k : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp')
    {t : FloerTrajectory σ γm γp k} (ht : t.IsStable) :
    (recapTraj hCov hm hp t).IsStable := by
  haveI : Finite (FloerTrajectory.Aut t) := ht
  refine Finite.of_injective (unrecapAut hCov hm hp) ?_
  intro i₁ i₂ heq
  cases i₁
  cases i₂
  simp only [unrecapAut, FloerTrajectory.Match.mk.injEq] at heq ⊢
  exact heq

/-- Moduli-level recapping map `FloerModuli σ γm γp → FloerModuli σ γm' γp'`. -/
def actionModuliMap (hCov : CoverStatement M) {n : ℕ}
    {σ : AN.FloerHamiltonianSimplex M.symp n} {a : capChangeGroup X}
    {γm γm' : σ.Orbit 0} {γp γp' : σ.Orbit (Fin.last n)}
    (hm : Recapped a γm γm') (hp : Recapped a γp γp') :
    FloerModuli σ γm γp → FloerModuli σ γm' γp' :=
  Quot.lift
    (fun s : StableTrajectory σ γm γp =>
      StableTrajectory.mk (recapTraj hCov hm hp s.1.2) (recapTraj_isStable hCov hm hp s.2))
    (fun s₁ s₂ hrel => by
      obtain ⟨hk, ⟨iso⟩⟩ := hrel
      rcases s₁ with ⟨⟨k₁, t₁⟩, ht₁⟩
      rcases s₂ with ⟨⟨k₂, t₂⟩, ht₂⟩
      dsimp only at hk
      subst hk
      exact Quot.sound ⟨rfl, ⟨recapIso hCov hm hp iso⟩⟩)

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajAction.Recapping
end
