import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Gluing.Assembly.Extract

/-!
# The plumbing–Schiffer family of a nodal stable curve

The base is the product of the Schiffer parameters and the node parameters. The central fibre is
the given curve and the node components of a holomorphic lift vanish.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open Set Filter

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily

open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly

/-- The plumbed family of a nodal stable curve together with the extraction of the meromorphic
lift from a Kodaira–Spencer datum at its central fibre. -/
theorem plumbingFamilyWithLiftExtraction :
  ∀ (g n : ℕ), stableRange g n → ∀ (A : StableMarked g n), A.val.curve.nodes.Nonempty →
    A.val.curve.numNodes ≤ 3*g+n-3 →
    ∀ p : Fin (3*g+n-3 - A.val.curve.numNodes) → A.val.curve.N, Function.Injective p →
      (∀ i j, A.val.curve.ν (p i) ≠ A.val.mark j) →
      (∀ i, p i ∉ A.val.curve.branchPoints) →
    ∃ (F : CurveFamilyData g n) (b : F.B),
      Nonempty (MarkedCurve.Iso (F.obj b).val A.val) ∧
      (∀ c : F.T, F.F.proj c = b →
        c ∉ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) →
        ∃ (k : ℕ) (a : PartialHomeomorph F.T (ℂ × ℂ × (Fin k → ℂ)))
          (β : PartialHomeomorph F.B (ℂ × (Fin k → ℂ))),
          c ∈ a.source ∧ a c = 0 ∧ Set.MapsTo F.F.proj a.source β.source ∧
          ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) ω a a.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × ℂ × (Fin k → ℂ)) 𝓘(ℂ, TotalModel g n) ω a.symm a.target ∧
          ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ × (Fin k → ℂ)) ω β β.source ∧
          ContMDiffOn 𝓘(ℂ, ℂ × (Fin k → ℂ)) 𝓘(ℂ, BaseModel g n) ω β.symm β.target ∧
          ∀ y ∈ a.source, β (F.F.proj y) = ((a y).1 * (a y).2.1, (a y).2.2)) ∧
      ∀ (v : BaseModel g n) (ξ : (F.geom.norm b).surface.carrier → TotalModel g n),
        ContMDiff 𝓘(ℂ, ℂ) (𝓘(ℂ, TotalModel g n)).tangent ω
          (fun z => (⟨((F.geom.norm b).ν z).val, ξ z⟩ :
            TangentBundle 𝓘(ℂ, TotalModel g n) F.T)) →
        (∀ z z', (F.geom.norm b).ν z = (F.geom.norm b).ν z' → ξ z = ξ z') →
        (∀ z, (show BaseModel g n from mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj
          ((F.geom.norm b).ν z).val (ξ z)) = v) →
        (∀ i z, ((F.geom.norm b).ν z).val = F.F.mark i b →
          ξ z = (show TotalModel g n from
            mfderiv 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, TotalModel g n) (F.F.mark i) b v)) →
        ∃ w : Fin (3*g+n-3 - A.val.curve.numNodes) → ℂ, (w = 0 → v = 0) ∧
        ∃ η : A.val.curve.N → ℂ,
      (∀ x, (∀ i, p i ≠ x) → ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ x x) ∧
        (∀ᶠ z in 𝓝 (chartAt ℂ x x),
          η ((chartAt ℂ x).symm z) / chartFactor A.val.curve.N x z = h z) ∧
        ((x ∈ A.val.curve.branchPoints ∨ ∃ j : Fin n, A.val.curve.ν x = A.val.mark j) →
          h (chartAt ℂ x x) = 0)) ∧
      (∀ i, ∃ h : ℂ → ℂ, AnalyticAt ℂ h (chartAt ℂ (p i) (p i)) ∧
        ∀ᶠ z in 𝓝[≠] (chartAt ℂ (p i) (p i)),
          η ((chartAt ℂ (p i)).symm z) / chartFactor A.val.curve.N (p i) z =
          w i / (z - chartAt ℂ (p i) (p i)) + h z) := by
  intro g n hgn A hnodes hle p hp hpm hpb
  classical
  haveI : Finite A.val.curve.nodes := Set.Finite.to_subtype A.val.curve.nodes_finite
  have hcard : Nat.card A.val.curve.nodes = A.val.curve.numNodes := Nat.card_coe_set_eq _
  let enum : Fin A.val.curve.numNodes ≃ A.val.curve.nodes :=
    (finCongr hcard).symm.trans (Finite.equivFin A.val.curve.nodes).symm
  let node : Fin A.val.curve.numNodes → A.val.curve.C := fun e => (enum e).1
  have node_inj : Function.Injective node := fun e e' h => enum.injective (Subtype.ext h)
  have hex : ∀ e, ∃ a b : A.val.curve.N, a ≠ b ∧ A.val.curve.ν a = node e ∧
      A.val.curve.ν b = node e := fun e => (enum e).2
  choose a b hab ha hb using hex
  let br : Fin A.val.curve.numNodes × Bool → A.val.curve.N :=
    fun k => if k.2 then a k.1 else b k.1
  have br_ν : ∀ e β, A.val.curve.ν (br (e, β)) = node e := by
    intro e β
    cases β
    · exact hb e
    · exact ha e
  have br_inj : Function.Injective br := by
    rintro ⟨e, β⟩ ⟨e', β'⟩ h
    have he : e = e' := node_inj (by rw [← br_ν e β, ← br_ν e' β', h])
    subst he
    cases β <;> cases β'
    · rfl
    · exact absurd (show a e = b e from h.symm) (hab e)
    · exact absurd (show a e = b e from h) (hab e)
    · rfl
  have branch : ∀ x ∈ A.val.curve.branchPoints, ∃ k, br k = x := by
    rintro x ⟨y, hxy, h⟩
    have hx : A.val.curve.ν x ∈ A.val.curve.nodes := ⟨x, y, hxy, rfl, h.symm⟩
    set e := enum.symm ⟨_, hx⟩ with he
    have hne : node e = A.val.curve.ν x := by
      show (enum (enum.symm ⟨_, hx⟩)).1 = _
      rw [enum.apply_symm_apply]
    rcases A.val.curve.fibre_le_two (a e) (b e) x (by rw [ha, hb])
      (by rw [ha, hne]) with h' | h' | h'
    · exact absurd h' (hab e)
    · exact ⟨(e, true), h'⟩
    · exact ⟨(e, false), h'⟩
  have br_branch : ∀ k, br k ∈ A.val.curve.branchPoints := by
    rintro ⟨e, β⟩
    refine ⟨br (e, !β), fun h => ?_, by rw [br_ν, br_ν]⟩
    have := br_inj h
    cases β <;> simp at this
  have hq : ∀ i, ∃ y, A.val.curve.ν y = A.val.mark i := fun i => A.val.curve.ν_surjective _
  choose q q_ν using hq
  have hQ : (range br ∪ range q).Finite := (finite_range br).union (finite_range q)
  have hpQ : ∀ i, p i ∉ range br ∪ range q := by
    rintro i (⟨k, hk⟩ | ⟨j, hj⟩)
    · exact hpb i (hk ▸ br_branch k)
    · exact hpm i j (by rw [← hj, q_ν])
  obtain ⟨S, hSp, hSQ⟩ := exists_setup p hp _ hQ hpQ
  subst hSp
  haveI : Nonempty A.val.curve.N := by
    obtain ⟨c, x, _⟩ := hnodes
    exact ⟨x⟩
  have hbrO : ∀ k, br k ∈ S.O := fun k => hSQ (Or.inl ⟨k, rfl⟩)
  have hbrq : ∀ k, br k ∉ range q := by
    rintro ⟨e, β⟩ ⟨j, hj⟩
    refine A.val.mark_not_mem_nodes j ?_
    rw [← q_ν j, hj, br_ν]
    exact (enum e).2
  obtain ⟨ρ, hρ, hcap, hdisj, hmarks⟩ :=
    exists_radius S br br_inj hbrO (range q) (finite_range q) hbrq
  obtain ⟨G⟩ := exists_plumb S br ρ hρ hcap hdisj
  let C : Cfg g n A :=
    { m := 3 * g + n - 3 - A.val.curve.numNodes
      δ := A.val.curve.numNodes
      S := S
      br := br
      node := node
      ρ := ρ
      H := ⟨hρ, hcap, hdisj, hbrO⟩
      G := G
      q := q
      hgn := hgn
      dim := Nat.sub_add_cancel hle
      ne := inferInstance
      node_inj := node_inj
      br_inj := br_inj
      br_ν := br_ν
      branch := branch
      q_ν := q_ν
      q_O := fun i => hSQ (Or.inr ⟨i, rfl⟩)
      q_disc := fun i k => hmarks (q i) ⟨i, rfl⟩ k }
  refine ⟨C.data, C.b0, ⟨C.iso0⟩, fun c _ hc => ?_, fun v ξ h1 h2 h3 h4 => ?_⟩
  · refine C.node_chart ?_
    by_contra h
    exact hc ((C.sm_iff c).2 h)
  · exact C.extract v ξ h1 h2 h3 h4

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
