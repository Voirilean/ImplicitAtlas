import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Contractions

/-! Consequences of the étale remarking property (Pardon (B.1.9)).
The discrete order is held fixed on a neighbourhood of the chosen lift. -/
noncomputable section
open scoped Topology
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

variable {g n r ℓ : ℕ} {D : CurveMetrics} {A : CurveCharts}

theorem remark_near {P : CurvePatch g (n+ℓ)} {Q : CurvePatch g (n+r)}
    (h : localRemarking (n := n) (ℓ := ℓ) (r := r) P Q)
    (b : P.B) (c : Q.B)
    (y : ∀ b : P.B, Fin r → (P.obj b).val.curve.C)
    (hy : ∀ i, Continuous (fun a : P.B => (P.realise a (y a i)).val))
    (hl : ∀ a, legalMarks (P.obj a).val.curve.ν
      (newLabels (n := n) (ℓ := ℓ) (P.obj a).val (y a)))
    (e : MarkedCurve.Iso (remarkCurve (n := n) (ℓ := ℓ) (P.obj b).val (y b) (hl b))
      (Q.obj c).val) (V : Set Q.B) (hV : V ∈ 𝓝 c) :
    ∀ᶠ a in 𝓝 b, ∃ d ∈ V, Nonempty (MarkedCurve.Iso
      (remarkCurve (n := n) (ℓ := ℓ) (P.obj a).val (y a) (hl a)) (Q.obj d).val) := by
  let L := LabelLift (n := n) (ℓ := ℓ) (r := r) P Q
  letI : TopologicalSpace (PatchLabels P r) := TopologicalSpace.induced
    (fun z => (z.1, fun i => (P.realise z.1 (z.2 i)).val)) inferInstance
  let f : P.B → PatchLabels P r := fun a => ⟨a, y a⟩
  have hf : Continuous f := continuous_induced_rng.mpr (continuous_id.prod_mk (continuous_pi hy))
  let p : L → PatchLabels P r := fun l => ⟨l.b, l.y⟩
  let l : L := ⟨b, y b, hl b, c, 1, by rw [reindex_one]; exact e⟩
  obtain ⟨t, _, hlift, hc, ho, _⟩ := h
  letI : TopologicalSpace L := t
  obtain ⟨U, s, hU, hu, hs, hbase, hp, _⟩ := hlift l
  have hb : s (f b) = l := hbase
  have ht : Tendsto (s ∘ f) (𝓝 b) (𝓝 l) := by
    rw [← hb]
    exact (hs.continuousAt (hU.mem_nhds hu)).tendsto.comp hf.continuousAt
  have hv : ∀ᶠ a in 𝓝 b, (s (f a)).c ∈ V := ht (hc.continuousAt hV)
  have hord : ∀ᶠ a in 𝓝 b, (s (f a)).order = 1 := by
    letI : TopologicalSpace (Equiv.Perm (Fin r)) := ⊥
    have hopen : IsOpen ({1} : Set (Equiv.Perm (Fin r))) := trivial
    exact ht (ho.continuousAt (hopen.mem_nhds (show l.order ∈ ({1} : Set _) from rfl)))
  filter_upwards [hv, hord, hf.continuousAt (hU.mem_nhds hu)] with a hav haord haU
  have haux : ∀ m : L, m.c ∈ V → m.order = 1 → p m = f a →
      ∃ d ∈ V, Nonempty (MarkedCurve.Iso
        (remarkCurve (n := n) (ℓ := ℓ) (P.obj a).val (y a) (hl a)) (Q.obj d).val) := by
    rintro ⟨b', y', hy', d, σ, i⟩ hd hσ hp'
    change σ = 1 at hσ
    subst σ
    change (⟨b', y'⟩ : PatchLabels P r) = ⟨a, y a⟩ at hp'
    cases hp'
    rw [reindex_one] at i
    exact ⟨d, hd, ⟨i⟩⟩
  exact haux _ hav haord (hp _ haU)


theorem from_remarks {P : CurvePatch g (n+ℓ)} {Q : CurvePatch g (n+r)}
    (h : localRemarking (n := n) (ℓ := ℓ) (r := r) P Q)
    (b : P.B) (c : Q.B) (j : Fin r → Fin (n+ℓ))
    (W : P.B → MarkedCurve g (n+r))
    (hw : ∀ a, ∃ hlegal : legalMarks (P.obj a).val.curve.ν
        (newLabels (n := n) (ℓ := ℓ) (P.obj a).val ((P.obj a).val.mark ∘ j)),
      remarkCurve (n := n) (ℓ := ℓ) (P.obj a).val ((P.obj a).val.mark ∘ j) hlegal = W a)
    (e : MarkedCurve.Iso (W b) (Q.obj c).val) (V : Set Q.B) (hV : V ∈ 𝓝 c) :
    ∀ᶠ a in 𝓝 b, ∃ d ∈ V, Nonempty (MarkedCurve.Iso (W a) (Q.obj d).val) := by
  choose l hl using hw
  have he : Nonempty (MarkedCurve.Iso
      (remarkCurve (n := n) (ℓ := ℓ) (P.obj b).val ((P.obj b).val.mark ∘ j) (l b))
      (Q.obj c).val) := by rw [hl b]; exact ⟨e⟩
  have hc : ∀ i, Continuous (fun a : P.B => (P.realise a ((P.obj a).val.mark (j i))).val) := by
    intro i
    simp only [P.mark]
    exact P.F.mark_continuous _
  filter_upwards [remark_near h b c (fun a => (P.obj a).val.mark ∘ j) hc l he.some V hV]
    with a ha
  rwa [hl a] at ha

theorem reorder_cont (k : stableRange g (n+r))
    (ha : atlasComparison D (A g (n+r) k))
    (hr : ∀ x y, localRemarking (n := n) (ℓ := r) (r := r) (A g (n+r) k x) (A g (n+r) k y))
    (σ : Equiv.Perm (Fin r)) :
    letI := D.curves g (n+r)
    Continuous (reorderClass (g := g) (n := n) σ) := by
  letI := D.curves g (n+r)
  let f := reorderClass (g := g) (n := n) σ
  refine continuous_iff_continuousAt.mpr fun x U hU => ?_
  let P := A g (n+r) k x
  let Q := A g (n+r) k (f x)
  obtain ⟨⟨b, hb⟩, hP⟩ := ha.2.2.2.2.2.1 x
  obtain ⟨⟨c, hc⟩, hQ⟩ := ha.2.2.2.2.2.1 (f x)
  have hbc : DMcoarsePoint _ (reindexStable (P.obj b) σ) = DMcoarsePoint _ (Q.obj c) :=
    (congrArg f hb).trans hc.symm
  obtain ⟨e⟩ := markedIso_iff_nonemptyIso.mp ((DMcoarsePoint_eq _ _ _).mp hbc)
  let j : Fin r → Fin (n+r) := fun i => Fin.natAdd n (σ.symm i)
  have he : ∀ a, ∃ l : legalMarks (P.obj a).val.curve.ν
      (newLabels (n := n) (ℓ := r) (P.obj a).val ((P.obj a).val.mark ∘ j)),
      remarkCurve (n := n) (ℓ := r) (P.obj a).val ((P.obj a).val.mark ∘ j) l =
        reindex (P.obj a).val σ := by
    intro a
    let M := (P.obj a).val
    have hm : newLabels (n := n) (ℓ := r) M (M.mark ∘ j) = (reindex M σ).mark := by
      funext i
      obtain ⟨u, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective i
      rw [← Function.comp_apply (f := (reindex M σ).mark) (g := finSumFinEquiv), reindex_marks]
      simp only [newLabels, Function.comp_apply, Equiv.symm_apply_apply]
      cases u <;> rfl
    refine ⟨by rw [hm]; exact (reindex M σ).legal, ?_⟩
    unfold remarkCurve
    congr 1
  have hv : Q.base ⁻¹' U ∈ 𝓝 c := hQ.1.continuousAt (by rwa [hc])
  have hn := from_remarks (hr x (f x)) b c j (fun a => reindex (P.obj a).val σ) he e _ hv
  have hpre : P.base ⁻¹' (f ⁻¹' U) ∈ 𝓝 b := by
    filter_upwards [hn] with a h
    obtain ⟨d, hd, i⟩ := h
    have heq : f (P.base a) = Q.base d := (DMcoarsePoint_eq _ _ _).mpr
      (markedIso_iff_nonemptyIso.mpr i)
    exact show f (P.base a) ∈ U from heq.symm ▸ (show Q.base d ∈ U from hd)
  have ho := isOpenMap_iff_nhds_le.mp hP.2.1 b
  rw [hb] at ho
  exact ho hpre
end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
