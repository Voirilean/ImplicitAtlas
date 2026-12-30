import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoIso
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoCore
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.TwoDiscs

/-! Deligne–Mumford, Theorem 1.11. The two limits can be taken on a common
subsequence. Convergence holds across the entire central fibre, including nodes. -/
noncomputable section
open scoped Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.IsomProper.NoCollapse.Core
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation

variable {g n : ℕ} (hg : stableRange g n) (F R : CurveFamilyData g n)
    (b : F.B) (d : R.B) (a : ℕ → F.B) (c : ℕ → R.B)
    (ha : Tendsto a atTop (𝓝 b)) (hc : Tendsto c atTop (𝓝 d))
    (e : ∀ k, MarkedCurve.Iso (F.obj (a k)).val (R.obj (c k)).val)

include hg ha hc in
theorem subseq :
    ∃ (φ : ℕ → ℕ) (f : F.T → R.T), StrictMono φ ∧
    Converges F R b d (a ∘ φ) (Bim F R (a ∘ φ) (c ∘ φ) (fun k => e (φ k))) f := by
  classical
  obtain ⟨φ,hφ,h⟩ := two_discs g n hg F R b d a c ha hc e
  let f : F.T → R.T := fun p => if hp : F.F.proj p = b ∧ p ∈ Sm F then
    (h p hp.1 hp.2).choose else
    (R.realise d (Classical.choice (R.obj d).val.curve.connected.toNonempty)).val
  have hf : ∀ p, F.F.proj p = b → p ∈ Sm F → R.F.proj (f p) = d ∧
      ∀ x : ∀ k, (F.obj (a (φ k))).val.curve.C,
        Tendsto (fun k => (F.realise (a (φ k)) (x k)).val) atTop (𝓝 p) →
        Tendsto (fun k => (R.realise (c (φ k)) ((e (φ k)).hom (x k))).val) atTop (𝓝 (f p)) := by
    intro p hp hs
    rw [show f p = (h p hp hs).choose from dif_pos ⟨hp,hs⟩]
    exact (h p hp hs).choose_spec
  have ha' := ha.comp hφ.tendsto_atTop
  have hc' := hc.comp hφ.tendsto_atTop
  refine ⟨φ,f,hφ,fun p hp hs => ⟨(hf p hp hs).1,
    two_smooth g n hg F R b d (a ∘ φ) (c ∘ φ) ha' hc' (fun k => e (φ k)) f hf p hp hs, ?_⟩⟩
  apply tendsto_of_seq F R b _ ha' _ hp
  intro y hy hyp
  let x := fun k => (F.realise (a (φ k))).symm ⟨y k, hy k⟩
  have hx : ∀ k, (F.realise (a (φ k)) (x k)).val = y k := fun k => by
    simp only [x, Homeomorph.apply_symm_apply]
  refine ((hf p hp hs).2 x (hyp.congr fun k => (hx k).symm)).congr fun k => ?_
  rw [← hx k]
  exact (Bim_realise F R (a ∘ φ) (c ∘ φ) (fun k => e (φ k)) k (x k)).symm

include hg ha hc in
theorem limit_iso :
    ∃ (φ : ℕ → ℕ) (γ : MarkedCurve.Iso (F.obj b).val (R.obj d).val), StrictMono φ ∧
      ∀ z, Tendsto (fun t : ℕ × F.T => Bim F R a c e (φ t.1) t.2)
        (Lf F (a ∘ φ) (mu F b z)) (𝓝 (R.realise d (γ.hom ((F.obj b).val.curve.ν z))).val) := by
  obtain ⟨φ,f,hφ,hf⟩ := subseq hg F R b d a c ha hc e
  obtain ⟨ψ,h,hψ,hh⟩ := subseq hg R F d b (c ∘ φ) (a ∘ φ)
    (hc.comp hφ.tendsto_atTop) (ha.comp hφ.tendsto_atTop) (fun k => (e (φ k)).symm)
  let χ := φ ∘ ψ
  have hχ := hφ.comp hψ
  have h' : Converges F R b d (a ∘ χ) (Bim F R (a ∘ χ) (c ∘ χ) (fun k => e (χ k))) f := by
    intro p hp hs
    obtain ⟨h1,h2,h3⟩ := hf p hp hs
    exact ⟨h1,h2,h3.comp (lf_sub (a ∘ φ) hψ.tendsto_atTop p)⟩
  obtain ⟨γ,hγ⟩ := two_iso F R (a ∘ χ) (c ∘ χ) (fun k => e (χ k)) b d
    (ha.comp hχ.tendsto_atTop) (hc.comp hχ.tendsto_atTop) f h h' hh
  exact ⟨χ,γ,hχ,hγ⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Separation
