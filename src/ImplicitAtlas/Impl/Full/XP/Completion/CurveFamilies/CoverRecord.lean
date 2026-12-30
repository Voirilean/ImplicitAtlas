import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverCentral
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverInitialMarks
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CoverComparisonIso

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.AN
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.KSFamily.Model.Setup
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily.Assembly
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.KSFamily
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers

variable {r : ℕ} {Γ : StableMarked 0 r} (C : Cfg 0 r Γ) (b : C.B)
  {q : Fin r → RiemannSphere} {hi : Function.Injective q} {hr : 3 ≤ r}
  (i : MarkedCurve.Iso (C.obj b).val (target q hi hr).val)

variable {F : Type} {n d : ℕ}

abbrev Records (F : Type) (s : Finset Γ.val.curve.N) (n d : ℕ) :=
  Σ D : Decoration C d, (Fin n → MarkIndex C D) × (LiftedSite C D → F × Fin d) ×
    (F → F → Fin d → Fin d → ↥s → Bool)

private theorem finite_table (F B : Type) [Finite F] [Finite B] (d : ℕ) :
    Finite (F → F → Fin d → Fin d → B → Bool) := by
  classical
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype B := Fintype.ofFinite _
  letI : Fintype (B → Bool) := inferInstance
  letI : Fintype (Fin d → B → Bool) := inferInstance
  letI : Fintype (Fin d → Fin d → B → Bool) := inferInstance
  letI : Fintype (F → Fin d → Fin d → B → Bool) := inferInstance
  exact Finite.of_fintype _

private theorem finite_catalogue {A B : Type} [Finite A] [Finite B] [Finite F]
    (J K : A → Type) [∀ a, Finite (J a)] [∀ a, Finite (K a)] :
    Finite (Σ a : A, (Fin n → J a) × (K a → F × Fin d) ×
      (F → F → Fin d → Fin d → B → Bool)) := by
  classical
  letI : Fintype A := Fintype.ofFinite _
  letI : Fintype F := Fintype.ofFinite _
  letI : Fintype (F → F → Fin d → Fin d → B → Bool) :=
    @Fintype.ofFinite _ (finite_table F B d)
  letI : ∀ a, Fintype ((Fin n → J a) × (K a → F × Fin d) ×
      (F → F → Fin d → Fin d → B → Bool)) := by
    intro a
    letI : Fintype (J a) := Fintype.ofFinite _
    letI : Fintype (K a) := Fintype.ofFinite _
    infer_instance
  exact Finite.of_fintype _

theorem finite_records [Finite F] (s : Finset Γ.val.curve.N) :
    Finite (Records C F s n d) := by
  classical
  letI : Finite (Decoration C d) := by unfold Decoration; infer_instance
  letI : ∀ D : Decoration C d, Finite (MarkIndex C D) :=
    fun D => by unfold MarkIndex;infer_instance
  letI : ∀ D : Decoration C d, Finite (LiftedSite C D) :=
    fun D => by unfold LiftedSite Ports;infer_instance
  exact finite_catalogue (n := n) (d := d) (F := F) (B := ↥s)
    (MarkIndex C) (LiftedSite C)

def catalogue (V W : F → Set Γ.val.curve.N) (s : Finset Γ.val.curve.N) : Prop :=
  shade (centres C) C.ρ ⊆ ⋃ j, V j ∧ (∀ j, IsOpen (V j) ∧ V j ⊆ W j ∧ IsOpen (W j) ∧
    W j ⊆ screen C ∧ radial (W j)) ∧
  ∀ j k, samples (V j ∩ V k) (W j ∩ W k) s

theorem catalogue_exists (hb : buffered (centres C) C.ρ) :
    ∃ (t : Finset Γ.val.curve.N) (V W : ↥t → Set Γ.val.curve.N) (s : Finset Γ.val.curve.N),
      catalogue C V W s := shade_grid C.H.pos hb

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M]
  {V W : F → Set Γ.val.curve.N} {s : Finset Γ.val.curve.N}

def carries (V W : F → Set Γ.val.curve.N) (s : Finset Γ.val.curve.N) (p : M → RiemannSphere)
    (μ : Fin n → M) (c : Records C F s n d) (t : Fin C.δ → Fin d → ℂ)
    (a : Site C → Fin d → ℂ → M) (u : F → Fin d → Γ.val.curve.N → M) : Prop :=
  atlas_lifts C b i p c.1 t a ∧ patches p (backdrop C b i) W u ∧
  (∀ l, a (.inr (.inr (c.2.1 l).1)) (c.2.1 l).2.val 0 = μ l) ∧
  recorded (centres C) C.ρ (cycles C c.1) (selected C c.1) V u a c.2.2.1 ∧
  table s u = c.2.2.2

theorem get_record [T2Space M] [CompactSpace M]
    (hb : buffered (centres C) C.ρ) (he : C.S.ρ = C.ρ) (hV : catalogue C V W s)
    {p : M → RiemannSphere}
    (hp : ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω p) (hf : ∀ x, (p ⁻¹' {x}).Finite)
    (hT : ∀ x : ↥((Set.range q)ᶜ : Set RiemannSphere),
      ∃ T : Trivialization (Fin d) (restricted p (Set.range q)ᶜ), x ∈ T.baseSet)
    (μ : Fin n → M) (hm : Function.Injective μ) (hq : ∀ l, p (μ l) ∈ range q) :
    ∃ (c : Records C F s n d) (t : Fin C.δ → Fin d → ℂ)
      (a : Site C → Fin d → ℂ → M) (u : F → Fin d → Γ.val.curve.N → M),
      carries C b i V W s p μ c t a u := by
  obtain ⟨D,t,a,ha⟩ := chart_lifts C b i hb he hp hf hT
  obtain ⟨φ,_,hφ⟩ := label_marks C b i ha μ hm hq
  obtain ⟨u,hu⟩ := make_patches hT (fun j => (hV.2.1 j).2.2.2)
    ((backdrop_cont C b i).mono (screen_sub C b)) (screen_regular C b i hb)
  obtain ⟨l,hl⟩ := labels_exist C.H.pos hb (fun j => (radius_bounds C j).1)
    (fun j => (radius_bounds C j).2) (view_match C b i) ha.2.2.2 hV.1
    (fun j => (hV.2.1 j).2.1) hu
  exact ⟨⟨D,φ,l,table s u⟩,t,a,u,ha,hu,hφ,hl,rfl⟩

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Covers
