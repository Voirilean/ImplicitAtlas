import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.Glue.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.CentralMatch
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.DiscAgreement

/-! Feeding reparametrized charts into the existing geometric gluing theorem. -/
noncomputable section
open scoped Manifold ContDiff Topology
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence
open BufferedCousin CousinLinear.SolveAux CousinNonlinear.Solver Set Filter Metric
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
open Buffer Interpolation Higher
variable {g n : ℕ} {F : CurveFamilyData g n} {b : F.B} (D : WorkingCover F b)

variable (Q : CurveFamilyData g n) (c : Q.B) {O : Fin D.δ → Set Q.T}
    {X Y : Fin D.δ → Q.T → ℂ} {τ : Fin D.δ → Q.B → ℂ}
    {φ : Fin D.m → Q.T → ℂ} {ψ : Fin D.m → ℂ → Q.B → Q.T}
    {V N : Set Q.B} {W : Fin D.m → Set Q.T}
    (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)

def marks (V : Set Q.B) (W : Fin D.m → Set Q.T) (ψ : Fin D.m → ℂ → Q.B → Q.T) :=
  ∀ k : Fin n, ∃ i, (∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) ∧
    (∀ t ∈ V, ψ i 0 t = Q.F.mark k t) ∧
    ∀ j, j ≠ i → (∀ t ∈ D.V, F.F.mark k t ∉ D.W j) ∧ (∀ t ∈ V, Q.F.mark k t ∉ W j)

def apart (N : Set Q.B) (O : Fin D.δ → Set Q.T) :=
  ∀ j k, j ≠ k → ∀ t ∈ N, ∀ y ∈ O j, Q.F.proj y = t →
    ∀ z ∈ O k, Q.F.proj z = t → y ≠ z

def onDisc (u : ℂ → Q.B → ℂ) (t : Q.B) :=
  ∀ z ∈ ball (0 : ℂ) (3/4),
    ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, ℂ) ω
      (fun p : ℂ × Q.B => u p.1 p.2) (z,t) ∧ u z t ∈ ball (0 : ℂ) 1

def onBase (f : Q.B → F.B) (t : Q.B) :=
  ContMDiffAt 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, BaseModel g n) ω f t ∧ f t ∈ D.V ∩ D.Vn

def discEq (ψ : Fin D.m → ℂ → Q.B → Q.T)
    (f : Q.B → F.B) (u : Fin D.m → ℂ → Q.B → ℂ) (i j : Fin D.m) (t : Q.B) :=
  ∀ z ∈ closedBall (0 : ℂ) (3/4), ∀ w ∈ closedBall (0 : ℂ) (3/4),
    ψ i z t = ψ j w t → D.ψ i (u i z t) (f t) = D.ψ j (u j w t) (f t)

set_option maxHeartbeats 1800000 in
theorem glue (hg : stableRange g n) (hne : (F.obj b).val.curve.nodes.Nonempty)
    (hc : discs D Q c V W φ ψ) (he : matched D Q c e ψ) (hm : marks D Q V W ψ)
    (hn : IsOpen N) (hcN : c ∈ N) (hNV : N ⊆ V)
    (ho : ∀ j, raw Q (O j) (X j) (Y j) (τ j))
    (hτ : ∀ j, ContMDiffOn 𝓘(ℂ, BaseModel g n) 𝓘(ℂ, ℂ) ω (τ j) N)
    (hs : ∀ j, onto Q N D.δr (O j) (X j) (Y j) (τ j))
    (hp : ∀ j, ∀ y ∈ O j, Q.F.proj y ∈ N)
    (hb : ∀ j, ∀ y ∈ O j, ‖X j y‖ < D.δr ∧ ‖Y j y‖ < D.δr)
    (hd : apart D Q N O)
    (hmatch : ∀ j, ∀ x : (F.obj b).val.curve.C,
      (F.realise b x).val ∈ D.O j ↔ (Q.realise c (e.hom x)).val ∈ O j)
    (hcoord : ∀ j, ∀ x : (F.obj b).val.curve.C, (F.realise b x).val ∈ D.O j →
      D.X j (F.realise b x).val = X j (Q.realise c (e.hom x)).val ∧
      D.Y j (F.realise b x).val = Y j (Q.realise c (e.hom x)).val)
    (f : Q.B → F.B) (u : Fin D.m → ℂ → Q.B → ℂ)
    (hf : f c = b) (hF : ∀ t ∈ N, onBase D Q f t)
    (ht : ∀ j, ∀ t ∈ N, D.τ j (f t) = τ j t)
    (hu : ∀ i, ∀ t ∈ N, onDisc Q (u i) t)
    (hu0 : ∀ i, ∀ z ∈ ball (0 : ℂ) (3/4), u i z c = z)
    (hum : ∀ i, (∃ k : Fin n, ∀ t ∈ D.V, D.ψ i 0 t = F.F.mark k t) → ∀ t, u i 0 t = 0)
    (huu : ∀ i j, ∀ t ∈ N, discEq D Q ψ f u i j t)
    (hnode : ∀ j i, ∀ y ∈ W i, φ i y ∈ ball (0 : ℂ) (3/4) →
      Q.F.proj y ∈ N → y ∈ O j →
      reads D j (D.ψ i (u i (φ i y) (Q.F.proj y)) (f (Q.F.proj y))) (f (Q.F.proj y)) (X j y) (Y j y)) :
    Nonempty (LocalClassification F Q b c e) := by
  have hX0 := fun j => (hcoord j _ (D.hpO j)).1.symm.trans (D.hX0 j)
  have hY0 := fun j => (hcoord j _ (D.hpO j)).2.symm.trans (D.hY0 j)
  refine classification_of_nodal_cousin_solution g n hg F b hne Q c e D.δ D.q D.hq_inj D.hq_nodes
    D.hq_all D.hδle D.Vn D.δr D.O D.X D.Y D.τ D.Z D.hVn D.hbVn D.hδr D.hO D.hpO
    (fun j => (D.hX j).mono (D.O_subset j)) (fun j => (D.hY j).mono (D.O_subset j))
    D.hτ D.hX0 D.hY0 D.hτb (fun j y hy => D.hproj j y (D.O_subset j hy))
    (fun _ _ hy => D.work_bound hy) (fun j y hy => D.hprod j y (D.O_subset j hy))
    (fun j y hy z hz => D.hinj j y (D.O_subset j hy) z (D.O_subset j hz))
    (fun j y hy => D.hns j y (D.O_subset j hy)) ?_ D.work_inverse ?_ ?_
    N O X Y τ hn hcN (fun j => (ho j).1) (fun j => (hmatch j _).mp (D.hpO j))
    (fun j => (ho j).2.1) (fun j => (ho j).2.2.1) hτ hX0 hY0 ?_ hp hb
    (fun j => (ho j).2.2.2.1) (fun j => (ho j).2.2.2.2.1) (fun j => (ho j).2.2.2.2.2)
    hs hmatch hcoord hd D.m D.V V D.W W D.φ φ D.ψ ψ D.hV D.hbV D.hW hc.1 hc.2.1 hc.2.2
    (cover_target D) (cover_source D Q c e he hmatch) he hm
    N f u hn hcN hNV Subset.rfl hf (fun _ ht => (hF _ ht).2)
    (fun _ ht => (hF _ ht).1.contMDiffWithinAt) ht
    (fun i _ hp => (hu i _ hp.2 _ hp.1).1.contMDiffWithinAt)
    (fun i _ hz _ ht => (hu i _ ht _ hz).2) hu0 (fun k i h _ t _ => hum i ⟨k,h⟩ t)
    (fun i j _ hz _ hw t ht => huu i j t ht _ (ball_subset_closedBall hz)
      _ (ball_subset_closedBall hw)) ?_
  · intro j a ha x y hx hy hxy
    exact ⟨_,D.work_inverse j a ha x y hx hy hxy⟩
  · exact fun j => (D.hZ j).mono fun _ h => ⟨h.1,h.2.1.trans D.hδr_lt,
      h.2.2.1.trans D.hδr_lt,h.2.2.2⟩
  · intro j k hjk _ _ y hy _ z hz _ h
    subst z
    exact disjoint_left.mp (D.hdisj j k hjk) (D.O_subset j hy) (D.O_subset k hz)
  · intro j
    rw [← ht j c hcN,hf,D.hτb]
  intro j i y hy hz ht' ho'
  exact reads.eq D j (hnode j i y hy hz ht' ho') (hF _ ht').2.2
    ((hb j y ho').1.trans D.hδr_lt) ((hb j y ho').2.trans D.hδr_lt)
    (((ho j).2.2.2.1 y ho').trans (ht j _ ht').symm)

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Shrink
