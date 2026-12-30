import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Sections
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Contractions

/-! The finite ambiguity of a lift of a given ordered relabelling.
All comparisons use the actual total space, before passage to coarse classes. -/
noncomputable section
open Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
namespace ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label

variable {g n ℓ r : ℕ} {P : CurvePatch g (n+ℓ)} {Q : CurvePatch g (n+r)}
local notation "L" => LabelLift (n := n) (ℓ := ℓ) (r := r) P Q

def param (a : L) : PatchLabels P r := ⟨a.b,a.y⟩

/-- The filler off the fibre has no role in any continuity requirement. -/
def ev (a : L) (t : P.T) : Q.T := by
  classical
  exact if h : P.F.proj t = a.b then
    (Q.realise a.c (a.iso.hom ((P.realise a.b).symm ⟨t,h⟩))).val
  else
    (Q.realise a.c (Classical.choice (Q.obj a.c).val.curve.connected.toNonempty)).val

theorem ev_realise (a : L) (x : (P.obj a.b).val.curve.C) :
    ev a (P.realise a.b x).val = (Q.realise a.c (a.iso.hom x)).val := by
  rw [ev, dif_pos (show P.F.proj (P.realise a.b x).val = a.b from
    (P.realise a.b x).property)]
  simp

def related (a a' : L) (γ : Q.G) : Prop :=
  γ • a.c = a'.c ∧ ∀ t, P.F.proj t = a.b → γ • ev a t = ev a' t

theorem compare (a a' : L) (he : param a = param a') (hσ : a.order = a'.order) :
    ∃ γ, related a a' γ := by
  rcases a with ⟨b,y,h,c,σ,i⟩
  rcases a' with ⟨b',y',h',c',σ',i'⟩
  change (⟨b,y⟩ : PatchLabels P r) = ⟨b',y'⟩ at he
  cases he
  change σ = σ' at hσ
  subst σ'
  let e := i.symm.trans i'
  let j : MarkedCurve.Iso (Q.obj c).val (Q.obj c').val :=
    { lift := e.lift
      hom := e.hom
      hom_ν := e.hom_ν
      hom_mark := fun k => by
        obtain ⟨m, rfl⟩ := (auxIndex n σ).surjective k
        exact e.hom_mark m }
  obtain ⟨γ,⟨hc,hγ⟩,_⟩ := Q.full c c' j
  refine ⟨γ,hc,?_⟩
  intro t ht
  obtain ⟨x, hx⟩ := (P.realise b).surjective ⟨t,ht⟩
  have heq := congrArg Subtype.val hx
  change (P.realise b x).val = t at heq
  subst t
  rw [ev_realise, ev_realise]
  change γ • (Q.realise c (i.hom x)).val = (Q.realise c' (i'.hom x)).val
  rw [hγ]
  change (Q.realise c' (i'.hom (i.hom.symm (i.hom x)))).val = _
  rw [Equiv.symm_apply_apply]

theorem faithful (a : L) (γ : Q.G) (he : related a a γ) : γ = 1 := by
  obtain ⟨δ,_,hu⟩ := Q.full a.c a.c (MarkedCurve.Iso.refl _)
  have hγ : γ = δ := by
    refine hu γ ⟨he.1, ?_⟩
    intro y
    obtain ⟨x,rfl⟩ := a.iso.hom.surjective y
    have h := he.2 _ (P.realise a.b x).property
    rw [ev_realise] at h
    exact h
  exact hγ.trans (hu 1 ⟨one_smul _ _, fun _ => one_smul _ _⟩).symm

theorem eq_of_one (a a' : L) (he : param a = param a') (hσ : a.order = a'.order)
    (hr : related a a' 1) : a = a' := by
  rcases a with ⟨b,y,h,c,σ,i⟩
  rcases a' with ⟨b',y',h',c',σ',i'⟩
  change (⟨b,y⟩ : PatchLabels P r) = ⟨b',y'⟩ at he
  cases he
  change σ = σ' at hσ
  subst σ'
  have hc : (1 : Q.G) • c = c' := hr.1
  rw [one_smul] at hc
  subst c'
  have hh : i.hom = i'.hom := by
    apply Equiv.ext
    intro x
    have h0 := hr.2 _ (P.realise b x).property
    rw [one_smul, ev_realise, ev_realise] at h0
    exact (Q.realise c).injective (Subtype.ext h0)
  have hl := ImplicitAtlas.Impl.Full.GW.IsoLift.Basic.proved i i' hh
  have hi := MarkedCurve.Iso.ext (e₁ := i) (e₂ := i') (fun x => by rw [hl])
  subst i'
  rfl

end ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.Label
