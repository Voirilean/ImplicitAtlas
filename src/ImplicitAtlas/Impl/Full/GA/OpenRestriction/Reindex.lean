import ImplicitAtlas.Impl.Full.GA.OpenRestriction.Basic

/-! Reindex the product groups and the added obstruction coordinates.
Pardon, Remark 3.1.5, in the bijective case. -/

noncomputable section

namespace ImplicitAtlas.Full.GA.OpenRestriction

set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 800000

variable {ι ι₀ : Type} [DecidableEq ι]
  (L : Labels.{0,0} ι) (f : ι₀ ≃ ι)

def labels : Labels.{0,0} ι₀ where
  Γ a := L.Γ (f a)
  group a := L.group (f a)
  finiteGroup a := L.finiteGroup (f a)
  E a := L.E (f a)
  normed a := L.normed (f a)
  normedSpace a := L.normedSpace (f a)
  finiteDimensional a := L.finiteDimensional (f a)
  ρ a := L.ρ (f a)

theorem mem (a : ι₀) (I : Finset ι₀) : f a ∈ I.image f ↔ a ∈ I := by
  constructor
  · intro h
    obtain ⟨b, hb, hba⟩ := Finset.mem_image.mp h
    exact f.injective hba ▸ hb
  · exact Finset.mem_image_of_mem f

theorem mono {I J : Finset ι₀} (h : I ⊆ J) : I.image f ⊆ J.image f :=
  Finset.image_subset_image h

theorem reflect {I J : Finset ι₀} (h : I.image f ⊆ J.image f) : I ⊆ J :=
  fun a ha => (mem f a J).mp (h ((mem f a I).mpr ha))

def idx (I : Finset ι₀) : ↥I ≃ ↥(I.image f) where
  toFun a := ⟨f a.val, Finset.mem_image_of_mem f a.property⟩
  invFun b := ⟨f.symm b.val, (mem f _ _).mp (by rw [f.apply_symm_apply]; exact b.property)⟩
  left_inv a := Subtype.ext (f.symm_apply_apply a.val)
  right_inv b := Subtype.ext (f.apply_symm_apply b.val)

theorem memDiff [DecidableEq ι₀] (a : ι₀) (I J : Finset ι₀) :
    f a ∈ J.image f \ I.image f ↔ a ∈ J \ I := by
  rw [Finset.mem_sdiff, Finset.mem_sdiff, mem, mem]

def idxDiff [DecidableEq ι₀] (I J : Finset ι₀) : ↥(J \ I) ≃ ↥(J.image f \ I.image f) where
  toFun a := ⟨f a.val, (memDiff f _ I J).mpr a.property⟩
  invFun b := ⟨f.symm b.val, (memDiff f _ I J).mp (by rw [f.apply_symm_apply]; exact b.property)⟩
  left_inv a := Subtype.ext (f.symm_apply_apply a.val)
  right_inv b := Subtype.ext (f.apply_symm_apply b.val)

theorem dim (I : Finset ι₀) : dimE (labels L f) I = dimE L (I.image f) := by
  unfold dimE
  rw [Finset.sum_image f.injective.injOn]
  rfl

/-- Group coordinates indexed by the image, read back along the bijection. -/
def up (I : Finset ι₀) : Gamma (labels L f) I ≃ Gamma L (I.image f) :=
  Equiv.piCongrLeft (fun b : ↥(I.image f) => L.Γ b.val) (idx f I)

theorem up_apply (I : Finset ι₀) (g : Gamma (labels L f) I) (a : ↥I) :
    up L f I g (idx f I a) = g a :=
  congrFun ((up L f I).symm_apply_apply g) a

theorem up_one (I : Finset ι₀) : up L f I 1 = 1 :=
  (up L f I).symm.injective ((up L f I).symm_apply_apply _)

theorem up_mul (I : Finset ι₀) (g k : Gamma (labels L f) I) :
    up L f I (g * k) = up L f I g * up L f I k := by
  funext b
  obtain ⟨a, rfl⟩ := (idx f I).surjective b
  rw [Pi.mul_apply, up_apply, up_apply, up_apply]
  rfl

theorem res {I J : Finset ι₀} (h : I ⊆ J) (g : Gamma (labels L f) J) :
    gammaRes L (mono f h) (up L f J g) = up L f I (gammaRes (labels L f) h g) := by
  funext b
  obtain ⟨a, rfl⟩ := (idx f I).surjective b
  rw [up_apply]
  exact up_apply L f J g ⟨a.val, h a.property⟩

theorem kernel {I J : Finset ι₀} (h : I ⊆ J) (g : Gamma (labels L f) J) :
    gammaRes L (mono f h) (up L f J g) = gammaOne L (I.image f) ↔
      gammaRes (labels L f) h g = gammaOne (labels L f) I := by
  unfold gammaOne
  rw [res, ← up_one L f I, (up L f I).injective.eq_iff]

/-- Reindex only the added factor of the local projection model. -/
def obs [DecidableEq ι₀] (I J : Finset ι₀) :
    E L (J.image f \ I.image f) ≃ₜ E (labels L f) (J \ I) where
  toEquiv := (Equiv.piCongrLeft (fun b : ↥(J.image f \ I.image f) => L.E b.val)
    (idxDiff f I J)).symm
  continuous_toFun := continuous_pi fun a => continuous_apply (idxDiff f I J a)
  continuous_invFun := by
    let e := Equiv.piCongrLeft (fun b : ↥(J.image f \ I.image f) => L.E b.val)
      (idxDiff f I J)
    apply continuous_pi
    intro b
    obtain ⟨a, rfl⟩ := (idxDiff f I J).surjective b
    have h : (fun v : E (labels L f) (J \ I) => e v (idxDiff f I J a)) =
        (fun v => v a) := funext fun v => congrFun (e.symm_apply_apply v) a
    change Continuous (fun v : E (labels L f) (J \ I) => e v (idxDiff f I J a))
    rw [h]
    exact continuous_apply _

end ImplicitAtlas.Full.GA.OpenRestriction

end
