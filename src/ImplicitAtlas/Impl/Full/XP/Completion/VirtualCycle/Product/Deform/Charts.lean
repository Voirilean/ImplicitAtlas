/-
The chart data of the product atlas `productAtlas A B` are identified with the products of the
chart data of the factors: `productAtlas A B` satisfies `IsProductCharts`.
-/
import Mathlib
import ImplicitAtlas.Specs.Full.VA.AtlasProductCore
import ImplicitAtlas.Impl.Full.VA.AtlasProductCore.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform.Atlas

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform

open ImplicitAtlas.Full ImplicitAtlas.Full.GA ImplicitAtlas.Full.VA

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 1000000

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
  {ι κ : Type} [DecidableEq ι] [DecidableEq κ] {d e : ℤ}
  (A : GA.Atlas X ι d) (B : GA.Atlas Y κ e)

/-! ### The chart identifications -/

theorem prodChart_fst (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    (prodChart A B I J z).1 = spaceCast A (toLeft_productIndex I J) z.1 := rfl

theorem prodChart_snd (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    (prodChart A B I J z).2 = spaceCast B (toRight_productIndex I J) z.2 := rfl

theorem prodChart_reg (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    z ∈ (productAtlas A B).charts.reg (productIndex I J) ↔
      (prodChart A B I J z).1 ∈ A.charts.reg I ∧ (prodChart A B I J z).2 ∈ B.charts.reg J := by
  rw [prodChart_fst, prodChart_snd, reg_spaceCast, reg_spaceCast]
  rfl

theorem prodChart_bd (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    z ∈ (productAtlas A B).charts.bd (productIndex I J) ↔
      (prodChart A B I J z).1 ∈ A.charts.bd I ∨ (prodChart A B I J z).2 ∈ B.charts.bd J := by
  rw [prodChart_fst, prodChart_snd, bd_spaceCast, bd_spaceCast]
  rfl

theorem prodChart_coord_left (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) (a : ι) (ha : a ∈ I)
    (ha' : Sum.inl a ∈ productIndex I J) :
    (productAtlas A B).charts.coord (productIndex I J) ⟨Sum.inl a, ha'⟩ z =
      A.charts.coord I ⟨a, ha⟩ (prodChart A B I J z).1 :=
  (coord_spaceCast A (toLeft_productIndex I J) z.1 a (Finset.mem_toLeft.2 ha') ha).symm

theorem prodChart_coord_right (I : Finset ι) (J : Finset κ)
    (z : (productAtlas A B).charts.space (productIndex I J)) (b : κ) (hb : b ∈ J)
    (hb' : Sum.inr b ∈ productIndex I J) :
    (productAtlas A B).charts.coord (productIndex I J) ⟨Sum.inr b, hb'⟩ z =
      B.charts.coord J ⟨b, hb⟩ (prodChart A B I J z).2 :=
  (coord_spaceCast B (toRight_productIndex I J) z.2 b (Finset.mem_toRight.2 hb') hb).symm

theorem prodChart_act (I : Finset ι) (J : Finset κ)
    (g : GA.Gamma (productAtlas A B).lab (productIndex I J)) (g₁ : GA.Gamma A.lab I)
    (g₂ : GA.Gamma B.lab J)
    (h₁ : ∀ (a : ι) (ha : a ∈ I) (ha' : Sum.inl a ∈ productIndex I J),
      HEq (g ⟨Sum.inl a, ha'⟩) (g₁ ⟨a, ha⟩))
    (h₂ : ∀ (b : κ) (hb : b ∈ J) (hb' : Sum.inr b ∈ productIndex I J),
      HEq (g ⟨Sum.inr b, hb'⟩) (g₂ ⟨b, hb⟩))
    (z : (productAtlas A B).charts.space (productIndex I J)) :
    prodChart A B I J ((productAtlas A B).charts.act (productIndex I J) g z) =
      (A.charts.act I g₁ (prodChart A B I J z).1, B.charts.act J g₂ (prodChart A B I J z).2) := by
  refine Prod.ext ?_ ?_
  · exact (act_spaceCast A (toLeft_productIndex I J) (gammaL A.lab B.lab g) g₁
      (fun a ha ha' => (eq_of_heq (h₁ a ha' (Finset.mem_toLeft.1 ha))).symm) z.1).symm
  · exact (act_spaceCast B (toRight_productIndex I J) (gammaR A.lab B.lab g) g₂
      (fun b hb hb' => (eq_of_heq (h₂ b hb' (Finset.mem_toRight.1 hb))).symm) z.2).symm

theorem cast_prodSpace {K K' : Finset (ι ⊕ κ)} (h : K = K')
    (w : (productAtlas A B).charts.space K) :
    cast (congrArg (productAtlas A B).charts.space h) w =
      (spaceCast A (congrArg Finset.toLeft h) w.1, spaceCast B (congrArg Finset.toRight h) w.2) := by
  subst h; rfl

theorem spaceCast_spaceCast {I J K : Finset ι} (h : I = J) (k : J = K) (z : A.charts.space I) :
    spaceCast A k (spaceCast A h z) = spaceCast A (h.trans k) z := by
  subst h; subst k; rfl

theorem spaceCast_symm {I J : Finset ι} (h : I = J) (z : A.charts.space J) :
    (spaceCast A h).symm z = spaceCast A h.symm z := by
  subst h; rfl

theorem spaceCast_base (h : (∅ : Finset ι) = ∅) (z : A.charts.space ∅) : spaceCast A h z = z := rfl

theorem spaceCast_heq {I J : Finset ι} (h : I = J) (z : A.charts.space I) :
    HEq (spaceCast A h z) z := by
  subst h; rfl

theorem prodChart_base (p : X × Y) :
    prodChart A B ∅ ∅
        (cast (congrArg (productAtlas A B).charts.space
          (productIndex_empty (ι := ι) (κ := κ)).symm) ((productAtlas A B).base p)) =
      (A.base p.1, B.base p.2) := by
  rw [cast_prodSpace A B (productIndex_empty (ι := ι) (κ := κ)).symm]
  refine Prod.ext (eq_of_heq ?_) (eq_of_heq ?_)
  · exact (spaceCast_heq A _ _).trans ((spaceCast_heq A _ _).trans
      (spaceCast_heq A (toLeft_empty' (ι := ι) (κ := κ)).symm (A.base p.1)))
  · exact (spaceCast_heq B _ _).trans ((spaceCast_heq B _ _).trans
      (spaceCast_heq B (toRight_empty' (ι := ι) (κ := κ)).symm (B.base p.2)))

theorem prodChart_foot (I : Finset ι) (J : Finset κ) (I' : Finset ι) (J' : Finset κ)
    (y : (productAtlas A B).charts.space (productIndex I' J'))
    (x : (productAtlas A B).charts.space (productIndex I J)) :
    GA.Foot (productAtlas A B).transitions (productIndex I J) (productIndex I' J') y x ↔
      GA.Foot A.transitions I I' (prodChart A B I' J' y).1 (prodChart A B I J x).1 ∧
        GA.Foot B.transitions J J' (prodChart A B I' J' y).2 (prodChart A B I J x).2 := by
  refine (foot_prod A B _ _ y x).trans ?_
  rw [prodChart_fst, prodChart_fst, prodChart_snd, prodChart_snd,
    foot_spaceCast A (toLeft_productIndex I J) (toLeft_productIndex I' J'),
    foot_spaceCast B (toRight_productIndex I J) (toRight_productIndex I' J')]

theorem isProductCharts : IsProductCharts A B (productAtlas A B) (prodChart A B) where
  lab := rfl
  base := prodChart_base A B
  reg := prodChart_reg A B
  bd := prodChart_bd A B
  coord_left I J z a ha ha' := heq_of_eq (prodChart_coord_left A B I J z a ha ha')
  coord_right I J z b hb hb' := heq_of_eq (prodChart_coord_right A B I J z b hb hb')
  act := prodChart_act A B
  foot := prodChart_foot A B

theorem productUnits (R : Type) [CommRing R] (hA : GA.UnitsAt A.lab R)
    (hB : GA.UnitsAt B.lab R) : GA.UnitsAt (productAtlas A B).lab R := by
  intro c
  cases c with
  | inl a => exact hA a
  | inr b => exact hB b

theorem productData [Fintype ι] [Fintype κ] :
    ProductAtlasData A B (productAtlas A B) :=
  ⟨rfl, productAtlas_boundary A B, prodChart A B, isProductCharts A B⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Product.Deform
end
