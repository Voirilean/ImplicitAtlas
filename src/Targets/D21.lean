import ImplicitAtlas.Specs.HomotopyDiagram

open CategoryTheory
noncomputable section
namespace ImplicitAtlas


open scoped Classical DirectSum
variable {S : Type} [PartialOrder S] [Fintype S]


variable (F : HomDiagram S) {p : ℕ}
theorem verify_d21_id {a b : S} (h : a ≤ b) :
    F.map h h le_rfl le_rfl = 𝟙 (F.obj a b h) := F.map_id h

theorem verify_d21_comp {a b c d e f : S} (h : a ≤ b) (i : c ≤ d) (j : e ≤ f)
    (l : a ≤ c) (r : d ≤ b) (l' : c ≤ e) (r' : f ≤ d) :
    F.map h i l r ≫ F.map i j l' r' = F.map h j (l.trans l') (r'.trans r) :=
  F.map_comp h i j l r l' r'

theorem verify_d21_flag (σ : BarFlag S p) :
    barTerm F σ = F.obj (σ 0) (σ (Fin.last p)) (σ.monotone (Fin.zero_le _)) := rfl

theorem verify_d21_face (σ : BarFlag S (p+1)) (i : Fin (p+2)) (j : Fin (p+1)) :
    barFace σ i j = σ (i.succAbove j) := rfl

theorem verify_d21_map (σ : BarFlag S (p+1)) (i : Fin (p+2)) :
    barFaceMap F σ i = F.map (σ.monotone (Fin.zero_le (Fin.last (p+1))))
      ((barFace σ i).monotone (Fin.zero_le (Fin.last p)))
      (σ.monotone (Fin.zero_le (i.succAbove 0)))
      (σ.monotone (Fin.le_last (i.succAbove (Fin.last p)))) := rfl

end ImplicitAtlas
end
