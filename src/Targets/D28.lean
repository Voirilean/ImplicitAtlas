import ImplicitAtlas.Specs.RefinementSign

open CategoryTheory
open scoped Classical DirectSum
noncomputable section
namespace ImplicitAtlas
variable {n m : ℕ} (f : Fin m → Fin n)

theorem verify_d28_sign (T : Finset (Fin m)) :
    refineSign f T =
      (-1 : ℚ) ^ ((T ×ˢ T).filter (fun ab => ab.1 < ab.2 ∧ f ab.2 < f ab.1)).card := rfl
theorem verify_d28_face (T : Finset (Fin m)) (R : Finset (Fin n)) (hr : R.card + 1 = T.card) :
    (∑ a ∈ T, if (T.erase a).image f = R then
      ((-1 : ℚ) ^ (T.filter (fun b => b < a)).card) * refineSign f (T.erase a) else 0) =
    if (T.image f).card = T.card then
      ∑ b ∈ T.image f, if (T.image f).erase b = R then
        refineSign f T * ((-1 : ℚ) ^ ((T.image f).filter (fun c => c < b)).card) else 0
    else 0 := refineSign_face f T R hr

end ImplicitAtlas
end
