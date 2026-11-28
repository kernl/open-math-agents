import OMAStatements.S_opg_shuffle_exchange_conjecture_graph_theoretic_form

-- Reduction opg-shuffle-exchange-conjecture-graph-theoretic-form.R1 of opg-shuffle-exchange-conjecture-graph-theoretic-form: splits the target conjunction into 2 steps.
-- Credit: @kernl

namespace OMA.R_opg_shuffle_exchange_conjecture_graph_theoretic_form_R1

open OMA.S_opg_shuffle_exchange_conjecture_graph_theoretic_form

/-- Step H1 of the reduction. -/
def H1 : Prop := ∀ k n : ℕ, 2 ≤ k → 2 ≤ n → IsRearrangeable k n (2 * n - 1)

/-- Step H2 of the reduction. -/
def H2 : Prop := ∀ k n : ℕ, 2 ≤ k → 2 ≤ n → ∀ r, 2 ≤ r → r < 2 * n - 1 → ¬ IsRearrangeable k n r

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_opg_shuffle_exchange_conjecture_graph_theoretic_form.main := by
  intro h1 h2 x1 x2 x3 x4
  exact ⟨h1 x1 x2 x3 x4, h2 x1 x2 x3 x4⟩

end OMA.R_opg_shuffle_exchange_conjecture_graph_theoretic_form_R1
