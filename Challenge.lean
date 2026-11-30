module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

/-!
# Advertised statement: Erdős–Straus outside Mordell's classes

The Erdős–Straus conjecture (Erdős Problem 242) asserts that for every `n > 2` there are
natural numbers `1 ≤ x < y < z` with `4/n = 1/x + 1/y + 1/z`. Mordell (*Diophantine
Equations*, Academic Press, 1969) proved this for every `n` outside the six residue
classes `1, 121, 169, 289, 361, 529` modulo `840`.

The statement below is exactly the one proposed as `Erdos242.erdos_242.variants.mordell`
in the Formal Conjectures repository (google-deepmind/formal-conjectures). Division is in
`ℚ`, with `n, x, y, z` cast from `ℕ`.
-/

/-- **Mordell (1969).** For every `n > 2` with `n mod 840 ∉ {1, 121, 169, 289, 361, 529}`
there are natural numbers `1 ≤ x < y < z` with `4/n = 1/x + 1/y + 1/z`. -/
theorem ErdosStrausMordell.erdos_242_variants_mordell (n : ℕ) (hn : 2 < n)
    (h : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  sorry
