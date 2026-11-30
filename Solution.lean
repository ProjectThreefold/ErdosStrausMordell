module

public import ErdosStrausMordell

public section

/-!
# Proved solution

The proof development is in `ErdosStrausMordell/Basic.lean`; see its module docstring
for the method. Comparator checks that the declaration below has exactly the statement
of its counterpart in `Challenge.lean` and uses only the permitted axioms.
-/

theorem ErdosStrausMordell.erdos_242_variants_mordell (n : ℕ) (hn : 2 < n)
    (h : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z :=
  ErdosStrausMordell.mordell_distinct n hn h
