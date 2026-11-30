module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

public section

/-!
# Erdős–Straus outside Mordell's six classes mod 840

For every `n > 2` with `n mod 840 ∉ {1, 121, 169, 289, 361, 529}` there are natural numbers
`1 ≤ x < y < z` with `4/n = 1/x + 1/y + 1/z` (Mordell, *Diophantine Equations*, 1969).

Method:
* `typeII_eq`, `typeI_eq`: the two classical parametric identities
  (`n + q = 4def`, resp. `nq + 1 = 4deg`, with `d + e = qt`).
* `splitD`: `1/b = 1/(b+1) + 1/(b(b+1))`, used for `n ≡ 2, 3 mod 4`.
* `scaleD`: a representation of `m` gives one of `mk`; base cases `n = 3, 4, 5, 7`.
* `treeD`: seven shapes cover every residue mod 840 coprime to 840 except the six
  Mordell classes, by splitting on residues mod 8, 3, 5 and 7.
-/

namespace ErdosStrausMordell

/-! ## Formal Conjectures form of `erdos_242`: distinct `1 ≤ x < y < z`, `n > 2`

The Formal Conjectures statement of Erdős Problem 242 asks for `1 ≤ x < y < z`.
Below, every representation is produced with strictly increasing denominators. -/

/-- `4/n = 1/x + 1/y + 1/z` with `1 ≤ x < y < z`. -/
@[expose] def RepD (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
    (4 : ℚ) / (n : ℚ) = 1 / (x : ℚ) + 1 / (y : ℚ) + 1 / (z : ℚ)

/-- The identity behind `typeII`, with the witnesses kept explicit. -/
theorem typeII_eq {n d e q f t : ℕ} (hn : 0 < n) (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (ht : 0 < t) (h1 : n + q = 4 * d * e * f) (h2 : d + e = q * t) :
    (4 : ℚ) / (n : ℚ) = 1 / ((d * e * f : ℕ) : ℚ) + 1 / ((n * d * f * t : ℕ) : ℚ) +
      1 / ((n * e * f * t : ℕ) : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hf' : (f : ℚ) ≠ 0 := by exact_mod_cast hf.ne'
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1' : (n : ℚ) + q = 4 * d * e * f := by exact_mod_cast h1
  have h2' : (d : ℚ) + e = q * t := by exact_mod_cast h2
  have hB : (n : ℚ) * d * e * f * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn' hd') he') hf') ht'
  push_cast
  have e1 : (1 : ℚ) / (d * e * f) = (n * t) / (n * d * e * f * t) := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hd' he') hf') hB]; ring
  have e2 : (1 : ℚ) / (n * d * f * t) = e / (n * d * e * f * t) := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hn' hd') hf') ht') hB]; ring
  have e3 : (1 : ℚ) / (n * e * f * t) = d / (n * d * e * f * t) := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hn' he') hf') ht') hB]; ring
  rw [e1, e2, e3, ← add_div, ← add_div, div_eq_div_iff hn' hB]
  linear_combination (-(n : ℚ) * t) * h1' + (-(n : ℚ)) * h2'

/-- The identity behind `typeI`, with the witnesses kept explicit. -/
theorem typeI_eq {n d e q g t : ℕ} (hn : 0 < n) (hd : 0 < d) (he : 0 < e) (hg : 0 < g)
    (ht : 0 < t) (h1 : n * q + 1 = 4 * d * e * g) (h2 : d + e = q * t) :
    (4 : ℚ) / (n : ℚ) = 1 / ((n * d * e * g : ℕ) : ℚ) + 1 / ((e * g * t : ℕ) : ℚ) +
      1 / ((d * g * t : ℕ) : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have he' : (e : ℚ) ≠ 0 := by exact_mod_cast he.ne'
  have hg' : (g : ℚ) ≠ 0 := by exact_mod_cast hg.ne'
  have ht' : (t : ℚ) ≠ 0 := by exact_mod_cast ht.ne'
  have h1' : (n : ℚ) * q + 1 = 4 * d * e * g := by exact_mod_cast h1
  have h2' : (d : ℚ) + e = q * t := by exact_mod_cast h2
  have hB : (n : ℚ) * d * e * g * t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hn' hd') he') hg') ht'
  push_cast
  have e1 : (1 : ℚ) / (n * d * e * g) = t / (n * d * e * g * t) := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hn' hd') he') hg') hB]; ring
  have e2 : (1 : ℚ) / (e * g * t) = (n * d) / (n * d * e * g * t) := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero he' hg') ht') hB]; ring
  have e3 : (1 : ℚ) / (d * g * t) = (n * e) / (n * d * e * g * t) := by
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hd' hg') ht') hB]; ring
  rw [e1, e2, e3, ← add_div, ← add_div, div_eq_div_iff hn' hB]
  linear_combination (-(n : ℚ) * t) * h1' + (-(n : ℚ) ^ 2) * h2'

/-- Splitting `1/b = 1/(b+1) + 1/(b(b+1))` turns a two-term representation into a
distinct three-term one. -/
theorem splitD {n a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : 2 ≤ b)
    (h : (4 : ℚ) / (n : ℚ) = 1 / (a : ℚ) + 1 / (b : ℚ)) : RepD n := by
  refine ⟨a, b + 1, b * (b + 1), ha, by omega, by nlinarith, ?_⟩
  have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
  have hb1 : (b : ℚ) + 1 ≠ 0 := by positivity
  have key : (1 : ℚ) / b = 1 / (b + 1) + 1 / (b * (b + 1)) := by
    rw [div_add_div _ _ hb1 (mul_ne_zero hb' hb1),
      div_eq_div_iff hb' (mul_ne_zero hb1 (mul_ne_zero hb' hb1))]
    ring
  push_cast
  rw [h, key]
  ring

/-- `n = 4k - 1`: `4/n = 1/k + 1/(nk)`. -/
theorem two_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (h : 4 * k = n + 1) :
    (4 : ℚ) / (n : ℚ) = 1 / (k : ℚ) + 1 / ((n * k : ℕ) : ℚ) := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have h' : (4 : ℚ) * k = n + 1 := by exact_mod_cast h
  push_cast
  rw [div_add_div _ _ hk' (mul_ne_zero hn' hk'),
    div_eq_div_iff hn' (mul_ne_zero hk' (mul_ne_zero hn' hk'))]
  linear_combination ((n : ℚ) * k) * h'

/-- `n = 2m`, `m = 2k - 1`: `4/n = 1/k + 1/(mk)`. -/
theorem two_eq_even {n m k : ℕ} (hm : 0 < m) (hk : 0 < k) (hn : n = 2 * m)
    (h : 2 * k = m + 1) :
    (4 : ℚ) / (n : ℚ) = 1 / (k : ℚ) + 1 / ((m * k : ℕ) : ℚ) := by
  subst hn
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have h2m : (2 : ℚ) * m ≠ 0 := mul_ne_zero two_ne_zero hm'
  have h' : (2 : ℚ) * k = m + 1 := by exact_mod_cast h
  push_cast
  rw [div_add_div _ _ hk' (mul_ne_zero hm' hk'),
    div_eq_div_iff h2m (mul_ne_zero hk' (mul_ne_zero hm' hk'))]
  linear_combination (2 * (m : ℚ) * k) * h'

theorem scaleD {m k : ℕ} (hk : 0 < k) (h : RepD m) : RepD (m * k) := by
  obtain ⟨x, y, z, hx, hxy, hyz, hxyz⟩ := h
  refine ⟨x * k, y * k, z * k, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  push_cast
  rw [← div_div, hxyz, add_div, add_div, div_div, div_div, div_div]

theorem of_dvdD {p n : ℕ} (hp : RepD p) (hdvd : p ∣ n) (hn : 0 < n) : RepD n := by
  obtain ⟨k, rfl⟩ := hdvd
  exact scaleD (Nat.pos_of_ne_zero (fun h0 => by simp [h0] at hn)) hp

theorem repD3 : RepD 3 := ⟨1, 4, 12, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem repD4 : RepD 4 := ⟨2, 3, 6, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem repD5 : RepD 5 := ⟨2, 4, 20, by norm_num, by norm_num, by norm_num, by norm_num⟩
theorem repD7 : RepD 7 := ⟨2, 15, 210, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem evenD (n : ℕ) (hn : 2 < n) (h : n % 4 = 2) : RepD n := by
  obtain ⟨m, hm⟩ : ∃ m, m = n / 2 := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = n / 4 + 1 := ⟨_, rfl⟩
  have hm3 : 3 ≤ m := by omega
  have hk1 : 1 ≤ k := by omega
  refine splitD (a := k) (b := m * k) hk1 (by nlinarith) (by nlinarith) ?_
  exact two_eq_even (by omega) (by omega) (by omega) (by omega)

theorem s1D (n : ℕ) (hn0 : 0 < n) (h : n % 4 = 3) : RepD n := by
  obtain ⟨k, hk⟩ : ∃ k, k = n / 4 + 1 := ⟨_, rfl⟩
  have hn3 : 3 ≤ n := by omega
  have hk1 : 1 ≤ k := by omega
  refine splitD (a := k) (b := n * k) hk1 (by nlinarith) (by nlinarith) ?_
  exact two_eq hn0 (by omega) (by omega)

theorem s2D (n : ℕ) (hn0 : 0 < n) (h : n % 8 = 5) : RepD n := by
  obtain ⟨f, hf⟩ : ∃ f, f = n / 8 + 1 := ⟨_, rfl⟩
  have h1 : n + 3 = 4 * 1 * 2 * f := by omega
  have hfp : 0 < f := by omega
  have hn : 5 ≤ n := by omega
  refine ⟨1 * 2 * f, n * 1 * f * 1, n * 2 * f * 1, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  exact typeII_eq (q := 3) hn0 (by norm_num) (by norm_num) hfp (by norm_num) h1 (by norm_num)

theorem s3D (n : ℕ) (hn0 : 0 < n) (h : n % 24 = 17) : RepD n := by
  obtain ⟨f, hf⟩ : ∃ f, f = n / 24 + 1 := ⟨_, rfl⟩
  have h1 : n + 7 = 4 * 1 * 6 * f := by omega
  have hfp : 0 < f := by omega
  have hn : 17 ≤ n := by omega
  refine ⟨1 * 6 * f, n * 1 * f * 1, n * 6 * f * 1, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  exact typeII_eq (q := 7) hn0 (by norm_num) (by norm_num) hfp (by norm_num) h1 (by norm_num)

theorem s4D (n : ℕ) (hn0 : 0 < n) (h : n % 20 = 17) : RepD n := by
  obtain ⟨f, hf⟩ : ∃ f, f = n / 20 + 1 := ⟨_, rfl⟩
  have h1 : n + 3 = 4 * 1 * 5 * f := by omega
  have hfp : 0 < f := by omega
  have hn : 17 ≤ n := by omega
  refine ⟨1 * 5 * f, n * 1 * f * 2, n * 5 * f * 2, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  exact typeII_eq (q := 3) hn0 (by norm_num) (by norm_num) hfp (by norm_num) h1 (by norm_num)

theorem s5D (n : ℕ) (hn0 : 0 < n) (h : n % 20 = 13) : RepD n := by
  obtain ⟨g, hg⟩ : ∃ g, g = 3 * (n / 20) + 2 := ⟨_, rfl⟩
  have h1 : n * 3 + 1 = 4 * 1 * 5 * g := by omega
  have hgp : 0 < g := by omega
  have hn : 13 ≤ n := by omega
  refine ⟨1 * g * 2, 5 * g * 2, n * 1 * 5 * g, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  rw [typeI_eq (d := 1) (e := 5) (q := 3) (g := g) (t := 2) hn0 (by norm_num) (by norm_num)
    hgp (by norm_num) h1 (by norm_num)]
  ring

theorem s6D (n : ℕ) (hn0 : 0 < n) (h : n % 56 = 41) : RepD n := by
  obtain ⟨f, hf⟩ : ∃ f, f = n / 56 + 1 := ⟨_, rfl⟩
  have h1 : n + 15 = 4 * 1 * 14 * f := by omega
  have hfp : 0 < f := by omega
  have hn : 41 ≤ n := by omega
  refine ⟨1 * 14 * f, n * 1 * f * 1, n * 14 * f * 1, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  exact typeII_eq (q := 15) hn0 (by norm_num) (by norm_num) hfp (by norm_num) h1 (by norm_num)

theorem s7D (n : ℕ) (hn0 : 0 < n) (h : n % 84 = 73) : RepD n := by
  obtain ⟨f, hf⟩ : ∃ f, f = n / 84 + 1 := ⟨_, rfl⟩
  have h1 : n + 11 = 4 * 1 * 21 * f := by omega
  have hfp : 0 < f := by omega
  have hn : 73 ≤ n := by omega
  refine ⟨1 * 21 * f, n * 1 * f * 2, n * 21 * f * 2, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  exact typeII_eq (q := 11) hn0 (by norm_num) (by norm_num) hfp (by norm_num) h1 (by norm_num)

theorem s8D (n : ℕ) (hn0 : 0 < n) (h : n % 84 = 61) : RepD n := by
  obtain ⟨g, hg⟩ : ∃ g, g = 11 * (n / 84) + 8 := ⟨_, rfl⟩
  have h1 : n * 11 + 1 = 4 * 1 * 21 * g := by omega
  have hgp : 0 < g := by omega
  have hn : 61 ≤ n := by omega
  refine ⟨1 * g * 2, 21 * g * 2, n * 1 * 21 * g, by nlinarith, by nlinarith, by nlinarith, ?_⟩
  rw [typeI_eq (d := 1) (e := 21) (q := 11) (g := g) (t := 2) hn0 (by norm_num) (by norm_num)
    hgp (by norm_num) h1 (by norm_num)]
  ring

theorem treeD (n : ℕ) (hn0 : 0 < n)
    (a : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7)
    (b : n % 3 = 1 ∨ n % 3 = 2)
    (c : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4)
    (hh : n % 8 = 1 → n % 3 = 1 → (n % 5 = 1 ∨ n % 5 = 4) →
      (n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6)) : RepD n := by
  rcases a with a | a | a | a
  · rcases b with b | b
    · rcases c with c | c | c | c
      · rcases hh a b (Or.inl c) with d | d | d
        · exact s7D n hn0 (by clear hh; omega)
        · exact s8D n hn0 (by clear hh; omega)
        · exact s6D n hn0 (by clear hh; omega)
      · exact s4D n hn0 (by clear hh; omega)
      · exact s5D n hn0 (by clear hh; omega)
      · rcases hh a b (Or.inr c) with d | d | d
        · exact s7D n hn0 (by clear hh; omega)
        · exact s8D n hn0 (by clear hh; omega)
        · exact s6D n hn0 (by clear hh; omega)
    · exact s3D n hn0 (by clear hh; omega)
  · exact s1D n hn0 (by clear hh; omega)
  · exact s2D n hn0 (by clear hh; omega)
  · exact s1D n hn0 (by clear hh; omega)

/-- Mordell's theorem with distinct, increasing denominators, for every `n > 2`
outside the six classes mod 840. -/
theorem mordellD (n : ℕ) (hn : 2 < n)
    (hhard : n % 840 ≠ 1 ∧ n % 840 ≠ 121 ∧ n % 840 ≠ 169 ∧ n % 840 ≠ 289 ∧
      n % 840 ≠ 361 ∧ n % 840 ≠ 529) : RepD n := by
  have hn0 : 0 < n := by omega
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hhard
  by_cases h4 : 4 ∣ n
  · exact of_dvdD repD4 h4 hn0
  by_cases h2 : 2 ∣ n
  · exact evenD n hn (by clear k1 k2 k3 k4 k5 k6; omega)
  by_cases h3 : 3 ∣ n
  · exact of_dvdD repD3 h3 hn0
  by_cases h5 : 5 ∣ n
  · exact of_dvdD repD5 h5 hn0
  by_cases h7 : 7 ∣ n
  · exact of_dvdD repD7 h7 hn0
  clear h4
  have a : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by
    clear k1 k2 k3 k4 k5 k6 h3 h5 h7; omega
  have b : n % 3 = 1 ∨ n % 3 = 2 := by
    clear k1 k2 k3 k4 k5 k6 h2 h5 h7; omega
  have c : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by
    clear k1 k2 k3 k4 k5 k6 h2 h3 h7; omega
  have d : n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 3 ∨ n % 7 = 4 ∨ n % 7 = 5 ∨ n % 7 = 6 := by
    clear k1 k2 k3 k4 k5 k6 h2 h3 h5; omega
  clear h2 h3 h5 h7
  refine treeD n hn0 a b c ?_
  intro a1 b1 c1
  clear a b c
  rcases c1 with c1 | c1 <;> rcases d with d | d | d | d | d | d
  · exact absurd (show n % 840 = 1 by clear k1 k2 k3 k4 k5 k6; omega) k1
  · exact absurd (show n % 840 = 121 by clear k1 k2 k3 k4 k5 k6; omega) k2
  · exact Or.inl d
  · exact absurd (show n % 840 = 361 by clear k1 k2 k3 k4 k5 k6; omega) k5
  · exact Or.inr (Or.inl d)
  · exact Or.inr (Or.inr d)
  · exact absurd (show n % 840 = 169 by clear k1 k2 k3 k4 k5 k6; omega) k3
  · exact absurd (show n % 840 = 289 by clear k1 k2 k3 k4 k5 k6; omega) k4
  · exact Or.inl d
  · exact absurd (show n % 840 = 529 by clear k1 k2 k3 k4 k5 k6; omega) k6
  · exact Or.inr (Or.inl d)
  · exact Or.inr (Or.inr d)

/-- Mordell's theorem in the form of the Formal Conjectures statement
`Erdos242.erdos_242.variants.mordell`. -/
theorem mordell_distinct (n : ℕ) (hn : 2 < n)
    (h : n % 840 ∉ ({1, 121, 169, 289, 361, 529} : Finset ℕ)) :
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧
      (4 / n : ℚ) = 1 / x + 1 / y + 1 / z := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
  exact mordellD n hn h

end ErdosStrausMordell
