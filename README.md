# Erdős–Straus outside Mordell's classes (Lean 4)

A complete Lean 4 / Mathlib proof of Mordell's 1969 theorem on the Erdős–Straus
conjecture (Erdős Problem 242): for every `n > 2` with
`n mod 840 ∉ {1, 121, 169, 289, 361, 529}` there are natural numbers `1 ≤ x < y < z`
with `4/n = 1/x + 1/y + 1/z`.

- `Challenge.lean` — the advertised statement (one `sorry`), identical to the
  Formal Conjectures variant `Erdos242.erdos_242.variants.mordell`
  (proposed in google-deepmind/formal-conjectures#8774).
- `Solution.lean` — the same declaration, proved.
- `ErdosStrausMordell/Basic.lean` — the proof development.
- `comparator.json`, `formalization.yaml` — Palomar metadata.

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

## Building

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

This repository follows the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate)
and is intended for submission through the Palomar form at
https://submit.palomar-registry.org/.

Licensed under the Apache License 2.0.
