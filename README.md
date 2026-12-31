# Erdős–Straus outside Mordell's classes (Lean 4)

A complete Lean 4 / Mathlib proof of Mordell's 1969 theorem on the Erdős–Straus
conjecture (Erdős Problem 242): for every `n > 2` with
`n mod 840 ∉ {1, 121, 169, 289, 361, 529}` there are natural numbers `1 ≤ x < y < z`
with `4/n = 1/x + 1/y + 1/z`.

- `Challenge.lean` — the advertised statement (one `sorry`), identical to the
  Formal Conjectures variant `Erdos242.erdos_242.variants.mordell`
  (added in google-deepmind/formal-conjectures#8774, merged 22 December 2026).
- `Solution.lean` — the same declaration, proved.
- `ErdosStrausMordell/Basic.lean` — the proof development.
- `comparator.json`, `formalization.yaml` — Palomar metadata.

`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

## The result in plain language

Erdős and Straus conjectured (1948) that for every integer `n > 2` the fraction `4/n` is a sum of
three unit fractions with distinct denominators. The conjecture is open. Mordell
(*Diophantine Equations*, 1969) showed that it holds unless `n` is congruent to one of
`1, 121, 169, 289, 361, 529` modulo `840` (the squares mod 840 that are coprime to 840).

The single compared declaration, `ErdosStrausMordell.erdos_242_variants_mordell`, says exactly this:
if `n > 2` and `n % 840` is not one of those six residues, then there are natural numbers
`1 ≤ x < y < z` with `4/n = 1/x + 1/y + 1/z` in `ℚ`. Its statement is character for character the
variant in the Formal Conjectures file of Erdős Problem 242.

**Limitations.** Nothing is claimed about the six exceptional classes, so the conjecture itself is not
addressed. Mordell's result is often stated for primes; the formal statement covers all `n > 2`
outside the six classes, which implies the prime case. Only the axioms `propext`,
`Classical.choice` and `Quot.sound` are used.

## How the proof works

1. Two classical parametric identities (`typeII_eq`, `typeI_eq`): if `n + q = 4def` (resp.
   `nq + 1 = 4deg`) and `d + e = qt`, explicit `x, y, z` satisfy `4/n = 1/x + 1/y + 1/z`.
2. For `n ≡ 3 mod 4` and `n ≡ 2 mod 4` a two-term identity is split using
   `1/b = 1/(b+1) + 1/(b(b+1))` (`splitD`), so the denominators are distinct.
3. Multiples of 3, 4, 5, 7 follow by scaling (`scaleD`) from explicit representations of 4/3, 4/4,
   4/5 and 4/7.
4. For `n` coprime to 840, a case split on `n` mod 8, 3, 5 and 7 (`treeD`) shows that the splitting case
   (`n ≡ 3 mod 4`) and seven parametric shapes (moduli 8, 24, 20, 20, 56, 84, 84) cover every class
   except Mordell's six.

## Sources, prior work and provenance

- Source: L. J. Mordell, *Diophantine Equations*, Academic Press, 1969 (the result formalised).
- Background: Erdős Problem #242, https://www.erdosproblems.com/242; the Formal Conjectures statement
  of the problem (google-deepmind/formal-conjectures).
- Prior formalisations: we are not aware of an earlier Lean formalisation of Mordell's full
  congruence result, but have not done a systematic search, so novelty of the formalisation is
  not claimed.
- Authorship and process: Leon DeNardo (Project Threefold). The Lean code and statement were drafted
  by an AI agent (Claude Opus 5.5, Anthropic) and compiled and reviewed by the author; see the
  `automation` and `review` sections of `formalization.yaml`. No external human review yet.
- Licence: Apache License 2.0.

## Building

```text
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

This repository follows the [Palomar template](https://github.com/PalomarRegistry/PalomarTemplate)
and is registered on Palomar, through the form at https://submit.palomar-registry.org/, as
[PALOMAR-2026-12-24-000089](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000089)
(24 December 2026).

Licensed under the Apache License 2.0.
