# Erdős Problem 790 — Sum-Free Subsets Lower Bound (Lean 4)

Self-contained Lean 4 formalization of two solved statements from **Erdős Problem 790** in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/790.lean) (upstream reference commit `d3dbc6f0a6e87ee69238d653b045db30ca5a6c63`), formalized by **Gemini Neon**.

## Target Theorems

Let $l(n)$ be the largest integer $k$ such that every set $A \subset \mathbb{Z}$ of size $n$ contains a subset $B \subseteq A$ of size at least $k$ with no element equal to the sum of two or more distinct other elements of $B$.

1. `Erdos790.erdos_790.parts.ii`:
   $$\lim_{n \to \infty} \frac{l(n)}{\sqrt{n}} = \infty.$$
2. `Erdos790.erdos_790.variants.lower_bound` (Choi–Komlós–Szemerédi 1975):
   $$\sqrt{\frac{n \log n}{\log\log n}} = O(l(n)).$$

## Proof Overview

We prove the stronger bound $l(n) \gg n / (\log n)^2$ following Samuel Korsky's elementary probabilistic argument (2026), which immediately implies both `erdos_790.parts.ii` and `erdos_790.variants.lower_bound`:

1. **Sign reduction**: Pass to the larger of $A \cap \mathbb{Z}_{>0}$ or $(-A) \cap \mathbb{Z}_{>0}$ to obtain a positive integer subset of size $m \ge \lfloor (n - 1) / 2 \rfloor$.
2. **Binary index cuts**: Order the positive elements as $a_0 < \dots < a_{m-1}$ and attach to each index $i$ its value $a_i$ together with the distance $|a_i - c(i / 2^{r+1}, r)|$ to the midpoint cut $c(q, r) = (a_{M-1} + a_M)/2$ ($M = q \cdot 2^{r+1} + 2^r < m$) for each bit position $r < \lfloor \log_2 m \rfloor + 1$. Any two distinct elements $a_i < a_j$ are separated at the most significant bit where $i$ and $j$ differ, yielding a distance $\delta \in [(a_j - a_i)/2, a_j - a_i]$.
3. **Dyadic bin forbidding**: Partition positive integers into dyadic bins $j = \lfloor \log_2 x \rfloor$. For each element and each associated distance $\delta$, forbid every other bin $j$ with $\delta / (4m) < 2^j \le 2\delta$. Each element forbids at most $D = (\lfloor \log_2 m \rfloor + 2)(\lfloor \log_2 m \rfloor + 4)$ bins.
4. **Weighted powerset expectation**: Over all subsets $S$ of occupied bins weighted by $p^{|S|}(1 - p)^{|U| - |S|}$ with $p = 1 / (2D)$, each element is retained (its own bin selected, none of its forbidden bins selected) with weight $p(1 - p)^{|F|} \ge 1/(4D)$. Averaging produces a subset $S$ retaining at least $m / (4D)$ elements, which is unconditionally `DistinctSubsetSumFree`.
5. **Asymptotics**: Combining $l(n) \ge \lfloor m / (4D) \rfloor$ with elementary logarithmic growth bounds yields both `erdos_790.parts.ii` and `erdos_790.variants.lower_bound`.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `[propext, Classical.choice, Quot.sound]` only (0 `sorry`, 0 warnings)
- **Author / Maintainer**: 洪浩淼 (Hong Haomiao) (`@dumbjack`)
- **Formalized by**: Gemini Neon
- **Original Authors**: S. L. G. Choi, János Komlós, Endre Szemerédi (1975); Samuel Korsky (2026)
- **License**: Apache-2.0
