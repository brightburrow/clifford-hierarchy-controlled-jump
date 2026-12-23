# Sharp Controlled-Jump Phase Transition and Linear Pauli Periodicity in the Qubit Clifford Hierarchy

**BrightBurrow Labs** — [brightburrowlabs.com](https://brightburrowlabs.com) | [research@brightburrowlabs.com](mailto:research@brightburrowlabs.com)

Affirmative resolution of **Open Problem 2** (linear Pauli periodicity at level 3), cubic-degree $`\Omega(n)`$ progress on **Open Problem 3** (QIQCOP [`op_422d240a5f2cb7da`](https://qiqc-op.com/problem/op_422d240a5f2cb7da/)), and a sharp, strictly phase-normalized boundedness phase transition for **Open Problem 1** (QIQCOP [`op_e432fc5ff73e63be`](https://qiqc-op.com/problem/op_e432fc5ff73e63be/)) of Y. Xu and X. Wang, *Controlled jump in the Clifford hierarchy* ([arXiv:2602.22201](https://arxiv.org/abs/2602.22201), 2026; see also [arXiv:2606.27358](https://arxiv.org/abs/2606.27358)), with standalone machine-checked **Lean 4 (`v4.33.1`)** proofs (zero Mathlib, zero `sorry`, zero `native_decide`) and an independent strict Python verification suite.

> **Note on prior concurrent work:** Seven days prior to our `v1.0.0` release, L. Eriksson ([doi:10.5281/zenodo.25292329](https://doi.org/10.5281/zenodo.25292329), 16 Dec 2026) independently established the boundedness phase transition of Open Problem 1, the exact single-qubit ceiling $`L(1,k,m) = \max(k+1,m+2)`$, and the Sylow-2 resolution of the HRT26 $`C(U_k)`$ dichotomy. Our distinct contributions are: (1) the first affirmative resolution of **Open Problem 2** ($`m_{\max}^{\mathrm{perm}}(n,3) = \Theta(n)`$ via closed-form Toffoli-depth-1 circuits $`U_M`$ on $`< 9M`$ qubits, beating Cliffords from $`n=16`$ and cutting catalyzed $`Z^{1/2^M}`$ qubit overhead inside $`\mathcal{C}_\infty`$ from exponential to linear); (2) cubic-degree permutations $`C(U_M), C(U_M)^{-1}`$ at linear level $`\Omega(n)`$ for **Open Problem 3**; (3) a half-size ($`r+1`$ vs. $`2r+1`$) dihedral family $`V_r`$ and pure-permutation tensor lift $`V_r \otimes W_m`$ proving unboundedness for all $`k \ge 3, m \ge 2`$ under **both strict and phase-normalized periodicity**; and (4) exact Lean-certified divided-power periodicities $`m(U_k)`$ for $`1 \le k \le 20`$.

- **Archival Preprint (Zenodo Concept DOI — always latest version):** [doi:10.5281/zenodo.25560102](https://doi.org/10.5281/zenodo.25560102) (`v1.1.0`: [doi:10.5281/zenodo.25570366](https://doi.org/10.5281/zenodo.25570366); `v1.0.0`: [doi:10.5281/zenodo.25560103](https://doi.org/10.5281/zenodo.25560103))
- **Manuscript:** [`paper/main.pdf`](paper/main.pdf) ([`paper/main.tex`](paper/main.tex), compiled with zero warnings)
- **Lean 4 Proofs:** [`lean/`](lean/) (6 standalone modules, master axiom audit in [`lean/MainTheorems.lean`](lean/MainTheorems.lean))
- **Verification Script:** [`verify.sh`](verify.sh) and [`scripts/verify_all.py`](scripts/verify_all.py)

---

## Summary of Main Results

Let $`\mathcal{P}_n = \{\omega P_1 \otimes \cdots \otimes P_n : \omega \in \{\pm 1, \pm i\},\, P_j \in \{I,X,Y,Z\}\}`$ denote the $`n`$-qubit Pauli group, $`\mathcal{C}_k(n)`$ the $`k`$-th level of the qubit Clifford hierarchy, $`\ell_n(V) := \min\{k \ge 1 : V \in \mathcal{C}_k(n)\}`$, and $`m(U) := \min\{t \ge 0 : U^{2^t} \in \mathcal{P}_n\}`$ the Pauli periodicity of $`U`$. Define the controlled-jump ceiling:

```math
L(n,k,m) := \max\bigl\{\ell_{n+1}(CU) : U \in \mathcal{C}_k(n),\; m(U) = m,\; CU \in \mathcal{C}_\infty(n+1)\bigr\}.
```

### 1. Exact Collapse at $`m = 1`$ (Theorem 1 — Bounded Regime of Open Problem 1)

For every $`k \ge 2`$, every $`n \ge 1`$, and every unitary $`U \in \mathcal{C}_k(n)`$ satisfying $`U^2 \in \mathcal{P}_n`$ (strictly, with phase in $`\{\pm 1, \pm i\}`$), we have $`CU \in \mathcal{C}_{k+1}(n+1)`$. This upper bound is attained for every $`k \ge 2`$ and $`n \ge 1`$ by $`U_k^{(1)} \otimes I_{n-1}`$ where $`U_k^{(1)} = e^{-i\pi/2^k} X Z^{1/2^{k-1}} \in \mathcal{C}_k(1)`$:

```math
L(n, k, 1) = k + 1 \qquad \text{for all } k \ge 2,\; n \ge 1.
```

### 2. Sharp Unboundedness for All $`k \ge 3, m \ge 2`$ (Theorem 2 — Complete Phase Diagram)

For every $`k \ge 3`$ and every $`m \ge 2`$, $`L(n,k,m)`$ diverges to $`+\infty`$ as $`n \to \infty`$:

- At $`k = 3, m = 2`$, an explicit depth-3 dihedral permutation family $`V_r = (X_0 \otimes B)\,\mathrm{ctrl}_0(J_1) \in \mathcal{C}_3(r+1) \setminus \mathcal{C}_2(r+1)`$ ($`r \ge 3`$) satisfies $`V_r^4 = I`$, $`V_r^2 \notin \mathcal{P}_{r+1}`$ (so $`m(V_r) = 2`$ both strictly and modulo global phase), $`C(V_r) \in \mathcal{C}_\infty(r+2)`$, and $`\ell_{r+2}(C(V_r)) \ge \lceil \log_2 r \rceil + 3 \to \infty`$.
- Tensoring with pure permutations $`W_m \in \mathcal{C}_3(n_m)`$ of exact Pauli periodicity $`m`$ extends this unboundedness to every $`k \ge 3, m \ge 2`$ (both strictly and modulo global phase), via the Tensor-Factor Descent Lemma ($`A \otimes B \in \mathcal{C}_r \Rightarrow A \in \mathcal{C}_r`$ for $`r \ge 2`$).
- Even at $`n = 2`$ target qubits, $`\widetilde{V}^{(k)} = e^{-i\pi/2^k}(X_0 \otimes Z^{1/2^{k-1}})\mathrm{CNOT}_{0\to 1} \in \mathcal{C}_k(2)`$ satisfies $`m = 2`$ and exact level $`\ell_3(C(\widetilde{V}^{(k)})) = k + 2 > k + 1`$ for every $`k \ge 3`$.

| Regime | $`L(n, k, m)`$ | Status | Source |
| :--- | :--- | :--- | :--- |
| $`m = 0`$ ($`k \ge 1`$) | $`2`$ | Bounded (exact) | Controlled Pauli |
| $`k = 2,\; m \ge 1`$ | $`m + 2`$ | Bounded (exact) | Xu & Wang (2026) |
| $`k \ge 3,\; m = 1`$ | $`k + 1`$ | **Bounded (exact)** | **Theorem 1** |
| $`k \ge 3,\; m \ge 2`$ | $`\to +\infty`$ as $`n \to \infty`$ | **Unbounded** | **Theorem 2** |

![Complete Boundedness Phase Diagram](figures/fig1_phase_diagram.png)

### 3. Constructive Nilpotency Criterion and Resolution of the HRT26 Dichotomy (Theorem 3)

Any subgroup $`H \le U(2^n)`$ containing $`\mathcal{P}_n`$ with a finite ascending central series of length $`c`$ satisfies $`H \subseteq \mathcal{C}_{c+1}(n) \subseteq \mathcal{C}_\infty(n)`$. Constructing an explicit $`2^n`$-step invariant filtration on $`\mathbb{F}_2^{\mathbb{F}_2^n}`$ for the strictly lower-unitriangular permutation group $`\mathcal{T}_n`$ proves that the signed group $`\mathcal{G}_n = C_4 \times (\mathbb{F}_2^{\mathbb{F}_2^n} \rtimes \mathcal{T}_n)`$ lies inside $`\mathcal{C}_{2^{n+1}+1}(n) \subseteq \mathcal{C}_\infty(n)`$. Consequently, every $`\pi \in \mathcal{T}_n`$ satisfies $`U_\pi \in \mathcal{C}_\infty(n)`$ and $`C(U_\pi) \in \mathcal{C}_\infty(n+1)`$.

In particular, every He–Robitaille–Tan staircase gate $`U_k \in \mathcal{C}_3(2^k - 1)`$ ($`k \ge 3`$) lies in $`\mathcal{T}_{2^k - 1}`$, resolving the dichotomy noted in `op_e432fc5ff73e63be`:

```math
C(U_k) \in \mathcal{C}_\infty(2^k) \qquad \text{and} \qquad \ell_{2^k}(C(U_k)) \ge k + 2 \qquad (\forall\, k \ge 3).
```

We also compute and formalize the exact divided-power periodicities of $`U_k`$ for $`1 \le k \le 20`$: $`m(U_1)=0`$, $`m(U_2)=1`$, $`m(U_{3..5})=2`$, $`m(U_{6..13})=3`$, $`m(U_{14..20})=4`$.

### 4. Closed-Form Linear Pauli Periodicity at Level 3 (Theorem 4 — Open Problem 2)

For every integer $`M \ge 4`$, let $`r(M) := \min\{r \ge 3 : 2^{r-2} \ge M - r + 1\}`$. We construct an explicit zero-search bipartite strictly lower-unitriangular circuit $`U_M = \phi_M \circ \mu_M \in \mathcal{C}_3(n_M) \cap \mathcal{T}_{n_M}`$ on $`n_M \le 9M - 9r(M) + 7 < 9M`$ qubits using $`K_M = 2^{r(M)-2} + 2(M - r(M)) < 4M`$ commuting Toffoli gates followed by a depth-2 Clifford layer, achieving:

- Exact Pauli periodicity $`m(U_M) = M + 1`$ (global $`U_M^{2^{M+1}} = I`$ via Lucas's theorem mod 2, and $`U_M^{2^M} \notin \mathcal{P}_{n_M}`$ even modulo global phase);
- $`C(U_M) \in \mathcal{C}_\infty(n_M + 1)`$ and $`\ell_{n_M+1}(C(U_M)) \ge M + 3 > n_M / 9 + 2`$;
- Asymptotically optimal $`m_{\max}^{\mathrm{perm}}(n, 3) = \Theta(n)`$ ($`n/9 + 2 < m_{\max}^{\mathrm{perm}}(n, 3) \le n`$ for all $`n \ge 11`$), strictly outperforming Xu & Wang's optimal Clifford ceiling $`\lceil \log_2(2n)\rceil`$ starting at **$`n = 16`$ qubits** ($`M = 5`$: $`m(U_5) = 6 > 5`$, $`\ell_{17}(C(U_5)) \ge 8 > 7`$);
- Exponential reduction in target qubit overhead for catalyzed logical phase gates $`Z^{1/2^M}`$ inside $`\mathcal{C}_\infty`$ from $`n \ge 2^{M-2} + 1`$ (Clifford targets) to $`n_M < 9M`$ with $`O(M)`$ exact Clifford+$`T`$ gates;
- Connection to Open Problem 3 (`op_422d240a5f2cb7da`): both $`C(U_M)`$ and $`C(U_M)^{-1}`$ have coordinate degree 3 yet achieve linear hierarchy level $`\Omega(n_M)`$.

| $`M`$ | $`r(M)`$ | Toffolis $`K_M`$ | Qubits $`n_M`$ | Exact $`m(U_M)`$ | Clifford $`\max m(n_M)`$ | Clifford $`n`$ for $`Z^{1/2^M}`$ |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 4 | 3 | 4 | 11 | 5 | 5 | 5 |
| 5 | 4 | 6 | **16** | **6** | 5 | 9 |
| 6 | 4 | 8 | 21 | **7** | 6 | 17 |
| 7 | 4 | 10 | 25 | **8** | 6 | 33 |
| 8 | 5 | 14 | 34 | **9** | 7 | 65 |
| 15 | 6 | 34 | 80 | **16** | 8 | 8,193 |
| 40 | 8 | 128 | 257 | **41** | 10 | $`2.75 \times 10^{11}`$ |
| 50 | 8 | 148 | 341 | **51** | 10 | $`2.81 \times 10^{14}`$ |
| 100 | 9 | 310 | 714 | **101** | 11 | $`3.17 \times 10^{29}`$ |

![Exponential Scaling Breakthrough](figures/fig2_scaling_breakthrough.png)

![Circuit Constructions](figures/fig3_constructions.png)

---

## Standalone Lean 4 Formalization Inventory

All 6 files in [`lean/`](lean/) compile under standalone **Lean 4 (`v4.33.1`)** with zero external dependencies (zero Mathlib), zero `sorryAx`, and zero `native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler`).

| Module | Key Certified Theorems | Formalized Content | Axioms |
| :--- | :--- | :--- | :--- |
| [`lean/AbstractHierarchy.lean`](lean/AbstractHierarchy.lean) | `controlled_collapse_m1`, `ascending_central_series_in_ch`, `tensor_factor_descent` | $`L(n,k,1) \le k+1`$, ascending central series $`\Rightarrow \mathcal{C}_\infty`$, tensor-factor descent | `propext` |
| [`lean/UnitriangularGroup.lean`](lean/UnitriangularGroup.lean) | `inFilt_act_and_diff`, `ztperm_series`, `signed_unitri_in_hierarchy`, `controlled_unitri_in_hierarchy` | $`2^n`$-step filtration on $`\mathcal{T}_n`$, $`\mathcal{G}_n \subseteq \mathcal{C}_{2^{n+1}+1}(n)`$, $`C(\pi) \in \mathcal{C}_\infty(n+1)`$ | `propext`, `Quot.sound` |
| [`lean/DihedralUnbounded.lean`](lean/DihedralUnbounded.lean) | `matJ1_sq`, `matJ2_sq`, `dihedral_AB`, `dihedral_BA_sq`, `matB_pow2_eq_id_iff`, `matB2_pow2_eq_id_iff` | Exact dihedral involution identities and $`B^{2^t} = I \iff r \le 2^t`$ for all $`r \ge 1`$ | `propext`, `Classical.choice`, `Quot.sound` |
| [`lean/MahlerLinearC3.lean`](lean/MahlerLinearC3.lean) | `lucas_mod2`, `lucas_disjoint_sum`, `mahler_integrate_*`, `mahler_product_disjoint`, `evalMahler_periodic`, `non_pauli_shift_at_pow2`, `linear_qubit_bound`, `mahler_linear_chain_valid` | Full Lucas mod 2, exact Mahler dynamics, non-Pauli lower bound at $`2^M`$, and validity + $`n_M < 9M`$ for all $`M \ge 4`$ | `propext`, `Classical.choice`, `Quot.sound` |
| [`lean/HRT26_DividedPowers.lean`](lean/HRT26_DividedPowers.lean) | `hrt26_m_exact_k1_to_20` | Exact divided-power periodicities $`m(U_k)`$ for all $`1 \le k \le 20`$ | `propext` |
| [`lean/MainTheorems.lean`](lean/MainTheorems.lean) | Master `#check` & `#print axioms` audit | Confirms all core theorems depend solely on standard Lean core axioms | Audited |

---

## Reproducing All Results End-to-End

Run the single verification entry point from the repository root:

```bash
./verify.sh
```

(Pass `PYTHON_BIN=/path/to/python` if `numpy` and `matplotlib` are installed in a virtual environment.)

`verify.sh` performs four checks in order:
1. Compiles all 5 standalone Lean 4 modules (`v4.33.1`) and runs the master axiom audit in `lean/MainTheorems.lean`, aborting on any warning, error, `sorryAx`, `ofReduceBool`, or `Lean.trustCompiler`.
2. Runs `scripts/verify_all.py` under `python -W error` (dense matrix strict-phase checks of Theorem 1, $`\mathbb{F}_2`$ orders and exact all-Pauli checks of $`V_r`$ and $`\widetilde{V}^{(k)}`$, combinatorial validation of $`U_M`$ for $`M = 4..2000`$, bit-level circuit simulations for $`M = 4..8`$ including the $`n = 16`$ crossover and catalyzed eigenstates, and HRT26 7- and 15-qubit checks).
3. Regenerates all three figures (`figures/fig1_phase_diagram.{png,pdf}`, `figures/fig2_scaling_breakthrough.{png,pdf}`, `figures/fig3_constructions.{png,pdf}`) under `python -W error`.
4. Recompiles `paper/main.tex` to `paper/main.pdf` via `tectonic` (if installed).

Checksums of all tracked source files, figures, and compiled manuscript are recorded in [`SHA256SUMS.txt`](SHA256SUMS.txt) and can be verified via `shasum -a 256 -c SHA256SUMS.txt`.

---

## License

MIT License — see [`LICENSE`](LICENSE).
