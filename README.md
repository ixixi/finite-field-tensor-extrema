# Sharp Occupancy Bounds for Permutation Arrays and Tensor Families with a Common Block

Yuri Odagiri · Preprint · 26 December 2026

[Read the paper](paper/main.pdf) · [TeX source with figures](paper/main.tex) · [Lean declarations and axiom checks](checks/Verify.lean)

[Version DOI 10.5281/zenodo.25648259](https://doi.org/10.5281/zenodo.25648259) · The preprint and its TeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

In a completed tensor family over a field of order $q$, each class of invertible matrices adds $q-1$ points. A permutation records which pairs of directions the class forbids. Each newly occupied cell beyond the first graph costs a fixed number of simple points, so the overlap between permutations controls the size of the family.

How many permutations can a small set of cells support? Consider $t$ permutations of $q+1$ symbols, with $q\ge 2$ an integer, such that any two distinct members agree in at most two places. Write the number of cells in the union of their graphs as $q+1+h$. Put $Q=q(q+1)$ and $\mu=\max\{2,q-1\}$. For $t\ge 2$ we prove

$$ (Q-\mu)(t-2)\le (q^3-q-2)(h-\mu). $$

Equality holds precisely at $(h,t)=(\mu,2)$ and $(Q,q^3-q)$. For all $t\ge 1$ the bound becomes $Q(t-1)\le (q^3-q-1)h$, with the left endpoint replaced by $(0,1)$. Projectivities realize all three endpoints over every finite field.

For the application, fix an origin and coordinates in a tensor space over a finite field of order $q$. We consider sets with pairwise differences of tensor rank at most two that lie in no translate of the simple cone. Every nonsimple point relative to the origin must lie in one prescribed $2\times 2$ matrix block. We determine the maximum size and classify all maximizers under these hypotheses.

Suppose at least one factor beyond the first two has dimension at least two. Write $E$ for the maximum in Theorem 1.3 and $B=\sum_i(q^{n_i}-q)$ for the sum over those remaining factors, of dimensions $n_i$. The largest size outside all maximizers, meaning that no maximizer contains the set, is

$$ E_2=E-\mu B+(q-1). $$

Theorem 1.4 gives a sharp stability result. It classifies the exceptional families of size $E_2$ and shows that every admissible set with at least $E_2+1$ points lies in a unique maximizer for the fixed origin and coordinates. For three two-dimensional factors over the binary field, the maximum is 23, the threshold is 21 and a 20-point example attains the exceptional maximum.

## Comparing two constructions

For three factors of the same dimension $m\ge 2$, the nonlinear maximizers have size $E=(q+1)(q+2)q^m-2q^2(q+1)-1$. A linear space $V$ obtained by varying just two columns in one slice has size $q^{2m}$. Both constructions are noncentral and have rank diameter at most two.

Theorem 7.4 shows that $E$ is larger exactly when $m=2$ or $(q,m)=(2,3)$. In every other case $V$ is larger. Theorem 7.5 tests the common block condition independently. In general dimensions, some choice of origin and coordinates works for $V$ exactly when the first factor has dimension two.

| Three equal factors over the binary field | Block maximum | Size of $V$ | Does $V$ admit a common block? |
| --- | ---: | ---: | --- |
| Dimension 2 | 23 | 16 | Yes |
| Dimension 3 | 71 | 64 | No |
| Dimension 4 | 167 | 256 | No |

The unrestricted extremal problem remains outside the scope of this paper.

## Proof map

All declarations are in the namespace `FiniteFieldTensorExtrema`.

| Topic | Lean files | Main declarations |
| --- | --- | --- |
| At least two permutations | [Second](FiniteFieldTensorExtrema/Second.lean), [BinaryLine](FiniteFieldTensorExtrema/BinaryLine.lean), [Multiple](FiniteFieldTensorExtrema/Multiple.lean) | `second_line`, `binary_line`, `multiple_line` |
| Both endpoints | [Pairs](FiniteFieldTensorExtrema/Pairs.lean), [Sharpness](FiniteFieldTensorExtrema/Sharpness.lean) | `minimum_pair`, `sharp_example` |
| Weighted count and equality | [Incidence](FiniteFieldTensorExtrema/Incidence.lean), [Sharpness](FiniteFieldTensorExtrema/Sharpness.lean) | `sharp_graph`, `graph_ceiling`, `sharp_example` |
| Compatible simple points | [Completion](FiniteFieldTensorExtrema/Completion.lean), [Pencil](FiniteFieldTensorExtrema/Pencil.lean) | `single_compatible`, `compatible_iff`, `leaf_two` |
| Exact sizes and completion | [Counting](FiniteFieldTensorExtrema/Counting.lean), [Local](FiniteFieldTensorExtrema/Local.lean) | `count_completion`, `local_cover` |
| Extremal families | [SharpLocal](FiniteFieldTensorExtrema/SharpLocal.lean), [Transport](FiniteFieldTensorExtrema/Transport.lean) | `Chart.single_case`, `Chart.all_case`, `Chart.construction` |
| Coordinates and stability | [Coordinates](FiniteFieldTensorExtrema/Coordinates.lean), [Rigidity](FiniteFieldTensorExtrema/Rigidity.lean) | `Chart.deficit`, `Chart.stability` |
| Two or more labels | [PairBounds](FiniteFieldTensorExtrema/PairBounds.lean), [Multiple](FiniteFieldTensorExtrema/Multiple.lean) | `Chart.multiple_deficit`, `Chart.multiple_max` |
| Exact containment threshold | [Containment](FiniteFieldTensorExtrema/Containment.lean), [Multiple](FiniteFieldTensorExtrema/Multiple.lean) | `Chart.pair_example`, `Chart.unique_iff`, `Chart.exact_threshold` |
| Binary case and scope | [Boundary](FiniteFieldTensorExtrema/Boundary.lean), [Linear](FiniteFieldTensorExtrema/Linear.lean) | `binary_boundary`, `binary_twenty`, `linear_outside` |
| Empty product and nonlinearity | [MatrixCase](FiniteFieldTensorExtrema/MatrixCase.lean), [Nonlinear](FiniteFieldTensorExtrema/Nonlinear.lean) | `empty_simple`, `Chart.not_affine` |
| Three equal dimensions | [EqualSizes](FiniteFieldTensorExtrema/EqualSizes.lean) | `three_sign`, `compare_families` |
| Block condition for the linear space | [ColumnSupport](FiniteFieldTensorExtrema/ColumnSupport.lean) | `Chart.spare_rows`, `column_support_iff` |

## Reproduction

With elan installed, run these commands from the project root. The project pins Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`.

~~~sh
lake exe cache get
lake build
lake env lean checks/Verify.lean
~~~

The check file displays the types and axiom dependencies of the explicit public declarations. The development uses no external enumeration or solver certificates.

To typeset the paper with a TeX distribution including TikZ, Latin Modern and latexmk, run

~~~sh
cd paper
latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
~~~

## Project information

The project repository is [ixixi/finite-field-tensor-extrema](https://github.com/ixixi/finite-field-tensor-extrema).

OpenAI Codex (GPT-6.3 Astra) assisted with the mathematical development, Lean formalization, verification, literature searches, drafting, internal review and figures.
