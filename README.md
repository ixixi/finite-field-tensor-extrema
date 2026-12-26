# Sharp Occupancy Bounds for Permutation Arrays and Tensor Families with a Common Block

Yuri Odagiri · Preprint · 26 December 2026

[Read the paper](paper/main.pdf) · [TeX source with figures](paper/main.tex) · [Lean declarations and axiom checks](checks/Verify.lean)

[Version DOI 10.5281/zenodo.25648259](https://doi.org/10.5281/zenodo.25648259) · [Hexagon 2612.08204v1](https://hexagonmath.org/abs/2612.08204v1) · [Formalization metadata](formalization.yaml)

The Lean code and registration files are licensed under [Apache 2.0](LICENSE). The preprint and its TeX source remain under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

In a completed tensor family over a field of order $q$, each class of invertible matrices adds $q-1$ points. A permutation of the projective line records which pairs of directions the class forbids. This permutation is the label of the class. Each newly occupied cell beyond the first graph costs a fixed number of simple points, so the overlap between permutations controls the size of the family.

How many permutations can a small set of cells support? Consider $t$ permutations of $q+1$ symbols, with $q\ge 2$ an integer, such that any two distinct members agree in at most two places. Write the number of cells in the union of their graphs as $q+1+h$. Put $Q=q(q+1)$ and $\mu=\max\{2,q-1\}$. For $t\ge 2$ we prove

$$ (Q-\mu)(t-2)\le (q^3-q-2)(h-\mu). $$

Equality holds precisely at $(h,t)=(\mu,2)$ and $(Q,q^3-q)$. For all $t\ge 1$ the bound becomes $Q(t-1)\le (q^3-q-1)h$, with the left endpoint replaced by $(0,1)$. Projectivities realize all three endpoints over every finite field.

For the application, fix an origin and coordinates in a tensor space over a finite field of order $q$. We consider sets with pairwise differences of tensor rank at most two that lie in no translate of the simple cone. Every nonsimple point relative to the origin must lie in one prescribed $2\times 2$ matrix block. We determine the maximum size and classify all maximizers under these hypotheses.

Write $r,s\ge2$ for the first two dimensions, $n_i\ge1$ for the remaining dimensions and $B=\sum_i(q^{n_i}-q)$. A completion with one label has size

$$ E=(q+1)(q^r+q^s)-q^2(q+1)-1+QB. $$

The completion of $t\ge1$ labels with $h$ extra cells has size $E-Bh+(t-1)(q-1)$ by Theorem 5.5. If all remaining dimensions are one, including the case of no remaining factors, Theorem 1.5 gives a unique maximizer, the completion with every projectivity as a label.

Now suppose at least one remaining dimension is at least two. Theorem 1.3 identifies the maximizers as the completions with one label. The largest family contained in none of these maximizers has size

$$ E_2=E-\mu B+(q-1). $$

Theorem 1.4 gives a sharp stability result. The exceptional families of size $E_2$ are precisely the completions of two projectivities differing at $\mu$ inputs. Every admissible set that satisfies the common block condition and has at least $E_2+1$ points lies in a unique maximizer for the fixed origin and coordinates. For three two-dimensional factors over the binary field, the maximum is 23, the threshold is 21 and a 20-point example attains the exceptional maximum.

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

The proof library uses the namespace `FiniteFieldTensorExtrema`.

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

## Comparing statements and proofs

[Challenge.lean](OccupancyReview/Challenge.lean) uses only Mathlib. It presents the graph of a projectivity by its homogeneous equation. It defines a completion directly from the rank-distance condition on simple points. [Solution.lean](OccupancyReview/Solution.lean) identifies these definitions with the proof library's constructions and proves the same statements.

| Paper | Statements in `OccupancyReview` |
| --- | --- |
| Theorem 1.1, Corollary 1.2 and Section 3 | `multiple`, `nonempty`, `pair_cells`, `endpoints` |
| Theorems 1.3 and 5.5 | `completion_size`, `maximum` |
| Theorem 1.4 | `threshold`, `exceptions`, `pair_outside` |
| Theorem 1.5 | `full` |
| Theorems 7.4 and 7.5 | `comparison`, `column_support` |

The deliberate `sorry` placeholders belong only to the separate Challenge. The default build target remains the proof library. To compare the twelve declared results using [comparator.json](comparator.json), run

~~~sh
lake build OccupancyReview
lake comparator
~~~

The [original Lean development](https://github.com/ixixi/finite-field-tensor-extrema/tree/b3570d827556f60383e6991a89ec3a2f82fc1f10) contains the underlying proofs. Section 8 of the preprint describes the formalization. The comparison modules explain completions by compatibility with every selected invertible block. For a pair of permutations the number of extra cells is exactly the number of inputs where they differ. The [metadata](formalization.yaml) records the connections with permutation arrays, intersection theorems and tensor codes. Priority remains undetermined.

## Project information

The project repository is [ixixi/finite-field-tensor-extrema](https://github.com/ixixi/finite-field-tensor-extrema).

Yuri Odagiri directed the research and checked and understood parts of the paper. AI generated most of the manuscript and the Lean formalization. Only AI agents reviewed the Lean content. The author has not personally checked the Lean formalization.

OpenAI Codex (GPT-6.3 Astra) assisted with the mathematical development, Lean formalization, verification, literature searches, drafting, internal review, figures and comparison modules.
