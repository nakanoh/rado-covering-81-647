[日本語 README](README.ja.md)

# A lower bound of 81/647 for Radó's covering problem

From any finite family of axis-parallel closed squares, we select a subfamily whose squares **do not touch even along an edge or at a vertex**. The sum of their areas is at least $81/647$ times the Lebesgue area of the union of the original family. Each side length can be any positive real number. The result includes the empty family and indexed families in which the same square occurs more than once.

## Scope of the theorems

The namespace is `RadoCoveringProblem`. Let $F$ be a finite index set, let $S_i$ be the squares, and set $D=647/81$.

| Theorem | Conclusion |
| --- | --- |
| `covering_budget` | There is a $T\subseteq F$ indexing pairwise disjoint squares such that $\lvert\bigcup_{i\in F} S_i\rvert\le D\sum_{i\in T}\lvert S_i\rvert$ |
| `unionArea_budget` | The same upper bound holds for the original `ENNReal`-valued measure |
| `rado_covering_closed` | A subfamily satisfies both `Disjoint` for the closed sets and the $81/647$ area guarantee |
| `maxDisjointArea_lower` | The same lower bound holds for the maximum in the original formulation for families of arbitrary union area |
| `rado_covering_problem_lower_bound` | $81/647\le\mathrm{radoConstant}$ |
| `relative_improvement` | $81/647=(1/8)(1+1/647)$ |

The definitions of `Square`, `Square.toSet`, `Square.area`, `Square.InteriorDisjoint`, `unionArea`, `maxDisjointArea`, `radoRatios`, and `radoConstant` agree with those in the [original Lean file](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Wikipedia/RadoCoveringProblem.lean). The original `InteriorDisjoint` requires the intersection to have area zero. Here we first prove that the intersection of the closed sets is empty, which implies that its area is zero. We apply the result to families whose union has area 1 and use the order properties of suprema and infima. Determining the exact value of the constant, as asked in the original problem, is outside the scope of this work.

## Proof outline

1. **Normalization and removal criterion**. We map a largest square to $[1,2]^2$. We show that translation and uniform scaling by a positive factor preserve intersections and multiply the area of the union and the areas of the individual squares by the same factor. Let $U$ be the union of the squares meeting the central square. If its area is at most $D$, we select the central square.
2. **Deficits in four directions**. When $|U|>D$, denote the gaps from the union to the left, right, bottom, and top sides of the outer frame $[0,3]^2$ by $l,r,b,t$, respectively. The area of the bounding rectangle shows that each gap is at most $17/50$. Cutting at $1-r,2+l$ along the horizontal axis and $1-t,2+b$ along the vertical axis gives nine rectangles covering $U$. Assigning the cutting lines to the central side lets us use strict inequalities for the strips.
3. **Choosing a direction**. For each strip, cap the gaps at its two ends at $17/50$ and denote the resulting values by $a,c$. Let $d$ be the gap on the opposite side. Set $s=a+c+d$. Expanding the sum of the areas of the nine rectangles and using the nonnegativity of the squared differences at the four corners gives

$$
H(a,c,d)=s-s^2/2+d^2/2+ac,\qquad
9-|U|\geq\sum H+2(l+r)(b+t).
$$

If the following strict inequality failed in all four directions, the right-hand side above would be at least $9-D$. The inequality therefore holds in at least one direction.

$$
H(a,c,d)<\frac{41}{162}-\frac{189}{50000}
+\frac32\max(3/50-d,0)^2+\frac9{100}\min(a,c).
$$

4. **Selecting three squares**. The inequality implies $s<3/10$, so the cap has no effect. Since only finitely many squares meet the strip, we can choose two that attain its two extremes. We add a square attaining the extreme on the opposite side. For the bottom strip, for example, the two end squares are separated horizontally, and the opposite square is separated vertically from both. Swapping and reflecting coordinates gives a uniform treatment of all four directions.
5. **Bounding the enlarged union**. Enlarging each of the three selected squares by 1 in every direction covers all remaining squares that meet any of the three. The projections of the enlarged squares onto each axis contain the common interval $[1,2]$. We treat the lengths extending to the left and right of this interval separately. For an intersection, each length is the minimum of the corresponding lengths. Writing $x_i$ for the side lengths and $m$ for their minimum, inclusion–exclusion gives the following upper bound.

$$
\left|\bigcup_i S_i^+\right|\leq\sum_i (x_i+2)^2-4-2m\leq D\sum_i x_i^2.
$$

The second inequality uses $x_1\ge1-a, x_2\ge1-c, x_3\ge1-d$. We consider three cases. The first is $s\le23/80$. Above this threshold we distinguish whether a lateral gap or the opposite gap is largest. In the latter two cases we complete the square with multipliers $57/5$ and $2(D-1)$, respectively. To bound a concave quadratic on an interval, we use the nonnegativity of the product of the distances to the two endpoints. All coefficient calculations use rational arithmetic.

6. **Finite induction**. We remove all squares that meet the selected subfamily and apply induction to the remainder. Subadditivity relates the area of the full union to the union areas of the removed and remaining squares. The selected areas add as sums over disjoint index sets.

## Files

| File | Contents |
| --- | --- |
| `Rado/Basic.lean`, `Rado/Measure/Area.lean` | Original definitions, constants, and areas of rectangles |
| `Rado/Geometry.lean`, `Rado/Normalize.lean` | Oriented coordinates, extrema of finite sets, and similarities |
| `Rado/Deficit.lean`, `Rado/Penalty.lean` | The nine rectangles and the inequalities for the four directions |
| `Rado/FinalInequality.lean` | Bounds on $s$, completing the square, and monotonicity in the side lengths |
| `Rado/FourDirections.lean`, `Rado/EnlargedUnion.lean` | Separation of closed squares and area of the enlarged union |
| `Rado/Selection.lean`, `Rado/Main.lean` | One selection step, finite induction, and the lower bound in the original formulation |
| `Rado.lean` | Imports the public theorems and prints their axiom dependencies |

## Numerical comparison

| Reference | Approximate lower bound |
| --- | ---: |
| [Bereg–Dumitrescu–Jiang](https://adriandumitrescu.org/rado.pdf) | $1/8.4797\ldots$ |
| Benchmark supplied with the request (Dall’Ara–Dumitrescu / Kravatskiy) | $1/8=0.125$ |
| This formalization | $81/647\approx0.1251931994$ |

The difference from $1/8$ is $1/5176$, a relative increase of $1/647$ (approximately $0.15456$%). The table provides background information. The attribution of $1/8$ comes from the request and has not been independently verified. The proof assumes none of these earlier lower bounds. We make no claim of novelty or of a best-known result.

## Reproduction

Lean and Mathlib are both pinned to v4.37.0. The Mathlib revision is `b19a33db3379b26e9dd8e640ee93c4f0548fca0a`. No other formalization repository or external computational certificate is required. The first run requires a Lean toolchain and network access to fetch dependencies.

```sh
lake exe cache get Mathlib.MeasureTheory.Measure.Real Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity Mathlib.Tactic.FieldSimp Mathlib.Tactic.NormNum
lake --wfail build
lake build Challenge
lake env lean Rado.lean
LEAN_NUM_THREADS=1 lake env bash verification/replay.sh
```

The [CI workflow](.github/workflows/ci.yml) checks the hashes of all tracked files except the manifest itself with `sha256sum --check --strict SHA256SUMS`. Run `python3 verification/check_sources.py` to check the submission layout and scan tracked files. The replay script compares the modules reported by `leanchecker` with all 14 tracked Lean files.

A separate Linux job starts from a clean checkout, fetches the same Mathlib dependencies, and runs `lake comparator --json` with the standard Bubblewrap sandbox. It checks the four targets in [comparator.json](comparator.json) against the statements in [Challenge.lean](Challenge.lean). Only the statement templates have placeholders. The proofs in [Solution.lean](Solution.lean) use the original results in `Rado.Main`.

## Original verification record

The logs below predate the two comparison modules. See [GitHub Actions](https://github.com/nakanoh/rado-covering-81-647/actions/workflows/ci.yml) for the full checks on the current commit.

We chose this combination because a prebuilt Mathlib cache that included measure theory was available for Lean v4.37.0. We verified the project in a working directory with no prior project build output, using a local cache for the dependencies. The distribution records the standard dependency sources and pinned revisions and excludes environment-specific settings and caches.

| Check | Result | Record |
| --- | --- | --- |
| Clean build | 12 Lean files, 0 errors, 0 warnings | [build.log](verification/build.log) |
| Axiom dependencies | All 6 theorems depend only on `propext`, `Classical.choice`, `Quot.sound` | [axioms.txt](verification/axioms.txt) |
| Kernel recheck | All 11 modules containing definitions or proofs passed | [leanchecker.log](verification/leanchecker.log) |
| Source scan | All 12 files scanned, 0 occurrences of the specified forbidden tokens | [source-scan.txt](verification/source-scan.txt) |
| Comparison with the original | Byte-for-byte match from the definitions through the area lemma, excluding classification attributes and surrounding whitespace | [definitions.txt](verification/definitions.txt) |

Running `leanchecker` on all modules in parallel ended with exit code 137, so we checked the modules individually using [replay.sh](verification/replay.sh). The aggregate module `Rado.lean` contains no new declarations. We also obtained its axiom output separately and compared it with the build output.

## License

Apache License 2.0. `NOTICE` identifies the portions derived from the original source and describes the changes.
