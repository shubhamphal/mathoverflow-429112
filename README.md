# The Least-Perimeter Ellipse Enclosing a Planar Triangle (MathOverflow 429112)

This repository contains a self-contained Lean 4 resolution of both questions from [MathOverflow question 429112](https://mathoverflow.net/questions/429112) (posed by Nandakumar R on August 24, 2022; edited October 8, 2022), together with the companion 16-page AMS paper in [`paper/mathoverflow_429112.pdf`](paper/mathoverflow_429112.pdf) ([LaTeX source](paper/mathoverflow_429112.tex)).

## Mathematical summary

For a noncollinear planar triangle $v : \mathrm{Fin}\,3 \to \mathbb{R}^2$, an ellipse $E = (c, \theta, a, b)$ with center $c \in \mathbb{R}^2$, axis angle $\theta \in \mathbb{R}$, and semiaxes $a, b > 0$ has arc-length perimeter $P(a, b) = \int_0^{2\pi} \sqrt{a^2 \cos^2 t + b^2 \sin^2 t}\, dt$ and first-axis partial derivative $S(a, b) = \partial_a P(a, b)$. Over four Mathlib imports (`Mathlib.Analysis.SpecialFunctions.Log.Deriv`, `Mathlib.Analysis.SpecialFunctions.Sqrt`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv`, and `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`), we prove:

1. **Existence, uniqueness, five-moment characterization, and three-vertex contact** (`Mathoverflow429112.mathoverflow_429112`, `Mathoverflow429112.certificate_weights_unique_pos_and_sum`, `Mathoverflow429112.least_perimeter_ellipse_for_set`): Every noncollinear triangle $v$ admits a least-perimeter enclosing ellipse $E$, whose closed filled region (and hence center $c$ and unordered semiaxis pair $\{a, b\}$) is unique. An arbitrary enclosing ellipse $E$ (including when $a = b$) minimizes perimeter if and only if the normalized principal-frame vertices $y_i = \mathrm{coord}_E(v_i)$ admit nonnegative weights $\mu_0, \mu_1, \mu_2$ satisfying complementary slackness and $\sum_i \mu_i y_{i,1} = \sum_i \mu_i y_{i,2} = \sum_i \mu_i y_{i,1} y_{i,2} = 0$, $\sum_i \mu_i y_{i,1}^2 = a\,S(a, b)$, and $\sum_i \mu_i y_{i,2}^2 = b\,S(b, a)$. Any optimal certificate has unique strictly positive weights with $\sum_i \mu_i = P(a, b)$ and forces all three vertices onto the boundary ellipse ($\|y_i\|_2 = 1$). More generally, every bounded planar set $K$ containing three noncollinear points admits a filled-region-unique least-perimeter enclosing ellipse characterized by a Caratheodory contact certificate of at most five points of $\overline{K}$.
2. **Elliptic virial-ratio calculus, acute circle moduli, rigidity, and thin isosceles asymptotics** (`Mathoverflow429112.perimeter_and_axisSlope_calculus`, `Mathoverflow429112.virialRatio_bijection_and_asymptotics`, `Mathoverflow429112.acute_angle_moduli_parametrization`, `Mathoverflow429112.steiner_centroid_circle_equilateral_iff`, `Mathoverflow429112.thin_isosceles_asymptotics`): The virial ratio $\rho(r) = r\,S(r, 1)/S(1, r)$ is a continuous strictly increasing bijection $(0, \infty) \to (0, \infty)$ obeying $\rho(1) = 1$, $\rho(r^{-1}) = \rho(r)^{-1}$, $r < \rho(r) < r^2$ for $r > 1$, and $\rho(r)\log r / r^2 \to 1$ as $r \to \infty$, yielding unique inverse reconstruction from acute unit-circle triples. An optimal ellipse $E$ is a Steiner (least-area) circumellipse if and only if $E.c$ is the centroid of $v$ if and only if $E.a = E.b$ if and only if $v$ is equilateral. For $T_{\varepsilon, h} = ((-\varepsilon, 0), (\varepsilon, 0), (0, h))$ with $h > 0$, the optimal center height satisfies $h/3 < c_y(\varepsilon) < h/2$ for $0 < \varepsilon < h/\sqrt{3}$ and obeys $(h/2 - c_y(\varepsilon))/(\varepsilon\sqrt{\log(h/\varepsilon)}) \to 1/4$, $(P_{\min}(T_{\varepsilon, h}) - 2 h)/(\varepsilon\sqrt{\log(h/\varepsilon)}) \to 2$, and $\min(a, b)^4 \log(h/\varepsilon)/(h\varepsilon)^2 \to 1/4$ as $\varepsilon \to 0^+$.
3. **Unattained inscribed supremum and sharp outer-to-inner perimeter ratio** (`Mathoverflow429112.inscribed_perimeter_sup_and_unattained`, `Mathoverflow429112.perimeterRatio_range_and_equilateral_rigidity`): Every nondegenerate ellipse contained in the convex hull of $v$ has perimeter strictly less than $2\,\mathrm{maxSide}(v)$, the supremal inscribed perimeter equals $2\,\mathrm{maxSide}(v)$, and the ratio of least enclosing perimeter to supremal inscribed perimeter varies across triangles with exact image $(1, \pi/\sqrt{3}]$, attaining $\pi/\sqrt{3}$ if and only if $v$ is equilateral.

## Repository layout

- `Mathoverflow429112.lean` (8,137 lines): Self-contained Lean 4 formalization (namespace `Mathoverflow429112`: 28 tactic-free public definitions, 10 exported theorems, 158 private declarations) over four Mathlib imports, using only `propext`, `Classical.choice`, and `Quot.sound`.
- `Challenge.lean` (340 lines), `Solution.lean` (3 lines), `comparator.json`: Challenge/solution interface verifying all ten exported theorems via [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/mathoverflow_429112.tex`, `paper/mathoverflow_429112.pdf`: Companion 16-page AMS paper aligned with `Mathoverflow429112.lean`.
- `formalization.yaml`: Palomar `v0.4` formalization manifest.
- `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`: Lean `v4.35.0-rc2` and Mathlib configuration.

## Building and verifying

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and license

Authored by Shubham Milind Phal and Gemini (Google DeepMind), and released under the [Apache License 2.0](LICENSE).
