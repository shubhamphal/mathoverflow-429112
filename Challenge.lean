module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace Mathoverflow429112

noncomputable section

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Point := ℝ × ℝ

/-- A labeled planar triangle given by its three vertices. -/
abbrev Triangle := Fin 3 → Point

/-- Three planar points are noncollinear when their signed parallelogram area is nonzero. -/
def Noncollinear (v : Triangle) : Prop :=
  ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) ≠
    ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)

/-- A nondegenerate planar ellipse specified by center, axis angle, and positive semiaxes. -/
structure Ellipse where
  /-- The geometric center of the ellipse. -/
  center : Point
  /-- The rotation angle of the first principal axis from the positive horizontal axis. -/
  angle : ℝ
  /-- The first positive semiaxis length. -/
  a : ℝ
  /-- The second positive semiaxis length. -/
  b : ℝ
  /-- Strict positivity of the first semiaxis. -/
  a_pos : 0 < a
  /-- Strict positivity of the second semiaxis. -/
  b_pos : 0 < b

/-- Principal-axis coordinates normalizing the filled ellipse `E` to the closed unit disk. -/
def coord (E : Ellipse) (p : Point) : Point :=
  let x := p.1 - E.center.1
  let y := p.2 - E.center.2
  ((Real.cos E.angle * x + Real.sin E.angle * y) / E.a,
   (-Real.sin E.angle * x + Real.cos E.angle * y) / E.b)

/-- Squared Euclidean distance of a planar point from the origin. -/
def radiusSq (z : Point) : ℝ := z.1 ^ 2 + z.2 ^ 2

/-- The closed filled region enclosed by the ellipse `E`. -/
def region (E : Ellipse) : Set Point := {p | radiusSq (coord E p) ≤ 1}

/-- An ellipse encloses a triangle when all three vertices lie in its closed filled region. -/
def Encloses (v : Triangle) (E : Ellipse) : Prop := ∀ i, v i ∈ region E

/-- Arc-length speed of the standard ellipse parametrization with semiaxes `a, b`. -/
def speed (a b t : ℝ) : ℝ := Real.sqrt ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2)

/-- Perimeter of an ellipse with semiaxes `a, b`, expressed symmetrically over `[0, π / 2]`. -/
def perimeter (a b : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..(Real.pi / 2), (speed a b t + speed b a t)

/-- Partial derivative of `perimeter` with respect to its first semiaxis. -/
def axisSlope (a b : ℝ) : ℝ :=
  2 * ∫ t in (0 : ℝ)..(Real.pi / 2),
    (a * (Real.cos t) ^ 2 / speed a b t + a * (Real.sin t) ^ 2 / speed b a t)

/-- Optimality predicate: `E` encloses `v` and has minimal perimeter among enclosing ellipses. -/
def Least (v : Triangle) (E : Ellipse) : Prop :=
  Encloses v E ∧ ∀ F : Ellipse, Encloses v F → perimeter E.a E.b ≤ perimeter F.a F.b

/-- Five-moment contact optimality certificate for a triangle `v` and enclosing ellipse `E`. -/
def Certificate (v : Triangle) (E : Ellipse) : Prop :=
  let y := fun i => coord E (v i)
  ∃ μ : Fin 3 → ℝ,
    (∀ i, 0 ≤ μ i) ∧
    (∀ i, μ i * (radiusSq (y i) - 1) = 0) ∧
    (∑ i, μ i * (y i).1) = 0 ∧
    (∑ i, μ i * (y i).2) = 0 ∧
    (∑ i, μ i * (y i).1 * (y i).2) = 0 ∧
    (∑ i, μ i * (y i).1 ^ 2) = E.a * axisSlope E.a E.b ∧
    (∑ i, μ i * (y i).2 ^ 2) = E.b * axisSlope E.b E.a

/-- Enclosure of a general planar set `K` by the closed filled ellipse `E`. -/
def EnclosesSet (K : Set Point) (E : Ellipse) : Prop := K ⊆ region E

/-- Least-perimeter enclosing ellipse predicate for an arbitrary planar set `K`. -/
def LeastForSet (K : Set Point) (E : Ellipse) : Prop :=
  EnclosesSet K E ∧ ∀ F : Ellipse, EnclosesSet K F → perimeter E.a E.b ≤ perimeter F.a F.b

/-- Finite moment-balance certificate on `m` boundary contact points from `closure K`. -/
def SetCertificate (K : Set Point) (E : Ellipse) : Prop :=
  ∃ (m : ℕ) (p : Fin m → Point) (μ : Fin m → ℝ),
    m ≤ 5 ∧
    (∀ j, p j ∈ closure K) ∧
    (∀ j, radiusSq (coord E (p j)) = 1) ∧
    (∀ j, 0 < μ j) ∧
    (∑ j, μ j * (coord E (p j)).1) = 0 ∧
    (∑ j, μ j * (coord E (p j)).2) = 0 ∧
    (∑ j, μ j * (coord E (p j)).1 * (coord E (p j)).2) = 0 ∧
    (∑ j, μ j * (coord E (p j)).1 ^ 2) = E.a * axisSlope E.a E.b ∧
    (∑ j, μ j * (coord E (p j)).2 ^ 2) = E.b * axisSlope E.b E.a

/-- The dimensionless elliptic virial ratio `ρ(r) = r * axisSlope r 1 / axisSlope 1 r`. -/
def virialRatio (r : ℝ) : ℝ := r * axisSlope r 1 / axisSlope 1 r

/-- Euclidean distance between two points in `ℝ²`. -/
def euclidDist (p q : Point) : ℝ := Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- A triangle is equilateral when its three positive side lengths coincide. -/
def IsEquilateral (v : Triangle) : Prop :=
  0 < euclidDist (v 0) (v 1) ∧
    euclidDist (v 1) (v 2) = euclidDist (v 0) (v 1) ∧
    euclidDist (v 2) (v 0) = euclidDist (v 0) (v 1)

/-- The centroid (barycenter) of a triangle `v`. -/
def centroid (v : Triangle) : Point :=
  ((∑ i, (v i).1) / 3, (∑ i, (v i).2) / 3)

/-- `E` is a Steiner (least-area) circumellipse of `v`, minimizing `π a b` over enclosures. -/
def IsSteinerCircumellipse (v : Triangle) (E : Ellipse) : Prop :=
  Encloses v E ∧ ∀ F : Ellipse, Encloses v F → E.a * E.b ≤ F.a * F.b

/-- Symmetric isosceles triangle with base `[(-ε, 0), (ε, 0)]` of width `2 ε` and apex `(0, h)`. -/
def isoscelesTriangle (ε h : ℝ) : Triangle
  | 0 => (-ε, 0)
  | 1 => (ε, 0)
  | 2 => (0, h)

/-- The closed convex hull of the three vertices of `v`. -/
def triangleHull (v : Triangle) : Set Point :=
  {p | ∃ w : Fin 3 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
    p = (∑ i, w i * (v i).1, ∑ i, w i * (v i).2)}

/-- An ellipse `E` is inscribed in `v` when its filled region lies in `triangleHull v`. -/
def Inscribed (v : Triangle) (E : Ellipse) : Prop := region E ⊆ triangleHull v

/-- Longest side length of a triangle `v`. -/
def maxSide (v : Triangle) : ℝ :=
  max (euclidDist (v 0) (v 1)) (max (euclidDist (v 1) (v 2)) (euclidDist (v 2) (v 0)))

/-- Infimum (attained minimum) of perimeters of ellipses enclosing `v`. -/
def minEnclosingPerimeter (v : Triangle) : ℝ :=
  sInf {L : ℝ | ∃ E : Ellipse, Encloses v E ∧ L = perimeter E.a E.b}

/-- Supremum of perimeters of nondegenerate ellipses contained in `triangleHull v`. -/
def supInscribedPerimeter (v : Triangle) : ℝ :=
  sSup {L : ℝ | ∃ E : Ellipse, Inscribed v E ∧ L = perimeter E.a E.b}

/-- Ratio of the least enclosing ellipse perimeter to the supremal inscribed ellipse perimeter. -/
def perimeterRatio (v : Triangle) : ℝ :=
  minEnclosingPerimeter v / supInscribedPerimeter v

/-- Analytic calculus of the ellipse perimeter and axial derivative functionals. -/
theorem perimeter_and_axisSlope_calculus {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    perimeter a b = 4 * (∫ t in (0 : ℝ)..(Real.pi / 2), speed a b t) ∧
    perimeter a b = (∫ t in (0 : ℝ)..(2 * Real.pi), speed a b t) ∧
    perimeter a b = perimeter b a ∧
    perimeter a a = 2 * Real.pi * a ∧
    axisSlope a a = Real.pi ∧
    4 * max a b < perimeter a b ∧
    0 < axisSlope a b ∧ axisSlope a b < 4 ∧
    HasDerivAt (fun x => perimeter x b) (axisSlope a b) a ∧
    HasDerivAt (fun y => perimeter a y) (axisSlope b a) b ∧
    a * axisSlope a b + b * axisSlope b a = perimeter a b ∧
    (b < a → axisSlope b a < Real.pi ∧ Real.pi < axisSlope a b) := by
  sorry

/-- The elliptic virial ratio `virialRatio` is a continuous strictly increasing self-bijection of
`(0, ∞)` satisfying inversion symmetry, the sharp power bounds `r < virialRatio r < r ^ 2` for
`r > 1`, and the exact logarithmic asymptotics as `r → ∞`. -/
theorem virialRatio_bijection_and_asymptotics :
    ContinuousOn virialRatio (Set.Ioi 0) ∧
    StrictMonoOn virialRatio (Set.Ioi 0) ∧
    Set.BijOn virialRatio (Set.Ioi 0) (Set.Ioi 0) ∧
    virialRatio 1 = 1 ∧
    (∀ r : ℝ, 0 < r → virialRatio r⁻¹ = (virialRatio r)⁻¹) ∧
    (∀ r : ℝ, 1 < r → r < virialRatio r ∧ virialRatio r < r ^ 2) ∧
    Filter.Tendsto (fun r : ℝ => r * axisSlope 1 r - 4 * (Real.log (4 * r) - 1))
      Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun r : ℝ => virialRatio r * (Real.log (4 * r) - 1) / r ^ 2)
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto (fun r : ℝ => virialRatio r * Real.log r / r ^ 2)
      Filter.atTop (nhds 1) := by
  sorry

/-- Complete resolution of the primary characterization in MathOverflow 429112: for every
noncollinear planar triangle `v`, a least-perimeter enclosing ellipse exists, its filled region is
unique, optimality (including for circles `a = b`) is equivalent to enclosure plus the five-moment
contact certificate, and every least-perimeter enclosing ellipse circumscribes all three vertices.
-/
theorem mathoverflow_429112 : ∀ v : Triangle, Noncollinear v →
    (∃ E : Ellipse, Least v E ∧ ∀ F : Ellipse, Least v F → region F = region E) ∧
    (∀ E : Ellipse, Least v E ↔ Encloses v E ∧ Certificate v E) ∧
    (∀ E : Ellipse, Least v E → ∀ i, radiusSq (coord E (v i)) = 1) := by
  sorry

/-- Uniqueness, strict positivity, and Euler perimeter sum of the three contact weights of any
least-perimeter enclosing ellipse of a noncollinear triangle, together with uniqueness of the
geometric center and unordered semiaxis pair. -/
theorem certificate_weights_unique_pos_and_sum (v : Triangle) (hv : Noncollinear v)
    (E : Ellipse) (hE : Least v E) :
    (∃! μ : Fin 3 → ℝ,
      let y := fun i => coord E (v i)
      (∀ i, 0 < μ i) ∧
      (∑ i, μ i) = perimeter E.a E.b ∧
      (∑ i, μ i * (y i).1) = 0 ∧
      (∑ i, μ i * (y i).2) = 0 ∧
      (∑ i, μ i * (y i).1 * (y i).2) = 0 ∧
      (∑ i, μ i * (y i).1 ^ 2) = E.a * axisSlope E.a E.b ∧
      (∑ i, μ i * (y i).2 ^ 2) = E.b * axisSlope E.b E.a) ∧
    (∀ F : Ellipse, Least v F →
      F.center = E.center ∧ ({F.a, F.b} : Set ℝ) = {E.a, E.b}) := by
  sorry

/-- Extension to arbitrary bounded planar sets containing three noncollinear points: existence,
filled-region uniqueness, and exact equivalence with a Caratheodory contact certificate of at most
five boundary contact points from `closure K`. -/
theorem least_perimeter_ellipse_for_set (K : Set Point) (hKb : Bornology.IsBounded K)
    (hnondeg : ∃ v : Triangle, Noncollinear v ∧ ∀ i, v i ∈ K) :
    (∃ E : Ellipse, LeastForSet K E ∧
      ∀ F : Ellipse, LeastForSet K F → region F = region E) ∧
    (∀ E : Ellipse, LeastForSet K E ↔ EnclosesSet K E ∧ SetCertificate K E) := by
  sorry

/-- Forward acute contact geometry and exact unique inverse reconstruction via `virialRatio`:
every least-perimeter enclosing ellipse puts the normalized vertices `y i = coord E (v i)` at a
strictly acute unit-circle triangle whose principal second-moment ratio equals
`virialRatio (E.a / E.b)`; conversely, every origin-balanced principal-axis unit-circle triple
`(y, w)` with `w i > 0` determines a unique aspect ratio `r > 0` for which every scaled, rotated,
and translated realization `(c, θ, b * r, b)` is the least-perimeter enclosing ellipse of its
associated noncollinear contact triangle. -/
theorem acute_angle_moduli_parametrization :
    (∀ (v : Triangle) (E : Ellipse), Noncollinear v → Least v E →
      let y := fun i => coord E (v i)
      (∀ i, radiusSq (y i) = 1) ∧
      (∀ i j, i ≠ j →
        0 < ((y j).1 - (y i).1) * ((y (3 - i - j)).1 - (y i).1) +
            ((y j).2 - (y i).2) * ((y (3 - i - j)).2 - (y i).2)) ∧
      (∃ μ : Fin 3 → ℝ, (∀ i, 0 < μ i) ∧
        (∑ i, μ i * (y i).1) = 0 ∧
        (∑ i, μ i * (y i).2) = 0 ∧
        (∑ i, μ i * (y i).1 * (y i).2) = 0 ∧
        (∑ i, μ i * (y i).1 ^ 2) / (∑ i, μ i * (y i).2 ^ 2) = virialRatio (E.a / E.b))) ∧
    (∀ (y : Fin 3 → Point) (w : Fin 3 → ℝ),
      Noncollinear y →
      (∀ i, radiusSq (y i) = 1) →
      (∀ i, 0 < w i) →
      (∑ i, w i * (y i).1) = 0 →
      (∑ i, w i * (y i).2) = 0 →
      (∑ i, w i * (y i).1 * (y i).2) = 0 →
      0 < (∑ i, w i * (y i).1 ^ 2) ∧ 0 < (∑ i, w i * (y i).2 ^ 2) ∧
      ∃! r : ℝ, 0 < r ∧
        ∀ (c : Point) (θ b : ℝ) (hb : 0 < b) (hr : 0 < r),
          let a := b * r
          let E : Ellipse := ⟨c, θ, a, b, mul_pos hb hr, hb⟩
          let v : Triangle := fun i =>
            (c.1 + Real.cos θ * (a * (y i).1) - Real.sin θ * (b * (y i).2),
             c.2 + Real.sin θ * (a * (y i).1) + Real.cos θ * (b * (y i).2))
          Noncollinear v ∧ (∀ i, coord E (v i) = y i) ∧ Least v E) := by
  sorry

/-- Exact four-way equilateral rigidity: for every noncollinear triangle `v` and its
least-perimeter enclosing ellipse `E`, `E` is the Steiner (least-area) circumellipse of `v` iff
`E.center = centroid v` iff `E` is a circle (`E.a = E.b`) iff `v` is equilateral. -/
theorem steiner_centroid_circle_equilateral_iff (v : Triangle) (hv : Noncollinear v)
    (E : Ellipse) (hE : Least v E) :
    (IsSteinerCircumellipse v E ↔ E.center = centroid v) ∧
    (E.center = centroid v ↔ E.a = E.b) ∧
    (E.a = E.b ↔ IsEquilateral v) := by
  sorry

/-- Exact symmetric reduction of `isoscelesTriangle ε h` for every `ε > 0, h > 0` to the unique
solution `u ∈ (0, 1)` of `virialRatio ((h / ε) * u) = (1 - u ^ 2) / (2 * u ^ 2)`, strict center
trichotomy across the equilateral threshold `ε = h / √3`, and sharp logarithmic asymptotics of the
optimal center, optimal perimeter, and minor semiaxis in the thin limit `ε → 0⁺`. -/
theorem thin_isosceles_asymptotics (h : ℝ) (hh : 0 < h) :
    (∀ ε : ℝ, 0 < ε →
      Noncollinear (isoscelesTriangle ε h) ∧
      ∃! u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 ∧
        virialRatio ((h / ε) * u) = (1 - u ^ 2) / (2 * u ^ 2)) ∧
    (∀ (ε u : ℝ) (hε : 0 < ε) (hu : u ∈ Set.Ioo (0 : ℝ) 1),
      virialRatio ((h / ε) * u) = (1 - u ^ 2) / (2 * u ^ 2) →
      let cy := h * (1 - u ^ 2) / 2
      let a := ε * (1 + u ^ 2) / (2 * u)
      let b := h * (1 + u ^ 2) / 2
      Least (isoscelesTriangle ε h)
        ⟨(0, cy), 0, a, b,
         div_pos (mul_pos hε (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)))
           (mul_pos two_pos hu.1),
         div_pos (mul_pos hh (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u))) two_pos⟩ ∧
      (ε < h / Real.sqrt 3 → h / 3 < cy ∧ cy < h / 2) ∧
      (ε = h / Real.sqrt 3 → cy = h / 3) ∧
      (h / Real.sqrt 3 < ε → 0 < cy ∧ cy < h / 3)) ∧
    (∃ (cy minorAxis : ℝ → ℝ),
      (∀ ε : ℝ, 0 < ε → 0 < minorAxis ε ∧
        ∃ E : Ellipse, Least (isoscelesTriangle ε h) E ∧
          E.center = (0, cy ε) ∧ min E.a E.b = minorAxis ε) ∧
      Filter.Tendsto (fun ε : ℝ => (h / 2 - cy ε) / (ε * Real.sqrt (Real.log (h / ε))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) ∧
      Filter.Tendsto (fun ε : ℝ => cy ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (h / 2)) ∧
      Filter.Tendsto
        (fun ε : ℝ => (minEnclosingPerimeter (isoscelesTriangle ε h) - 2 * h) /
          (ε * Real.sqrt (Real.log (h / ε))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) ∧
      Filter.Tendsto
        (fun ε : ℝ => minorAxis ε ^ 4 * Real.log (h / ε) / (h * ε) ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4))) := by
  sorry

/-- Exact, strictly unattained supremum of perimeters of ellipses inscribed in any noncollinear
triangle `v`: every nondegenerate inscribed ellipse satisfies `perimeter E.a E.b < 2 * maxSide v`,
and `supInscribedPerimeter v = 2 * maxSide v` via degenerate needle ellipses along a longest side.
-/
theorem inscribed_perimeter_sup_and_unattained (v : Triangle) (hv : Noncollinear v) :
    (∃ E : Ellipse, Inscribed v E) ∧
    (∀ E : Ellipse, Inscribed v E → perimeter E.a E.b < 2 * maxSide v) ∧
    supInscribedPerimeter v = 2 * maxSide v := by
  sorry

/-- Complete resolution of the outer-to-inner perimeter ratio question in MathOverflow 429112:
for every noncollinear triangle `v`, `1 < perimeterRatio v ≤ π / √3` with equality
`perimeterRatio v = π / √3` if and only if `v` is equilateral (so the ratio is strictly
nonconstant across triangles), and the exact image of `perimeterRatio` over all noncollinear
triangles is the half-open interval `Set.Ioc 1 (Real.pi / Real.sqrt 3)`. -/
theorem perimeterRatio_range_and_equilateral_rigidity :
    (∀ v : Triangle, Noncollinear v →
      1 < perimeterRatio v ∧
      perimeterRatio v ≤ Real.pi / Real.sqrt 3 ∧
      (perimeterRatio v = Real.pi / Real.sqrt 3 ↔ IsEquilateral v)) ∧
    {x : ℝ | ∃ v : Triangle, Noncollinear v ∧ x = perimeterRatio v} =
      Set.Ioc 1 (Real.pi / Real.sqrt 3) := by
  sorry

end

end Mathoverflow429112

end
