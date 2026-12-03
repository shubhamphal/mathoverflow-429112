module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Least-Perimeter Ellipse Enclosing a Triangle

We resolve both questions posed in MathOverflow question 429112 (Nandakumar R, August 2022) on
characterizing the ellipse of least perimeter enclosing a planar triangle and determining whether
the ratio between the least enclosing ellipse perimeter and the largest inscribed ellipse perimeter
is constant across triangles.

Main results:
1. (`mathoverflow_429112`) For every noncollinear planar triangle `v`, a
   least-perimeter enclosing ellipse exists, its filled region is unique, optimality (including in
   the circular regime `a = b`) is equivalent to enclosure together with the five-moment elliptic-
   integral contact certificate, and all three vertices of `v` lie on the boundary ellipse.
2. (`certificate_weights_unique_pos_and_sum`, `least_perimeter_ellipse_for_set`) For every
   least-perimeter enclosing ellipse of a noncollinear triangle, the three contact weights are
   unique, strictly positive, and sum to the optimal perimeter, and the ellipse center and
   unordered semiaxis pair are uniquely determined; more generally, every bounded planar set
   containing three noncollinear points admits a filled-region-unique least-perimeter enclosing
   ellipse characterized by a Caratheodory contact certificate of at most five closure points.
3. (`perimeter_and_axisSlope_calculus`, `virialRatio_bijection_and_asymptotics`,
   `acute_angle_moduli_parametrization`) Exact partial-derivative, Euler-homogeneity, and
   monotonicity calculus of `perimeter` and `axisSlope`, together with the global `(0, ∞) → (0, ∞)`
   strictly increasing bijection, sharp power bounds `r < virialRatio r < r ^ 2` (`r > 1`), exact
   logarithmic asymptotic `r * axisSlope 1 r - 4 * (log (4 * r) - 1) → 0` and
   `virialRatio r * log r / r ^ 2 → 1` (`r → ∞`), and the resulting unique inverse moduli
   parametrization of noncollinear triangle solutions by acute unit-circle contact triples.
4. (`steiner_centroid_circle_equilateral_iff`, `thin_isosceles_asymptotics`) Four-way rigidity
   showing that the least-perimeter enclosing ellipse coincides with the Steiner (least-area)
   circumellipse iff its center is the triangle centroid iff it is a circle iff the triangle is
   equilateral; and exact symmetric reduction for isosceles triangles `{(-ε, 0), (ε, 0), (0, h)}`
   proving `h / 3 < c_y < h / 2` for `0 < ε < h / √3` and the sharp logarithmic asymptotics
   `(h / 2 - c_y) / (ε * √(log (h / ε))) → 1 / 4`, `(P_min - 2 * h) / (ε * √(log (h / ε))) → 2`,
   and `b ^ 4 * log (h / ε) / (h * ε) ^ 2 → 1 / 4` as `ε → 0⁺`.
5. (`inscribed_perimeter_sup_and_unattained`, `perimeterRatio_range_and_equilateral_rigidity`)
   Negative resolution and exact range for the outer-to-inner perimeter ratio: for every
   noncollinear triangle `v`, every nondegenerate inscribed ellipse has perimeter strictly less
   than `2 * maxSide v` while `supInscribedPerimeter v = 2 * maxSide v`, and
   `perimeterRatio v = minEnclosingPerimeter v / supInscribedPerimeter v` traces out the exact
   half-open interval `(1, π / √3]`, attaining `π / √3` if and only if `v` is equilateral.
-/

@[expose] public section

namespace Mathoverflow429112

noncomputable section

/-! ### Public definitions -/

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

/-! ### Section 1: Analytic calculus of `speed`, `perimeter`, and `axisSlope` -/

private lemma speed_nonneg (a b t : ℝ) : 0 ≤ speed a b t :=
  Real.sqrt_nonneg _

private lemma speed_sq (a b t : ℝ) :
    (speed a b t) ^ 2 = (a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma min_le_speed {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    min a b ≤ speed a b t := by
  have hm : 0 ≤ min a b := le_of_lt (lt_min ha hb)
  rw [← Real.sqrt_sq hm]
  apply Real.sqrt_le_sqrt
  have h1 : min a b ^ 2 * Real.cos t ^ 2 ≤ a ^ 2 * Real.cos t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm (min_le_left a b) 2) (sq_nonneg _)
  have h2 : min a b ^ 2 * Real.sin t ^ 2 ≤ b ^ 2 * Real.sin t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm (min_le_right a b) 2) (sq_nonneg _)
  calc min a b ^ 2
      = min a b ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by
          rw [Real.cos_sq_add_sin_sq, mul_one]
    _ = min a b ^ 2 * Real.cos t ^ 2 + min a b ^ 2 * Real.sin t ^ 2 := by ring
    _ ≤ (a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2 := by
          simpa [mul_pow] using add_le_add h1 h2

private lemma speed_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < speed a b t :=
  lt_of_lt_of_le (lt_min ha hb) (min_le_speed ha hb t)

private lemma speed_le_max {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℝ) :
    speed a b t ≤ max a b := by
  have hM : 0 ≤ max a b := le_trans ha (le_max_left a b)
  rw [← Real.sqrt_sq hM]
  apply Real.sqrt_le_sqrt
  have h1 : a ^ 2 * Real.cos t ^ 2 ≤ max a b ^ 2 * Real.cos t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha (le_max_left a b) 2) (sq_nonneg _)
  have h2 : b ^ 2 * Real.sin t ^ 2 ≤ max a b ^ 2 * Real.sin t ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb (le_max_right a b) 2) (sq_nonneg _)
  calc (a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2
      ≤ max a b ^ 2 * Real.cos t ^ 2 + max a b ^ 2 * Real.sin t ^ 2 := by
          simpa [mul_pow] using add_le_add h1 h2
    _ = max a b ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    _ = max a b ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

private lemma continuous_speed (a b : ℝ) : Continuous (speed a b) := by
  unfold speed
  fun_prop

private lemma speed_pi_div_two_sub (a b t : ℝ) :
    speed b a (Real.pi / 2 - t) = speed a b t := by
  unfold speed
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  ring_nf

private lemma speed_pi_sub (a b t : ℝ) : speed a b (Real.pi - t) = speed a b t := by
  unfold speed
  rw [Real.cos_pi_sub, Real.sin_pi_sub]
  ring_nf

private lemma speed_add_pi (a b t : ℝ) : speed a b (t + Real.pi) = speed a b t := by
  unfold speed
  rw [Real.cos_add_pi, Real.sin_add_pi]
  ring_nf

private lemma speed_add_pi_div_two (a b t : ℝ) :
    speed a b (t + Real.pi / 2) = speed b a t := by
  unfold speed
  rw [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  ring_nf

private lemma speed_mul_left {c : ℝ} (hc : 0 ≤ c) (a b t : ℝ) :
    speed (c * a) (c * b) t = c * speed a b t := by
  unfold speed
  have : ((c * a) * Real.cos t) ^ 2 + ((c * b) * Real.sin t) ^ 2 =
      c ^ 2 * ((a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2) := by ring
  rw [this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private lemma speed_self {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : speed r r t = r := by
  unfold speed
  have : (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2 = r ^ 2 := by
    calc (r * Real.cos t) ^ 2 + (r * Real.sin t) ^ 2
        = r ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  rw [this, Real.sqrt_sq hr]

private lemma integral_speed_swap (a b : ℝ) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), speed b a t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), speed a b t := by
  have h := intervalIntegral.integral_comp_sub_left (speed b a) (Real.pi / 2)
    (a := (0 : ℝ)) (b := Real.pi / 2)
  simp only [sub_self, sub_zero] at h
  rw [← h]
  exact intervalIntegral.integral_congr (fun t _ => speed_pi_div_two_sub a b t)

private lemma perimeter_eq_four_integral (a b : ℝ) :
    perimeter a b = 4 * ∫ t in (0 : ℝ)..(Real.pi / 2), speed a b t := by
  unfold perimeter
  rw [intervalIntegral.integral_add
    ((continuous_speed a b).intervalIntegrable _ _)
    ((continuous_speed b a).intervalIntegrable _ _),
    integral_speed_swap a b]
  ring

private lemma perimeter_comm (a b : ℝ) : perimeter a b = perimeter b a := by
  rw [perimeter_eq_four_integral, perimeter_eq_four_integral, integral_speed_swap]

private lemma perimeter_eq_two_pi_integral (a b : ℝ) :
    perimeter a b = ∫ t in (0 : ℝ)..(2 * Real.pi), speed a b t := by
  have hi : ∀ u v : ℝ, IntervalIntegrable (speed a b) MeasureTheory.volume u v :=
    fun u v => (continuous_speed a b).intervalIntegrable u v
  have h01 : (∫ t in (0 : ℝ)..Real.pi, speed a b t) =
      (∫ t in (0 : ℝ)..(Real.pi / 2), speed a b t) +
        ∫ t in (Real.pi / 2)..Real.pi, speed a b t :=
    (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  have h12 : (∫ t in (0 : ℝ)..(2 * Real.pi), speed a b t) =
      (∫ t in (0 : ℝ)..Real.pi, speed a b t) +
        ∫ t in Real.pi..(2 * Real.pi), speed a b t :=
    (intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)).symm
  have hq2 : (∫ t in (Real.pi / 2)..Real.pi, speed a b t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), speed b a t := by
    have hs := intervalIntegral.integral_comp_add_right (speed a b) (Real.pi / 2)
      (a := (0 : ℝ)) (b := Real.pi / 2)
    have hpi : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    rw [zero_add, hpi] at hs
    rw [← hs]
    exact intervalIntegral.integral_congr (fun t _ => speed_add_pi_div_two a b t)
  have hhalf : (∫ t in Real.pi..(2 * Real.pi), speed a b t) =
      ∫ t in (0 : ℝ)..Real.pi, speed a b t := by
    have hs := intervalIntegral.integral_comp_add_right (speed a b) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    have h2pi : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [zero_add, h2pi] at hs
    rw [← hs]
    exact intervalIntegral.integral_congr (fun t _ => speed_add_pi a b t)
  rw [h12, hhalf, h01, hq2, integral_speed_swap a b, perimeter_eq_four_integral]
  ring

private lemma integral_periodic_two_pi {f : ℝ → ℝ} (hf : Continuous f)
    (hper : ∀ t, f (t + 2 * Real.pi) = f t) (c : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), f (t + c)) = ∫ t in (0 : ℝ)..(2 * Real.pi), f t := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f MeasureTheory.volume u v :=
    fun u v => hf.intervalIntegrable u v
  rw [intervalIntegral.integral_comp_add_right f c, zero_add]
  have hshift : (∫ t in (2 * Real.pi)..(2 * Real.pi + c), f t) = ∫ t in (0 : ℝ)..c, f t := by
    have hs := intervalIntegral.integral_comp_add_right f (2 * Real.pi) (a := 0) (b := c)
    rw [zero_add, add_comm c (2 * Real.pi)] at hs
    rw [← hs]
    exact intervalIntegral.integral_congr (fun t _ => hper t)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hi c (2 * Real.pi)) (hi (2 * Real.pi) (2 * Real.pi + c))
  rw [hshift] at hsplit
  have hfull := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 c) (hi c (2 * Real.pi))
  linarith

private lemma axisSlope_eq_four_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    axisSlope a b = 4 * ∫ t in (0 : ℝ)..(Real.pi / 2),
      a * (Real.cos t) ^ 2 / speed a b t := by
  unfold axisSlope
  let f1 : ℝ → ℝ := fun t => a * (Real.cos t) ^ 2 / speed a b t
  let f2 : ℝ → ℝ := fun t => a * (Real.sin t) ^ 2 / speed b a t
  have hc1 : Continuous f1 :=
    Continuous.div (by fun_prop) (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')
  have hc2 : Continuous f2 :=
    Continuous.div (by fun_prop) (continuous_speed b a) (fun t => (speed_pos hb ha t).ne')
  rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
  have hswap : (∫ t in (0 : ℝ)..(Real.pi / 2), f2 t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), f1 t := by
    have hs := intervalIntegral.integral_comp_sub_left f2 (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    simp only [sub_self, sub_zero] at hs
    rw [← hs]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [f1, f2, Real.sin_pi_div_two_sub, speed_pi_div_two_sub]
  rw [hswap]
  ring

private lemma axisSlope_eq_two_pi_integral {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    axisSlope a b = ∫ t in (0 : ℝ)..(2 * Real.pi),
      a * (Real.cos t) ^ 2 / speed a b t := by
  let f : ℝ → ℝ := fun t => a * (Real.cos t) ^ 2 / speed a b t
  let g : ℝ → ℝ := fun t => a * (Real.sin t) ^ 2 / speed b a t
  have hcf : Continuous f :=
    Continuous.div (by fun_prop) (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')
  have hi : ∀ u v : ℝ, IntervalIntegrable f MeasureTheory.volume u v :=
    fun u v => hcf.intervalIntegrable u v
  have h12 := (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 Real.pi) (hi Real.pi (2 * Real.pi))).symm
  have h01 := (intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (Real.pi / 2)) (hi (Real.pi / 2) Real.pi)).symm
  have hhalf : (∫ t in Real.pi..(2 * Real.pi), f t) = ∫ t in (0 : ℝ)..Real.pi, f t := by
    have hs := intervalIntegral.integral_comp_add_right f Real.pi (a := 0) (b := Real.pi)
    have h2 : Real.pi + Real.pi = 2 * Real.pi := by ring
    rw [zero_add, h2] at hs
    rw [← hs]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [f, Real.cos_add_pi, neg_sq, speed_add_pi]
  have hq2 : (∫ t in (Real.pi / 2)..Real.pi, f t) = ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
    have hs := intervalIntegral.integral_comp_add_right f (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    have hp : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    rw [zero_add, hp] at hs
    rw [← hs]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [f, g, Real.cos_add_pi_div_two, neg_sq, speed_add_pi_div_two]
  have hq2' : (∫ t in (0 : ℝ)..(Real.pi / 2), g t) = ∫ t in (0 : ℝ)..(Real.pi / 2), f t := by
    have hs := intervalIntegral.integral_comp_sub_left g (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    simp only [sub_self, sub_zero] at hs
    rw [← hs]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [f, g, Real.sin_pi_div_two_sub, speed_pi_div_two_sub]
  rw [h12, hhalf, h01, hq2, hq2', axisSlope_eq_four_integral ha hb]
  ring

private lemma perimeter_homog {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    perimeter (c * a) (c * b) = c * perimeter a b := by
  rw [perimeter_eq_four_integral, perimeter_eq_four_integral]
  have : (∫ t in (0 : ℝ)..(Real.pi / 2), speed (c * a) (c * b) t) =
      c * ∫ t in (0 : ℝ)..(Real.pi / 2), speed a b t := by
    simp_rw [speed_mul_left hc]
    exact intervalIntegral.integral_const_mul c _
  rw [this]
  ring

private lemma axisSlope_homog {c a b : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 < b) :
    axisSlope (c * a) (c * b) = axisSlope a b := by
  rw [axisSlope_eq_four_integral (mul_pos hc ha) (mul_pos hc hb),
    axisSlope_eq_four_integral ha hb]
  congr 1
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  rw [speed_mul_left hc.le]
  have hc0 : c ≠ 0 := hc.ne'
  field_simp

private lemma perimeter_self {r : ℝ} (hr : 0 ≤ r) : perimeter r r = 2 * Real.pi * r := by
  rw [perimeter_eq_four_integral]
  simp_rw [speed_self hr]
  rw [intervalIntegral.integral_const, smul_eq_mul]
  ring

private lemma integral_cos_sq_quarter :
    (∫ t in (0 : ℝ)..(Real.pi / 2), (Real.cos t) ^ 2) = Real.pi / 4 := by
  have hc : IntervalIntegrable (fun t => (Real.cos t) ^ 2) MeasureTheory.volume
      0 (Real.pi / 2) := (by fun_prop : Continuous fun t => (Real.cos t) ^ 2).intervalIntegrable _ _
  have hs : IntervalIntegrable (fun t => (Real.sin t) ^ 2) MeasureTheory.volume
      0 (Real.pi / 2) := (by fun_prop : Continuous fun t => (Real.sin t) ^ 2).intervalIntegrable _ _
  have heq : (∫ t in (0 : ℝ)..(Real.pi / 2), (Real.sin t) ^ 2) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.cos t) ^ 2 := by
    have h := intervalIntegral.integral_comp_sub_left (fun t => (Real.sin t) ^ 2) (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    simp only [sub_self, sub_zero, Real.sin_pi_div_two_sub] at h
    exact h.symm
  have hsum : (∫ t in (0 : ℝ)..(Real.pi / 2), ((Real.cos t) ^ 2 + (Real.sin t) ^ 2)) =
      Real.pi / 2 := by
    simp_rw [Real.cos_sq_add_sin_sq]
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  rw [intervalIntegral.integral_add hc hs, heq] at hsum
  linarith

private lemma axisSlope_self {r : ℝ} (hr : 0 < r) : axisSlope r r = Real.pi := by
  rw [axisSlope_eq_four_integral hr hr]
  have : (∫ t in (0 : ℝ)..(Real.pi / 2), r * (Real.cos t) ^ 2 / speed r r t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.cos t) ^ 2 := by
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [speed_self hr.le, mul_div_cancel_left₀ _ hr.ne']
  rw [this, integral_cos_sq_quarter]
  ring

private lemma euler_perimeter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * axisSlope a b + b * axisSlope b a = perimeter a b := by
  rw [axisSlope_eq_four_integral ha hb, axisSlope_eq_four_integral hb ha,
    perimeter_eq_four_integral]
  let f1 : ℝ → ℝ := fun t => a ^ 2 * (Real.cos t) ^ 2 / speed a b t
  let f2 : ℝ → ℝ := fun t => b ^ 2 * (Real.sin t) ^ 2 / speed a b t
  have hc1 : Continuous f1 :=
    Continuous.div (by fun_prop) (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')
  have hc2 : Continuous f2 :=
    Continuous.div (by fun_prop) (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')
  have h1 : a * (∫ t in (0 : ℝ)..(Real.pi / 2), a * (Real.cos t) ^ 2 / speed a b t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), f1 t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun t _ => by simp only [f1]; ring)
  have h2 : b * (∫ t in (0 : ℝ)..(Real.pi / 2), b * (Real.cos t) ^ 2 / speed b a t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), f2 t := by
    rw [← intervalIntegral.integral_const_mul]
    have hs := intervalIntegral.integral_comp_sub_left f2 (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    simp only [sub_self, sub_zero] at hs
    rw [← hs]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    simp only [f2, Real.sin_pi_div_two_sub, speed_pi_div_two_sub]
    ring
  have hsum : (∫ t in (0 : ℝ)..(Real.pi / 2), f1 t) + (∫ t in (0 : ℝ)..(Real.pi / 2), f2 t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), speed a b t := by
    rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have hsp : 0 < speed a b t := speed_pos ha hb t
    simp only [f1, f2]
    rw [← add_div, div_eq_iff hsp.ne', ← sq, speed_sq]
    ring
  linarith

private lemma integral_cos_quarter :
    (∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t) = 1 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2), HasDerivAt Real.sin (Real.cos t) t :=
    fun t _ => Real.hasDerivAt_sin t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Real.continuous_cos.intervalIntegrable _ _), Real.sin_pi_div_two, Real.sin_zero, sub_zero]

private lemma integral_sin_quarter :
    (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t) = 1 := by
  have hs := intervalIntegral.integral_comp_sub_left Real.sin (Real.pi / 2)
    (a := 0) (b := Real.pi / 2)
  simp only [sub_self, sub_zero, Real.sin_pi_div_two_sub] at hs
  rw [← hs, integral_cos_quarter]

private lemma integral_pos_of_continuousOn {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hfc : ContinuousOn f (Set.Icc u v)) (hfn : ∀ t ∈ Set.Icc u v, 0 ≤ f t)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc u v) (hpos : 0 < f t₀) :
    0 < ∫ t in u..v, f t := by
  have hcont : ContinuousWithinAt f (Set.Icc u v) t₀ := hfc t₀ ht₀
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont (f t₀ / 2) (half_pos hpos)
  let p := max u (t₀ - δ / 2)
  let q := min v (t₀ + δ / 2)
  have hpq : p < q := by
    simp only [p, q, lt_min_iff, max_lt_iff]
    exact ⟨⟨huv, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hpu : u ≤ p := le_max_left _ _
  have hqv : q ≤ v := min_le_left _ _
  have hsub : ∀ t ∈ Set.Icc p q, f t₀ / 2 ≤ f t := by
    intro t ht
    have htI : t ∈ Set.Icc u v := ⟨le_trans hpu ht.1, le_trans ht.2 hqv⟩
    have hdist : dist t t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : t₀ - δ / 2 ≤ t := le_trans (le_max_right _ _) ht.1
      have h2 : t ≤ t₀ + δ / 2 := le_trans ht.2 (min_le_right _ _)
      constructor <;> linarith
    have hb := hball htI hdist
    rw [Real.dist_eq, abs_lt] at hb
    linarith
  have hi : ∀ x y, x ∈ Set.Icc u v → y ∈ Set.Icc u v → x ≤ y →
      IntervalIntegrable f MeasureTheory.volume x y := by
    intro x y hx hy hxy
    exact (hfc.mono (by
      rw [Set.uIcc_of_le hxy]
      exact fun z hz => ⟨le_trans hx.1 hz.1, le_trans hz.2 hy.2⟩)).intervalIntegrable
  have hpI : p ∈ Set.Icc u v := ⟨hpu, le_trans hpq.le hqv⟩
  have hqI : q ∈ Set.Icc u v := ⟨le_trans hpu hpq.le, hqv⟩
  have huI : u ∈ Set.Icc u v := ⟨le_rfl, huv.le⟩
  have hvI : v ∈ Set.Icc u v := ⟨huv.le, le_rfl⟩
  have h1 : 0 ≤ ∫ t in u..p, f t :=
    intervalIntegral.integral_nonneg hpu (fun t ht => hfn t ⟨ht.1, le_trans ht.2 hpI.2⟩)
  have h3 : 0 ≤ ∫ t in q..v, f t :=
    intervalIntegral.integral_nonneg hqv (fun t ht => hfn t ⟨le_trans hqI.1 ht.1, ht.2⟩)
  have h2 : (q - p) * (f t₀ / 2) ≤ ∫ t in p..q, f t := by
    have hc : (∫ _t in p..q, f t₀ / 2) = (q - p) * (f t₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    rw [← hc]
    exact intervalIntegral.integral_mono_on hpq.le intervalIntegrable_const
      (hi p q hpI hqI hpq.le) hsub
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hi u p huI hpI hpu) (hi p q hpI hqI hpq.le)
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hi u q huI hqI (le_trans hpu hpq.le)) (hi q v hqI hvI hqv)
  have hmid : 0 < (q - p) * (f t₀ / 2) := mul_pos (sub_pos.mpr hpq) (half_pos hpos)
  linarith

private lemma four_mul_max_lt_perimeter {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    4 * max a b < perimeter a b := by
  have hleft : ∀ x y : ℝ, 0 < x → 0 < y → 4 * x < perimeter x y := by
    intro x y hx hy
    rw [perimeter_eq_four_integral]
    have h1 : (∫ t in (0 : ℝ)..(Real.pi / 2), x * Real.cos t) = x := by
      rw [intervalIntegral.integral_const_mul, integral_cos_quarter, mul_one]
    have hdiff : 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), (speed x y t - x * Real.cos t) := by
      refine integral_pos_of_continuousOn (by positivity)
        ((continuous_speed x y).sub (by fun_prop)).continuousOn (fun t ht => ?_)
        (t₀ := Real.pi / 2) ⟨by positivity, le_rfl⟩ ?_
      · have hc : 0 ≤ x * Real.cos t := mul_nonneg hx.le (Real.cos_nonneg_of_mem_Icc
          ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
        have : x * Real.cos t ≤ speed x y t := by
          rw [← Real.sqrt_sq hc]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        linarith
      · simp [speed, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.sqrt_sq hy.le, hy]
    rw [intervalIntegral.integral_sub ((continuous_speed x y).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => x * Real.cos t).intervalIntegrable _ _), h1] at hdiff
    linarith
  rcases max_cases a b with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hleft a b ha hb
  · rw [h, perimeter_comm]; exact hleft b a hb ha

private lemma perimeter_le_four_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    perimeter a b ≤ 4 * (a + b) := by
  rw [perimeter_eq_four_integral]
  have hle : (∫ t in (0 : ℝ)..(Real.pi / 2), speed a b t) ≤
      ∫ t in (0 : ℝ)..(Real.pi / 2), (a * Real.cos t + b * Real.sin t) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((continuous_speed a b).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => a * Real.cos t + b * Real.sin t).intervalIntegrable _ _)
      (fun t ht => ?_)
    have hc : 0 ≤ Real.cos t := Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hs : 0 ≤ Real.sin t := Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * Real.cos t + b * Real.sin t)]
    exact Real.sqrt_le_sqrt (by linarith only [mul_nonneg (mul_nonneg ha hc) (mul_nonneg hb hs)])
  have hrhs : (∫ t in (0 : ℝ)..(Real.pi / 2), (a * Real.cos t + b * Real.sin t)) = a + b := by
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t => a * Real.cos t).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun t => b * Real.sin t).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_quarter, integral_sin_quarter]
    ring
  linarith

private lemma axisSlope_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < axisSlope a b := by
  rw [axisSlope_eq_four_integral ha hb]
  have hcont : Continuous (fun t => a * (Real.cos t) ^ 2 / speed a b t) :=
    Continuous.div (by fun_prop) (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')
  have hpos : 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), a * (Real.cos t) ^ 2 / speed a b t := by
    refine integral_pos_of_continuousOn (by positivity) hcont.continuousOn
      (fun t _ => div_nonneg (by positivity) (speed_nonneg a b t))
      (t₀ := 0) ⟨le_rfl, by positivity⟩ ?_
    simp [speed, Real.sqrt_sq ha.le, ha]
  linarith

private lemma axisSlope_lt_four {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : axisSlope a b < 4 := by
  rw [axisSlope_eq_four_integral ha hb]
  let f : ℝ → ℝ := fun t => a * (Real.cos t) ^ 2 / speed a b t
  have hcf : Continuous f :=
    Continuous.div (by fun_prop) (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')
  have hdiff : 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.cos t - f t) := by
    refine integral_pos_of_continuousOn (by positivity)
      (Real.continuous_cos.sub hcf).continuousOn (fun t ht => ?_)
      (t₀ := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    · have hc : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have hsp : 0 < speed a b t := speed_pos ha hb t
      have hac : a * Real.cos t ≤ speed a b t := by
        rw [← Real.sqrt_sq (mul_nonneg ha.le hc)]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      have : f t ≤ Real.cos t := by
        simp only [f]
        rw [div_le_iff₀ hsp]
        nlinarith
      linarith
    · have hc : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
      have hs : 0 < Real.sin (Real.pi / 4) := by rw [Real.sin_pi_div_four]; positivity
      have hsp : 0 < speed a b (Real.pi / 4) := speed_pos ha hb _
      have hlt : a * Real.cos (Real.pi / 4) < speed a b (Real.pi / 4) := by
        rw [← Real.sqrt_sq (mul_nonneg ha.le hc.le)]
        exact Real.sqrt_lt_sqrt (by positivity)
          (lt_add_of_pos_right _ (sq_pos_of_pos (mul_pos hb hs)))
      have : f (Real.pi / 4) < Real.cos (Real.pi / 4) := by
        simp only [f]
        rw [div_lt_iff₀ hsp]
        nlinarith
      linarith
  rw [intervalIntegral.integral_sub (Real.continuous_cos.intervalIntegrable _ _)
    (hcf.intervalIntegrable _ _), integral_cos_quarter] at hdiff
  linarith

/-- Uniform algebraic Taylor remainder for `s ↦ √s`, avoiding dominated-convergence imports. -/
private lemma sqrt_linear_approx {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |Real.sqrt v - Real.sqrt u - (v - u) / (2 * Real.sqrt u)| ≤
      (v - u) ^ 2 / (2 * Real.sqrt u * (Real.sqrt v + Real.sqrt u) ^ 2) := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
  have hsv : 0 < Real.sqrt v := Real.sqrt_pos.mpr hv
  have hdiff : Real.sqrt v - Real.sqrt u = (v - u) / (Real.sqrt v + Real.sqrt u) := by
    rw [eq_div_iff (by positivity)]
    nlinarith [Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  have hid : Real.sqrt v - Real.sqrt u - (v - u) / (2 * Real.sqrt u) =
      -((v - u) ^ 2) / (2 * Real.sqrt u * (Real.sqrt v + Real.sqrt u) ^ 2) := by
    have h1 : Real.sqrt v - Real.sqrt u - (v - u) / (2 * Real.sqrt u) =
        (v - u) * (Real.sqrt u - Real.sqrt v) /
          (2 * Real.sqrt u * (Real.sqrt v + Real.sqrt u)) := by
      rw [hdiff]
      field_simp
      ring
    rw [h1]
    have h2 : Real.sqrt u - Real.sqrt v = -(v - u) / (Real.sqrt v + Real.sqrt u) := by
      rw [neg_div]; linarith [hdiff]
    rw [h2]
    field_simp
  rw [hid, abs_div, abs_neg, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity)]

private lemma hasDerivAt_perimeter_fst {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun x => perimeter x b) (axisSlope a b) a := by
  rw [hasDerivAt_iff_tendsto]
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  let m : ℝ := min (a / 2) b
  have hm : 0 < m := lt_min (half_pos ha) hb
  let C : ℝ := 2 * Real.pi * ((5 * a / 2) ^ 2 / (2 * m ^ 3) + 1 / (2 * m))
  have hC : 0 < C := by positivity
  refine ⟨min (a / 2) (ε / (C + 1)), lt_min (half_pos ha) (by positivity), ?_⟩
  intro x hx
  rw [Real.dist_eq] at hx
  set h : ℝ := x - a
  have hha : |h| < a / 2 := lt_of_lt_of_le hx (min_le_left _ _)
  have hhe : |h| < ε / (C + 1) := lt_of_lt_of_le hx (min_le_right _ _)
  by_cases hh0 : h = 0
  · simp [hh0, show x = a by linarith, hε]
  · have hxpos : 0 < x := by rw [abs_lt] at hha; linarith
    have hxm : m ≤ min x b := le_min (le_trans (min_le_left _ _)
      (by rw [abs_lt] at hha; linarith)) (min_le_right _ _)
    have ham : m ≤ min a b := le_min (le_trans (min_le_left _ _) (by linarith))
      (min_le_right _ _)
    have hxa_le : |x + a| ≤ 5 * a / 2 := by
      rw [abs_lt] at hha; rw [abs_le]; constructor <;> linarith
    have hdiff : perimeter x b - perimeter a b - h * axisSlope a b =
        4 * ∫ t in (0 : ℝ)..(Real.pi / 2),
          (speed x b t - speed a b t - h * (a * (Real.cos t) ^ 2 / speed a b t)) := by
      rw [perimeter_eq_four_integral, perimeter_eq_four_integral,
        axisSlope_eq_four_integral ha hb]
      let g : ℝ → ℝ := fun t => a * (Real.cos t) ^ 2 / speed a b t
      have hcg : Continuous g :=
        Continuous.div (by fun_prop) (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')
      have h1 := intervalIntegral.integral_sub
        ((continuous_speed x b).intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
        ((continuous_speed a b).intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
      have h2 := intervalIntegral.integral_sub (f := fun t => speed x b t - speed a b t)
        (g := fun t => h * g t)
        (((continuous_speed x b).sub (continuous_speed a b)).intervalIntegrable
          (μ := MeasureTheory.volume) 0 (Real.pi / 2))
        ((hcg.const_mul h).intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
      dsimp only [g] at h2
      rw [h2, h1, intervalIntegral.integral_const_mul]
      ring
    have hpt : ∀ t : ℝ,
        |speed x b t - speed a b t - h * (a * (Real.cos t) ^ 2 / speed a b t)| ≤
          ((5 * a / 2) ^ 2 / (2 * m ^ 3) + 1 / (2 * m)) * h ^ 2 := by
      intro t
      set u := (a * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2
      set v := (x * Real.cos t) ^ 2 + (b * Real.sin t) ^ 2
      have hsu : m ≤ Real.sqrt u := le_trans ham (min_le_speed ha hb t)
      have hsv : m ≤ Real.sqrt v := le_trans hxm (min_le_speed hxpos hb t)
      have hu : 0 < u := Real.sqrt_pos.mp (lt_of_lt_of_le hm hsu)
      have hv : 0 < v := Real.sqrt_pos.mp (lt_of_lt_of_le hm hsv)
      have hvu : v - u = h * (x + a) * (Real.cos t) ^ 2 := by
        simp only [u, v, h]; ring
      have hsplit : speed x b t - speed a b t - h * (a * (Real.cos t) ^ 2 / speed a b t) =
          (Real.sqrt v - Real.sqrt u - (v - u) / (2 * Real.sqrt u)) +
            h ^ 2 * (Real.cos t) ^ 2 / (2 * Real.sqrt u) := by
        simp only [speed, u, v]
        rw [hvu]
        have hs0 : Real.sqrt u ≠ 0 := (lt_of_lt_of_le hm hsu).ne'
        have hxah : x + a = 2 * a + h := by simp only [h]; ring
        rw [hxah]
        field_simp
        ring
      rw [hsplit]
      have hc2 : (Real.cos t) ^ 2 ≤ 1 := by
        linarith only [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.sin t)]
      have ht1 : |Real.sqrt v - Real.sqrt u - (v - u) / (2 * Real.sqrt u)| ≤
          ((5 * a / 2) ^ 2 / (2 * m ^ 3)) * h ^ 2 := by
        refine le_trans (sqrt_linear_approx hu hv) ?_
        have hnum : (v - u) ^ 2 ≤ (5 * a / 2) ^ 2 * h ^ 2 := by
          rw [hvu]
          have h1 : (x + a) ^ 2 ≤ (5 * a / 2) ^ 2 := by
            rw [← sq_abs (x + a)]
            exact pow_le_pow_left₀ (abs_nonneg _) hxa_le 2
          have h2 : ((Real.cos t) ^ 2) ^ 2 ≤ 1 := by nlinarith only [hc2, sq_nonneg (Real.cos t)]
          calc (h * (x + a) * Real.cos t ^ 2) ^ 2
              = (x + a) ^ 2 * h ^ 2 * (Real.cos t ^ 2) ^ 2 := by ring
            _ ≤ (x + a) ^ 2 * h ^ 2 * 1 := by gcongr
            _ = (x + a) ^ 2 * h ^ 2 := mul_one _
            _ ≤ (5 * a / 2) ^ 2 * h ^ 2 := by gcongr
        have hden : 2 * m ^ 3 ≤ 2 * Real.sqrt u * (Real.sqrt v + Real.sqrt u) ^ 2 := by
          have hsum : m ≤ Real.sqrt v + Real.sqrt u := by linarith
          have hsq : m ^ 2 ≤ (Real.sqrt v + Real.sqrt u) ^ 2 :=
            pow_le_pow_left₀ hm.le hsum 2
          calc 2 * m ^ 3 = (2 * m) * m ^ 2 := by ring
            _ ≤ (2 * Real.sqrt u) * (Real.sqrt v + Real.sqrt u) ^ 2 :=
                mul_le_mul (by linarith) hsq (sq_nonneg m) (by positivity)
        calc (v - u) ^ 2 / (2 * Real.sqrt u * (Real.sqrt v + Real.sqrt u) ^ 2)
            ≤ ((5 * a / 2) ^ 2 * h ^ 2) / (2 * m ^ 3) :=
                div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = ((5 * a / 2) ^ 2 / (2 * m ^ 3)) * h ^ 2 := by ring
      have ht2 : |h ^ 2 * (Real.cos t) ^ 2 / (2 * Real.sqrt u)| ≤ (1 / (2 * m)) * h ^ 2 := by
        rw [abs_of_nonneg (by positivity)]
        calc h ^ 2 * Real.cos t ^ 2 / (2 * Real.sqrt u)
            ≤ (h ^ 2 * 1) / (2 * m) :=
                div_le_div₀ (by positivity) (by gcongr) (by positivity) (by linarith)
          _ = (1 / (2 * m)) * h ^ 2 := by ring
      refine le_trans (abs_add_le _ _) ?_
      linarith
    let K : ℝ := (5 * a / 2) ^ 2 / (2 * m ^ 3) + 1 / (2 * m)
    have hint : |∫ t in (0 : ℝ)..(Real.pi / 2),
        (speed x b t - speed a b t - h * (a * (Real.cos t) ^ 2 / speed a b t))| ≤
          (Real.pi / 2) * (K * h ^ 2) := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := Real.pi / 2) (C := K * h ^ 2)
        (f := fun t => speed x b t - speed a b t - h * (a * (Real.cos t) ^ 2 / speed a b t))
        (fun t _ => by rw [Real.norm_eq_abs]; exact hpt t)
      rw [Real.norm_eq_abs, sub_zero, abs_of_pos (half_pos Real.pi_pos)] at h1
      linarith
    have htot : |perimeter x b - perimeter a b - h * axisSlope a b| ≤ C * h ^ 2 := by
      rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hCK : 4 * ((Real.pi / 2) * (K * h ^ 2)) = C * h ^ 2 := by
        simp only [C, K]; ring
      linarith
    have hgoal : dist (‖h‖⁻¹ * ‖perimeter x b - perimeter a b - h • axisSlope a b‖) 0 =
        |h|⁻¹ * |perimeter x b - perimeter a b - h * axisSlope a b| := by
      simp only [dist_zero_right, Real.norm_eq_abs, smul_eq_mul, abs_mul, abs_inv, abs_abs]
    rw [hgoal]
    have habs : |h|⁻¹ * |perimeter x b - perimeter a b - h * axisSlope a b| ≤ C * |h| := by
      have hhpos : 0 < |h| := abs_pos.mpr hh0
      calc |h|⁻¹ * |perimeter x b - perimeter a b - h * axisSlope a b|
          ≤ |h|⁻¹ * (C * |h| ^ 2) := by
              rw [sq_abs]; exact mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hhpos.le)
        _ = C * |h| := by field_simp
    calc |h|⁻¹ * |perimeter x b - perimeter a b - h * axisSlope a b|
        ≤ C * |h| := habs
      _ < C * (ε / (C + 1)) := mul_lt_mul_of_pos_left hhe hC
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma hasDerivAt_perimeter_snd {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    HasDerivAt (fun y => perimeter a y) (axisSlope b a) b := by
  simpa [perimeter_comm a] using hasDerivAt_perimeter_fst hb ha

private lemma continuous_perimeter : Continuous (fun p : ℝ × ℝ => perimeter p.1 p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  refine ⟨ε / (4 * Real.pi + 1), by positivity, ?_⟩
  intro q hq
  have hd1 : |q.1 - p.1| ≤ dist q p := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have hd2 : |q.2 - p.2| ≤ dist q p := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have hpt : ∀ t : ℝ, |speed q.1 q.2 t - speed p.1 p.2 t| ≤ 2 * dist q p := by
    intro t
    have htri : ∀ u1 u2 v1 v2 : ℝ,
        |Real.sqrt (u1 ^ 2 + u2 ^ 2) - Real.sqrt (v1 ^ 2 + v2 ^ 2)| ≤
          Real.sqrt ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) := by
      intro u1 u2 v1 v2
      rw [abs_le]
      have hcs : ∀ x1 x2 y1 y2 : ℝ,
          x1 * y1 + x2 * y2 ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2) * Real.sqrt (y1 ^ 2 + y2 ^ 2) := by
        intro x1 x2 y1 y2
        by_cases h : x1 * y1 + x2 * y2 ≤ 0
        · exact le_trans h (by positivity)
        · rw [← Real.sqrt_sq (le_of_not_ge h), ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (x1 * y2 - x2 * y1)])
      have hadd : ∀ x1 x2 y1 y2 : ℝ,
          Real.sqrt ((x1 + y1) ^ 2 + (x2 + y2) ^ 2) ≤
            Real.sqrt (x1 ^ 2 + x2 ^ 2) + Real.sqrt (y1 ^ 2 + y2 ^ 2) := by
        intro x1 x2 y1 y2
        rw [← Real.sqrt_sq (by positivity :
          0 ≤ Real.sqrt (x1 ^ 2 + x2 ^ 2) + Real.sqrt (y1 ^ 2 + y2 ^ 2))]
        apply Real.sqrt_le_sqrt
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ x1 ^ 2 + x2 ^ 2),
          Real.sq_sqrt (by positivity : 0 ≤ y1 ^ 2 + y2 ^ 2), hcs x1 x2 y1 y2]
      constructor
      · have := hadd (u1 - v1) (u2 - v2) v1 v2
        have he1 : u1 - v1 + v1 = u1 := sub_add_cancel u1 v1
        have he2 : u2 - v2 + v2 = u2 := sub_add_cancel u2 v2
        have hs : Real.sqrt ((v1 - u1) ^ 2 + (v2 - u2) ^ 2) =
            Real.sqrt ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) := by ring_nf
        have h' := hadd (v1 - u1) (v2 - u2) u1 u2
        rw [sub_add_cancel, sub_add_cancel, hs] at h'
        linarith
      · have h' := hadd (u1 - v1) (u2 - v2) v1 v2
        rw [sub_add_cancel, sub_add_cancel] at h'
        linarith
    refine le_trans (htri _ _ _ _) ?_
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * dist q p)]
    apply Real.sqrt_le_sqrt
    have hc2 : (Real.cos t) ^ 2 ≤ 1 := by
      linarith only [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.sin t)]
    have hs2 : (Real.sin t) ^ 2 ≤ 1 := by
      linarith only [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.cos t)]
    have h1 : (q.1 - p.1) ^ 2 ≤ dist q p ^ 2 := by
      rw [← sq_abs (q.1 - p.1)]; exact pow_le_pow_left₀ (abs_nonneg _) hd1 2
    have h2 : (q.2 - p.2) ^ 2 ≤ dist q p ^ 2 := by
      rw [← sq_abs (q.2 - p.2)]; exact pow_le_pow_left₀ (abs_nonneg _) hd2 2
    calc (q.1 * Real.cos t - p.1 * Real.cos t) ^ 2 + (q.2 * Real.sin t - p.2 * Real.sin t) ^ 2
        = (q.1 - p.1) ^ 2 * Real.cos t ^ 2 + (q.2 - p.2) ^ 2 * Real.sin t ^ 2 := by ring
      _ ≤ dist q p ^ 2 * 1 + dist q p ^ 2 * 1 := add_le_add (by gcongr) (by gcongr)
      _ ≤ (2 * dist q p) ^ 2 := by linarith only [sq_nonneg (dist q p)]
  rw [Real.dist_eq, perimeter_eq_four_integral, perimeter_eq_four_integral, ← mul_sub,
    ← intervalIntegral.integral_sub ((continuous_speed q.1 q.2).intervalIntegrable _ _)
      ((continuous_speed p.1 p.2).intervalIntegrable _ _),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := Real.pi / 2) (C := 2 * dist q p)
    (f := fun t => speed q.1 q.2 t - speed p.1 p.2 t)
    (fun t _ => by simpa [Real.norm_eq_abs] using hpt t)
  simp only [Real.norm_eq_abs, sub_zero, abs_of_pos (half_pos Real.pi_pos)] at hint
  calc 4 * |∫ t in (0 : ℝ)..(Real.pi / 2), (speed q.1 q.2 t - speed p.1 p.2 t)|
      ≤ 4 * (2 * dist q p * (Real.pi / 2)) := by linarith
    _ = 4 * Real.pi * dist q p := by ring
    _ < 4 * Real.pi * (ε / (4 * Real.pi + 1)) :=
        mul_lt_mul_of_pos_left hq (by positivity)
    _ < (4 * Real.pi + 1) * (ε / (4 * Real.pi + 1)) :=
        mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma continuousOn_axisSlope :
    ContinuousOn (fun p : ℝ × ℝ => axisSlope p.1 p.2)
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := by
  intro p ⟨hp1, hp2⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let m : ℝ := min p.1 p.2 / 2
  have hm : 0 < m := half_pos (lt_min hp1 hp2)
  let M : ℝ := max p.1 p.2 + m
  have hM : 0 < M := by positivity
  let L : ℝ := 2 * Real.pi * (1 / m + 2 * M / m ^ 2)
  have hL : 0 < L := by positivity
  refine ⟨min m (ε / (L + 1)), lt_min hm (by positivity), ?_⟩
  intro q ⟨hq1, hq2⟩ hqp
  have hd1 : |q.1 - p.1| ≤ dist q p := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_left _ _
  have hd2 : |q.2 - p.2| ≤ dist q p := by rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
  have hdm : dist q p < m := lt_of_lt_of_le hqp (min_le_left _ _)
  have hde : dist q p < ε / (L + 1) := lt_of_lt_of_le hqp (min_le_right _ _)
  have hqm1 : m ≤ q.1 := by
    have : 2 * m ≤ p.1 := by simp only [m]; linarith [min_le_left p.1 p.2]
    linarith [abs_le.mp hd1]
  have hqm2 : m ≤ q.2 := by
    have : 2 * m ≤ p.2 := by simp only [m]; linarith [min_le_right p.1 p.2]
    linarith [abs_le.mp hd2]
  have hpm : m ≤ min p.1 p.2 := by simp only [m]; linarith [lt_min hp1 hp2]
  have hq1M : q.1 ≤ M := by
    have : p.1 ≤ max p.1 p.2 := le_max_left _ _
    linarith [abs_le.mp hd1]
  have hpt : ∀ t : ℝ,
      |q.1 * Real.cos t ^ 2 / speed q.1 q.2 t - p.1 * Real.cos t ^ 2 / speed p.1 p.2 t| ≤
        (1 / m + 2 * M / m ^ 2) * dist q p := by
    intro t
    have hsq : m ≤ speed q.1 q.2 t := le_trans (le_min hqm1 hqm2) (min_le_speed hq1 hq2 t)
    have hsp : m ≤ speed p.1 p.2 t := le_trans hpm (min_le_speed hp1 hp2 t)
    have hsq0 : 0 < speed q.1 q.2 t := lt_of_lt_of_le hm hsq
    have hsp0 : 0 < speed p.1 p.2 t := lt_of_lt_of_le hm hsp
    have hspdiff : |speed q.1 q.2 t - speed p.1 p.2 t| ≤ 2 * dist q p := by
      have hnum : |(q.1 * Real.cos t) ^ 2 + (q.2 * Real.sin t) ^ 2 -
          ((p.1 * Real.cos t) ^ 2 + (p.2 * Real.sin t) ^ 2)| ≤
            2 * (speed q.1 q.2 t + speed p.1 p.2 t) * dist q p := by
        have hid : (q.1 * Real.cos t) ^ 2 + (q.2 * Real.sin t) ^ 2 -
            ((p.1 * Real.cos t) ^ 2 + (p.2 * Real.sin t) ^ 2) =
            (q.1 - p.1) * (q.1 * Real.cos t + p.1 * Real.cos t) * Real.cos t +
            (q.2 - p.2) * (q.2 * Real.sin t + p.2 * Real.sin t) * Real.sin t := by ring
        rw [hid]
        have hqc : |q.1 * Real.cos t| ≤ speed q.1 q.2 t := by
          rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        have hpc : |p.1 * Real.cos t| ≤ speed p.1 p.2 t := by
          rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
        have hqs : |q.2 * Real.sin t| ≤ speed q.1 q.2 t := by
          rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        have hps : |p.2 * Real.sin t| ≤ speed p.1 p.2 t := by
          rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
          exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
        have hab1 : |q.1 * Real.cos t + p.1 * Real.cos t| ≤
            speed q.1 q.2 t + speed p.1 p.2 t :=
          le_trans (abs_add_le _ _) (add_le_add hqc hpc)
        have hab2 : |q.2 * Real.sin t + p.2 * Real.sin t| ≤
            speed q.1 q.2 t + speed p.1 p.2 t :=
          le_trans (abs_add_le _ _) (add_le_add hqs hps)
        have hc1 : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
        have hs1 : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
        have ht1 : |(q.1 - p.1) * (q.1 * Real.cos t + p.1 * Real.cos t) * Real.cos t| ≤
            dist q p * (speed q.1 q.2 t + speed p.1 p.2 t) := by
          rw [abs_mul, abs_mul]
          calc |q.1 - p.1| * |q.1 * Real.cos t + p.1 * Real.cos t| * |Real.cos t|
              ≤ dist q p * (speed q.1 q.2 t + speed p.1 p.2 t) * 1 :=
                mul_le_mul (mul_le_mul hd1 hab1 (abs_nonneg _) dist_nonneg) hc1
                  (abs_nonneg _) (by positivity)
            _ = dist q p * (speed q.1 q.2 t + speed p.1 p.2 t) := mul_one _
        have ht2 : |(q.2 - p.2) * (q.2 * Real.sin t + p.2 * Real.sin t) * Real.sin t| ≤
            dist q p * (speed q.1 q.2 t + speed p.1 p.2 t) := by
          rw [abs_mul, abs_mul]
          calc |q.2 - p.2| * |q.2 * Real.sin t + p.2 * Real.sin t| * |Real.sin t|
              ≤ dist q p * (speed q.1 q.2 t + speed p.1 p.2 t) * 1 :=
                mul_le_mul (mul_le_mul hd2 hab2 (abs_nonneg _) dist_nonneg) hs1
                  (abs_nonneg _) (by positivity)
            _ = dist q p * (speed q.1 q.2 t + speed p.1 p.2 t) := mul_one _
        refine le_trans (abs_add_le _ _) ?_
        linarith
      have hprod : |speed q.1 q.2 t - speed p.1 p.2 t| *
          (speed q.1 q.2 t + speed p.1 p.2 t) =
          |(q.1 * Real.cos t) ^ 2 + (q.2 * Real.sin t) ^ 2 -
            ((p.1 * Real.cos t) ^ 2 + (p.2 * Real.sin t) ^ 2)| := by
        rw [← abs_of_pos (add_pos hsq0 hsp0), ← abs_mul]
        congr 1
        nlinarith only [speed_sq q.1 q.2 t, speed_sq p.1 p.2 t]
      nlinarith only [hprod, hnum, add_pos hsq0 hsp0]
    have hc2 : Real.cos t ^ 2 ≤ 1 := by
      linarith only [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.sin t)]
    have hsplit : q.1 * Real.cos t ^ 2 / speed q.1 q.2 t -
        p.1 * Real.cos t ^ 2 / speed p.1 p.2 t =
        (q.1 - p.1) * Real.cos t ^ 2 / speed p.1 p.2 t +
        q.1 * Real.cos t ^ 2 * (speed p.1 p.2 t - speed q.1 q.2 t) /
          (speed q.1 q.2 t * speed p.1 p.2 t) := by
      field_simp; ring
    rw [hsplit]
    have ha1 : |(q.1 - p.1) * Real.cos t ^ 2 / speed p.1 p.2 t| ≤ (1 / m) * dist q p := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos t)), abs_of_pos hsp0]
      calc |q.1 - p.1| * Real.cos t ^ 2 / speed p.1 p.2 t
          ≤ (dist q p * 1) / m :=
            div_le_div₀ (mul_nonneg dist_nonneg zero_le_one)
              (mul_le_mul hd1 hc2 (sq_nonneg (Real.cos t)) dist_nonneg) hm hsp
        _ = (1 / m) * dist q p := by ring
    have ha2 : |q.1 * Real.cos t ^ 2 * (speed p.1 p.2 t - speed q.1 q.2 t) /
        (speed q.1 q.2 t * speed p.1 p.2 t)| ≤ (2 * M / m ^ 2) * dist q p := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hq1, abs_of_nonneg (sq_nonneg (Real.cos t)),
        abs_sub_comm, abs_of_pos (mul_pos hsq0 hsp0)]
      calc q.1 * Real.cos t ^ 2 * |speed q.1 q.2 t - speed p.1 p.2 t| /
            (speed q.1 q.2 t * speed p.1 p.2 t)
          ≤ (M * 1 * (2 * dist q p)) / (m * m) :=
            div_le_div₀ (by positivity)
              (mul_le_mul (mul_le_mul hq1M hc2 (sq_nonneg (Real.cos t)) hM.le) hspdiff
                (abs_nonneg _) (by positivity))
              (mul_pos hm hm) (mul_le_mul hsq hsp hm.le hsq0.le)
        _ = (2 * M / m ^ 2) * dist q p := by ring
    exact le_trans (abs_add_le _ _) (by linarith)
  rw [Real.dist_eq, axisSlope_eq_four_integral hq1 hq2, axisSlope_eq_four_integral hp1 hp2,
    ← mul_sub]
  have hcq : Continuous (fun t => q.1 * Real.cos t ^ 2 / speed q.1 q.2 t) :=
    Continuous.div (by fun_prop) (continuous_speed q.1 q.2) (fun t => (speed_pos hq1 hq2 t).ne')
  have hcp : Continuous (fun t => p.1 * Real.cos t ^ 2 / speed p.1 p.2 t) :=
    Continuous.div (by fun_prop) (continuous_speed p.1 p.2) (fun t => (speed_pos hp1 hp2 t).ne')
  rw [← intervalIntegral.integral_sub
      (hcq.intervalIntegrable (μ := MeasureTheory.volume) _ _)
      (hcp.intervalIntegrable (μ := MeasureTheory.volume) _ _),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := Real.pi / 2) (C := (1 / m + 2 * M / m ^ 2) * dist q p)
    (f := fun t => q.1 * Real.cos t ^ 2 / speed q.1 q.2 t -
      p.1 * Real.cos t ^ 2 / speed p.1 p.2 t)
    (fun t _ => by rw [Real.norm_eq_abs]; exact hpt t)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos (half_pos Real.pi_pos)] at hint
  have hLval : 4 * ((1 / m + 2 * M / m ^ 2) * dist q p * (Real.pi / 2)) = L * dist q p := by
    simp only [L]; ring
  calc 4 * |∫ t in (0 : ℝ)..(Real.pi / 2),
        (q.1 * Real.cos t ^ 2 / speed q.1 q.2 t - p.1 * Real.cos t ^ 2 / speed p.1 p.2 t)|
      ≤ L * dist q p := by linarith
    _ < L * (ε / (L + 1)) := mul_lt_mul_of_pos_left hde hL
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma strictMonoOn_axisSlope_fst {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun a => axisSlope a b) (Set.Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  simp only [Set.mem_Ioi] at ha₁ ha₂
  dsimp only
  rw [axisSlope_eq_four_integral ha₁ hb, axisSlope_eq_four_integral ha₂ hb]
  let f : ℝ → ℝ → ℝ := fun a t => a * Real.cos t ^ 2 / speed a b t
  have hcf : ∀ {a}, 0 < a → Continuous (f a) := fun {a} ha =>
    Continuous.div (by fun_prop) (continuous_speed a b) (fun t => (speed_pos ha hb t).ne')
  have hpos : 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), (f a₂ t - f a₁ t) := by
    refine integral_pos_of_continuousOn (by positivity)
      ((hcf ha₂).sub (hcf ha₁)).continuousOn (fun t _ => ?_)
      (t₀ := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ ?_
    · have hs1 : 0 < speed a₁ b t := speed_pos ha₁ hb t
      have hs2 : 0 < speed a₂ b t := speed_pos ha₂ hb t
      have hle : a₁ * speed a₂ b t ≤ a₂ * speed a₁ b t := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ a₁ * speed a₂ b t),
          ← Real.sqrt_sq (by positivity : 0 ≤ a₂ * speed a₁ b t)]
        apply Real.sqrt_le_sqrt
        rw [mul_pow, mul_pow, speed_sq, speed_sq]
        have : a₁ ^ 2 ≤ a₂ ^ 2 := pow_le_pow_left₀ ha₁.le hlt.le 2
        nlinarith [sq_nonneg (b * Real.sin t)]
      have : f a₁ t ≤ f a₂ t := by
        simp only [f]
        rw [div_le_div_iff₀ hs1 hs2]
        nlinarith [sq_nonneg (Real.cos t)]
      linarith
    · have hs1 : 0 < speed a₁ b (Real.pi / 4) := speed_pos ha₁ hb _
      have hs2 : 0 < speed a₂ b (Real.pi / 4) := speed_pos ha₂ hb _
      have hc : 0 < Real.cos (Real.pi / 4) ^ 2 := by rw [Real.cos_pi_div_four]; positivity
      have hs : 0 < (b * Real.sin (Real.pi / 4)) ^ 2 := by rw [Real.sin_pi_div_four]; positivity
      have hlt' : a₁ * speed a₂ b (Real.pi / 4) < a₂ * speed a₁ b (Real.pi / 4) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ a₁ * speed a₂ b (Real.pi / 4)),
          ← Real.sqrt_sq (by positivity : 0 ≤ a₂ * speed a₁ b (Real.pi / 4))]
        apply Real.sqrt_lt_sqrt (by positivity)
        rw [mul_pow, mul_pow, speed_sq, speed_sq]
        have : a₁ ^ 2 < a₂ ^ 2 := pow_lt_pow_left₀ hlt ha₁.le (by norm_num)
        nlinarith
      have : f a₁ (Real.pi / 4) < f a₂ (Real.pi / 4) := by
        simp only [f]
        rw [div_lt_div_iff₀ hs1 hs2]
        nlinarith
      linarith
  rw [intervalIntegral.integral_sub ((hcf ha₂).intervalIntegrable _ _)
    ((hcf ha₁).intervalIntegrable _ _)] at hpos
  linarith

private lemma strictAntiOn_axisSlope_snd {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun b => axisSlope a b) (Set.Ioi 0) := by
  intro b₁ hb₁ b₂ hb₂ hlt
  simp only [Set.mem_Ioi] at hb₁ hb₂
  dsimp only
  have h1 : axisSlope a b₁ = axisSlope (a / b₁) 1 := by
    have := axisSlope_homog hb₁ (div_pos ha hb₁) zero_lt_one
    rwa [mul_div_cancel₀ _ hb₁.ne', mul_one] at this
  have h2 : axisSlope a b₂ = axisSlope (a / b₂) 1 := by
    have := axisSlope_homog hb₂ (div_pos ha hb₂) zero_lt_one
    rwa [mul_div_cancel₀ _ hb₂.ne', mul_one] at this
  rw [h1, h2]
  exact strictMonoOn_axisSlope_fst zero_lt_one (div_pos ha hb₂) (div_pos ha hb₁)
    (div_lt_div_of_pos_left ha hb₁ hlt)

private lemma axisSlope_lt_pi_lt {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    axisSlope b a < Real.pi ∧ Real.pi < axisSlope a b := by
  have ha : 0 < a := lt_trans hb hba
  refine ⟨?_, ?_⟩
  · rw [← axisSlope_self hb]
    exact strictAntiOn_axisSlope_snd hb hb ha hba
  · rw [← axisSlope_self hb]
    exact strictMonoOn_axisSlope_fst hb hb ha hba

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
    (b < a → axisSlope b a < Real.pi ∧ Real.pi < axisSlope a b) :=
  ⟨perimeter_eq_four_integral a b, perimeter_eq_two_pi_integral a b, perimeter_comm a b,
   perimeter_self ha.le, axisSlope_self ha, four_mul_max_lt_perimeter ha hb,
   axisSlope_pos ha hb, axisSlope_lt_four ha hb,
   hasDerivAt_perimeter_fst ha hb, hasDerivAt_perimeter_snd ha hb,
   euler_perimeter ha hb, axisSlope_lt_pi_lt hb⟩

/-! ### Section 2: The elliptic virial ratio `virialRatio` and exact logarithmic asymptotics -/

private lemma virialRatio_pos {r : ℝ} (hr : 0 < r) : 0 < virialRatio r :=
  div_pos (mul_pos hr (axisSlope_pos hr zero_lt_one)) (axisSlope_pos zero_lt_one hr)

private lemma virialRatio_one : virialRatio 1 = 1 := by
  unfold virialRatio
  rw [one_mul, div_self (axisSlope_pos zero_lt_one zero_lt_one).ne']

private lemma virialRatio_inv {r : ℝ} (hr : 0 < r) :
    virialRatio r⁻¹ = (virialRatio r)⁻¹ := by
  unfold virialRatio
  have h1 : axisSlope r⁻¹ 1 = axisSlope 1 r := by
    have := axisSlope_homog hr (inv_pos.mpr hr) zero_lt_one
    rw [mul_inv_cancel₀ hr.ne', mul_one] at this
    exact this.symm
  have h2 : axisSlope 1 r⁻¹ = axisSlope r 1 := by
    have := axisSlope_homog hr zero_lt_one (inv_pos.mpr hr)
    rw [mul_one, mul_inv_cancel₀ hr.ne'] at this
    exact this.symm
  rw [h1, h2]
  field_simp

private lemma virialRatio_eq_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    virialRatio (a / b) = (a * axisSlope a b) / (b * axisSlope b a) := by
  unfold virialRatio
  have h1 : axisSlope (a / b) 1 = axisSlope a b := by
    have := axisSlope_homog hb (div_pos ha hb) zero_lt_one
    rw [mul_div_cancel₀ _ hb.ne', mul_one] at this
    exact this.symm
  have h2 : axisSlope 1 (a / b) = axisSlope b a := by
    have := axisSlope_homog hb zero_lt_one (div_pos ha hb)
    rw [mul_one, mul_div_cancel₀ _ hb.ne'] at this
    exact this.symm
  rw [h1, h2]
  field_simp

private lemma strictMonoOn_virialRatio : StrictMonoOn virialRatio (Set.Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hlt
  simp only [Set.mem_Ioi] at hr₁ hr₂
  unfold virialRatio
  have hs1 : 0 < axisSlope r₁ 1 := axisSlope_pos hr₁ zero_lt_one
  have hs2 : 0 < axisSlope r₂ 1 := axisSlope_pos hr₂ zero_lt_one
  have hd1 : 0 < axisSlope 1 r₁ := axisSlope_pos zero_lt_one hr₁
  have hd2 : 0 < axisSlope 1 r₂ := axisSlope_pos zero_lt_one hr₂
  have hnum : r₁ * axisSlope r₁ 1 < r₂ * axisSlope r₂ 1 :=
    mul_lt_mul hlt (strictMonoOn_axisSlope_fst zero_lt_one hr₁ hr₂ hlt).le hs1 hr₂.le
  have hden : axisSlope 1 r₂ < axisSlope 1 r₁ :=
    strictAntiOn_axisSlope_snd zero_lt_one hr₁ hr₂ hlt
  rw [div_lt_div_iff₀ hd1 hd2]
  exact mul_lt_mul hnum hden.le hd2 (mul_pos hr₂ hs2).le

private lemma continuousOn_virialRatio : ContinuousOn virialRatio (Set.Ioi 0) := by
  intro r hr
  simp only [Set.mem_Ioi] at hr
  let D : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
  have hc1 : ContinuousWithinAt (fun x => axisSlope x 1) (Set.Ioi 0) r :=
    ContinuousWithinAt.comp (f := fun x : ℝ => (x, (1 : ℝ)))
      (g := fun p : ℝ × ℝ => axisSlope p.1 p.2) (t := D)
      (continuousOn_axisSlope (r, 1) ⟨hr, zero_lt_one⟩)
      (continuous_id.prodMk continuous_const).continuousWithinAt
      (fun x hx => ⟨hx, zero_lt_one⟩)
  have hc2 : ContinuousWithinAt (fun x => axisSlope 1 x) (Set.Ioi 0) r :=
    ContinuousWithinAt.comp (f := fun x : ℝ => ((1 : ℝ), x))
      (g := fun p : ℝ × ℝ => axisSlope p.1 p.2) (t := D)
      (continuousOn_axisSlope (1, r) ⟨zero_lt_one, hr⟩)
      (continuous_const.prodMk continuous_id).continuousWithinAt
      (fun x hx => ⟨zero_lt_one, hx⟩)
  exact (continuousWithinAt_id.mul hc1).div hc2 (axisSlope_pos zero_lt_one hr).ne'

private lemma virialRatio_bounds {r : ℝ} (hr : 1 < r) :
    r < virialRatio r ∧ virialRatio r < r ^ 2 := by
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hd : 0 < axisSlope 1 r := axisSlope_pos zero_lt_one hr0
  refine ⟨?_, ?_⟩
  · unfold virialRatio
    rw [lt_div_iff₀ hd]
    have ⟨h1, h2⟩ := axisSlope_lt_pi_lt zero_lt_one hr
    exact mul_lt_mul_of_pos_left (lt_trans h1 h2) hr0
  · unfold virialRatio
    rw [div_lt_iff₀ hd, sq, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ hr0
    have hsb : axisSlope 1 r =
        4 * ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.sin t) ^ 2 / speed r 1 t := by
      rw [axisSlope_eq_four_integral zero_lt_one hr0]
      congr 1
      have hs := intervalIntegral.integral_comp_sub_left
        (fun t => (Real.cos t) ^ 2 / speed 1 r t) (Real.pi / 2)
        (a := 0) (b := Real.pi / 2)
      simp only [sub_self, sub_zero, Real.cos_pi_div_two_sub,
        speed_pi_div_two_sub] at hs
      simpa only [one_mul] using hs.symm
    rw [axisSlope_eq_four_integral hr0 zero_lt_one, hsb]
    let g : ℝ → ℝ := fun t => (Real.sin t ^ 2 - Real.cos t ^ 2) / speed r 1 t
    have hcg : Continuous g :=
      Continuous.div (by fun_prop) (continuous_speed r 1)
        (fun t => (speed_pos hr0 zero_lt_one t).ne')
    have hdiff : r * (4 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 2 / speed r 1 t) -
        4 * (∫ t in (0 : ℝ)..(Real.pi / 2), r * Real.cos t ^ 2 / speed r 1 t) =
        4 * r * ∫ t in (0 : ℝ)..(Real.pi / 2), g t := by
      have hc1 : Continuous (fun t => Real.sin t ^ 2 / speed r 1 t) :=
        Continuous.div (by fun_prop) (continuous_speed r 1)
          (fun t => (speed_pos hr0 zero_lt_one t).ne')
      have hc2 : Continuous (fun t => r * Real.cos t ^ 2 / speed r 1 t) :=
        Continuous.div (by fun_prop) (continuous_speed r 1)
          (fun t => (speed_pos hr0 zero_lt_one t).ne')
      have hfactor : (∫ t in (0 : ℝ)..(Real.pi / 2), r * Real.cos t ^ 2 / speed r 1 t) =
          r * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t ^ 2 / speed r 1 t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun t _ => by ring)
      have hc3 : Continuous (fun t => Real.cos t ^ 2 / speed r 1 t) :=
        Continuous.div (by fun_prop) (continuous_speed r 1)
          (fun t => (speed_pos hr0 zero_lt_one t).ne')
      have hsub := intervalIntegral.integral_sub
        (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
        (hc3.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
      have hgsub : (∫ t in (0 : ℝ)..(Real.pi / 2), g t) =
          (∫ t in (0 : ℝ)..(Real.pi / 2), (Real.sin t ^ 2 / speed r 1 t -
            Real.cos t ^ 2 / speed r 1 t)) :=
        intervalIntegral.integral_congr (fun t _ => sub_div _ _ _)
      rw [hfactor, hgsub, hsub]
      ring
    have hfold : (∫ t in (0 : ℝ)..(Real.pi / 2), g t) =
        ∫ t in (0 : ℝ)..(Real.pi / 4), (Real.cos t ^ 2 - Real.sin t ^ 2) *
          (1 / speed 1 r t - 1 / speed r 1 t) := by
      have hsp := (intervalIntegral.integral_add_adjacent_intervals
        (hcg.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 4))
        (hcg.intervalIntegrable (μ := MeasureTheory.volume) (Real.pi / 4) (Real.pi / 2))).symm
      have h2 : (∫ t in (Real.pi / 4)..(Real.pi / 2), g t) =
          ∫ t in (0 : ℝ)..(Real.pi / 4),
            (Real.cos t ^ 2 - Real.sin t ^ 2) / speed 1 r t := by
        have hs := intervalIntegral.integral_comp_sub_left g (Real.pi / 2)
          (a := 0) (b := Real.pi / 4)
        have hq : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
        rw [sub_zero, hq] at hs
        rw [← hs]
        refine intervalIntegral.integral_congr (fun t _ => ?_)
        simp only [g, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, speed_pi_div_two_sub]
      rw [hsp, h2]
      have hcr : Continuous (fun t => (Real.cos t ^ 2 - Real.sin t ^ 2) / speed 1 r t) :=
        Continuous.div (by fun_prop) (continuous_speed 1 r)
          (fun t => (speed_pos zero_lt_one hr0 t).ne')
      rw [← intervalIntegral.integral_add
        (hcg.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 4))
        (hcr.intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 4))]
      exact intervalIntegral.integral_congr (fun t _ => by simp only [g]; ring)
    have hint_pos : 0 < ∫ t in (0 : ℝ)..(Real.pi / 4), (Real.cos t ^ 2 - Real.sin t ^ 2) *
        (1 / speed 1 r t - 1 / speed r 1 t) := by
      have hci : Continuous (fun t => (Real.cos t ^ 2 - Real.sin t ^ 2) *
          (1 / speed 1 r t - 1 / speed r 1 t)) :=
        Continuous.mul (by fun_prop)
          ((Continuous.div continuous_const (continuous_speed 1 r)
            (fun t => (speed_pos zero_lt_one hr0 t).ne')).sub
           (Continuous.div continuous_const (continuous_speed r 1)
            (fun t => (speed_pos hr0 zero_lt_one t).ne')))
      refine integral_pos_of_continuousOn (by positivity) hci.continuousOn (fun t ht => ?_)
        (t₀ := 0) ⟨le_rfl, by positivity⟩ ?_
      · have hcs : 0 ≤ Real.cos t ^ 2 - Real.sin t ^ 2 := by
          have : Real.cos (2 * t) = Real.cos t ^ 2 - Real.sin t ^ 2 := Real.cos_two_mul' t
          rw [← this]
          exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
        have hsp_le : speed 1 r t ≤ speed r 1 t := by
          apply Real.sqrt_le_sqrt
          have hr2 : 1 ≤ r ^ 2 := by nlinarith only [hr]
          nlinarith only [hr2, hcs]
        have hinv : 0 ≤ 1 / speed 1 r t - 1 / speed r 1 t :=
          sub_nonneg.mpr (one_div_le_one_div_of_le (speed_pos zero_lt_one hr0 t) hsp_le)
        exact mul_nonneg hcs hinv
      · simp only [Real.cos_zero, Real.sin_zero, speed, mul_one, mul_zero, add_zero,
          one_pow, zero_pow two_ne_zero, sub_zero, Real.sqrt_one, Real.sqrt_sq hr0.le, one_mul]
        have : 1 / r < 1 / (1 : ℝ) := one_div_lt_one_div_of_lt zero_lt_one hr
        linarith
    rw [hfold] at hdiff
    have : 0 < 4 * r * ∫ t in (0 : ℝ)..(Real.pi / 4), (Real.cos t ^ 2 - Real.sin t ^ 2) *
        (1 / speed 1 r t - 1 / speed r 1 t) := by positivity
    linarith

private lemma bijOn_virialRatio : Set.BijOn virialRatio (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun r hr => virialRatio_pos hr, strictMonoOn_virialRatio.injOn, ?_⟩
  intro y hy
  simp only [Set.mem_Ioi] at hy
  let lo : ℝ := min (1 / 2) (y / 2)
  let hi : ℝ := max 2 (y + 1)
  have hlo0 : 0 < lo := lt_min (by norm_num) (half_pos hy)
  have hlo1 : lo < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hhi1 : 1 < hi := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlohi : lo ≤ hi := le_of_lt (lt_trans hlo1 hhi1)
  have hflo : virialRatio lo ≤ y := by
    have hinv : 1 < lo⁻¹ := one_lt_inv₀ hlo0 |>.mpr hlo1
    have hb := (virialRatio_bounds hinv).1
    rw [virialRatio_inv hlo0] at hb
    have : virialRatio lo < lo := by
      have hvp : 0 < virialRatio lo := virialRatio_pos hlo0
      exact (inv_lt_inv₀ hlo0 hvp).mp hb
    have hly : lo ≤ y := le_trans (min_le_right (1 / 2) (y / 2)) (by linarith)
    exact le_of_lt (lt_of_lt_of_le this hly)
  have hfhi : y ≤ virialRatio hi :=
    le_of_lt (lt_trans (lt_of_lt_of_le (by linarith : y < y + 1) (le_max_right _ _))
      (virialRatio_bounds hhi1).1)
  have hcont : ContinuousOn virialRatio (Set.Icc lo hi) :=
    continuousOn_virialRatio.mono (fun x hx => lt_of_lt_of_le hlo0 hx.1)
  obtain ⟨r, hrI, hfr⟩ := intermediate_value_Icc hlohi hcont ⟨hflo, hfhi⟩
  exact ⟨r, lt_of_lt_of_le hlo0 hrI.1, hfr⟩

/-- Exact FTC identity `∫₀¹ (u² + δ²)⁻¹ᐟ² du = log ((1 + √(1 + δ²)) / δ)` for `δ > 0`. -/
private lemma integral_inv_sqrt_sq_add {δ : ℝ} (hδ : 0 < δ) :
    (∫ u in (0 : ℝ)..1, 1 / Real.sqrt (u ^ 2 + δ ^ 2)) =
      Real.log ((1 + Real.sqrt (1 + δ ^ 2)) / δ) := by
  let F : ℝ → ℝ := fun u => Real.log (u + Real.sqrt (u ^ 2 + δ ^ 2))
  have hFpos : ∀ u : ℝ, 0 < u + Real.sqrt (u ^ 2 + δ ^ 2) := by
    intro u
    have hlt : |u| < Real.sqrt (u ^ 2 + δ ^ 2) := by
      rw [← Real.sqrt_sq (abs_nonneg u), sq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg u) (lt_add_of_pos_right _ (sq_pos_of_pos hδ))
    linarith [neg_abs_le u]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (1 / Real.sqrt (u ^ 2 + δ ^ 2)) u := by
    intro u _
    have hs0 : u ^ 2 + δ ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hδ)).ne'
    have hsq : HasDerivAt (fun x => Real.sqrt (x ^ 2 + δ ^ 2))
        (u / Real.sqrt (u ^ 2 + δ ^ 2)) u := by
      have hp : HasDerivAt (fun x => x ^ 2 + δ ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const (δ ^ 2)
      convert hp.sqrt hs0 using 1
      ring
    have hsum : HasDerivAt (fun x => x + Real.sqrt (x ^ 2 + δ ^ 2))
        (1 + u / Real.sqrt (u ^ 2 + δ ^ 2)) u := (hasDerivAt_id' u).add hsq
    have hlog : HasDerivAt F
        ((1 + u / Real.sqrt (u ^ 2 + δ ^ 2)) / (u + Real.sqrt (u ^ 2 + δ ^ 2))) u :=
      hsum.log (hFpos u).ne'
    have hval : (1 + u / Real.sqrt (u ^ 2 + δ ^ 2)) / (u + Real.sqrt (u ^ 2 + δ ^ 2)) =
        1 / Real.sqrt (u ^ 2 + δ ^ 2) := by
      have hsp : Real.sqrt (u ^ 2 + δ ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hδ))).ne'
      have hfp : u + Real.sqrt (u ^ 2 + δ ^ 2) ≠ 0 := (hFpos u).ne'
      field_simp
      ring
    exact hval ▸ hlog
  have hcont : Continuous (fun u => 1 / Real.sqrt (u ^ 2 + δ ^ 2)) :=
    Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
      (fun u => (Real.sqrt_pos.mpr (by positivity)).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, zero_add, one_pow, zero_pow two_ne_zero, Real.sqrt_sq hδ.le]
  rw [Real.log_div (by positivity) hδ.ne']

/-- Exact FTC identity `∫₀¹ u / (1 + √(1 - u²)) du = 1 - log 2`. -/
private lemma integral_one_sub_sqrt_div :
    (∫ u in (0 : ℝ)..1, u / (1 + Real.sqrt (1 - u ^ 2))) = 1 - Real.log 2 := by
  let g : ℝ → ℝ := fun u => u / (1 + Real.sqrt (1 - u ^ 2))
  let G : ℝ → ℝ := fun u => Real.log (1 + Real.sqrt (1 - u ^ 2)) - Real.sqrt (1 - u ^ 2)
  have hcg : Continuous g :=
    Continuous.div continuous_id (continuous_const.add (Continuous.sqrt (by fun_prop)))
      (fun u => (by linarith [Real.sqrt_nonneg (1 - u ^ 2)] :
        0 < 1 + Real.sqrt (1 - u ^ 2)).ne')
  have hG_lim : Filter.Tendsto (fun b : ℝ => ∫ u in (0 : ℝ)..b, g u)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (∫ u in (0 : ℝ)..1, g u)) := by
    have hcont : Continuous (fun b : ℝ => ∫ u in (0 : ℝ)..b, g u) :=
      intervalIntegral.continuous_primitive (fun a b => hcg.intervalIntegrable a b) 0
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hG_eval : ∀ b ∈ Set.Ioo (0 : ℝ) 1, (∫ u in (0 : ℝ)..b, g u) = G b - G 0 := by
    intro b hb
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu => ?_)
      (hcg.intervalIntegrable _ _)
    rw [Set.uIcc_of_le hb.1.le] at hu
    have h1u : 0 < 1 - u ^ 2 := by nlinarith only [hu.1, hu.2, hb.2]
    have hsq : HasDerivAt (fun x => Real.sqrt (1 - x ^ 2))
        (-u / Real.sqrt (1 - u ^ 2)) u := by
      have hp : HasDerivAt (fun x => 1 - x ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_sub 1
      convert hp.sqrt h1u.ne' using 1
      ring
    have h1s : 0 < 1 + Real.sqrt (1 - u ^ 2) := by linarith [Real.sqrt_nonneg (1 - u ^ 2)]
    have hadd : HasDerivAt (fun x => 1 + Real.sqrt (1 - x ^ 2))
        (0 + -u / Real.sqrt (1 - u ^ 2)) u := (hasDerivAt_const u (1 : ℝ)).add hsq
    have hlog : HasDerivAt (fun x => Real.log (1 + Real.sqrt (1 - x ^ 2)))
        ((0 + -u / Real.sqrt (1 - u ^ 2)) / (1 + Real.sqrt (1 - u ^ 2))) u := hadd.log h1s.ne'
    have hsub : HasDerivAt G
        ((0 + -u / Real.sqrt (1 - u ^ 2)) / (1 + Real.sqrt (1 - u ^ 2)) -
          (-u / Real.sqrt (1 - u ^ 2))) u := hlog.sub hsq
    have hval : (0 + -u / Real.sqrt (1 - u ^ 2)) / (1 + Real.sqrt (1 - u ^ 2)) -
        (-u / Real.sqrt (1 - u ^ 2)) = g u := by
      simp only [g, zero_add]
      have hsp : Real.sqrt (1 - u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1u).ne'
      have h1sp : 1 + Real.sqrt (1 - u ^ 2) ≠ 0 := h1s.ne'
      field_simp
      ring
    exact hval ▸ hsub
  have hG_cont : Continuous G := by
    refine Continuous.sub ?_ (Continuous.sqrt (by fun_prop))
    exact Continuous.log (continuous_const.add (Continuous.sqrt (by fun_prop)))
      (fun u => (by linarith [Real.sqrt_nonneg (1 - u ^ 2)] :
        0 < 1 + Real.sqrt (1 - u ^ 2)).ne')
  have hG_tend : Filter.Tendsto (fun b => G b - G 0) (nhdsWithin 1 (Set.Iio 1))
      (nhds (G 1 - G 0)) :=
    ((hG_cont.sub continuous_const).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : (fun b => G b - G 0) =ᶠ[nhdsWithin 1 (Set.Iio 1)]
      (fun b => ∫ u in (0 : ℝ)..b, g u) := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with b hb
    exact (hG_eval b hb).symm
  have heq : (∫ u in (0 : ℝ)..1, g u) = G 1 - G 0 :=
    tendsto_nhds_unique hG_lim (hG_tend.congr' hev)
  rw [heq]
  simp only [G, one_pow, sub_self, Real.sqrt_zero, add_zero, Real.log_one, zero_pow two_ne_zero,
    sub_zero, Real.sqrt_one]
  norm_num

/-- Change of variables `u = cos t` on `[0, π / 2]` proved directly from FTC. -/
private lemma integral_comp_cos_quarter {h : ℝ → ℝ} (hch : Continuous h) :
    (∫ t in (0 : ℝ)..(Real.pi / 2), h (Real.cos t) * Real.sin t) =
      ∫ u in (0 : ℝ)..1, h u := by
  let H : ℝ → ℝ := fun x => ∫ u in (0 : ℝ)..x, h u
  have hHd : ∀ x : ℝ, HasDerivAt H (h x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hch.intervalIntegrable 0 x)
      (hch.stronglyMeasurableAtFilter _ _) hch.continuousAt
  have hcomp : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun s => -H (Real.cos s)) (h (Real.cos t) * Real.sin t) t := by
    intro t _
    have hc : HasDerivAt (fun s => H (Real.cos s)) (h (Real.cos t) * -Real.sin t) t :=
      HasDerivAt.comp t (hHd (Real.cos t)) (Real.hasDerivAt_cos t)
    have hn : HasDerivAt (fun s => -H (Real.cos s)) (-(h (Real.cos t) * -Real.sin t)) t := hc.neg
    have hv : -(h (Real.cos t) * -Real.sin t) = h (Real.cos t) * Real.sin t := by ring
    exact hv ▸ hn
  have hci : IntervalIntegrable (fun t => h (Real.cos t) * Real.sin t)
      MeasureTheory.volume 0 (Real.pi / 2) :=
    ((hch.comp Real.continuous_cos).mul Real.continuous_sin).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hci]
  simp only [H, Real.cos_pi_div_two, Real.cos_zero, intervalIntegral.integral_same, neg_zero,
    zero_sub, neg_neg]

/-- Uniform error bound for the regularized second integral in the minor-slope expansion. -/
private lemma second_integral_delta_err {δ : ℝ} (hδ : 0 < δ) :
    |(∫ u in (0 : ℝ)..1, u / (1 + Real.sqrt (1 - u ^ 2))) -
      (∫ u in (0 : ℝ)..1, (1 - Real.sqrt (1 - u ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2))| ≤
      δ ^ 2 * ∫ u in (0 : ℝ)..1, 1 / Real.sqrt (u ^ 2 + δ ^ 2) := by
  let f1 : ℝ → ℝ := fun u => u / (1 + Real.sqrt (1 - u ^ 2))
  let f2 : ℝ → ℝ := fun u => (1 - Real.sqrt (1 - u ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2)
  let f0 : ℝ → ℝ := fun u => 1 / Real.sqrt (u ^ 2 + δ ^ 2)
  have hpos : ∀ u : ℝ, 0 < u ^ 2 + δ ^ 2 :=
    fun u => add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hδ)
  have hcf1 : Continuous f1 :=
    Continuous.div continuous_id (continuous_const.add (Continuous.sqrt (by fun_prop)))
      (fun u => (by linarith [Real.sqrt_nonneg (1 - u ^ 2)] :
        0 < 1 + Real.sqrt (1 - u ^ 2)).ne')
  have hcf2 : Continuous f2 :=
    Continuous.div (continuous_const.sub (Continuous.sqrt (by fun_prop)))
      (Continuous.sqrt (by fun_prop)) (fun u => (Real.sqrt_pos.mpr (hpos u)).ne')
  have hcf0 : Continuous f0 :=
    Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
      (fun u => (Real.sqrt_pos.mpr (hpos u)).ne')
  have hpt : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f1 u - f2 u ∧ f1 u - f2 u ≤ δ ^ 2 * f0 u := by
    intro u hu
    have hu0 : 0 ≤ u := hu.1
    have hu1 : u ≤ 1 := hu.2
    have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith
    have hs1 : 0 ≤ Real.sqrt (1 - u ^ 2) := Real.sqrt_nonneg _
    have h1s : 0 < 1 + Real.sqrt (1 - u ^ 2) := by linarith
    have hsd : 0 < Real.sqrt (u ^ 2 + δ ^ 2) := Real.sqrt_pos.mpr (hpos u)
    have hsdu : 0 < Real.sqrt (u ^ 2 + δ ^ 2) + u := add_pos_of_pos_of_nonneg hsd hu0
    have hrat : 1 - Real.sqrt (1 - u ^ 2) = u ^ 2 / (1 + Real.sqrt (1 - u ^ 2)) := by
      rw [eq_div_iff h1s.ne']; linarith only [Real.sq_sqrt h1u]
    have hdiff : Real.sqrt (u ^ 2 + δ ^ 2) - u = δ ^ 2 / (Real.sqrt (u ^ 2 + δ ^ 2) + u) := by
      rw [eq_div_iff hsdu.ne']; linarith only [Real.sq_sqrt (hpos u).le]
    have hid : f1 u - f2 u =
        (δ ^ 2 * f0 u) *
          (u / ((1 + Real.sqrt (1 - u ^ 2)) * (Real.sqrt (u ^ 2 + δ ^ 2) + u))) := by
      simp only [f1, f2, f0]
      rw [hrat]
      have h1s0 : 1 + Real.sqrt (1 - u ^ 2) ≠ 0 := h1s.ne'
      have hsd0 : Real.sqrt (u ^ 2 + δ ^ 2) ≠ 0 := hsd.ne'
      have hsdu0 : Real.sqrt (u ^ 2 + δ ^ 2) + u ≠ 0 := hsdu.ne'
      have hstep : u / (1 + Real.sqrt (1 - u ^ 2)) -
          u ^ 2 / (1 + Real.sqrt (1 - u ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2) =
          u * (Real.sqrt (u ^ 2 + δ ^ 2) - u) /
            ((1 + Real.sqrt (1 - u ^ 2)) * Real.sqrt (u ^ 2 + δ ^ 2)) := by
        field_simp
      rw [hstep, hdiff]
      field_simp
    rw [hid]
    have hd0 : 0 ≤ δ ^ 2 * f0 u := mul_nonneg (sq_nonneg δ) (div_nonneg zero_le_one hsd.le)
    have hden : 0 < (1 + Real.sqrt (1 - u ^ 2)) * (Real.sqrt (u ^ 2 + δ ^ 2) + u) :=
      mul_pos h1s hsdu
    refine ⟨mul_nonneg hd0 (div_nonneg hu0 hden.le), ?_⟩
    have hle1 : u / ((1 + Real.sqrt (1 - u ^ 2)) * (Real.sqrt (u ^ 2 + δ ^ 2) + u)) ≤ 1 := by
      rw [div_le_one hden]
      have hge1 : u ≤ 1 * (Real.sqrt (u ^ 2 + δ ^ 2) + u) := by linarith [hsd.le]
      exact le_trans hge1 (mul_le_mul_of_nonneg_right (by linarith) hsdu.le)
    exact le_trans (mul_le_mul_of_nonneg_left hle1 hd0) (mul_one _).le
  have hsub : (∫ u in (0 : ℝ)..1, f1 u) - (∫ u in (0 : ℝ)..1, f2 u) =
      ∫ u in (0 : ℝ)..1, (f1 u - f2 u) :=
    (intervalIntegral.integral_sub (hcf1.intervalIntegrable _ _)
      (hcf2.intervalIntegrable _ _)).symm
  rw [hsub, abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one (fun u hu => (hpt u hu).1)),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((hcf1.sub hcf2).intervalIntegrable _ _) ((hcf0.const_mul _).intervalIntegrable _ _)
    (fun u hu => (hpt u hu).2)

/-- Exact logarithmic expansion `r * axisSlope 1 r = 4 * (log (4 * r) - 1) + o(1)` as `r → ∞`,
with explicit quantitative error bound for `r ≥ 2`. -/
private lemma axisSlope_minor_log_approx {r : ℝ} (hr : 2 ≤ r) :
    |r * axisSlope 1 r - 4 * (Real.log (4 * r) - 1)| ≤
      40 * (Real.log (4 * r) + 1) / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hr2m1 : 0 < r ^ 2 - 1 := by nlinarith only [hr]
  have hsr_pos : 0 < Real.sqrt (r ^ 2 - 1) := Real.sqrt_pos.mpr hr2m1
  have hsr_le : Real.sqrt (r ^ 2 - 1) ≤ r := by
    have hle : r ^ 2 - 1 ≤ r ^ 2 := by linarith
    calc Real.sqrt (r ^ 2 - 1) ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hle
      _ = r := Real.sqrt_sq hr0.le
  set δ : ℝ := 1 / Real.sqrt (r ^ 2 - 1)
  have hδ : 0 < δ := one_div_pos.mpr hsr_pos
  have hδ_sq : δ ^ 2 = 1 / (r ^ 2 - 1) := by
    simp only [δ, div_pow, one_pow, Real.sq_sqrt hr2m1.le]
  have hδ2_bound : δ ^ 2 ≤ 2 / r ^ 2 := by
    rw [hδ_sq, div_le_div_iff₀ hr2m1 (sq_pos_of_pos hr0)]; nlinarith only [hr]
  let I : ℝ := ∫ u in (0 : ℝ)..1, Real.sqrt (1 - u ^ 2) / Real.sqrt (u ^ 2 + δ ^ 2)
  have hsub : r * axisSlope 1 r = 4 * (r / Real.sqrt (r ^ 2 - 1)) * I := by
    have hsb : axisSlope 1 r =
        4 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 2 / speed r 1 t := by
      rw [axisSlope_eq_four_integral zero_lt_one hr0]
      congr 1
      have hs := intervalIntegral.integral_comp_sub_left
        (fun t => Real.cos t ^ 2 / speed 1 r t) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
      simp only [sub_self, sub_zero, Real.cos_pi_div_two_sub, speed_pi_div_two_sub] at hs
      simpa only [one_mul] using hs.symm
    let h : ℝ → ℝ := fun u => Real.sqrt (1 - u ^ 2) / Real.sqrt (u ^ 2 + δ ^ 2)
    have hch : Continuous h :=
      Continuous.div (Continuous.sqrt (by fun_prop)) (Continuous.sqrt (by fun_prop))
        (fun u => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u)
          (sq_pos_of_pos hδ))).ne')
    have hmatch : (∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 2 / speed r 1 t) =
        (1 / Real.sqrt (r ^ 2 - 1)) *
          ∫ t in (0 : ℝ)..(Real.pi / 2), h (Real.cos t) * Real.sin t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr (fun t ht => ?_)
      rw [Set.uIcc_of_le (half_pos Real.pi_pos).le] at ht
      have h1c : Real.sqrt (1 - Real.cos t ^ 2) = Real.sin t :=
        (Real.sin_eq_sqrt_one_sub_cos_sq ht.1 (by linarith [ht.2, Real.pi_pos])).symm
      have hsp_eq : speed r 1 t =
          Real.sqrt (r ^ 2 - 1) * Real.sqrt (Real.cos t ^ 2 + δ ^ 2) := by
        unfold speed
        rw [← Real.sqrt_mul hr2m1.le, hδ_sq]
        congr 1
        have hsin2 : (1 * Real.sin t) ^ 2 = 1 - Real.cos t ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq t]
        rw [hsin2]
        have hne : r ^ 2 - 1 ≠ 0 := hr2m1.ne'
        field_simp
        ring
      simp only [h, h1c, hsp_eq]
      ring
    rw [hsb, hmatch, integral_comp_cos_quarter hch]
    simp only [I, h]
    ring
  let I1 : ℝ := ∫ u in (0 : ℝ)..1, 1 / Real.sqrt (u ^ 2 + δ ^ 2)
  let I2 : ℝ := ∫ u in (0 : ℝ)..1, (1 - Real.sqrt (1 - u ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2)
  let J2 : ℝ := ∫ u in (0 : ℝ)..1, u / (1 + Real.sqrt (1 - u ^ 2))
  have hIsplit : I = I1 - I2 := by
    have hcI1 : Continuous (fun u => 1 / Real.sqrt (u ^ 2 + δ ^ 2)) :=
      Continuous.div continuous_const (Continuous.sqrt (by fun_prop))
        (fun u => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u)
          (sq_pos_of_pos hδ))).ne')
    have hcI2 : Continuous (fun u => (1 - Real.sqrt (1 - u ^ 2)) / Real.sqrt (u ^ 2 + δ ^ 2)) :=
      Continuous.div (continuous_const.sub (Continuous.sqrt (by fun_prop)))
        (Continuous.sqrt (by fun_prop))
        (fun u => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg u)
          (sq_pos_of_pos hδ))).ne')
    simp only [I, I1, I2]
    rw [← intervalIntegral.integral_sub (hcI1.intervalIntegrable _ _) (hcI2.intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr (fun u _ => by ring)
  have hI1 : I1 = Real.log (r + Real.sqrt (r ^ 2 - 1)) := by
    have h1d : Real.sqrt (1 + δ ^ 2) = r / Real.sqrt (r ^ 2 - 1) := by
      rw [hδ_sq]
      have : 1 + 1 / (r ^ 2 - 1) = r ^ 2 / (r ^ 2 - 1) := by field_simp; ring
      rw [this, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0.le]
    simp only [I1]
    rw [integral_inv_sqrt_sq_add hδ, h1d]
    congr 1
    simp only [δ]
    have hne : Real.sqrt (r ^ 2 - 1) ≠ 0 := hsr_pos.ne'
    field_simp
    ring
  have hlog_pos : 0 < Real.log (4 * r) := Real.log_pos (by linarith)
  have hI1_nn : 0 ≤ I1 := by
    rw [hI1]; exact Real.log_nonneg (by linarith [hsr_pos.le])
  have hI1_le : I1 ≤ Real.log (4 * r) := by
    rw [hI1]; exact Real.log_le_log (add_pos hr0 hsr_pos) (by linarith)
  have hI1_err : |I1 - Real.log (2 * r)| ≤ 1 / r ^ 2 := by
    rw [hI1]
    have hsum_pos : 0 < r + Real.sqrt (r ^ 2 - 1) := add_pos hr0 hsr_pos
    have hle : Real.log (r + Real.sqrt (r ^ 2 - 1)) ≤ Real.log (2 * r) :=
      Real.log_le_log hsum_pos (by linarith)
    set q : ℝ := (r - Real.sqrt (r ^ 2 - 1)) / (r + Real.sqrt (r ^ 2 - 1))
    have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr hsr_le) hsum_pos.le
    have hdiff : Real.log (2 * r) - Real.log (r + Real.sqrt (r ^ 2 - 1)) = Real.log (1 + q) := by
      rw [← Real.log_div (by positivity) hsum_pos.ne']
      simp only [q]; congr 1; field_simp; ring
    have hlog1 : Real.log (1 + q) ≤ q := by
      have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + q)
      linarith
    have hrat : r - Real.sqrt (r ^ 2 - 1) = 1 / (r + Real.sqrt (r ^ 2 - 1)) := by
      rw [eq_div_iff hsum_pos.ne']; nlinarith only [Real.sq_sqrt hr2m1.le]
    have hsmall : q ≤ 1 / r ^ 2 := by
      simp only [q]
      rw [hrat, div_div, one_div_le_one_div (mul_pos hsum_pos hsum_pos) (sq_pos_of_pos hr0)]
      nlinarith only [hr0, hsr_pos]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, hdiff]
    exact le_trans hlog1 hsmall
  have hI2_err : |J2 - I2| ≤ δ ^ 2 * I1 := second_integral_delta_err hδ
  have hI_err : |I - (Real.log (4 * r) - 1)| ≤ (2 * Real.log (4 * r) + 1) / r ^ 2 := by
    have hlog_id : Real.log (2 * r) - (1 - Real.log 2) = Real.log (4 * r) - 1 := by
      have h4 : (4 : ℝ) * r = 2 * (2 * r) := by ring
      rw [h4, Real.log_mul two_ne_zero (mul_pos two_pos hr0).ne']; ring
    have hid : I - (Real.log (4 * r) - 1) = (I1 - Real.log (2 * r)) + (J2 - I2) := by
      rw [hIsplit, ← hlog_id, show J2 = 1 - Real.log 2 from integral_one_sub_sqrt_div]; ring
    rw [hid]
    have hdI1 : δ ^ 2 * I1 ≤ 2 * Real.log (4 * r) / r ^ 2 := by
      calc δ ^ 2 * I1 ≤ (2 / r ^ 2) * Real.log (4 * r) :=
            mul_le_mul hδ2_bound hI1_le hI1_nn (by positivity)
        _ = 2 * Real.log (4 * r) / r ^ 2 := by ring
    refine le_trans (abs_add_le _ _) ?_
    have hadd : 1 / r ^ 2 + 2 * Real.log (4 * r) / r ^ 2 =
        (2 * Real.log (4 * r) + 1) / r ^ 2 := by ring
    linarith
  have hfac_err : 0 ≤ r / Real.sqrt (r ^ 2 - 1) - 1 ∧
      r / Real.sqrt (r ^ 2 - 1) - 1 ≤ 2 / r ^ 2 := by
    refine ⟨sub_nonneg.mpr ((one_le_div hsr_pos).mpr hsr_le), ?_⟩
    have hsum_pos : 0 < r + Real.sqrt (r ^ 2 - 1) := add_pos hr0 hsr_pos
    have hid : r / Real.sqrt (r ^ 2 - 1) - 1 =
        1 / (Real.sqrt (r ^ 2 - 1) * (r + Real.sqrt (r ^ 2 - 1))) := by
      have h1 : Real.sqrt (r ^ 2 - 1) ≠ 0 := hsr_pos.ne'
      have h2 : r + Real.sqrt (r ^ 2 - 1) ≠ 0 := hsum_pos.ne'
      field_simp
      nlinarith only [Real.sq_sqrt hr2m1.le]
    rw [hid, div_le_div_iff₀ (mul_pos hsr_pos hsum_pos) (sq_pos_of_pos hr0)]
    have hsr2 : r / 2 ≤ Real.sqrt (r ^ 2 - 1) := by
      have hle : (r / 2) ^ 2 ≤ r ^ 2 - 1 := by nlinarith only [hr]
      calc r / 2 = Real.sqrt ((r / 2) ^ 2) := (Real.sqrt_sq (half_pos hr0).le).symm
        _ ≤ Real.sqrt (r ^ 2 - 1) := Real.sqrt_le_sqrt hle
    nlinarith only [hr0, hsr2]
  have hfac_le2 : r / Real.sqrt (r ^ 2 - 1) ≤ 2 := by
    have : 2 / r ^ 2 ≤ 1 := by rw [div_le_one (sq_pos_of_pos hr0)]; nlinarith only [hr]
    linarith [hfac_err.2]
  have hsplit_all : r * axisSlope 1 r - 4 * (Real.log (4 * r) - 1) =
      4 * (r / Real.sqrt (r ^ 2 - 1)) * (I - (Real.log (4 * r) - 1)) +
      4 * (r / Real.sqrt (r ^ 2 - 1) - 1) * (Real.log (4 * r) - 1) := by
    rw [hsub]; ring
  rw [hsplit_all]
  have hlog_abs : |Real.log (4 * r) - 1| ≤ Real.log (4 * r) + 1 := by
    rw [abs_le]; constructor <;> linarith
  have ht1 : |4 * (r / Real.sqrt (r ^ 2 - 1)) * (I - (Real.log (4 * r) - 1))| ≤
      8 * (2 * Real.log (4 * r) + 1) / r ^ 2 := by
    rw [abs_mul, abs_of_pos (mul_pos (by norm_num) (div_pos hr0 hsr_pos))]
    calc 4 * (r / Real.sqrt (r ^ 2 - 1)) * |I - (Real.log (4 * r) - 1)|
        ≤ 8 * ((2 * Real.log (4 * r) + 1) / r ^ 2) :=
          mul_le_mul (by linarith) hI_err (abs_nonneg _) (by norm_num)
      _ = 8 * (2 * Real.log (4 * r) + 1) / r ^ 2 := by ring
  have ht2 : |4 * (r / Real.sqrt (r ^ 2 - 1) - 1) * (Real.log (4 * r) - 1)| ≤
      8 * (Real.log (4 * r) + 1) / r ^ 2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hfac_err.1)]
    calc 4 * (r / Real.sqrt (r ^ 2 - 1) - 1) * |Real.log (4 * r) - 1|
        ≤ (4 * (2 / r ^ 2)) * (Real.log (4 * r) + 1) :=
          mul_le_mul (by linarith [hfac_err.2]) hlog_abs (abs_nonneg _) (by positivity)
      _ = 8 * (Real.log (4 * r) + 1) / r ^ 2 := by ring
  refine le_trans (abs_add_le _ _) ?_
  have hcomb : 8 * (2 * Real.log (4 * r) + 1) / r ^ 2 + 8 * (Real.log (4 * r) + 1) / r ^ 2 ≤
      40 * (Real.log (4 * r) + 1) / r ^ 2 := by
    have hnum : 8 * (2 * Real.log (4 * r) + 1) + 8 * (Real.log (4 * r) + 1) ≤
        40 * (Real.log (4 * r) + 1) := by linarith
    calc 8 * (2 * Real.log (4 * r) + 1) / r ^ 2 + 8 * (Real.log (4 * r) + 1) / r ^ 2
        = (8 * (2 * Real.log (4 * r) + 1) + 8 * (Real.log (4 * r) + 1)) / r ^ 2 := by ring
      _ ≤ 40 * (Real.log (4 * r) + 1) / r ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg r)
  linarith

private lemma axisSlope_major_approx {r : ℝ} (hr : 2 ≤ r) :
    0 < 4 - axisSlope r 1 ∧ 4 - axisSlope r 1 ≤ 14 * (Real.log (4 * r) + 1) / r ^ 2 := by
  have hr0 : 0 < r := by linarith
  refine ⟨sub_pos.mpr (axisSlope_lt_four hr0 zero_lt_one), ?_⟩
  have heul := euler_perimeter hr0 zero_lt_one
  have hp : 4 * r < perimeter r 1 := by
    simpa [max_eq_left (by linarith : (1 : ℝ) ≤ r)] using
      four_mul_max_lt_perimeter hr0 zero_lt_one
  have h1 : r * (4 - axisSlope r 1) < axisSlope 1 r := by linarith
  have hmaj := (abs_le.mp (axisSlope_minor_log_approx hr)).2
  have hlog_pos : 0 < Real.log (4 * r) := Real.log_pos (by linarith)
  have h40 : 40 * (Real.log (4 * r) + 1) / r ^ 2 ≤ 10 * (Real.log (4 * r) + 1) := by
    rw [div_le_iff₀ (sq_pos_of_pos hr0)]
    have : (4 : ℝ) ≤ r ^ 2 := by nlinarith only [hr]
    nlinarith
  have hsb : r * axisSlope 1 r ≤ 14 * (Real.log (4 * r) + 1) := by linarith
  rw [le_div_iff₀ (sq_pos_of_pos hr0)]
  nlinarith

private lemma tendsto_log_div_r_atTop :
    Filter.Tendsto (fun r : ℝ => Real.log r / r) Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  refine ⟨max 1 (4 / ε ^ 2 + 1), fun r hr => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hr2 : 4 / ε ^ 2 < r := lt_of_lt_of_le (by linarith) (le_trans (le_max_right _ _) hr)
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr1
  have hs : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
  have hlog : Real.log r ≤ 2 * Real.sqrt r := by
    have : Real.log r = 2 * Real.log (Real.sqrt r) := by rw [Real.log_sqrt hr0.le]; ring
    linarith [Real.log_le_sub_one_of_pos hs]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (Real.log_nonneg hr1) hr0.le)]
  have hle : Real.log r / r ≤ 2 / Real.sqrt r := by
    calc Real.log r / r ≤ (2 * Real.sqrt r) / r := div_le_div_of_nonneg_right hlog hr0.le
      _ = 2 / Real.sqrt r := by
          rw [div_eq_div_iff hr0.ne' hs.ne']; nlinarith only [Real.sq_sqrt hr0.le]
  have hlt : 2 / Real.sqrt r < ε := by
    rw [div_lt_iff₀ hs]
    have hsr : 2 / ε < Real.sqrt r := by
      have hsq : (2 / ε) ^ 2 < r := by rw [div_pow]; norm_num; exact hr2
      calc 2 / ε = Real.sqrt ((2 / ε) ^ 2) := (Real.sqrt_sq (div_pos two_pos hε).le).symm
        _ < Real.sqrt r := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    have hm := mul_lt_mul_of_pos_right hsr hε
    rw [div_mul_cancel₀ _ hε.ne'] at hm
    linarith
  exact lt_of_le_of_lt hle hlt

private lemma tendsto_log4r_div_r2 :
    Filter.Tendsto (fun r : ℝ => (Real.log (4 * r) + 1) / r ^ 2) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun r : ℝ => 4 * (Real.log (4 * r) / (4 * r)) * (1 / r) +
      (1 / r) * (1 / r)) Filter.atTop (nhds 0) := by
    have hl : Filter.Tendsto (fun r : ℝ => Real.log (4 * r) / (4 * r))
        Filter.atTop (nhds 0) :=
      tendsto_log_div_r_atTop.comp
        (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) Filter.tendsto_id)
    have hi : Filter.Tendsto (fun r : ℝ => 1 / r) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    simpa using ((hl.const_mul 4).mul hi).add (hi.mul hi)
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : r ≠ 0 := by linarith
  field_simp

private lemma tendsto_axisSlope_minor_log :
    Filter.Tendsto (fun r : ℝ => r * axisSlope 1 r - 4 * (Real.log (4 * r) - 1))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using tendsto_log4r_div_r2.const_mul 40)
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
  rw [Real.norm_eq_abs]
  exact le_trans (axisSlope_minor_log_approx hr) (by ring_nf; rfl)

private lemma tendsto_axisSlope_major_four :
    Filter.Tendsto (fun r : ℝ => axisSlope r 1) Filter.atTop (nhds 4) := by
  have h0 : Filter.Tendsto (fun r : ℝ => 4 - axisSlope r 1) Filter.atTop (nhds 0) := by
    have hub : Filter.Tendsto (fun r : ℝ => 14 * ((Real.log (4 * r) + 1) / r ^ 2))
        Filter.atTop (nhds 0) := by simpa using tendsto_log4r_div_r2.const_mul 14
    refine squeeze_zero_norm' ?_ hub
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
    have ⟨hp, hle⟩ := axisSlope_major_approx hr
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact le_trans hle (by ring_nf; rfl)
  simpa using (tendsto_const_nhds (x := (4 : ℝ))).sub h0

private lemma tendsto_virialRatio_refined :
    Filter.Tendsto (fun r : ℝ => virialRatio r * (Real.log (4 * r) - 1) / r ^ 2)
      Filter.atTop (nhds 1) := by
  have hlog_inf : Filter.Tendsto (fun r : ℝ => Real.log (4 * r) - 1)
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        Filter.tendsto_id)).atTop_add tendsto_const_nhds
  have hden : Filter.Tendsto (fun r : ℝ => (r * axisSlope 1 r) / (Real.log (4 * r) - 1))
      Filter.atTop (nhds 4) := by
    have h1 : Filter.Tendsto
        (fun r : ℝ => 4 + (r * axisSlope 1 r - 4 * (Real.log (4 * r) - 1)) /
          (Real.log (4 * r) - 1)) Filter.atTop (nhds 4) := by
      simpa using (tendsto_const_nhds (x := (4 : ℝ))).add
        (tendsto_axisSlope_minor_log.div_atTop hlog_inf)
    refine h1.congr' ?_
    filter_upwards [hlog_inf.eventually_gt_atTop 0] with r hr
    have hne : Real.log (4 * r) - 1 ≠ 0 := hr.ne'
    field_simp
    ring
  have hq : Filter.Tendsto
      (fun r : ℝ => axisSlope r 1 / ((r * axisSlope 1 r) / (Real.log (4 * r) - 1)))
      Filter.atTop (nhds 1) := by
    have := tendsto_axisSlope_major_four.div hden (by norm_num)
    rwa [div_self (by norm_num : (4 : ℝ) ≠ 0)] at this
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hlog_inf.eventually_gt_atTop 0] with r hr hl
  unfold virialRatio
  have hr0 : r ≠ 0 := by linarith
  have hs0 : axisSlope 1 r ≠ 0 := (axisSlope_pos zero_lt_one (by linarith)).ne'
  have hl0 : Real.log (4 * r) - 1 ≠ 0 := hl.ne'
  field_simp

private lemma tendsto_virialRatio_log :
    Filter.Tendsto (fun r : ℝ => virialRatio r * Real.log r / r ^ 2)
      Filter.atTop (nhds 1) := by
  have hlog_inf : Filter.Tendsto (fun r : ℝ => Real.log (4 * r) - 1)
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4)
        Filter.tendsto_id)).atTop_add tendsto_const_nhds
  have hrat : Filter.Tendsto (fun r : ℝ => Real.log r / (Real.log (4 * r) - 1))
      Filter.atTop (nhds 1) := by
    have hinv : Filter.Tendsto (fun r : ℝ => 1 + (Real.log 4 - 1) / Real.log r)
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
    have hinv' : Filter.Tendsto (fun r : ℝ => (Real.log (4 * r) - 1) / Real.log r)
        Filter.atTop (nhds 1) := by
      refine hinv.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
      have hlr : Real.log r ≠ 0 := (Real.log_pos (by linarith)).ne'
      rw [Real.log_mul (by norm_num) (by linarith)]
      field_simp; ring
    simpa using hinv'.inv₀ one_ne_zero
  have hprod := tendsto_virialRatio_refined.mul hrat
  rw [mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ), hlog_inf.eventually_gt_atTop 0] with r hr hl
  have hl0 : Real.log (4 * r) - 1 ≠ 0 := hl.ne'
  have hr0 : r ≠ 0 := by linarith
  field_simp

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
      Filter.atTop (nhds 1) :=
  ⟨continuousOn_virialRatio, strictMonoOn_virialRatio, bijOn_virialRatio, virialRatio_one,
   fun _ hr => virialRatio_inv hr, fun _ hr => virialRatio_bounds hr,
   tendsto_axisSlope_minor_log, tendsto_virialRatio_refined, tendsto_virialRatio_log⟩

/-! ### Section 3: Inverse `SPD₂` operator parameterization, strict convexity, and `C¹` calculus -/

/-- A `2 × 2` real symmetric matrix `[[m, p], [p, n]]` stored as `(m, p, n)`. -/
private abbrev Sym2 := ℝ × ℝ × ℝ

private def symAdd (A B : Sym2) : Sym2 := (A.1 + B.1, A.2.1 + B.2.1, A.2.2 + B.2.2)

private def symSub (A B : Sym2) : Sym2 := (A.1 - B.1, A.2.1 - B.2.1, A.2.2 - B.2.2)

private def symSmul (s : ℝ) (A : Sym2) : Sym2 := (s * A.1, s * A.2.1, s * A.2.2)

private def symApp (A : Sym2) (x : Point) : Point :=
  (A.1 * x.1 + A.2.1 * x.2, A.2.1 * x.1 + A.2.2 * x.2)

private def symQuad (A : Sym2) (x : Point) : ℝ :=
  A.1 * x.1 ^ 2 + 2 * A.2.1 * x.1 * x.2 + A.2.2 * x.2 ^ 2

private def symTr (A : Sym2) : ℝ := A.1 + A.2.2

private def symDet (A : Sym2) : ℝ := A.1 * A.2.2 - A.2.1 ^ 2

private def symDisc (A : Sym2) : ℝ := (A.1 - A.2.2) ^ 2 + 4 * A.2.1 ^ 2

private def IsSPD (A : Sym2) : Prop := 0 < A.1 ∧ 0 < symDet A

private def lamMin (A : Sym2) : ℝ := (symTr A - Real.sqrt (symDisc A)) / 2

private def lamMax (A : Sym2) : ℝ := (symTr A + Real.sqrt (symDisc A)) / 2

private def symInvApp (A : Sym2) (x : Point) : Point :=
  ((A.2.2 * x.1 - A.2.1 * x.2) / symDet A, (-A.2.1 * x.1 + A.1 * x.2) / symDet A)

private def ptSub (x y : Point) : Point := (x.1 - y.1, x.2 - y.2)

private def ptDot (x y : Point) : ℝ := x.1 * y.1 + x.2 * y.2

private def rotPt (θ : ℝ) (x : Point) : Point :=
  (Real.cos θ * x.1 + Real.sin θ * x.2, -Real.sin θ * x.1 + Real.cos θ * x.2)

private def unrotPt (θ : ℝ) (x : Point) : Point :=
  (Real.cos θ * x.1 - Real.sin θ * x.2, Real.sin θ * x.1 + Real.cos θ * x.2)

/-- Build `R_θᵀ [[h11, h12], [h12, h22]] R_θ` as a `Sym2`. -/
private def unrotSym (θ h11 h12 h22 : ℝ) : Sym2 :=
  let c := Real.cos θ
  let s := Real.sin θ
  (c ^ 2 * h11 - 2 * c * s * h12 + s ^ 2 * h22,
   c * s * (h11 - h22) + (c ^ 2 - s ^ 2) * h12,
   s ^ 2 * h11 + 2 * c * s * h12 + c ^ 2 * h22)

/-- Shape operator `A_E = R_θᵀ diag(1/a, 1/b) R_θ ∈ SPD₂` of an ellipse `E`. -/
private def ellipseSym (E : Ellipse) : Sym2 :=
  unrotSym E.angle (1 / E.a) 0 (1 / E.b)

/-- Shift vector `q_E = A_E E.center` so that `region E = {p | radiusSq (A_E p - q_E) ≤ 1}`. -/
private def ellipseShift (E : Ellipse) : Point :=
  symApp (ellipseSym E) E.center

/-- Operator perimeter functional on `SPD₂`. -/
private def opPerim (A : Sym2) : ℝ := perimeter (lamMin A)⁻¹ (lamMax A)⁻¹

private lemma symDisc_nonneg (A : Sym2) : 0 ≤ symDisc A := by
  unfold symDisc; positivity

private lemma lamMin_le_lamMax (A : Sym2) : lamMin A ≤ lamMax A := by
  unfold lamMin lamMax; linarith [Real.sqrt_nonneg (symDisc A)]

private lemma lamMin_add_lamMax (A : Sym2) : lamMin A + lamMax A = symTr A := by
  unfold lamMin lamMax; ring

private lemma lamMin_mul_lamMax (A : Sym2) : lamMin A * lamMax A = symDet A := by
  unfold lamMin lamMax symTr symDet
  have hsq : Real.sqrt (symDisc A) ^ 2 = symDisc A := Real.sq_sqrt (symDisc_nonneg A)
  calc (A.1 + A.2.2 - Real.sqrt (symDisc A)) / 2 * ((A.1 + A.2.2 + Real.sqrt (symDisc A)) / 2)
      = ((A.1 + A.2.2) ^ 2 - Real.sqrt (symDisc A) ^ 2) / 4 := by ring
    _ = ((A.1 + A.2.2) ^ 2 - symDisc A) / 4 := by rw [hsq]
    _ = A.1 * A.2.2 - A.2.1 ^ 2 := by unfold symDisc; ring

private lemma isSPD_iff_lamMin_pos (A : Sym2) : IsSPD A ↔ 0 < lamMin A := by
  constructor
  · rintro ⟨ha1, hdet⟩
    have ha2 : 0 < A.2.2 := by unfold symDet at hdet; nlinarith [sq_nonneg A.2.1]
    have htr : 0 < symTr A := by unfold symTr; linarith
    have hlt : Real.sqrt (symDisc A) < symTr A := by
      rw [← Real.sqrt_sq htr.le]
      apply Real.sqrt_lt_sqrt (symDisc_nonneg A)
      unfold symDisc symTr symDet at *; nlinarith
    unfold lamMin; linarith
  · intro hmin
    have hmax : 0 < lamMax A := lt_of_lt_of_le hmin (lamMin_le_lamMax A)
    have hdet : 0 < symDet A := by rw [← lamMin_mul_lamMax]; exact mul_pos hmin hmax
    have htr : 0 < symTr A := by rw [← lamMin_add_lamMax]; linarith
    have ha1 : 0 < A.1 := by
      unfold symDet symTr at *
      by_contra h
      push Not at h
      have ha2 : 0 < A.2.2 := by linarith
      nlinarith [sq_nonneg A.2.1]
    exact ⟨ha1, hdet⟩

private lemma symApp_symInvApp {A : Sym2} (hd : symDet A ≠ 0) (x : Point) :
    symApp A (symInvApp A x) = x := by
  unfold symApp symInvApp
  refine Prod.ext ?_ ?_ <;>
    (dsimp only; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd];
     unfold symDet; ring)

private lemma symInvApp_symApp {A : Sym2} (hd : symDet A ≠ 0) (x : Point) :
    symInvApp A (symApp A x) = x := by
  unfold symApp symInvApp
  refine Prod.ext ?_ ?_ <;> (dsimp only; rw [div_eq_iff hd]; unfold symDet; ring)

private lemma rotPt_unrotPt (θ : ℝ) (x : Point) : rotPt θ (unrotPt θ x) = x := by
  have h := Real.cos_sq_add_sin_sq θ
  unfold rotPt unrotPt
  exact Prod.ext (by dsimp only; linear_combination x.1 * h)
    (by dsimp only; linear_combination x.2 * h)

private lemma unrotPt_rotPt (θ : ℝ) (x : Point) : unrotPt θ (rotPt θ x) = x := by
  have h := Real.cos_sq_add_sin_sq θ
  unfold rotPt unrotPt
  exact Prod.ext (by dsimp only; linear_combination x.1 * h)
    (by dsimp only; linear_combination x.2 * h)

private lemma radiusSq_rotPt (θ : ℝ) (x : Point) : radiusSq (rotPt θ x) = radiusSq x := by
  have h := Real.cos_sq_add_sin_sq θ
  unfold radiusSq rotPt; dsimp only
  linear_combination (x.1 ^ 2 + x.2 ^ 2) * h

private lemma radiusSq_unrotPt (θ : ℝ) (x : Point) : radiusSq (unrotPt θ x) = radiusSq x := by
  have h := Real.cos_sq_add_sin_sq θ
  unfold radiusSq unrotPt; dsimp only
  linear_combination (x.1 ^ 2 + x.2 ^ 2) * h

private lemma rotPt_symApp_unrotSym (θ h11 h12 h22 : ℝ) (x : Point) :
    rotPt θ (symApp (unrotSym θ h11 h12 h22) x) =
      let u := rotPt θ x
      (h11 * u.1 + h12 * u.2, h12 * u.1 + h22 * u.2) := by
  have h := Real.cos_sq_add_sin_sq θ
  unfold rotPt symApp unrotSym
  ext
  · dsimp only
    calc Real.cos θ * ((Real.cos θ ^ 2 * h11 - 2 * Real.cos θ * Real.sin θ * h12 +
            Real.sin θ ^ 2 * h22) * x.1 +
            (Real.cos θ * Real.sin θ * (h11 - h22) +
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) * h12) * x.2) +
          Real.sin θ * ((Real.cos θ * Real.sin θ * (h11 - h22) +
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) * h12) * x.1 +
            (Real.sin θ ^ 2 * h11 + 2 * Real.cos θ * Real.sin θ * h12 +
            Real.cos θ ^ 2 * h22) * x.2)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
            (h11 * (Real.cos θ * x.1 + Real.sin θ * x.2) +
             h12 * (-Real.sin θ * x.1 + Real.cos θ * x.2)) := by ring
      _ = h11 * (Real.cos θ * x.1 + Real.sin θ * x.2) +
            h12 * (-Real.sin θ * x.1 + Real.cos θ * x.2) := by rw [h, one_mul]
  · dsimp only
    calc -Real.sin θ * ((Real.cos θ ^ 2 * h11 - 2 * Real.cos θ * Real.sin θ * h12 +
            Real.sin θ ^ 2 * h22) * x.1 +
            (Real.cos θ * Real.sin θ * (h11 - h22) +
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) * h12) * x.2) +
          Real.cos θ * ((Real.cos θ * Real.sin θ * (h11 - h22) +
            (Real.cos θ ^ 2 - Real.sin θ ^ 2) * h12) * x.1 +
            (Real.sin θ ^ 2 * h11 + 2 * Real.cos θ * Real.sin θ * h12 +
            Real.cos θ ^ 2 * h22) * x.2)
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
            (h12 * (Real.cos θ * x.1 + Real.sin θ * x.2) +
             h22 * (-Real.sin θ * x.1 + Real.cos θ * x.2)) := by ring
      _ = h12 * (Real.cos θ * x.1 + Real.sin θ * x.2) +
            h22 * (-Real.sin θ * x.1 + Real.cos θ * x.2) := by rw [h, one_mul]

private lemma rotPt_symApp_eq (θ : ℝ) (H : Sym2) :
    let e1 : Point := (Real.cos θ, Real.sin θ)
    let e2 : Point := (-Real.sin θ, Real.cos θ)
    let h11 := symQuad H e1
    let h12 := ptDot e1 (symApp H e2)
    let h22 := symQuad H e2
    H = unrotSym θ h11 h12 h22 := by
  have h := Real.cos_sq_add_sin_sq θ
  have h2 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [h, one_pow]
  dsimp only
  unfold unrotSym symQuad ptDot symApp
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
  · linear_combination -H.1 * h2
  · linear_combination -H.2.1 * h2
  · linear_combination -H.2.2 * h2

private lemma rayleigh_bounds (A : Sym2) {u : Point} (hu : radiusSq u = 1) :
    lamMin A ≤ symQuad A u ∧ symQuad A u ≤ lamMax A := by
  unfold radiusSq at hu
  set d : ℝ := u.1 ^ 2 - u.2 ^ 2
  set e : ℝ := 2 * u.1 * u.2
  have hde : d ^ 2 + e ^ 2 = 1 := by simp only [d, e]; nlinarith
  have hq : 2 * symQuad A u - symTr A = (A.1 - A.2.2) * d + 2 * A.2.1 * e := by
    unfold symQuad symTr; simp only [d, e]; linear_combination (A.1 + A.2.2) * hu
  have hcs : ((A.1 - A.2.2) * d + 2 * A.2.1 * e) ^ 2 ≤ symDisc A := by
    unfold symDisc
    nlinarith [sq_nonneg ((A.1 - A.2.2) * e - 2 * A.2.1 * d)]
  have habs : |2 * symQuad A u - symTr A| ≤ Real.sqrt (symDisc A) := by
    rw [hq, ← Real.sqrt_sq (abs_nonneg _), sq_abs]
    exact Real.sqrt_le_sqrt hcs
  rw [abs_le] at habs
  unfold lamMin lamMax
  exact ⟨by linarith, by linarith⟩

private lemma exists_angle_of_unit {u : Point} (hu : radiusSq u = 1) :
    ∃ θ : ℝ, Real.cos θ = u.1 ∧ Real.sin θ = u.2 := by
  unfold radiusSq at hu
  have hu1 : u.1 ∈ Set.Icc (Real.cos Real.pi) (Real.cos 0) := by
    rw [Real.cos_pi, Real.cos_zero]
    exact ⟨by nlinarith only [hu, sq_nonneg u.2], by nlinarith only [hu, sq_nonneg u.2]⟩
  obtain ⟨θ₀, hθ₀, hcos⟩ := intermediate_value_Icc' Real.pi_pos.le
    Real.continuous_cos.continuousOn hu1
  have hs0 : 0 ≤ Real.sin θ₀ := Real.sin_nonneg_of_mem_Icc hθ₀
  have hsq : Real.sin θ₀ ^ 2 = u.2 ^ 2 := by
    have hcs := Real.cos_sq_add_sin_sq θ₀
    rw [hcos] at hcs; linarith
  by_cases hu2 : 0 ≤ u.2
  · exact ⟨θ₀, hcos, (sq_eq_sq₀ hs0 hu2).mp hsq⟩
  · have hnu2 : 0 ≤ -u.2 := by linarith
    have heq : Real.sin θ₀ = -u.2 := (sq_eq_sq₀ hs0 hnu2).mp (by rwa [neg_sq])
    exact ⟨-θ₀, by rw [Real.cos_neg]; exact hcos, by rw [Real.sin_neg, heq, neg_neg]⟩

private lemma exists_eigen_unit (A : Sym2) :
    ∃ u : Point, radiusSq u = 1 ∧
      symApp A u = (lamMin A * u.1, lamMin A * u.2) ∧
      symApp A (-u.2, u.1) = (lamMax A * (-u.2), lamMax A * u.1) := by
  by_cases hp : A.2.1 = 0
  · have hdisc : Real.sqrt (symDisc A) = |A.1 - A.2.2| := by
      unfold symDisc; rw [hp]; simp [Real.sqrt_sq_eq_abs]
    by_cases hle : A.1 ≤ A.2.2
    · have habs : |A.1 - A.2.2| = A.2.2 - A.1 := by
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      have hmin : lamMin A = A.1 := by unfold lamMin symTr; rw [hdisc, habs]; ring
      have hmax : lamMax A = A.2.2 := by unfold lamMax symTr; rw [hdisc, habs]; ring
      refine ⟨(1, 0), by unfold radiusSq; norm_num, ?_, ?_⟩
      · unfold symApp; rw [hp, hmin]; ext <;> simp
      · unfold symApp; rw [hp, hmax]; ext <;> simp
    · have habs : |A.1 - A.2.2| = A.1 - A.2.2 := abs_of_pos (by linarith)
      have hmin : lamMin A = A.2.2 := by unfold lamMin symTr; rw [hdisc, habs]; ring
      have hmax : lamMax A = A.1 := by unfold lamMax symTr; rw [hdisc, habs]; ring
      refine ⟨(0, 1), by unfold radiusSq; norm_num, ?_, ?_⟩
      · unfold symApp; rw [hp, hmin]; ext <;> simp
      · unfold symApp; rw [hp, hmax]; ext <;> simp
  · let w : Point := (A.2.1, lamMin A - A.1)
    have hw_pos : 0 < radiusSq w := by
      unfold radiusSq; dsimp only [w]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hp) (sq_nonneg _)
    let n : ℝ := Real.sqrt (radiusSq w)
    have hn : 0 < n := Real.sqrt_pos.mpr hw_pos
    let u : Point := (w.1 / n, w.2 / n)
    have hu : radiusSq u = 1 := by
      unfold radiusSq; dsimp only [u]
      rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (sq_pos_of_pos hn).ne']
      exact (Real.sq_sqrt hw_pos.le).symm
    have hchar : (lamMin A - A.1) * (lamMin A - A.2.2) = A.2.1 ^ 2 := by
      have hs := lamMin_add_lamMax A
      have hm := lamMin_mul_lamMax A
      unfold symTr at hs; unfold symDet at hm
      linear_combination lamMin A * hs - hm
    have htr := lamMin_add_lamMax A
    unfold symTr at htr
    have hn0 : n ≠ 0 := hn.ne'
    refine ⟨u, hu, ?_, ?_⟩
    · unfold symApp; dsimp only [u, w]
      refine Prod.ext (by dsimp only; field_simp; ring)
        (by dsimp only; field_simp; linear_combination -hchar)
    · unfold symApp; dsimp only [u, w]
      refine Prod.ext
        (by dsimp only; field_simp; linear_combination (lamMin A - A.1) * htr - hchar)
        (by dsimp only; field_simp; linear_combination -htr)

private lemma eigen_of_quad_eq_lamMin (A : Sym2) {u : Point} (hu : radiusSq u = 1)
    (hq : symQuad A u = lamMin A) :
    symApp A u = (lamMin A * u.1, lamMin A * u.2) ∧
    symApp A (-u.2, u.1) = (lamMax A * (-u.2), lamMax A * u.1) := by
  let v : Point := (-u.2, u.1)
  have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  have hv : radiusSq v = 1 := by unfold radiusSq; dsimp only [v]; linarith
  have h11 : ptDot u (symApp A u) = lamMin A := by
    rw [← hq]; unfold ptDot symApp symQuad; ring
  have h22 : ptDot v (symApp A v) = lamMax A := by
    have hsum : ptDot u (symApp A u) + ptDot v (symApp A v) = symTr A := by
      unfold ptDot symApp symTr; dsimp only [v]; linear_combination (A.1 + A.2.2) * hu1
    linarith [lamMin_add_lamMax A]
  set β : ℝ := ptDot u (symApp A v)
  have hdet_eq : lamMin A * lamMax A - β ^ 2 = symDet A := by
    rw [← h11, ← h22]
    simp only [β]; unfold ptDot symApp symDet; dsimp only [v]
    have h2 : (u.1 ^ 2 + u.2 ^ 2) ^ 2 = 1 := by rw [hu1, one_pow]
    linear_combination (A.1 * A.2.2 - A.2.1 ^ 2) * h2
  have hβ : β = 0 := by nlinarith [lamMin_mul_lamMax A]
  have hβ' : ptDot v (symApp A u) = 0 := by
    rw [← hβ]; simp only [β]; unfold ptDot symApp; dsimp only [v]; ring
  have hexpand : ∀ z : Point,
      z = (ptDot u z * u.1 + ptDot v z * v.1, ptDot u z * u.2 + ptDot v z * v.2) := by
    intro z; unfold ptDot; dsimp only [v]
    exact Prod.ext (by dsimp only; linear_combination -z.1 * hu1)
      (by dsimp only; linear_combination -z.2 * hu1)
  refine ⟨?_, ?_⟩
  · have he := hexpand (symApp A u)
    rw [h11, hβ'] at he; simpa using he
  · have he := hexpand (symApp A v)
    have hβ0 : ptDot u (symApp A v) = 0 := hβ
    rw [hβ0, h22] at he; simpa [v] using he

private lemma sym_eq_of_common_basis {A B : Sym2} {u : Point} (hu : radiusSq u = 1)
    (h1 : symApp A u = symApp B u) (h2 : symApp A (-u.2, u.1) = symApp B (-u.2, u.1)) :
    A = B := by
  have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
  have h1a := congrArg Prod.fst h1
  have h1b := congrArg Prod.snd h1
  have h2a := congrArg Prod.fst h2
  have h2b := congrArg Prod.snd h2
  unfold symApp at h1a h1b h2a h2b
  dsimp only at h1a h1b h2a h2b
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination u.1 * h1a - u.2 * h2a + (A.1 - B.1) * (-hu1)
  · linear_combination u.2 * h1a + u.1 * h2a + (A.2.1 - B.2.1) * (-hu1)
  · linear_combination u.2 * h1b + u.1 * h2b + (A.2.2 - B.2.2) * (-hu1)

private lemma lamMin_concave (A B : Sym2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (1 - s) * lamMin A + s * lamMin B ≤ lamMin (symAdd (symSmul (1 - s) A) (symSmul s B)) := by
  set C := symAdd (symSmul (1 - s) A) (symSmul s B)
  obtain ⟨u, hu, he1, _⟩ := exists_eigen_unit C
  have hqC : symQuad C u = lamMin C := by
    have : symQuad C u = ptDot u (symApp C u) := by unfold symQuad ptDot symApp; ring
    rw [this, he1]; have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
    unfold ptDot; dsimp only; linear_combination lamMin C * hu1
  have hlin : symQuad C u = (1 - s) * symQuad A u + s * symQuad B u := by
    simp only [C]; unfold symQuad symAdd symSmul; ring
  have hA := (rayleigh_bounds A hu).1
  have hB := (rayleigh_bounds B hu).1
  have h1s : 0 ≤ 1 - s := by linarith
  nlinarith

private lemma sym_eq_of_lamMin_affine {A B : Sym2} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (heq_min : lamMin A = lamMin B) (heq_max : lamMax A = lamMax B)
    (haff : lamMin (symAdd (symSmul (1 - s) A) (symSmul s B)) =
      (1 - s) * lamMin A + s * lamMin B) : A = B := by
  set C := symAdd (symSmul (1 - s) A) (symSmul s B)
  obtain ⟨u, hu, he1, _⟩ := exists_eigen_unit C
  have hqC : symQuad C u = lamMin C := by
    have : symQuad C u = ptDot u (symApp C u) := by unfold symQuad ptDot symApp; ring
    rw [this, he1]; have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
    unfold ptDot; dsimp only; linear_combination lamMin C * hu1
  have hlin : symQuad C u = (1 - s) * symQuad A u + s * symQuad B u := by
    simp only [C]; unfold symQuad symAdd symSmul; ring
  have hA := (rayleigh_bounds A hu).1
  have hB := (rayleigh_bounds B hu).1
  have h1s : 0 < 1 - s := by linarith
  have hqA : symQuad A u = lamMin A := by nlinarith
  have hqB : symQuad B u = lamMin B := by nlinarith
  obtain ⟨hAu, hAv⟩ := eigen_of_quad_eq_lamMin A hu hqA
  obtain ⟨hBu, hBv⟩ := eigen_of_quad_eq_lamMin B hu hqB
  refine sym_eq_of_common_basis hu ?_ ?_
  · rw [hAu, hBu, heq_min]
  · rw [hAv, hBv, heq_max]

private lemma isSPD_convex {A B : Sym2} (hA : IsSPD A) (hB : IsSPD B) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : IsSPD (symAdd (symSmul (1 - s) A) (symSmul s B)) := by
  rw [isSPD_iff_lamMin_pos] at *
  have hle := lamMin_concave A B hs0 hs1
  have hpos : 0 < (1 - s) * lamMin A + s * lamMin B := by
    rcases eq_or_lt_of_le hs0 with rfl | hs0'
    · simp [hA]
    · have : 0 ≤ (1 - s) * lamMin A := mul_nonneg (by linarith) hA.le
      linarith [mul_pos hs0' hB]
  exact lt_of_lt_of_le hpos hle

private lemma coord_eq_rotPt_ellipseSym (E : Ellipse) (p : Point) :
    coord E p = rotPt E.angle (ptSub (symApp (ellipseSym E) p) (ellipseShift E)) := by
  have hlin : ptSub (symApp (ellipseSym E) p) (ellipseShift E) =
      symApp (ellipseSym E) (ptSub p E.center) := by
    unfold ellipseShift ptSub symApp; ext <;> (dsimp only; ring)
  rw [hlin]
  unfold ellipseSym
  rw [rotPt_symApp_unrotSym]
  unfold coord rotPt ptSub
  ext <;> (dsimp only; ring)

private lemma radiusSq_coord_eq_sym (E : Ellipse) (p : Point) :
    radiusSq (coord E p) = radiusSq (ptSub (symApp (ellipseSym E) p) (ellipseShift E)) := by
  rw [coord_eq_rotPt_ellipseSym, radiusSq_rotPt]

private lemma unrotSym_diag_spectrum (θ d1 d2 : ℝ) :
    lamMin (unrotSym θ d1 0 d2) = min d1 d2 ∧
    lamMax (unrotSym θ d1 0 d2) = max d1 d2 := by
  have h := Real.cos_sq_add_sin_sq θ
  have htr : symTr (unrotSym θ d1 0 d2) = d1 + d2 := by
    unfold symTr unrotSym; dsimp only; linear_combination (d1 + d2) * h
  have hdisc : symDisc (unrotSym θ d1 0 d2) = (d1 - d2) ^ 2 := by
    have h2 : (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 = 1 := by rw [h, one_pow]
    unfold symDisc unrotSym; dsimp only; linear_combination (d1 - d2) ^ 2 * h2
  have hsr : Real.sqrt (symDisc (unrotSym θ d1 0 d2)) = |d1 - d2| := by
    rw [hdisc, Real.sqrt_sq_eq_abs]
  unfold lamMin lamMax
  rw [htr, hsr]
  by_cases hle : d1 ≤ d2
  · rw [min_eq_left hle, max_eq_right hle, abs_of_nonpos (by linarith)]
    constructor <;> ring
  · have hge : d2 ≤ d1 := le_of_not_ge hle
    rw [min_eq_right hge, max_eq_left hge, abs_of_nonneg (by linarith)]
    constructor <;> ring

private lemma ellipseSym_spectrum (E : Ellipse) :
    lamMin (ellipseSym E) = (max E.a E.b)⁻¹ ∧
    lamMax (ellipseSym E) = (min E.a E.b)⁻¹ ∧
    IsSPD (ellipseSym E) ∧
    opPerim (ellipseSym E) = perimeter E.a E.b := by
  have ⟨h1, h2⟩ := unrotSym_diag_spectrum E.angle (1 / E.a) (1 / E.b)
  simp only [one_div] at h1 h2
  have hmin_eq : min E.a⁻¹ E.b⁻¹ = (max E.a E.b)⁻¹ := by
    by_cases h : E.a ≤ E.b
    · rw [max_eq_right h, min_eq_right (inv_anti₀ E.a_pos h)]
    · have h' : E.b ≤ E.a := le_of_not_ge h
      rw [max_eq_left h', min_eq_left (inv_anti₀ E.b_pos h')]
  have hmax_eq : max E.a⁻¹ E.b⁻¹ = (min E.a E.b)⁻¹ := by
    by_cases h : E.a ≤ E.b
    · rw [min_eq_left h, max_eq_left (inv_anti₀ E.a_pos h)]
    · have h' : E.b ≤ E.a := le_of_not_ge h
      rw [min_eq_right h', max_eq_right (inv_anti₀ E.b_pos h')]
  have hl1 : lamMin (ellipseSym E) = (max E.a E.b)⁻¹ := by
    unfold ellipseSym; simpa [one_div, hmin_eq] using h1
  have hl2 : lamMax (ellipseSym E) = (min E.a E.b)⁻¹ := by
    unfold ellipseSym; simpa [one_div, hmax_eq] using h2
  have hspd : IsSPD (ellipseSym E) := by
    rw [isSPD_iff_lamMin_pos, hl1]; exact inv_pos.mpr (lt_max_of_lt_left E.a_pos)
  have hop : opPerim (ellipseSym E) = perimeter E.a E.b := by
    unfold opPerim; rw [hl1, hl2, inv_inv, inv_inv]
    by_cases h : E.a ≤ E.b
    · rw [max_eq_right h, min_eq_left h, perimeter_comm]
    · have h' : E.b ≤ E.a := le_of_not_ge h
      rw [max_eq_left h', min_eq_right h']
  exact ⟨hl1, hl2, hspd, hop⟩

private lemma exists_ellipse_of_isSPD {A : Sym2} (hA : IsSPD A) (q : Point) :
    ∃ E : Ellipse, ellipseSym E = A ∧ ellipseShift E = q ∧
      perimeter E.a E.b = opPerim A ∧
      region E = {p | radiusSq (ptSub (symApp A p) q) ≤ 1} := by
  have hmin : 0 < lamMin A := (isSPD_iff_lamMin_pos A).mp hA
  have hmax : 0 < lamMax A := lt_of_lt_of_le hmin (lamMin_le_lamMax A)
  obtain ⟨u, hu, he1, he2⟩ := exists_eigen_unit A
  obtain ⟨θ, hc, hs⟩ := exists_angle_of_unit hu
  let E : Ellipse :=
    { center := symInvApp A q
      angle := θ
      a := (lamMin A)⁻¹
      b := (lamMax A)⁻¹
      a_pos := inv_pos.mpr hmin
      b_pos := inv_pos.mpr hmax }
  have hEA : ellipseSym E = A := by
    have hu_eq : u = (Real.cos θ, Real.sin θ) := Prod.ext hc.symm hs.symm
    have hv_eq : (-u.2, u.1) = (-Real.sin θ, Real.cos θ) := by simp [hc, hs]
    refine sym_eq_of_common_basis hu ?_ ?_
    · have hr := rotPt_symApp_unrotSym θ (1 / E.a) 0 (1 / E.b) u
      have hru : rotPt θ u = (1, 0) := by
        rw [hu_eq]; unfold rotPt
        exact Prod.ext (by dsimp only; linear_combination Real.cos_sq_add_sin_sq θ)
          (by dsimp only; ring)
      simp only [E, one_div, inv_inv, hru, mul_one, mul_zero, add_zero] at hr
      have happ := congrArg (unrotPt θ) hr
      rw [unrotPt_rotPt] at happ
      unfold ellipseSym; simp only [E, one_div, inv_inv]
      rw [happ, he1, hu_eq]; unfold unrotPt
      exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
    · have hr := rotPt_symApp_unrotSym θ (1 / E.a) 0 (1 / E.b) (-u.2, u.1)
      have hrv : rotPt θ (-u.2, u.1) = (0, 1) := by
        rw [hv_eq]; unfold rotPt
        exact Prod.ext (by dsimp only; ring)
          (by dsimp only; linear_combination Real.cos_sq_add_sin_sq θ)
      simp only [E, one_div, inv_inv, hrv, mul_one, mul_zero, zero_add] at hr
      have happ := congrArg (unrotPt θ) hr
      rw [unrotPt_rotPt] at happ
      unfold ellipseSym; simp only [E, one_div, inv_inv]
      rw [happ, he2]; unfold unrotPt
      exact Prod.ext (by dsimp only; rw [hs]; ring) (by dsimp only; rw [hc]; ring)
  have hEq : ellipseShift E = q := by
    unfold ellipseShift; rw [hEA]; exact symApp_symInvApp hA.2.ne' q
  have hper : perimeter E.a E.b = opPerim A := by
    rw [← (ellipseSym_spectrum E).2.2.2, hEA]
  have hreg : region E = {p | radiusSq (ptSub (symApp A p) q) ≤ 1} := by
    ext p; change radiusSq (coord E p) ≤ 1 ↔ radiusSq (ptSub (symApp A p) q) ≤ 1
    rw [radiusSq_coord_eq_sym, hEA, hEq]
  exact ⟨E, hEA, hEq, hper, hreg⟩

/-- Filled-region equality uniquely determines the inverse `SPD₂` parameters `(A, q)`,
hence also the center and unordered semiaxis pair of an ellipse. -/
private lemma spd_param_eq_of_region_eq {A B : Sym2} (hA : IsSPD A) (hB : IsSPD B)
    {qA qB : Point}
    (hreg : {p : Point | radiusSq (ptSub (symApp A p) qA) ≤ 1} =
      {p : Point | radiusSq (ptSub (symApp B p) qB) ≤ 1}) :
    A = B ∧ qA = qB := by
  have hle_norm : ∀ {M N : Sym2} (hM : IsSPD M) {pM pN : Point},
      {p : Point | radiusSq (ptSub (symApp M p) pM) ≤ 1} ⊆
        {p : Point | radiusSq (ptSub (symApp N p) pN) ≤ 1} →
      ∀ z : Point, radiusSq z = 1 → radiusSq (symApp N z) ≤ radiusSq (symApp M z) := by
    intro M N hM pM pN hsub z hz
    have hpos : 0 < radiusSq (symApp M z) := by
      by_contra h
      push Not at h
      have h0 : symApp M z = (0, 0) := by
        unfold radiusSq at h
        exact Prod.ext (by nlinarith only [h, sq_nonneg (symApp M z).1, sq_nonneg (symApp M z).2])
          (by nlinarith only [h, sq_nonneg (symApp M z).1, sq_nonneg (symApp M z).2])
      have hz0 : z = (0, 0) := by
        have := congrArg (symInvApp M) h0
        rw [symInvApp_symApp hM.2.ne'] at this
        simpa [symInvApp] using this
      rw [hz0] at hz; unfold radiusSq at hz; norm_num at hz
    let r : ℝ := Real.sqrt (radiusSq (symApp M z))
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    let c : Point := symInvApp M pM
    have hcM : symApp M c = pM := symApp_symInvApp hM.2.ne' pM
    let p1 : Point := (c.1 + z.1 / r, c.2 + z.2 / r)
    let p2 : Point := (c.1 - z.1 / r, c.2 - z.2 / r)
    have hp1 : radiusSq (ptSub (symApp M p1) pM) ≤ 1 := by
      have hid : ptSub (symApp M p1) pM = ((symApp M z).1 / r, (symApp M z).2 / r) := by
        rw [← hcM]; unfold ptSub symApp; dsimp only [p1]
        have hr0 := hr.ne'
        exact Prod.ext (by dsimp only; field_simp; ring) (by dsimp only; field_simp; ring)
      rw [hid]; unfold radiusSq; dsimp only
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le]
      exact le_of_eq (div_self hpos.ne')
    have hp2 : radiusSq (ptSub (symApp M p2) pM) ≤ 1 := by
      have hid : ptSub (symApp M p2) pM = (-(symApp M z).1 / r, -(symApp M z).2 / r) := by
        rw [← hcM]; unfold ptSub symApp; dsimp only [p2]
        have hr0 := hr.ne'
        exact Prod.ext (by dsimp only; field_simp; ring) (by dsimp only; field_simp; ring)
      rw [hid]; unfold radiusSq; dsimp only
      rw [div_pow, div_pow, neg_sq, neg_sq, ← add_div, Real.sq_sqrt hpos.le]
      exact le_of_eq (div_self hpos.ne')
    have hq1 : radiusSq (ptSub (symApp N p1) pN) ≤ 1 := hsub hp1
    have hq2 : radiusSq (ptSub (symApp N p2) pN) ≤ 1 := hsub hp2
    have hpar : 2 * radiusSq (ptSub (symApp N c) pN) +
        2 * (radiusSq (symApp N z) / r ^ 2) =
        radiusSq (ptSub (symApp N p1) pN) + radiusSq (ptSub (symApp N p2) pN) := by
      unfold radiusSq ptSub symApp; dsimp only [p1, p2]
      have hr0 : r ≠ 0 := hr.ne'
      field_simp; ring
    have hnn : 0 ≤ radiusSq (ptSub (symApp N c) pN) := by unfold radiusSq; positivity
    have hdiv : radiusSq (symApp N z) / r ^ 2 ≤ 1 := by linarith
    rw [div_le_one (sq_pos_of_pos hr), Real.sq_sqrt hpos.le] at hdiv
    exact hdiv
  have hsq_eq : ∀ z : Point, radiusSq z = 1 →
      radiusSq (symApp A z) = radiusSq (symApp B z) := fun z hz =>
    le_antisymm (hle_norm hB hreg.symm.subset z hz) (hle_norm hA hreg.subset z hz)
  have hminA : 0 < lamMin A := (isSPD_iff_lamMin_pos A).mp hA
  have hminB : 0 < lamMin B := (isSPD_iff_lamMin_pos B).mp hB
  have hspec : ∀ {M : Sym2} (hM : IsSPD M) {z : Point}, radiusSq z = 1 →
      lamMin M ^ 2 ≤ radiusSq (symApp M z) ∧
      (radiusSq (symApp M z) = lamMin M ^ 2 →
        symApp M z = (lamMin M * z.1, lamMin M * z.2)) := by
    intro M hM z hz
    obtain ⟨u, hu, he1, he2⟩ := exists_eigen_unit M
    let v : Point := (-u.2, u.1)
    let α : ℝ := ptDot u z
    let β : ℝ := ptDot v z
    have hαβ : α ^ 2 + β ^ 2 = 1 := by
      have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
      have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
      simp only [α, β, v]; unfold ptDot
      linear_combination (z.1 ^ 2 + z.2 ^ 2) * hu1 + hz1
    have hz_ex : z = (α * u.1 + β * v.1, α * u.2 + β * v.2) := by
      have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
      simp only [α, β, v]; unfold ptDot
      exact Prod.ext (by dsimp only; linear_combination -z.1 * hu1)
        (by dsimp only; linear_combination -z.2 * hu1)
    have hMz : symApp M z =
        (α * lamMin M * u.1 + β * lamMax M * v.1,
         α * lamMin M * u.2 + β * lamMax M * v.2) := by
      have hlin : symApp M (α * u.1 + β * v.1, α * u.2 + β * v.2) =
          (α * (symApp M u).1 + β * (symApp M v).1,
           α * (symApp M u).2 + β * (symApp M v).2) := by
        unfold symApp; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
      conv_lhs => rw [hz_ex]
      rw [hlin, he1, he2]; simp only [v]; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
    have hrad : radiusSq (symApp M z) = α ^ 2 * lamMin M ^ 2 + β ^ 2 * lamMax M ^ 2 := by
      have hu1 : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
      rw [hMz]; unfold radiusSq; simp only [v]
      linear_combination (α ^ 2 * lamMin M ^ 2 + β ^ 2 * lamMax M ^ 2) * hu1
    have hmpos : 0 < lamMin M := (isSPD_iff_lamMin_pos M).mp hM
    have hle : lamMin M ^ 2 ≤ lamMax M ^ 2 :=
      pow_le_pow_left₀ hmpos.le (lamMin_le_lamMax M) 2
    refine ⟨by
      rw [hrad]
      have hnn := mul_nonneg (sq_nonneg β) (sub_nonneg.mpr hle)
      have heq0 : α ^ 2 * lamMin M ^ 2 + β ^ 2 * lamMax M ^ 2 - lamMin M ^ 2 =
          β ^ 2 * (lamMax M ^ 2 - lamMin M ^ 2) := by linear_combination lamMin M ^ 2 * hαβ
      linarith, fun heq => ?_⟩
    rw [hrad] at heq
    have hterm : β ^ 2 * (lamMax M ^ 2 - lamMin M ^ 2) = 0 := by
      linear_combination heq - lamMin M ^ 2 * hαβ
    have hβlam : β * lamMax M = β * lamMin M := by
      rcases mul_eq_zero.mp hterm with hβ0 | hlam0
      · have : β = 0 := sq_eq_zero_iff.mp hβ0; simp [this]
      · have hle' := lamMin_le_lamMax M
        have : lamMax M = lamMin M := by
          nlinarith only [hlam0, (isSPD_iff_lamMin_pos M).mp hM, hle']
        rw [this]
    rw [hMz, hβlam]
    conv_rhs => rw [hz_ex]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  obtain ⟨uA, huA, heA1, heA2⟩ := exists_eigen_unit A
  obtain ⟨uB, huB, heB1, _⟩ := exists_eigen_unit B
  have hradA : radiusSq (symApp A uA) = lamMin A ^ 2 := by
    rw [heA1]; unfold radiusSq at *; nlinarith only [huA]
  have hradB : radiusSq (symApp B uB) = lamMin B ^ 2 := by
    rw [heB1]; unfold radiusSq at *; nlinarith only [huB]
  have hl1 : lamMin B ^ 2 ≤ lamMin A ^ 2 := by
    rw [← hradA, hsq_eq uA huA]; exact (hspec hB huA).1
  have hl2 : lamMin A ^ 2 ≤ lamMin B ^ 2 := by
    rw [← hradB, ← hsq_eq uB huB]; exact (hspec hA huB).1
  have hmin_eq : lamMin A = lamMin B := by
    nlinarith only [hl1, hl2, (isSPD_iff_lamMin_pos A).mp hA, (isSPD_iff_lamMin_pos B).mp hB]
  have hBuA : symApp B uA = (lamMin A * uA.1, lamMin A * uA.2) := by
    rw [hmin_eq]
    apply (hspec hB huA).2
    rw [← hsq_eq uA huA, hradA, hmin_eq]
  have hqB : symQuad B uA = lamMin B := by
    have : symQuad B uA = ptDot uA (symApp B uA) := by unfold symQuad ptDot symApp; ring
    have hu1 : uA.1 ^ 2 + uA.2 ^ 2 = 1 := huA
    rw [this, hBuA, hmin_eq]; unfold ptDot; dsimp only; linear_combination lamMin B * hu1
  have hBvA := (eigen_of_quad_eq_lamMin B huA hqB).2
  have hvA : radiusSq (-uA.2, uA.1) = 1 := by unfold radiusSq at *; dsimp only; linarith
  have hmax_sq : lamMax A ^ 2 = lamMax B ^ 2 := by
    have hu1 : uA.1 ^ 2 + uA.2 ^ 2 = 1 := huA
    have h1 := hsq_eq (-uA.2, uA.1) hvA
    rw [heA2, hBvA] at h1; unfold radiusSq at h1; dsimp only at h1
    linear_combination h1 + (lamMax B ^ 2 - lamMax A ^ 2) * hu1
  have hmax_eq : lamMax A = lamMax B := by
    have hMA : 0 < lamMax A := lt_of_lt_of_le hminA (lamMin_le_lamMax A)
    have hMB : 0 < lamMax B := lt_of_lt_of_le hminB (lamMin_le_lamMax B)
    exact (sq_eq_sq₀ hMA.le hMB.le).mp hmax_sq
  have hAB : A = B := by
    refine sym_eq_of_common_basis huA ?_ ?_
    · rw [heA1, hBuA]
    · rw [heA2, hBvA, hmax_eq]
  refine ⟨hAB, ?_⟩
  subst hAB
  let c : Point := symInvApp A qA
  have hcA : symApp A c = qA := symApp_symInvApp hA.2.ne' qA
  let w : Point := symInvApp A (1, 0)
  have hwA : symApp A w = (1, 0) := symApp_symInvApp hA.2.ne' (1, 0)
  have hlinp : symApp A (c.1 + w.1, c.2 + w.2) = (qA.1 + 1, qA.2) := by
    rw [show symApp A (c.1 + w.1, c.2 + w.2) =
      ((symApp A c).1 + (symApp A w).1, (symApp A c).2 + (symApp A w).2) from by
        unfold symApp; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring),
      hcA, hwA, add_zero]
  have hlinm : symApp A (c.1 - w.1, c.2 - w.2) = (qA.1 - 1, qA.2) := by
    rw [show symApp A (c.1 - w.1, c.2 - w.2) =
      ((symApp A c).1 - (symApp A w).1, (symApp A c).2 - (symApp A w).2) from by
        unfold symApp; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring),
      hcA, hwA, sub_zero]
  have hl : radiusSq (ptSub (symApp A (c.1 + w.1, c.2 + w.2)) qB) ≤ 1 := by
    apply hreg.subset
    change radiusSq (ptSub (symApp A (c.1 + w.1, c.2 + w.2)) qA) ≤ 1
    rw [hlinp]; unfold radiusSq ptSub; dsimp only; norm_num
  have hr : radiusSq (ptSub (symApp A (c.1 - w.1, c.2 - w.2)) qB) ≤ 1 := by
    apply hreg.subset
    change radiusSq (ptSub (symApp A (c.1 - w.1, c.2 - w.2)) qA) ≤ 1
    rw [hlinm]; unfold radiusSq ptSub; dsimp only; norm_num
  rw [hlinp] at hl; rw [hlinm] at hr
  have hpar : 2 * ((qA.1 - qB.1) ^ 2 + (qA.2 - qB.2) ^ 2) + 2 =
      radiusSq (ptSub (qA.1 + 1, qA.2) qB) + radiusSq (ptSub (qA.1 - 1, qA.2) qB) := by
    unfold radiusSq ptSub; dsimp only; ring
  have h0 : (qA.1 - qB.1) ^ 2 + (qA.2 - qB.2) ^ 2 ≤ 0 := by linarith
  have hx0 : qA.1 = qB.1 := by
    have : (qA.1 - qB.1) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (qA.2 - qB.2)]) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp this]
  have hy0 : qA.2 = qB.2 := by
    have : (qA.2 - qB.2) ^ 2 = 0 :=
      le_antisymm (by linarith [sq_nonneg (qA.1 - qB.1)]) (sq_nonneg _)
    linarith [sq_eq_zero_iff.mp this]
  exact Prod.ext hx0 hy0

private lemma center_and_axes_eq_of_region_eq {E F : Ellipse} (h : region F = region E) :
    F.center = E.center ∧ ({F.a, F.b} : Set ℝ) = {E.a, E.b} := by
  have hF := ellipseSym_spectrum F
  have hE := ellipseSym_spectrum E
  have hreg : {p | radiusSq (ptSub (symApp (ellipseSym F) p) (ellipseShift F)) ≤ 1} =
      {p | radiusSq (ptSub (symApp (ellipseSym E) p) (ellipseShift E)) ≤ 1} := by
    simpa only [region, radiusSq_coord_eq_sym] using h
  obtain ⟨hAB, hq⟩ := spd_param_eq_of_region_eq hF.2.2.1 hE.2.2.1 hreg
  have hc : F.center = E.center := by
    have h1 : symInvApp (ellipseSym E) (ellipseShift F) = F.center := by
      rw [← hAB]; exact symInvApp_symApp hF.2.2.1.2.ne' F.center
    have h2 : symInvApp (ellipseSym E) (ellipseShift E) = E.center :=
      symInvApp_symApp hE.2.2.1.2.ne' E.center
    rw [hq] at h1; exact h1.symm.trans h2
  have hmax : max F.a F.b = max E.a E.b := by
    have := congrArg lamMin hAB
    rw [hF.1, hE.1] at this
    exact inv_injective this
  have hmin : min F.a F.b = min E.a E.b := by
    have := congrArg lamMax hAB
    rw [hF.2.1, hE.2.1] at this
    exact inv_injective this
  have hpair : ∀ x y : ℝ, ({x, y} : Set ℝ) = {min x y, max x y} := by
    intro x y
    by_cases hxy : x ≤ y
    · rw [min_eq_left hxy, max_eq_right hxy]
    · rw [min_eq_right (le_of_not_ge hxy), max_eq_left (le_of_not_ge hxy), Set.pair_comm]
  exact ⟨hc, by rw [hpair F.a F.b, hpair E.a E.b, hmin, hmax]⟩

/-- Strict convexity of `(x, y) ↦ perimeter x⁻¹ y⁻¹` on `(0, ∞)²`. -/
private lemma invPerim_strict_convex {x1 y1 x2 y2 s : ℝ}
    (hx1 : 0 < x1) (hy1 : 0 < y1) (hx2 : 0 < x2) (hy2 : 0 < y2)
    (hs0 : 0 < s) (hs1 : s < 1) (hne : (x1, y1) ≠ (x2, y2)) :
    perimeter ((1 - s) * x1 + s * x2)⁻¹ ((1 - s) * y1 + s * y2)⁻¹ <
      (1 - s) * perimeter x1⁻¹ y1⁻¹ + s * perimeter x2⁻¹ y2⁻¹ := by
  have h1s : 0 < 1 - s := by linarith
  set xs := (1 - s) * x1 + s * x2
  set ys := (1 - s) * y1 + s * y2
  have hxs : 0 < xs := by positivity
  have hys : 0 < ys := by positivity
  have hinv_le : ∀ {u v : ℝ}, 0 < u → 0 < v →
      ((1 - s) * u + s * v)⁻¹ ≤ (1 - s) * u⁻¹ + s * v⁻¹ := by
    intro u v hu hv
    have huv : 0 < (1 - s) * u + s * v := by positivity
    rw [inv_le_iff_one_le_mul₀ huv]
    have hdiff : ((1 - s) * u + s * v) * ((1 - s) * u⁻¹ + s * v⁻¹) - 1 =
        s * (1 - s) * (u - v) ^ 2 / (u * v) := by
      have hu0 : u ≠ 0 := hu.ne'; have hv0 : v ≠ 0 := hv.ne'
      field_simp; ring
    have hnn : 0 ≤ s * (1 - s) * (u - v) ^ 2 / (u * v) := by positivity
    linarith
  have hinv_lt : ∀ {u v : ℝ}, 0 < u → 0 < v → u ≠ v →
      ((1 - s) * u + s * v)⁻¹ < (1 - s) * u⁻¹ + s * v⁻¹ := by
    intro u v hu hv huv_ne
    have huv : 0 < (1 - s) * u + s * v := by positivity
    rw [inv_lt_iff_one_lt_mul₀ huv]
    have hdiff : ((1 - s) * u + s * v) * ((1 - s) * u⁻¹ + s * v⁻¹) - 1 =
        s * (1 - s) * (u - v) ^ 2 / (u * v) := by
      have hu0 : u ≠ 0 := hu.ne'; have hv0 : v ≠ 0 := hv.ne'
      field_simp; ring
    have hpos : 0 < s * (1 - s) * (u - v) ^ 2 / (u * v) :=
      div_pos (mul_pos (mul_pos hs0 h1s) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv_ne)))
        (mul_pos hu hv)
    linarith
  have hmink : ∀ a1 b1 a2 b2 : ℝ,
      Real.sqrt ((a1 + a2) ^ 2 + (b1 + b2) ^ 2) ≤
        Real.sqrt (a1 ^ 2 + b1 ^ 2) + Real.sqrt (a2 ^ 2 + b2 ^ 2) := by
    intro a1 b1 a2 b2
    rw [← Real.sqrt_sq (by positivity :
      0 ≤ Real.sqrt (a1 ^ 2 + b1 ^ 2) + Real.sqrt (a2 ^ 2 + b2 ^ 2))]
    apply Real.sqrt_le_sqrt
    have hcs : a1 * a2 + b1 * b2 ≤
        Real.sqrt (a1 ^ 2 + b1 ^ 2) * Real.sqrt (a2 ^ 2 + b2 ^ 2) := by
      by_cases h : a1 * a2 + b1 * b2 ≤ 0
      · exact le_trans h (by positivity)
      · rw [← Real.sqrt_sq (le_of_not_ge h), ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg (a1 * b2 - a2 * b1)])
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ a1 ^ 2 + b1 ^ 2),
      Real.sq_sqrt (by positivity : 0 ≤ a2 ^ 2 + b2 ^ 2)]
  let g : ℝ → ℝ := fun t =>
    (1 - s) * speed x1⁻¹ y1⁻¹ t + s * speed x2⁻¹ y2⁻¹ t - speed xs⁻¹ ys⁻¹ t
  have hcg : Continuous g :=
    (((continuous_speed _ _).const_mul (1 - s)).add
      ((continuous_speed _ _).const_mul s)).sub (continuous_speed _ _)
  have hpt : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 ≤ g t := by
    intro t ht
    have hc : 0 ≤ Real.cos t :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsn : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
    have hxle := hinv_le hx1 hx2
    have hyle := hinv_le hy1 hy2
    have h1 : speed xs⁻¹ ys⁻¹ t ≤
        Real.sqrt ((((1 - s) * x1⁻¹ + s * x2⁻¹) * Real.cos t) ^ 2 +
          (((1 - s) * y1⁻¹ + s * y2⁻¹) * Real.sin t) ^ 2) :=
      Real.sqrt_le_sqrt (add_le_add
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hxle hc) 2)
        (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hyle hsn) 2))
    have h2 := hmink ((1 - s) * (x1⁻¹ * Real.cos t)) ((1 - s) * (y1⁻¹ * Real.sin t))
      (s * (x2⁻¹ * Real.cos t)) (s * (y2⁻¹ * Real.sin t))
    have hr1 : Real.sqrt (((1 - s) * (x1⁻¹ * Real.cos t)) ^ 2 +
        ((1 - s) * (y1⁻¹ * Real.sin t)) ^ 2) = (1 - s) * speed x1⁻¹ y1⁻¹ t := by
      have : ((1 - s) * (x1⁻¹ * Real.cos t)) ^ 2 + ((1 - s) * (y1⁻¹ * Real.sin t)) ^ 2 =
          (1 - s) ^ 2 * ((x1⁻¹ * Real.cos t) ^ 2 + (y1⁻¹ * Real.sin t) ^ 2) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1s.le]; rfl
    have hr2 : Real.sqrt ((s * (x2⁻¹ * Real.cos t)) ^ 2 +
        (s * (y2⁻¹ * Real.sin t)) ^ 2) = s * speed x2⁻¹ y2⁻¹ t := by
      have : (s * (x2⁻¹ * Real.cos t)) ^ 2 + (s * (y2⁻¹ * Real.sin t)) ^ 2 =
          s ^ 2 * ((x2⁻¹ * Real.cos t) ^ 2 + (y2⁻¹ * Real.sin t) ^ 2) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs0.le]; rfl
    have hl : (((1 - s) * x1⁻¹ + s * x2⁻¹) * Real.cos t) ^ 2 +
        (((1 - s) * y1⁻¹ + s * y2⁻¹) * Real.sin t) ^ 2 =
        ((1 - s) * (x1⁻¹ * Real.cos t) + s * (x2⁻¹ * Real.cos t)) ^ 2 +
        ((1 - s) * (y1⁻¹ * Real.sin t) + s * (y2⁻¹ * Real.sin t)) ^ 2 := by ring
    rw [hl] at h1; rw [hr1, hr2] at h2
    simp only [g]; linarith
  have hpos_q : 0 < g (Real.pi / 4) := by
    let t0 : ℝ := Real.pi / 4
    have hc : 0 < Real.cos t0 := by simp [t0, Real.cos_pi_div_four]
    have hsn : 0 < Real.sin t0 := by simp [t0, Real.sin_pi_div_four]
    have hxle := hinv_le hx1 hx2
    have hyle := hinv_le hy1 hy2
    have hstrict : (xs⁻¹ * Real.cos t0) ^ 2 + (ys⁻¹ * Real.sin t0) ^ 2 <
        (((1 - s) * x1⁻¹ + s * x2⁻¹) * Real.cos t0) ^ 2 +
        (((1 - s) * y1⁻¹ + s * y2⁻¹) * Real.sin t0) ^ 2 := by
      by_cases hx_eq : x1 = x2
      · have hy_ne : y1 ≠ y2 := fun hy_eq => hne (Prod.ext hx_eq hy_eq)
        have hylt := hinv_lt hy1 hy2 hy_ne
        exact add_lt_add_of_le_of_lt
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hxle hc.le) 2)
          (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hylt hsn) (by positivity) two_ne_zero)
      · have hxlt := hinv_lt hx1 hx2 hx_eq
        exact add_lt_add_of_lt_of_le
          (pow_lt_pow_left₀ (mul_lt_mul_of_pos_right hxlt hc) (by positivity) two_ne_zero)
          (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hyle hsn.le) 2)
    have h1 : speed xs⁻¹ ys⁻¹ t0 <
        Real.sqrt ((((1 - s) * x1⁻¹ + s * x2⁻¹) * Real.cos t0) ^ 2 +
          (((1 - s) * y1⁻¹ + s * y2⁻¹) * Real.sin t0) ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hstrict
    have h2 := hmink ((1 - s) * (x1⁻¹ * Real.cos t0)) ((1 - s) * (y1⁻¹ * Real.sin t0))
      (s * (x2⁻¹ * Real.cos t0)) (s * (y2⁻¹ * Real.sin t0))
    have hr1 : Real.sqrt (((1 - s) * (x1⁻¹ * Real.cos t0)) ^ 2 +
        ((1 - s) * (y1⁻¹ * Real.sin t0)) ^ 2) = (1 - s) * speed x1⁻¹ y1⁻¹ t0 := by
      have : ((1 - s) * (x1⁻¹ * Real.cos t0)) ^ 2 + ((1 - s) * (y1⁻¹ * Real.sin t0)) ^ 2 =
          (1 - s) ^ 2 * ((x1⁻¹ * Real.cos t0) ^ 2 + (y1⁻¹ * Real.sin t0) ^ 2) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1s.le]; rfl
    have hr2 : Real.sqrt ((s * (x2⁻¹ * Real.cos t0)) ^ 2 +
        (s * (y2⁻¹ * Real.sin t0)) ^ 2) = s * speed x2⁻¹ y2⁻¹ t0 := by
      have : (s * (x2⁻¹ * Real.cos t0)) ^ 2 + (s * (y2⁻¹ * Real.sin t0)) ^ 2 =
          s ^ 2 * ((x2⁻¹ * Real.cos t0) ^ 2 + (y2⁻¹ * Real.sin t0) ^ 2) := by ring
      rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs0.le]; rfl
    have hl : (((1 - s) * x1⁻¹ + s * x2⁻¹) * Real.cos t0) ^ 2 +
        (((1 - s) * y1⁻¹ + s * y2⁻¹) * Real.sin t0) ^ 2 =
        ((1 - s) * (x1⁻¹ * Real.cos t0) + s * (x2⁻¹ * Real.cos t0)) ^ 2 +
        ((1 - s) * (y1⁻¹ * Real.sin t0) + s * (y2⁻¹ * Real.sin t0)) ^ 2 := by ring
    rw [hl] at h1; rw [hr1, hr2] at h2
    simp only [g, t0] at *; linarith
  have hint : 0 < ∫ t in (0 : ℝ)..(Real.pi / 2), g t :=
    integral_pos_of_continuousOn (half_pos Real.pi_pos) hcg.continuousOn hpt
      (t₀ := Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩ hpos_q
  have hi1 := ((continuous_speed x1⁻¹ y1⁻¹).const_mul (1 - s)).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (Real.pi / 2)
  have hi2 := ((continuous_speed x2⁻¹ y2⁻¹).const_mul s).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (Real.pi / 2)
  have hi3 := (continuous_speed xs⁻¹ ys⁻¹).intervalIntegrable
    (μ := MeasureTheory.volume) 0 (Real.pi / 2)
  simp only [g] at hint
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint
  rw [perimeter_eq_four_integral, perimeter_eq_four_integral, perimeter_eq_four_integral]
  linarith

private lemma invPerim_convex {x1 y1 x2 y2 s : ℝ}
    (hx1 : 0 < x1) (hy1 : 0 < y1) (hx2 : 0 < x2) (hy2 : 0 < y2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    perimeter ((1 - s) * x1 + s * x2)⁻¹ ((1 - s) * y1 + s * y2)⁻¹ ≤
      (1 - s) * perimeter x1⁻¹ y1⁻¹ + s * perimeter x2⁻¹ y2⁻¹ := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · simp
  · rcases eq_or_lt_of_le hs1 with rfl | hs1'
    · simp
    · by_cases h : (x1, y1) = (x2, y2)
      · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        have h1 : (1 - s) * x1 + s * x1 = x1 := by ring
        have h2 : (1 - s) * y1 + s * y1 = y1 := by ring
        rw [h1, h2]; linarith
      · exact (invPerim_strict_convex hx1 hy1 hx2 hy2 hs0' hs1' h).le

/-- Strict convexity of the operator perimeter `opPerim` on `SPD₂` (via `2 × 2` eigenvalue
supermajorization and strict convexity of `(x, y) ↦ perimeter x⁻¹ y⁻¹`). -/
private lemma opPerim_strict_convex {A B : Sym2} (hA : IsSPD A) (hB : IsSPD B)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hne : A ≠ B) :
    opPerim (symAdd (symSmul (1 - s) A) (symSmul s B)) <
      (1 - s) * opPerim A + s * opPerim B := by
  set C := symAdd (symSmul (1 - s) A) (symSmul s B)
  have hmA : 0 < lamMin A := (isSPD_iff_lamMin_pos A).mp hA
  have hMA : 0 < lamMax A := lt_of_lt_of_le hmA (lamMin_le_lamMax A)
  have hmB : 0 < lamMin B := (isSPD_iff_lamMin_pos B).mp hB
  have hMB : 0 < lamMax B := lt_of_lt_of_le hmB (lamMin_le_lamMax B)
  have h1s : 0 < 1 - s := by linarith
  set v1 := (1 - s) * lamMin A + s * lamMin B
  set v2 := (1 - s) * lamMax A + s * lamMax B
  set u1 := lamMin C
  set u2 := lamMax C
  have hv1 : 0 < v1 := by positivity
  have hv2 : 0 < v2 := by positivity
  have hv1u1 : v1 ≤ u1 := lamMin_concave A B hs0.le hs1.le
  have hu1u2 : u1 ≤ u2 := lamMin_le_lamMax C
  have hsum : u1 + u2 = v1 + v2 := by
    calc u1 + u2 = symTr C := lamMin_add_lamMax C
      _ = (1 - s) * symTr A + s * symTr B := by
          simp only [C]; unfold symTr symAdd symSmul; ring
      _ = (1 - s) * (lamMin A + lamMax A) + s * (lamMin B + lamMax B) := by
          rw [lamMin_add_lamMax, lamMin_add_lamMax]
      _ = v1 + v2 := by simp only [v1, v2]; ring
  have hmaj : perimeter u1⁻¹ u2⁻¹ ≤ perimeter v1⁻¹ v2⁻¹ ∧
      (v1 < u1 → perimeter u1⁻¹ u2⁻¹ < perimeter v1⁻¹ v2⁻¹) := by
    by_cases hlt : v1 < u1
    · have hv12 : v1 < v2 := by linarith
      have hv0 : v2 - v1 ≠ 0 := (sub_pos.mpr hv12).ne'
      let α : ℝ := (u1 - v1) / (v2 - v1)
      have hα0 : 0 < α := div_pos (by linarith) (by linarith)
      have hα1 : α < 1 := by rw [div_lt_one (by linarith)]; linarith
      have hu1_eq : (1 - α) * v1 + α * v2 = u1 := by
        simp only [α]; field_simp; ring
      have hu2_eq : (1 - α) * v2 + α * v1 = u2 := by
        have hu2s : u2 = v1 + v2 - u1 := by linarith
        rw [hu2s]; simp only [α]; field_simp; ring
      have hsc := invPerim_strict_convex hv1 hv2 hv2 hv1 hα0 hα1
        (fun h => hv12.ne (Prod.mk.inj h).1)
      rw [hu1_eq, hu2_eq, perimeter_comm v2⁻¹ v1⁻¹] at hsc
      have hstrict : perimeter u1⁻¹ u2⁻¹ < perimeter v1⁻¹ v2⁻¹ := by linarith
      exact ⟨hstrict.le, fun _ => hstrict⟩
    · have heq1 : u1 = v1 := le_antisymm (le_of_not_gt hlt) hv1u1
      have heq2 : u2 = v2 := by linarith
      exact ⟨by rw [heq1, heq2], fun h => absurd h hlt⟩
  have hconv : perimeter v1⁻¹ v2⁻¹ ≤ (1 - s) * opPerim A + s * opPerim B :=
    invPerim_convex hmA hMA hmB hMB hs0.le hs1.le
  unfold opPerim
  by_cases hsp : (lamMin A, lamMax A) = (lamMin B, lamMax B)
  · rcases Prod.mk.inj hsp with ⟨h1, h2⟩
    have hlt : v1 < u1 := lt_of_le_of_ne hv1u1 (fun heq =>
      hne (sym_eq_of_lamMin_affine hs0 hs1 h1 h2 heq.symm))
    exact lt_of_lt_of_le (hmaj.2 hlt) hconv
  · exact lt_of_le_of_lt hmaj.1 (invPerim_strict_convex hmA hMA hmB hMB hs0 hs1 hsp)

private lemma opPerim_convex {A B : Sym2} (hA : IsSPD A) (hB : IsSPD B)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    opPerim (symAdd (symSmul (1 - s) A) (symSmul s B)) ≤
      (1 - s) * opPerim A + s * opPerim B := by
  rcases eq_or_lt_of_le hs0 with rfl | hs0'
  · have h0 : symAdd (symSmul (1 - 0) A) (symSmul 0 B) = A := by
      unfold symAdd symSmul; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [h0]; simp
  · rcases eq_or_lt_of_le hs1 with rfl | hs1'
    · have h1 : symAdd (symSmul (1 - 1) A) (symSmul 1 B) = B := by
        unfold symAdd symSmul; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
      rw [h1]; simp
    · by_cases h : A = B
      · subst h
        have : symAdd (symSmul (1 - s) A) (symSmul s A) = A := by
          unfold symAdd symSmul; refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))
        rw [this]; linarith
      · exact (opPerim_strict_convex hA hB hs0' hs1' h).le

/-- Integral representation of `opPerim A` over `[0, 2 π]` for every `A ∈ SPD₂`. -/
private lemma opPerim_eq_two_pi_integral {A : Sym2} (hA : IsSPD A) :
    opPerim A = ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt (radiusSq (symInvApp A (Real.cos t, Real.sin t))) := by
  obtain ⟨E, hEA, _, hper, _⟩ := exists_ellipse_of_isSPD hA (0, 0)
  rw [← hper, perimeter_eq_two_pi_integral]
  let f : ℝ → ℝ := fun t => Real.sqrt (radiusSq (symInvApp A (Real.cos t, Real.sin t)))
  have hcf : Continuous f := by
    unfold f radiusSq symInvApp; fun_prop
  have hper_f : ∀ t : ℝ, f (t + 2 * Real.pi) = f t := by
    intro t; simp only [f, Real.cos_add_two_pi, Real.sin_add_two_pi]
  rw [← integral_periodic_two_pi hcf hper_f E.angle]
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  have hrot : unrotPt E.angle (Real.cos t, Real.sin t) =
      (Real.cos (t + E.angle), Real.sin (t + E.angle)) := by
    unfold unrotPt
    rw [Real.cos_add, Real.sin_add]
    ext <;> (dsimp only; ring)
  have hinv : symInvApp A (Real.cos (t + E.angle), Real.sin (t + E.angle)) =
      unrotPt E.angle (E.a * Real.cos t, E.b * Real.sin t) := by
    have happ : symApp A (unrotPt E.angle (E.a * Real.cos t, E.b * Real.sin t)) =
        (Real.cos (t + E.angle), Real.sin (t + E.angle)) := by
      rw [← hEA]; unfold ellipseSym
      have hr := rotPt_symApp_unrotSym E.angle (1 / E.a) 0 (1 / E.b)
        (unrotPt E.angle (E.a * Real.cos t, E.b * Real.sin t))
      rw [rotPt_unrotPt] at hr
      have ha0 : E.a ≠ 0 := E.a_pos.ne'
      have hb0 : E.b ≠ 0 := E.b_pos.ne'
      have hsimp : (1 / E.a * (E.a * Real.cos t) + 0 * (E.b * Real.sin t),
          0 * (E.a * Real.cos t) + 1 / E.b * (E.b * Real.sin t)) =
          (Real.cos t, Real.sin t) :=
        Prod.ext (by dsimp only; field_simp; ring) (by dsimp only; field_simp; ring)
      rw [hsimp] at hr
      have := congrArg (unrotPt E.angle) hr
      rw [unrotPt_rotPt, hrot] at this
      exact this
    have := congrArg (symInvApp A) happ
    rw [symInvApp_symApp hA.2.ne'] at this
    exact this.symm
  simp only [f]; rw [hinv, radiusSq_unrotPt]; rfl

/-- Uniform quadratic Taylor remainder for `s ↦ √(u + s a1 + s² a2) / (1 + s c1 + s² c2)`. -/
private lemma sqrt_div_quad_approx {u a1 a2 c1 c2 m Mmax M1 M2 B1 B2 s : ℝ}
    (hm : 0 < m) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2)
    (hsu_ge : m ≤ Real.sqrt u) (hsu_le : Real.sqrt u ≤ Mmax)
    (ha1 : |a1| ≤ M1) (ha2_nn : 0 ≤ a2) (ha2 : a2 ≤ M2)
    (hc1 : |c1| ≤ B1) (hc2 : |c2| ≤ B2)
    (hs_half : |s| ≤ 1 / 2)
    (hsb : |s| * (4 * (B1 + B2 + 1)) ≤ 1)
    (hsm : |s| * (4 * (M1 + M2 + 1)) ≤ m ^ 2) :
    |Real.sqrt (u + s * a1 + s ^ 2 * a2) / (1 + s * c1 + s ^ 2 * c2) - Real.sqrt u -
      s * (a1 / (2 * Real.sqrt u) - c1 * Real.sqrt u)| ≤
      ((M1 + M2) ^ 2 / (2 * m ^ 3) + M2 / (2 * m) +
        2 * (B1 ^ 2 + B2) * Mmax + 2 * (B1 + B2) * ((M1 + M2) / m)) * s ^ 2 := by
  have hs_nn : 0 ≤ |s| := abs_nonneg s
  have hsu_pos : 0 < Real.sqrt u := lt_of_lt_of_le hm hsu_ge
  have hu_pos : 0 < u := Real.sqrt_pos.mp hsu_pos
  have hMmax_nn : 0 ≤ Mmax := le_trans hsu_pos.le hsu_le
  set v : ℝ := u + s * a1 + s ^ 2 * a2
  set ds : ℝ := 1 + s * c1 + s ^ 2 * c2
  have hvu_bd : |v - u| ≤ (M1 + M2) * |s| := by
    have hvu : v - u = s * a1 + s ^ 2 * a2 := by ring
    rw [hvu]
    have h1 : |s * a1| ≤ |s| * M1 := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha1 hs_nn
    have h2 : |s ^ 2 * a2| ≤ |s| * M2 := by
      rw [abs_mul, abs_pow, abs_of_nonneg ha2_nn]
      exact mul_le_mul (by nlinarith only [hs_nn, hs_half]) ha2 ha2_nn hs_nn
    linarith [abs_add_le (s * a1) (s ^ 2 * a2)]
  have hv_pos : 0 < v := by
    have hum : m ^ 2 ≤ u := by
      have := pow_le_pow_left₀ hm.le hsu_ge 2; rwa [Real.sq_sqrt hu_pos.le] at this
    have h4 : 4 * ((M1 + M2) * |s|) ≤ m ^ 2 := by nlinarith only [hsm, hs_nn]
    linarith [(abs_le.mp hvu_bd).1, sq_pos_of_pos hm]
  have hsc1 : |s * c1| ≤ 1 / 4 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hc1 hs_nn
    nlinarith only [this, hsb, hs_nn, hB2]
  have hsc2 : |s ^ 2 * c2| ≤ 1 / 8 := by
    rw [abs_mul, abs_pow]
    have : |s| ^ 2 * |c2| ≤ (|s| / 2) * B2 :=
      mul_le_mul (by nlinarith only [hs_nn, hs_half]) hc2 (abs_nonneg c2) (by linarith)
    nlinarith only [this, hsb, hs_nn, hB1]
  have hds_ge : 5 / 8 ≤ ds := by
    change 5 / 8 ≤ 1 + s * c1 + s ^ 2 * c2
    linarith [(abs_le.mp hsc1).1, (abs_le.mp hsc2).1]
  have hds_pos : 0 < ds := by linarith
  set q1 : ℝ := a1 / (2 * Real.sqrt u)
  set r1 : ℝ := Real.sqrt v - Real.sqrt u - s * q1
  set r2 : ℝ := 1 / ds - (1 - s * c1)
  have hr1 : |r1| ≤ ((M1 + M2) ^ 2 / (2 * m ^ 3) + M2 / (2 * m)) * s ^ 2 := by
    have hsp : r1 = (Real.sqrt v - Real.sqrt u - (v - u) / (2 * Real.sqrt u)) +
        s ^ 2 * a2 / (2 * Real.sqrt u) := by
      have h0 : 2 * Real.sqrt u ≠ 0 := (mul_pos two_pos hsu_pos).ne'
      simp only [r1, q1, v]; field_simp; ring
    rw [hsp]
    have hb1 : |Real.sqrt v - Real.sqrt u - (v - u) / (2 * Real.sqrt u)| ≤
        ((M1 + M2) ^ 2 / (2 * m ^ 3)) * s ^ 2 := by
      refine le_trans (sqrt_linear_approx hu_pos hv_pos) ?_
      have hnum : (v - u) ^ 2 ≤ (M1 + M2) ^ 2 * s ^ 2 := by
        rw [← sq_abs (v - u), ← sq_abs s]
        have hp := pow_le_pow_left₀ (abs_nonneg _) hvu_bd 2
        linarith [show ((M1 + M2) * |s|) ^ 2 = (M1 + M2) ^ 2 * |s| ^ 2 by ring]
      have hden : 2 * m ^ 3 ≤ 2 * Real.sqrt u * (Real.sqrt v + Real.sqrt u) ^ 2 := by
        have hsq : m ^ 2 ≤ (Real.sqrt v + Real.sqrt u) ^ 2 :=
          pow_le_pow_left₀ hm.le (by linarith [Real.sqrt_nonneg v]) 2
        calc 2 * m ^ 3 = (2 * m) * m ^ 2 := by ring
          _ ≤ (2 * Real.sqrt u) * (Real.sqrt v + Real.sqrt u) ^ 2 :=
            mul_le_mul (by linarith) hsq (sq_nonneg m) (by positivity)
      calc (v - u) ^ 2 / (2 * Real.sqrt u * (Real.sqrt v + Real.sqrt u) ^ 2)
          ≤ ((M1 + M2) ^ 2 * s ^ 2) / (2 * m ^ 3) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = ((M1 + M2) ^ 2 / (2 * m ^ 3)) * s ^ 2 := by ring
    have hb2 : |s ^ 2 * a2 / (2 * Real.sqrt u)| ≤ (M2 / (2 * m)) * s ^ 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_nonneg ha2_nn,
        abs_of_pos (mul_pos two_pos hsu_pos)]
      calc s ^ 2 * a2 / (2 * Real.sqrt u)
          ≤ (s ^ 2 * M2) / (2 * m) :=
            div_le_div₀ (mul_nonneg (sq_nonneg s) hM2)
              (mul_le_mul_of_nonneg_left ha2 (sq_nonneg s)) (by positivity) (by linarith)
        _ = (M2 / (2 * m)) * s ^ 2 := by ring
    exact le_trans (abs_add_le _ _) (by linarith)
  have hr2 : |r2| ≤ 2 * (B1 ^ 2 + B2) * s ^ 2 := by
    have hid : r2 = s ^ 2 * (c1 ^ 2 - c2 * (1 - s * c1)) / ds := by
      have hd0 := hds_pos.ne'
      have hdeq : ds = 1 + s * c1 + s ^ 2 * c2 := rfl
      simp only [r2]; field_simp; rw [hdeq]; ring
    have hnum : |c1 ^ 2 - c2 * (1 - s * c1)| ≤ (5 / 4) * (B1 ^ 2 + B2) := by
      have p1 : |c1 ^ 2| ≤ B1 ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hc1 2
      have p2 : |1 - s * c1| ≤ 5 / 4 :=
        abs_le.mpr ⟨by linarith [(abs_le.mp hsc1).2], by linarith [(abs_le.mp hsc1).1]⟩
      have p3 : |c2 * (1 - s * c1)| ≤ B2 * (5 / 4) := by
        rw [abs_mul]; exact mul_le_mul hc2 p2 (abs_nonneg _) hB2
      have hsub := abs_sub (c1 ^ 2) (c2 * (1 - s * c1))
      linarith only [p1, p3, hsub, sq_nonneg B1]
    rw [hid, abs_div, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos hds_pos]
    have hnum_nn : 0 ≤ s ^ 2 * ((5 / 4) * (B1 ^ 2 + B2)) :=
      mul_nonneg (sq_nonneg s) (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg B1) hB2))
    calc s ^ 2 * |c1 ^ 2 - c2 * (1 - s * c1)| / ds
        ≤ (s ^ 2 * ((5 / 4) * (B1 ^ 2 + B2))) / (5 / 8) :=
          div_le_div₀ hnum_nn (mul_le_mul_of_nonneg_left hnum (sq_nonneg s)) (by norm_num) hds_ge
      _ = 2 * (B1 ^ 2 + B2) * s ^ 2 := by ring
  have hsv : |Real.sqrt v - Real.sqrt u| ≤ ((M1 + M2) / m) * |s| := by
    have hsum_pos : 0 < Real.sqrt v + Real.sqrt u :=
      add_pos_of_nonneg_of_pos (Real.sqrt_nonneg v) hsu_pos
    have hid : Real.sqrt v - Real.sqrt u = (v - u) / (Real.sqrt v + Real.sqrt u) := by
      rw [eq_div_iff hsum_pos.ne']
      linear_combination Real.sq_sqrt hv_pos.le - Real.sq_sqrt hu_pos.le
    rw [hid, abs_div, abs_of_pos hsum_pos]
    calc |v - u| / (Real.sqrt v + Real.sqrt u)
        ≤ ((M1 + M2) * |s|) / m :=
          div_le_div₀ (mul_nonneg (add_nonneg hM1 hM2) hs_nn) hvu_bd hm
            (le_trans hsu_ge (le_add_of_nonneg_left (Real.sqrt_nonneg v)))
      _ = ((M1 + M2) / m) * |s| := mul_div_right_comm _ _ _
  have hdd : |1 / ds - 1| ≤ 2 * (B1 + B2) * |s| := by
    have hid : 1 / ds - 1 = -(s * (c1 + s * c2)) / ds := by
      rw [div_sub_one hds_pos.ne']
      change (1 - (1 + s * c1 + s ^ 2 * c2)) / ds = _
      congr 1; ring
    have hcb : |c1 + s * c2| ≤ B1 + B2 := by
      have : |s * c2| ≤ B2 := by
        rw [abs_mul]
        exact le_trans (mul_le_mul (by linarith only [hs_half] : |s| ≤ 1) hc2
          (abs_nonneg _) zero_le_one) (one_mul B2).le
      linarith only [this, hc1, abs_add_le c1 (s * c2)]
    rw [hid, abs_div, abs_neg, abs_mul, abs_of_pos hds_pos]
    calc |s| * |c1 + s * c2| / ds
        ≤ (|s| * (B1 + B2)) / (1 / 2) :=
          div_le_div₀ (mul_nonneg hs_nn (add_nonneg hB1 hB2))
            (mul_le_mul_of_nonneg_left hcb hs_nn) (by norm_num) (by linarith only [hds_ge])
      _ = 2 * (B1 + B2) * |s| := by ring
  have hprod : |(Real.sqrt v - Real.sqrt u) * (1 / ds - 1)| ≤
      2 * (B1 + B2) * ((M1 + M2) / m) * s ^ 2 := by
    rw [abs_mul]
    have h2nn : 0 ≤ ((M1 + M2) / m) * |s| :=
      mul_nonneg (div_nonneg (add_nonneg hM1 hM2) hm.le) hs_nn
    calc |Real.sqrt v - Real.sqrt u| * |1 / ds - 1|
        ≤ (((M1 + M2) / m) * |s|) * (2 * (B1 + B2) * |s|) :=
          mul_le_mul hsv hdd (abs_nonneg _) h2nn
      _ = 2 * (B1 + B2) * ((M1 + M2) / m) * |s| ^ 2 := by ring
      _ = 2 * (B1 + B2) * ((M1 + M2) / m) * s ^ 2 := by rw [sq_abs]
  have hr2u : |r2 * Real.sqrt u| ≤ 2 * (B1 ^ 2 + B2) * Mmax * s ^ 2 := by
    rw [abs_mul, abs_of_pos hsu_pos]
    have hcoeff : 0 ≤ 2 * (B1 ^ 2 + B2) * s ^ 2 :=
      mul_nonneg (mul_nonneg zero_le_two (add_nonneg (sq_nonneg B1) hB2)) (sq_nonneg s)
    calc |r2| * Real.sqrt u ≤ (2 * (B1 ^ 2 + B2) * s ^ 2) * Mmax :=
          mul_le_mul hr2 hsu_le hsu_pos.le hcoeff
      _ = 2 * (B1 ^ 2 + B2) * Mmax * s ^ 2 := mul_right_comm _ (s ^ 2) Mmax
  have hdec : Real.sqrt v / ds - Real.sqrt u - s * (q1 - c1 * Real.sqrt u) =
      r1 + r2 * Real.sqrt u + (Real.sqrt v - Real.sqrt u) * (1 / ds - 1) := by
    dsimp only [r1, r2]
    simp only [div_eq_mul_inv, one_mul]
    ring
  rw [hdec]
  have ha1 : |r1 + r2 * Real.sqrt u| ≤
      ((M1 + M2) ^ 2 / (2 * m ^ 3) + M2 / (2 * m) + 2 * (B1 ^ 2 + B2) * Mmax) * s ^ 2 := by
    refine le_trans (abs_add_le _ _) ?_
    calc |r1| + |r2 * Real.sqrt u|
        ≤ ((M1 + M2) ^ 2 / (2 * m ^ 3) + M2 / (2 * m)) * s ^ 2 +
            2 * (B1 ^ 2 + B2) * Mmax * s ^ 2 := add_le_add hr1 hr2u
      _ = _ := by ring
  refine le_trans (abs_add_le _ _) ?_
  calc |r1 + r2 * Real.sqrt u| + |(Real.sqrt v - Real.sqrt u) * (1 / ds - 1)|
      ≤ ((M1 + M2) ^ 2 / (2 * m ^ 3) + M2 / (2 * m) + 2 * (B1 ^ 2 + B2) * Mmax) * s ^ 2 +
          2 * (B1 + B2) * ((M1 + M2) / m) * s ^ 2 := add_le_add ha1 hprod
    _ = _ := by ring

private lemma inv_mul_lt_of_le_sq_mul {rem C0 u e : ℝ}
    (hu : 0 < u) (hC0 : 0 ≤ C0) (he : 0 < e)
    (hue : u < e / (C0 + 1)) (hrem : rem ≤ u ^ 2 * C0) :
    u⁻¹ * rem < e := by
  have hC1 : 0 < C0 + 1 := add_pos_of_nonneg_of_pos hC0 zero_lt_one
  have heq : u⁻¹ * (u ^ 2 * C0) = C0 * u := by
    rw [sq, mul_assoc, inv_mul_cancel_left₀ hu.ne', mul_comm]
  calc u⁻¹ * rem ≤ u⁻¹ * (u ^ 2 * C0) := mul_le_mul_of_nonneg_left hrem (inv_nonneg.mpr hu.le)
    _ = C0 * u := heq
    _ ≤ C0 * (e / (C0 + 1)) := mul_le_mul_of_nonneg_left hue.le hC0
    _ < (C0 + 1) * (e / (C0 + 1)) :=
      mul_lt_mul_of_pos_right (lt_add_one C0) (div_pos he hC1)
    _ = e := mul_div_cancel₀ e hC1.ne'

private lemma symAdd_symSmul_zero (A H : Sym2) : symAdd A (symSmul 0 H) = A := by
  unfold symAdd symSmul
  exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))

/-- Global `C¹` directional derivative of `opPerim` at any `E : Ellipse` (including `E.a = E.b`). -/
private lemma hasDerivAt_opPerim (E : Ellipse) (h11 h12 h22 : ℝ) :
    let A := ellipseSym E
    let H := unrotSym E.angle h11 h12 h22
    HasDerivAt (fun s : ℝ => opPerim (symAdd A (symSmul s H)))
      (-(h11 * E.a ^ 2 * axisSlope E.a E.b + h22 * E.b ^ 2 * axisSlope E.b E.a)) 0 := by
  intro A H
  have ha := E.a_pos
  have hb := E.b_pos
  have hab : 0 < E.a * E.b := mul_pos ha hb
  let m : ℝ := min E.a E.b
  have hm : 0 < m := lt_min ha hb
  let B1 : ℝ := |h11| * E.a + |h22| * E.b
  let B2 : ℝ := E.a * E.b * |h11 * h22 - h12 ^ 2|
  let d : ℝ → ℝ := fun s =>
    1 + s * (h11 * E.a + h22 * E.b) + s ^ 2 * (E.a * E.b * (h11 * h22 - h12 ^ 2))
  let f0 : ℝ → ℝ := fun t => (E.a * Real.cos t) ^ 2 + (E.b * Real.sin t) ^ 2
  let f1 : ℝ → ℝ := fun t =>
    2 * E.a * E.b * (h22 * E.a * Real.cos t ^ 2 + h11 * E.b * Real.sin t ^ 2 -
      h12 * (E.a + E.b) * Real.cos t * Real.sin t)
  let f2 : ℝ → ℝ := fun t =>
    (E.a * E.b) ^ 2 * ((h22 * Real.cos t - h12 * Real.sin t) ^ 2 +
      (-h12 * Real.cos t + h11 * Real.sin t) ^ 2)
  let g1 : ℝ → ℝ := fun t =>
    (-h11 * E.a ^ 3 * Real.cos t ^ 2 - h22 * E.b ^ 3 * Real.sin t ^ 2 -
      h12 * E.a * E.b * (E.a + E.b) * Real.cos t * Real.sin t) / speed E.a E.b t
  let M1 : ℝ := 2 * E.a * E.b * (|h22| * E.a + |h11| * E.b + |h12| * (E.a + E.b))
  let M2 : ℝ := (E.a * E.b) ^ 2 * ((|h22| + |h12|) ^ 2 + (|h12| + |h11|) ^ 2)
  let δ0 : ℝ := min (1 / 2)
    (min (1 / (4 * (B1 + B2 + 1))) (m ^ 2 / (4 * (M1 + M2 + 1))))
  have hδ0 : 0 < δ0 := by positivity
  have hf1_bd : ∀ t : ℝ, |f1 t| ≤ M1 := by
    intro t
    have hc2 : Real.cos t ^ 2 ≤ 1 := by
      linarith only [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.sin t)]
    have hs2 : Real.sin t ^ 2 ≤ 1 := by
      linarith only [Real.cos_sq_add_sin_sq t, sq_nonneg (Real.cos t)]
    have hcs : |Real.cos t * Real.sin t| ≤ 1 := by
      rw [abs_mul]
      exact le_trans (mul_le_mul (Real.abs_cos_le_one t) (Real.abs_sin_le_one t)
        (abs_nonneg _) zero_le_one) (mul_one 1).le
    simp only [f1, M1]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * E.a * E.b)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have ht1 : |h22 * E.a * Real.cos t ^ 2| ≤ |h22| * E.a := by
      rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_nonneg (sq_nonneg (Real.cos t))]
      exact le_trans (mul_le_mul_of_nonneg_left hc2 (by positivity)) (mul_one _).le
    have ht2 : |h11 * E.b * Real.sin t ^ 2| ≤ |h11| * E.b := by
      rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_nonneg (sq_nonneg (Real.sin t))]
      exact le_trans (mul_le_mul_of_nonneg_left hs2 (by positivity)) (mul_one _).le
    have ht3 : |h12 * (E.a + E.b) * Real.cos t * Real.sin t| ≤ |h12| * (E.a + E.b) := by
      have : h12 * (E.a + E.b) * Real.cos t * Real.sin t =
          (h12 * (E.a + E.b)) * (Real.cos t * Real.sin t) := by ring
      rw [this, abs_mul, abs_mul, abs_of_pos (add_pos ha hb)]
      exact le_trans (mul_le_mul_of_nonneg_left hcs (by positivity)) (mul_one _).le
    have hsub := abs_sub (h22 * E.a * Real.cos t ^ 2 + h11 * E.b * Real.sin t ^ 2)
      (h12 * (E.a + E.b) * Real.cos t * Real.sin t)
    have hadd := abs_add_le (h22 * E.a * Real.cos t ^ 2) (h11 * E.b * Real.sin t ^ 2)
    linarith
  have hf2_bd : ∀ t : ℝ, 0 ≤ f2 t ∧ f2 t ≤ M2 := by
    intro t
    refine ⟨by simp only [f2]; positivity, ?_⟩
    have hc : |Real.cos t| ≤ 1 := Real.abs_cos_le_one t
    have hs : |Real.sin t| ≤ 1 := Real.abs_sin_le_one t
    have h1 : |h22 * Real.cos t - h12 * Real.sin t| ≤ |h22| + |h12| := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul]
      have a1 : |h22| * |Real.cos t| ≤ |h22| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      have a2 : |h12| * |Real.sin t| ≤ |h12| * 1 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      linarith
    have h2 : |-h12 * Real.cos t + h11 * Real.sin t| ≤ |h12| + |h11| := by
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_mul, abs_neg]
      have a1 : |h12| * |Real.cos t| ≤ |h12| * 1 := mul_le_mul_of_nonneg_left hc (abs_nonneg _)
      have a2 : |h11| * |Real.sin t| ≤ |h11| * 1 := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      linarith
    have h1s : (h22 * Real.cos t - h12 * Real.sin t) ^ 2 ≤ (|h22| + |h12|) ^ 2 := by
      rw [← sq_abs (h22 * Real.cos t - h12 * Real.sin t)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2s : (-h12 * Real.cos t + h11 * Real.sin t) ^ 2 ≤ (|h12| + |h11|) ^ 2 := by
      rw [← sq_abs (-h12 * Real.cos t + h11 * Real.sin t)]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    simp only [f2, M2]
    exact mul_le_mul_of_nonneg_left (add_le_add h1s h2s) (by positivity)
  have hrep : ∀ s : ℝ, |s| < δ0 →
      opPerim (symAdd A (symSmul s H)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (f0 t + s * f1 t + s ^ 2 * f2 t) / d s := by
    intro s hs
    have hs1 : |s| ≤ 1 := le_trans hs.le (le_trans (min_le_left _ _) (by norm_num))
    have hsb : |s| < 1 / (4 * (B1 + B2 + 1)) :=
      lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _))
    have hd_half : 1 / 2 < d s := by
      have h1 : |s * (h11 * E.a + h22 * E.b)| ≤ |s| * B1 := by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
        refine le_trans (abs_add_le _ _) ?_
        simp only [B1, abs_mul, abs_of_pos ha, abs_of_pos hb]; rfl
      have h2 : |s ^ 2 * (E.a * E.b * (h11 * h22 - h12 ^ 2))| ≤ |s| * B2 := by
        rw [abs_mul, abs_pow, abs_mul, abs_of_pos hab]
        have hs2 : |s| ^ 2 ≤ |s| := by nlinarith only [hs1, abs_nonneg s]
        exact mul_le_mul_of_nonneg_right hs2 (by positivity)
      have h3 : |s| * (B1 + B2) < 1 / 4 := by
        have : |s| * (4 * (B1 + B2 + 1)) < 1 := (lt_div_iff₀ (by positivity)).mp hsb
        nlinarith only [this, abs_nonneg s, show 0 ≤ B1 by positivity, show 0 ≤ B2 by positivity]
      simp only [d]
      linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
    let As := symAdd A (symSmul s H)
    have hAs_eq : As = unrotSym E.angle (1 / E.a + s * h11) (s * h12) (1 / E.b + s * h22) := by
      simp only [As, A, H, ellipseSym]; unfold symAdd symSmul unrotSym
      refine Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
    have hdet_As : symDet As = d s / (E.a * E.b) := by
      rw [hAs_eq]
      have hc := Real.cos_sq_add_sin_sq E.angle
      have hc2 : (Real.cos E.angle ^ 2 + Real.sin E.angle ^ 2) ^ 2 = 1 := by rw [hc, one_pow]
      have hdet_u : ∀ x y z : ℝ, symDet (unrotSym E.angle x y z) = x * z - y ^ 2 := by
        intro x y z; unfold symDet unrotSym; dsimp only
        linear_combination (x * z - y ^ 2) * hc2
      rw [hdet_u]; simp only [d]
      have ha0 : E.a ≠ 0 := ha.ne'; have hb0 : E.b ≠ 0 := hb.ne'
      field_simp; ring
    have hAs_spd : IsSPD As := by
      refine ⟨?_, by rw [hdet_As]; exact div_pos (by linarith) hab⟩
      have hd1 : 0 < 1 / E.a + s * h11 := by
        have h1 : |s * h11| * E.a ≤ |s| * B1 := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simp only [B1]; linarith [mul_nonneg (abs_nonneg h22) hb.le]) (abs_nonneg s)
        have h2 : |s| * B1 < 1 / 4 := by
          have := (lt_div_iff₀ (by positivity)).mp hsb
          nlinarith only [this, abs_nonneg s, show 0 ≤ B1 by positivity, show 0 ≤ B2 by positivity]
        have hlt : |s * h11| < 1 / E.a := (lt_div_iff₀ ha).mpr (by linarith)
        linarith [(abs_lt.mp hlt).1]
      have hd2 : 0 < 1 / E.b + s * h22 := by
        have h1 : |s * h22| * E.b ≤ |s| * B1 := by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (by simp only [B1]; linarith [mul_nonneg (abs_nonneg h11) ha.le]) (abs_nonneg s)
        have h2 : |s| * B1 < 1 / 4 := by
          have := (lt_div_iff₀ (by positivity)).mp hsb
          nlinarith only [this, abs_nonneg s, show 0 ≤ B1 by positivity, show 0 ≤ B2 by positivity]
        have hlt : |s * h22| < 1 / E.b := (lt_div_iff₀ hb).mpr (by linarith)
        linarith [(abs_lt.mp hlt).1]
      rw [hAs_eq]
      have hdet_pos : 0 < (1 / E.a + s * h11) * (1 / E.b + s * h22) - (s * h12) ^ 2 := by
        have : d s / (E.a * E.b) =
            (1 / E.a + s * h11) * (1 / E.b + s * h22) - (s * h12) ^ 2 := by
          simp only [d]; have ha0 := ha.ne'; have hb0 := hb.ne'; field_simp; ring
        rw [← this]; exact div_pos (by linarith) hab
      unfold unrotSym; dsimp only
      set x := 1 / E.a + s * h11
      set y := s * h12
      set z := 1 / E.b + s * h22
      have hdisc : (2 * y) ^ 2 < 4 * x * z := by linarith only [hdet_pos]
      have hpos_cs : ∀ u v : ℝ, u ^ 2 + v ^ 2 = 1 →
          0 < u ^ 2 * x - 2 * u * v * y + v ^ 2 * z := by
        intro u v huv
        have hx0 : 0 < x := hd1
        have : x * (u ^ 2 * x - 2 * u * v * y + v ^ 2 * z) =
            (x * u - y * v) ^ 2 + (x * z - y ^ 2) * v ^ 2 := by ring
        by_cases hv0 : v = 0
        · subst hv0; have hu2 : u ^ 2 = 1 := by linarith
          rw [hu2]; simp [hx0]
        · have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv0
          have hrhs : 0 < (x * u - y * v) ^ 2 + (x * z - y ^ 2) * v ^ 2 :=
            add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet_pos hv2)
          nlinarith only [this, hrhs, hx0]
      have heq : Real.cos E.angle ^ 2 * x - 2 * Real.cos E.angle * Real.sin E.angle * y +
          Real.sin E.angle ^ 2 * z > 0 :=
        hpos_cs _ _ (Real.cos_sq_add_sin_sq E.angle)
      exact heq
    rw [opPerim_eq_two_pi_integral hAs_spd]
    let ϕ : ℝ → ℝ := fun t => Real.sqrt (radiusSq (symInvApp As (Real.cos t, Real.sin t)))
    have hcϕ : Continuous ϕ := by unfold ϕ radiusSq symInvApp; fun_prop
    have hpϕ : ∀ t : ℝ, ϕ (t + 2 * Real.pi) = ϕ t := by
      intro t; simp only [ϕ, Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [← integral_periodic_two_pi hcϕ hpϕ E.angle]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    let w : Point :=
      ((E.a * Real.cos t + s * E.a * E.b * (h22 * Real.cos t - h12 * Real.sin t)) / d s,
       (E.b * Real.sin t + s * E.a * E.b * (-h12 * Real.cos t + h11 * Real.sin t)) / d s)
    have hinv : symInvApp As (Real.cos (t + E.angle), Real.sin (t + E.angle)) =
        unrotPt E.angle w := by
      have happ : symApp As (unrotPt E.angle w) =
          (Real.cos (t + E.angle), Real.sin (t + E.angle)) := by
        have hr : rotPt E.angle (symApp As (unrotPt E.angle w)) = (Real.cos t, Real.sin t) := by
          rw [hAs_eq, rotPt_symApp_unrotSym, rotPt_unrotPt]
          have hd0 : d s ≠ 0 := by linarith
          have ha0 := ha.ne'; have hb0 := hb.ne'
          have hdeq : d s = 1 + s * (h11 * E.a + h22 * E.b) +
              s ^ 2 * (E.a * E.b * (h11 * h22 - h12 ^ 2)) := rfl
          dsimp only [w]
          refine Prod.ext ?_ ?_ <;>
            (dsimp only; rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd0, hdeq];
             field_simp; ring)
        have := congrArg (unrotPt E.angle) hr
        rw [unrotPt_rotPt] at this
        rw [this]; unfold unrotPt; rw [Real.cos_add, Real.sin_add]
        ext <;> (dsimp only; ring)
      have := congrArg (symInvApp As) happ
      rw [symInvApp_symApp hAs_spd.2.ne'] at this
      exact this.symm
    simp only [ϕ]
    rw [hinv, radiusSq_unrotPt]
    have hds_pos : 0 < d s := by linarith
    have hw_rad : radiusSq w = (f0 t + s * f1 t + s ^ 2 * f2 t) / d s ^ 2 := by
      unfold radiusSq; simp only [w, f0, f1, f2]
      rw [div_pow, div_pow, ← add_div]; congr 1; ring
    have hnum_nn : 0 ≤ f0 t + s * f1 t + s ^ 2 * f2 t := by
      have : 0 ≤ radiusSq w := by unfold radiusSq; positivity
      rw [hw_rad, div_nonneg_iff] at this
      rcases this with ⟨h, _⟩ | ⟨_, h⟩
      · exact h
      · exfalso; linarith [sq_pos_of_pos hds_pos]
    rw [hw_rad, Real.sqrt_div hnum_nn, Real.sqrt_sq hds_pos.le]
  have hint_g1 : (∫ t in (0 : ℝ)..(2 * Real.pi), g1 t) =
      -(h11 * E.a ^ 2 * axisSlope E.a E.b + h22 * E.b ^ 2 * axisSlope E.b E.a) := by
    let p1 : ℝ → ℝ := fun t => E.a * Real.cos t ^ 2 / speed E.a E.b t
    let p2 : ℝ → ℝ := fun t => E.b * Real.sin t ^ 2 / speed E.a E.b t
    let p3 : ℝ → ℝ := fun t => Real.cos t * Real.sin t / speed E.a E.b t
    have hcp1 : Continuous p1 :=
      Continuous.div (by fun_prop) (continuous_speed E.a E.b) (fun t => (speed_pos ha hb t).ne')
    have hcp2 : Continuous p2 :=
      Continuous.div (by fun_prop) (continuous_speed E.a E.b) (fun t => (speed_pos ha hb t).ne')
    have hcp3 : Continuous p3 :=
      Continuous.div (by fun_prop) (continuous_speed E.a E.b) (fun t => (speed_pos ha hb t).ne')
    have hi1 : (∫ t in (0 : ℝ)..(2 * Real.pi), p1 t) = axisSlope E.a E.b :=
      (axisSlope_eq_two_pi_integral ha hb).symm
    have hi2 : (∫ t in (0 : ℝ)..(2 * Real.pi), p2 t) = axisSlope E.b E.a := by
      have hper : ∀ t : ℝ, p2 (t + 2 * Real.pi) = p2 t := by
        intro t; simp only [p2, Real.sin_add_two_pi, speed, Real.cos_add_two_pi]
      rw [← integral_periodic_two_pi hcp2 hper (Real.pi / 2), axisSlope_eq_two_pi_integral hb ha]
      refine intervalIntegral.integral_congr (fun t _ => ?_)
      simp only [p2, Real.sin_add_pi_div_two, speed_add_pi_div_two]
    have hi3 : (∫ t in (0 : ℝ)..(2 * Real.pi), p3 t) = 0 := by
      have hs := intervalIntegral.integral_comp_sub_left p3 (2 * Real.pi)
        (a := 0) (b := 2 * Real.pi)
      simp only [sub_self, sub_zero] at hs
      have hodd : ∀ t : ℝ, p3 (2 * Real.pi - t) = -p3 t := by
        intro t
        have hc : Real.cos (2 * Real.pi - t) = Real.cos t := by
          rw [sub_eq_add_neg, add_comm, Real.cos_add_two_pi, Real.cos_neg]
        have hsn : Real.sin (2 * Real.pi - t) = -Real.sin t := by
          rw [sub_eq_add_neg, add_comm, Real.sin_add_two_pi, Real.sin_neg]
        have hsp : speed E.a E.b (2 * Real.pi - t) = speed E.a E.b t := by
          unfold speed; rw [hc, hsn]; ring_nf
        simp only [p3, hc, hsn, hsp]; ring
      have heq : (∫ t in (0 : ℝ)..(2 * Real.pi), p3 (2 * Real.pi - t)) =
          -(∫ t in (0 : ℝ)..(2 * Real.pi), p3 t) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr (fun t _ => hodd t)
      linarith
    have hg1_eq : ∀ t : ℝ, g1 t = (-h11 * E.a ^ 2) * p1 t + (-h22 * E.b ^ 2) * p2 t +
        (-h12 * E.a * E.b * (E.a + E.b)) * p3 t := by
      intro t; simp only [g1, p1, p2, p3]; ring
    simp_rw [hg1_eq]
    have j1 := (hcp1.const_mul (-h11 * E.a ^ 2)).intervalIntegrable
      (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    have j2 := (hcp2.const_mul (-h22 * E.b ^ 2)).intervalIntegrable
      (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    have j3 := (hcp3.const_mul (-h12 * E.a * E.b * (E.a + E.b))).intervalIntegrable
      (μ := MeasureTheory.volume) 0 (2 * Real.pi)
    rw [intervalIntegral.integral_add (j1.add j2) j3, intervalIntegral.integral_add j1 j2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hi1, hi2, hi3]
    ring
  let Mmax : ℝ := max E.a E.b
  let K : ℝ := (M1 + M2) ^ 2 / (2 * m ^ 3) + M2 / (2 * m) +
    2 * (B1 ^ 2 + B2) * Mmax + 2 * (B1 + B2) * ((M1 + M2) / m)
  have hK_nn : 0 ≤ K := by
    have : 0 ≤ Mmax := le_trans ha.le (le_max_left _ _)
    positivity
  rw [hasDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]
  intro ε hε
  let Ctot : ℝ := 2 * Real.pi * K
  refine ⟨min δ0 (ε / (Ctot + 1)), lt_min hδ0 (by positivity), ?_⟩
  intro s hs
  rw [Real.dist_eq, sub_zero] at hs
  have hsδ : |s| < δ0 := lt_of_lt_of_le hs (min_le_left _ _)
  have hsε : |s| < ε / (Ctot + 1) := lt_of_lt_of_le hs (min_le_right _ _)
  by_cases hs0 : s = 0
  · subst hs0; simp [hε]
  · have hs1 : |s| ≤ 1 := le_trans hsδ.le (le_trans (min_le_left _ _) (by norm_num))
    have hsb : |s| < 1 / (4 * (B1 + B2 + 1)) :=
      lt_of_lt_of_le hsδ (le_trans (min_le_right _ _) (min_le_left _ _))
    have hsm : |s| < m ^ 2 / (4 * (M1 + M2 + 1)) :=
      lt_of_lt_of_le hsδ (le_trans (min_le_right _ _) (min_le_right _ _))
    have hd_half : 1 / 2 ≤ d s := by
      have h1 : |s * (h11 * E.a + h22 * E.b)| ≤ |s| * B1 := by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg s)
        refine le_trans (abs_add_le _ _) ?_
        simp only [B1, abs_mul, abs_of_pos ha, abs_of_pos hb]; rfl
      have h2 : |s ^ 2 * (E.a * E.b * (h11 * h22 - h12 ^ 2))| ≤ |s| * B2 := by
        rw [abs_mul, abs_pow, abs_mul, abs_of_pos hab]
        exact mul_le_mul_of_nonneg_right (by nlinarith only [hs1, abs_nonneg s]) (by positivity)
      have h3 : |s| * (B1 + B2) < 1 / 4 := by
        have := (lt_div_iff₀ (by positivity)).mp hsb
        nlinarith only [this, abs_nonneg s, show 0 ≤ B1 by positivity, show 0 ≤ B2 by positivity]
      simp only [d]; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]
    have hpt : ∀ t : ℝ,
        |Real.sqrt (f0 t + s * f1 t + s ^ 2 * f2 t) / d s - speed E.a E.b t - s * g1 t| ≤
          K * s ^ 2 := by
      intro t
      have hg1_id : f1 t / (2 * Real.sqrt (f0 t)) -
          (h11 * E.a + h22 * E.b) * Real.sqrt (f0 t) = g1 t := by
        change f1 t / (2 * speed E.a E.b t) - (h11 * E.a + h22 * E.b) * speed E.a E.b t = g1 t
        have hsp0 : speed E.a E.b t ≠ 0 := (speed_pos ha hb t).ne'
        have hsq := speed_sq E.a E.b t
        simp only [f1, g1]; field_simp
        linear_combination -(h11 * E.a + h22 * E.b) * hsq
      rw [← hg1_id]
      have hM1n : 0 ≤ M1 := by simp only [M1]; positivity
      have hM2n : 0 ≤ M2 := by simp only [M2]; positivity
      have hB1n : 0 ≤ B1 := by simp only [B1]; positivity
      have hB2n : 0 ≤ B2 := by simp only [B2]; positivity
      have hc1_b : |h11 * E.a + h22 * E.b| ≤ B1 := by
        refine le_trans (abs_add_le _ _) ?_
        simp only [B1, abs_mul, abs_of_pos ha, abs_of_pos hb]; rfl
      have hc2_b : |E.a * E.b * (h11 * h22 - h12 ^ 2)| ≤ B2 := by
        simp only [B2, abs_mul, abs_of_pos hab]; rfl
      exact sqrt_div_quad_approx hm hM1n hM2n hB1n hB2n
        (min_le_speed ha hb t) (speed_le_max ha.le hb.le t)
        (hf1_bd t) (hf2_bd t).1 (hf2_bd t).2 hc1_b hc2_b
        (le_trans hsδ.le (min_le_left _ _))
        ((lt_div_iff₀ (by positivity)).mp hsb).le
        ((lt_div_iff₀ (by positivity)).mp hsm).le
    have hint_diff : opPerim (symAdd A (symSmul s H)) - opPerim A -
        s * (-(h11 * E.a ^ 2 * axisSlope E.a E.b + h22 * E.b ^ 2 * axisSlope E.b E.a)) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.sqrt (f0 t + s * f1 t + s ^ 2 * f2 t) / d s - speed E.a E.b t - s * g1 t) := by
      rw [hrep s hsδ, (ellipseSym_spectrum E).2.2.2, perimeter_eq_two_pi_integral, ← hint_g1]
      have hds_ne : d s ≠ 0 := by linarith
      have hci1 : Continuous (fun t => Real.sqrt (f0 t + s * f1 t + s ^ 2 * f2 t) / d s) :=
        Continuous.div (Continuous.sqrt (by dsimp only [f0, f1, f2]; fun_prop)) continuous_const
          (fun _ => hds_ne)
      have hci2 : Continuous (speed E.a E.b) := continuous_speed E.a E.b
      have hci3 : Continuous (fun t => s * g1 t) :=
        continuous_const.mul (Continuous.div (by fun_prop)
          (continuous_speed E.a E.b) (fun t => (speed_pos ha hb t).ne'))
      have i1 := hci1.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
      have i2 := hci2.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
      have i3 := hci3.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
      rw [intervalIntegral.integral_sub (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2,
        intervalIntegral.integral_const_mul]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := 2 * Real.pi) (C := K * s ^ 2)
      (f := fun t => Real.sqrt (f0 t + s * f1 t + s ^ 2 * f2 t) / d s - speed E.a E.b t - s * g1 t)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hpt t)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos (mul_pos two_pos Real.pi_pos), ← hint_diff] at hnorm
    have hC_nn : 0 ≤ Ctot := mul_nonneg (mul_pos two_pos Real.pi_pos).le hK_nn
    have htot' : |opPerim (symAdd A (symSmul s H)) - opPerim A -
        s * -(h11 * E.a ^ 2 * axisSlope E.a E.b + h22 * E.b ^ 2 * axisSlope E.b E.a)| ≤
        |s| ^ 2 * Ctot := by
      rw [sq_abs]
      refine le_trans hnorm (le_of_eq ?_)
      change K * s ^ 2 * (2 * Real.pi) = s ^ 2 * (2 * Real.pi * K)
      rw [mul_comm K (s ^ 2), mul_assoc, mul_comm (2 * Real.pi) K]
    have hlt_f := inv_mul_lt_of_le_sq_mul (abs_pos.mpr hs0) hC_nn hε hsε htot'
    rw [dist_zero_right, symAdd_symSmul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg s)) (abs_nonneg _))]
    exact hlt_f

/-- Convex first-order lower bound for `opPerim` between any two ellipses `E, F`. -/
private lemma opPerim_subgradient_le (E F : Ellipse) :
    -(symQuad (symSub (ellipseSym F) (ellipseSym E)) (Real.cos E.angle, Real.sin E.angle) *
        E.a ^ 2 * axisSlope E.a E.b +
      symQuad (symSub (ellipseSym F) (ellipseSym E)) (-Real.sin E.angle, Real.cos E.angle) *
        E.b ^ 2 * axisSlope E.b E.a) ≤
      perimeter F.a F.b - perimeter E.a E.b := by
  let e1 : Point := (Real.cos E.angle, Real.sin E.angle)
  let e2 : Point := (-Real.sin E.angle, Real.cos E.angle)
  let H := symSub (ellipseSym F) (ellipseSym E)
  let h11 := symQuad H e1
  let h22 := symQuad H e2
  let h12 : ℝ := ptDot e1 (symApp H e2)
  have hH : H = unrotSym E.angle h11 h12 h22 := rotPt_symApp_eq E.angle H
  have hd := hasDerivAt_opPerim E h11 h12 h22
  dsimp only at hd
  rw [← hH] at hd
  have hA := (ellipseSym_spectrum E).2.2.1
  have hB := (ellipseSym_spectrum F).2.2.1
  have hslope : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      (opPerim (symAdd (ellipseSym E) (symSmul s H)) - opPerim (ellipseSym E)) / s ≤
        opPerim (ellipseSym F) - opPerim (ellipseSym E) := by
    intro s hs
    have heq : symAdd (ellipseSym E) (symSmul s H) =
        symAdd (symSmul (1 - s) (ellipseSym E)) (symSmul s (ellipseSym F)) := by
      simp only [H]; unfold symAdd symSub symSmul
      refine Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))
    have hc := opPerim_convex hA hB hs.1.le hs.2.le
    rw [← heq] at hc
    rw [div_le_iff₀ hs.1]; nlinarith
  have h0A : symAdd (ellipseSym E) (symSmul 0 H) = ellipseSym E := by
    unfold symAdd symSmul; exact Prod.ext (by simp) (Prod.ext (by simp) (by simp))
  have htend : Filter.Tendsto
      (fun s : ℝ => s⁻¹ • (opPerim (symAdd (ellipseSym E) (symSmul s H)) -
        opPerim (ellipseSym E)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (-(h11 * E.a ^ 2 * axisSlope E.a E.b + h22 * E.b ^ 2 * axisSlope E.b E.a))) := by
    have h1 := (hasDerivAt_iff_tendsto_slope_zero.mp hd).mono_left
      (nhdsWithin_mono 0 (fun s (hs : 0 < s) => hs.ne'))
    simp only [zero_add, h0A] at h1
    exact h1
  have _ : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
  have hev : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      s⁻¹ • (opPerim (symAdd (ellipseSym E) (symSmul s H)) - opPerim (ellipseSym E)) ≤
        opPerim (ellipseSym F) - opPerim (ellipseSym E) := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with s hs
    simpa only [smul_eq_mul, inv_mul_eq_div] using hslope s hs
  have hle := le_of_tendsto htend hev
  rwa [(ellipseSym_spectrum F).2.2.2, (ellipseSym_spectrum E).2.2.2] at hle

/-! ### Section 4: Existence, uniqueness, Caratheodory KKT equivalence, and 3-vertex contact -/

private abbrev Vec5 := Fin 5 → ℝ

private def dot5 (u v : Vec5) : ℝ := ∑ r : Fin 5, u r * v r

private def normSq5 (u : Vec5) : ℝ := dot5 u u

private def momVec (y : Point) : Vec5
  | 0 => y.1
  | 1 => y.2
  | 2 => y.1 * y.2
  | 3 => y.1 ^ 2
  | 4 => y.2 ^ 2

private def slopeVec (E : Ellipse) : Vec5
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => E.a * axisSlope E.a E.b
  | 4 => E.b * axisSlope E.b E.a

private def coneHull5 (S : Set Vec5) : Set Vec5 :=
  {x | ∃ (k : ℕ) (p : Fin k → Vec5) (w : Fin k → ℝ),
    (∀ j, p j ∈ S) ∧ (∀ j, 0 ≤ w j) ∧ x = fun r => ∑ j, w j * p j r}

/-- Elementary linear dependence of `k > n` vectors in `ℝⁿ` by elimination. -/
private lemma exists_nontrivial_rel :
    ∀ {n k : ℕ}, n < k → ∀ v : Fin k → Fin n → ℝ,
      ∃ α : Fin k → ℝ, (∃ j, α j ≠ 0) ∧ ∀ r : Fin n, (∑ j, α j * v j r) = 0
  | 0, k, hk, _ => by
      have hk0 : 0 < k := hk
      refine ⟨fun j => if j = ⟨0, hk0⟩ then 1 else 0, ⟨⟨0, hk0⟩, by simp⟩, fun r => r.elim0⟩
  | n + 1, k + 1, hk, v => by
      have hnk : n < k := Nat.lt_of_succ_lt_succ hk
      let last : Fin (n + 1) := Fin.last n
      by_cases hall : ∀ j : Fin (k + 1), v j last = 0
      · obtain ⟨β, ⟨j0, hj0⟩, hsum⟩ :=
          exists_nontrivial_rel hnk (fun (j : Fin k) (r : Fin n) => v j.castSucc r.castSucc)
        let α : Fin (k + 1) → ℝ := Fin.snoc β 0
        refine ⟨α, ⟨j0.castSucc, by simp [α, hj0]⟩, fun r => ?_⟩
        refine Fin.lastCases ?_ (fun r0 => ?_) r
        · simp [last, hall]
        · rw [Fin.sum_univ_castSucc]; simp [α, hsum r0]
      · push Not at hall
        obtain ⟨jp, hjp⟩ := hall
        let e : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap jp (Fin.last k)
        let u : Fin (k + 1) → Fin (n + 1) → ℝ := fun j => v (e j)
        have hup : u (Fin.last k) last ≠ 0 := by simp [u, e, hjp]
        let w : Fin k → Fin n → ℝ := fun j r =>
          u j.castSucc r.castSucc -
            (u j.castSucc last / u (Fin.last k) last) * u (Fin.last k) r.castSucc
        obtain ⟨β, ⟨j0, hj0⟩, hsum⟩ := exists_nontrivial_rel hnk w
        let c : ℝ := -(∑ j : Fin k, β j * (u j.castSucc last / u (Fin.last k) last))
        let γ : Fin (k + 1) → ℝ := Fin.snoc β c
        have hγ0 : γ j0.castSucc ≠ 0 := by simp [γ, hj0]
        have hγ_sum : ∀ r : Fin (n + 1), (∑ j : Fin (k + 1), γ j * u j r) = 0 := by
          intro r
          rw [Fin.sum_univ_castSucc]
          simp only [γ, Fin.snoc_castSucc, Fin.snoc_last]
          refine Fin.lastCases ?_ (fun r0 => ?_) r
          · simp only [c, neg_mul]
            have : (∑ j : Fin k, β j * (u j.castSucc last / u (Fin.last k) last)) *
                u (Fin.last k) last = ∑ j : Fin k, β j * u j.castSucc last := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun j _ => ?_)
              rw [mul_assoc, div_mul_cancel₀ _ hup]
            change (∑ j : Fin k, β j * u j.castSucc last) +
              -((∑ j : Fin k, β j * (u j.castSucc last / u (Fin.last k) last)) *
                u (Fin.last k) last) = 0
            rw [this, add_neg_cancel]
          · have hw := hsum r0
            simp only [w, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul] at hw
            simp only [c, neg_mul]
            linarith
        let α : Fin (k + 1) → ℝ := fun j => γ (e.symm j)
        refine ⟨α, ⟨e j0.castSucc, by simp [α, hγ0]⟩, fun r => ?_⟩
        have hbij : (∑ j : Fin (k + 1), α j * v j r) = ∑ j : Fin (k + 1), γ j * u j r := by
          refine Fintype.sum_equiv e.symm _ _ (fun j => ?_)
          simp [α, u]
        rw [hbij, hγ_sum r]

/-- Caratheodory's conic theorem in `ℝ⁵`: every element of `coneHull5 S` is a strictly positive
combination of at most five elements of `S`. -/
private lemma caratheodory_cone5 {S : Set Vec5} {x : Vec5} (hx : x ∈ coneHull5 S) :
    ∃ (m : ℕ) (p : Fin m → Vec5) (w : Fin m → ℝ),
      m ≤ 5 ∧ (∀ j, p j ∈ S) ∧ (∀ j, 0 < w j) ∧ x = fun r => ∑ j, w j * p j r := by
  rcases hx with ⟨k, p, w, hp, hw, hx_eq⟩
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hzero : ∃ j0 : Fin k, w j0 = 0
    · obtain ⟨j0, hj0⟩ := hzero
      rcases k with _ | k'
      · exact j0.elim0
      · refine ih k' (Nat.lt_succ_self k') (p ∘ j0.succAbove) (w ∘ j0.succAbove)
          (fun j => hp _) (fun j => hw _) ?_
        ext r
        have hxr := congrFun hx_eq r
        rw [hxr, Fin.sum_univ_succAbove _ j0, hj0, zero_mul, zero_add]
        rfl
    · push Not at hzero
      have hw_pos : ∀ j, 0 < w j := fun j => lt_of_le_of_ne (hw j) (hzero j).symm
      by_cases hle : k ≤ 5
      · exact ⟨k, p, w, hle, hp, hw_pos, hx_eq⟩
      · have hgt : 5 < k := Nat.lt_of_not_ge hle
        obtain ⟨α0, ⟨ja, hja⟩, hrel0⟩ := exists_nontrivial_rel hgt p
        have hex_pos : ∃ α : Fin k → ℝ, (∃ j, 0 < α j) ∧
            ∀ r : Fin 5, (∑ j, α j * p j r) = 0 := by
          rcases lt_or_gt_of_ne hja with hlt | hgt'
          · refine ⟨fun j => -α0 j, ⟨ja, by linarith⟩, fun r => ?_⟩
            simp only [neg_mul, Finset.sum_neg_distrib, hrel0 r, neg_zero]
          · exact ⟨α0, ⟨ja, hgt'⟩, hrel0⟩
        obtain ⟨α, ⟨jpos, hjpos⟩, hrel⟩ := hex_pos
        let P : Finset (Fin k) := Finset.univ.filter (fun j => 0 < α j)
        have hPne : P.Nonempty := ⟨jpos, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjpos⟩⟩
        obtain ⟨jm, hjmP, hjm_min⟩ := P.exists_min_image (fun j => w j / α j) hPne
        have hαm : 0 < α jm := (Finset.mem_filter.mp hjmP).2
        let t : ℝ := w jm / α jm
        let w' : Fin k → ℝ := fun j => w j - t * α j
        have hw'_nn : ∀ j, 0 ≤ w' j := by
          intro j; simp only [w']
          by_cases hαj : 0 < α j
          · have hle_t : t ≤ w j / α j :=
              hjm_min j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hαj⟩)
            have := (le_div_iff₀ hαj).mp hle_t
            linarith
          · have ht_nn : 0 ≤ t := div_nonneg (hw jm) hαm.le
            have : t * α j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_nn (le_of_not_gt hαj)
            linarith [hw j]
        have hw'_jm : w' jm = 0 := by simp only [w', t]; rw [div_mul_cancel₀ _ hαm.ne', sub_self]
        have hx' : x = fun r => ∑ j, w' j * p j r := by
          ext r; rw [hx_eq]
          simp only [w', sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum, hrel r,
            mul_zero, sub_zero]
        rcases k with _ | k'
        · exact jm.elim0
        · refine ih k' (Nat.lt_succ_self k') (p ∘ jm.succAbove) (w' ∘ jm.succAbove)
            (fun j => hp _) (fun j => hw'_nn _) ?_
          ext r
          have hxr := congrFun hx' r
          rw [hxr, Fin.sum_univ_succAbove _ jm, hw'_jm, zero_mul, zero_add]
          rfl

/-- Closedness of the conic hull of a compact set `S ⊆ ℝ⁵` lying in an open half-space. -/
private lemma isClosed_coneHull5 {S : Set Vec5} (hS : IsCompact S)
    (hslice : ∀ s ∈ S, s 3 + s 4 = 1) : IsClosed (coneHull5 S) := by
  by_cases hne : S.Nonempty
  · obtain ⟨s0, hs0⟩ := hne
    rw [← isSeqClosed_iff_isClosed]
    intro xn x hxn hlim
    have hrep : ∀ n : ℕ, ∃ (p : Fin 5 → Vec5) (w : Fin 5 → ℝ),
        (∀ j, p j ∈ S) ∧ (∀ j, 0 ≤ w j) ∧ xn n = fun r => ∑ j, w j * p j r := by
      intro n
      obtain ⟨m, pm, wm, hm, hpm, hwm, hxeq⟩ := caratheodory_cone5 (hxn n)
      refine ⟨fun j => if h : j.1 < m then pm ⟨j.1, h⟩ else s0,
        fun j => if h : j.1 < m then wm ⟨j.1, h⟩ else 0,
        fun j => by by_cases h : j.1 < m <;> simp [h, hpm, hs0],
        fun j => by by_cases h : j.1 < m <;> simp [h, (hwm _).le], ?_⟩
      ext r
      have hxr := congrFun hxeq r
      rw [hxr]
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp
      · have hfilt : (∑ j : Fin m, wm j * pm j r) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin 5 => b.1 < m),
              (if h : b.1 < m then wm ⟨b.1, h⟩ else 0) *
              (if h : b.1 < m then pm ⟨b.1, h⟩ else s0) r := by
          refine Finset.sum_nbij' (fun a : Fin m => (⟨a.1, lt_of_lt_of_le a.2 hm⟩ : Fin 5))
            (fun b : Fin 5 => if h : b.1 < m then ⟨b.1, h⟩ else ⟨0, hm_pos⟩)
            (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ => by ext; dsimp only; rw [dif_pos a.2])
            (fun b hb => by
              have hbm : b.1 < m := (Finset.mem_filter.mp hb).2
              ext; dsimp only; rw [dif_pos hbm])
            (fun a _ => by dsimp only; rw [dif_pos a.2, dif_pos a.2])
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases h : b.1 < m <;> simp [h]
    choose pn wn hpn hwn hxneq using hrep
    have hsum_eq : ∀ n, (∑ j : Fin 5, wn n j) = xn n 3 + xn n 4 := by
      intro n
      have h3 := congrFun (hxneq n) 3
      have h4 := congrFun (hxneq n) 4
      rw [h3, h4, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [← mul_add, hslice (pn n j) (hpn n j), mul_one]
    have hlim_sum : Filter.Tendsto (fun n => xn n 3 + xn n 4) Filter.atTop
        (nhds (x 3 + x 4)) :=
      ((continuous_apply 3).tendsto x |>.comp hlim).add
        ((continuous_apply 4).tendsto x |>.comp hlim)
    let M : ℝ := |x 3 + x 4| + 1
    have hM_ev : ∀ᶠ n in Filter.atTop, xn n 3 + xn n 4 ≤ M := by
      have hlt : x 3 + x 4 < M := by simp only [M]; linarith [le_abs_self (x 3 + x 4)]
      exact (hlim_sum.eventually (gt_mem_nhds hlt)).mono (fun _ h => h.le)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hM_ev
    let Kbox : Set ((Fin 5 → Vec5) × (Fin 5 → ℝ)) :=
      (Set.univ.pi fun _ : Fin 5 => S) ×ˢ (Set.univ.pi fun _ : Fin 5 => Set.Icc 0 M)
    have hKcomp : IsCompact Kbox :=
      (isCompact_univ_pi fun _ => hS).prod (isCompact_univ_pi fun _ => isCompact_Icc)
    have hmem : ∀ k : ℕ, (pn (k + N), wn (k + N)) ∈ Kbox := by
      intro k
      refine ⟨fun j _ => hpn _ j, fun j _ => ⟨hwn _ j, ?_⟩⟩
      have hle_sum : wn (k + N) j ≤ ∑ i : Fin 5, wn (k + N) i :=
        Finset.single_le_sum (fun i _ => hwn _ i) (Finset.mem_univ j)
      exact le_trans hle_sum ((hsum_eq (k + N)).trans_le (hN (k + N) (Nat.le_add_left N k)))
    obtain ⟨⟨pS, wS⟩, hpK, φ, hφ_mono, hφ_lim⟩ := hKcomp.tendsto_subseq hmem
    have hx_sub : Filter.Tendsto (fun k => xn (φ k + N)) Filter.atTop (nhds x) :=
      hlim.comp ((Filter.tendsto_add_atTop_nat N).comp hφ_mono.tendsto_atTop)
    have hx_sub' : Filter.Tendsto (fun k => xn (φ k + N)) Filter.atTop
        (nhds (fun r => ∑ j : Fin 5, wS j * pS j r)) := by
      rw [tendsto_pi_nhds]
      intro r
      have heq : (fun k => xn (φ k + N) r) =
          fun k => ∑ j : Fin 5, wn (φ k + N) j * pn (φ k + N) j r := by
        ext k; exact congrFun (hxneq (φ k + N)) r
      rw [heq]
      refine tendsto_finsetSum _ (fun j _ => Filter.Tendsto.mul ?_ ?_)
      · exact ((continuous_apply j).comp continuous_snd).tendsto (pS, wS) |>.comp hφ_lim
      · exact ((continuous_apply r).comp ((continuous_apply j).comp continuous_fst)).tendsto
          (pS, wS) |>.comp hφ_lim
    refine ⟨5, pS, wS, fun j => hpK.1 j trivial, fun j => (hpK.2 j trivial).1,
      tendsto_nhds_unique hx_sub hx_sub'⟩
  · have hSe : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hC0 : coneHull5 S = {0} := by
      ext x
      constructor
      · rintro ⟨k, p, _, hp, _, rfl⟩
        rcases k with _ | k'
        · ext r; simp
        · exact False.elim (by rw [hSe] at hp; exact hp 0)
      · intro hx0; rw [Set.mem_singleton_iff.mp hx0]
        exact ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, by ext r; simp⟩
    rw [hC0]; exact isClosed_singleton

/-- Elementary separating hyperplane in `ℝ⁵` for a closed convex cone (nearest-point projection). -/
private lemma separate_point_coneHull5 {S : Set Vec5} (hS : IsCompact S)
    (hslice : ∀ s ∈ S, s 3 + s 4 = 1) {g : Vec5} (hg : g ∉ coneHull5 S) :
    ∃ d : Vec5, dot5 d g < 0 ∧ ∀ s ∈ S, 0 ≤ dot5 d s := by
  have hclosed : IsClosed (coneHull5 S) := isClosed_coneHull5 hS hslice
  have h0 : (0 : Vec5) ∈ coneHull5 S :=
    ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun j => j.elim0, by ext r; simp⟩
  have hadd : ∀ {u v : Vec5}, u ∈ coneHull5 S → v ∈ coneHull5 S → u + v ∈ coneHull5 S := by
    rintro u v ⟨k1, p1, w1, hp1, hw1, rfl⟩ ⟨k2, p2, w2, hp2, hw2, rfl⟩
    refine ⟨k1 + k2, Fin.append p1 p2, Fin.append w1 w2,
      fun j => Fin.addCases (fun i => by simpa using hp1 i) (fun i => by simpa using hp2 i) j,
      fun j => Fin.addCases (fun i => by simpa using hw1 i) (fun i => by simpa using hw2 i) j, ?_⟩
    ext r; simp [Fin.sum_univ_add]
  have hsmul : ∀ {u : Vec5} {t : ℝ}, u ∈ coneHull5 S → 0 ≤ t → t • u ∈ coneHull5 S := by
    rintro u t ⟨k, p, w, hp, hw, rfl⟩ ht
    refine ⟨k, p, fun j => t * w j, hp, fun j => mul_nonneg ht (hw j), ?_⟩
    ext r; simp [Finset.mul_sum, mul_assoc]
  let R : ℝ := 2 * Real.sqrt (normSq5 g) + 1
  have hgnn : 0 ≤ normSq5 g := by
    unfold normSq5 dot5; exact Finset.sum_nonneg (fun r _ => mul_self_nonneg (g r))
  have hR_pos : 0 < R := by positivity
  let B : Set Vec5 := Set.univ.pi fun _ : Fin 5 => Set.Icc (-R) R
  let K : Set Vec5 := coneHull5 S ∩ B
  have hKc : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).inter_left hclosed
  have h0B : (0 : Vec5) ∈ B := fun _ _ => by
    simp only [Pi.zero_apply]; exact ⟨by linarith, hR_pos.le⟩
  have hKne : K.Nonempty := ⟨0, h0, h0B⟩
  let φ : Vec5 → ℝ := fun z => normSq5 (z - g)
  have hcφ : Continuous φ := by
    unfold φ normSq5 dot5
    exact continuous_finsetSum _ (fun r _ =>
      (((continuous_apply r).sub continuous_const).mul
        ((continuous_apply r).sub continuous_const)))
  obtain ⟨z0, hz0K, hz0_min⟩ := hKc.exists_isMinOn hKne hcφ.continuousOn
  have hmin_all : ∀ z ∈ coneHull5 S, φ z0 ≤ φ z := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact hz0_min ⟨hz, hzB⟩
    · have h0_val : φ z0 ≤ normSq5 g := by
        have hle : φ z0 ≤ φ 0 := hz0_min ⟨h0, h0B⟩
        have heq : φ 0 = normSq5 g := by
          simp only [φ, normSq5, dot5, zero_sub, Pi.neg_apply, neg_mul_neg]
        linarith
      have hex : ∃ r : Fin 5, R < |z r| := by
        simp only [B, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc, not_forall] at hzB
        obtain ⟨r, hr⟩ := hzB
        exact ⟨r, lt_of_not_ge (fun hle => hr (abs_le.mp hle))⟩
      obtain ⟨r, hr⟩ := hex
      have hgr : |g r| ≤ Real.sqrt (normSq5 g) := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        apply Real.sqrt_le_sqrt
        have hle : g r * g r ≤ ∑ i : Fin 5, g i * g i :=
          Finset.single_le_sum (fun i _ => mul_self_nonneg (g i)) (Finset.mem_univ r)
        simpa only [sq, normSq5, dot5] using hle
      have hzr : Real.sqrt (normSq5 g) + 1 < |z r - g r| := by
        have := abs_sub_abs_le_abs_sub (z r) (g r)
        simp only [R] at hr; linarith
      have hφz : (Real.sqrt (normSq5 g) + 1) ^ 2 ≤ φ z := by
        have h1 : (Real.sqrt (normSq5 g) + 1) ^ 2 ≤ (z r - g r) ^ 2 := by
          rw [← sq_abs (z r - g r)]; exact pow_le_pow_left₀ (by positivity) hzr.le 2
        have h2 : (z r - g r) * (z r - g r) ≤ φ z :=
          Finset.single_le_sum (fun i _ => mul_self_nonneg (z i - g i)) (Finset.mem_univ r)
        nlinarith only [h1, h2]
      have hsqg : Real.sqrt (normSq5 g) ^ 2 = normSq5 g := Real.sq_sqrt hgnn
      nlinarith only [h0_val, hφz, hsqg, Real.sqrt_nonneg (normSq5 g)]
  let d : Vec5 := z0 - g
  have hd_pos : 0 < normSq5 d := by
    by_contra h
    push Not at h
    have hnn : ∀ r : Fin 5, 0 ≤ d r * d r := fun r => mul_self_nonneg (d r)
    have hzero : ∀ r : Fin 5, d r = 0 := by
      intro r
      have hle : d r * d r ≤ normSq5 d :=
        Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ r)
      nlinarith only [h, hle]
    have hzg : z0 = g := by ext r; have := hzero r; simp only [d, Pi.sub_apply] at this; linarith
    exact hg (hzg ▸ hz0K.1)
  have hvar : ∀ w ∈ coneHull5 S, 0 ≤ dot5 d w := by
    intro w hw
    by_contra hneg
    push Not at hneg
    have hwnn : 0 ≤ normSq5 w := by
      unfold normSq5 dot5; exact Finset.sum_nonneg (fun r _ => mul_self_nonneg (w r))
    let t : ℝ := (-dot5 d w) / (normSq5 w + 1)
    have ht : 0 < t := div_pos (by linarith) (by positivity)
    have hmem : z0 + t • w ∈ coneHull5 S := hadd hz0K.1 (hsmul hw ht.le)
    have hle := hmin_all (z0 + t • w) hmem
    have hexp : φ (z0 + t • w) - φ z0 = 2 * t * dot5 d w + t ^ 2 * normSq5 w := by
      simp only [φ, d, normSq5, dot5, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    have hlt : 2 * t * dot5 d w + t ^ 2 * normSq5 w < 0 := by
      have htw : t * (normSq5 w + 1) = -dot5 d w := div_mul_cancel₀ _ (by positivity)
      have htw' : t * normSq5 w < -dot5 d w := by linarith only [htw, ht]
      nlinarith only [ht, htw', hneg]
    linarith
  have hdz0 : dot5 d z0 = 0 := by
    have hge : 0 ≤ dot5 d z0 := hvar z0 hz0K.1
    have hle : dot5 d z0 ≤ 0 := by
      by_contra hpos
      push Not at hpos
      have hz0nn : 0 < normSq5 z0 := by
        by_contra hz
        push Not at hz
        have h0z : ∀ r, z0 r = 0 := fun r => by
          have hle : z0 r * z0 r ≤ normSq5 z0 :=
            Finset.single_le_sum (fun i _ => mul_self_nonneg (z0 i)) (Finset.mem_univ r)
          nlinarith only [hz, hle]
        have : dot5 d z0 = 0 := by simp [dot5, h0z]
        linarith
      let t : ℝ := min (1 / 2) (dot5 d z0 / normSq5 z0)
      have ht0 : 0 < t := lt_min (by norm_num) (div_pos hpos hz0nn)
      have ht1 : 0 ≤ 1 - t := by have : t ≤ 1 / 2 := min_le_left _ _; linarith
      have hmem : (1 - t) • z0 ∈ coneHull5 S := hsmul hz0K.1 ht1
      have hm := hmin_all ((1 - t) • z0) hmem
      have hexp : φ ((1 - t) • z0) - φ z0 = -2 * t * dot5 d z0 + t ^ 2 * normSq5 z0 := by
        simp only [φ, d, normSq5, dot5, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => by ring)
      have htz : t * normSq5 z0 ≤ dot5 d z0 := by
        have : t ≤ dot5 d z0 / normSq5 z0 := min_le_right _ _
        exact (le_div_iff₀ hz0nn).mp this
      nlinarith only [hm, hexp, ht0, htz, hpos]
    exact le_antisymm hle hge
  have hdg : dot5 d g < 0 := by
    have : dot5 d g = dot5 d z0 - normSq5 d := by
      simp only [d, normSq5, dot5, Pi.sub_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun r _ => by ring)
    linarith
  refine ⟨d, hdg, fun s hs => ?_⟩
  have hsC : s ∈ coneHull5 S :=
    ⟨1, fun _ => s, fun _ => 1, fun _ => hs, fun _ => zero_le_one, by ext r; simp⟩
  exact hvar s hsC

/-- Closedness and convexity of `region E` for every ellipse `E`. -/
private lemma isClosed_region (E : Ellipse) : IsClosed (region E) := by
  have hc : Continuous (fun p : Point => radiusSq (coord E p)) := by
    unfold radiusSq coord; fun_prop
  exact isClosed_le hc continuous_const

private lemma enclosesSet_closure {K : Set Point} {E : Ellipse} (h : EnclosesSet K E) :
    EnclosesSet (closure K) E :=
  closure_minimal h (isClosed_region E)

private lemma region_convex_comb (E : Ellipse) {k : ℕ} (p : Fin k → Point) (w : Fin k → ℝ)
    (hp : ∀ i, p i ∈ region E) (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1) :
    (∑ i, w i * (p i).1, ∑ i, w i * (p i).2) ∈ region E := by
  have haff : coord E (∑ i, w i * (p i).1, ∑ i, w i * (p i).2) =
      (∑ i, w i * (coord E (p i)).1, ∑ i, w i * (coord E (p i)).2) := by
    unfold coord
    have hx : (∑ i, w i * (p i).1) - E.center.1 = ∑ i, w i * ((p i).1 - E.center.1) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    have hy : (∑ i, w i * (p i).2) - E.center.2 = ∑ i, w i * ((p i).2 - E.center.2) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul]
    ext
    · dsimp only; rw [hx, hy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    · dsimp only; rw [hx, hy, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        Finset.sum_div]
      exact Finset.sum_congr rfl (fun i _ => by ring)
  change radiusSq (coord E _) ≤ 1
  rw [haff]
  let y := fun i => coord E (p i)
  have hdiff : (∑ i, w i * radiusSq (y i)) -
      radiusSq (∑ i, w i * (y i).1, ∑ i, w i * (y i).2) =
      ∑ i, w i * radiusSq ((y i).1 - ∑ j, w j * (y j).1, (y i).2 - ∑ j, w j * (y j).2) := by
    unfold radiusSq; dsimp only
    set mx := ∑ j, w j * (y j).1
    set my := ∑ j, w j * (y j).2
    have hexp : (∑ i, w i * (((y i).1 - mx) ^ 2 + ((y i).2 - my) ^ 2)) =
        (∑ i, w i * ((y i).1 ^ 2 + (y i).2 ^ 2)) -
        2 * mx * (∑ i, w i * (y i).1) - 2 * my * (∑ i, w i * (y i).2) +
        (mx ^ 2 + my ^ 2) * (∑ i, w i) := by
      have : ∀ i, w i * (((y i).1 - mx) ^ 2 + ((y i).2 - my) ^ 2) =
          w i * ((y i).1 ^ 2 + (y i).2 ^ 2) - 2 * mx * (w i * (y i).1) -
          2 * my * (w i * (y i).2) + (mx ^ 2 + my ^ 2) * w i := fun i => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hexp, hsum]; change _ = _ - 2 * mx * mx - 2 * my * my + (mx ^ 2 + my ^ 2) * 1; ring
  have hnn : 0 ≤ ∑ i, w i *
      radiusSq ((y i).1 - ∑ j, w j * (y j).1, (y i).2 - ∑ j, w j * (y j).2) :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (by unfold radiusSq; positivity))
  have hle1 : (∑ i, w i * radiusSq (y i)) ≤ 1 := by
    calc (∑ i, w i * radiusSq (y i)) ≤ ∑ i, w i * 1 :=
          Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hp i) (hw i))
      _ = 1 := by simp [hsum]
  change radiusSq (∑ i, w i * (y i).1, ∑ i, w i * (y i).2) ≤ 1
  linarith

/-- Every noncollinear triangle contains an explicit positive-radius disk around its centroid. -/
private lemma triangle_contains_disk {v : Triangle} (hv : Noncollinear v) :
    ∃ r0 : ℝ, 0 < r0 ∧ ∀ z : Point, radiusSq z ≤ r0 ^ 2 →
      ((centroid v).1 + z.1, (centroid v).2 + z.2) ∈ triangleHull v := by
  let e1x := (v 1).1 - (v 0).1
  let e1y := (v 1).2 - (v 0).2
  let e2x := (v 2).1 - (v 0).1
  let e2y := (v 2).2 - (v 0).2
  let det := e1x * e2y - e1y * e2x
  have hdet : det ≠ 0 := sub_ne_zero.mpr hv
  have hadet : 0 < |det| := abs_pos.mpr hdet
  let L : ℝ := |e1x| + |e1y| + |e2x| + |e2y| + 1
  have hL : 0 < L := by positivity
  let r0 : ℝ := |det| / (6 * L)
  have hr0_pos : 0 < r0 := div_pos hadet (by positivity)
  refine ⟨r0, hr0_pos, fun z hz => ?_⟩
  have hzx : |z.1| ≤ r0 := by
    have : z.1 ^ 2 ≤ r0 ^ 2 := by unfold radiusSq at hz; linarith [sq_nonneg z.2]
    calc |z.1| = Real.sqrt (z.1 ^ 2) := (Real.sqrt_sq_eq_abs z.1).symm
      _ ≤ Real.sqrt (r0 ^ 2) := Real.sqrt_le_sqrt this
      _ = r0 := Real.sqrt_sq hr0_pos.le
  have hzy : |z.2| ≤ r0 := by
    have : z.2 ^ 2 ≤ r0 ^ 2 := by unfold radiusSq at hz; linarith [sq_nonneg z.1]
    calc |z.2| = Real.sqrt (z.2 ^ 2) := (Real.sqrt_sq_eq_abs z.2).symm
      _ ≤ Real.sqrt (r0 ^ 2) := Real.sqrt_le_sqrt this
      _ = r0 := Real.sqrt_sq hr0_pos.le
  let δ1 : ℝ := (z.1 * e2y - z.2 * e2x) / det
  let δ2 : ℝ := (e1x * z.2 - e1y * z.1) / det
  have hδ1 : |δ1| ≤ 1 / 6 := by
    simp only [δ1]; rw [abs_div, div_le_iff₀ hadet]
    have hnum : |z.1 * e2y - z.2 * e2x| ≤ r0 * L := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul]
      have a1 : |z.1| * |e2y| ≤ r0 * |e2y| := mul_le_mul_of_nonneg_right hzx (abs_nonneg _)
      have a2 : |z.2| * |e2x| ≤ r0 * |e2x| := mul_le_mul_of_nonneg_right hzy (abs_nonneg _)
      have hr0_nn : 0 ≤ r0 := (div_pos hadet (by positivity)).le
      simp only [L]; nlinarith only [a1, a2, hr0_nn, abs_nonneg e1x, abs_nonneg e1y]
    have hr0L : r0 * L = |det| / 6 := by simp only [r0]; field_simp
    linarith
  have hδ2 : |δ2| ≤ 1 / 6 := by
    simp only [δ2]; rw [abs_div, div_le_iff₀ hadet]
    have hnum : |e1x * z.2 - e1y * z.1| ≤ r0 * L := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_mul]
      have a1 : |e1x| * |z.2| ≤ |e1x| * r0 := mul_le_mul_of_nonneg_left hzy (abs_nonneg _)
      have a2 : |e1y| * |z.1| ≤ |e1y| * r0 := mul_le_mul_of_nonneg_left hzx (abs_nonneg _)
      have hr0_nn : 0 ≤ r0 := (div_pos hadet (by positivity)).le
      simp only [L]; nlinarith only [a1, a2, hr0_nn, abs_nonneg e2x, abs_nonneg e2y]
    have hr0L : r0 * L = |det| / 6 := by simp only [r0]; field_simp
    linarith
  let w : Fin 3 → ℝ
    | 0 => 1 / 3 - δ1 - δ2
    | 1 => 1 / 3 + δ1
    | 2 => 1 / 3 + δ2
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp only [w]
    · linarith [(abs_le.mp hδ1).2, (abs_le.mp hδ2).2]
    · linarith [(abs_le.mp hδ1).1]
    · linarith [(abs_le.mp hδ2).1]
  · simp [Fin.sum_univ_three, w]; ring
  · unfold centroid
    simp only [Fin.sum_univ_three, w, δ1, δ2, e1x, e1y, e2x, e2y]
    ext <;> (dsimp only; field_simp; ring)

private lemma continuousOn_opPerim_fst {S : Set (Sym2 × Point)}
    (hpos : ∀ x ∈ S, 0 < lamMin x.1) :
    ContinuousOn (fun x : Sym2 × Point => opPerim x.1) S := by
  have hc_min : Continuous (fun x : Sym2 × Point => lamMin x.1) := by
    unfold lamMin symTr symDisc; fun_prop
  have hc_max : Continuous (fun x : Sym2 × Point => lamMax x.1) := by
    unfold lamMax symTr symDisc; fun_prop
  have hg : ContinuousOn (fun x : Sym2 × Point => ((lamMin x.1)⁻¹, (lamMax x.1)⁻¹)) S :=
    ContinuousOn.prodMk
      (hc_min.continuousOn.inv₀ (fun x hx => (hpos x hx).ne'))
      (hc_max.continuousOn.inv₀ (fun x hx =>
        (lt_of_lt_of_le (hpos x hx) (lamMin_le_lamMax x.1)).ne'))
  have hcomp : ContinuousOn
      ((fun p : ℝ × ℝ => perimeter p.1 p.2) ∘
        fun x : Sym2 × Point => ((lamMin x.1)⁻¹, (lamMax x.1)⁻¹)) S :=
    continuous_perimeter.comp_continuousOn hg
  exact hcomp.congr (fun _ _ => rfl)

private lemma region_eq_of_leastForSet {K : Set Point} {ES F : Ellipse}
    (hE_least : LeastForSet K ES) (hF : LeastForSet K F) :
    region F = region ES := by
  have hper_eq : perimeter F.a F.b = perimeter ES.a ES.b :=
    le_antisymm (hF.2 ES hE_least.1) (hE_least.2 F hF.1)
  let A1 := ellipseSym ES
  let q1 := ellipseShift ES
  let A2 := ellipseSym F
  let q2 := ellipseShift F
  have hA1 := (ellipseSym_spectrum ES).2.2.1
  have hA2 := (ellipseSym_spectrum F).2.2.1
  let Am := symAdd (symSmul (1 / 2) A1) (symSmul (1 / 2) A2)
  let qm : Point := ((q1.1 + q2.1) / 2, (q1.2 + q2.2) / 2)
  have hAm : IsSPD Am := by
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have h0 := isSPD_convex hA1 hA2 (s := 1 / 2) (by norm_num) (by norm_num)
    rwa [h12] at h0
  obtain ⟨Em, _, _, hEm_per, hEm_reg⟩ := exists_ellipse_of_isSPD hAm qm
  have hEm_enc : EnclosesSet K Em := by
    intro p hp; rw [hEm_reg]
    have hp1 : radiusSq (ptSub (symApp A1 p) q1) ≤ 1 := by
      rw [← radiusSq_coord_eq_sym]; exact hE_least.1 hp
    have hp2 : radiusSq (ptSub (symApp A2 p) q2) ≤ 1 := by
      rw [← radiusSq_coord_eq_sym]; exact hF.1 hp
    have hpar : radiusSq (ptSub (symApp Am p) qm) =
        (radiusSq (ptSub (symApp A1 p) q1) + radiusSq (ptSub (symApp A2 p) q2)) / 2 -
        radiusSq (ptSub (ptSub (symApp A1 p) q1) (ptSub (symApp A2 p) q2)) / 4 := by
      simp only [Am, qm]; unfold radiusSq ptSub symApp symAdd symSmul; dsimp only; ring
    have hnn : 0 ≤ radiusSq (ptSub (ptSub (symApp A1 p) q1) (ptSub (symApp A2 p) q2)) := by
      unfold radiusSq; positivity
    change radiusSq (ptSub (symApp Am p) qm) ≤ 1
    linarith only [hpar, hp1, hp2, hnn]
  have hA_eq : A1 = A2 := by
    by_contra hne
    have hsc := opPerim_strict_convex hA1 hA2 (s := 1 / 2) (by norm_num) (by norm_num) hne
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12, (ellipseSym_spectrum ES).2.2.2, (ellipseSym_spectrum F).2.2.2, hper_eq] at hsc
    have hge : perimeter ES.a ES.b ≤ perimeter Em.a Em.b := hE_least.2 Em hEm_enc
    rw [hEm_per] at hge; linarith
  have hq_eq : q1 = q2 := by
    by_contra hne
    have hd_pos : 0 < radiusSq (ptSub q1 q2) := by
      by_contra h; push Not at h
      unfold radiusSq ptSub at h; dsimp only at h
      exact hne (Prod.ext (by nlinarith [sq_nonneg (q1.1 - q2.1), sq_nonneg (q1.2 - q2.2)])
        (by nlinarith [sq_nonneg (q1.1 - q2.1), sq_nonneg (q1.2 - q2.2)]))
    let γ : ℝ := max (1 / 2) (1 - radiusSq (ptSub q1 q2) / 4)
    have hγ0 : 0 < γ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hγ1 : γ < 1 := max_lt (by norm_num) (by linarith)
    let α : ℝ := Real.sqrt γ
    have hα0 : 0 < α := Real.sqrt_pos.mpr hγ0
    have hα1 : α < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hγ0.le hγ1
    let Es : Ellipse :=
      { center := symInvApp A1 qm
        angle := ES.angle
        a := α * ES.a
        b := α * ES.b
        a_pos := mul_pos hα0 ES.a_pos
        b_pos := mul_pos hα0 ES.b_pos }
    have hEs_enc : EnclosesSet K Es := by
      intro p hp
      have hp1 : radiusSq (ptSub (symApp A1 p) q1) ≤ 1 := by
        rw [← radiusSq_coord_eq_sym]; exact hE_least.1 hp
      have hp2 : radiusSq (ptSub (symApp A1 p) q2) ≤ 1 := by
        rw [hA_eq, ← radiusSq_coord_eq_sym]; exact hF.1 hp
      have hpar : radiusSq (ptSub (symApp A1 p) qm) ≤ γ := by
        have hid : radiusSq (ptSub (symApp A1 p) qm) =
            (radiusSq (ptSub (symApp A1 p) q1) + radiusSq (ptSub (symApp A1 p) q2)) / 2 -
            radiusSq (ptSub q1 q2) / 4 := by
          simp only [qm]; unfold radiusSq ptSub; dsimp only; ring
        exact le_trans (by linarith) (le_max_right _ _)
      have hEs_sym : ellipseSym Es = symSmul α⁻¹ A1 := by
        have hinv : ∀ x : ℝ, 1 / (α * x) = α⁻¹ * (1 / x) := fun x => by
          rw [one_div, mul_inv, one_div]
        have hmul : ∀ c u : ℝ, c * (α⁻¹ * u) = α⁻¹ * (c * u) :=
          fun c u => mul_left_comm c α⁻¹ u
        have hadd : ∀ u w : ℝ, α⁻¹ * u + α⁻¹ * w = α⁻¹ * (u + w) :=
          fun u w => (mul_add α⁻¹ u w).symm
        have hsub : ∀ u w : ℝ, α⁻¹ * u - α⁻¹ * w = α⁻¹ * (u - w) :=
          fun u w => (mul_sub α⁻¹ u w).symm
        change unrotSym ES.angle (1 / (α * ES.a)) 0 (1 / (α * ES.b)) =
          symSmul α⁻¹ (unrotSym ES.angle (1 / ES.a) 0 (1 / ES.b))
        unfold symSmul unrotSym
        simp only [hinv, mul_zero, add_zero, sub_zero, hmul, hadd, hsub]
      have hEs_sh : ellipseShift Es = (α⁻¹ * qm.1, α⁻¹ * qm.2) := by
        unfold ellipseShift; rw [hEs_sym]
        have hc : symApp A1 Es.center = qm := symApp_symInvApp hA1.2.ne' qm
        have hsc : ∀ (M : Sym2) (z : Point),
            symApp (symSmul α⁻¹ M) z = (α⁻¹ * (symApp M z).1, α⁻¹ * (symApp M z).2) :=
          fun M z => Prod.ext (by simp only [symApp, symSmul]; ring)
            (by simp only [symApp, symSmul]; ring)
        rw [hsc, hc]
      change radiusSq (coord Es p) ≤ 1
      rw [radiusSq_coord_eq_sym, hEs_sym, hEs_sh]
      have hsc : radiusSq (ptSub (symApp (symSmul α⁻¹ A1) p) (α⁻¹ * qm.1, α⁻¹ * qm.2)) =
          (α ^ 2)⁻¹ * radiusSq (ptSub (symApp A1 p) qm) := by
        unfold radiusSq ptSub symApp symSmul; dsimp only; ring
      rw [hsc, Real.sq_sqrt hγ0.le, inv_mul_le_iff₀ hγ0, mul_one]
      exact hpar
    have hEs_per : perimeter Es.a Es.b < perimeter ES.a ES.b := by
      simp only [Es]; rw [perimeter_homog hα0.le]
      have hpos : 0 < perimeter ES.a ES.b :=
        lt_trans (mul_pos (by norm_num : (0 : ℝ) < 4) (lt_max_of_lt_left ES.a_pos))
          (four_mul_max_lt_perimeter ES.a_pos ES.b_pos)
      simpa only [one_mul] using mul_lt_mul_of_pos_right hα1 hpos
    linarith [hE_least.2 Es hEs_enc]
  ext p
  change radiusSq (coord F p) ≤ 1 ↔ radiusSq (coord ES p) ≤ 1
  rw [radiusSq_coord_eq_sym, radiusSq_coord_eq_sym]
  change radiusSq (ptSub (symApp A2 p) q2) ≤ 1 ↔ radiusSq (ptSub (symApp A1 p) q1) ≤ 1
  rw [hA_eq, hq_eq]

/-- Existence and filled-region uniqueness of the least-perimeter enclosing ellipse for any bounded
set `K ⊆ ℝ²` containing three noncollinear points. -/
private lemma exists_unique_leastForSet {K : Set Point} (hKb : Bornology.IsBounded K)
    {v : Triangle} (hv : Noncollinear v) (hvK : ∀ i, v i ∈ K) :
    ∃ E : Ellipse, LeastForSet K E ∧ ∀ F : Ellipse, LeastForSet K F → region F = region E := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : Point)] at hKb
  obtain ⟨R0, hKR0⟩ := hKb
  let R : ℝ := 2 * (max R0 1)
  have hR : 0 < R := by positivity
  let E0 : Ellipse := ⟨(0, 0), 0, R, R, hR, hR⟩
  have hE0_enc : EnclosesSet K E0 := by
    intro p hp
    have hd := hKR0 hp
    rw [Metric.mem_closedBall, Prod.dist_eq] at hd
    have h1 : |p.1| ≤ max R0 1 := by
      have : dist p.1 0 ≤ R0 := le_trans (le_max_left _ _) hd
      rw [Real.dist_eq, sub_zero] at this; exact le_trans this (le_max_left _ _)
    have h2 : |p.2| ≤ max R0 1 := by
      have : dist p.2 0 ≤ R0 := le_trans (le_max_right _ _) hd
      rw [Real.dist_eq, sub_zero] at this; exact le_trans this (le_max_left _ _)
    have h1s : p.1 ^ 2 ≤ max R0 1 ^ 2 := by
      rw [← sq_abs p.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h2s : p.2 ^ 2 ≤ max R0 1 ^ 2 := by
      rw [← sq_abs p.2]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    change radiusSq (coord E0 p) ≤ 1
    unfold radiusSq coord; simp only [E0, sub_zero, Real.cos_zero, Real.sin_zero, one_mul,
      zero_mul, add_zero, neg_zero, zero_add, div_pow, ← add_div]
    rw [div_le_one (sq_pos_of_pos hR)]; simp only [R]; nlinarith only [h1s, h2s]
  let P0 : ℝ := perimeter R R
  have hP0 : 0 < P0 := lt_trans (by positivity : 0 < 4 * max R R) (four_mul_max_lt_perimeter hR hR)
  obtain ⟨r0, hr0, hdisk⟩ := triangle_contains_disk hv
  let c0 : Point := centroid v
  let l0 : ℝ := 4 / P0
  let L0 : ℝ := 1 / r0
  have hl0 : 0 < l0 := div_pos (by norm_num) hP0
  have hL0 : 0 < L0 := one_div_pos.mpr hr0
  let Q0 : ℝ := 1 + 2 * L0 * (|c0.1| + |c0.2| + 1)
  have hQ0 : 0 < Q0 := by positivity
  have hcoerc : ∀ F : Ellipse, EnclosesSet K F → perimeter F.a F.b ≤ P0 →
      let A := ellipseSym F
      let q := ellipseShift F
      l0 ≤ lamMin A ∧ lamMax A ≤ L0 ∧ |A.1| ≤ L0 ∧ |A.2.2| ≤ L0 ∧ |A.2.1| ≤ L0 ∧
      |q.1| ≤ Q0 ∧ |q.2| ≤ Q0 := by
    intro F hF hFP A q
    have hsp := ellipseSym_spectrum F
    have hmaxF : 4 * max F.a F.b < P0 :=
      lt_of_lt_of_le (four_mul_max_lt_perimeter F.a_pos F.b_pos) hFP
    have hlmin : l0 ≤ lamMin A := by
      rw [hsp.1]; simp only [l0]
      rw [div_le_iff₀ hP0, ← div_eq_inv_mul, le_div_iff₀ (lt_max_of_lt_left F.a_pos)]
      linarith
    have hdiskF : ∀ z : Point, radiusSq z ≤ r0 ^ 2 → (c0.1 + z.1, c0.2 + z.2) ∈ region F := by
      intro z hz
      obtain ⟨w, hw, hws, heq⟩ := hdisk z hz
      rw [heq]; exact region_convex_comb F v w (fun i => hF (hvK i)) hw hws
    have hlmax : lamMax A ≤ L0 := by
      obtain ⟨u, hu, _, he2⟩ := exists_eigen_unit A
      let w : Point := (-u.2, u.1)
      have hw : radiusSq w = 1 := by unfold radiusSq at *; dsimp only [w]; linarith
      let z : Point := (r0 * w.1, r0 * w.2)
      have hzr : radiusSq z ≤ r0 ^ 2 := by
        unfold radiusSq at *; dsimp only [z]; nlinarith only [hw]
      have h1 : (c0.1 + z.1, c0.2 + z.2) ∈ region F := hdiskF z hzr
      have h2 : (c0.1 + -z.1, c0.2 + -z.2) ∈ region F :=
        hdiskF (-z.1, -z.2) (by unfold radiusSq at *; dsimp only; linarith)
      change radiusSq (coord F _) ≤ 1 at h1 h2
      rw [radiusSq_coord_eq_sym] at h1 h2
      have hpar : 2 * radiusSq (ptSub (symApp A c0) q) + 2 * radiusSq (symApp A z) =
          radiusSq (ptSub (symApp A (c0.1 + z.1, c0.2 + z.2)) q) +
          radiusSq (ptSub (symApp A (c0.1 + -z.1, c0.2 + -z.2)) q) := by
        unfold radiusSq ptSub symApp; dsimp only; ring
      have hAz_le : radiusSq (symApp A z) ≤ 1 := by
        have : 0 ≤ radiusSq (ptSub (symApp A c0) q) := by unfold radiusSq; positivity
        linarith
      have hAz_eq : radiusSq (symApp A z) = (r0 * lamMax A) ^ 2 := by
        have hlin : symApp A z = (r0 * (symApp A w).1, r0 * (symApp A w).2) := by
          unfold symApp; dsimp only [z]; ext <;> (dsimp only; ring)
        rw [hlin, he2]
        have hw1 : (-u.2) ^ 2 + u.1 ^ 2 = 1 := hw
        unfold radiusSq; dsimp only; nlinarith only [hw1]
      rw [hAz_eq] at hAz_le
      have hMA_pos : 0 < lamMax A := lt_of_lt_of_le (lt_of_lt_of_le hl0 hlmin) (lamMin_le_lamMax A)
      have hrMA : r0 * lamMax A ≤ 1 := by nlinarith only [hAz_le, hr0, hMA_pos]
      simp only [L0]; exact (le_div_iff₀ hr0).mpr (by linarith)
    have hA1_pos : 0 < A.1 := hsp.2.2.1.1
    have hA1_le : A.1 ≤ L0 := by
      have := (rayleigh_bounds A (u := (1, 0)) (by unfold radiusSq; norm_num)).2
      unfold symQuad at this; dsimp only at this; linarith
    have hA2_le : A.2.2 ≤ L0 := by
      have := (rayleigh_bounds A (u := (0, 1)) (by unfold radiusSq; norm_num)).2
      unfold symQuad at this; dsimp only at this; linarith
    have hA2_pos : 0 < A.2.2 := by
      have := hsp.2.2.1.2; unfold symDet at this
      nlinarith only [this, hsp.2.2.1.1, sq_nonneg A.2.1]
    have hAp_le : |A.2.1| ≤ L0 := by
      have := hsp.2.2.1.2; unfold symDet at this
      have hsq : A.2.1 ^ 2 ≤ L0 ^ 2 := by
        nlinarith only [this, hA1_le, hA2_le, hsp.2.2.1.1, hA2_pos, hL0]
      rw [← Real.sqrt_sq (abs_nonneg _), ← Real.sqrt_sq hL0.le, sq_abs]
      exact Real.sqrt_le_sqrt hsq
    have hc0F : radiusSq (ptSub (symApp A c0) q) ≤ 1 := by
      have h := hdiskF (0, 0) (by unfold radiusSq; dsimp only; linarith only [sq_nonneg r0])
      change radiusSq (coord F _) ≤ 1 at h
      rw [radiusSq_coord_eq_sym] at h
      simpa using h
    have hAc1 : |(symApp A c0).1| ≤ L0 * (|c0.1| + |c0.2|) := by
      unfold symApp; dsimp only
      have b1 : |A.1 * c0.1| ≤ L0 * |c0.1| := by
        rw [abs_mul, abs_of_pos hA1_pos]; exact mul_le_mul_of_nonneg_right hA1_le (abs_nonneg _)
      have b2 : |A.2.1 * c0.2| ≤ L0 * |c0.2| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hAp_le (abs_nonneg _)
      linarith [abs_add_le (A.1 * c0.1) (A.2.1 * c0.2)]
    have hAc2 : |(symApp A c0).2| ≤ L0 * (|c0.1| + |c0.2|) := by
      unfold symApp; dsimp only
      have b1 : |A.2.1 * c0.1| ≤ L0 * |c0.1| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hAp_le (abs_nonneg _)
      have b2 : |A.2.2 * c0.2| ≤ L0 * |c0.2| := by
        rw [abs_mul, abs_of_pos hA2_pos]; exact mul_le_mul_of_nonneg_right hA2_le (abs_nonneg _)
      linarith [abs_add_le (A.2.1 * c0.1) (A.2.2 * c0.2)]
    have hq1 : |q.1| ≤ Q0 := by
      have hd : |(symApp A c0).1 - q.1| ≤ 1 := by
        unfold radiusSq ptSub at hc0F; dsimp only at hc0F
        rw [abs_le]; constructor <;> nlinarith only [hc0F, sq_nonneg ((symApp A c0).2 - q.2)]
      have htri := abs_sub_abs_le_abs_sub q.1 (symApp A c0).1
      rw [abs_sub_comm] at hd
      have hnn : 0 ≤ L0 * (|c0.1| + |c0.2| + 1) :=
        mul_nonneg hL0.le (by linarith [abs_nonneg c0.1, abs_nonneg c0.2])
      have hge : L0 * (|c0.1| + |c0.2|) ≤ L0 * (|c0.1| + |c0.2| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hL0.le
      dsimp only [Q0]; linarith
    have hq2 : |q.2| ≤ Q0 := by
      have hd : |(symApp A c0).2 - q.2| ≤ 1 := by
        unfold radiusSq ptSub at hc0F; dsimp only at hc0F
        rw [abs_le]; constructor <;> nlinarith only [hc0F, sq_nonneg ((symApp A c0).1 - q.1)]
      have htri := abs_sub_abs_le_abs_sub q.2 (symApp A c0).2
      rw [abs_sub_comm] at hd
      have hnn : 0 ≤ L0 * (|c0.1| + |c0.2| + 1) :=
        mul_nonneg hL0.le (by linarith [abs_nonneg c0.1, abs_nonneg c0.2])
      have hge : L0 * (|c0.1| + |c0.2|) ≤ L0 * (|c0.1| + |c0.2| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hL0.le
      dsimp only [Q0]; linarith
    exact ⟨hlmin, hlmax, by rw [abs_of_pos hA1_pos]; exact hA1_le,
      by rw [abs_of_pos hA2_pos]; exact hA2_le, hAp_le, hq1, hq2⟩
  let Box : Set (Sym2 × Point) :=
    (Set.Icc (-L0) L0 ×ˢ (Set.Icc (-L0) L0 ×ˢ Set.Icc (-L0) L0)) ×ˢ
      (Set.Icc (-Q0) Q0 ×ˢ Set.Icc (-Q0) Q0)
  have hBox_comp : IsCompact Box :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_Icc)
  let Feas : Set (Sym2 × Point) :=
    {x | l0 ≤ lamMin x.1} ∩ (⋂ p ∈ K, {x | radiusSq (ptSub (symApp x.1 p) x.2) ≤ 1})
  have hc_min : Continuous (fun x : Sym2 × Point => lamMin x.1) := by
    unfold lamMin symTr symDisc; fun_prop
  have hc_max : Continuous (fun x : Sym2 × Point => lamMax x.1) := by
    unfold lamMax symTr symDisc; fun_prop
  have hFeas_cl : IsClosed Feas :=
    (isClosed_le continuous_const hc_min).inter
      (isClosed_biInter fun p _ => isClosed_le
        (by unfold radiusSq ptSub symApp; fun_prop) continuous_const)
  let Ω : Set (Sym2 × Point) := Feas ∩ Box
  have hΩ_comp : IsCompact Ω := hBox_comp.inter_left hFeas_cl
  have hmem_Ω : ∀ F : Ellipse, EnclosesSet K F → perimeter F.a F.b ≤ P0 →
      (ellipseSym F, ellipseShift F) ∈ Ω := by
    intro F hF hFP
    obtain ⟨c1, _, c3, c4, c5, c6, c7⟩ := hcoerc F hF hFP
    refine ⟨⟨c1, Set.mem_iInter₂.mpr fun p hp => ?_⟩,
      ⟨⟨abs_le.mp c3, abs_le.mp c5, abs_le.mp c4⟩, ⟨abs_le.mp c6, abs_le.mp c7⟩⟩⟩
    change radiusSq (ptSub (symApp (ellipseSym F) p) (ellipseShift F)) ≤ 1
    rw [← radiusSq_coord_eq_sym]; exact hF hp
  have hΩ_ne : Ω.Nonempty := ⟨(ellipseSym E0, ellipseShift E0), hmem_Ω E0 hE0_enc le_rfl⟩
  have hc_op : ContinuousOn (fun x : Sym2 × Point => opPerim x.1) Ω :=
    continuousOn_opPerim_fst (fun _ hx => lt_of_lt_of_le hl0 hx.1.1)
  obtain ⟨⟨AS, qS⟩, hAΩ, hAmin⟩ := hΩ_comp.exists_isMinOn hΩ_ne hc_op
  have hA_spd : IsSPD AS := (isSPD_iff_lamMin_pos AS).mpr (lt_of_lt_of_le hl0 hAΩ.1.1)
  obtain ⟨ES, hEA, hEq, hEper, hEreg⟩ := exists_ellipse_of_isSPD hA_spd qS
  have hE_enc : EnclosesSet K ES := by
    intro p hp; rw [hEreg]; exact (Set.mem_iInter₂.mp hAΩ.1.2) p hp
  have hE_least : LeastForSet K ES := by
    refine ⟨hE_enc, fun F hF => ?_⟩
    by_cases hFP : perimeter F.a F.b ≤ P0
    · have hmemF : (ellipseSym F, ellipseShift F) ∈ Ω := hmem_Ω F hF hFP
      have hle : opPerim AS ≤ opPerim (ellipseSym F) :=
        hAmin (a := (ellipseSym F, ellipseShift F)) hmemF
      rwa [← hEper, (ellipseSym_spectrum F).2.2.2] at hle
    · have hle0 : perimeter ES.a ES.b ≤ P0 := by
        have hmem0 : (ellipseSym E0, ellipseShift E0) ∈ Ω := hmem_Ω E0 hE0_enc le_rfl
        have h1 : opPerim AS ≤ opPerim (ellipseSym E0) :=
          hAmin (a := (ellipseSym E0, ellipseShift E0)) hmem0
        rwa [← hEper, (ellipseSym_spectrum E0).2.2.2] at h1
      linarith only [hFP, hle0]
  exact ⟨ES, hE_least, fun F hF => region_eq_of_leastForSet hE_least hF⟩

/-- KKT optimality equivalence for any bounded planar set `K`: `LeastForSet K E` holds iff
`EnclosesSet K E ∧ SetCertificate K E`. -/
private lemma leastForSet_iff_setCertificate {K : Set Point} (hKb : Bornology.IsBounded K)
    (E : Ellipse) :
    LeastForSet K E ↔ EnclosesSet K E ∧ SetCertificate K E := by
  constructor
  · intro hleast
    refine ⟨hleast.1, ?_⟩
    have hKc : IsCompact (closure K) := hKb.isCompact_closure
    have hcl_enc : EnclosesSet (closure K) E := enclosesSet_closure hleast.1
    let B : Set Point := closure K ∩ {p | radiusSq (coord E p) = 1}
    have hBc : IsCompact B :=
      hKc.inter_right (isClosed_eq (by unfold radiusSq coord; fun_prop) continuous_const)
    have hc_mom : Continuous (fun p : Point => momVec (coord E p)) := by
      rw [continuous_pi_iff]; intro r; fin_cases r <;> (unfold momVec coord; fun_prop)
    let S : Set Vec5 := (fun p : Point => momVec (coord E p)) '' B
    have hSc : IsCompact S := hBc.image hc_mom
    have hslice : ∀ s ∈ S, s 3 + s 4 = 1 := by
      rintro _ ⟨p, ⟨_, hp1⟩, rfl⟩; exact hp1
    have hmem : slopeVec E ∈ coneHull5 S := by
      by_contra hnot
      obtain ⟨d, hdg, hdS⟩ := separate_point_coneHull5 hSc hslice hnot
      have ha := E.a_pos; have hb := E.b_pos
      have hP : 0 < perimeter E.a E.b :=
        lt_trans (mul_pos (by norm_num : (0 : ℝ) < 4) (lt_max_of_lt_left ha))
          (four_mul_max_lt_perimeter ha hb)
      have hdg_eq : dot5 d (slopeVec E) =
          d 3 * (E.a * axisSlope E.a E.b) + d 4 * (E.b * axisSlope E.b E.a) := by
        unfold dot5 slopeVec
        simp [Fin.sum_univ_succ]
      let η : ℝ := (-dot5 d (slopeVec E)) / (2 * perimeter E.a E.b)
      have hη : 0 < η := div_pos (by linarith) (by positivity)
      let d3' : ℝ := d 3 + η
      let d4' : ℝ := d 4 + η
      let ψ : Point → ℝ := fun y =>
        d 0 * y.1 + d 1 * y.2 + d 2 * (y.1 * y.2) + d3' * y.1 ^ 2 + d4' * y.2 ^ 2
      have hψ_slope : d3' * (E.a * axisSlope E.a E.b) + d4' * (E.b * axisSlope E.b E.a) < 0 := by
        have heul := euler_perimeter ha hb
        have hηP : η * perimeter E.a E.b = -dot5 d (slopeVec E) / 2 := by
          simp only [η]; field_simp
        have hexp : d3' * (E.a * axisSlope E.a E.b) + d4' * (E.b * axisSlope E.b E.a) =
            dot5 d (slopeVec E) + η * perimeter E.a E.b := by
          rw [hdg_eq, ← heul]; dsimp only [d3', d4']; ring
        linarith
      have hψ_bdry : ∀ p ∈ B, η ≤ ψ (coord E p) := by
        intro p hp
        have hds : 0 ≤ dot5 d (momVec (coord E p)) := hdS _ ⟨p, hp, rfl⟩
        have hd_ex : dot5 d (momVec (coord E p)) =
            d 0 * (coord E p).1 + d 1 * (coord E p).2 + d 2 * ((coord E p).1 * (coord E p).2) +
            d 3 * (coord E p).1 ^ 2 + d 4 * (coord E p).2 ^ 2 := by
          unfold dot5 momVec; simp [Fin.sum_univ_succ]; ring
        have hr1 : (coord E p).1 ^ 2 + (coord E p).2 ^ 2 = 1 := hp.2
        have hψ_ex : ψ (coord E p) = dot5 d (momVec (coord E p)) + η := by
          rw [hd_ex]; dsimp only [ψ, d3', d4']; linear_combination η * hr1
        linarith
      let Kbad : Set Point := closure K ∩ {p | ψ (coord E p) ≤ η / 2}
      have hKbad_c : IsCompact Kbad :=
        hKc.inter_right (isClosed_le (by unfold ψ coord; fun_prop) continuous_const)
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ Kbad, radiusSq (coord E p) ≤ 1 - δ := by
        by_cases hne : Kbad.Nonempty
        · obtain ⟨pm, hpm, hmax⟩ := hKbad_c.exists_isMaxOn hne
            (by unfold radiusSq coord; fun_prop :
              Continuous fun p => radiusSq (coord E p)).continuousOn
          have hlt1 : radiusSq (coord E pm) < 1 := by
            refine lt_of_le_of_ne (hcl_enc hpm.1) (fun heq => ?_)
            have hb1 := hψ_bdry pm ⟨hpm.1, heq⟩
            have hb2 : ψ (coord E pm) ≤ η / 2 := hpm.2
            linarith
          exact ⟨1 - radiusSq (coord E pm), by linarith, fun p hp => by
            have : radiusSq (coord E p) ≤ radiusSq (coord E pm) := hmax hp; linarith⟩
        · exact ⟨1 / 2, by norm_num, fun p hp => False.elim (hne ⟨p, hp⟩)⟩
      obtain ⟨δ, hδ, hKbad_rad⟩ := hδ_ex
      let h11 : ℝ := -d3' / E.a
      let h22 : ℝ := -d4' / E.b
      let h12 : ℝ := -(d 2 / (E.a + E.b))
      let H : Sym2 := unrotSym E.angle h11 h12 h22
      let wfn : Point → Point := fun y =>
        (h11 * E.a * y.1 + h12 * E.b * y.2 - d 0,
         h12 * E.a * y.1 + h22 * E.b * y.2 - d 1)
      have hw_dot : ∀ y : Point, ptDot y (wfn y) = -ψ y := by
        intro y; unfold ptDot; simp only [wfn, ψ, h11, h22, h12]
        have ha0 := ha.ne'; have hb0 := hb.ne'; have hab0 : E.a + E.b ≠ 0 := (add_pos ha hb).ne'
        field_simp; ring
      set Bw1 : ℝ := |h11| * E.a + |h12| * E.b + |d 0|
      set Bw2 : ℝ := |h12| * E.a + |h22| * E.b + |d 1|
      set Bψ : ℝ := |d 0| + |d 1| + |d 2| + |d3'| + |d4'|
      let W : ℝ := Bw1 ^ 2 + Bw2 ^ 2 + Bψ + 1
      have hBψ_nn : 0 ≤ Bψ := by dsimp only [Bψ]; positivity
      have hW : 0 < W := by dsimp only [W]; positivity
      have hw_bd : ∀ y : Point, radiusSq y ≤ 1 → radiusSq (wfn y) ≤ W ∧ |ψ y| ≤ W := by
        intro y hy
        have hy1 : |y.1| ≤ 1 := by
          unfold radiusSq at hy; rw [abs_le]; constructor <;> nlinarith only [hy, sq_nonneg y.2]
        have hy2 : |y.2| ≤ 1 := by
          unfold radiusSq at hy; rw [abs_le]; constructor <;> nlinarith only [hy, sq_nonneg y.1]
        have hw1 : |(wfn y).1| ≤ Bw1 := by
          dsimp only [wfn, Bw1]
          have c1 : |h11 * E.a * y.1| ≤ |h11| * E.a := by
            rw [abs_mul, abs_mul, abs_of_pos ha]
            exact le_trans (mul_le_mul_of_nonneg_left hy1 (by positivity)) (mul_one _).le
          have c2 : |h12 * E.b * y.2| ≤ |h12| * E.b := by
            rw [abs_mul, abs_mul, abs_of_pos hb]
            exact le_trans (mul_le_mul_of_nonneg_left hy2 (by positivity)) (mul_one _).le
          linarith [abs_sub (h11 * E.a * y.1 + h12 * E.b * y.2) (d 0),
            abs_add_le (h11 * E.a * y.1) (h12 * E.b * y.2)]
        have hw2 : |(wfn y).2| ≤ Bw2 := by
          dsimp only [wfn, Bw2]
          have c1 : |h12 * E.a * y.1| ≤ |h12| * E.a := by
            rw [abs_mul, abs_mul, abs_of_pos ha]
            exact le_trans (mul_le_mul_of_nonneg_left hy1 (by positivity)) (mul_one _).le
          have c2 : |h22 * E.b * y.2| ≤ |h22| * E.b := by
            rw [abs_mul, abs_mul, abs_of_pos hb]
            exact le_trans (mul_le_mul_of_nonneg_left hy2 (by positivity)) (mul_one _).le
          linarith [abs_sub (h12 * E.a * y.1 + h22 * E.b * y.2) (d 1),
            abs_add_le (h12 * E.a * y.1) (h22 * E.b * y.2)]
        have hs1 : (wfn y).1 ^ 2 ≤ Bw1 ^ 2 := by
          rw [← sq_abs (wfn y).1]; exact pow_le_pow_left₀ (abs_nonneg _) hw1 2
        have hs2 : (wfn y).2 ^ 2 ≤ Bw2 ^ 2 := by
          rw [← sq_abs (wfn y).2]; exact pow_le_pow_left₀ (abs_nonneg _) hw2 2
        have hrw : radiusSq (wfn y) ≤ W := by
          unfold radiusSq; dsimp only [W]; linarith
        have hψb : |ψ y| ≤ Bψ := by
          have h12y : |y.1 * y.2| ≤ 1 := by
            rw [abs_mul]
            exact le_trans (mul_le_mul hy1 hy2 (abs_nonneg _) zero_le_one) (one_mul 1).le
          have hy1s : y.1 ^ 2 ≤ 1 := by unfold radiusSq at hy; linarith [sq_nonneg y.2]
          have hy2s : y.2 ^ 2 ≤ 1 := by unfold radiusSq at hy; linarith [sq_nonneg y.1]
          have a1 : |d 0 * y.1| ≤ |d 0| := by
            rw [abs_mul]
            exact le_trans (mul_le_mul_of_nonneg_left hy1 (abs_nonneg _)) (mul_one _).le
          have a2 : |d 1 * y.2| ≤ |d 1| := by
            rw [abs_mul]
            exact le_trans (mul_le_mul_of_nonneg_left hy2 (abs_nonneg _)) (mul_one _).le
          have a3 : |d 2 * (y.1 * y.2)| ≤ |d 2| := by
            rw [abs_mul]
            exact le_trans (mul_le_mul_of_nonneg_left h12y (abs_nonneg _)) (mul_one _).le
          have a4 : |d3' * y.1 ^ 2| ≤ |d3'| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg y.1)]
            exact le_trans (mul_le_mul_of_nonneg_left hy1s (abs_nonneg _)) (mul_one _).le
          have a5 : |d4' * y.2 ^ 2| ≤ |d4'| := by
            rw [abs_mul, abs_of_nonneg (sq_nonneg y.2)]
            exact le_trans (mul_le_mul_of_nonneg_left hy2s (abs_nonneg _)) (mul_one _).le
          have b1 := abs_add_le (d 0 * y.1 + d 1 * y.2 + d 2 * (y.1 * y.2) + d3' * y.1 ^ 2)
            (d4' * y.2 ^ 2)
          have b2 := abs_add_le (d 0 * y.1 + d 1 * y.2 + d 2 * (y.1 * y.2)) (d3' * y.1 ^ 2)
          have b3 := abs_add_le (d 0 * y.1 + d 1 * y.2) (d 2 * (y.1 * y.2))
          have b4 := abs_add_le (d 0 * y.1) (d 1 * y.2)
          dsimp only [ψ, Bψ]; linarith
        exact ⟨hrw, by dsimp only [W]; linarith [sq_nonneg Bw1, sq_nonneg Bw2]⟩
      have hderiv := hasDerivAt_opPerim E h11 h12 h22
      dsimp only at hderiv
      have hderiv_val : -(h11 * E.a ^ 2 * axisSlope E.a E.b +
          h22 * E.b ^ 2 * axisSlope E.b E.a) =
          d3' * (E.a * axisSlope E.a E.b) + d4' * (E.b * axisSlope E.b E.a) := by
        simp only [h11, h22]; have ha0 := ha.ne'; have hb0 := hb.ne'; field_simp; ring
      rw [hderiv_val] at hderiv
      have hslope_lim := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
        (nhdsWithin_mono 0 (fun s (hs : 0 < s) => hs.ne'))
      have hev_per : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          opPerim (symAdd (ellipseSym E) (symSmul s H)) < perimeter E.a E.b := by
        have hev := hslope_lim.eventually (gt_mem_nhds hψ_slope)
        filter_upwards [hev, self_mem_nhdsWithin] with s hs hs_pos
        simp only [zero_add, smul_eq_mul] at hs
        have h0A : symAdd (ellipseSym E) (symSmul 0 H) = ellipseSym E := by
          unfold symAdd symSmul; refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
        rw [h0A, (ellipseSym_spectrum E).2.2.2, inv_mul_eq_div, div_lt_iff₀ hs_pos] at hs
        have : s * (d3' * (E.a * axisSlope E.a E.b) + d4' * (E.b * axisSlope E.b E.a)) < 0 :=
          mul_neg_of_pos_of_neg hs_pos hψ_slope
        linarith
      have hA_spd := (ellipseSym_spectrum E).2.2.1
      have hmin_pos : 0 < lamMin (ellipseSym E) := (isSPD_iff_lamMin_pos _).mp hA_spd
      have hc_lmin : Continuous (fun s : ℝ => lamMin (symAdd (ellipseSym E) (symSmul s H))) := by
        unfold lamMin symTr symDisc symAdd symSmul; fun_prop
      have hev_spd : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          IsSPD (symAdd (ellipseSym E) (symSmul s H)) := by
        have h0A : symAdd (ellipseSym E) (symSmul 0 H) = ellipseSym E := by
          unfold symAdd symSmul; refine Prod.ext (by simp) (Prod.ext (by simp) (by simp))
        have hev := (hc_lmin.tendsto 0).eventually (lt_mem_nhds (h0A.symm ▸ hmin_pos))
        exact (hev.filter_mono nhdsWithin_le_nhds).mono (fun s hs =>
          (isSPD_iff_lamMin_pos _).mpr hs)
      let s_cap : ℝ := min 1 (min (η / (2 * W)) (δ / (3 * W)))
      have hscap : 0 < s_cap := by positivity
      have hev_all := (hev_per.and hev_spd).and (Ioo_mem_nhdsGT hscap)
      obtain ⟨s, ⟨hper_lt, hs_spd⟩, hs0, hs_lt⟩ := (hev_all.frequently).exists
      let kvec : Point :=
        let u := unrotPt E.angle (d 0, d 1)
        let hc := symApp H E.center
        (hc.1 + u.1, hc.2 + u.2)
      let As := symAdd (ellipseSym E) (symSmul s H)
      let qs : Point := ((ellipseShift E).1 + s * kvec.1, (ellipseShift E).2 + s * kvec.2)
      obtain ⟨Fs, _, _, hFs_per, hFs_reg⟩ := exists_ellipse_of_isSPD hs_spd qs
      have hFs_enc : EnclosesSet K Fs := by
        intro p hp
        have hpcl : p ∈ closure K := subset_closure hp
        have hy : radiusSq (coord E p) ≤ 1 := hcl_enc hpcl
        rw [hFs_reg]
        let y := coord E p
        have hrot_id : rotPt E.angle (ptSub (symApp As p) qs) =
            (y.1 + s * (wfn y).1, y.2 + s * (wfn y).2) := by
          have hlin : ptSub (symApp As p) qs =
              ((ptSub (symApp (ellipseSym E) p) (ellipseShift E)).1 +
                s * ((symApp H (ptSub p E.center)).1 - (unrotPt E.angle (d 0, d 1)).1),
               (ptSub (symApp (ellipseSym E) p) (ellipseShift E)).2 +
                s * ((symApp H (ptSub p E.center)).2 - (unrotPt E.angle (d 0, d 1)).2)) := by
            simp only [As, qs, kvec]; unfold ellipseShift ptSub symApp symAdd symSmul
            ext <;> (dsimp only; ring)
          have hr_add : ∀ u v : Point,
              rotPt E.angle (u.1 + s * (v.1 - (unrotPt E.angle (d 0, d 1)).1),
              u.2 + s * (v.2 - (unrotPt E.angle (d 0, d 1)).2)) =
              ((rotPt E.angle u).1 + s * ((rotPt E.angle v).1 - d 0),
               (rotPt E.angle u).2 + s * ((rotPt E.angle v).2 - d 1)) := by
            intro u v
            have hu0 := rotPt_unrotPt E.angle (d 0, d 1)
            have h1 : (rotPt E.angle (unrotPt E.angle (d 0, d 1))).1 = d 0 :=
              congrArg Prod.fst hu0
            have h2 : (rotPt E.angle (unrotPt E.angle (d 0, d 1))).2 = d 1 :=
              congrArg Prod.snd hu0
            unfold rotPt at h1 h2 ⊢
            exact Prod.ext (by dsimp only at h1 ⊢; linear_combination -s * h1)
              (by dsimp only at h2 ⊢; linear_combination -s * h2)
          rw [hlin, hr_add, ← coord_eq_rotPt_ellipseSym]
          have hHrot := rotPt_symApp_unrotSym E.angle h11 h12 h22 (ptSub p E.center)
          have hpc : rotPt E.angle (ptSub p E.center) = (E.a * y.1, E.b * y.2) := by
            simp only [y]; unfold coord rotPt ptSub
            have ha0 := ha.ne'; have hb0 := hb.ne'
            exact Prod.ext (by dsimp only; field_simp) (by dsimp only; field_simp)
          dsimp only [H]; rw [hHrot, hpc]
          exact Prod.ext (by dsimp only [wfn, y]; ring) (by dsimp only [wfn, y]; ring)
        change radiusSq (ptSub (symApp As p) qs) ≤ 1
        rw [← radiusSq_rotPt E.angle, hrot_id]
        have hexp : radiusSq (y.1 + s * (wfn y).1, y.2 + s * (wfn y).2) =
            radiusSq y - 2 * s * ψ y + s ^ 2 * radiusSq (wfn y) := by
          have hd' := hw_dot y
          unfold ptDot at hd'; unfold radiusSq; dsimp only at hd' ⊢
          linear_combination 2 * s * hd'
        rw [hexp]
        have ⟨hwW, hψW⟩ := hw_bd y hy
        have hs1 : s ≤ 1 := le_trans hs_lt.le (min_le_left _ _)
        have hsη : s < η / (2 * W) :=
          lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_left _ _))
        have hsδ : s < δ / (3 * W) :=
          lt_of_lt_of_le hs_lt (le_trans (min_le_right _ _) (min_le_right _ _))
        by_cases hgood : ψ y ≤ η / 2
        · have hrad : radiusSq y ≤ 1 - δ := hKbad_rad p ⟨hpcl, hgood⟩
          have h3 : s * (3 * W) < δ :=
            (lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3) hW)).mp hsδ
          have hs_sq_le : s ^ 2 ≤ s := by
            calc s ^ 2 = s * s := sq s
              _ ≤ s * 1 := mul_le_mul_of_nonneg_left hs1 hs0.le
              _ = s := mul_one s
          have hs2 : s ^ 2 * radiusSq (wfn y) ≤ s * W :=
            le_trans (mul_le_mul_of_nonneg_left hwW (sq_nonneg s))
              (mul_le_mul_of_nonneg_right hs_sq_le hW.le)
          have h2ψ : -2 * s * ψ y ≤ 2 * s * W := by
            have hneg : -ψ y ≤ W := neg_le_iff_add_nonneg.mpr (by linarith [(abs_le.mp hψW).1])
            have hm := mul_le_mul_of_nonneg_left hneg (mul_nonneg zero_le_two hs0.le)
            linarith [show 2 * s * -ψ y = -2 * s * ψ y by ring]
          linarith
        · push Not at hgood
          have h2 : s * W < η / 2 := by
            have := (lt_div_iff₀ (mul_pos two_pos hW)).mp hsη; linarith
          have hs2 : s ^ 2 * radiusSq (wfn y) ≤ s * (η / 2) := by
            calc s ^ 2 * radiusSq (wfn y) ≤ s ^ 2 * W :=
                  mul_le_mul_of_nonneg_left hwW (sq_nonneg s)
              _ = s * (s * W) := by ring
              _ ≤ s * (η / 2) := mul_le_mul_of_nonneg_left h2.le hs0.le
          have h2ψ : s * η < 2 * s * ψ y := by
            have hm := mul_lt_mul_of_pos_left hgood (mul_pos two_pos hs0)
            linarith only [hm, show 2 * s * (η / 2) = s * η by ring]
          have hsη_pos : 0 < s * η := mul_pos hs0 hη
          have hy1 : radiusSq y ≤ 1 := hy
          linarith only [hy1, hs2, h2ψ, hsη_pos]
      have hge := hleast.2 Fs hFs_enc
      rw [hFs_per] at hge; linarith
    obtain ⟨m, qv, μ, hm, hqvS, hμ_pos, hsum⟩ := caratheodory_cone5 hmem
    have hex_p : ∀ j : Fin m, ∃ p : Point, p ∈ B ∧ momVec (coord E p) = qv j :=
      fun j => hqvS j
    choose pv hpvB hpv_eq using hex_p
    have hmom : ∀ r : Fin 5, (∑ j : Fin m, μ j * momVec (coord E (pv j)) r) = slopeVec E r := by
      intro r; simp_rw [hpv_eq]; exact (congrFun hsum r).symm
    refine ⟨m, pv, μ, hm, fun j => (hpvB j).1, fun j => (hpvB j).2, hμ_pos,
      hmom 0, hmom 1, ?_, hmom 3, hmom 4⟩
    simpa only [momVec, slopeVec, mul_assoc] using hmom 2
  · rintro ⟨henc, m, pv, μ, _, hpcl, hprad, hμ, hm0, hm1, hm2, hm3, hm4⟩
    refine ⟨henc, fun F hF => ?_⟩
    have hFcl : EnclosesSet (closure K) F := enclosesSet_closure hF
    let e1 : Point := (Real.cos E.angle, Real.sin E.angle)
    let e2 : Point := (-Real.sin E.angle, Real.cos E.angle)
    let H : Sym2 := symSub (ellipseSym F) (ellipseSym E)
    let h11 : ℝ := symQuad H e1
    let h12 : ℝ := ptDot e1 (symApp H e2)
    let h22 : ℝ := symQuad H e2
    have hH : H = unrotSym E.angle h11 h12 h22 := rotPt_symApp_eq E.angle H
    let ktilde : Point := rotPt E.angle
      (ptSub (ptSub (ellipseShift F) (ellipseShift E)) (symApp H E.center))
    have hsubg := opPerim_subgradient_le E F
    change -(h11 * E.a ^ 2 * axisSlope E.a E.b + h22 * E.b ^ 2 * axisSlope E.b E.a) ≤
      perimeter F.a F.b - perimeter E.a E.b at hsubg
    have hpt : ∀ j : Fin m,
        let y := coord E (pv j)
        h11 * E.a * y.1 ^ 2 + h22 * E.b * y.2 ^ 2 + h12 * (E.a + E.b) * (y.1 * y.2) -
          ktilde.1 * y.1 - ktilde.2 * y.2 ≤ 0 := by
      intro j y
      have hFj : radiusSq (coord F (pv j)) ≤ 1 := hFcl (hpcl j)
      rw [radiusSq_coord_eq_sym, ← radiusSq_rotPt E.angle] at hFj
      let w : Point :=
        (h11 * E.a * y.1 + h12 * E.b * y.2 - ktilde.1,
         h12 * E.a * y.1 + h22 * E.b * y.2 - ktilde.2)
      have hid : rotPt E.angle (ptSub (symApp (ellipseSym F) (pv j)) (ellipseShift F)) =
          (y.1 + w.1, y.2 + w.2) := by
        have hsplit : ptSub (symApp (ellipseSym F) (pv j)) (ellipseShift F) =
            ((ptSub (symApp (ellipseSym E) (pv j)) (ellipseShift E)).1 +
              (symApp H (ptSub (pv j) E.center)).1 -
              (ptSub (ptSub (ellipseShift F) (ellipseShift E)) (symApp H E.center)).1,
             (ptSub (symApp (ellipseSym E) (pv j)) (ellipseShift E)).2 +
              (symApp H (ptSub (pv j) E.center)).2 -
              (ptSub (ptSub (ellipseShift F) (ellipseShift E)) (symApp H E.center)).2) := by
          simp only [H]; unfold ptSub symApp symSub; ext <;> (dsimp only; ring)
        have hr_lin : ∀ a b c : Point,
            rotPt E.angle (a.1 + b.1 - c.1, a.2 + b.2 - c.2) =
            ((rotPt E.angle a).1 + (rotPt E.angle b).1 - (rotPt E.angle c).1,
             (rotPt E.angle a).2 + (rotPt E.angle b).2 - (rotPt E.angle c).2) := by
          intro a b c; unfold rotPt; ext <;> (dsimp only; ring)
        rw [hsplit, hr_lin, ← coord_eq_rotPt_ellipseSym]
        have hpc : rotPt E.angle (ptSub (pv j) E.center) = (E.a * y.1, E.b * y.2) := by
          simp only [y]; unfold coord rotPt ptSub
          have ha0 := E.a_pos.ne'; have hb0 := E.b_pos.ne'
          ext <;> (dsimp only; field_simp)
        have hHr : rotPt E.angle (symApp H (ptSub (pv j) E.center)) =
            (h11 * (E.a * y.1) + h12 * (E.b * y.2), h12 * (E.a * y.1) + h22 * (E.b * y.2)) := by
          conv_lhs => rw [hH]
          rw [rotPt_symApp_unrotSym, hpc]
        rw [hHr]; simp only [y, w, ktilde]; ext <;> (dsimp only; ring)
      rw [hid] at hFj
      have hy1 : radiusSq y = 1 := hprad j
      have hwnn : 0 ≤ radiusSq w := by unfold radiusSq; positivity
      have hexp : radiusSq (y.1 + w.1, y.2 + w.2) = 1 + 2 * ptDot y w + radiusSq w := by
        rw [← hy1]; unfold radiusSq ptDot; dsimp only; ring
      have hdw : ptDot y w ≤ 0 := by linarith
      have hd_eq : ptDot y w = h11 * E.a * y.1 ^ 2 + h22 * E.b * y.2 ^ 2 +
          h12 * (E.a + E.b) * (y.1 * y.2) - ktilde.1 * y.1 - ktilde.2 * y.2 := by
        unfold ptDot; simp only [w]; ring
      linarith
    have hsum_le : (∑ j : Fin m, μ j *
        (h11 * E.a * (coord E (pv j)).1 ^ 2 + h22 * E.b * (coord E (pv j)).2 ^ 2 +
          h12 * (E.a + E.b) * ((coord E (pv j)).1 * (coord E (pv j)).2) -
          ktilde.1 * (coord E (pv j)).1 - ktilde.2 * (coord E (pv j)).2)) ≤ 0 :=
      Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hμ j).le (hpt j))
    have hsum_eq : (∑ j : Fin m, μ j *
        (h11 * E.a * (coord E (pv j)).1 ^ 2 + h22 * E.b * (coord E (pv j)).2 ^ 2 +
          h12 * (E.a + E.b) * ((coord E (pv j)).1 * (coord E (pv j)).2) -
          ktilde.1 * (coord E (pv j)).1 - ktilde.2 * (coord E (pv j)).2)) =
        h11 * E.a ^ 2 * axisSlope E.a E.b + h22 * E.b ^ 2 * axisSlope E.b E.a := by
      have hrw : ∀ j : Fin m, μ j *
          (h11 * E.a * (coord E (pv j)).1 ^ 2 + h22 * E.b * (coord E (pv j)).2 ^ 2 +
            h12 * (E.a + E.b) * ((coord E (pv j)).1 * (coord E (pv j)).2) -
            ktilde.1 * (coord E (pv j)).1 - ktilde.2 * (coord E (pv j)).2) =
          h11 * E.a * (μ j * (coord E (pv j)).1 ^ 2) +
          h22 * E.b * (μ j * (coord E (pv j)).2 ^ 2) +
          h12 * (E.a + E.b) * (μ j * (coord E (pv j)).1 * (coord E (pv j)).2) -
          ktilde.1 * (μ j * (coord E (pv j)).1) -
          ktilde.2 * (μ j * (coord E (pv j)).2) := fun j => by ring
      simp_rw [hrw, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hm0, hm1, hm2, hm3, hm4]
      ring
    linarith

private lemma triangle_set_eq (v : Triangle) :
    Set.range v = ({v 0, v 1, v 2} : Set Point) := by
  ext p; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

private lemma triangle_set_finite (v : Triangle) : (Set.range v).Finite :=
  Set.finite_range v

private lemma least_iff_leastForSet_range (v : Triangle) (E : Ellipse) :
    Least v E ↔ LeastForSet (Set.range v) E := by
  have henc : ∀ F : Ellipse, Encloses v F ↔ EnclosesSet (Set.range v) F := fun F =>
    ⟨fun h _ ⟨i, hi⟩ => hi ▸ h i, fun h i => h ⟨i, rfl⟩⟩
  simp only [Least, LeastForSet, henc]

private lemma certificate_iff_setCertificate_range (v : Triangle) (E : Ellipse) :
    Certificate v E ↔ SetCertificate (Set.range v) E := by
  have hcl : closure (Set.range v) = Set.range v :=
    (triangle_set_finite v).isClosed.closure_eq
  constructor
  · rintro ⟨μ, hμ_nn, hcomp, hm0, hm1, hm2, hm3, hm4⟩
    let P : Finset (Fin 3) := Finset.univ.filter (fun i => 0 < μ i)
    let m : ℕ := Fintype.card {i // i ∈ P}
    let e : Fin m ≃ {i // i ∈ P} := (Fintype.equivFin {i // i ∈ P}).symm
    let pv : Fin m → Point := fun j => v (e j).1
    let w : Fin m → ℝ := fun j => μ (e j).1
    have hm_le : m ≤ 5 := by
      have : m = P.card := Fintype.card_coe P
      have h3 : P.card ≤ 3 := by simpa using Finset.card_le_univ P
      omega
    have hsum_eq : ∀ f : Point → ℝ, (∑ j : Fin m, w j * f (coord E (pv j))) =
        ∑ i : Fin 3, μ i * f (coord E (v i)) := by
      intro f
      have h1 : (∑ j : Fin m, w j * f (coord E (pv j))) =
          ∑ x : {i // i ∈ P}, μ x.1 * f (coord E (v x.1)) :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [h1, Finset.univ_eq_attach, Finset.sum_attach P (fun i => μ i * f (coord E (v i))),
        Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h : 0 < μ i
      · simp [h]
      · have h0 : μ i = 0 := le_antisymm (le_of_not_gt h) (hμ_nn i)
        simp [h0]
    refine ⟨m, pv, w, hm_le,
      fun j => by rw [hcl]; exact ⟨(e j).1, rfl⟩,
      fun j => ?_,
      fun j => (Finset.mem_filter.mp (e j).2).2,
      (hsum_eq Prod.fst).trans hm0,
      (hsum_eq Prod.snd).trans hm1,
      ?_,
      (hsum_eq (fun y => y.1 ^ 2)).trans hm3,
      (hsum_eq (fun y => y.2 ^ 2)).trans hm4⟩
    · have hjpos : 0 < μ (e j).1 := (Finset.mem_filter.mp (e j).2).2
      have hc := hcomp (e j).1
      rcases mul_eq_zero.mp hc with h0 | hr
      · linarith
      · linarith
    · have := hsum_eq (fun y => y.1 * y.2)
      simp only [← mul_assoc] at this
      exact this.trans hm2
  · rintro ⟨m, pv, w, _, hpv, hprad, hw, hm0, hm1, hm2, hm3, hm4⟩
    rw [hcl] at hpv
    choose idx hidx using hpv
    let μ : Fin 3 → ℝ := fun i => ∑ j ∈ Finset.univ.filter (fun j : Fin m => idx j = i), w j
    have hfib : ∀ f : Point → ℝ, (∑ i : Fin 3, μ i * f (coord E (v i))) =
        ∑ j : Fin m, w j * f (coord E (pv j)) := by
      intro f
      have h1 : (∑ i : Fin 3, μ i * f (coord E (v i))) =
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin m => idx j = i),
            w j * f (coord E (pv j)) :=
        Finset.sum_congr rfl (fun i _ => by
          simp only [μ, Finset.sum_mul]
          exact Finset.sum_congr rfl (fun j hj => by
            rw [← (Finset.mem_filter.mp hj).2, hidx j]))
      rw [h1]
      exact Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_univ (idx j))
        (fun j => w j * f (coord E (pv j)))
    refine ⟨μ, fun i => Finset.sum_nonneg (fun j _ => (hw j).le), ?_,
      (hfib Prod.fst).trans hm0, (hfib Prod.snd).trans hm1, ?_,
      (hfib (fun y => y.1 ^ 2)).trans hm3, (hfib (fun y => y.2 ^ 2)).trans hm4⟩
    · intro i
      simp only [μ, Finset.sum_mul]
      refine Finset.sum_eq_zero (fun j hj => ?_)
      have hi : v i = pv j := (Finset.mem_filter.mp hj).2 ▸ (hidx j)
      rw [hi, hprad j, sub_self, mul_zero]
    · have ha : (∑ i : Fin 3, μ i * (coord E (v i)).1 * (coord E (v i)).2) =
          ∑ i : Fin 3, μ i * ((coord E (v i)).1 * (coord E (v i)).2) :=
        Finset.sum_congr rfl (fun _ _ => mul_assoc _ _ _)
      rw [ha, hfib (fun y => y.1 * y.2)]
      simpa only [mul_assoc] using hm2

/-- Strict positivity of any three balanced weights whose second moment is positive definite,
together with boundary contact, Euler sum, and uniqueness. -/
private lemma balanced_weights_pos {y : Fin 3 → Point} {μ : Fin 3 → ℝ} {m11 m22 : ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (hm11 : 0 < m11) (hm22 : 0 < m22)
    (hx : (∑ i, μ i * (y i).1) = 0) (hy : (∑ i, μ i * (y i).2) = 0)
    (hxy : (∑ i, μ i * (y i).1 * (y i).2) = 0)
    (hxx : (∑ i, μ i * (y i).1 ^ 2) = m11) (hyy : (∑ i, μ i * (y i).2 ^ 2) = m22) :
    ∀ i, 0 < μ i := by
  have hdet_pos : 0 < (∑ i, μ i * (y i).1 ^ 2) * (∑ i, μ i * (y i).2 ^ 2) -
      (∑ i, μ i * (y i).1 * (y i).2) ^ 2 := by
    rw [hxx, hyy, hxy]; nlinarith
  have hdet_id : (∑ i, μ i * (y i).1 ^ 2) * (∑ i, μ i * (y i).2 ^ 2) -
      (∑ i, μ i * (y i).1 * (y i).2) ^ 2 =
      μ 0 * μ 1 * ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) ^ 2 +
      μ 1 * μ 2 * ((y 1).1 * (y 2).2 - (y 1).2 * (y 2).1) ^ 2 +
      μ 2 * μ 0 * ((y 2).1 * (y 0).2 - (y 2).2 * (y 0).1) ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  rw [hdet_id] at hdet_pos
  simp only [Fin.sum_univ_three] at hx hy
  intro i
  fin_cases i
  · refine lt_of_le_of_ne (hμ 0) (fun h0 => ?_)
    have h0' : μ 0 = 0 := h0.symm
    have hcr : μ 1 * μ 2 * ((y 1).1 * (y 2).2 - (y 1).2 * (y 2).1) = 0 := by
      linear_combination μ 2 * (y 2).2 * hx - μ 2 * (y 2).1 * hy -
        μ 2 * ((y 0).1 * (y 2).2 - (y 0).2 * (y 2).1) * h0'
    have hsq : μ 1 * μ 2 * ((y 1).1 * (y 2).2 - (y 1).2 * (y 2).1) ^ 2 = 0 := by
      linear_combination ((y 1).1 * (y 2).2 - (y 1).2 * (y 2).1) * hcr
    rw [h0', hsq] at hdet_pos; norm_num at hdet_pos
  · refine lt_of_le_of_ne (hμ 1) (fun h0 => ?_)
    have h0' : μ 1 = 0 := h0.symm
    have hcr : μ 2 * μ 0 * ((y 2).1 * (y 0).2 - (y 2).2 * (y 0).1) = 0 := by
      linear_combination μ 0 * (y 0).2 * hx - μ 0 * (y 0).1 * hy -
        μ 0 * ((y 1).1 * (y 0).2 - (y 1).2 * (y 0).1) * h0'
    have hsq : μ 2 * μ 0 * ((y 2).1 * (y 0).2 - (y 2).2 * (y 0).1) ^ 2 = 0 := by
      linear_combination ((y 2).1 * (y 0).2 - (y 2).2 * (y 0).1) * hcr
    rw [h0', hsq] at hdet_pos; norm_num at hdet_pos
  · refine lt_of_le_of_ne (hμ 2) (fun h0 => ?_)
    have h0' : μ 2 = 0 := h0.symm
    have hcr : μ 0 * μ 1 * ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) = 0 := by
      linear_combination μ 1 * (y 1).2 * hx - μ 1 * (y 1).1 * hy -
        μ 1 * ((y 2).1 * (y 1).2 - (y 2).2 * (y 1).1) * h0'
    have hsq : μ 0 * μ 1 * ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) ^ 2 = 0 := by
      linear_combination ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) * hcr
    rw [h0', hsq] at hdet_pos; norm_num at hdet_pos

private lemma noncollinear_coord {v : Triangle} (hv : Noncollinear v) (E : Ellipse) :
    Noncollinear (fun i => coord E (v i)) := by
  unfold Noncollinear at *
  intro heq
  apply hv
  have hdet : (((coord E (v 1)).1 - (coord E (v 0)).1) * ((coord E (v 2)).2 - (coord E (v 0)).2) -
      ((coord E (v 1)).2 - (coord E (v 0)).2) * ((coord E (v 2)).1 - (coord E (v 0)).1)) =
      (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
        ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) / (E.a * E.b) := by
    have hc := Real.cos_sq_add_sin_sq E.angle
    unfold coord; dsimp only
    have ha0 := E.a_pos.ne'; have hb0 := E.b_pos.ne'
    field_simp
    linear_combination (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
      ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) * hc
  have h0 : (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
      ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) / (E.a * E.b) = 0 := by
    rw [← hdet]; linarith
  rw [div_eq_zero_iff] at h0
  rcases h0 with h | hab
  · linarith
  · exfalso; exact (mul_pos E.a_pos E.b_pos).ne' hab

private lemma certificate_pos_contact_sum_unique {v : Triangle} (hv : Noncollinear v)
    (E : Ellipse) {μ : Fin 3 → ℝ}
    (hμ : ∀ i, 0 ≤ μ i)
    (hcomp : ∀ i, μ i * (radiusSq (coord E (v i)) - 1) = 0)
    (hm0 : (∑ i, μ i * (coord E (v i)).1) = 0)
    (hm1 : (∑ i, μ i * (coord E (v i)).2) = 0)
    (hm2 : (∑ i, μ i * (coord E (v i)).1 * (coord E (v i)).2) = 0)
    (hm3 : (∑ i, μ i * (coord E (v i)).1 ^ 2) = E.a * axisSlope E.a E.b)
    (hm4 : (∑ i, μ i * (coord E (v i)).2 ^ 2) = E.b * axisSlope E.b E.a) :
    (∀ i, 0 < μ i) ∧
    (∀ i, radiusSq (coord E (v i)) = 1) ∧
    (∑ i, μ i) = perimeter E.a E.b := by
  have hpos : ∀ i, 0 < μ i := balanced_weights_pos hμ
    (mul_pos E.a_pos (axisSlope_pos E.a_pos E.b_pos))
    (mul_pos E.b_pos (axisSlope_pos E.b_pos E.a_pos)) hm0 hm1 hm2 hm3 hm4
  have hrad : ∀ i, radiusSq (coord E (v i)) = 1 := by
    intro i
    rcases mul_eq_zero.mp (hcomp i) with h0 | hr
    · linarith [hpos i]
    · linarith
  have hsum : (∑ i, μ i) = perimeter E.a E.b := by
    calc (∑ i, μ i) = ∑ i, μ i * radiusSq (coord E (v i)) :=
          Finset.sum_congr rfl (fun i _ => by rw [hrad i, mul_one])
      _ = (∑ i, μ i * (coord E (v i)).1 ^ 2) + (∑ i, μ i * (coord E (v i)).2 ^ 2) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun i _ => by unfold radiusSq; ring)
      _ = perimeter E.a E.b := by rw [hm3, hm4, euler_perimeter E.a_pos E.b_pos]
  have _ := hv
  exact ⟨hpos, hrad, hsum⟩

/-- Complete resolution of the primary characterization in MathOverflow 429112: for every
noncollinear planar triangle `v`, a least-perimeter enclosing ellipse exists, its filled region is
unique, optimality (including for circles `a = b`) is equivalent to enclosure plus the five-moment
contact certificate, and every least-perimeter enclosing ellipse circumscribes all three vertices.
-/
theorem mathoverflow_429112 : ∀ v : Triangle, Noncollinear v →
    (∃ E : Ellipse, Least v E ∧ ∀ F : Ellipse, Least v F → region F = region E) ∧
    (∀ E : Ellipse, Least v E ↔ Encloses v E ∧ Certificate v E) ∧
    (∀ E : Ellipse, Least v E → ∀ i, radiusSq (coord E (v i)) = 1) := by
  intro v hv
  have hKb : Bornology.IsBounded (Set.range v) := (triangle_set_finite v).isBounded
  have hiff : ∀ E : Ellipse, Least v E ↔ Encloses v E ∧ Certificate v E := by
    intro E
    rw [least_iff_leastForSet_range, leastForSet_iff_setCertificate hKb,
      certificate_iff_setCertificate_range]
    have henc_iff : EnclosesSet (Set.range v) E ↔ Encloses v E :=
      ⟨fun h i => h ⟨i, rfl⟩, fun h _ ⟨i, hi⟩ => hi ▸ h i⟩
    exact and_congr_left' henc_iff
  refine ⟨?_, hiff, ?_⟩
  · obtain ⟨E, hE, huniq⟩ := exists_unique_leastForSet hKb hv (fun i => ⟨i, rfl⟩)
    exact ⟨E, (least_iff_leastForSet_range v E).mpr hE,
      fun F hF => huniq F ((least_iff_leastForSet_range v F).mp hF)⟩
  · intro E hE
    obtain ⟨_, μ, hμ, hcomp, hm0, hm1, hm2, hm3, hm4⟩ := (hiff E).mp hE
    exact (certificate_pos_contact_sum_unique hv E hμ hcomp hm0 hm1 hm2 hm3 hm4).2.1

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
  obtain ⟨⟨E0, _, huniq0⟩, hiff, _⟩ := mathoverflow_429112 v hv
  obtain ⟨_, μ, hμ, hcomp, hm0, hm1, hm2, hm3, hm4⟩ := (hiff E).mp hE
  obtain ⟨hpos, _, hsum⟩ := certificate_pos_contact_sum_unique hv E hμ hcomp hm0 hm1 hm2 hm3 hm4
  refine ⟨⟨μ, ⟨hpos, hsum, hm0, hm1, hm2, hm3, hm4⟩, ?_⟩, fun F hF => ?_⟩
  · rintro ν ⟨_, hν_sum, hν0, hν1, _, _, _⟩
    let y := fun i => coord E (v i)
    have hnc : Noncollinear y := noncollinear_coord hv E
    unfold Noncollinear at hnc
    have hd_sum : (ν 0 - μ 0) + (ν 1 - μ 1) + (ν 2 - μ 2) = 0 := by
      simp only [Fin.sum_univ_three] at hsum hν_sum; linarith
    have hd_x : (ν 0 - μ 0) * (y 0).1 + (ν 1 - μ 1) * (y 1).1 + (ν 2 - μ 2) * (y 2).1 = 0 := by
      change (∑ i, μ i * (y i).1) = 0 at hm0
      change (∑ i, ν i * (y i).1) = 0 at hν0
      simp only [Fin.sum_univ_three] at hm0 hν0; linarith
    have hd_y : (ν 0 - μ 0) * (y 0).2 + (ν 1 - μ 1) * (y 1).2 + (ν 2 - μ 2) * (y 2).2 = 0 := by
      change (∑ i, μ i * (y i).2) = 0 at hm1
      change (∑ i, ν i * (y i).2) = 0 at hν1
      simp only [Fin.sum_univ_three] at hm1 hν1; linarith
    have hdet : ((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
        ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1) ≠ 0 := sub_ne_zero.mpr hnc
    have h1 : (ν 1 - μ 1) * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
        ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) = 0 := by
      linear_combination ((y 2).2 - (y 0).2) * hd_x - ((y 2).1 - (y 0).1) * hd_y +
        ((y 0).2 * (y 2).1 - (y 0).1 * (y 2).2) * hd_sum
    have h2 : (ν 2 - μ 2) * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
        ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) = 0 := by
      linear_combination -((y 1).2 - (y 0).2) * hd_x + ((y 1).1 - (y 0).1) * hd_y +
        ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) * hd_sum
    have hd1 : ν 1 - μ 1 = 0 := (mul_eq_zero.mp h1).resolve_right hdet
    have hd2 : ν 2 - μ 2 = 0 := (mul_eq_zero.mp h2).resolve_right hdet
    have hd0 : ν 0 - μ 0 = 0 := by linarith
    ext i; fin_cases i
    · exact sub_eq_zero.mp hd0
    · exact sub_eq_zero.mp hd1
    · exact sub_eq_zero.mp hd2
  · exact center_and_axes_eq_of_region_eq ((huniq0 F hF).trans (huniq0 E hE).symm)

/-- Extension to arbitrary bounded planar sets containing three noncollinear points: existence,
filled-region uniqueness, and exact equivalence with a Caratheodory contact certificate of at most
five boundary contact points from `closure K`. -/
theorem least_perimeter_ellipse_for_set (K : Set Point) (hKb : Bornology.IsBounded K)
    (hnondeg : ∃ v : Triangle, Noncollinear v ∧ ∀ i, v i ∈ K) :
    (∃ E : Ellipse, LeastForSet K E ∧
      ∀ F : Ellipse, LeastForSet K F → region F = region E) ∧
    (∀ E : Ellipse, LeastForSet K E ↔ EnclosesSet K E ∧ SetCertificate K E) := by
  obtain ⟨v, hv, hvK⟩ := hnondeg
  exact ⟨exists_unique_leastForSet hKb hv hvK, leastForSet_iff_setCertificate hKb⟩

/-! ### Section 5: Acute unit-circle moduli and unique inverse `virialRatio` reconstruction -/

private lemma det_affine_unrot (c : Point) (θ a b : ℝ) (y : Fin 3 → Point) :
    let v : Triangle := fun i =>
      (c.1 + Real.cos θ * (a * (y i).1) - Real.sin θ * (b * (y i).2),
       c.2 + Real.sin θ * (a * (y i).1) + Real.cos θ * (b * (y i).2))
    ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
      ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1) =
    a * b * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
      ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) := by
  intro v; dsimp only [v]
  linear_combination a * b * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
    ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) * Real.cos_sq_add_sin_sq θ

private lemma acute_angle_moduli_inverse :
    ∀ (y : Fin 3 → Point) (w : Fin 3 → ℝ),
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
        Noncollinear v ∧ (∀ i, coord E (v i) = y i) ∧ Least v E := by
  intro y w hncy hy hw hm0 hm1 hm2
  let M1 : ℝ := ∑ i, w i * (y i).1 ^ 2
  let M2 : ℝ := ∑ i, w i * (y i).2 ^ 2
  have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have hM2_nn : 0 ≤ M2 := Finset.sum_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
  have hcr01 : (y 0).1 * (y 1).2 - (y 0).2 * (y 1).1 ≠ 0 := by
    intro h0
    apply hncy
    have hbx := hm0; have hby := hm1
    simp only [Fin.sum_univ_three] at hbx hby
    have : w 2 * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
        ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) = 0 := by
      linear_combination -((y 1).2 - (y 0).2) * hbx + ((y 1).1 - (y 0).1) * hby +
        (w 0 + w 1 + w 2) * h0
    linarith [(mul_eq_zero.mp this).resolve_left (hw 2).ne']
  have hdet_pos : 0 < M1 * M2 := by
    have hid : M1 * M2 - (∑ i, w i * (y i).1 * (y i).2) ^ 2 =
        w 0 * w 1 * ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) ^ 2 +
        w 1 * w 2 * ((y 1).1 * (y 2).2 - (y 1).2 * (y 2).1) ^ 2 +
        w 2 * w 0 * ((y 2).1 * (y 0).2 - (y 2).2 * (y 0).1) ^ 2 := by
      simp only [M1, M2, Fin.sum_univ_three]; ring
    rw [hm2] at hid
    have h1 : 0 < w 0 * w 1 * ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) ^ 2 :=
      mul_pos (mul_pos (hw 0) (hw 1)) (sq_pos_of_ne_zero hcr01)
    have h2 : 0 ≤ w 1 * w 2 * ((y 1).1 * (y 2).2 - (y 1).2 * (y 2).1) ^ 2 :=
      mul_nonneg (mul_nonneg (hw 1).le (hw 2).le) (sq_nonneg _)
    have h3 : 0 ≤ w 2 * w 0 * ((y 2).1 * (y 0).2 - (y 2).2 * (y 0).1) ^ 2 :=
      mul_nonneg (mul_nonneg (hw 2).le (hw 0).le) (sq_nonneg _)
    linarith
  have hM1 : 0 < M1 := by nlinarith only [hdet_pos, hM1_nn, hM2_nn]
  have hM2 : 0 < M2 := by nlinarith only [hdet_pos, hM1_nn, hM2_nn]
  obtain ⟨r, hr_pos, hr_eq⟩ := bijOn_virialRatio.2.2 (div_pos hM1 hM2)
  change 0 < r at hr_pos
  refine ⟨hM1, hM2, r, ⟨hr_pos, ?_⟩, ?_⟩
  · intro c θ b hb _ a E v
    have hcoord : ∀ i, coord E (v i) = y i := by
      intro i
      have hc := Real.cos_sq_add_sin_sq θ
      have ha0 : a ≠ 0 := (mul_pos hb hr_pos).ne'
      have hb0 : b ≠ 0 := hb.ne'
      unfold coord; simp only [E, v]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [div_eq_iff ha0]; dsimp only [a]; linear_combination (y i).1 * (b * r) * hc
      · dsimp only
        rw [div_eq_iff hb0]; dsimp only [a]; linear_combination (y i).2 * b * hc
    have hncv : Noncollinear v := by
      intro heq; apply hncy
      have h1 : ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
          ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1) =
          a * b * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
            ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) :=
        det_affine_unrot c θ a b y
      have h0 : a * b * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
          ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) = 0 :=
        h1.symm.trans (sub_eq_zero.mpr heq)
      have hab_ne : a * b ≠ 0 := mul_ne_zero (mul_pos hb hr_pos).ne' hb.ne'
      have hd0 : ((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
          ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1) = 0 :=
        (mul_eq_zero.mp h0).resolve_left hab_ne
      exact sub_eq_zero.mp hd0
    have henc : Encloses v E := fun i => by
      change radiusSq (coord E (v i)) ≤ 1; rw [hcoord i, hy i]
    have hleast : Least v E := by
      rw [(mathoverflow_429112 v hncv).2.1]
      refine ⟨henc, ?_⟩
      let κ : ℝ := (b * axisSlope b a) / M2
      have hκ : 0 < κ := div_pos (mul_pos hb (axisSlope_pos hb (mul_pos hb hr_pos))) hM2
      refine ⟨fun i => κ * w i, fun i => (mul_pos hκ (hw i)).le, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i; dsimp only; rw [hcoord i, hy i, sub_self, mul_zero]
      · dsimp only; simp_rw [hcoord, mul_assoc, ← Finset.mul_sum, hm0, mul_zero]
      · dsimp only; simp_rw [hcoord, mul_assoc, ← Finset.mul_sum, hm1, mul_zero]
      · dsimp only
        have : (∑ i, κ * w i * (coord E (v i)).1 * (coord E (v i)).2) =
            κ * ∑ i, w i * (y i).1 * (y i).2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [hcoord i]; ring)
        rw [this, hm2, mul_zero]
      · dsimp only
        have hsum1 : (∑ i, κ * w i * (coord E (v i)).1 ^ 2) = κ * M1 := by
          simp only [M1, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [hcoord i]; ring)
        rw [hsum1]
        have hs1 : axisSlope a b = axisSlope r 1 := by
          simpa [a] using axisSlope_homog hb hr_pos zero_lt_one
        have hs2 : axisSlope b a = axisSlope 1 r := by
          simpa [a] using axisSlope_homog hb zero_lt_one hr_pos
        simp only [κ, E, hs1, hs2]
        have hM1_eq : M1 = virialRatio r * M2 := by
          rw [hr_eq, div_mul_cancel₀ _ hM2.ne']
        rw [hM1_eq]; unfold virialRatio
        have hM20 := hM2.ne'
        have hsb0 := (axisSlope_pos zero_lt_one hr_pos).ne'
        simp only [a]; field_simp
      · dsimp only
        have hsum2 : (∑ i, κ * w i * (coord E (v i)).2 ^ 2) = κ * M2 := by
          simp only [M2, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [hcoord i]; ring)
        rw [hsum2]; simp only [κ, E]; exact div_mul_cancel₀ _ hM2.ne'
    exact ⟨hncv, hcoord, hleast⟩
  · rintro r' ⟨hr'_pos, hspec⟩
    obtain ⟨hncv, hcoord, hleast⟩ := hspec (0, 0) 0 1 zero_lt_one hr'_pos
    let E' : Ellipse := ⟨(0, 0), 0, 1 * r', 1, mul_pos zero_lt_one hr'_pos, zero_lt_one⟩
    let v' : Triangle := fun i =>
      (((0 : ℝ), (0 : ℝ)).1 + Real.cos 0 * ((1 * r') * (y i).1) - Real.sin 0 * (1 * (y i).2),
       ((0 : ℝ), (0 : ℝ)).2 + Real.sin 0 * ((1 * r') * (y i).1) + Real.cos 0 * (1 * (y i).2))
    have hc' : ∀ i : Fin 3, coord E' (v' i) = y i := hcoord
    obtain ⟨_, μ, hμ, _, g0, g1, g2, g3, g4⟩ :=
      ((mathoverflow_429112 v' hncv).2.1 E').mp hleast
    have g0' : (∑ i, μ i * (y i).1) = 0 := by
      simpa only [hc'] using (g0 : (∑ i, μ i * (coord E' (v' i)).1) = 0)
    have g1' : (∑ i, μ i * (y i).2) = 0 := by
      simpa only [hc'] using (g1 : (∑ i, μ i * (coord E' (v' i)).2) = 0)
    have g2' : (∑ i, μ i * (y i).1 * (y i).2) = 0 := by
      simpa only [hc'] using (g2 : (∑ i, μ i * (coord E' (v' i)).1 * (coord E' (v' i)).2) = 0)
    have g3' : (∑ i, μ i * (y i).1 ^ 2) = E'.a * axisSlope E'.a E'.b := by
      simpa only [hc'] using (g3 : (∑ i, μ i * (coord E' (v' i)).1 ^ 2) = _)
    have g4' : (∑ i, μ i * (y i).2 ^ 2) = E'.b * axisSlope E'.b E'.a := by
      simpa only [hc'] using (g4 : (∑ i, μ i * (coord E' (v' i)).2 ^ 2) = _)
    have hscale : ∀ i, μ i = ((∑ j, μ j) / (∑ j, w j)) * w i := by
      let sw : ℝ := ∑ j, w j
      have hsw : 0 < sw := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
      let c0 : ℝ := (∑ j, μ j) / sw
      have hd_s : (μ 0 - c0 * w 0) + (μ 1 - c0 * w 1) + (μ 2 - c0 * w 2) = 0 := by
        have hcs : c0 * sw = ∑ j, μ j := div_mul_cancel₀ _ hsw.ne'
        simp only [sw, Fin.sum_univ_three] at hcs ⊢; linarith only [hcs]
      have hd_x : (μ 0 - c0 * w 0) * (y 0).1 + (μ 1 - c0 * w 1) * (y 1).1 +
          (μ 2 - c0 * w 2) * (y 2).1 = 0 := by
        have hx1 := hm0; have hx2 := g0'
        simp only [Fin.sum_univ_three] at hx1 hx2
        linear_combination hx2 - c0 * hx1
      have hd_y : (μ 0 - c0 * w 0) * (y 0).2 + (μ 1 - c0 * w 1) * (y 1).2 +
          (μ 2 - c0 * w 2) * (y 2).2 = 0 := by
        have hy1 := hm1; have hy2 := g1'
        simp only [Fin.sum_univ_three] at hy1 hy2
        linear_combination hy2 - c0 * hy1
      have hdet : ((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
          ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1) ≠ 0 := sub_ne_zero.mpr hncy
      have h1 : (μ 1 - c0 * w 1) * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
          ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) = 0 := by
        linear_combination ((y 2).2 - (y 0).2) * hd_x - ((y 2).1 - (y 0).1) * hd_y +
          ((y 0).2 * (y 2).1 - (y 0).1 * (y 2).2) * hd_s
      have h2 : (μ 2 - c0 * w 2) * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
          ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) = 0 := by
        linear_combination -((y 1).2 - (y 0).2) * hd_x + ((y 1).1 - (y 0).1) * hd_y +
          ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) * hd_s
      have e1 : μ 1 - c0 * w 1 = 0 := (mul_eq_zero.mp h1).resolve_right hdet
      have e2 : μ 2 - c0 * w 2 = 0 := (mul_eq_zero.mp h2).resolve_right hdet
      have e0 : μ 0 - c0 * w 0 = 0 := by linarith only [hd_s, e1, e2]
      intro i; fin_cases i
      · exact sub_eq_zero.mp e0
      · exact sub_eq_zero.mp e1
      · exact sub_eq_zero.mp e2
    let c0 : ℝ := (∑ j, μ j) / (∑ j, w j)
    have hc0_pos : 0 < c0 := by
      have hpos := balanced_weights_pos hμ
        (mul_pos E'.a_pos (axisSlope_pos E'.a_pos E'.b_pos))
        (mul_pos E'.b_pos (axisSlope_pos E'.b_pos E'.a_pos)) g0' g1' g2' g3' g4'
      exact div_pos (Finset.sum_pos (fun i _ => hpos i) Finset.univ_nonempty)
        (Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty)
    have hvr' : virialRatio r' = M1 / M2 := by
      have h3' : c0 * M1 = r' * axisSlope r' 1 := by
        have : (∑ i, μ i * (y i).1 ^ 2) = c0 * M1 := by
          simp only [M1, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [hscale i]; change c0 * w i * _ = _; ring)
        rw [← this, g3']; simp [E']
      have h4' : c0 * M2 = axisSlope 1 r' := by
        have : (∑ i, μ i * (y i).2 ^ 2) = c0 * M2 := by
          simp only [M2, Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => by rw [hscale i]; change c0 * w i * _ = _; ring)
        rw [← this, g4']; simp [E']
      unfold virialRatio; rw [← h3', ← h4']
      have hc00 := hc0_pos.ne'; have hM20 := hM2.ne'; field_simp
    exact bijOn_virialRatio.2.1 hr'_pos hr_pos (hvr'.trans hr_eq.symm)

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
  refine ⟨?_, ?_⟩
  · intro v E hv hE y
    obtain ⟨_, hiff, _⟩ := mathoverflow_429112 v hv
    obtain ⟨_, μ, hμ, hcomp, hm0, hm1, hm2, hm3, hm4⟩ := (hiff E).mp hE
    obtain ⟨hpos, hrad, _⟩ :=
      certificate_pos_contact_sum_unique hv E hμ hcomp hm0 hm1 hm2 hm3 hm4
    have hncy : Noncollinear y := noncollinear_coord hv E
    have hacute : ∀ i j : Fin 3, i ≠ j →
        0 < ((y j).1 - (y i).1) * ((y (3 - i - j)).1 - (y i).1) +
            ((y j).2 - (y i).2) * ((y (3 - i - j)).2 - (y i).2) := by
      have hbal_acute : ∀ a b c : Fin 3,
          (y a).1 * (y b).2 ≠ (y a).2 * (y b).1 →
          (y a).1 * (y c).2 ≠ (y a).2 * (y c).1 →
          μ a * (y a).1 + μ b * (y b).1 + μ c * (y c).1 = 0 →
          μ a * (y a).2 + μ b * (y b).2 + μ c * (y c).2 = 0 →
          0 < ((y b).1 - (y a).1) * ((y c).1 - (y a).1) +
              ((y b).2 - (y a).2) * ((y c).2 - (y a).2) := by
        intro a b c hcr_ab hcr_ac hbx hby
        have ha1 : (y a).1 ^ 2 + (y a).2 ^ 2 = 1 := hrad a
        have hb1 : (y b).1 ^ 2 + (y b).2 ^ 2 = 1 := hrad b
        have hc1 : (y c).1 ^ 2 + (y c).2 ^ 2 = 1 := hrad c
        have hpa := hpos a; have hpb := hpos b; have hpc := hpos c
        have hbc : 2 * μ b * μ c * ((y b).1 * (y c).1 + (y b).2 * (y c).2) =
            μ a ^ 2 - μ b ^ 2 - μ c ^ 2 := by
          linear_combination (μ b * (y b).1 + μ c * (y c).1 - μ a * (y a).1) * hbx +
            (μ b * (y b).2 + μ c * (y c).2 - μ a * (y a).2) * hby +
            μ a ^ 2 * ha1 - μ b ^ 2 * hb1 - μ c ^ 2 * hc1
        have hab : 2 * μ a * μ b * ((y a).1 * (y b).1 + (y a).2 * (y b).2) =
            μ c ^ 2 - μ a ^ 2 - μ b ^ 2 := by
          linear_combination (μ a * (y a).1 + μ b * (y b).1 - μ c * (y c).1) * hbx +
            (μ a * (y a).2 + μ b * (y b).2 - μ c * (y c).2) * hby +
            μ c ^ 2 * hc1 - μ a ^ 2 * ha1 - μ b ^ 2 * hb1
        have hac : 2 * μ a * μ c * ((y a).1 * (y c).1 + (y a).2 * (y c).2) =
            μ b ^ 2 - μ a ^ 2 - μ c ^ 2 := by
          linear_combination (μ a * (y a).1 + μ c * (y c).1 - μ b * (y b).1) * hbx +
            (μ a * (y a).2 + μ c * (y c).2 - μ b * (y b).2) * hby +
            μ b ^ 2 * hb1 - μ a ^ 2 * ha1 - μ c ^ 2 * hc1
        have hlt1_of : ∀ u v : Point, u.1 ^ 2 + u.2 ^ 2 = 1 → v.1 ^ 2 + v.2 ^ 2 = 1 →
            u.1 * v.2 ≠ u.2 * v.1 → u.1 * v.1 + u.2 * v.2 < 1 := by
          intro u v hu hv hcr'
          have hid : (u.1 * v.1 + u.2 * v.2) ^ 2 + (u.1 * v.2 - u.2 * v.1) ^ 2 = 1 := by
            linear_combination (v.1 ^ 2 + v.2 ^ 2) * hu + hv
          have hpos' : 0 < (u.1 * v.2 - u.2 * v.1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hcr')
          nlinarith only [hid, hpos', sq_nonneg (u.1 * v.1 + u.2 * v.2 - 1)]
        have htri_c : μ c < μ a + μ b := by
          have hlt1 := hlt1_of (y a) (y b) ha1 hb1 hcr_ab
          have hdiff : (μ a + μ b) ^ 2 - μ c ^ 2 =
              2 * μ a * μ b * (1 - ((y a).1 * (y b).1 + (y a).2 * (y b).2)) := by linarith
          have hp' : 0 < (μ a + μ b) ^ 2 - μ c ^ 2 :=
            hdiff ▸ mul_pos (by positivity) (by linarith)
          nlinarith only [hp', hpa, hpb, hpc]
        have htri_b : μ b < μ a + μ c := by
          have hlt1 := hlt1_of (y a) (y c) ha1 hc1 hcr_ac
          have hdiff : (μ a + μ c) ^ 2 - μ b ^ 2 =
              2 * μ a * μ c * (1 - ((y a).1 * (y c).1 + (y a).2 * (y c).2)) := by linarith
          have hp' : 0 < (μ a + μ c) ^ 2 - μ b ^ 2 :=
            hdiff ▸ mul_pos (by positivity) (by linarith)
          nlinarith only [hp', hpa, hpb, hpc]
        have hexact : 2 * μ a * μ b * μ c *
            (((y b).1 - (y a).1) * ((y c).1 - (y a).1) +
              ((y b).2 - (y a).2) * ((y c).2 - (y a).2)) =
            (μ a + μ b + μ c) * (μ a + μ b - μ c) * (μ a + μ c - μ b) := by
          have h1 : 2 * μ a * μ b * μ c *
              (((y b).1 - (y a).1) * ((y c).1 - (y a).1) +
                ((y b).2 - (y a).2) * ((y c).2 - (y a).2)) =
              μ a * (2 * μ b * μ c * ((y b).1 * (y c).1 + (y b).2 * (y c).2)) -
              μ c * (2 * μ a * μ b * ((y a).1 * (y b).1 + (y a).2 * (y b).2)) -
              μ b * (2 * μ a * μ c * ((y a).1 * (y c).1 + (y a).2 * (y c).2)) +
              2 * μ a * μ b * μ c * ((y a).1 ^ 2 + (y a).2 ^ 2) := by ring
          rw [h1, hbc, hab, hac, ha1]; ring
        have hrhs : 0 < (μ a + μ b + μ c) * (μ a + μ b - μ c) * (μ a + μ c - μ b) :=
          mul_pos (mul_pos (by linarith) (sub_pos.mpr htri_c)) (sub_pos.mpr htri_b)
        have hfac : 0 < 2 * μ a * μ b * μ c := mul_pos (mul_pos (mul_pos two_pos hpa) hpb) hpc
        exact pos_of_mul_pos_right (hexact.symm ▸ hrhs) hfac.le
      simp only [Fin.sum_univ_three] at hm0 hm1
      have hcr : ∀ a b c : Fin 3,
          μ a * (y a).1 + μ b * (y b).1 + μ c * (y c).1 = 0 →
          μ a * (y a).2 + μ b * (y b).2 + μ c * (y c).2 = 0 →
          ((y b).1 - (y a).1) * ((y c).2 - (y a).2) ≠
            ((y b).2 - (y a).2) * ((y c).1 - (y a).1) →
          (y a).1 * (y b).2 ≠ (y a).2 * (y b).1 := by
        intro a b c hbx hby hnc' heq
        apply hnc'
        have hc0 := (hpos c).ne'
        have : μ c * (((y b).1 - (y a).1) * ((y c).2 - (y a).2) -
            ((y b).2 - (y a).2) * ((y c).1 - (y a).1)) = 0 := by
          linear_combination -((y b).2 - (y a).2) * hbx + ((y b).1 - (y a).1) * hby +
            (μ a + μ b + μ c) * heq
        have h0 := (mul_eq_zero.mp this).resolve_left hc0
        linarith
      unfold Noncollinear at hncy
      have h01 : (y 0).1 * (y 1).2 ≠ (y 0).2 * (y 1).1 :=
        hcr 0 1 2 hm0 hm1 hncy
      have h02 : (y 0).1 * (y 2).2 ≠ (y 0).2 * (y 2).1 :=
        hcr 0 2 1 (by linarith) (by linarith) (fun h => hncy (by linarith))
      have h12 : (y 1).1 * (y 2).2 ≠ (y 1).2 * (y 2).1 :=
        hcr 1 2 0 (by linarith) (by linarith) (fun h => hncy (by linarith))
      have h10 : (y 1).1 * (y 0).2 ≠ (y 1).2 * (y 0).1 := fun h => h01 (by linarith)
      have h20 : (y 2).1 * (y 0).2 ≠ (y 2).2 * (y 0).1 := fun h => h02 (by linarith)
      have h21 : (y 2).1 * (y 1).2 ≠ (y 2).2 * (y 1).1 := fun h => h12 (by linarith)
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hbal_acute 0 1 2 h01 h02 hm0 hm1
      · exact hbal_acute 0 2 1 h02 h01 (by linarith) (by linarith)
      · exact hbal_acute 1 0 2 h10 h12 (by linarith) (by linarith)
      · exact absurd rfl hij
      · exact hbal_acute 1 2 0 h12 h10 (by linarith) (by linarith)
      · exact hbal_acute 2 0 1 h20 h21 (by linarith) (by linarith)
      · exact hbal_acute 2 1 0 h21 h20 (by linarith) (by linarith)
      · exact absurd rfl hij
    have hvir : (E.a * axisSlope E.a E.b) / (E.b * axisSlope E.b E.a) =
        virialRatio (E.a / E.b) := by
      have hr : 0 < E.a / E.b := div_pos E.a_pos E.b_pos
      have h1 : axisSlope E.a E.b = axisSlope (E.a / E.b) 1 := by
        have := axisSlope_homog E.b_pos hr zero_lt_one
        rw [mul_div_cancel₀ _ E.b_pos.ne', mul_one] at this; exact this
      have h2 : axisSlope E.b E.a = axisSlope 1 (E.a / E.b) := by
        have := axisSlope_homog E.b_pos zero_lt_one hr
        rw [mul_one, mul_div_cancel₀ _ E.b_pos.ne'] at this; exact this
      rw [h1, h2]; unfold virialRatio
      have hb0 := E.b_pos.ne'
      have hs0 := (axisSlope_pos zero_lt_one hr).ne'
      field_simp
    exact ⟨hrad, hacute, ⟨μ, hpos, hm0, hm1, hm2, by rw [hm3, hm4, hvir]⟩⟩
  · exact acute_angle_moduli_inverse

/-! ### Section 6: Four-way rigidity (Steiner circumellipse, centroid, circle, equilateral) -/

/-- Any origin-balanced unit-circle triple with positive weights and isotropic second moment has
equal weights, zero centroid, and pairwise squared chord lengths equal to `3`. -/
private lemma equiangular_of_isotropic_unit_triple {y : Fin 3 → Point} {μ : Fin 3 → ℝ} {C : ℝ}
    (hy : ∀ i, radiusSq (y i) = 1) (hμ : ∀ i, 0 < μ i) (hC : 0 < C)
    (hm0 : (∑ i, μ i * (y i).1) = 0) (hm1 : (∑ i, μ i * (y i).2) = 0)
    (hm2 : (∑ i, μ i * (y i).1 * (y i).2) = 0)
    (hm3 : (∑ i, μ i * (y i).1 ^ 2) = C) (hm4 : (∑ i, μ i * (y i).2 ^ 2) = C) :
    (∀ i, μ i = (2 / 3) * C) ∧
    (∑ i, (y i).1) = 0 ∧ (∑ i, (y i).2) = 0 ∧
    (∀ i j, i ≠ j → radiusSq (ptSub (y i) (y j)) = 3) := by
  have hsumμ : μ 0 + μ 1 + μ 2 = 2 * C := by
    have : (∑ i, μ i) = (∑ i, μ i * (y i).1 ^ 2) + (∑ i, μ i * (y i).2 ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hi : (y i).1 ^ 2 + (y i).2 ^ 2 = 1 := hy i
      linear_combination -μ i * hi
    rw [hm3, hm4] at this; simp only [Fin.sum_univ_three] at this; linarith
  have hsum_pos : 0 < μ 0 + μ 1 + μ 2 := by linarith
  have hpair_eq : ∀ a b c : Fin 3,
      (y a).1 ^ 2 + (y a).2 ^ 2 = 1 → (y b).1 ^ 2 + (y b).2 ^ 2 = 1 →
      μ a * (y a).1 + μ b * (y b).1 + μ c * (y c).1 = 0 →
      μ a * (y a).2 + μ b * (y b).2 + μ c * (y c).2 = 0 →
      μ a * ((y a).1 ^ 2 - (y a).2 ^ 2) + μ b * ((y b).1 ^ 2 - (y b).2 ^ 2) +
        μ c * ((y c).1 ^ 2 - (y c).2 ^ 2) = 0 →
      2 * μ a * (y a).1 * (y a).2 + 2 * μ b * (y b).1 * (y b).2 +
        2 * μ c * (y c).1 * (y c).2 = 0 →
      μ a + μ b + μ c ≠ 0 →
      (y a).1 * (y b).2 - (y a).2 * (y b).1 ≠ 0 →
      μ b = μ a := by
    intro a b c hua hub hx hy hd ho hsne hcr
    set p := μ a; set q := μ b; set r := μ c
    set u1 := (y a).1; set u2 := (y a).2
    set v1 := (y b).1; set v2 := (y b).2
    set w1 := (y c).1; set w2 := (y c).2
    have hA : (p * u1 + q * v1) ^ 2 - (p * u2 + q * v2) ^ 2 +
        r * (p * (u1 ^ 2 - u2 ^ 2) + q * (v1 ^ 2 - v2 ^ 2)) = 0 := by
      linear_combination (p * u1 + q * v1 - r * w1) * hx -
        (p * u2 + q * v2 - r * w2) * hy + r * hd
    have hB : 2 * (p * u1 + q * v1) * (p * u2 + q * v2) +
        r * (2 * p * u1 * u2 + 2 * q * v1 * v2) = 0 := by
      linear_combination 2 * (p * u1 + q * v1) * hy - 2 * r * w2 * hx + r * ho
    have hprod : (q - p) * (p + q + r) * (u1 * v2 - u2 * v1) = 0 := by
      linear_combination -(u1 * v2 + u2 * v1) * hA + (u1 * v1 - u2 * v2) * hB +
        p * (p + r) * (u1 * v2 - u2 * v1) * hua - q * (q + r) * (u1 * v2 - u2 * v1) * hub
    have h1 := (mul_eq_zero.mp hprod).resolve_right hcr
    have h2 := (mul_eq_zero.mp h1).resolve_right hsne
    linarith
  have hdet : 0 < C ^ 2 := sq_pos_of_pos hC
  have hdet_id : (∑ i, μ i * (y i).1 ^ 2) * (∑ i, μ i * (y i).2 ^ 2) -
      (∑ i, μ i * (y i).1 * (y i).2) ^ 2 =
      μ 0 * μ 1 * ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) ^ 2 +
      μ 1 * μ 2 * ((y 1).1 * (y 2).2 - (y 1).2 * (y 2).1) ^ 2 +
      μ 2 * μ 0 * ((y 2).1 * (y 0).2 - (y 2).2 * (y 0).1) ^ 2 := by
    simp only [Fin.sum_univ_three]; ring
  rw [hm3, hm4, hm2] at hdet_id
  have hx := hm0; have hy' := hm1
  have hd : μ 0 * ((y 0).1 ^ 2 - (y 0).2 ^ 2) + μ 1 * ((y 1).1 ^ 2 - (y 1).2 ^ 2) +
      μ 2 * ((y 2).1 ^ 2 - (y 2).2 ^ 2) = 0 := by
    have h3 := hm3; have h4 := hm4
    simp only [Fin.sum_univ_three] at h3 h4; linarith
  have ho : 2 * μ 0 * (y 0).1 * (y 0).2 + 2 * μ 1 * (y 1).1 * (y 1).2 +
      2 * μ 2 * (y 2).1 * (y 2).2 = 0 := by
    have h2 := hm2; simp only [Fin.sum_univ_three] at h2; linarith
  simp only [Fin.sum_univ_three] at hx hy'
  have hcr01 : (y 0).1 * (y 1).2 - (y 0).2 * (y 1).1 ≠ 0 := by
    intro h0
    have h12 : (y 1).1 * (y 2).2 - (y 1).2 * (y 2).1 = 0 := by
      have : μ 2 * ((y 1).1 * (y 2).2 - (y 1).2 * (y 2).1) = 0 := by
        linear_combination -(y 1).2 * hx + (y 1).1 * hy' + μ 0 * h0
      exact (mul_eq_zero.mp this).resolve_left (hμ 2).ne'
    have h20 : (y 2).1 * (y 0).2 - (y 2).2 * (y 0).1 = 0 := by
      have : μ 2 * ((y 2).1 * (y 0).2 - (y 2).2 * (y 0).1) = 0 := by
        linear_combination (y 0).2 * hx - (y 0).1 * hy' + μ 1 * h0
      exact (mul_eq_zero.mp this).resolve_left (hμ 2).ne'
    rw [h0, h12, h20] at hdet_id; linarith
  have hcr02 : (y 0).1 * (y 2).2 - (y 0).2 * (y 2).1 ≠ 0 := by
    intro h0
    have : μ 1 * ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) = 0 := by
      linear_combination -(y 0).2 * hx + (y 0).1 * hy' - μ 2 * h0
    exact hcr01 ((mul_eq_zero.mp this).resolve_left (hμ 1).ne')
  have h10 : μ 1 = μ 0 :=
    hpair_eq 0 1 2 (hy 0) (hy 1) hx hy' hd ho hsum_pos.ne' hcr01
  have h20 : μ 2 = μ 0 :=
    hpair_eq 0 2 1 (hy 0) (hy 2) (by linarith) (by linarith) (by linarith) (by linarith)
      (by intro hs; linarith) hcr02
  have hμ0_val : μ 0 = (2 / 3) * C := by linarith
  have hμ_val : ∀ i, μ i = (2 / 3) * C := fun i => by
    fin_cases i
    · exact hμ0_val
    · exact h10.trans hμ0_val
    · exact h20.trans hμ0_val
  have hμ0_ne : μ 0 ≠ 0 := (hμ 0).ne'
  have hsx : (∑ i, (y i).1) = 0 := by
    simp only [Fin.sum_univ_three]
    rw [h10, h20] at hx
    exact (mul_eq_zero.mp (show μ 0 * ((y 0).1 + (y 1).1 + (y 2).1) = 0 by linarith)).resolve_left
      hμ0_ne
  have hsy : (∑ i, (y i).2) = 0 := by
    simp only [Fin.sum_univ_three]
    rw [h10, h20] at hy'
    exact (mul_eq_zero.mp (show μ 0 * ((y 0).2 + (y 1).2 + (y 2).2) = 0 by linarith)).resolve_left
      hμ0_ne
  refine ⟨hμ_val, hsx, hsy, ?_⟩
  have hchord : ∀ a b c : Fin 3,
      (y a).1 ^ 2 + (y a).2 ^ 2 = 1 → (y b).1 ^ 2 + (y b).2 ^ 2 = 1 →
      (y c).1 ^ 2 + (y c).2 ^ 2 = 1 →
      (y a).1 + (y b).1 + (y c).1 = 0 → (y a).2 + (y b).2 + (y c).2 = 0 →
      radiusSq (ptSub (y a) (y b)) = 3 := by
    intro a b c ra rb rc sx sy
    unfold radiusSq ptSub; dsimp only
    linear_combination -((y a).1 + (y b).1 - (y c).1) * sx -
      ((y a).2 + (y b).2 - (y c).2) * sy + 2 * ra + 2 * rb - rc
  simp only [Fin.sum_univ_three] at hsx hsy
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hchord 0 1 2 (hy 0) (hy 1) (hy 2) hsx hsy
  · exact hchord 0 2 1 (hy 0) (hy 2) (hy 1) (by linarith) (by linarith)
  · exact hchord 1 0 2 (hy 1) (hy 0) (hy 2) (by linarith) (by linarith)
  · exact absurd rfl hij
  · exact hchord 1 2 0 (hy 1) (hy 2) (hy 0) (by linarith) (by linarith)
  · exact hchord 2 0 1 (hy 2) (hy 0) (hy 1) (by linarith) (by linarith)
  · exact hchord 2 1 0 (hy 2) (hy 1) (hy 0) (by linarith) (by linarith)
  · exact absurd rfl hij

/-- Three zero-sum unit vectors have isotropic second moment `∑ x_i² = ∑ y_i² = 3 / 2` and
`∑ x_i y_i = 0`. -/
private lemma zero_sum_unit_triple_isotropic {y : Fin 3 → Point}
    (hy : ∀ i, radiusSq (y i) = 1)
    (hsx : (∑ i, (y i).1) = 0) (hsy : (∑ i, (y i).2) = 0) :
    (∑ i, (y i).1 * (y i).2) = 0 ∧
    (∑ i, (y i).1 ^ 2) = 3 / 2 ∧
    (∑ i, (y i).2 ^ 2) = 3 / 2 := by
  have r0 : (y 0).1 ^ 2 + (y 0).2 ^ 2 = 1 := hy 0
  have r1 : (y 1).1 ^ 2 + (y 1).2 ^ 2 = 1 := hy 1
  have r2 : (y 2).1 ^ 2 + (y 2).2 ^ 2 = 1 := hy 2
  simp only [Fin.sum_univ_three] at hsx hsy ⊢
  have d01 : 2 * ((y 0).1 * (y 1).1 + (y 0).2 * (y 1).2) = -1 := by
    linear_combination ((y 0).1 + (y 1).1 - (y 2).1) * hsx +
      ((y 0).2 + (y 1).2 - (y 2).2) * hsy + r2 - r0 - r1
  have d12 : 2 * ((y 1).1 * (y 2).1 + (y 1).2 * (y 2).2) = -1 := by
    linear_combination ((y 1).1 + (y 2).1 - (y 0).1) * hsx +
      ((y 1).2 + (y 2).2 - (y 0).2) * hsy + r0 - r1 - r2
  have d20 : 2 * ((y 2).1 * (y 0).1 + (y 2).2 * (y 0).2) = -1 := by
    linear_combination ((y 2).1 + (y 0).1 - (y 1).1) * hsx +
      ((y 2).2 + (y 0).2 - (y 1).2) * hsy + r1 - r2 - r0
  set D := ((y 0).1 ^ 2 - (y 0).2 ^ 2) + ((y 1).1 ^ 2 - (y 1).2 ^ 2) +
    ((y 2).1 ^ 2 - (y 2).2 ^ 2)
  set O := 2 * ((y 0).1 * (y 0).2 + (y 1).1 * (y 1).2 + (y 2).1 * (y 2).2)
  have hcos2 : ∀ u v : Point, u.1 ^ 2 + u.2 ^ 2 = 1 → v.1 ^ 2 + v.2 ^ 2 = 1 →
      2 * (u.1 * v.1 + u.2 * v.2) = -1 →
      (u.1 ^ 2 - u.2 ^ 2) * (v.1 ^ 2 - v.2 ^ 2) + 4 * u.1 * u.2 * v.1 * v.2 = -1 / 2 := by
    intro u v ru rv hd
    linear_combination (1 / 2) * (2 * (u.1 * v.1 + u.2 * v.2) - 1) * hd -
      (v.1 ^ 2 + v.2 ^ 2) * ru - rv
  have c01 := hcos2 (y 0) (y 1) r0 r1 d01
  have c12 := hcos2 (y 1) (y 2) r1 r2 d12
  have c20 := hcos2 (y 2) (y 0) r2 r0 d20
  have hDO : D ^ 2 + O ^ 2 = 0 := by
    dsimp only [D, O]
    linear_combination ((y 0).1 ^ 2 + (y 0).2 ^ 2 + 1) * r0 +
      ((y 1).1 ^ 2 + (y 1).2 ^ 2 + 1) * r1 +
      ((y 2).1 ^ 2 + (y 2).2 ^ 2 + 1) * r2 + 2 * c01 + 2 * c12 + 2 * c20
  have hD0 : D = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg O]) (sq_nonneg D))
  have hO0 : O = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg D]) (sq_nonneg O))
  have hsum3 : ((y 0).1 ^ 2 + (y 1).1 ^ 2 + (y 2).1 ^ 2) +
      ((y 0).2 ^ 2 + (y 1).2 ^ 2 + (y 2).2 ^ 2) = 3 := by linarith
  dsimp only [D, O] at hD0 hO0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Sharp Steiner area bound `|det v| / (3 √3) ≤ F.a * F.b` for every enclosing ellipse `F`, with
equality forcing `F.center = centroid v`, and attainment by a centroid-centered ellipse. -/
private lemma steiner_area_bound_and_attainment {v : Triangle} (hv : Noncollinear v) :
    let Δ := |((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
      ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)|
    (∀ F : Ellipse, Encloses v F →
      2 * Δ / (3 * Real.sqrt 3) ≤ F.a * F.b ∧
      (F.a * F.b = 2 * Δ / (3 * Real.sqrt 3) → F.center = centroid v)) ∧
    (∃ S : Ellipse, Encloses v S ∧ S.a * S.b = 2 * Δ / (3 * Real.sqrt 3)) := by
  intro Δ
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_ne : Real.sqrt 3 ≠ 0 := hs3.ne'
  set det0 : ℝ := ((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
    ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)
  have hdet0 : det0 ≠ 0 := sub_ne_zero.mpr hv
  have hΔ : 0 < Δ := abs_pos.mpr hdet0
  let g := centroid v
  let f1 : Point := ((v 0).1 - g.1, (v 0).2 - g.2)
  let f2 : Point := (((v 1).1 - (v 2).1) / Real.sqrt 3, ((v 1).2 - (v 2).2) / Real.sqrt 3)
  let ys : Fin 3 → Point
    | 0 => (1, 0)
    | 1 => (-1 / 2, Real.sqrt 3 / 2)
    | 2 => (-1 / 2, -Real.sqrt 3 / 2)
  have hmap0 : v 0 = (g.1 + (ys 0).1 * f1.1 + (ys 0).2 * f2.1,
      g.2 + (ys 0).1 * f1.2 + (ys 0).2 * f2.2) := by
    simp only [ys, f1, f2, g, centroid, Fin.sum_univ_three]
    exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
  have hmap1 : v 1 = (g.1 + (ys 1).1 * f1.1 + (ys 1).2 * f2.1,
      g.2 + (ys 1).1 * f1.2 + (ys 1).2 * f2.2) := by
    simp only [ys, f1, f2, g, centroid, Fin.sum_univ_three]
    exact Prod.ext (by dsimp only; field_simp [hs3_ne]; ring)
      (by dsimp only; field_simp [hs3_ne]; ring)
  have hmap2 : v 2 = (g.1 + (ys 2).1 * f1.1 + (ys 2).2 * f2.1,
      g.2 + (ys 2).1 * f1.2 + (ys 2).2 * f2.2) := by
    simp only [ys, f1, f2, g, centroid, Fin.sum_univ_three]
    exact Prod.ext (by dsimp only; field_simp [hs3_ne]; ring)
      (by dsimp only; field_simp [hs3_ne]; ring)
  have hmap : ∀ i : Fin 3,
      v i = (g.1 + (ys i).1 * f1.1 + (ys i).2 * f2.1,
             g.2 + (ys i).1 * f1.2 + (ys i).2 * f2.2) := by
    intro i; fin_cases i
    · exact hmap0
    · exact hmap1
    · exact hmap2
  have hdetM : f1.1 * f2.2 - f1.2 * f2.1 = 2 * det0 / (3 * Real.sqrt 3) := by
    simp only [f1, f2, g, centroid, Fin.sum_univ_three, det0]
    field_simp [hs3_ne]; ring
  have hbound : ∀ F : Ellipse, Encloses v F →
      2 * Δ / (3 * Real.sqrt 3) ≤ F.a * F.b ∧
      (F.a * F.b = 2 * Δ / (3 * Real.sqrt 3) → F.center = g) := by
    intro F hF
    let wc := coord F g
    let t1 : Point :=
      ((Real.cos F.angle * f1.1 + Real.sin F.angle * f1.2) / F.a,
       (-Real.sin F.angle * f1.1 + Real.cos F.angle * f1.2) / F.b)
    let t2 : Point :=
      ((Real.cos F.angle * f2.1 + Real.sin F.angle * f2.2) / F.a,
       (-Real.sin F.angle * f2.1 + Real.cos F.angle * f2.2) / F.b)
    have hcF : ∀ i : Fin 3, coord F (v i) =
        (wc.1 + (ys i).1 * t1.1 + (ys i).2 * t2.1,
         wc.2 + (ys i).1 * t1.2 + (ys i).2 * t2.2) := by
      have ha0 := F.a_pos.ne'; have hb0 := F.b_pos.ne'
      intro i; conv_lhs => rw [hmap i]
      unfold coord; dsimp only [wc, coord, t1, t2]
      exact Prod.ext (by field_simp; ring) (by field_simp; ring)
    have hsum_le : (∑ i : Fin 3, radiusSq (coord F (v i))) ≤ 3 := by
      have h0 : radiusSq (coord F (v 0)) ≤ 1 := hF 0
      have h1 : radiusSq (coord F (v 1)) ≤ 1 := hF 1
      have h2 : radiusSq (coord F (v 2)) ≤ 1 := hF 2
      simp only [Fin.sum_univ_three]; linarith
    have hsum_id : (∑ i : Fin 3, radiusSq (coord F (v i))) =
        3 * radiusSq wc + (3 / 2) * (t1.1 ^ 2 + t1.2 ^ 2 + t2.1 ^ 2 + t2.2 ^ 2) := by
      simp only [Fin.sum_univ_three, hcF, ys]; unfold radiusSq; dsimp only
      linear_combination (1 / 2) * (t2.1 ^ 2 + t2.2 ^ 2) * hs3_sq
    have hdetT : t1.1 * t2.2 - t1.2 * t2.1 = (f1.1 * f2.2 - f1.2 * f2.1) / (F.a * F.b) := by
      have hc := Real.cos_sq_add_sin_sq F.angle
      have ha0 := F.a_pos.ne'; have hb0 := F.b_pos.ne'
      simp only [t1, t2]; field_simp
      linear_combination (f1.1 * f2.2 - f1.2 * f2.1) * hc
    have hadetT : |t1.1 * t2.2 - t1.2 * t2.1| =
        (2 * Δ / (3 * Real.sqrt 3)) / (F.a * F.b) := by
      rw [hdetT, hdetM, abs_div, abs_div, abs_mul, abs_of_pos two_pos,
        abs_of_pos (mul_pos F.a_pos F.b_pos),
        abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hs3)]
    have hamgm : 2 * |t1.1 * t2.2 - t1.2 * t2.1| ≤
        t1.1 ^ 2 + t1.2 ^ 2 + t2.1 ^ 2 + t2.2 ^ 2 := by
      rcases le_total 0 (t1.1 * t2.2 - t1.2 * t2.1) with hpos | hneg
      · rw [abs_of_nonneg hpos]; nlinarith only [sq_nonneg (t1.1 - t2.2), sq_nonneg (t1.2 + t2.1)]
      · rw [abs_of_nonpos hneg]; nlinarith only [sq_nonneg (t1.1 + t2.2), sq_nonneg (t1.2 - t2.1)]
    have hwc_nn : 0 ≤ radiusSq wc := by unfold radiusSq; positivity
    have hrat_le : (2 * Δ / (3 * Real.sqrt 3)) / (F.a * F.b) ≤ 1 := by linarith
    have harea_le : 2 * Δ / (3 * Real.sqrt 3) ≤ F.a * F.b :=
      (div_le_one (mul_pos F.a_pos F.b_pos)).mp hrat_le
    refine ⟨harea_le, fun heq => ?_⟩
    have hrat1 : (2 * Δ / (3 * Real.sqrt 3)) / (F.a * F.b) = 1 := by
      rw [heq, div_self (div_pos (mul_pos two_pos hΔ)
        (mul_pos (by norm_num : (0 : ℝ) < 3) hs3)).ne']
    have hwc0 : radiusSq wc = 0 := le_antisymm (by linarith) hwc_nn
    have hw1 : wc.1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by unfold radiusSq at hwc0; linarith [sq_nonneg wc.2])
        (sq_nonneg _))
    have hw2 : wc.2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by unfold radiusSq at hwc0; linarith [sq_nonneg wc.1])
        (sq_nonneg _))
    have ha0 := F.a_pos.ne'; have hb0 := F.b_pos.ne'
    unfold wc coord at hw1 hw2; dsimp only at hw1 hw2
    have e1 : Real.cos F.angle * (g.1 - F.center.1) + Real.sin F.angle * (g.2 - F.center.2) = 0 :=
      (div_eq_zero_iff.mp hw1).resolve_right ha0
    have e2 : -Real.sin F.angle * (g.1 - F.center.1) + Real.cos F.angle * (g.2 - F.center.2) = 0 :=
      (div_eq_zero_iff.mp hw2).resolve_right hb0
    have hc := Real.cos_sq_add_sin_sq F.angle
    have dx : g.1 - F.center.1 = 0 := by
      linear_combination Real.cos F.angle * e1 - Real.sin F.angle * e2 - (g.1 - F.center.1) * hc
    have dy : g.2 - F.center.2 = 0 := by
      linear_combination Real.sin F.angle * e1 + Real.cos F.angle * e2 - (g.2 - F.center.2) * hc
    exact Prod.ext (by linarith) (by linarith)
  refine ⟨hbound, ?_⟩
  let Q : Sym2 := (f1.1 ^ 2 + f2.1 ^ 2, f1.1 * f1.2 + f2.1 * f2.2, f1.2 ^ 2 + f2.2 ^ 2)
  have hQdet : symDet Q = (2 * Δ / (3 * Real.sqrt 3)) ^ 2 := by
    have hid : symDet Q = (f1.1 * f2.2 - f1.2 * f2.1) ^ 2 := by unfold symDet; dsimp only [Q]; ring
    rw [hid, hdetM, div_pow, mul_pow, ← sq_abs det0, ← mul_pow, ← div_pow]
  have hQspd : IsSPD Q := by
    have hQd : 0 < symDet Q := by
      rw [hQdet]
      exact sq_pos_of_pos (div_pos (mul_pos two_pos hΔ) (mul_pos (by norm_num : (0 : ℝ) < 3) hs3))
    refine ⟨?_, hQd⟩
    have hnn : 0 ≤ f1.1 ^ 2 + f2.1 ^ 2 := by positivity
    refine lt_of_le_of_ne hnn (fun h0 => ?_)
    have hf11 : f1.1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg f2.1]) (sq_nonneg _))
    have hf21 : f2.1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg f1.1]) (sq_nonneg _))
    have : f1.1 * f2.2 - f1.2 * f2.1 = 0 := by rw [hf11, hf21]; ring
    rw [hdetM] at this
    exact (div_ne_zero (mul_ne_zero two_ne_zero hdet0)
      (mul_pos (by norm_num : (0 : ℝ) < 3) hs3).ne') this
  have hl1 : 0 < lamMin Q := (isSPD_iff_lamMin_pos Q).mp hQspd
  have hl2 : 0 < lamMax Q := lt_of_lt_of_le hl1 (lamMin_le_lamMax Q)
  obtain ⟨u, hu, he1, he2⟩ := exists_eigen_unit Q
  obtain ⟨θ, hcθ, hsθ⟩ := exists_angle_of_unit hu
  let S : Ellipse :=
    { center := g
      angle := θ
      a := Real.sqrt (lamMin Q)
      b := Real.sqrt (lamMax Q)
      a_pos := Real.sqrt_pos.mpr hl1
      b_pos := Real.sqrt_pos.mpr hl2 }
  have hS_area : S.a * S.b = 2 * Δ / (3 * Real.sqrt 3) := by
    dsimp only [S]
    rw [← Real.sqrt_mul hl1.le, lamMin_mul_lamMax, hQdet,
      Real.sqrt_sq (div_pos (mul_pos two_pos hΔ)
        (mul_pos (by norm_num : (0 : ℝ) < 3) hs3)).le]
  have hS_enc : Encloses v S := by
    let u1 : Point := (Real.cos θ, Real.sin θ)
    let u2 : Point := (-Real.sin θ, Real.cos θ)
    have hu1_eq : u1 = u := Prod.ext hcθ hsθ
    have hu2_eq : u2 = (-u.2, u.1) := by simp [u2, hcθ, hsθ]
    have hq1 : ptDot u1 f1 ^ 2 + ptDot u1 f2 ^ 2 = lamMin Q := by
      have hid : ptDot u1 f1 ^ 2 + ptDot u1 f2 ^ 2 = ptDot u (symApp Q u) := by
        rw [hu1_eq]; unfold ptDot symApp; dsimp only [Q]; ring
      have hu1' : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
      rw [hid, he1]; unfold ptDot; dsimp only; linear_combination lamMin Q * hu1'
    have hq2 : ptDot u2 f1 ^ 2 + ptDot u2 f2 ^ 2 = lamMax Q := by
      have hid : ptDot u2 f1 ^ 2 + ptDot u2 f2 ^ 2 =
          ptDot (-u.2, u.1) (symApp Q (-u.2, u.1)) := by
        rw [hu2_eq]; unfold ptDot symApp; dsimp only [Q]; ring
      have hu1' : u.1 ^ 2 + u.2 ^ 2 = 1 := hu
      rw [hid, he2]; unfold ptDot; dsimp only; linear_combination lamMax Q * hu1'
    have hq12 : ptDot u1 f1 * ptDot u2 f1 + ptDot u1 f2 * ptDot u2 f2 = 0 := by
      have hid : ptDot u1 f1 * ptDot u2 f1 + ptDot u1 f2 * ptDot u2 f2 =
          ptDot (-u.2, u.1) (symApp Q u) := by
        rw [hu1_eq, hu2_eq]; unfold ptDot symApp; dsimp only [Q]; ring
      rw [hid, he1]; unfold ptDot; dsimp only; ring
    have horth : ∀ z : Point, radiusSq z = 1 →
        (z.1 * ptDot u1 f1 + z.2 * ptDot u1 f2) ^ 2 / lamMin Q +
        (z.1 * ptDot u2 f1 + z.2 * ptDot u2 f2) ^ 2 / lamMax Q = 1 := by
      intro z hz
      set a1 := ptDot u1 f1 / Real.sqrt (lamMin Q)
      set a2 := ptDot u1 f2 / Real.sqrt (lamMin Q)
      set b1 := ptDot u2 f1 / Real.sqrt (lamMax Q)
      set b2 := ptDot u2 f2 / Real.sqrt (lamMax Q)
      have r1 : a1 ^ 2 + a2 ^ 2 = 1 := by
        simp only [a1, a2, div_pow, ← add_div, Real.sq_sqrt hl1.le, hq1, div_self hl1.ne']
      have r2 : b1 ^ 2 + b2 ^ 2 = 1 := by
        simp only [b1, b2, div_pow, ← add_div, Real.sq_sqrt hl2.le, hq2, div_self hl2.ne']
      have d12 : a1 * b1 + a2 * b2 = 0 := by
        simp only [a1, a2, b1, b2]
        have : ptDot u1 f1 / Real.sqrt (lamMin Q) * (ptDot u2 f1 / Real.sqrt (lamMax Q)) +
            ptDot u1 f2 / Real.sqrt (lamMin Q) * (ptDot u2 f2 / Real.sqrt (lamMax Q)) =
            (ptDot u1 f1 * ptDot u2 f1 + ptDot u1 f2 * ptDot u2 f2) /
              (Real.sqrt (lamMin Q) * Real.sqrt (lamMax Q)) := by ring
        rw [this, hq12, zero_div]
      have hcol : (a1 ^ 2 + b1 ^ 2 - 1) ^ 2 + (a2 ^ 2 + b2 ^ 2 - 1) ^ 2 +
          2 * (a1 * a2 + b1 * b2) ^ 2 = 0 := by
        linear_combination (a1 ^ 2 + a2 ^ 2 - 1) * r1 + (b1 ^ 2 + b2 ^ 2 - 1) * r2 +
          2 * (a1 * b1 + a2 * b2) * d12
      have c1 : a1 ^ 2 + b1 ^ 2 = 1 := by
        have := sq_eq_zero_iff.mp (le_antisymm
          (by linarith [sq_nonneg (a2 ^ 2 + b2 ^ 2 - 1), sq_nonneg (a1 * a2 + b1 * b2)])
          (sq_nonneg (a1 ^ 2 + b1 ^ 2 - 1)))
        linarith
      have c2 : a2 ^ 2 + b2 ^ 2 = 1 := by
        have := sq_eq_zero_iff.mp (le_antisymm
          (by linarith [sq_nonneg (a1 ^ 2 + b1 ^ 2 - 1), sq_nonneg (a1 * a2 + b1 * b2)])
          (sq_nonneg (a2 ^ 2 + b2 ^ 2 - 1)))
        linarith
      have c12 : a1 * a2 + b1 * b2 = 0 := sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg (a1 ^ 2 + b1 ^ 2 - 1), sq_nonneg (a2 ^ 2 + b2 ^ 2 - 1)])
        (sq_nonneg (a1 * a2 + b1 * b2)))
      have hz1 : z.1 ^ 2 + z.2 ^ 2 = 1 := hz
      have hrew : (z.1 * ptDot u1 f1 + z.2 * ptDot u1 f2) ^ 2 / lamMin Q +
          (z.1 * ptDot u2 f1 + z.2 * ptDot u2 f2) ^ 2 / lamMax Q =
          (z.1 * a1 + z.2 * a2) ^ 2 + (z.1 * b1 + z.2 * b2) ^ 2 := by
        have h1 : (z.1 * a1 + z.2 * a2) ^ 2 =
            (z.1 * ptDot u1 f1 + z.2 * ptDot u1 f2) ^ 2 / Real.sqrt (lamMin Q) ^ 2 := by
          simp only [a1, a2]; ring
        have h2 : (z.1 * b1 + z.2 * b2) ^ 2 =
            (z.1 * ptDot u2 f1 + z.2 * ptDot u2 f2) ^ 2 / Real.sqrt (lamMax Q) ^ 2 := by
          simp only [b1, b2]; ring
        rw [h1, h2, Real.sq_sqrt hl1.le, Real.sq_sqrt hl2.le]
      rw [hrew]
      linear_combination z.1 ^ 2 * c1 + z.2 ^ 2 * c2 + 2 * z.1 * z.2 * c12 + hz1
    intro i
    have hys1 : radiusSq (ys i) = 1 := by
      fin_cases i <;> (simp only [ys]; unfold radiusSq; dsimp only)
      · norm_num
      · linear_combination (1 / 4) * hs3_sq
      · linear_combination (1 / 4) * hs3_sq
    change radiusSq (coord S (v i)) ≤ 1
    have hrad : radiusSq (coord S (v i)) =
        ((ys i).1 * ptDot u1 f1 + (ys i).2 * ptDot u1 f2) ^ 2 / lamMin Q +
        ((ys i).1 * ptDot u2 f1 + (ys i).2 * ptDot u2 f2) ^ 2 / lamMax Q := by
      conv_lhs => rw [hmap i]
      unfold radiusSq coord ptDot; simp only [S, u1, u2, div_pow, Real.sq_sqrt hl1.le,
        Real.sq_sqrt hl2.le]
      congr 2 <;> ring
    rw [hrad, horth (ys i) hys1]
  exact ⟨S, hS_enc, hS_area⟩

private lemma euclidDist_sq (p q : Point) :
    euclidDist p q ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

private lemma euclidDist_nonneg (p q : Point) : 0 ≤ euclidDist p q :=
  Real.sqrt_nonneg _

private lemma euclidDist_comm (p q : Point) : euclidDist p q = euclidDist q p := by
  unfold euclidDist; congr 1; ring

/-- Exact four-way equilateral rigidity: for every noncollinear triangle `v` and its
least-perimeter enclosing ellipse `E`, `E` is the Steiner (least-area) circumellipse of `v` iff
`E.center = centroid v` iff `E` is a circle (`E.a = E.b`) iff `v` is equilateral. -/
theorem steiner_centroid_circle_equilateral_iff (v : Triangle) (hv : Noncollinear v)
    (E : Ellipse) (hE : Least v E) :
    (IsSteinerCircumellipse v E ↔ E.center = centroid v) ∧
    (E.center = centroid v ↔ E.a = E.b) ∧
    (E.a = E.b ↔ IsEquilateral v) := by
  have h12 : IsSteinerCircumellipse v E → E.center = centroid v := by
    intro hst
    obtain ⟨hbd, ⟨S, hSenc, hSarea⟩⟩ := steiner_area_bound_and_attainment hv
    have hle : E.a * E.b ≤ S.a * S.b := hst.2 S hSenc
    rw [hSarea] at hle
    exact (hbd E hst.1).2 (le_antisymm hle (hbd E hst.1).1)
  have h23 : E.center = centroid v → E.a = E.b := by
    intro hcen
    obtain ⟨_, hiff, _⟩ := mathoverflow_429112 v hv
    obtain ⟨_, μ, hμ, hcomp, hm0, hm1, hm2, hm3, hm4⟩ := (hiff E).mp hE
    obtain ⟨hpos, hrad, hsum⟩ :=
      certificate_pos_contact_sum_unique hv E hμ hcomp hm0 hm1 hm2 hm3 hm4
    let y := fun i => coord E (v i)
    have hysx : (∑ i, (y i).1) = 0 := by
      have ha0 := E.a_pos.ne'
      simp only [y, coord, hcen, centroid, Fin.sum_univ_three]
      field_simp; ring
    have hysy : (∑ i, (y i).2) = 0 := by
      have hb0 := E.b_pos.ne'
      simp only [y, coord, hcen, centroid, Fin.sum_univ_three]
      field_simp; ring
    have hncy : Noncollinear y := noncollinear_coord hv E
    have hμ_eq : ∀ i, μ i = perimeter E.a E.b / 3 := by
      let c0 : ℝ := perimeter E.a E.b / 3
      have hd_s : (μ 0 - c0) + (μ 1 - c0) + (μ 2 - c0) = 0 := by
        have hs' := hsum; simp only [Fin.sum_univ_three] at hs'
        dsimp only [c0]; linarith
      have hd_x : (μ 0 - c0) * (y 0).1 + (μ 1 - c0) * (y 1).1 + (μ 2 - c0) * (y 2).1 = 0 := by
        have hx0 : (∑ i, μ i * (y i).1) = 0 := hm0
        have hsx0 := hysx
        simp only [Fin.sum_univ_three] at hx0 hsx0
        linear_combination hx0 - c0 * hsx0
      have hd_y : (μ 0 - c0) * (y 0).2 + (μ 1 - c0) * (y 1).2 + (μ 2 - c0) * (y 2).2 = 0 := by
        have hy0 : (∑ i, μ i * (y i).2) = 0 := hm1
        have hsy0 := hysy
        simp only [Fin.sum_univ_three] at hy0 hsy0
        linear_combination hy0 - c0 * hsy0
      have hdet : ((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
          ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1) ≠ 0 := sub_ne_zero.mpr hncy
      have e1 : (μ 1 - c0) * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
          ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) = 0 := by
        linear_combination ((y 2).2 - (y 0).2) * hd_x - ((y 2).1 - (y 0).1) * hd_y +
          ((y 0).2 * (y 2).1 - (y 0).1 * (y 2).2) * hd_s
      have e2 : (μ 2 - c0) * (((y 1).1 - (y 0).1) * ((y 2).2 - (y 0).2) -
          ((y 1).2 - (y 0).2) * ((y 2).1 - (y 0).1)) = 0 := by
        linear_combination -((y 1).2 - (y 0).2) * hd_x + ((y 1).1 - (y 0).1) * hd_y +
          ((y 0).1 * (y 1).2 - (y 0).2 * (y 1).1) * hd_s
      have d1 : μ 1 - c0 = 0 := (mul_eq_zero.mp e1).resolve_right hdet
      have d2 : μ 2 - c0 = 0 := (mul_eq_zero.mp e2).resolve_right hdet
      have d0 : μ 0 - c0 = 0 := by linarith
      intro i; fin_cases i
      · exact sub_eq_zero.mp d0
      · exact sub_eq_zero.mp d1
      · exact sub_eq_zero.mp d2
    obtain ⟨_, hiso1, hiso2⟩ := zero_sum_unit_triple_isotropic hrad hysx hysy
    have heq_sl : E.a * axisSlope E.a E.b = E.b * axisSlope E.b E.a := by
      rw [← hm3, ← hm4]
      simp_rw [hμ_eq, ← Finset.mul_sum]
      change _ * (∑ i, (y i).1 ^ 2) = _ * (∑ i, (y i).2 ^ 2)
      rw [hiso1, hiso2]
    have hr : 0 < E.a / E.b := div_pos E.a_pos E.b_pos
    have hvr1 : virialRatio (E.a / E.b) = 1 := by
      have hs1 : axisSlope E.a E.b = axisSlope (E.a / E.b) 1 := by
        have := axisSlope_homog E.b_pos hr zero_lt_one
        rwa [mul_div_cancel₀ _ E.b_pos.ne', mul_one] at this
      have hs2 : axisSlope E.b E.a = axisSlope 1 (E.a / E.b) := by
        have := axisSlope_homog E.b_pos zero_lt_one hr
        rwa [mul_one, mul_div_cancel₀ _ E.b_pos.ne'] at this
      rw [hs1, hs2] at heq_sl
      unfold virialRatio
      rw [div_eq_one_iff_eq (axisSlope_pos zero_lt_one hr).ne']
      have hb0 := E.b_pos.ne'
      have hmul : E.b * (E.a / E.b * axisSlope (E.a / E.b) 1) =
          E.b * axisSlope 1 (E.a / E.b) := by
        rw [← heq_sl]; field_simp
      exact mul_left_cancel₀ hb0 hmul
    have hr_eq1 : E.a / E.b = 1 :=
      bijOn_virialRatio.2.1 hr (Set.mem_Ioi.mpr zero_lt_one) (hvr1.trans virialRatio_one.symm)
    exact (div_eq_one_iff_eq E.b_pos.ne').mp hr_eq1
  have h34 : E.a = E.b → IsEquilateral v := by
    intro hab
    obtain ⟨_, hiff, _⟩ := mathoverflow_429112 v hv
    obtain ⟨_, μ, hμ, hcomp, hm0, hm1, hm2, hm3, hm4⟩ := (hiff E).mp hE
    obtain ⟨hpos, hrad, _⟩ :=
      certificate_pos_contact_sum_unique hv E hμ hcomp hm0 hm1 hm2 hm3 hm4
    rw [← hab] at hm3 hm4
    have hC : 0 < E.a * axisSlope E.a E.a := mul_pos E.a_pos (axisSlope_pos E.a_pos E.a_pos)
    obtain ⟨_, _, _, hchord⟩ :=
      equiangular_of_isotropic_unit_triple hrad hpos hC hm0 hm1 hm2 hm3 hm4
    have hdist : ∀ i j : Fin 3, i ≠ j → euclidDist (v i) (v j) = Real.sqrt 3 * E.a := by
      intro i j hij
      have hsq : (euclidDist (v i) (v j)) ^ 2 = E.a ^ 2 * radiusSq (ptSub (coord E (v i))
          (coord E (v j))) := by
        rw [euclidDist_sq]; unfold radiusSq ptSub coord; rw [← hab]
        have ha0 := E.a_pos.ne'
        have hc := Real.cos_sq_add_sin_sq E.angle
        dsimp only; field_simp
        linear_combination -(((v i).1 - (v j).1) ^ 2 + ((v i).2 - (v j).2) ^ 2) * hc
      rw [hchord i j hij] at hsq
      unfold euclidDist
      have : ((v i).1 - (v j).1) ^ 2 + ((v i).2 - (v j).2) ^ 2 = (Real.sqrt 3 * E.a) ^ 2 := by
        rw [← euclidDist_sq, hsq, mul_pow, Real.sq_sqrt (by norm_num)]; ring
      rw [this, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 3) E.a_pos.le)]
    have d01 := hdist 0 1 (by omega)
    have d12 := hdist 1 2 (by omega)
    have d20 := hdist 2 0 (by omega)
    exact ⟨d01 ▸ mul_pos (Real.sqrt_pos.mpr (by norm_num)) E.a_pos,
      d12.trans d01.symm, d20.trans d01.symm⟩
  have h41 : IsEquilateral v → IsSteinerCircumellipse v E := by
    rintro ⟨hs_pos, h12s, h20s⟩
    set s := euclidDist (v 0) (v 1)
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let R : ℝ := s / Real.sqrt 3
    have hR : 0 < R := div_pos hs_pos hs3
    let g := centroid v
    let Ec : Ellipse := ⟨g, 0, R, R, hR, hR⟩
    have s01 : ((v 0).1 - (v 1).1) ^ 2 + ((v 0).2 - (v 1).2) ^ 2 = s ^ 2 :=
      (euclidDist_sq (v 0) (v 1)).symm
    have s12 : ((v 1).1 - (v 2).1) ^ 2 + ((v 1).2 - (v 2).2) ^ 2 = s ^ 2 := by
      rw [← euclidDist_sq, h12s]
    have s20 : ((v 2).1 - (v 0).1) ^ 2 + ((v 2).2 - (v 0).2) ^ 2 = s ^ 2 := by
      rw [← euclidDist_sq, h20s]
    have hrad_c : ∀ i : Fin 3, radiusSq (coord Ec (v i)) = 1 := by
      have hR2 : R ^ 2 = s ^ 2 / 3 := by simp only [R, div_pow, hs3_sq]
      have hrc : ∀ j : Fin 3,
          ((v j).1 - g.1) ^ 2 + ((v j).2 - g.2) ^ 2 = s ^ 2 / 3 →
          radiusSq (coord Ec (v j)) = 1 := fun j hj => by
        unfold radiusSq coord
        simp only [Ec, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, neg_zero,
          zero_add, div_pow, ← add_div, hR2, hj]
        exact div_self (div_pos (sq_pos_of_pos hs_pos) (by norm_num)).ne'
      have c0 : ((v 0).1 - g.1) ^ 2 + ((v 0).2 - g.2) ^ 2 = s ^ 2 / 3 := by
        simp only [g, centroid, Fin.sum_univ_three]
        linear_combination (2 / 9) * s01 + (2 / 9) * s20 - (1 / 9) * s12
      have c1 : ((v 1).1 - g.1) ^ 2 + ((v 1).2 - g.2) ^ 2 = s ^ 2 / 3 := by
        simp only [g, centroid, Fin.sum_univ_three]
        linear_combination (2 / 9) * s01 + (2 / 9) * s12 - (1 / 9) * s20
      have c2 : ((v 2).1 - g.1) ^ 2 + ((v 2).2 - g.2) ^ 2 = s ^ 2 / 3 := by
        simp only [g, centroid, Fin.sum_univ_three]
        linear_combination (2 / 9) * s12 + (2 / 9) * s20 - (1 / 9) * s01
      intro i; fin_cases i
      · exact hrc 0 c0
      · exact hrc 1 c1
      · exact hrc 2 c2
    have hysx : (∑ i, (coord Ec (v i)).1) = 0 := by
      simp only [coord, Ec, g, centroid, Fin.sum_univ_three, Real.cos_zero, Real.sin_zero,
        one_mul, zero_mul, add_zero]; ring
    have hysy : (∑ i, (coord Ec (v i)).2) = 0 := by
      simp only [coord, Ec, g, centroid, Fin.sum_univ_three, Real.cos_zero, Real.sin_zero,
        one_mul, zero_mul, neg_zero, zero_add]; ring
    obtain ⟨hiso0, hiso1, hiso2⟩ := zero_sum_unit_triple_isotropic hrad_c hysx hysy
    have hEc_least : Least v Ec := by
      rw [(mathoverflow_429112 v hv).2.1]
      refine ⟨fun i => (hrad_c i).le, ?_⟩
      let w0 : ℝ := (2 / 3) * Real.pi * R
      have hw0 : 0 ≤ w0 := by positivity
      refine ⟨fun _ => w0, fun _ => hw0,
        fun i => by dsimp only; rw [hrad_c i, sub_self, mul_zero],
        by dsimp only; rw [← Finset.mul_sum, hysx, mul_zero],
        by dsimp only; rw [← Finset.mul_sum, hysy, mul_zero],
        by dsimp only; simp_rw [mul_assoc]; rw [← Finset.mul_sum, hiso0, mul_zero],
        by dsimp only [Ec]; rw [← Finset.mul_sum, hiso1, axisSlope_self hR]; dsimp only [w0]; ring,
        by dsimp only [Ec]; rw [← Finset.mul_sum, hiso2, axisSlope_self hR]; dsimp only [w0]; ring⟩
    obtain ⟨⟨E0, _, huniq⟩, _, _⟩ := mathoverflow_429112 v hv
    have hreg : region E = region Ec := (huniq E hE).trans (huniq Ec hEc_least).symm
    have hpair : ({E.a, E.b} : Set ℝ) = {R, R} := (center_and_axes_eq_of_region_eq hreg).2
    have hEa : E.a = R := by
      have : E.a ∈ ({R, R} : Set ℝ) := hpair ▸ Set.mem_insert E.a {E.b}
      simpa using this
    have hEb : E.b = R := by
      have : E.b ∈ ({R, R} : Set ℝ) := hpair ▸ Set.mem_insert_of_mem E.a rfl
      simpa using this
    have hdet_sq : (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
        ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) ^ 2 = (3 / 4) * s ^ 4 := by
      have hheron : 4 * (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
          ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) ^ 2 =
          2 * ((((v 0).1 - (v 1).1) ^ 2 + ((v 0).2 - (v 1).2) ^ 2) *
               (((v 1).1 - (v 2).1) ^ 2 + ((v 1).2 - (v 2).2) ^ 2) +
               (((v 1).1 - (v 2).1) ^ 2 + ((v 1).2 - (v 2).2) ^ 2) *
               (((v 2).1 - (v 0).1) ^ 2 + ((v 2).2 - (v 0).2) ^ 2) +
               (((v 2).1 - (v 0).1) ^ 2 + ((v 2).2 - (v 0).2) ^ 2) *
               (((v 0).1 - (v 1).1) ^ 2 + ((v 0).2 - (v 1).2) ^ 2)) -
          (((v 0).1 - (v 1).1) ^ 2 + ((v 0).2 - (v 1).2) ^ 2) ^ 2 -
          (((v 1).1 - (v 2).1) ^ 2 + ((v 1).2 - (v 2).2) ^ 2) ^ 2 -
          (((v 2).1 - (v 0).1) ^ 2 + ((v 2).2 - (v 0).2) ^ 2) ^ 2 := by ring
      rw [s01, s12, s20] at hheron; linarith
    have hdet_abs : |((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
        ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)| = (Real.sqrt 3 / 2) * s ^ 2 := by
      refine (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp ?_
      rw [sq_abs, hdet_sq, mul_pow, div_pow, hs3_sq]; ring
    have hR2_area : E.a * E.b =
        2 * |((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
          ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)| / (3 * Real.sqrt 3) := by
      rw [hEa, hEb, hdet_abs]; simp only [R]
      have h1 : s / Real.sqrt 3 * (s / Real.sqrt 3) = s ^ 2 / 3 := by
        rw [← sq, div_pow, hs3_sq]
      have h2 : 2 * (Real.sqrt 3 / 2 * s ^ 2) / (3 * Real.sqrt 3) = s ^ 2 / 3 := by
        field_simp [hs3.ne']
      rw [h1, h2]
    refine ⟨hE.1, fun F hF => ?_⟩
    rw [hR2_area]
    exact (steiner_area_bound_and_attainment hv).1 F hF |>.1
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
         ⟨h23, fun h => h12 (h41 (h34 h))⟩,
         ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

/-! ### Section 7: Exact symmetric reduction and logarithmic asymptotics for isosceles triangles -/

private lemma minEnclosingPerimeter_eq_of_least {v : Triangle} {E : Ellipse} (hE : Least v E) :
    minEnclosingPerimeter v = perimeter E.a E.b := by
  unfold minEnclosingPerimeter
  refine le_antisymm (csInf_le ⟨0, fun _ ⟨F, _, hL⟩ => hL ▸
      (lt_trans (mul_pos (by norm_num : (0 : ℝ) < 4) (lt_max_of_lt_left F.a_pos))
        (four_mul_max_lt_perimeter F.a_pos F.b_pos)).le⟩
    ⟨E, hE.1, rfl⟩) ?_
  exact le_csInf ⟨perimeter E.a E.b, E, hE.1, rfl⟩ (fun _ ⟨F, hF, hL⟩ => hL ▸ hE.2 F hF)

/-- Exact high-aspect-ratio perimeter defect `r * (perimeter r 1 - 4 * r) / log r → 2`. -/
private lemma tendsto_perimeter_defect_log :
    Filter.Tendsto (fun r : ℝ => r * (perimeter r 1 - 4 * r) / Real.log r)
      Filter.atTop (nhds 2) := by
  have hsand : ∀ r : ℝ, 2 ≤ r →
      (1 / 2) * (r * axisSlope 1 r) ≤ r * (perimeter r 1 - 4 * r) ∧
      r * (perimeter r 1 - 4 * r) ≤ (1 / 2) * (r * axisSlope 1 r) + 2 := by
    intro r hr
    have hr0 : 0 < r := by linarith
    have hr2m1 : 0 < r ^ 2 - 1 := by nlinarith only [hr]
    have hsr : 0 < Real.sqrt (r ^ 2 - 1) := Real.sqrt_pos.mpr hr2m1
    have hsb : axisSlope 1 r =
        4 * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 2 / speed r 1 t := by
      rw [axisSlope_eq_four_integral zero_lt_one hr0]; congr 1
      have hs := intervalIntegral.integral_comp_sub_left
        (fun t => Real.cos t ^ 2 / speed 1 r t) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
      simp only [sub_self, sub_zero, Real.cos_pi_div_two_sub, speed_pi_div_two_sub] at hs
      simpa only [one_mul] using hs.symm
    let f : ℝ → ℝ := fun t => Real.sin t ^ 2 / (speed r 1 t + r * Real.cos t)
    let g : ℝ → ℝ := fun t => Real.sin t ^ 2 / (2 * speed r 1 t)
    have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), 0 < speed r 1 t + r * Real.cos t := by
      intro t ht
      have hc : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      exact add_pos_of_pos_of_nonneg (speed_pos hr0 zero_lt_one t) (mul_nonneg hr0.le hc)
    have hcf : ContinuousOn f (Set.Icc 0 (Real.pi / 2)) :=
      ContinuousOn.div (by fun_prop)
        ((continuous_speed r 1).add (by fun_prop)).continuousOn (fun t ht => (hden_pos t ht).ne')
    have hcg : Continuous g :=
      Continuous.div (by fun_prop) (continuous_const.mul (continuous_speed r 1))
        (fun t => (mul_pos two_pos (speed_pos hr0 zero_lt_one t)).ne')
    have hper : perimeter r 1 - 4 * r = 4 * ∫ t in (0 : ℝ)..(Real.pi / 2), f t := by
      rw [perimeter_eq_four_integral]
      have h1 : r = ∫ t in (0 : ℝ)..(Real.pi / 2), r * Real.cos t := by
        rw [intervalIntegral.integral_const_mul, integral_cos_quarter, mul_one]
      have h2 : (∫ t in (0 : ℝ)..(Real.pi / 2), speed r 1 t) - r =
          ∫ t in (0 : ℝ)..(Real.pi / 2), f t := by
        conv_lhs => arg 2; rw [h1]
        rw [← intervalIntegral.integral_sub
          ((continuous_speed r 1).intervalIntegrable (μ := MeasureTheory.volume) 0 (Real.pi / 2))
          ((by fun_prop : Continuous fun t => r * Real.cos t).intervalIntegrable
            (μ := MeasureTheory.volume) 0 (Real.pi / 2))]
        refine intervalIntegral.integral_congr (fun t ht => ?_)
        rw [Set.uIcc_of_le (half_pos Real.pi_pos).le] at ht
        simp only [f]
        rw [eq_div_iff (hden_pos t ht).ne']
        have hsq := speed_sq r 1 t
        linear_combination hsq
      linarith
    have hg_int : 4 * (∫ t in (0 : ℝ)..(Real.pi / 2), g t) = (1 / 2) * axisSlope 1 r := by
      rw [hsb]
      have : (∫ t in (0 : ℝ)..(Real.pi / 2), g t) =
          (1 / 2) * ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t ^ 2 / speed r 1 t := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun t _ => by simp only [g]; ring)
      rw [this]; ring
    have hif : IntervalIntegrable f MeasureTheory.volume 0 (Real.pi / 2) :=
      (hcf.mono (by rw [Set.uIcc_of_le (half_pos Real.pi_pos).le])).intervalIntegrable
    have hig : IntervalIntegrable g MeasureTheory.volume 0 (Real.pi / 2) :=
      hcg.intervalIntegrable 0 (Real.pi / 2)
    have hpt_ge : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2), g t ≤ f t := by
      intro t ht
      have hc : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have hrc : r * Real.cos t ≤ speed r 1 t := by
        rw [← Real.sqrt_sq (mul_nonneg hr0.le hc)]
        exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      exact div_le_div_of_nonneg_left (sq_nonneg _) (hden_pos t ht) (by linarith)
    have hge : (1 / 2) * (r * axisSlope 1 r) ≤ r * (perimeter r 1 - 4 * r) := by
      have hm := intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le hig hif hpt_ge
      have h4 : (1 / 2) * axisSlope 1 r ≤ perimeter r 1 - 4 * r := by linarith
      have := mul_le_mul_of_nonneg_left h4 hr0.le
      linarith
    refine ⟨hge, ?_⟩
    set δ : ℝ := 1 / Real.sqrt (r ^ 2 - 1)
    have hδ : 0 < δ := one_div_pos.mpr hsr
    have hδ_sq : δ ^ 2 = 1 / (r ^ 2 - 1) := by
      simp only [δ, div_pow, one_pow, Real.sq_sqrt hr2m1.le]
    let k : ℝ → ℝ := fun u => 1 / (u ^ 2 + δ ^ 2) ^ (1 : ℕ) / Real.sqrt (u ^ 2 + δ ^ 2)
    have hk_pos : ∀ u : ℝ, 0 < u ^ 2 + δ ^ 2 :=
      fun u => add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hδ)
    have hck : Continuous k :=
      Continuous.div
        (Continuous.div continuous_const (by fun_prop) (fun u => (pow_pos (hk_pos u) 1).ne'))
        (Continuous.sqrt (by fun_prop)) (fun u => (Real.sqrt_pos.mpr (hk_pos u)).ne')
    have hk_ftc : (∫ u in (0 : ℝ)..1, k u) = 1 / (δ ^ 2 * Real.sqrt (1 + δ ^ 2)) := by
      let K : ℝ → ℝ := fun u => u / (δ ^ 2 * Real.sqrt (u ^ 2 + δ ^ 2))
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt K (k u) u := by
        intro u _
        have hsq : HasDerivAt (fun x => Real.sqrt (x ^ 2 + δ ^ 2))
            (u / Real.sqrt (u ^ 2 + δ ^ 2)) u := by
          have hp : HasDerivAt (fun x => x ^ 2 + δ ^ 2) (2 * u) u := by
            simpa using (hasDerivAt_pow 2 u).add_const (δ ^ 2)
          convert hp.sqrt (hk_pos u).ne' using 1; ring
        have hden : HasDerivAt (fun x => δ ^ 2 * Real.sqrt (x ^ 2 + δ ^ 2))
            (δ ^ 2 * (u / Real.sqrt (u ^ 2 + δ ^ 2))) u := hsq.const_mul (δ ^ 2)
        have hsd0 : Real.sqrt (u ^ 2 + δ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (hk_pos u)).ne'
        have hd20 : δ ^ 2 ≠ 0 := (sq_pos_of_pos hδ).ne'
        have hq := (hasDerivAt_id' u).div hden (mul_ne_zero hd20 hsd0)
        have hv : (1 * (δ ^ 2 * Real.sqrt (u ^ 2 + δ ^ 2)) -
            u * (δ ^ 2 * (u / Real.sqrt (u ^ 2 + δ ^ 2)))) /
            (δ ^ 2 * Real.sqrt (u ^ 2 + δ ^ 2)) ^ 2 = k u := by
          have hss : Real.sqrt (u ^ 2 + δ ^ 2) ^ 2 = u ^ 2 + δ ^ 2 := Real.sq_sqrt (hk_pos u).le
          have hu20 : u ^ 2 + δ ^ 2 ≠ 0 := (hk_pos u).ne'
          simp only [k, pow_one]; field_simp
          rw [hss]; ring
        exact hv ▸ hq
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hck.intervalIntegrable 0 1)]
      simp [K]
    have hpt_le : ∀ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
        f t - g t ≤ (1 / (2 * (r ^ 2 - 1) * Real.sqrt (r ^ 2 - 1))) *
          (k (Real.cos t) * Real.sin t) := by
      intro t ht
      have hs_nn : 0 ≤ Real.sin t :=
        Real.sin_nonneg_of_mem_Icc ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩
      have hs_le1 : Real.sin t ≤ 1 := Real.sin_le_one t
      have hc_nn : 0 ≤ Real.cos t :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
      have hsp : 0 < speed r 1 t := speed_pos hr0 zero_lt_one t
      have hdp : 0 < speed r 1 t + r * Real.cos t := hden_pos t ht
      have hid : f t - g t =
          Real.sin t ^ 4 / (2 * speed r 1 t * (speed r 1 t + r * Real.cos t) ^ 2) := by
        have hsp0 := hsp.ne'; have hdp0 := hdp.ne'
        have hdiff : speed r 1 t - r * Real.cos t =
            Real.sin t ^ 2 / (speed r 1 t + r * Real.cos t) := by
          rw [eq_div_iff hdp0]; linear_combination speed_sq r 1 t
        have h1 : f t - g t = Real.sin t ^ 2 * (speed r 1 t - r * Real.cos t) /
            (2 * speed r 1 t * (speed r 1 t + r * Real.cos t)) := by
          simp only [f, g]; field_simp; ring
        rw [h1, hdiff]; field_simp
      rw [hid]
      have hnum : Real.sin t ^ 4 ≤ Real.sin t := by
        have h3 : Real.sin t ^ 3 ≤ 1 := pow_le_one₀ hs_nn (Real.sin_le_one t)
        calc Real.sin t ^ 4 = Real.sin t * Real.sin t ^ 3 := by ring
          _ ≤ Real.sin t * 1 := mul_le_mul_of_nonneg_left h3 hs_nn
          _ = Real.sin t := mul_one _
      have hden : 2 * speed r 1 t ^ 3 ≤ 2 * speed r 1 t * (speed r 1 t + r * Real.cos t) ^ 2 := by
        have hsq : speed r 1 t ^ 2 ≤ (speed r 1 t + r * Real.cos t) ^ 2 :=
          pow_le_pow_left₀ hsp.le (by linarith [mul_nonneg hr0.le hc_nn]) 2
        calc 2 * speed r 1 t ^ 3 = 2 * speed r 1 t * speed r 1 t ^ 2 := by ring
          _ ≤ 2 * speed r 1 t * (speed r 1 t + r * Real.cos t) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
      have hsp_eq : speed r 1 t =
          Real.sqrt (r ^ 2 - 1) * Real.sqrt (Real.cos t ^ 2 + δ ^ 2) := by
        unfold speed; rw [← Real.sqrt_mul hr2m1.le, hδ_sq]; congr 1
        have hsin2 : (1 * Real.sin t) ^ 2 = 1 - Real.cos t ^ 2 := by
          linarith [Real.cos_sq_add_sin_sq t]
        rw [hsin2]; have hne := hr2m1.ne'; field_simp; ring
      have hsp3 : speed r 1 t ^ 3 = (r ^ 2 - 1) * Real.sqrt (r ^ 2 - 1) *
          ((Real.cos t ^ 2 + δ ^ 2) * Real.sqrt (Real.cos t ^ 2 + δ ^ 2)) := by
        rw [hsp_eq]
        have q1 := Real.sq_sqrt hr2m1.le
        have q2 := Real.sq_sqrt (hk_pos (Real.cos t)).le
        calc (Real.sqrt (r ^ 2 - 1) * Real.sqrt (Real.cos t ^ 2 + δ ^ 2)) ^ 3
            = Real.sqrt (r ^ 2 - 1) ^ 2 * Real.sqrt (r ^ 2 - 1) *
              (Real.sqrt (Real.cos t ^ 2 + δ ^ 2) ^ 2 * Real.sqrt (Real.cos t ^ 2 + δ ^ 2)) := by
                ring
          _ = _ := by rw [q1, q2]
      calc Real.sin t ^ 4 / (2 * speed r 1 t * (speed r 1 t + r * Real.cos t) ^ 2)
          ≤ Real.sin t / (2 * speed r 1 t ^ 3) :=
            div_le_div₀ hs_nn hnum (by positivity) hden
        _ = (1 / (2 * (r ^ 2 - 1) * Real.sqrt (r ^ 2 - 1))) *
              (k (Real.cos t) * Real.sin t) := by
            rw [hsp3]; simp only [k, pow_one]
            have h1' := hr2m1.ne'; have h2' := hsr.ne'
            have h3' := (hk_pos (Real.cos t)).ne'
            have h4' := (Real.sqrt_pos.mpr (hk_pos (Real.cos t))).ne'
            field_simp
    have hint_le : (∫ t in (0 : ℝ)..(Real.pi / 2), (f t - g t)) ≤ 1 / (2 * r) := by
      have h1 := intervalIntegral.integral_mono_on (half_pos Real.pi_pos).le (hif.sub hig)
        ((by fun_prop : Continuous fun t =>
          (1 / (2 * (r ^ 2 - 1) * Real.sqrt (r ^ 2 - 1))) *
            (k (Real.cos t) * Real.sin t)).intervalIntegrable 0 (Real.pi / 2)) hpt_le
      have hk_cos : (∫ t in (0 : ℝ)..(Real.pi / 2), k (Real.cos t) * Real.sin t) =
          1 / (δ ^ 2 * Real.sqrt (1 + δ ^ 2)) :=
        (integral_comp_cos_quarter hck).trans hk_ftc
      rw [intervalIntegral.integral_const_mul, hk_cos] at h1
      have h1d : Real.sqrt (1 + δ ^ 2) = r / Real.sqrt (r ^ 2 - 1) := by
        rw [hδ_sq]
        have : 1 + 1 / (r ^ 2 - 1) = r ^ 2 / (r ^ 2 - 1) := by field_simp; ring
        rw [this, Real.sqrt_div (sq_nonneg r), Real.sqrt_sq hr0.le]
      have hval : 1 / (2 * (r ^ 2 - 1) * Real.sqrt (r ^ 2 - 1)) *
          (1 / (δ ^ 2 * Real.sqrt (1 + δ ^ 2))) = 1 / (2 * r) := by
        rw [h1d, hδ_sq]
        have h1' := hr2m1.ne'; have h2' := hsr.ne'; have h3' := hr0.ne'
        field_simp
      rwa [hval] at h1
    rw [intervalIntegral.integral_sub hif hig] at hint_le
    have h4 : perimeter r 1 - 4 * r - (1 / 2) * axisSlope 1 r ≤ 2 / r := by
      have h4i : 4 * ((∫ t in (0 : ℝ)..(Real.pi / 2), f t) -
          ∫ t in (0 : ℝ)..(Real.pi / 2), g t) ≤ 4 * (1 / (2 * r)) :=
        mul_le_mul_of_nonneg_left hint_le (by norm_num)
      have h4r : 4 * (1 / (2 * r)) = 2 / r := by ring
      linarith [hper, hg_int, h4i, h4r]
    have hm := mul_le_mul_of_nonneg_left h4 hr0.le
    have h2 : r * (2 / r) = 2 := mul_div_cancel₀ 2 hr0.ne'
    calc r * (perimeter r 1 - 4 * r)
        = (1 / 2) * (r * axisSlope 1 r) +
          r * (perimeter r 1 - 4 * r - (1 / 2) * axisSlope 1 r) := by ring
      _ ≤ (1 / 2) * (r * axisSlope 1 r) + r * (2 / r) := add_le_add_right hm _
      _ = (1 / 2) * (r * axisSlope 1 r) + 2 := by rw [h2]
  have hminor : Filter.Tendsto (fun r : ℝ => (r * axisSlope 1 r) / Real.log r)
      Filter.atTop (nhds 4) := by
    have h1 : Filter.Tendsto
        (fun r : ℝ => 4 + (4 * Real.log 4 - 4) / Real.log r +
          (r * axisSlope 1 r - 4 * (Real.log (4 * r) - 1)) / Real.log r)
        Filter.atTop (nhds 4) := by
      simpa using ((tendsto_const_nhds (x := (4 : ℝ))).add
        (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)).add
        (tendsto_axisSlope_minor_log.div_atTop Real.tendsto_log_atTop)
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
    have hlr : Real.log r ≠ 0 := (Real.log_pos (by linarith)).ne'
    rw [Real.log_mul (by norm_num) (by linarith)]
    field_simp; ring
  have hlo : Filter.Tendsto (fun r : ℝ => (1 / 2) * ((r * axisSlope 1 r) / Real.log r))
      Filter.atTop (nhds 2) := by
    convert hminor.const_mul (1 / 2) using 1; norm_num
  have hhi : Filter.Tendsto
      (fun r : ℝ => (1 / 2) * ((r * axisSlope 1 r) / Real.log r) + 2 / Real.log r)
      Filter.atTop (nhds 2) := by
    simpa using hlo.add (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
    have hlp : 0 < Real.log r := Real.log_pos (by linarith)
    have := div_le_div_of_nonneg_right (hsand r hr).1 hlp.le
    linarith [show (1 / 2) * (r * axisSlope 1 r) / Real.log r =
      (1 / 2) * ((r * axisSlope 1 r) / Real.log r) by ring]
  · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with r hr
    have hlp : 0 < Real.log r := Real.log_pos (by linarith)
    have := div_le_div_of_nonneg_right (hsand r hr).2 hlp.le
    linarith [show ((1 / 2) * (r * axisSlope 1 r) + 2) / Real.log r =
      (1 / 2) * ((r * axisSlope 1 r) / Real.log r) + 2 / Real.log r by ring]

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
  have hex_u : ∀ ε : ℝ, 0 < ε →
      Noncollinear (isoscelesTriangle ε h) ∧
      ∃! u : ℝ, u ∈ Set.Ioo (0 : ℝ) 1 ∧
        virialRatio ((h / ε) * u) = (1 - u ^ 2) / (2 * u ^ 2) := by
    intro ε hε
    have hT : 0 < h / ε := div_pos hh hε
    have hnc : Noncollinear (isoscelesTriangle ε h) := by
      unfold Noncollinear isoscelesTriangle; dsimp only
      have : (ε - -ε) * (h - 0) - (0 - 0) * (0 - -ε) = 2 * ε * h := by ring
      intro heq; linarith [mul_pos (mul_pos two_pos hε) hh]
    let φ : ℝ → ℝ := fun u => virialRatio ((h / ε) * u) - (1 - u ^ 2) / (2 * u ^ 2)
    have hmono : StrictMonoOn φ (Set.Ioo 0 1) := by
      intro u1 hu1 u2 hu2 hlt
      have hv : virialRatio ((h / ε) * u1) < virialRatio ((h / ε) * u2) :=
        strictMonoOn_virialRatio (mul_pos hT hu1.1) (mul_pos hT hu2.1)
          (mul_lt_mul_of_pos_left hlt hT)
      have hq : (1 - u2 ^ 2) / (2 * u2 ^ 2) < (1 - u1 ^ 2) / (2 * u1 ^ 2) := by
        rw [div_lt_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hu2.1))
          (mul_pos two_pos (sq_pos_of_pos hu1.1))]
        have : u1 ^ 2 < u2 ^ 2 := pow_lt_pow_left₀ hlt hu1.1.le two_ne_zero
        linarith
      dsimp only [φ]; linarith
    have hcont : ContinuousOn φ (Set.Ioi 0) := by
      refine (continuousOn_virialRatio.comp (continuous_const.mul continuous_id).continuousOn
        (fun u (hu : 0 < u) => mul_pos hT hu)).sub ?_
      exact ContinuousOn.div (by fun_prop) (by fun_prop)
        (fun u (hu : 0 < u) => (mul_pos two_pos (sq_pos_of_pos hu)).ne')
    let ulo : ℝ := min (1 / 2) (ε / (2 * h))
    have hulo0 : 0 < ulo := lt_min (by norm_num) (by positivity)
    have hulo_half : ulo ≤ 1 / 2 := min_le_left _ _
    have hφ_lo : φ ulo < 0 := by
      have hTu : (h / ε) * ulo < 1 := by
        have hle : ulo ≤ ε / (2 * h) := min_le_right _ _
        calc (h / ε) * ulo ≤ (h / ε) * (ε / (2 * h)) := mul_le_mul_of_nonneg_left hle hT.le
          _ = 1 / 2 := by have h0 := hε.ne'; have h1 := hh.ne'; field_simp
          _ < 1 := by norm_num
      have hv1 : virialRatio ((h / ε) * ulo) < 1 := by
        rw [← virialRatio_one]
        exact strictMonoOn_virialRatio (mul_pos hT hulo0) (Set.mem_Ioi.mpr zero_lt_one) hTu
      have hq1 : 1 < (1 - ulo ^ 2) / (2 * ulo ^ 2) := by
        rw [one_lt_div (mul_pos two_pos (sq_pos_of_pos hulo0))]
        nlinarith only [hulo0, hulo_half]
      dsimp only [φ]; linarith
    have hcont1 : ContinuousAt φ 1 :=
      (hcont 1 (Set.mem_Ioi.mpr zero_lt_one)).continuousAt (Ioi_mem_nhds zero_lt_one)
    have hφ1 : 0 < φ 1 := by
      simp only [φ, mul_one, one_pow, sub_self, zero_div, sub_zero]
      exact virialRatio_pos hT
    have hev1 := ((hcont1.tendsto.mono_left nhdsWithin_le_nhds).eventually (lt_mem_nhds hφ1)).and
      (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
    obtain ⟨u1, hφ_u1, hu1_gt, hu1_lt⟩ := hev1.frequently.exists
    have hle_lu : ulo ≤ u1 := by linarith
    obtain ⟨u, huI, hφu⟩ := intermediate_value_Icc hle_lu
      (hcont.mono (fun x hx => lt_of_lt_of_le hulo0 hx.1)) ⟨hφ_lo.le, hφ_u1.le⟩
    have hu_mem : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hulo0 huI.1, lt_of_le_of_lt huI.2 hu1_lt⟩
    refine ⟨hnc, u, ⟨hu_mem, sub_eq_zero.mp hφu⟩, ?_⟩
    rintro u' ⟨hu'_mem, hu'_eq⟩
    have hφu' : φ u' = 0 := sub_eq_zero.mpr hu'_eq
    exact hmono.injOn hu'_mem hu_mem (hφu'.trans hφu.symm)
  have hconstruct : ∀ (ε u : ℝ) (hε : 0 < ε) (hu : u ∈ Set.Ioo (0 : ℝ) 1),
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
      (h / Real.sqrt 3 < ε → 0 < cy ∧ cy < h / 3) := by
    intro ε u hε hu hvr cy a b
    have ha : 0 < a :=
      div_pos (mul_pos hε (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u)))
        (mul_pos two_pos hu.1)
    have hb : 0 < b :=
      div_pos (mul_pos hh (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg u))) two_pos
    let E : Ellipse := ⟨(0, cy), 0, a, b, ha, hb⟩
    have hu0 : 0 < u := hu.1
    have hu1 : u < 1 := hu.2
    have h1u2 : 0 < 1 + u ^ 2 := by positivity
    have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith only [hu0, hu1]
    have hnc : Noncollinear (isoscelesTriangle ε h) := (hex_u ε hε).1
    let sn : ℝ := 2 * u / (1 + u ^ 2)
    let cs : ℝ := (1 - u ^ 2) / (1 + u ^ 2)
    have hsn : 0 < sn := div_pos (mul_pos two_pos hu0) h1u2
    have hcs : 0 < cs := div_pos h1mu2 h1u2
    have hsc1 : sn ^ 2 + cs ^ 2 = 1 := by
      simp only [sn, cs, div_pow, ← add_div, div_eq_one_iff_eq (sq_pos_of_pos h1u2).ne']; ring
    have hc0 : coord E (isoscelesTriangle ε h 0) = (-sn, -cs) := by
      unfold coord isoscelesTriangle; simp only [E, a, b, cy, sn, cs, Real.cos_zero,
        Real.sin_zero, one_mul, zero_mul, add_zero, neg_zero, zero_add]
      have hε0 := hε.ne'; have hh0 := hh.ne'; have hu0' := hu0.ne'; have h10 := h1u2.ne'
      exact Prod.ext (by dsimp only; field_simp; ring) (by dsimp only; field_simp; ring)
    have hc1 : coord E (isoscelesTriangle ε h 1) = (sn, -cs) := by
      unfold coord isoscelesTriangle; simp only [E, a, b, cy, sn, cs, Real.cos_zero,
        Real.sin_zero, one_mul, zero_mul, add_zero, neg_zero, zero_add]
      have hε0 := hε.ne'; have hh0 := hh.ne'; have hu0' := hu0.ne'; have h10 := h1u2.ne'
      exact Prod.ext (by dsimp only; field_simp; ring) (by dsimp only; field_simp; ring)
    have hc2 : coord E (isoscelesTriangle ε h 2) = (0, 1) := by
      unfold coord isoscelesTriangle; simp only [E, a, b, cy, Real.cos_zero, Real.sin_zero,
        one_mul, zero_mul, add_zero, neg_zero, zero_add]
      have hh0 := hh.ne'; have h10 := h1u2.ne'
      exact Prod.ext (by dsimp only; simp) (by dsimp only; field_simp; ring)
    have hrad : ∀ i : Fin 3, radiusSq (coord E (isoscelesTriangle ε h i)) = 1 := by
      intro i; fin_cases i
      · change radiusSq (coord E (isoscelesTriangle ε h 0)) = 1
        rw [hc0]; unfold radiusSq; dsimp only; linarith
      · change radiusSq (coord E (isoscelesTriangle ε h 1)) = 1
        rw [hc1]; unfold radiusSq; dsimp only; linarith
      · change radiusSq (coord E (isoscelesTriangle ε h 2)) = 1
        rw [hc2]; unfold radiusSq; norm_num
    have hleast : Least (isoscelesTriangle ε h) E := by
      rw [(mathoverflow_429112 _ hnc).2.1]
      refine ⟨fun i => (hrad i).le, ?_⟩
      let m : ℝ := a * axisSlope a b / (2 * sn ^ 2)
      have hm : 0 < m := div_pos (mul_pos ha (axisSlope_pos ha hb)) (by positivity)
      let μ : Fin 3 → ℝ
        | 0 => m
        | 1 => m
        | 2 => 2 * m * cs
      have hba : b / a = (h / ε) * u := by
        simp only [a, b]
        have hε0 := hε.ne'; have hh0 := hh.ne'; have hu0' := hu0.ne'; have h10 := h1u2.ne'
        field_simp
      have hsl_eq : b * axisSlope b a = a * axisSlope a b * virialRatio (b / a) := by
        have hr : 0 < b / a := div_pos hb ha
        have s1 : axisSlope b a = axisSlope (b / a) 1 := by
          have := axisSlope_homog ha hr zero_lt_one
          rwa [mul_div_cancel₀ _ ha.ne', mul_one] at this
        have s2 : axisSlope a b = axisSlope 1 (b / a) := by
          have := axisSlope_homog ha zero_lt_one hr
          rwa [mul_one, mul_div_cancel₀ _ ha.ne'] at this
        rw [s1, s2]; unfold virialRatio
        have ha0 := ha.ne'; have hs0 := (axisSlope_pos zero_lt_one hr).ne'
        field_simp
      refine ⟨μ, fun i => by fin_cases i <;> dsimp only [μ] <;> positivity,
        fun i => by dsimp only; rw [hrad i, sub_self, mul_zero],
        by simp only [Fin.sum_univ_three, hc0, hc1, hc2, μ]; ring,
        by simp only [Fin.sum_univ_three, hc0, hc1, hc2, μ]; ring,
        by simp only [Fin.sum_univ_three, hc0, hc1, hc2, μ]; ring,
        ?_, ?_⟩
      · simp only [Fin.sum_univ_three, hc0, hc1, hc2, μ, E, m]
        have hsn0 := hsn.ne'; field_simp; ring
      · simp only [Fin.sum_univ_three, hc0, hc1, hc2, μ, E]
        rw [hsl_eq, hba, hvr]
        simp only [m, sn, cs]
        have hu0' := hu0.ne'; have h10 := h1u2.ne'
        field_simp; ring
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    let u0 : ℝ := 1 / Real.sqrt 3
    have hu0_mem : u0 ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      simp only [u0]; rw [div_lt_one hs3, ← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hu0_rhs : (1 - u0 ^ 2) / (2 * u0 ^ 2) = 1 := by
      simp only [u0, div_pow, one_pow, hs3_sq]; norm_num
    have hT : 0 < h / ε := div_pos hh hε
    have htri1 : ε < h / Real.sqrt 3 → h / 3 < cy ∧ cy < h / 2 := by
      intro hlt
      have hTu0 : 1 < (h / ε) * u0 := by
        simp only [u0]
        have : 1 < h / (ε * Real.sqrt 3) :=
          (one_lt_div (mul_pos hε hs3)).mpr ((lt_div_iff₀ hs3).mp hlt)
        convert this using 1; ring
      have hlt_u : u < u0 := by
        by_contra hge; push Not at hge
        have hv1 : 1 < virialRatio ((h / ε) * u) := by
          rw [← virialRatio_one]
          exact strictMonoOn_virialRatio (Set.mem_Ioi.mpr zero_lt_one) (mul_pos hT hu0)
            (lt_of_lt_of_le hTu0 (mul_le_mul_of_nonneg_left hge hT.le))
        have hq1 : (1 - u ^ 2) / (2 * u ^ 2) ≤ 1 := by
          rw [div_le_one (mul_pos two_pos (sq_pos_of_pos hu0))]
          have hsq' : 1 / 3 ≤ u ^ 2 := by
            have := pow_le_pow_left₀ hu0_mem.1.le hge 2
            simpa only [u0, div_pow, one_pow, hs3_sq] using this
          linarith only [hsq']
        linarith
      have hu2_lt : u ^ 2 < 1 / 3 := by
        have := pow_lt_pow_left₀ hlt_u hu0.le two_ne_zero
        simpa only [u0, div_pow, one_pow, hs3_sq] using this
      simp only [cy]
      exact ⟨by nlinarith only [hh, hu2_lt], by nlinarith only [hh, sq_pos_of_pos hu0]⟩
    have htri2 : ε = h / Real.sqrt 3 → cy = h / 3 := by
      intro heq
      have hTu0 : (h / ε) * u0 = 1 := by
        rw [heq]; simp only [u0]
        have hh0 := hh.ne'; have hs30 := hs3.ne'; field_simp
      have hu_eq : u = u0 :=
        (hex_u ε hε).2.unique ⟨hu, hvr⟩
          ⟨hu0_mem, by rw [hTu0, virialRatio_one, hu0_rhs]⟩
      simp only [cy, hu_eq, u0, div_pow, one_pow, hs3_sq]; ring
    have htri3 : h / Real.sqrt 3 < ε → 0 < cy ∧ cy < h / 3 := by
      intro hgt
      have hTu0 : (h / ε) * u0 < 1 := by
        simp only [u0]
        have : h / (ε * Real.sqrt 3) < 1 :=
          (div_lt_one (mul_pos hε hs3)).mpr ((div_lt_iff₀ hs3).mp hgt)
        convert this using 1; ring
      have hgt_u : u0 < u := by
        by_contra hle; push Not at hle
        have hv1 : virialRatio ((h / ε) * u) < 1 := by
          rw [← virialRatio_one]
          exact strictMonoOn_virialRatio (mul_pos hT hu0) (Set.mem_Ioi.mpr zero_lt_one)
            (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hT.le) hTu0)
        have hq1 : 1 ≤ (1 - u ^ 2) / (2 * u ^ 2) := by
          rw [one_le_div (mul_pos two_pos (sq_pos_of_pos hu0))]
          have hsq' : u ^ 2 ≤ 1 / 3 := by
            have := pow_le_pow_left₀ hu0.le hle 2
            simpa only [u0, div_pow, one_pow, hs3_sq] using this
          linarith only [hsq']
        linarith
      have hu2_gt : 1 / 3 < u ^ 2 := by
        have := pow_lt_pow_left₀ hgt_u hu0_mem.1.le two_ne_zero
        simpa only [u0, div_pow, one_pow, hs3_sq] using this
      simp only [cy]; exact ⟨by nlinarith only [hh, h1mu2], by nlinarith only [hh, hu2_gt]⟩
    exact ⟨hleast, htri1, htri2, htri3⟩
  refine ⟨hex_u, fun ε u hε hu hvr => hconstruct ε u hε hu hvr, ?_⟩
  let ufn : ℝ → ℝ := fun ε =>
    if hε : 0 < ε then Classical.choose (hex_u ε hε).2 else 1 / 2
  have hufn : ∀ {ε : ℝ} (hε : 0 < ε),
      ufn ε ∈ Set.Ioo (0 : ℝ) 1 ∧
      virialRatio ((h / ε) * ufn ε) = (1 - ufn ε ^ 2) / (2 * ufn ε ^ 2) := by
    intro ε hε; simp only [ufn, dif_pos hε]; exact (Classical.choose_spec (hex_u ε hε).2).1
  let rfn : ℝ → ℝ := fun ε => (h / ε) * ufn ε
  let cy : ℝ → ℝ := fun ε => h * (1 - ufn ε ^ 2) / 2
  let afn : ℝ → ℝ := fun ε => ε * (1 + ufn ε ^ 2) / (2 * ufn ε)
  let bfn : ℝ → ℝ := fun ε => h * (1 + ufn ε ^ 2) / 2
  let minorAxis : ℝ → ℝ := fun ε => min (afn ε) (bfn ε)
  have hT_top : Filter.Tendsto (fun ε : ℝ => h / ε)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simpa only [div_eq_mul_inv] using Filter.Tendsto.const_mul_atTop hh tendsto_inv_nhdsGT_zero
  have hu_zero : Filter.Tendsto ufn (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    let δ1 : ℝ := min (1 / 2) (δ / 2)
    have hδ1 : 0 < δ1 := lt_min (by norm_num) (half_pos hδ)
    have hδ1_lt1 : δ1 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    let C : ℝ := (1 - δ1 ^ 2) / (2 * δ1 ^ 2)
    have hC : 0 < C := div_pos (by nlinarith only [hδ1, hδ1_lt1]) (by positivity)
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), max 1 (C + 1) / δ1 < h / ε :=
      hT_top.eventually_gt_atTop _
    filter_upwards [hev, self_mem_nhdsWithin] with ε hbig (hε : 0 < ε)
    obtain ⟨hu_m, hvr⟩ := hufn hε
    have hlt : ufn ε < δ1 := by
      by_contra hge; push Not at hge
      have hTd : 1 < (h / ε) * δ1 :=
        lt_of_le_of_lt (le_max_left 1 (C + 1)) ((div_lt_iff₀ hδ1).mp hbig)
      have hTC : C < (h / ε) * δ1 :=
        lt_trans (by linarith [le_max_right 1 (C + 1)]) ((div_lt_iff₀ hδ1).mp hbig)
      have hvr_gt : C < virialRatio ((h / ε) * ufn ε) :=
        lt_trans hTC (lt_of_lt_of_le (virialRatio_bounds hTd).1
          (strictMonoOn_virialRatio.monotoneOn (Set.mem_Ioi.mpr (lt_trans zero_lt_one hTd))
            (mul_pos (div_pos hh hε) hu_m.1)
            (mul_le_mul_of_nonneg_left hge (div_pos hh hε).le)))
      have hrhs_le : (1 - ufn ε ^ 2) / (2 * ufn ε ^ 2) ≤ C := by
        simp only [C]
        rw [div_le_div_iff₀ (mul_pos two_pos (sq_pos_of_pos hu_m.1))
          (mul_pos two_pos (sq_pos_of_pos hδ1))]
        have hsq' : δ1 ^ 2 ≤ ufn ε ^ 2 := pow_le_pow_left₀ hδ1.le hge 2
        have hd' : (1 - δ1 ^ 2) * (2 * ufn ε ^ 2) - (1 - ufn ε ^ 2) * (2 * δ1 ^ 2) =
            2 * (ufn ε ^ 2 - δ1 ^ 2) := by ring
        linarith
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_m.1]
    exact lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (by linarith))
  have hr_top : Filter.Tendsto rfn (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    let M1 : ℝ := max 1 M
    have hM1 : 0 < M1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let V : ℝ := virialRatio M1
    have hV : 0 < V := virialRatio_pos hM1
    let T0 : ℝ := M1 * (2 + Real.sqrt (2 * V + 1))
    filter_upwards [hT_top.eventually_gt_atTop T0, self_mem_nhdsWithin] with ε hbig (hε : 0 < ε)
    obtain ⟨hu_m, hvr⟩ := hufn hε
    have hT : 0 < h / ε := div_pos hh hε
    have hge : M1 ≤ rfn ε := by
      by_contra hlt; push Not at hlt
      have hvr_lt : virialRatio (rfn ε) < V :=
        strictMonoOn_virialRatio (mul_pos hT hu_m.1) hM1 hlt
      have hT2 : (2 * V + 1) * M1 ^ 2 < (h / ε) ^ 2 := by
        have h1 : M1 * Real.sqrt (2 * V + 1) < h / ε := by
          simp only [T0] at hbig; linarith
        have h2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
        rw [mul_pow, Real.sq_sqrt (by positivity)] at h2; linarith
      have hr2 : rfn ε ^ 2 < M1 ^ 2 := pow_lt_pow_left₀ hlt (mul_pos hT hu_m.1).le two_ne_zero
      have hq : V < (1 - ufn ε ^ 2) / (2 * ufn ε ^ 2) := by
        have hid : (1 - ufn ε ^ 2) / (2 * ufn ε ^ 2) =
            ((h / ε) ^ 2 - rfn ε ^ 2) / (2 * rfn ε ^ 2) := by
          simp only [rfn]
          have hT0 := hT.ne'; have hu0 := hu_m.1.ne'; field_simp
        rw [hid, lt_div_iff₀ (mul_pos two_pos (sq_pos_of_pos (mul_pos hT hu_m.1)))]
        nlinarith only [hT2, hr2, hV]
      change virialRatio (rfn ε) = _ at hvr
      linarith
    exact le_trans (le_max_right 1 M) hge
  have hvr_asy : Filter.Tendsto
      (fun ε : ℝ => virialRatio (rfn ε) * Real.log (rfn ε) / rfn ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_virialRatio_log.comp hr_top
  have h1mu2 : Filter.Tendsto (fun ε : ℝ => 1 - ufn ε ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hu_zero.pow 2)
  have hr4_logr : Filter.Tendsto
      (fun ε : ℝ => 2 * rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (rfn ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hq : Filter.Tendsto
        (fun ε : ℝ => (1 - ufn ε ^ 2) / (virialRatio (rfn ε) * Real.log (rfn ε) / rfn ε ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have h0 : Filter.Tendsto
          (fun ε : ℝ => (1 - ufn ε ^ 2) / (virialRatio (rfn ε) * Real.log (rfn ε) / rfn ε ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 1)) :=
        h1mu2.div hvr_asy one_ne_zero
      rwa [div_self one_ne_zero] at h0
    refine hq.congr' ?_
    filter_upwards [hr_top.eventually_gt_atTop 2, self_mem_nhdsWithin] with ε hr2 (hε : 0 < ε)
    obtain ⟨hu_m, hvr⟩ := hufn hε
    have hr0 : 0 < rfn ε := by linarith
    have hlr : Real.log (rfn ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hvp : virialRatio (rfn ε) ≠ 0 := (virialRatio_pos hr0).ne'
    have hT0 : h / ε ≠ 0 := (div_pos hh hε).ne'
    have hu0 : ufn ε ≠ 0 := hu_m.1.ne'
    have heq : 2 * rfn ε ^ 2 * virialRatio (rfn ε) = (h / ε) ^ 2 * (1 - ufn ε ^ 2) := by
      change virialRatio (rfn ε) = _ at hvr
      rw [hvr]; simp only [rfn]; field_simp
    have h1 : 1 - ufn ε ^ 2 = 2 * rfn ε ^ 2 * virialRatio (rfn ε) / (h / ε) ^ 2 := by
      rw [heq, mul_div_cancel_left₀ _ (pow_ne_zero 2 hT0)]
    rw [h1]; field_simp
  have hlogr_logT : Filter.Tendsto
      (fun ε : ℝ => Real.log (rfn ε) / Real.log (h / ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    have hlog_eq : Filter.Tendsto
        (fun ε : ℝ => Real.log (2 * rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (rfn ε))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Filter.Tendsto
          (fun ε : ℝ => Real.log (2 * rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (rfn ε))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hr4_logr
      rwa [Real.log_one] at h0
    have hlogr_top : Filter.Tendsto (fun ε : ℝ => Real.log (rfn ε))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := Real.tendsto_log_atTop.comp hr_top
    have hinv : Filter.Tendsto (fun ε : ℝ => Real.log (h / ε) / Real.log (rfn ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have hlin : Filter.Tendsto
          (fun ε : ℝ => 2 + (Real.log 2) / (2 * Real.log (rfn ε)) -
            (1 / 2) * (Real.log (Real.log (rfn ε)) / Real.log (rfn ε)) -
            (1 / 2) * (Real.log (2 * rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (rfn ε))) /
              Real.log (rfn ε)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        have t1 : Filter.Tendsto (fun ε : ℝ => Real.log 2 / (2 * Real.log (rfn ε)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_const_nhds.div_atTop (Filter.Tendsto.const_mul_atTop two_pos hlogr_top)
        have t2 : Filter.Tendsto
            (fun ε : ℝ => Real.log (Real.log (rfn ε)) / Real.log (rfn ε))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := tendsto_log_div_r_atTop.comp hlogr_top
        have t3 : Filter.Tendsto
            (fun ε : ℝ => Real.log (2 * rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (rfn ε))) /
              Real.log (rfn ε))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := hlog_eq.div_atTop hlogr_top
        have h0 := (((tendsto_const_nhds (x := (2 : ℝ))).add t1).sub
          (t2.const_mul (1 / 2))).sub (t3.const_mul (1 / 2))
        convert h0 using 1; norm_num
      refine hlin.congr' ?_
      filter_upwards [hr_top.eventually_gt_atTop 3, hT_top.eventually_gt_atTop 2,
        self_mem_nhdsWithin] with ε hr3 hT2 _
      have hr0 : 0 < rfn ε := by linarith
      have hlr : 0 < Real.log (rfn ε) := Real.log_pos (by linarith)
      have hT0 : 0 < h / ε := by linarith
      have hr4p : 0 < rfn ε ^ 4 := pow_pos hr0 4
      have hT2p : 0 < (h / ε) ^ 2 := sq_pos_of_pos hT0
      rw [Real.log_div (mul_pos two_pos hr4p).ne' (mul_pos hT2p hlr).ne',
        Real.log_mul two_ne_zero hr4p.ne', Real.log_pow,
        Real.log_mul hT2p.ne' hlr.ne', Real.log_pow]
      have hlr0 := hlr.ne'; push_cast; field_simp; ring
    have h0 : Filter.Tendsto
        (fun ε : ℝ => (Real.log (h / ε) / Real.log (rfn ε))⁻¹)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2⁻¹) := hinv.inv₀ two_ne_zero
    simpa only [inv_div, one_div] using h0
  have hr4_logT : Filter.Tendsto
      (fun ε : ℝ => rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (h / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) := by
    have hp : Filter.Tendsto
        (fun ε : ℝ => (1 / 2) * (2 * rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (rfn ε))) *
          (Real.log (rfn ε) / Real.log (h / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) := by
      convert (hr4_logr.const_mul (1 / 2)).mul hlogr_logT using 1; norm_num
    refine hp.congr' ?_
    filter_upwards [hr_top.eventually_gt_atTop 3, hT_top.eventually_gt_atTop 2] with ε hr3 hT2
    have hlr : Real.log (rfn ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlT : Real.log (h / ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hT0 : (h / ε) ≠ 0 := by linarith
    field_simp
  have hu2_asy : Filter.Tendsto
      (fun ε : ℝ => ufn ε ^ 2 * (h / ε) / Real.sqrt (Real.log (h / ε)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
    have hsq := (Real.continuous_sqrt.tendsto (1 / 4)).comp hr4_logT
    have hs14 : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hs14] at hsq
    refine hsq.congr' ?_
    filter_upwards [hT_top.eventually_gt_atTop 2, self_mem_nhdsWithin] with ε hT2 (hε : 0 < ε)
    have hT : 0 < h / ε := by linarith
    have hlT : 0 < Real.log (h / ε) := Real.log_pos (by linarith)
    have hu0 : 0 < ufn ε := (hufn hε).1.1
    have hid : rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (h / ε)) =
        (ufn ε ^ 2 * (h / ε) / Real.sqrt (Real.log (h / ε))) ^ 2 := by
      simp only [rfn, div_pow, mul_pow, Real.sq_sqrt hlT.le]
      have hT0 := hT.ne'; have hl0 := hlT.ne'; field_simp
    change Real.sqrt (rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (h / ε))) = _
    rw [hid, Real.sqrt_sq
      (div_nonneg (mul_nonneg (sq_nonneg _) hT.le) (Real.sqrt_nonneg _))]
  have hcy_asy : Filter.Tendsto
      (fun ε : ℝ => (h / 2 - cy ε) / (ε * Real.sqrt (Real.log (h / ε))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) := by
    have hp : Filter.Tendsto
        (fun ε : ℝ => (1 / 2) * (ufn ε ^ 2 * (h / ε) / Real.sqrt (Real.log (h / ε))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) := by
      convert hu2_asy.const_mul (1 / 2) using 1; norm_num
    refine hp.congr' ?_
    filter_upwards [hT_top.eventually_gt_atTop 2, self_mem_nhdsWithin] with ε hT2 (hε : 0 < ε)
    have hsT : Real.sqrt (Real.log (h / ε)) ≠ 0 :=
      (Real.sqrt_pos.mpr (Real.log_pos (by linarith))).ne'
    have hε0 := hε.ne'
    simp only [cy]; field_simp; ring
  have hcy_lim : Filter.Tendsto cy (nhdsWithin 0 (Set.Ioi 0)) (nhds (h / 2)) := by
    simpa [cy] using (h1mu2.const_mul h).div_const 2
  have hmin_asy : Filter.Tendsto
      (fun ε : ℝ => minorAxis ε ^ 4 * Real.log (h / ε) / (h * ε) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) := by
    have h1pu2 : Filter.Tendsto (fun ε : ℝ => (1 + ufn ε ^ 2) ^ 4)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hu_zero.pow 2)).pow 4
    have hq : Filter.Tendsto
        (fun ε : ℝ => (1 + ufn ε ^ 2) ^ 4 / (16 * (rfn ε ^ 4 / ((h / ε) ^ 2 * Real.log (h / ε)))))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 4)) := by
      have hq4 : (1 / 4 : ℝ) = 1 / (16 * (1 / 4)) := by norm_num
      rw [hq4]; exact h1pu2.div (hr4_logT.const_mul 16) (by norm_num)
    refine hq.congr' ?_
    filter_upwards [hr_top.eventually_gt_atTop 2, hT_top.eventually_gt_atTop 2,
      self_mem_nhdsWithin] with ε hr2 hT2 (hε : 0 < ε)
    have hu0 : 0 < ufn ε := (hufn hε).1.1
    have h1p : 0 < 1 + ufn ε ^ 2 := by positivity
    have hab_lt : afn ε ≤ bfn ε := by
      have : 1 ≤ rfn ε := by linarith
      simp only [rfn] at this
      have h1 : ε ≤ h * ufn ε := by
        have := mul_le_mul_of_nonneg_left this hε.le
        rwa [mul_one, ← mul_assoc, mul_div_cancel₀ _ hε.ne'] at this
      simp only [afn, bfn]
      rw [div_le_div_iff₀ (mul_pos two_pos hu0) two_pos]
      nlinarith only [h1, h1p]
    have hm_eq : minorAxis ε = afn ε := min_eq_left hab_lt
    rw [hm_eq]; simp only [afn, rfn]
    have hε0 := hε.ne'; have hh0 := hh.ne'; have hu0' := hu0.ne'
    have hlT : Real.log (h / ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
    field_simp; ring
  have hper_asy : Filter.Tendsto
      (fun ε : ℝ => (minEnclosingPerimeter (isoscelesTriangle ε h) - 2 * h) /
        (ε * Real.sqrt (Real.log (h / ε))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
    have h1pu2 : Filter.Tendsto (fun ε : ℝ => (1 + ufn ε ^ 2) / 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (hu_zero.pow 2)).div_const 2
    have hdef : Filter.Tendsto
        (fun ε : ℝ => rfn ε * (perimeter (rfn ε) 1 - 4 * rfn ε) / Real.log (rfn ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := tendsto_perimeter_defect_log.comp hr_top
    have hcomb : Filter.Tendsto
        (fun ε : ℝ => 2 * (ufn ε ^ 2 * (h / ε) / Real.sqrt (Real.log (h / ε))) +
          ((1 + ufn ε ^ 2) / 2) *
            (1 / (ufn ε ^ 2 * (h / ε) / Real.sqrt (Real.log (h / ε)))) *
            (rfn ε * (perimeter (rfn ε) 1 - 4 * rfn ε) / Real.log (rfn ε)) *
            (Real.log (rfn ε) / Real.log (h / ε)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
      have hinv : Filter.Tendsto
          (fun ε : ℝ => 1 / (ufn ε ^ 2 * (h / ε) / Real.sqrt (Real.log (h / ε))))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / (1 / 2))) :=
        (tendsto_const_nhds (x := (1 : ℝ))).div hu2_asy (by norm_num)
      have hc2 : (2 : ℝ) = 2 * (1 / 2) + (1 / 2) * (1 / (1 / 2)) * 2 * (1 / 2) := by norm_num
      conv_rhs => rw [hc2]
      exact (hu2_asy.const_mul 2).add (((h1pu2.mul hinv).mul hdef).mul hlogr_logT)
    refine hcomb.congr' ?_
    filter_upwards [hr_top.eventually_gt_atTop 2, hT_top.eventually_gt_atTop 2,
      self_mem_nhdsWithin] with ε hr2 hT2 (hε : 0 < ε)
    obtain ⟨hu_m, hvr⟩ := hufn hε
    obtain ⟨hleast, _, _, _⟩ := hconstruct ε (ufn ε) hε hu_m hvr
    rw [minEnclosingPerimeter_eq_of_least hleast]
    change _ = (perimeter (afn ε) (bfn ε) - 2 * h) / (ε * Real.sqrt (Real.log (h / ε)))
    have ha : 0 < afn ε := div_pos (mul_pos hε (by positivity)) (mul_pos two_pos hu_m.1)
    have hba : bfn ε = afn ε * rfn ε := by
      simp only [afn, bfn, rfn]
      have hε0 := hε.ne'; have hu0 := hu_m.1.ne'; field_simp
    have hper_eq : perimeter (afn ε) (bfn ε) = afn ε * perimeter (rfn ε) 1 := by
      calc perimeter (afn ε) (bfn ε)
          = perimeter (bfn ε) (afn ε) := perimeter_comm _ _
        _ = perimeter (afn ε * rfn ε) (afn ε * 1) := by rw [hba, mul_one]
        _ = afn ε * perimeter (rfn ε) 1 := perimeter_homog (a := rfn ε) (b := 1) ha.le
    rw [hper_eq]
    have hε0 := hε.ne'; have hh0 := hh.ne'; have hu0 := hu_m.1.ne'
    have hlr : Real.log (rfn ε) ≠ 0 := (Real.log_pos (by linarith)).ne'
    have hlT_pos : 0 < Real.log (h / ε) := Real.log_pos (by linarith)
    have hlT := hlT_pos.ne'
    have hsT : Real.sqrt (Real.log (h / ε)) ≠ 0 := (Real.sqrt_pos.mpr hlT_pos).ne'
    have hsT2 : Real.sqrt (Real.log (h / ε)) ^ 2 = Real.log (h / ε) := Real.sq_sqrt hlT_pos.le
    set Lr : ℝ := Real.log (rfn ε)
    set LT : ℝ := Real.log (h / ε)
    set sLT : ℝ := Real.sqrt LT
    set Pr : ℝ := perimeter (rfn ε) 1
    have hLr0 : Lr ≠ 0 := hlr
    have hLT0 : LT ≠ 0 := hlT
    have hsLT0 : sLT ≠ 0 := hsT
    have hsLT2 : sLT ^ 2 = LT := hsT2
    simp only [afn]
    have hr_def : rfn ε = h / ε * ufn ε := rfl
    field_simp [hLr0, hLT0, hsLT0, hε0, hh0, hu0]
    rw [hsLT2, hr_def]; field_simp [hε0]; ring
  refine ⟨cy, minorAxis, ?_, hcy_asy, hcy_lim, hper_asy, hmin_asy⟩
  intro ε hε
  obtain ⟨hu_m, hvr⟩ := hufn hε
  have ha : 0 < afn ε := div_pos (mul_pos hε (by positivity)) (mul_pos two_pos hu_m.1)
  have hb : 0 < bfn ε := div_pos (mul_pos hh (by positivity)) two_pos
  obtain ⟨hleast, _, _, _⟩ := hconstruct ε (ufn ε) hε hu_m hvr
  exact ⟨lt_min ha hb, ⟨(0, cy ε), 0, afn ε, bfn ε, ha, hb⟩, hleast, rfl, rfl⟩

/-! ### Section 8: Inscribed ellipse supremum, sharp ratio range `(1, π / √3]`, and rigidity -/

private lemma integral_abs_dot_two_pi (e : Point) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), |e.1 * Real.cos t + e.2 * Real.sin t|) =
      4 * Real.sqrt (e.1 ^ 2 + e.2 ^ 2) := by
  set s : ℝ := Real.sqrt (e.1 ^ 2 + e.2 ^ 2)
  by_cases hs0 : s = 0
  · have hsq : e.1 ^ 2 + e.2 ^ 2 = 0 := by
      have hss : s ^ 2 = e.1 ^ 2 + e.2 ^ 2 := Real.sq_sqrt (by positivity)
      rw [hs0] at hss; linarith
    have he1 : e.1 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg e.2]) (sq_nonneg _))
    have he2 : e.2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg e.1]) (sq_nonneg _))
    simp [he1, he2, hs0]
  · have hs : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    have hu : radiusSq (e.1 / s, e.2 / s) = 1 := by
      unfold radiusSq; dsimp only
      have hne : e.1 ^ 2 + e.2 ^ 2 ≠ 0 := fun h0 => hs0 (by simp [s, h0])
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self hne]
    obtain ⟨α, hcα, hsα⟩ := exists_angle_of_unit hu
    have he1 : e.1 = s * Real.cos α := by rw [hcα, mul_div_cancel₀ _ hs.ne']
    have he2 : e.2 = s * Real.sin α := by rw [hsα, mul_div_cancel₀ _ hs.ne']
    let f : ℝ → ℝ := fun t => |e.1 * Real.cos t + e.2 * Real.sin t|
    have hcf : Continuous f := by dsimp only [f]; fun_prop
    have hper : ∀ t : ℝ, f (t + 2 * Real.pi) = f t := by
      intro t; simp only [f, Real.cos_add_two_pi, Real.sin_add_two_pi]
    change (∫ t in (0 : ℝ)..(2 * Real.pi), f t) = 4 * s
    rw [← integral_periodic_two_pi hcf hper α]
    have hsimp : ∀ t : ℝ, f (t + α) = s * |Real.cos t| := by
      intro t; dsimp only [f]
      have : e.1 * Real.cos (t + α) + e.2 * Real.sin (t + α) = s * Real.cos t := by
        rw [he1, he2, Real.cos_add, Real.sin_add]
        linear_combination s * Real.cos t * Real.cos_sq_add_sin_sq α
      rw [this, abs_mul, abs_of_pos hs]
    simp_rw [hsimp, intervalIntegral.integral_const_mul]
    have habs_cos : (∫ t in (0 : ℝ)..(2 * Real.pi), |Real.cos t|) = 4 := by
      have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => |Real.cos t|) MeasureTheory.volume a b :=
        fun a b => Real.continuous_cos.abs.intervalIntegrable a b
      have h12 := (intervalIntegral.integral_add_adjacent_intervals
        (hi 0 Real.pi) (hi Real.pi (2 * Real.pi))).symm
      have hhalf : (∫ t in Real.pi..(2 * Real.pi), |Real.cos t|) =
          ∫ t in (0 : ℝ)..Real.pi, |Real.cos t| := by
        have h1 := intervalIntegral.integral_comp_add_right (fun t => |Real.cos t|) Real.pi
          (a := 0) (b := Real.pi)
        rw [zero_add, show Real.pi + Real.pi = 2 * Real.pi by ring] at h1
        rw [← h1]
        exact intervalIntegral.integral_congr (fun t _ => by simp [Real.cos_add_pi])
      have h01 := (intervalIntegral.integral_add_adjacent_intervals
        (hi 0 (Real.pi / 2)) (hi (Real.pi / 2) Real.pi)).symm
      have hq2 : (∫ t in (Real.pi / 2)..Real.pi, |Real.cos t|) =
          ∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t| := by
        have h1 := intervalIntegral.integral_comp_sub_left (fun t => |Real.cos t|) Real.pi
          (a := Real.pi / 2) (b := Real.pi)
        rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at h1
        rw [← h1]
        exact intervalIntegral.integral_congr (fun t _ => by simp [Real.cos_pi_sub])
      have hq1 : (∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t|) = 1 := by
        have heq : (∫ t in (0 : ℝ)..(Real.pi / 2), |Real.cos t|) =
            ∫ t in (0 : ℝ)..(Real.pi / 2), Real.cos t := by
          refine intervalIntegral.integral_congr (fun t ht => ?_)
          rw [Set.uIcc_of_le (half_pos Real.pi_pos).le] at ht
          exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩)
        rw [heq, integral_cos_quarter]
      linarith
    rw [habs_cos]; ring

private lemma maxSide_pos {v : Triangle} (hv : Noncollinear v) : 0 < maxSide v := by
  have hd01 : 0 < euclidDist (v 0) (v 1) := by
    refine lt_of_le_of_ne (euclidDist_nonneg _ _) (fun h0 => ?_)
    have hsq : ((v 0).1 - (v 1).1) ^ 2 + ((v 0).2 - (v 1).2) ^ 2 = 0 := by
      rw [← euclidDist_sq, ← h0]; norm_num
    have e1 : (v 1).1 = (v 0).1 := by
      have := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((v 0).2 - (v 1).2)])
        (sq_nonneg ((v 0).1 - (v 1).1)))
      linarith
    have e2 : (v 1).2 = (v 0).2 := by
      have := sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg ((v 0).1 - (v 1).1)])
        (sq_nonneg ((v 0).2 - (v 1).2)))
      linarith
    apply hv; rw [e1, e2]; ring
  exact lt_of_lt_of_le hd01 (le_max_left _ _)

private lemma exists_inscribed_needle (v : Triangle) (i j k : Fin 3)
    (huniv : ({i, j, k} : Finset (Fin 3)) = Finset.univ)
    (hnc' : ((v j).1 - (v i).1) * ((v k).2 - (v i).2) ≠
      ((v j).2 - (v i).2) * ((v k).1 - (v i).1))
    (η : ℝ) (hη0 : 0 < η) (hη1 : η < 1 / 4) :
    ∃ E : Ellipse, Inscribed v E ∧
      2 * (1 - 2 * η) * euclidDist (v i) (v j) < perimeter E.a E.b := by
  set s := euclidDist (v i) (v j)
  have hs : 0 < s := by
    refine lt_of_le_of_ne (euclidDist_nonneg _ _) (fun h0 => ?_)
    have hsq : ((v i).1 - (v j).1) ^ 2 + ((v i).2 - (v j).2) ^ 2 = 0 := by
      rw [← euclidDist_sq]; change s ^ 2 = 0; rw [← h0]; norm_num
    have e1 : (v j).1 = (v i).1 := by
      have := sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg ((v i).2 - (v j).2)]) (sq_nonneg ((v i).1 - (v j).1)))
      linarith
    have e2 : (v j).2 = (v i).2 := by
      have := sq_eq_zero_iff.mp (le_antisymm
        (by linarith [sq_nonneg ((v i).1 - (v j).1)]) (sq_nonneg ((v i).2 - (v j).2)))
      linarith
    apply hnc'; rw [e1, e2]; ring
  have hu : radiusSq (((v j).1 - (v i).1) / s, ((v j).2 - (v i).2) / s) = 1 := by
    unfold radiusSq; dsimp only
    rw [div_pow, div_pow, ← add_div]
    have : ((v j).1 - (v i).1) ^ 2 + ((v j).2 - (v i).2) ^ 2 = s ^ 2 := by
      rw [← euclidDist_sq, euclidDist_comm]
    rw [this, div_self (sq_pos_of_pos hs).ne']
  obtain ⟨θ, hcθ, hsθ⟩ := exists_angle_of_unit hu
  have he1 : (v j).1 - (v i).1 = s * Real.cos θ := by rw [hcθ, mul_div_cancel₀ _ hs.ne']
  have he2 : (v j).2 - (v i).2 = s * Real.sin θ := by rw [hsθ, mul_div_cancel₀ _ hs.ne']
  let c : Point :=
    (((1 - η) / 2) * (v i).1 + ((1 - η) / 2) * (v j).1 + η * (v k).1,
     ((1 - η) / 2) * (v i).2 + ((1 - η) / 2) * (v j).2 + η * (v k).2)
  let det : ℝ := ((v j).1 - (v i).1) * ((v k).2 - (v i).2) -
    ((v j).2 - (v i).2) * ((v k).1 - (v i).1)
  have hdet : det ≠ 0 := sub_ne_zero.mpr hnc'
  let n : Point := (-Real.sin θ, Real.cos θ)
  let γ1 : ℝ := (n.1 * ((v k).2 - (v i).2) - n.2 * ((v k).1 - (v i).1)) / det
  let γ2 : ℝ := (((v j).1 - (v i).1) * n.2 - ((v j).2 - (v i).2) * n.1) / det
  have hn_dec : n.1 = γ1 * ((v j).1 - (v i).1) + γ2 * ((v k).1 - (v i).1) ∧
      n.2 = γ1 * ((v j).2 - (v i).2) + γ2 * ((v k).2 - (v i).2) := by
    simp only [γ1, γ2]
    constructor <;>
      (rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet];
       dsimp only [det]; ring)
  let a : ℝ := ((1 - 2 * η) / 2) * s
  have ha : 0 < a := mul_pos (by linarith) hs
  let b : ℝ := (η / 4) / (|γ1| + |γ2| + 1)
  have hb : 0 < b := div_pos (by linarith) (by positivity)
  let E : Ellipse := ⟨c, θ, a, b, ha, hb⟩
  have hinsc : Inscribed v E := by
    intro p hp
    let y := coord E p
    have hy : radiusSq y ≤ 1 := hp
    have hy1 : |y.1| ≤ 1 := by
      unfold radiusSq at hy; rw [abs_le]; constructor <;> nlinarith only [hy, sq_nonneg y.2]
    have hy2 : |y.2| ≤ 1 := by
      unfold radiusSq at hy; rw [abs_le]; constructor <;> nlinarith only [hy, sq_nonneg y.1]
    have hp_eq : p = (c.1 + ((1 - 2 * η) / 2) * y.1 * ((v j).1 - (v i).1) + b * y.2 * n.1,
        c.2 + ((1 - 2 * η) / 2) * y.1 * ((v j).2 - (v i).2) + b * y.2 * n.2) := by
      have hrot : rotPt θ (p.1 - c.1, p.2 - c.2) = (a * y.1, b * y.2) := by
        simp only [y, coord, E]
        have ha0 := ha.ne'; have hb0 := hb.ne'
        unfold rotPt; exact Prod.ext (by dsimp only; field_simp) (by dsimp only; field_simp)
      have hun := congrArg (unrotPt θ) hrot
      rw [unrotPt_rotPt] at hun
      have h1 : Real.cos θ * (a * y.1) - Real.sin θ * (b * y.2) = p.1 - c.1 :=
        (congrArg Prod.fst hun).symm
      have h2 : Real.sin θ * (a * y.1) + Real.cos θ * (b * y.2) = p.2 - c.2 :=
        (congrArg Prod.snd hun).symm
      have p1 : p.1 = c.1 + ((1 - 2 * η) / 2) * y.1 * ((v j).1 - (v i).1) + b * y.2 * n.1 := by
        have hr : ((1 - 2 * η) / 2) * y.1 * (s * Real.cos θ) + b * y.2 * (-Real.sin θ) =
            Real.cos θ * (((1 - 2 * η) / 2) * s * y.1) - Real.sin θ * (b * y.2) := by ring
        dsimp only [n]; rw [he1, add_assoc, hr]; exact (eq_add_of_sub_eq' h1.symm)
      have p2 : p.2 = c.2 + ((1 - 2 * η) / 2) * y.1 * ((v j).2 - (v i).2) + b * y.2 * n.2 := by
        have hr : ((1 - 2 * η) / 2) * y.1 * (s * Real.sin θ) + b * y.2 * Real.cos θ =
            Real.sin θ * (((1 - 2 * η) / 2) * s * y.1) + Real.cos θ * (b * y.2) := by ring
        dsimp only [n]; rw [he2, add_assoc, hr]; exact (eq_add_of_sub_eq' h2.symm)
      exact Prod.ext p1 p2
    let wi : ℝ := (1 - η) / 2 - ((1 - 2 * η) / 2) * y.1 - b * y.2 * (γ1 + γ2)
    let wj : ℝ := (1 - η) / 2 + ((1 - 2 * η) / 2) * y.1 + b * y.2 * γ1
    let wk : ℝ := η + b * y.2 * γ2
    have hbg : b * (|γ1| + |γ2|) ≤ η / 4 := by
      have hden : 0 < |γ1| + |γ2| + 1 :=
        add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg γ1) (abs_nonneg γ2)) zero_lt_one
      simp only [b]; rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (div_nonneg hη0.le (by norm_num))
    have hb1 : |b * y.2 * γ1| ≤ η / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hb]
      have h1 : b * |y.2| * |γ1| ≤ b * |γ1| := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy2 hb.le) (abs_nonneg γ1)
      have h2 : b * |γ1| ≤ b * (|γ1| + |γ2|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg γ2)) hb.le
      exact le_trans h1 (le_trans h2 hbg)
    have hb2 : |b * y.2 * γ2| ≤ η / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hb]
      have h1 : b * |y.2| * |γ2| ≤ b * |γ2| := by
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy2 hb.le) (abs_nonneg γ2)
      have h2 : b * |γ2| ≤ b * (|γ1| + |γ2|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg γ1)) hb.le
      exact le_trans h1 (le_trans h2 hbg)
    have hb12 : |b * y.2 * (γ1 + γ2)| ≤ η / 4 := by
      rw [abs_mul, abs_mul, abs_of_pos hb]
      have h1 : |γ1 + γ2| ≤ |γ1| + |γ2| := abs_add_le _ _
      have h2 : b * |y.2| * |γ1 + γ2| ≤ b * (|γ1| + |γ2|) := by
        calc b * |y.2| * |γ1 + γ2| ≤ b * 1 * (|γ1| + |γ2|) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hy2 hb.le) h1 (abs_nonneg _) (by positivity)
          _ = b * (|γ1| + |γ2|) := by ring
      linarith
    have hwi : 0 ≤ wi := by
      have : ((1 - 2 * η) / 2) * y.1 ≤ (1 - 2 * η) / 2 := by
        have := mul_le_mul_of_nonneg_left (abs_le.mp hy1).2 (by linarith : 0 ≤ (1 - 2 * η) / 2)
        linarith
      dsimp only [wi]; linarith [(abs_le.mp hb12).2]
    have hwj : 0 ≤ wj := by
      have : -((1 - 2 * η) / 2) ≤ ((1 - 2 * η) / 2) * y.1 := by
        have := mul_le_mul_of_nonneg_left (abs_le.mp hy1).1 (by linarith : 0 ≤ (1 - 2 * η) / 2)
        linarith
      dsimp only [wj]; linarith [(abs_le.mp hb1).1]
    have hwk : 0 ≤ wk := by dsimp only [wk]; linarith [(abs_le.mp hb2).1]
    let w : Fin 3 → ℝ := fun r => if r = i then wi else if r = j then wj else wk
    have hij : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · subst h; have := congrArg Finset.card huniv; simp at this
        have hle : ({i, k} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two; omega
      · subst h; have := congrArg Finset.card huniv; simp at this
        have hle : ({j, i} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two; omega
      · subst h; have := congrArg Finset.card huniv; simp at this
        have hle : ({i, j} : Finset (Fin 3)).card ≤ 2 := Finset.card_le_two; omega
    have hsum_w : ∀ f : Fin 3 → ℝ, (∑ r : Fin 3, w r * f r) =
        wi * f i + wj * f j + wk * f k := by
      intro f; rw [← huniv, Finset.sum_insert (by simp [hij.1, hij.2.1]),
        Finset.sum_insert (by simp [hij.2.2]), Finset.sum_singleton]
      simp [w, hij.1.symm, hij.2.1.symm, hij.2.2.symm]; ring
    refine ⟨w, fun r => by dsimp only [w]; split_ifs <;> assumption, ?_, ?_⟩
    · have := hsum_w (fun _ => 1); simp only [mul_one] at this
      rw [this]; dsimp only [wi, wj, wk]; ring
    · rw [hsum_w (fun r => (v r).1), hsum_w (fun r => (v r).2), hp_eq, hn_dec.1, hn_dec.2]
      dsimp only [c, wi, wj, wk]; exact Prod.ext (by ring) (by ring)
  have hper : 2 * (1 - 2 * η) * s < perimeter E.a E.b := by
    have h1 := four_mul_max_lt_perimeter E.a_pos E.b_pos
    have h2 : E.a ≤ max E.a E.b := le_max_left _ _
    have h3 : 4 * E.a = 2 * (1 - 2 * η) * s := by dsimp only [E, a]; ring
    linarith
  exact ⟨E, hinsc, hper⟩

/-- Exact, strictly unattained supremum of perimeters of ellipses inscribed in any noncollinear
triangle `v`: every nondegenerate inscribed ellipse satisfies `perimeter E.a E.b < 2 * maxSide v`,
and `supInscribedPerimeter v = 2 * maxSide v` via degenerate needle ellipses along a longest side.
-/
theorem inscribed_perimeter_sup_and_unattained (v : Triangle) (hv : Noncollinear v) :
    (∃ E : Ellipse, Inscribed v E) ∧
    (∀ E : Ellipse, Inscribed v E → perimeter E.a E.b < 2 * maxSide v) ∧
    supInscribedPerimeter v = 2 * maxSide v := by
  have hstrict : ∀ E : Ellipse, Inscribed v E → perimeter E.a E.b < 2 * maxSide v := by
    intro E hE
    have hcen_mem : E.center ∈ triangleHull v :=
      hE (by change radiusSq (coord E E.center) ≤ 1; unfold radiusSq coord; simp)
    obtain ⟨w, hw, hws, hcen_eq⟩ := hcen_mem
    have hbary_uniq : ∀ p q : Fin 3 → ℝ, (∑ i, p i) = (∑ i, q i) →
        (∑ i, p i * (v i).1) = (∑ i, q i * (v i).1) →
        (∑ i, p i * (v i).2) = (∑ i, q i * (v i).2) → p = q := by
      intro p q hs hx hy
      simp only [Fin.sum_univ_three] at hs hx hy
      have ds : (p 0 - q 0) + (p 1 - q 1) + (p 2 - q 2) = 0 := by linarith
      have dx : (p 0 - q 0) * (v 0).1 + (p 1 - q 1) * (v 1).1 + (p 2 - q 2) * (v 2).1 = 0 := by
        linarith
      have dy : (p 0 - q 0) * (v 0).2 + (p 1 - q 1) * (v 1).2 + (p 2 - q 2) * (v 2).2 = 0 := by
        linarith
      have hdet := sub_ne_zero.mpr hv
      have e1 : (p 1 - q 1) * (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
          ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) = 0 := by
        linear_combination ((v 2).2 - (v 0).2) * dx - ((v 2).1 - (v 0).1) * dy +
          ((v 0).2 * (v 2).1 - (v 0).1 * (v 2).2) * ds
      have e2 : (p 2 - q 2) * (((v 1).1 - (v 0).1) * ((v 2).2 - (v 0).2) -
          ((v 1).2 - (v 0).2) * ((v 2).1 - (v 0).1)) = 0 := by
        linear_combination -((v 1).2 - (v 0).2) * dx + ((v 1).1 - (v 0).1) * dy +
          ((v 0).1 * (v 1).2 - (v 0).2 * (v 1).1) * ds
      have d1 : p 1 - q 1 = 0 := (mul_eq_zero.mp e1).resolve_right hdet
      have d2 : p 2 - q 2 = 0 := (mul_eq_zero.mp e2).resolve_right hdet
      have d0 : p 0 - q 0 = 0 := by linarith
      ext i; fin_cases i
      · exact sub_eq_zero.mp d0
      · exact sub_eq_zero.mp d1
      · exact sub_eq_zero.mp d2
    let hfun : ℝ → ℝ := fun t => speed E.a E.b (t - E.angle)
    have hch : Continuous hfun := (continuous_speed E.a E.b).comp (by fun_prop)
    have hint_h : (∫ t in (0 : ℝ)..(2 * Real.pi), hfun t) = perimeter E.a E.b := by
      have hper : ∀ t : ℝ, speed E.a E.b (t + 2 * Real.pi) = speed E.a E.b t := fun t => by
        unfold speed; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
      have hs := integral_periodic_two_pi (continuous_speed E.a E.b) hper (-E.angle)
      simp only [← sub_eq_add_neg] at hs
      exact hs.trans (perimeter_eq_two_pi_integral E.a E.b).symm
    have hsupp : ∀ t : ℝ, ∃ δ : Fin 3 → ℝ, (∑ i, δ i) = 0 ∧ (∀ i, |δ i| ≤ w i) ∧
        hfun t = ∑ i, δ i * ((v i).1 * Real.cos t + (v i).2 * Real.sin t) := by
      intro t
      have hsp : 0 < hfun t := speed_pos E.a_pos E.b_pos (t - E.angle)
      let z0 : Point :=
        (E.a ^ 2 * Real.cos (t - E.angle) / hfun t,
         E.b ^ 2 * Real.sin (t - E.angle) / hfun t)
      let z : Point := unrotPt E.angle z0
      have hpm : (E.center.1 + z.1, E.center.2 + z.2) ∈ region E ∧
          (E.center.1 - z.1, E.center.2 - z.2) ∈ region E := by
        have hcz : coord E (E.center.1 + z.1, E.center.2 + z.2) = (z0.1 / E.a, z0.2 / E.b) := by
          have hr := rotPt_unrotPt E.angle z0
          unfold coord; dsimp only [z]
          rw [add_sub_cancel_left, add_sub_cancel_left]
          change ((rotPt E.angle (unrotPt E.angle z0)).1 / E.a,
            (rotPt E.angle (unrotPt E.angle z0)).2 / E.b) = _
          rw [hr]
        have hczm : coord E (E.center.1 - z.1, E.center.2 - z.2) =
            (-z0.1 / E.a, -z0.2 / E.b) := by
          have hr := rotPt_unrotPt E.angle z0
          have h1 := congrArg Prod.fst hr; have h2 := congrArg Prod.snd hr
          unfold coord rotPt at *; dsimp only [z] at *
          have : ∀ a b : ℝ, a - b - a = -b := fun a b => by ring
          simp only [this]
          exact Prod.ext (by dsimp only; congr 1; linarith) (by dsimp only; congr 1; linarith)
        have hrad1 : (z0.1 / E.a) ^ 2 + (z0.2 / E.b) ^ 2 = 1 := by
          have h1 : z0.1 / E.a = E.a * Real.cos (t - E.angle) / hfun t := by
            dsimp only [z0]; have ha0 := E.a_pos.ne'; field_simp
          have h2 : z0.2 / E.b = E.b * Real.sin (t - E.angle) / hfun t := by
            dsimp only [z0]; have hb0 := E.b_pos.ne'; field_simp
          rw [h1, h2, div_pow, div_pow, ← add_div, ← speed_sq E.a E.b (t - E.angle)]
          exact div_self (sq_pos_of_pos hsp).ne'
        constructor
        · change radiusSq (coord E _) ≤ 1; rw [hcz]; exact hrad1.le
        · change radiusSq (coord E _) ≤ 1; rw [hczm]; unfold radiusSq; dsimp only
          have hneg : (-z0.1 / E.a) ^ 2 + (-z0.2 / E.b) ^ 2 =
              (z0.1 / E.a) ^ 2 + (z0.2 / E.b) ^ 2 := by ring
          rw [hneg]; exact hrad1.le
      obtain ⟨wp, hwp, hwps, hp_eq⟩ := hE hpm.1
      obtain ⟨wm, hwm, hwms, hm_eq⟩ := hE hpm.2
      have hmid : (fun i => (wp i + wm i) / 2) = w := by
        refine hbary_uniq _ w ?_ ?_ ?_
        · simp only [Fin.sum_univ_three] at hwps hwms hws ⊢; linarith
        · have c1 := congrArg Prod.fst hcen_eq
          have p1 := congrArg Prod.fst hp_eq
          have m1 := congrArg Prod.fst hm_eq
          simp only [Fin.sum_univ_three] at c1 p1 m1 ⊢; linarith
        · have c2 := congrArg Prod.snd hcen_eq
          have p2 := congrArg Prod.snd hp_eq
          have m2 := congrArg Prod.snd hm_eq
          simp only [Fin.sum_univ_three] at c2 p2 m2 ⊢; linarith
      let δ : Fin 3 → ℝ := fun i => (wp i - wm i) / 2
      have hδs : (∑ i, δ i) = 0 := by
        simp only [δ, Fin.sum_univ_three] at hwps hwms ⊢; linarith
      have hδb : ∀ i, |δ i| ≤ w i := fun i => by
        have hwi : (wp i + wm i) / 2 = w i := congrFun hmid i
        rw [abs_le]; dsimp only [δ]; constructor <;> linarith [hwp i, hwm i]
      have hz1 : z.1 = ∑ i, δ i * (v i).1 := by
        have p1 := congrArg Prod.fst hp_eq; have m1 := congrArg Prod.fst hm_eq
        simp only [δ, Fin.sum_univ_three] at p1 m1 ⊢; linarith
      have hz2 : z.2 = ∑ i, δ i * (v i).2 := by
        have p2 := congrArg Prod.snd hp_eq; have m2 := congrArg Prod.snd hm_eq
        simp only [δ, Fin.sum_univ_three] at p2 m2 ⊢; linarith
      have hzdot : z.1 * Real.cos t + z.2 * Real.sin t = hfun t := by
        have hrot : Real.cos E.angle * Real.cos t + Real.sin E.angle * Real.sin t =
            Real.cos (t - E.angle) ∧
            -Real.sin E.angle * Real.cos t + Real.cos E.angle * Real.sin t =
            Real.sin (t - E.angle) := by
          rw [Real.cos_sub, Real.sin_sub]; constructor <;> ring
        dsimp only [z, unrotPt]
        have h1 : (Real.cos E.angle * z0.1 - Real.sin E.angle * z0.2) * Real.cos t +
            (Real.sin E.angle * z0.1 + Real.cos E.angle * z0.2) * Real.sin t =
            z0.1 * Real.cos (t - E.angle) + z0.2 * Real.sin (t - E.angle) := by
          rw [← hrot.1, ← hrot.2]; ring
        rw [h1]; dsimp only [z0]
        have hnum : E.a ^ 2 * Real.cos (t - E.angle) / hfun t * Real.cos (t - E.angle) +
            E.b ^ 2 * Real.sin (t - E.angle) / hfun t * Real.sin (t - E.angle) =
            ((E.a * Real.cos (t - E.angle)) ^ 2 + (E.b * Real.sin (t - E.angle)) ^ 2) /
              hfun t := by ring
        rw [hnum, ← speed_sq E.a E.b (t - E.angle)]
        dsimp only [hfun]; rw [sq, mul_div_cancel_right₀ _ hsp.ne']
      refine ⟨δ, hδs, hδb, ?_⟩
      rw [← hzdot, hz1, hz2, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    let e0 : Point := ((v 2).1 - (v 1).1, (v 2).2 - (v 1).2)
    let e1 : Point := ((v 0).1 - (v 2).1, (v 0).2 - (v 2).2)
    let e2 : Point := ((v 1).1 - (v 0).1, (v 1).2 - (v 0).2)
    let s0 : ℝ := euclidDist (v 1) (v 2)
    let s1 : ℝ := euclidDist (v 2) (v 0)
    let s2 : ℝ := euclidDist (v 0) (v 1)
    have hs0_le : s0 ≤ maxSide v := le_trans (le_max_left _ _) (le_max_right _ _)
    have hs1_le : s1 ≤ maxSide v := le_trans (le_max_right _ _) (le_max_right _ _)
    have hs2_le : s2 ≤ maxSide v := le_max_left _ _
    have hs0_eq : Real.sqrt (e0.1 ^ 2 + e0.2 ^ 2) = s0 := euclidDist_comm (v 2) (v 1)
    have hs1_eq : Real.sqrt (e1.1 ^ 2 + e1.2 ^ 2) = s1 := euclidDist_comm (v 0) (v 2)
    have hs2_eq : Real.sqrt (e2.1 ^ 2 + e2.2 ^ 2) = s2 := euclidDist_comm (v 1) (v 0)
    have hM_pos : 0 < maxSide v := maxSide_pos hv
    have hw_sum : w 0 + w 1 + w 2 = 1 := by simpa only [Fin.sum_univ_three] using hws
    by_cases hall : ∀ i : Fin 3, w i ≤ 1 / 2
    · let c0 : ℝ := 1 - 2 * w 0
      let c1 : ℝ := 1 - 2 * w 1
      let c2 : ℝ := 1 - 2 * w 2
      have hc0 : 0 ≤ c0 := by dsimp only [c0]; linarith [hall 0]
      have hc1 : 0 ≤ c1 := by dsimp only [c1]; linarith [hall 1]
      have hc2 : 0 ≤ c2 := by dsimp only [c2]; linarith [hall 2]
      have hcsum : c0 + c1 + c2 = 1 := by dsimp only [c0, c1, c2]; linarith
      let ad : Point → ℝ → ℝ := fun e t => |e.1 * Real.cos t + e.2 * Real.sin t|
      let Φ : ℝ → ℝ := fun t =>
        (c0 / 2) * ad e0 t + (c1 / 2) * ad e1 t + (c2 / 2) * ad e2 t
      have hcΦ : Continuous Φ := by dsimp only [Φ, ad]; fun_prop
      have hpt : ∀ t : ℝ, hfun t ≤ Φ t := by
        intro t
        obtain ⟨δ, hδs, hδb, hfeq⟩ := hsupp t
        rw [hfeq]; simp only [Fin.sum_univ_three] at hδs ⊢
        set α0 := (v 0).1 * Real.cos t + (v 0).2 * Real.sin t
        set α1 := (v 1).1 * Real.cos t + (v 1).2 * Real.sin t
        set α2 := (v 2).1 * Real.cos t + (v 2).2 * Real.sin t
        have ha0 : ad e0 t = |α2 - α1| := by dsimp only [ad, e0, α1, α2]; congr 1; ring
        have ha1 : ad e1 t = |α0 - α2| := by dsimp only [ad, e1, α0, α2]; congr 1; ring
        have ha2 : ad e2 t = |α1 - α0| := by dsimp only [ad, e2, α0, α1]; congr 1; ring
        dsimp only [Φ]; rw [ha0, ha1, ha2]
        have hord : ∀ (x0 x1 x2 d0 d1 d2 b0 b1 b2 : ℝ),
            x0 ≤ x1 → x1 ≤ x2 → d0 + d1 + d2 = 0 → b0 + b1 + b2 = 1 →
            |d0| ≤ b0 → |d2| ≤ b2 →
            d0 * x0 + d1 * x1 + d2 * x2 ≤
              ((1 - 2 * b0) / 2) * |x2 - x1| + ((1 - 2 * b1) / 2) * |x0 - x2| +
              ((1 - 2 * b2) / 2) * |x1 - x0| := by
          intro x0 x1 x2 d0 d1 d2 b0 b1 b2 hx01 hx12 hd hb hd0 hd2
          rw [abs_of_nonneg (by linarith : 0 ≤ x2 - x1),
            abs_of_nonpos (by linarith : x0 - x2 ≤ 0),
            abs_of_nonneg (by linarith : 0 ≤ x1 - x0)]
          have hl : d0 * x0 + d1 * x1 + d2 * x2 = (-d0) * (x1 - x0) + d2 * (x2 - x1) := by
            linear_combination x1 * hd
          have hr : ((1 - 2 * b0) / 2) * (x2 - x1) + ((1 - 2 * b1) / 2) * -(x0 - x2) +
              ((1 - 2 * b2) / 2) * (x1 - x0) = b0 * (x1 - x0) + b2 * (x2 - x1) := by
            linear_combination -(x2 - x0) * hb
          rw [hl, hr]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hd0).1]) (by linarith))
            (mul_le_mul_of_nonneg_right (abs_le.mp hd2).2 (by linarith))
        have b0 := hδb 0; have b1 := hδb 1; have b2 := hδb 2
        dsimp only [c0, c1, c2]
        rcases le_total α0 α1 with h01 | h10
        · rcases le_total α1 α2 with h12 | h21
          · exact hord α0 α1 α2 (δ 0) (δ 1) (δ 2) (w 0) (w 1) (w 2) h01 h12 hδs hw_sum b0 b2
          · rcases le_total α0 α2 with h02 | h20
            · have := hord α0 α2 α1 (δ 0) (δ 2) (δ 1) (w 0) (w 2) (w 1) h02 h21
                (by linarith) (by linarith) b0 b1
              rw [abs_sub_comm α1 α2, abs_sub_comm α0 α1, abs_sub_comm α2 α0] at this; linarith
            · have := hord α2 α0 α1 (δ 2) (δ 0) (δ 1) (w 2) (w 0) (w 1) h20 h01
                (by linarith) (by linarith) b2 b1
              linarith
        · rcases le_total α0 α2 with h02 | h20
          · have := hord α1 α0 α2 (δ 1) (δ 0) (δ 2) (w 1) (w 0) (w 2) h10 h02
              (by linarith) (by linarith) b1 b2
            rw [abs_sub_comm α2 α0, abs_sub_comm α1 α2, abs_sub_comm α0 α1] at this; linarith
          · rcases le_total α1 α2 with h12 | h21
            · have := hord α1 α2 α0 (δ 1) (δ 2) (δ 0) (w 1) (w 2) (w 0) h12 h20
                (by linarith) (by linarith) b1 b0
              linarith
            · have := hord α2 α1 α0 (δ 2) (δ 1) (δ 0) (w 2) (w 1) (w 0) h21 h10
                (by linarith) (by linarith) b2 b0
              rw [abs_sub_comm α0 α1, abs_sub_comm α2 α0, abs_sub_comm α1 α2] at this; linarith
      have hint_Φ : (∫ t in (0 : ℝ)..(2 * Real.pi), Φ t) ≤ 2 * maxSide v := by
        have i0 : IntervalIntegrable (fun t => (c0 / 2) * ad e0 t) MeasureTheory.volume
            0 (2 * Real.pi) := (by dsimp only [ad]; fun_prop : Continuous _).intervalIntegrable _ _
        have i1 : IntervalIntegrable (fun t => (c1 / 2) * ad e1 t) MeasureTheory.volume
            0 (2 * Real.pi) := (by dsimp only [ad]; fun_prop : Continuous _).intervalIntegrable _ _
        have i2 : IntervalIntegrable (fun t => (c2 / 2) * ad e2 t) MeasureTheory.volume
            0 (2 * Real.pi) := (by dsimp only [ad]; fun_prop : Continuous _).intervalIntegrable _ _
        have heval : (∫ t in (0 : ℝ)..(2 * Real.pi), Φ t) =
            2 * (c0 * s0 + c1 * s1 + c2 * s2) := by
          dsimp only [Φ]
          rw [intervalIntegral.integral_add (i0.add i1) i2, intervalIntegral.integral_add i0 i1,
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul,
            integral_abs_dot_two_pi e0, integral_abs_dot_two_pi e1, integral_abs_dot_two_pi e2,
            hs0_eq, hs1_eq, hs2_eq]
          ring
        rw [heval]
        calc 2 * (c0 * s0 + c1 * s1 + c2 * s2)
            ≤ 2 * (c0 * maxSide v + c1 * maxSide v + c2 * maxSide v) := by
              have a0 := mul_le_mul_of_nonneg_left hs0_le hc0
              have a1 := mul_le_mul_of_nonneg_left hs1_le hc1
              have a2 := mul_le_mul_of_nonneg_left hs2_le hc2
              linarith
          _ = 2 * maxSide v := by linear_combination 2 * maxSide v * hcsum
      have hne_fn : ∃ t0 ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 < Φ t0 - hfun t0 := by
        by_contra hzero; push Not at hzero
        have heq_all : ∀ t : ℝ, Φ t = hfun t := by
          intro t
          let k : ℤ := ⌊t / (2 * Real.pi)⌋
          let t' : ℝ := t - k * (2 * Real.pi)
          have h2pi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
          have ht' : t' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
            have h1 := Int.floor_le (t / (2 * Real.pi))
            have h2 := (Int.lt_floor_add_one (t / (2 * Real.pi))).le
            have m1 := (le_div_iff₀ h2pi).mp h1
            have m2 := (div_le_iff₀ h2pi).mp h2
            dsimp only [t', k]; constructor <;> linarith
          have hper_Φ : Φ t = Φ t' := by
            have hct : Real.cos t = Real.cos t' := by
              have : t = t' + k * (2 * Real.pi) := by dsimp only [t']; ring
              conv_lhs => rw [this]; exact Real.cos_add_int_mul_two_pi t' k
            have hst : Real.sin t = Real.sin t' := by
              have : t = t' + k * (2 * Real.pi) := by dsimp only [t']; ring
              conv_lhs => rw [this]; exact Real.sin_add_int_mul_two_pi t' k
            simp only [Φ, ad, hct, hst]
          have hper_h : hfun t = hfun t' := by
            have : t - E.angle = (t' - E.angle) + k * (2 * Real.pi) := by dsimp only [t']; ring
            dsimp only [hfun]; unfold speed; rw [this, Real.cos_add_int_mul_two_pi,
              Real.sin_add_int_mul_two_pi]
          rw [hper_Φ, hper_h]
          linarith [hzero t' ht', hpt t']
        have hcorner : ∀ (ck : ℝ) (ek ea eb : Point) (ca cb : ℝ),
            0 < ck → 0 ≤ ca → 0 ≤ cb → 0 < Real.sqrt (ek.1 ^ 2 + ek.2 ^ 2) →
            (∀ t : ℝ, (ck / 2) * ad ek t + (ca / 2) * ad ea t + (cb / 2) * ad eb t = hfun t) →
            False := by
          intro ck ek ea eb ca cb hck hca hcb hsk hfeq
          set sk := Real.sqrt (ek.1 ^ 2 + ek.2 ^ 2)
          have hu : radiusSq (ek.1 / sk, ek.2 / sk) = 1 := by
            have hne : ek.1 ^ 2 + ek.2 ^ 2 ≠ 0 := by
              have hss : sk ^ 2 = ek.1 ^ 2 + ek.2 ^ 2 := Real.sq_sqrt (by positivity)
              rw [← hss]; exact (sq_pos_of_pos hsk).ne'
            unfold radiusSq; dsimp only
            rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self hne]
          obtain ⟨α, hcα, hsα⟩ := exists_angle_of_unit hu
          have hek1 : ek.1 = sk * Real.cos α := by rw [hcα, mul_div_cancel₀ _ hsk.ne']
          have hek2 : ek.2 = sk * Real.sin α := by rw [hsα, mul_div_cancel₀ _ hsk.ne']
          let t0 : ℝ := α + Real.pi / 2
          have had_k : ∀ τ : ℝ, 0 < τ → τ < Real.pi / 2 →
              ad ek (t0 + τ) + ad ek (t0 - τ) - 2 * ad ek t0 = 2 * sk * Real.sin τ := by
            intro τ hτ0 hτ1
            have heval : ∀ r : ℝ, ek.1 * Real.cos (t0 + r) + ek.2 * Real.sin (t0 + r) =
                -sk * Real.sin r := by
              intro r; dsimp only [t0]; rw [hek1, hek2]
              have h1 : α + Real.pi / 2 + r = (r + α) + Real.pi / 2 := by ring
              rw [h1, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_add, Real.cos_add]
              linear_combination -sk * Real.sin r * Real.cos_sq_add_sin_sq α
            have h0 : ad ek t0 = 0 := by
              dsimp only [ad]; have := heval 0; rw [add_zero, Real.sin_zero, mul_zero] at this
              rw [this, abs_zero]
            have hp : ad ek (t0 + τ) = sk * Real.sin τ := by
              dsimp only [ad]; rw [heval τ, neg_mul, abs_neg,
                abs_of_pos (mul_pos hsk (Real.sin_pos_of_pos_of_lt_pi hτ0
                  (by linarith [Real.pi_pos])))]
            have hm : ad ek (t0 - τ) = sk * Real.sin τ := by
              have hneg : -sk * Real.sin (-τ) = sk * Real.sin τ := by rw [Real.sin_neg]; ring
              dsimp only [ad]; rw [sub_eq_add_neg, heval (-τ), hneg,
                abs_of_pos (mul_pos hsk (Real.sin_pos_of_pos_of_lt_pi hτ0
                  (by linarith [Real.pi_pos])))]
            rw [h0, hp, hm]; ring
          have had_any : ∀ (e : Point) (τ : ℝ),
              -2 * (1 - Real.cos τ) * ad e t0 ≤ ad e (t0 + τ) + ad e (t0 - τ) - 2 * ad e t0 := by
            intro e τ
            have hsum_c : (e.1 * Real.cos (t0 + τ) + e.2 * Real.sin (t0 + τ)) +
                (e.1 * Real.cos (t0 - τ) + e.2 * Real.sin (t0 - τ)) =
                2 * Real.cos τ * (e.1 * Real.cos t0 + e.2 * Real.sin t0) := by
              rw [Real.cos_add t0 τ, Real.cos_sub t0 τ, Real.sin_add t0 τ, Real.sin_sub t0 τ]
              ring
            have htri := abs_add_le (e.1 * Real.cos (t0 + τ) + e.2 * Real.sin (t0 + τ))
              (e.1 * Real.cos (t0 - τ) + e.2 * Real.sin (t0 - τ))
            rw [hsum_c, abs_mul, abs_mul, abs_of_pos two_pos] at htri
            have hcle : Real.cos τ ≤ |Real.cos τ| := le_abs_self _
            have hm := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcle zero_le_two) (abs_nonneg (e.1 * Real.cos t0 +
                e.2 * Real.sin t0))
            dsimp only [ad] at *; linarith
          have hdh : ∃ D : ℝ, HasDerivAt hfun D t0 := by
            let s := t0 - E.angle
            have hp : HasDerivAt
                (fun t => (E.a * Real.cos (t - E.angle)) ^ 2 + (E.b * Real.sin (t - E.angle)) ^ 2)
                (2 * (E.a * Real.cos s) * (E.a * -Real.sin s) +
                 2 * (E.b * Real.sin s) * (E.b * Real.cos s)) t0 := by
              have dt : HasDerivAt (fun t => t - E.angle) 1 t0 :=
                by simpa using (hasDerivAt_id' t0).sub_const E.angle
              have dc : HasDerivAt (fun t => E.a * Real.cos (t - E.angle))
                  (E.a * -Real.sin s) t0 := by
                simpa [s] using ((Real.hasDerivAt_cos s).comp t0 dt).const_mul E.a
              have ds : HasDerivAt (fun t => E.b * Real.sin (t - E.angle))
                  (E.b * Real.cos s) t0 := by
                simpa [s] using ((Real.hasDerivAt_sin s).comp t0 dt).const_mul E.b
              have p1 := dc.pow 2
              have p2 := ds.pow 2
              simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat] at p1 p2
              exact p1.add p2
            have hpos : (E.a * Real.cos s) ^ 2 + (E.b * Real.sin s) ^ 2 ≠ 0 := by
              rw [← speed_sq]; exact (sq_pos_of_pos (speed_pos E.a_pos E.b_pos s)).ne'
            exact ⟨_, hp.sqrt hpos⟩
          obtain ⟨D, hD⟩ := hdh
          have hlim_zero : Filter.Tendsto
              (fun τ : ℝ => (hfun (t0 + τ) + hfun (t0 - τ) - 2 * hfun t0) / τ)
              (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
            have h1 : Filter.Tendsto (fun τ : ℝ => τ⁻¹ • (hfun (t0 + τ) - hfun t0))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds D) :=
              (hasDerivAt_iff_tendsto_slope_zero.mp hD).mono_left
                (nhdsWithin_mono 0 (fun τ (hτ : 0 < τ) => hτ.ne'))
            have hneg_map : Filter.Tendsto (fun τ : ℝ => -τ)
                (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 ({0}ᶜ)) :=
              tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
                (by simpa using continuous_neg.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds)
                (Filter.mem_of_superset self_mem_nhdsWithin
                  (fun τ (hτ : 0 < τ) => neg_ne_zero.mpr hτ.ne'))
            have h2 : Filter.Tendsto (fun τ : ℝ => (-τ)⁻¹ • (hfun (t0 + -τ) - hfun t0))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds D) :=
              (hasDerivAt_iff_tendsto_slope_zero.mp hD).comp hneg_map
            have hsub : Filter.Tendsto
                (fun τ : ℝ => τ⁻¹ • (hfun (t0 + τ) - hfun t0) -
                  (-τ)⁻¹ • (hfun (t0 + -τ) - hfun t0))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by simpa using h1.sub h2
            refine hsub.congr' ?_
            filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
            simp only [smul_eq_mul, ← sub_eq_add_neg]
            have hτ0 := hτ.ne'; field_simp; ring
          let A0 : ℝ := ca * ad ea t0 + cb * ad eb t0
          have hlim_pos : Filter.Tendsto
              (fun τ : ℝ => ck * sk * (Real.sin τ / τ) - A0 * ((1 - Real.cos τ) / τ))
              (nhdsWithin 0 (Set.Ioi 0)) (nhds (ck * sk)) := by
            have hs_lim : Filter.Tendsto (fun τ : ℝ => τ⁻¹ • (Real.sin (0 + τ) - Real.sin 0))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
              have h0 := Real.hasDerivAt_sin 0
              rw [Real.cos_zero] at h0
              exact (hasDerivAt_iff_tendsto_slope_zero.mp h0).mono_left
                (nhdsWithin_mono 0 (fun τ (hτ : 0 < τ) => hτ.ne'))
            have hs_lim' : Filter.Tendsto (fun τ : ℝ => Real.sin τ / τ)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
              simpa [smul_eq_mul, div_eq_inv_mul] using hs_lim
            have hc_lim : Filter.Tendsto (fun τ : ℝ => τ⁻¹ • (Real.cos (0 + τ) - Real.cos 0))
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have h0 := Real.hasDerivAt_cos 0
              rw [Real.sin_zero, neg_zero] at h0
              exact (hasDerivAt_iff_tendsto_slope_zero.mp h0).mono_left
                (nhdsWithin_mono 0 (fun τ (hτ : 0 < τ) => hτ.ne'))
            have hc_lim' : Filter.Tendsto (fun τ : ℝ => (1 - Real.cos τ) / τ)
                (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
              have := hc_lim.neg
              rw [neg_zero] at this
              refine this.congr' ?_
              filter_upwards [self_mem_nhdsWithin] with τ _
              simp only [zero_add, Real.cos_zero, smul_eq_mul]; ring
            simpa using (hs_lim'.const_mul (ck * sk)).sub (hc_lim'.const_mul A0)
          have hev_le : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
              ck * sk * (Real.sin τ / τ) - A0 * ((1 - Real.cos τ) / τ) ≤
                (hfun (t0 + τ) + hfun (t0 - τ) - 2 * hfun t0) / τ := by
            filter_upwards [Ioo_mem_nhdsGT (half_pos Real.pi_pos)] with τ ⟨hτ0, hτ1⟩
            rw [← hfeq (t0 + τ), ← hfeq (t0 - τ), ← hfeq t0]
            have gk := had_k τ hτ0 hτ1
            have ga := had_any ea τ
            have gb := had_any eb τ
            have hnum : ck * sk * Real.sin τ - A0 * (1 - Real.cos τ) ≤
                (ck / 2) * (ad ek (t0 + τ) + ad ek (t0 - τ) - 2 * ad ek t0) +
                (ca / 2) * (ad ea (t0 + τ) + ad ea (t0 - τ) - 2 * ad ea t0) +
                (cb / 2) * (ad eb (t0 + τ) + ad eb (t0 - τ) - 2 * ad eb t0) := by
              have m1 := mul_le_mul_of_nonneg_left ga (div_nonneg hca zero_le_two)
              have m2 := mul_le_mul_of_nonneg_left gb (div_nonneg hcb zero_le_two)
              rw [gk]; dsimp only [A0]; linarith
            calc ck * sk * (Real.sin τ / τ) - A0 * ((1 - Real.cos τ) / τ)
                = (ck * sk * Real.sin τ - A0 * (1 - Real.cos τ)) / τ := by ring
              _ ≤ ((ck / 2) * (ad ek (t0 + τ) + ad ek (t0 - τ) - 2 * ad ek t0) +
                    (ca / 2) * (ad ea (t0 + τ) + ad ea (t0 - τ) - 2 * ad ea t0) +
                    (cb / 2) * (ad eb (t0 + τ) + ad eb (t0 - τ) - 2 * ad eb t0)) / τ :=
                  div_le_div_of_nonneg_right hnum hτ0.le
              _ = _ := by ring
          have _ : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot := nhdsGT_neBot 0
          have hcontra : ck * sk ≤ 0 := le_of_tendsto_of_tendsto hlim_pos hlim_zero hev_le
          linarith [mul_pos hck hsk]
        have hs_pos_side : ∀ a b : Fin 3, a ≠ b → 0 < euclidDist (v a) (v b) := by
          intro a b hab
          refine lt_of_le_of_ne (euclidDist_nonneg _ _) (fun h0 => ?_)
          have hsq : ((v a).1 - (v b).1) ^ 2 + ((v a).2 - (v b).2) ^ 2 = 0 := by
            rw [← euclidDist_sq, ← h0]; norm_num
          have x1 : (v a).1 = (v b).1 := by
            have := sq_eq_zero_iff.mp (le_antisymm
              (by linarith [sq_nonneg ((v a).2 - (v b).2)]) (sq_nonneg ((v a).1 - (v b).1)))
            linarith
          have x2 : (v a).2 = (v b).2 := by
            have := sq_eq_zero_iff.mp (le_antisymm
              (by linarith [sq_nonneg ((v a).1 - (v b).1)]) (sq_nonneg ((v a).2 - (v b).2)))
            linarith
          have hpair : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 0) ∨
              (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 2 ∧ b = 1) := by
            clear * - hab
            fin_cases a <;> fin_cases b <;>
              first | exact absurd rfl hab | simp
          apply hv
          rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rw [x1, x2]; ring)
        have hpos_c : 0 < c0 ∨ 0 < c1 ∨ 0 < c2 := by
          by_contra h; push Not at h; linarith
        rcases hpos_c with h0p | h1p | h2p
        · exact hcorner c0 e0 e1 e2 c1 c2 h0p hc1 hc2
            (hs0_eq.symm ▸ hs_pos_side 1 2 (by omega)) heq_all
        · exact hcorner c1 e1 e0 e2 c0 c2 h1p hc0 hc2
            (hs1_eq.symm ▸ hs_pos_side 2 0 (by omega))
            (fun t => by have := heq_all t; dsimp only [Φ] at this; linarith)
        · exact hcorner c2 e2 e0 e1 c0 c1 h2p hc0 hc1
            (hs2_eq.symm ▸ hs_pos_side 0 1 (by omega))
            (fun t => by have := heq_all t; dsimp only [Φ] at this; linarith)
      obtain ⟨t0, ht0, hpos_t0⟩ := hne_fn
      have hint_pos : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), (Φ t - hfun t) :=
        integral_pos_of_continuousOn (mul_pos two_pos Real.pi_pos) (hcΦ.sub hch).continuousOn
          (fun t _ => sub_nonneg.mpr (hpt t)) ht0 hpos_t0
      rw [intervalIntegral.integral_sub (hcΦ.intervalIntegrable 0 (2 * Real.pi))
        (hch.intervalIntegrable 0 (2 * Real.pi)), hint_h] at hint_pos
      linarith
    · push Not at hall
      obtain ⟨k, hwk⟩ := hall
      have hcase_gt : ∀ (a b c : Fin 3), 1 / 2 < w c →
          (∀ g : Fin 3 → ℝ, (∑ i, g i) = g a + g b + g c) →
          euclidDist (v a) (v c) ≤ maxSide v →
          euclidDist (v b) (v c) ≤ maxSide v →
          perimeter E.a E.b < 2 * maxSide v := by
        intro a b c hwc hperm hsa hsb
        have hsum' : w a + w b + w c = 1 := (hperm w).symm.trans hws
        have hwa := hw a; have hwb := hw b
        let ea : Point := ((v a).1 - (v c).1, (v a).2 - (v c).2)
        let eb : Point := ((v b).1 - (v c).1, (v b).2 - (v c).2)
        let Ψ : ℝ → ℝ := fun t =>
          w a * |ea.1 * Real.cos t + ea.2 * Real.sin t| +
          w b * |eb.1 * Real.cos t + eb.2 * Real.sin t|
        have hcΨ : Continuous Ψ := by dsimp only [Ψ]; fun_prop
        have hpt : ∀ t : ℝ, hfun t ≤ Ψ t := by
          intro t
          obtain ⟨δ, hδs, hδb, hfeq⟩ := hsupp t
          have hsum_δ : δ a + δ b + δ c = 0 := (hperm δ).symm.trans hδs
          have hrew : (∑ i, δ i * ((v i).1 * Real.cos t + (v i).2 * Real.sin t)) =
              δ a * (ea.1 * Real.cos t + ea.2 * Real.sin t) +
              δ b * (eb.1 * Real.cos t + eb.2 * Real.sin t) := by
            rw [hperm (fun i => δ i * ((v i).1 * Real.cos t + (v i).2 * Real.sin t))]
            dsimp only [ea, eb]
            linear_combination ((v c).1 * Real.cos t + (v c).2 * Real.sin t) * hsum_δ
          rw [hfeq, hrew]; dsimp only [Ψ]
          have h1 : δ a * (ea.1 * Real.cos t + ea.2 * Real.sin t) ≤
              w a * |ea.1 * Real.cos t + ea.2 * Real.sin t| := by
            refine le_trans (le_abs_self _) ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hδb a) (abs_nonneg _)
          have h2 : δ b * (eb.1 * Real.cos t + eb.2 * Real.sin t) ≤
              w b * |eb.1 * Real.cos t + eb.2 * Real.sin t| := by
            refine le_trans (le_abs_self _) ?_
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hδb b) (abs_nonneg _)
          linarith
        have hle_int := intervalIntegral.integral_mono_on (mul_pos two_pos Real.pi_pos).le
          (hch.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
          (hcΨ.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
          (fun t _ => hpt t)
        rw [hint_h] at hle_int
        have hΨ_val : (∫ t in (0 : ℝ)..(2 * Real.pi), Ψ t) =
            4 * (w a * euclidDist (v a) (v c) + w b * euclidDist (v b) (v c)) := by
          dsimp only [Ψ]
          rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi))
            ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
            integral_abs_dot_two_pi ea, integral_abs_dot_two_pi eb]
          change _ = 4 * (w a * Real.sqrt (ea.1 ^ 2 + ea.2 ^ 2) +
            w b * Real.sqrt (eb.1 ^ 2 + eb.2 ^ 2))
          ring
        rw [hΨ_val] at hle_int
        have hab_lt : w a + w b < 1 / 2 := by linarith
        calc perimeter E.a E.b
            ≤ 4 * (w a * euclidDist (v a) (v c) + w b * euclidDist (v b) (v c)) := hle_int
          _ ≤ 4 * ((w a + w b) * maxSide v) := by
              have m1 := mul_le_mul_of_nonneg_left hsa hwa
              have m2 := mul_le_mul_of_nonneg_left hsb hwb
              linarith
          _ < 4 * ((1 / 2) * maxSide v) :=
              mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hab_lt hM_pos) (by norm_num)
          _ = 2 * maxSide v := by ring
      fin_cases k
      · exact hcase_gt 1 2 0 hwk (fun g => by simp only [Fin.sum_univ_three]; ring)
          (by rw [euclidDist_comm]; exact hs2_le) hs1_le
      · exact hcase_gt 0 2 1 hwk (fun g => by simp only [Fin.sum_univ_three]; ring) hs2_le
          (by rw [euclidDist_comm]; exact hs0_le)
      · exact hcase_gt 0 1 2 hwk (fun g => by simp only [Fin.sum_univ_three])
          (by rw [euclidDist_comm]; exact hs1_le) hs0_le
  let hneedle := exists_inscribed_needle v
  have huniv012 : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)) = Finset.univ := by
    ext x; fin_cases x <;> simp
  have huniv120 : ({(1 : Fin 3), 2, 0} : Finset (Fin 3)) = Finset.univ := by
    ext x; fin_cases x <;> simp
  have huniv201 : ({(2 : Fin 3), 0, 1} : Finset (Fin 3)) = Finset.univ := by
    ext x; fin_cases x <;> simp
  obtain ⟨E_ex, hE_ex, _⟩ := hneedle 0 1 2 huniv012 hv (1 / 8) (by norm_num) (by norm_num)
  refine ⟨⟨E_ex, hE_ex⟩, hstrict, ?_⟩
  unfold supInscribedPerimeter
  let S : Set ℝ := {L | ∃ E : Ellipse, Inscribed v E ∧ L = perimeter E.a E.b}
  have hne : S.Nonempty := ⟨perimeter E_ex.a E_ex.b, E_ex, hE_ex, rfl⟩
  have hbdd : BddAbove S := ⟨2 * maxSide v, fun _ ⟨E, hE, hL⟩ => hL ▸ (hstrict E hE).le⟩
  refine le_antisymm (csSup_le hne (fun _ ⟨E, hE, hL⟩ => hL ▸ (hstrict E hE).le)) ?_
  by_contra hlt; push Not at hlt
  have hM : 0 < maxSide v := maxSide_pos hv
  let gap : ℝ := 2 * maxSide v - sSup S
  have hgap : 0 < gap := by linarith
  let η : ℝ := min (1 / 8) (gap / (8 * maxSide v))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 / 4 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hex_max : ∃ E : Ellipse, Inscribed v E ∧
      2 * (1 - 2 * η) * maxSide v < perimeter E.a E.b := by
    unfold maxSide
    rcases max_cases (euclidDist (v 0) (v 1))
        (max (euclidDist (v 1) (v 2)) (euclidDist (v 2) (v 0))) with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact hneedle 0 1 2 huniv012 hv η hη0 hη1
    · rw [h1]
      rcases max_cases (euclidDist (v 1) (v 2)) (euclidDist (v 2) (v 0)) with ⟨h2, _⟩ | ⟨h2, _⟩
      · rw [h2]; exact hneedle 1 2 0 huniv120
          (fun h => hv (by linarith)) η hη0 hη1
      · rw [h2]; exact hneedle 2 0 1 huniv201
          (fun h => hv (by linarith)) η hη0 hη1
  obtain ⟨Eη, hEη, hpη⟩ := hex_max
  have hle_sup : perimeter Eη.a Eη.b ≤ sSup S := le_csSup hbdd ⟨Eη, hEη, rfl⟩
  have h4η : 4 * η * maxSide v ≤ gap / 2 := by
    have : η ≤ gap / (8 * maxSide v) := min_le_right _ _
    have hm := mul_le_mul_of_nonneg_right this (mul_pos (by norm_num : (0 : ℝ) < 4) hM).le
    have h0 := hM.ne'
    calc 4 * η * maxSide v = η * (4 * maxSide v) := by ring
      _ ≤ gap / (8 * maxSide v) * (4 * maxSide v) := hm
      _ = gap / 2 := by field_simp; ring
  dsimp only [gap] at h4η; linarith

private lemma jung_circle_triangle {v : Triangle} (hv : Noncollinear v) :
    ∃ R : ℝ, 0 < R ∧ R ≤ maxSide v / Real.sqrt 3 ∧
      (R = maxSide v / Real.sqrt 3 → IsEquilateral v) ∧
      ∃ C : Point, ∀ i : Fin 3, ((v i).1 - C.1) ^ 2 + ((v i).2 - C.2) ^ 2 ≤ R ^ 2 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hM : 0 < maxSide v := maxSide_pos hv
  let s0 := euclidDist (v 1) (v 2)
  let s1 := euclidDist (v 2) (v 0)
  let s2 := euclidDist (v 0) (v 1)
  have hs0_sq : s0 ^ 2 = ((v 1).1 - (v 2).1) ^ 2 + ((v 1).2 - (v 2).2) ^ 2 :=
    euclidDist_sq _ _
  have hs1_sq : s1 ^ 2 = ((v 2).1 - (v 0).1) ^ 2 + ((v 2).2 - (v 0).2) ^ 2 :=
    euclidDist_sq _ _
  have hs2_sq : s2 ^ 2 = ((v 0).1 - (v 1).1) ^ 2 + ((v 0).2 - (v 1).2) ^ 2 :=
    euclidDist_sq _ _
  have hs0_le : s0 ≤ maxSide v := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs1_le : s1 ≤ maxSide v := le_trans (le_max_right _ _) (le_max_right _ _)
  have hs2_le : s2 ≤ maxSide v := le_max_left _ _
  have hs3_lt2 : Real.sqrt 3 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhalf_lt : maxSide v / 2 < maxSide v / Real.sqrt 3 :=
    div_lt_div_of_pos_left hM hs3 hs3_lt2
  have hobt : ∀ a b c : Fin 3,
      (({a, b, c} : Finset (Fin 3)) = Finset.univ) →
      euclidDist (v a) (v b) ≤ maxSide v →
      euclidDist (v a) (v c) ^ 2 + euclidDist (v b) (v c) ^ 2 ≤ euclidDist (v a) (v b) ^ 2 →
      ∃ R : ℝ, 0 < R ∧ R ≤ maxSide v / Real.sqrt 3 ∧
        (R = maxSide v / Real.sqrt 3 → IsEquilateral v) ∧
        ∃ C : Point, ∀ i : Fin 3, ((v i).1 - C.1) ^ 2 + ((v i).2 - C.2) ^ 2 ≤ R ^ 2 := by
    intro a b c huniv hab_le hpyth
    let C : Point := (((v a).1 + (v b).1) / 2, ((v a).2 + (v b).2) / 2)
    refine ⟨maxSide v / 2, half_pos hM, hhalf_lt.le, fun heq => absurd heq hhalf_lt.ne, C, ?_⟩
    have hsqM : euclidDist (v a) (v b) ^ 2 ≤ maxSide v ^ 2 :=
      pow_le_pow_left₀ (euclidDist_nonneg _ _) hab_le 2
    have hda : ((v a).1 - C.1) ^ 2 + ((v a).2 - C.2) ^ 2 ≤ (maxSide v / 2) ^ 2 := by
      have : ((v a).1 - C.1) ^ 2 + ((v a).2 - C.2) ^ 2 = euclidDist (v a) (v b) ^ 2 / 4 := by
        rw [euclidDist_sq]; dsimp only [C]; ring
      rw [this, div_pow]; linarith
    have hdb : ((v b).1 - C.1) ^ 2 + ((v b).2 - C.2) ^ 2 ≤ (maxSide v / 2) ^ 2 := by
      have : ((v b).1 - C.1) ^ 2 + ((v b).2 - C.2) ^ 2 = euclidDist (v a) (v b) ^ 2 / 4 := by
        rw [euclidDist_sq]; dsimp only [C]; ring
      rw [this, div_pow]; linarith
    have hdc : ((v c).1 - C.1) ^ 2 + ((v c).2 - C.2) ^ 2 ≤ (maxSide v / 2) ^ 2 := by
      have hpar : 4 * (((v c).1 - C.1) ^ 2 + ((v c).2 - C.2) ^ 2) +
          euclidDist (v a) (v b) ^ 2 =
          2 * (euclidDist (v a) (v c) ^ 2 + euclidDist (v b) (v c) ^ 2) := by
        rw [euclidDist_sq, euclidDist_sq, euclidDist_sq]; dsimp only [C]; ring
      rw [div_pow]; linarith
    intro i
    have hmem : i ∈ ({a, b, c} : Finset (Fin 3)) := huniv.symm ▸ Finset.mem_univ i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · exact hda
    · exact hdb
    · exact hdc
  by_cases ho0 : s1 ^ 2 + s2 ^ 2 ≤ s0 ^ 2
  · refine hobt 1 2 0 (by ext x; fin_cases x <;> simp) hs0_le ?_
    have h10 : euclidDist (v 1) (v 0) = s2 := euclidDist_comm (v 1) (v 0)
    rw [h10]; change s2 ^ 2 + s1 ^ 2 ≤ s0 ^ 2; linarith only [ho0]
  · by_cases ho1 : s0 ^ 2 + s2 ^ 2 ≤ s1 ^ 2
    · refine hobt 2 0 1 (by ext x; fin_cases x <;> simp) hs1_le ?_
      have h21 : euclidDist (v 2) (v 1) = s0 := euclidDist_comm (v 2) (v 1)
      rw [h21]; change s0 ^ 2 + s2 ^ 2 ≤ s1 ^ 2; exact ho1
    · by_cases ho2 : s0 ^ 2 + s1 ^ 2 ≤ s2 ^ 2
      · refine hobt 0 1 2 (by ext x; fin_cases x <;> simp) hs2_le ?_
        have h02 : euclidDist (v 0) (v 2) = s1 := euclidDist_comm (v 0) (v 2)
        rw [h02]; change s1 ^ 2 + s0 ^ 2 ≤ s2 ^ 2; linarith only [ho2]
      · push Not at ho0 ho1 ho2
        -- Strictly acute triangle: circumcircle has `R ≤ maxSide v / √3`, `=` iff equilateral
        set x1 : ℝ := (v 1).1 - (v 0).1
        set y1 : ℝ := (v 1).2 - (v 0).2
        set x2 : ℝ := (v 2).1 - (v 0).1
        set y2 : ℝ := (v 2).2 - (v 0).2
        let d : ℝ := 2 * (x1 * y2 - y1 * x2)
        have hd : d ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hv)
        let b1 : ℝ := x1 ^ 2 + y1 ^ 2
        let b2 : ℝ := x2 ^ 2 + y2 ^ 2
        let ux : ℝ := (b1 * y2 - b2 * y1) / d
        let uy : ℝ := (x1 * b2 - x2 * b1) / d
        let C : Point := ((v 0).1 + ux, (v 0).2 + uy)
        let R : ℝ := Real.sqrt (ux ^ 2 + uy ^ 2)
        have hs0_xy : s0 ^ 2 = (x1 - x2) ^ 2 + (y1 - y2) ^ 2 := by
          rw [hs0_sq]; dsimp only [x1, y1, x2, y2]; ring
        have hs1_xy : s1 ^ 2 = x2 ^ 2 + y2 ^ 2 := hs1_sq
        have hs2_xy : s2 ^ 2 = x1 ^ 2 + y1 ^ 2 := by
          rw [hs2_sq]; dsimp only [x1, y1]; ring
        have hcirc : ∀ i : Fin 3, ((v i).1 - C.1) ^ 2 + ((v i).2 - C.2) ^ 2 = R ^ 2 := by
          have hR2 : R ^ 2 = ux ^ 2 + uy ^ 2 := Real.sq_sqrt (by positivity)
          have hu1 : 2 * x1 * ux + 2 * y1 * uy = b1 := by
            simp only [ux, uy]
            rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]
            dsimp only [d]; ring
          have hu2 : 2 * x2 * ux + 2 * y2 * uy = b2 := by
            simp only [ux, uy]
            rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]
            dsimp only [d]; ring
          have hsub0 : ((v 0).1 - C.1) ^ 2 + ((v 0).2 - C.2) ^ 2 = ux ^ 2 + uy ^ 2 := by
            dsimp only [C]; ring
          have hsub1 : ((v 1).1 - C.1) ^ 2 + ((v 1).2 - C.2) ^ 2 = ux ^ 2 + uy ^ 2 := by
            calc ((v 1).1 - C.1) ^ 2 + ((v 1).2 - C.2) ^ 2
                = b1 - (2 * x1 * ux + 2 * y1 * uy) + (ux ^ 2 + uy ^ 2) := by
                  dsimp only [C, b1, x1, y1]; ring
              _ = ux ^ 2 + uy ^ 2 := by rw [hu1, sub_self, zero_add]
          have hsub2 : ((v 2).1 - C.1) ^ 2 + ((v 2).2 - C.2) ^ 2 = ux ^ 2 + uy ^ 2 := by
            calc ((v 2).1 - C.1) ^ 2 + ((v 2).2 - C.2) ^ 2
                = b2 - (2 * x2 * ux + 2 * y2 * uy) + (ux ^ 2 + uy ^ 2) := by
                  dsimp only [C, b2, x2, y2]; ring
              _ = ux ^ 2 + uy ^ 2 := by rw [hu2, sub_self, zero_add]
          intro i; rw [hR2]; fin_cases i
          · exact hsub0
          · exact hsub1
          · exact hsub2
        have hR2_form : d ^ 2 * R ^ 2 = s0 ^ 2 * s1 ^ 2 * s2 ^ 2 := by
          have hR2 : R ^ 2 = ux ^ 2 + uy ^ 2 := Real.sq_sqrt (by positivity)
          have hnum : d ^ 2 * (ux ^ 2 + uy ^ 2) =
              (b1 * y2 - b2 * y1) ^ 2 + (x1 * b2 - x2 * b1) ^ 2 := by
            have hd2 : d ^ 2 ≠ 0 := (sq_pos_of_ne_zero hd).ne'
            simp only [ux, uy, div_pow, ← add_div, mul_div_cancel₀ _ hd2]
          rw [hR2, hnum, hs0_xy, hs1_xy, hs2_xy]; dsimp only [b1, b2]; ring
        have hd2_heron : d ^ 2 =
            2 * (s0 ^ 2 * s1 ^ 2 + s1 ^ 2 * s2 ^ 2 + s2 ^ 2 * s0 ^ 2) -
            s0 ^ 4 - s1 ^ 4 - s2 ^ 4 := by
          have h4 : ∀ t : ℝ, (t ^ 2) ^ 2 = t ^ 4 := fun t => by ring
          rw [← h4 s0, ← h4 s1, ← h4 s2, hs0_xy, hs1_xy, hs2_xy]; dsimp only [d]; ring
        have hs_pos : 0 < s0 ∧ 0 < s1 ∧ 0 < s2 := by
          have hp : ∀ x y z : ℝ, z ^ 2 < x ^ 2 + y ^ 2 → x ^ 2 < y ^ 2 + z ^ 2 →
              0 ≤ y → 0 < y := fun x y z h1 h2 hy => by
            refine lt_of_le_of_ne hy (fun h0 => ?_); rw [← h0] at h1 h2; linarith
          exact ⟨hp s1 s0 s2 (by linarith) (by linarith) (euclidDist_nonneg _ _),
            hp s0 s1 s2 (by linarith) (by linarith) (euclidDist_nonneg _ _),
            hp s0 s2 s1 (by linarith) (by linarith) (euclidDist_nonneg _ _)⟩
        have hR_pos : 0 < R := by
          have : 0 < d ^ 2 * R ^ 2 := by
            rw [hR2_form]; exact mul_pos (mul_pos (sq_pos_of_pos hs_pos.1)
              (sq_pos_of_pos hs_pos.2.1)) (sq_pos_of_pos hs_pos.2.2)
          exact Real.sqrt_pos.mpr (by
            have hR2 : R ^ 2 = ux ^ 2 + uy ^ 2 := Real.sq_sqrt (by positivity)
            rw [← hR2]; exact pos_of_mul_pos_right this (sq_nonneg d))
        have halg : ∀ x y z : ℝ, x ≤ z → y ≤ z → z < x + y → 0 < z →
            3 * (x * y * z) ≤ z * (2 * (x * y + y * z + z * x) - x ^ 2 - y ^ 2 - z ^ 2) ∧
            (3 * (x * y * z) = z * (2 * (x * y + y * z + z * x) - x ^ 2 - y ^ 2 - z ^ 2) →
              x = z ∧ y = z) := by
          intro x y z hxz hyz hxy hz
          have hid : z * (2 * (x * y + y * z + z * x) - x ^ 2 - y ^ 2 - z ^ 2) -
              3 * (x * y * z) =
              z * ((z - x) * (z - y) + ((z - x) + (z - y)) * (x + y - z)) := by ring
          have ht1 : 0 ≤ (z - x) * (z - y) := mul_nonneg (by linarith) (by linarith)
          have ht2 : 0 ≤ ((z - x) + (z - y)) * (x + y - z) :=
            mul_nonneg (by linarith) (by linarith)
          have hprod_nn : 0 ≤ z * ((z - x) * (z - y) + ((z - x) + (z - y)) * (x + y - z)) :=
            mul_nonneg hz.le (add_nonneg ht1 ht2)
          refine ⟨by linarith, fun heq => ?_⟩
          have h0 : (z - x) * (z - y) + ((z - x) + (z - y)) * (x + y - z) = 0 :=
            (mul_eq_zero.mp (by linarith :
              z * ((z - x) * (z - y) + ((z - x) + (z - y)) * (x + y - z)) = 0)).resolve_left
              hz.ne'
          have hsum0 : (z - x) + (z - y) = 0 :=
            (mul_eq_zero.mp (le_antisymm (by linarith) ht2)).resolve_right (by linarith)
          exact ⟨by linarith, by linarith⟩
        have h3R2 : 3 * R ^ 2 ≤ maxSide v ^ 2 ∧
            (3 * R ^ 2 = maxSide v ^ 2 → s0 = s2 ∧ s1 = s2) := by
          have hkey : 3 * (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) ≤ maxSide v ^ 2 * d ^ 2 ∧
              (3 * (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) = maxSide v ^ 2 * d ^ 2 →
                s0 ^ 2 = s2 ^ 2 ∧ s1 ^ 2 = s2 ^ 2) := by
            have hM_cases : maxSide v = s2 ∨ maxSide v = s0 ∨ maxSide v = s1 := by
              rcases max_choice s2 (max s0 s1) with h | h
              · exact Or.inl h
              · rcases max_choice s0 s1 with h' | h'
                · exact Or.inr (Or.inl (h.trans h'))
                · exact Or.inr (Or.inr (h.trans h'))
            have hsym0 : ∀ u0 u1 u2 : ℝ,
                u0 * u1 * u2 = u1 * u2 * u0 ∧
                u0 * (2 * (u0 * u1 + u1 * u2 + u2 * u0) - u0 ^ 2 - u1 ^ 2 - u2 ^ 2) =
                u0 * (2 * (u1 * u2 + u2 * u0 + u0 * u1) - u1 ^ 2 - u2 ^ 2 - u0 ^ 2) :=
              fun _ _ _ => ⟨by ring, by ring⟩
            have hsym1 : ∀ u0 u1 u2 : ℝ,
                u0 * u1 * u2 = u0 * u2 * u1 ∧
                u1 * (2 * (u0 * u1 + u1 * u2 + u2 * u0) - u0 ^ 2 - u1 ^ 2 - u2 ^ 2) =
                u1 * (2 * (u0 * u2 + u2 * u1 + u1 * u0) - u0 ^ 2 - u2 ^ 2 - u1 ^ 2) :=
              fun _ _ _ => ⟨by ring, by ring⟩
            have hp4 : ∀ t : ℝ, t ^ 4 = (t ^ 2) ^ 2 := fun t => by ring
            rw [hd2_heron, hp4 s0, hp4 s1, hp4 s2]
            rcases hM_cases with hM2 | hM0 | hM1
            · rw [hM2]
              have ha := halg (s0 ^ 2) (s1 ^ 2) (s2 ^ 2)
                (pow_le_pow_left₀ hs_pos.1.le (hM2 ▸ hs0_le) 2)
                (pow_le_pow_left₀ hs_pos.2.1.le (hM2 ▸ hs1_le) 2) ho2
                (sq_pos_of_pos hs_pos.2.2)
              exact ⟨ha.1, ha.2⟩
            · rw [hM0]
              have ha := halg (s1 ^ 2) (s2 ^ 2) (s0 ^ 2)
                (pow_le_pow_left₀ hs_pos.2.1.le (hM0 ▸ hs1_le) 2)
                (pow_le_pow_left₀ hs_pos.2.2.le (hM0 ▸ hs2_le) 2) ho0
                (sq_pos_of_pos hs_pos.1)
              obtain ⟨k1, k2⟩ := hsym0 (s0 ^ 2) (s1 ^ 2) (s2 ^ 2)
              rw [k1, k2]
              refine ⟨ha.1, fun he => ?_⟩
              obtain ⟨e1, e2⟩ := ha.2 he
              exact ⟨e2.symm, e1.trans e2.symm⟩
            · rw [hM1]
              have ha := halg (s0 ^ 2) (s2 ^ 2) (s1 ^ 2)
                (pow_le_pow_left₀ hs_pos.1.le (hM1 ▸ hs0_le) 2)
                (pow_le_pow_left₀ hs_pos.2.2.le (hM1 ▸ hs2_le) 2) ho1
                (sq_pos_of_pos hs_pos.2.1)
              obtain ⟨k1, k2⟩ := hsym1 (s0 ^ 2) (s1 ^ 2) (s2 ^ 2)
              rw [k1, k2]
              refine ⟨ha.1, fun he => ?_⟩
              obtain ⟨e1, e2⟩ := ha.2 he
              exact ⟨e1.trans e2.symm, e2.symm⟩
          have hd2p : 0 < d ^ 2 := sq_pos_of_ne_zero hd
          rw [← hR2_form] at hkey
          refine ⟨le_of_mul_le_mul_left (by linarith [hkey.1]) hd2p, fun heq => ?_⟩
          obtain ⟨q0, q1⟩ := hkey.2 (by linear_combination d ^ 2 * heq)
          exact ⟨(sq_eq_sq₀ hs_pos.1.le hs_pos.2.2.le).mp q0,
            (sq_eq_sq₀ hs_pos.2.1.le hs_pos.2.2.le).mp q1⟩
        have hR_le : R ≤ maxSide v / Real.sqrt 3 := by
          have hsq : R ^ 2 ≤ (maxSide v / Real.sqrt 3) ^ 2 := by
            rw [div_pow, hs3_sq]; linarith [h3R2.1]
          rw [← Real.sqrt_sq hR_pos.le, ← Real.sqrt_sq (div_pos hM hs3).le]
          exact Real.sqrt_le_sqrt hsq
        refine ⟨R, hR_pos, hR_le, fun heq => ?_, C, fun i => (hcirc i).le⟩
        have h3eq : 3 * R ^ 2 = maxSide v ^ 2 := by
          have := congrArg (fun x => 3 * x ^ 2) heq
          rw [div_pow, hs3_sq] at this; linarith
        obtain ⟨e0, e1⟩ := h3R2.2 h3eq
        exact ⟨hs_pos.2.2, e0, e1⟩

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
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmain : ∀ v : Triangle, Noncollinear v →
      1 < perimeterRatio v ∧
      perimeterRatio v ≤ Real.pi / Real.sqrt 3 ∧
      (perimeterRatio v = Real.pi / Real.sqrt 3 ↔ IsEquilateral v) := by
    intro v hv
    have hM : 0 < maxSide v := maxSide_pos hv
    have hsup : supInscribedPerimeter v = 2 * maxSide v :=
      (inscribed_perimeter_sup_and_unattained v hv).2.2
    obtain ⟨⟨E, hE, _⟩, _, _⟩ := mathoverflow_429112 v hv
    have hmin : minEnclosingPerimeter v = perimeter E.a E.b :=
      minEnclosingPerimeter_eq_of_least hE
    have hgt1 : 1 < perimeterRatio v := by
      unfold perimeterRatio; rw [hmin, hsup, one_lt_div (by positivity)]
      have hpair : ∀ i j : Fin 3, euclidDist (v i) (v j) ≤ 2 * max E.a E.b := by
        intro i j
        set M0 := max E.a E.b
        have hM0 : 0 < M0 := lt_max_of_lt_left E.a_pos
        let yi := coord E (v i)
        let yj := coord E (v j)
        have hri : yi.1 ^ 2 + yi.2 ^ 2 ≤ 1 := hE.1 i
        have hrj : yj.1 ^ 2 + yj.2 ^ 2 ≤ 1 := hE.1 j
        have hrot_d : ((v i).1 - (v j).1) ^ 2 + ((v i).2 - (v j).2) ^ 2 =
            (E.a * (yi.1 - yj.1)) ^ 2 + (E.b * (yi.2 - yj.2)) ^ 2 := by
          have hr : rotPt E.angle ((v i).1 - (v j).1, (v i).2 - (v j).2) =
              (E.a * (yi.1 - yj.1), E.b * (yi.2 - yj.2)) := by
            simp only [yi, yj, coord, rotPt]
            have ha0 := E.a_pos.ne'; have hb0 := E.b_pos.ne'
            exact Prod.ext (by dsimp only; field_simp; ring) (by dsimp only; field_simp; ring)
          have h1 := radiusSq_rotPt E.angle ((v i).1 - (v j).1, (v i).2 - (v j).2)
          rw [hr] at h1; exact h1.symm
        have hle_sq : ((v i).1 - (v j).1) ^ 2 + ((v i).2 - (v j).2) ^ 2 ≤ (2 * M0) ^ 2 := by
          rw [hrot_d]
          have a1 : (E.a * (yi.1 - yj.1)) ^ 2 ≤ M0 ^ 2 * (yi.1 - yj.1) ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ E.a_pos.le (le_max_left _ _) 2)
              (sq_nonneg _)
          have a2 : (E.b * (yi.2 - yj.2)) ^ 2 ≤ M0 ^ 2 * (yi.2 - yj.2) ^ 2 := by
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ E.b_pos.le (le_max_right _ _) 2)
              (sq_nonneg _)
          have dy : (yi.1 - yj.1) ^ 2 + (yi.2 - yj.2) ^ 2 ≤ 4 := by
            linarith only [hri, hrj, sq_nonneg (yi.1 + yj.1), sq_nonneg (yi.2 + yj.2)]
          calc (E.a * (yi.1 - yj.1)) ^ 2 + (E.b * (yi.2 - yj.2)) ^ 2
              ≤ M0 ^ 2 * ((yi.1 - yj.1) ^ 2 + (yi.2 - yj.2) ^ 2) := by linarith
            _ ≤ M0 ^ 2 * 4 := mul_le_mul_of_nonneg_left dy (sq_nonneg M0)
            _ = (2 * M0) ^ 2 := by ring
        unfold euclidDist
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * M0)]
        exact Real.sqrt_le_sqrt hle_sq
      have hM_le : maxSide v ≤ 2 * max E.a E.b :=
        max_le (hpair 0 1) (max_le (hpair 1 2) (hpair 2 0))
      linarith [four_mul_max_lt_perimeter E.a_pos E.b_pos]
    obtain ⟨R, hR_pos, hR_le, hR_eq, C, hC_enc⟩ := jung_circle_triangle hv
    let Fc : Ellipse := ⟨C, 0, R, R, hR_pos, hR_pos⟩
    have hFc_enc : Encloses v Fc := by
      intro i; change radiusSq (coord Fc (v i)) ≤ 1
      unfold radiusSq coord; simp only [Fc, Real.cos_zero, Real.sin_zero, one_mul, zero_mul,
        add_zero, neg_zero, zero_add, div_pow, ← add_div]
      exact (div_le_one (sq_pos_of_pos hR_pos)).mpr (hC_enc i)
    have hper_le : perimeter E.a E.b ≤ 2 * Real.pi * R := by
      have := hE.2 Fc hFc_enc; simpa only [Fc, perimeter_self hR_pos.le] using this
    have hrat_le : perimeterRatio v ≤ Real.pi / Real.sqrt 3 := by
      unfold perimeterRatio; rw [hmin, hsup, div_le_iff₀ (by positivity)]
      have h2R : 2 * Real.pi * R ≤ Real.pi / Real.sqrt 3 * (2 * maxSide v) := by
        have := mul_le_mul_of_nonneg_left hR_le (mul_pos two_pos Real.pi_pos).le
        linarith [show 2 * Real.pi * (maxSide v / Real.sqrt 3) =
          Real.pi / Real.sqrt 3 * (2 * maxSide v) by ring]
      linarith
    refine ⟨hgt1, hrat_le, ⟨fun heq => ?_, fun hequi => ?_⟩⟩
    · unfold perimeterRatio at heq
      rw [hmin, hsup, div_eq_iff (by positivity)] at heq
      have hpi : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have hReq : R = maxSide v / Real.sqrt 3 := by
        have hge : 2 * Real.pi * (maxSide v / Real.sqrt 3) ≤ 2 * Real.pi * R := by
          linarith [show Real.pi / Real.sqrt 3 * (2 * maxSide v) =
            2 * Real.pi * (maxSide v / Real.sqrt 3) by ring]
        exact le_antisymm hR_le (le_of_mul_le_mul_left hge hpi)
      exact hR_eq hReq
    · have hab : E.a = E.b :=
        ((steiner_centroid_circle_equilateral_iff v hv E hE).2.2).mpr hequi
      obtain ⟨_, _, hcontact⟩ := mathoverflow_429112 v hv
      have hcen : E.center = centroid v :=
        ((steiner_centroid_circle_equilateral_iff v hv E hE).2.1).mpr hab
      rcases hequi with ⟨hs_pos, e12, e20⟩
      set s := euclidDist (v 0) (v 1)
      have hM_s : maxSide v = s := by unfold maxSide; rw [e12, e20, max_self, max_self]
      have hEa_sq : E.a ^ 2 = s ^ 2 / 3 := by
        have hr0 : radiusSq (coord E (v 0)) = 1 := hcontact E hE 0
        have s01 : ((v 0).1 - (v 1).1) ^ 2 + ((v 0).2 - (v 1).2) ^ 2 = s ^ 2 :=
          (euclidDist_sq _ _).symm
        have s12 : ((v 1).1 - (v 2).1) ^ 2 + ((v 1).2 - (v 2).2) ^ 2 = s ^ 2 := by
          rw [← euclidDist_sq, e12]
        have s20 : ((v 2).1 - (v 0).1) ^ 2 + ((v 2).2 - (v 0).2) ^ 2 = s ^ 2 := by
          rw [← euclidDist_sq, e20]
        have hrot : radiusSq (coord E (v 0)) =
            (((v 0).1 - (centroid v).1) ^ 2 + ((v 0).2 - (centroid v).2) ^ 2) / E.a ^ 2 := by
          unfold radiusSq coord; rw [← hab, hcen]
          have ha0 := E.a_pos.ne'; have hc := Real.cos_sq_add_sin_sq E.angle
          dsimp only; field_simp
          linear_combination (((v 0).1 - (centroid v).1) ^ 2 +
            ((v 0).2 - (centroid v).2) ^ 2) * hc
        have hnum : ((v 0).1 - (centroid v).1) ^ 2 + ((v 0).2 - (centroid v).2) ^ 2 =
            s ^ 2 / 3 := by
          unfold centroid; simp only [Fin.sum_univ_three]
          linear_combination (2 / 9) * s01 + (2 / 9) * s20 - (1 / 9) * s12
        rw [hrot, hnum, div_eq_one_iff_eq (sq_pos_of_pos E.a_pos).ne'] at hr0
        exact hr0.symm
      have hEa : E.a = s / Real.sqrt 3 :=
        (sq_eq_sq₀ E.a_pos.le (div_pos hs_pos hs3).le).mp
          (by rw [hEa_sq, div_pow, hs3_sq])
      unfold perimeterRatio
      rw [hmin, hsup, ← hab, perimeter_self E.a_pos.le, hEa, hM_s]
      have hs0 := hs_pos.ne'; have hs30 := hs3.ne'; field_simp
  refine ⟨hmain, ?_⟩
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨(hmain v hv).1, (hmain v hv).2.1⟩
  · rintro ⟨hx1, hx2⟩
    let ε0 : ℝ := 1 / Real.sqrt 3
    have hε0 : 0 < ε0 := one_div_pos.mpr hs3
    let ρ : ℝ → ℝ := fun ε => perimeterRatio (isoscelesTriangle ε 1)
    have hnc_iso : ∀ ε : ℝ, 0 < ε → Noncollinear (isoscelesTriangle ε 1) :=
      fun ε hε => ((thin_isosceles_asymptotics 1 zero_lt_one).1 ε hε).1
    have hρ_eq : ρ ε0 = Real.pi / Real.sqrt 3 := by
      refine ((hmain _ (hnc_iso ε0 hε0)).2.2).mpr ?_
      have d01 : euclidDist (isoscelesTriangle ε0 1 0) (isoscelesTriangle ε0 1 1) =
          2 / Real.sqrt 3 := by
        unfold euclidDist isoscelesTriangle; simp only [ε0]
        have : (- (1 / Real.sqrt 3) - 1 / Real.sqrt 3) ^ 2 + (0 - 0) ^ 2 =
            (2 / Real.sqrt 3) ^ 2 := by ring
        rw [this, Real.sqrt_sq (div_pos two_pos hs3).le]
      have d12 : euclidDist (isoscelesTriangle ε0 1 1) (isoscelesTriangle ε0 1 2) =
          2 / Real.sqrt 3 := by
        unfold euclidDist isoscelesTriangle; simp only [ε0]
        have : (1 / Real.sqrt 3 - 0) ^ 2 + (0 - 1) ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
          rw [sub_zero, div_pow, div_pow, hs3_sq]; norm_num
        rw [this, Real.sqrt_sq (div_pos two_pos hs3).le]
      have d20 : euclidDist (isoscelesTriangle ε0 1 2) (isoscelesTriangle ε0 1 0) =
          2 / Real.sqrt 3 := by
        unfold euclidDist isoscelesTriangle; simp only [ε0]
        have : (0 - -(1 / Real.sqrt 3)) ^ 2 + (1 - 0) ^ 2 = (2 / Real.sqrt 3) ^ 2 := by
          rw [zero_sub, neg_neg, div_pow, div_pow, hs3_sq]; norm_num
        rw [this, Real.sqrt_sq (div_pos two_pos hs3).le]
      exact ⟨by rw [d01]; positivity, d12.trans d01.symm, d20.trans d01.symm⟩
    have hmax_iso : ∀ ε ∈ Set.Ioc (0 : ℝ) ε0,
        maxSide (isoscelesTriangle ε 1) = Real.sqrt (ε ^ 2 + 1) := by
      intro ε ⟨hεp, hεle⟩
      have hε2 : ε ^ 2 ≤ 1 / 3 := by
        have := pow_le_pow_left₀ hεp.le hεle 2
        simpa only [ε0, div_pow, one_pow, hs3_sq] using this
      have d01 : euclidDist (isoscelesTriangle ε 1 0) (isoscelesTriangle ε 1 1) = 2 * ε := by
        unfold euclidDist isoscelesTriangle; dsimp only
        rw [show (-ε - ε) ^ 2 + (0 - 0) ^ 2 = (2 * ε) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      have d12 : euclidDist (isoscelesTriangle ε 1 1) (isoscelesTriangle ε 1 2) =
          Real.sqrt (ε ^ 2 + 1) := by
        unfold euclidDist isoscelesTriangle; dsimp only; congr 1; ring
      have d20 : euclidDist (isoscelesTriangle ε 1 2) (isoscelesTriangle ε 1 0) =
          Real.sqrt (ε ^ 2 + 1) := by
        unfold euclidDist isoscelesTriangle; dsimp only; congr 1; ring
      have hle : 2 * ε ≤ Real.sqrt (ε ^ 2 + 1) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * ε)]
        exact Real.sqrt_le_sqrt (by linarith only [hε2])
      unfold maxSide; rw [d01, d12, d20, max_self, max_eq_right hle]
    have hP_mono_lip : ∀ a b : ℝ, 0 < a → a ≤ b →
        minEnclosingPerimeter (isoscelesTriangle a 1) ≤
          minEnclosingPerimeter (isoscelesTriangle b 1) ∧
        minEnclosingPerimeter (isoscelesTriangle b 1) ≤
          (b / a) * minEnclosingPerimeter (isoscelesTriangle a 1) := by
      intro a b ha hab
      have hb : 0 < b := lt_of_lt_of_le ha hab
      obtain ⟨⟨Ea, hEa, _⟩, _, _⟩ := mathoverflow_429112 _ (hnc_iso a ha)
      obtain ⟨⟨Eb, hEb, _⟩, _, _⟩ := mathoverflow_429112 _ (hnc_iso b hb)
      rw [minEnclosingPerimeter_eq_of_least hEa, minEnclosingPerimeter_eq_of_least hEb]
      have h1 : Encloses (isoscelesTriangle a 1) Eb := by
        intro i; fin_cases i
        · let w : Fin 3 → ℝ | 0 => (b + a) / (2 * b) | 1 => (b - a) / (2 * b) | 2 => 0
          have hm := region_convex_comb Eb (isoscelesTriangle b 1) w hEb.1
            (fun j => by fin_cases j <;> dsimp only [w] <;>
              first | exact div_nonneg (by linarith) (by positivity) | exact le_rfl)
            (by simp only [Fin.sum_univ_three, w]; field_simp; ring)
          have heq : (∑ j, w j * (isoscelesTriangle b 1 j).1,
              ∑ j, w j * (isoscelesTriangle b 1 j).2) = isoscelesTriangle a 1 0 := by
            simp only [Fin.sum_univ_three, w, isoscelesTriangle]
            have hb0 := hb.ne'; exact Prod.ext (by dsimp only; field_simp; ring) (by simp)
          rwa [heq] at hm
        · let w : Fin 3 → ℝ | 0 => (b - a) / (2 * b) | 1 => (b + a) / (2 * b) | 2 => 0
          have hm := region_convex_comb Eb (isoscelesTriangle b 1) w hEb.1
            (fun j => by fin_cases j <;> dsimp only [w] <;>
              first | exact div_nonneg (by linarith) (by positivity) | exact le_rfl)
            (by simp only [Fin.sum_univ_three, w]; field_simp; ring)
          have heq : (∑ j, w j * (isoscelesTriangle b 1 j).1,
              ∑ j, w j * (isoscelesTriangle b 1 j).2) = isoscelesTriangle a 1 1 := by
            simp only [Fin.sum_univ_three, w, isoscelesTriangle]
            have hb0 := hb.ne'; exact Prod.ext (by dsimp only; field_simp; ring) (by simp)
          rwa [heq] at hm
        · exact hEb.1 2
      let s : ℝ := b / a
      have hs_pos : 0 < s := div_pos hb ha
      let Es : Ellipse := ⟨(s * Ea.center.1, s * Ea.center.2), Ea.angle, s * Ea.a, s * Ea.b,
        mul_pos hs_pos Ea.a_pos, mul_pos hs_pos Ea.b_pos⟩
      have hscale : ∀ p : Point, p ∈ region Ea → (s * p.1, s * p.2) ∈ region Es := by
        intro p hp; change radiusSq (coord Es _) ≤ 1
        have : coord Es (s * p.1, s * p.2) = coord Ea p := by
          unfold coord; simp only [Es]
          have hs0 := hs_pos.ne'; have ha0 := Ea.a_pos.ne'; have hb0 := Ea.b_pos.ne'
          exact Prod.ext (by dsimp only; field_simp) (by dsimp only; field_simp)
        rw [this]; exact hp
      have h2 : Encloses (isoscelesTriangle b 1) Es := by
        have hsm : s * a = b := div_mul_cancel₀ b ha.ne'
        have h0_in : ((0 : ℝ), (0 : ℝ)) ∈ region Es := by
          let w : Fin 3 → ℝ | 0 => 1 / 2 | 1 => 1 / 2 | 2 => 0
          have hm := region_convex_comb Ea (isoscelesTriangle a 1) w hEa.1
            (fun j => by fin_cases j <;> dsimp only [w] <;> norm_num)
            (by simp only [Fin.sum_univ_three, w]; norm_num)
          have heq : (∑ j, w j * (isoscelesTriangle a 1 j).1,
              ∑ j, w j * (isoscelesTriangle a 1 j).2) = (0, 0) := by
            simp only [Fin.sum_univ_three, w, isoscelesTriangle]
            exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)
          rw [heq] at hm
          simpa using hscale (0, 0) hm
        have htop : ((0 : ℝ), s) ∈ region Es := by
          simpa [isoscelesTriangle] using hscale (isoscelesTriangle a 1 2) (hEa.1 2)
        intro i; fin_cases i
        · have := hscale (-a, 0) (hEa.1 0)
          simpa [isoscelesTriangle, mul_neg, hsm] using this
        · have := hscale (a, 0) (hEa.1 1)
          simpa [isoscelesTriangle, hsm] using this
        · let w : Fin 2 → ℝ | 0 => 1 - a / b | 1 => a / b
          let pts : Fin 2 → Point | 0 => (0, 0) | 1 => (0, s)
          have ha_div : a / b ≤ 1 := (div_le_one hb).mpr hab
          have hm := region_convex_comb Es pts w
            (fun j => by
              fin_cases j
              · exact h0_in
              · exact htop)
            (fun j => by fin_cases j <;> dsimp only [w] <;> linarith [div_pos ha hb])
            (by simp [Fin.sum_univ_two, w])
          have heq : (∑ j, w j * (pts j).1, ∑ j, w j * (pts j).2) = (0, 1) := by
            simp only [Fin.sum_univ_two, w, pts, s]
            have ha0 := ha.ne'; have hb0 := hb.ne'
            exact Prod.ext (by simp) (by dsimp only; field_simp; ring)
          rw [heq] at hm; exact hm
      refine ⟨hEa.2 Eb h1, ?_⟩
      have := hEb.2 Es h2
      simpa only [Es, s, perimeter_homog hs_pos.le] using this
    have hP_cont : ContinuousOn (fun ε : ℝ => minEnclosingPerimeter (isoscelesTriangle ε 1))
        (Set.Ioi 0) := by
      intro ε (hε : 0 < ε)
      refine ContinuousAt.continuousWithinAt ?_
      rw [Metric.continuousAt_iff]
      intro δ hδ
      let Pε := minEnclosingPerimeter (isoscelesTriangle ε 1)
      have hPε : 0 < Pε := by
        obtain ⟨⟨E, hE, _⟩, _, _⟩ := mathoverflow_429112 _ (hnc_iso ε hε)
        rw [show Pε = perimeter E.a E.b from minEnclosingPerimeter_eq_of_least hE]
        exact lt_trans (mul_pos (by norm_num : (0 : ℝ) < 4) (lt_max_of_lt_left E.a_pos))
          (four_mul_max_lt_perimeter E.a_pos E.b_pos)
      refine ⟨min (ε / 2) (δ * ε / (2 * Pε)), lt_min (half_pos hε) (by positivity), ?_⟩
      intro t ht
      rw [Real.dist_eq] at ht ⊢
      have ht1 : |t - ε| < ε / 2 := lt_of_lt_of_le ht (min_le_left _ _)
      have ht2 : |t - ε| < δ * ε / (2 * Pε) := lt_of_lt_of_le ht (min_le_right _ _)
      have ht_pos : ε / 2 < t := by linarith [(abs_lt.mp ht1).1]
      have htp : 0 < t := by linarith
      set Pt := minEnclosingPerimeter (isoscelesTriangle t 1)
      rcases le_total ε t with hle | hge
      · obtain ⟨hm, hl⟩ := hP_mono_lip ε t hε hle
        rw [abs_of_nonneg (by linarith : 0 ≤ Pt - Pε)]
        rw [abs_of_nonneg (by linarith : 0 ≤ t - ε)] at ht2
        have hdiff : Pt - Pε ≤ (t - ε) * (Pε / ε) := by
          have : (t / ε) * Pε - Pε = (t - ε) * (Pε / ε) := by
            have h0 := hε.ne'; field_simp
          linarith
        have hlt' : (t - ε) * (Pε / ε) < δ / 2 := by
          calc (t - ε) * (Pε / ε) < (δ * ε / (2 * Pε)) * (Pε / ε) :=
                mul_lt_mul_of_pos_right ht2 (div_pos hPε hε)
            _ = δ / 2 := by have h0 := hε.ne'; have h1 := hPε.ne'; field_simp
        linarith
      · obtain ⟨hm, hl⟩ := hP_mono_lip t ε htp hge
        rw [abs_of_nonpos (by linarith : Pt - Pε ≤ 0), neg_sub]
        rw [abs_of_nonpos (by linarith : t - ε ≤ 0), neg_sub] at ht2
        have hPt_pos : 0 < Pt := by
          have : 0 < (ε / t) * Pt := lt_of_lt_of_le hPε hl
          exact pos_of_mul_pos_right this (div_pos hε htp).le
        have hdiff : Pε - Pt ≤ (ε - t) * (Pε / ε) := by
          have h1 : (t / ε) * Pε ≤ Pt := by
            have := mul_le_mul_of_nonneg_left hl (div_pos htp hε).le
            rwa [← mul_assoc, div_mul_div_cancel₀ hε.ne', div_self htp.ne', one_mul] at this
          have h2 : Pε - (t / ε) * Pε = (ε - t) * (Pε / ε) := by
            have h0 := hε.ne'; field_simp
          linarith
        have hlt' : (ε - t) * (Pε / ε) < δ / 2 := by
          calc (ε - t) * (Pε / ε) < (δ * ε / (2 * Pε)) * (Pε / ε) :=
                mul_lt_mul_of_pos_right ht2 (div_pos hPε hε)
            _ = δ / 2 := by have h0 := hε.ne'; have h1 := hPε.ne'; field_simp
        linarith
    have hρ_cont : ContinuousOn ρ (Set.Ioc 0 ε0) := by
      have heq : Set.EqOn ρ
          (fun ε => minEnclosingPerimeter (isoscelesTriangle ε 1) /
            (2 * Real.sqrt (ε ^ 2 + 1))) (Set.Ioc 0 ε0) := by
        intro ε hε; simp only [ρ, perimeterRatio,
          (inscribed_perimeter_sup_and_unattained _ (hnc_iso ε hε.1)).2.2, hmax_iso ε hε]
      refine (ContinuousOn.div (hP_cont.mono (fun ε hε => hε.1))
        (by fun_prop) (fun ε _ => (by positivity : 0 < 2 * Real.sqrt (ε ^ 2 + 1)).ne')).congr heq
    have hρ_lim : Filter.Tendsto ρ (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      have hP_lim : Filter.Tendsto
          (fun ε : ℝ => minEnclosingPerimeter (isoscelesTriangle ε 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        obtain ⟨_, _, _, _, _, _, _, hper_a, _⟩ := thin_isosceles_asymptotics 1 zero_lt_one
        have hscale0 : Filter.Tendsto (fun ε : ℝ => ε * Real.sqrt (Real.log (1 / ε)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have hinv_top : Filter.Tendsto (fun ε : ℝ => 1 / ε)
              (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
            simpa [one_div] using tendsto_inv_nhdsGT_zero
          have hsq0 : Filter.Tendsto (fun r : ℝ => Real.sqrt (Real.log r / r) * Real.sqrt (1 / r))
              Filter.atTop (nhds 0) := by
            have a1 := (Real.continuous_sqrt.tendsto 0).comp tendsto_log_div_r_atTop
            have a2 := (Real.continuous_sqrt.tendsto 0).comp
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop Filter.tendsto_id)
            simpa using a1.mul a2
          refine (hsq0.comp hinv_top).congr' ?_
          filter_upwards [hinv_top.eventually_gt_atTop 2, self_mem_nhdsWithin] with
            ε hr (hε : 0 < ε)
          have hl : 0 ≤ Real.log (1 / ε) := (Real.log_pos (by linarith)).le
          change Real.sqrt (Real.log (1 / ε) / (1 / ε)) * Real.sqrt (1 / (1 / ε)) =
            ε * Real.sqrt (Real.log (1 / ε))
          rw [← Real.sqrt_mul (div_nonneg hl (by positivity))]
          have : Real.log (1 / ε) / (1 / ε) * (1 / (1 / ε)) = ε ^ 2 * Real.log (1 / ε) := by
            have h0 := hε.ne'; field_simp
          rw [this, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
        have hprod : Filter.Tendsto (fun ε : ℝ => 2 +
            ((minEnclosingPerimeter (isoscelesTriangle ε 1) - 2 * 1) /
              (ε * Real.sqrt (Real.log (1 / ε)))) *
            (ε * Real.sqrt (Real.log (1 / ε))))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
          simpa only [mul_zero, add_zero] using
            (tendsto_const_nhds (x := (2 : ℝ))).add (hper_a.mul hscale0)
        refine hprod.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε ⟨hε0', hε1'⟩
        have hgt1 : 1 < 1 / ε := (one_lt_div hε0').mpr (by linarith)
        have hne : ε * Real.sqrt (Real.log (1 / ε)) ≠ 0 :=
          (mul_pos hε0' (Real.sqrt_pos.mpr (Real.log_pos hgt1))).ne'
        rw [div_mul_cancel₀ _ hne]; ring
      have hden_lim : Filter.Tendsto (fun ε : ℝ => 2 * Real.sqrt (ε ^ 2 + 1))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) := by
        have hc : Continuous (fun ε : ℝ => 2 * Real.sqrt (ε ^ 2 + 1)) := by fun_prop
        simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      have hq : Filter.Tendsto
          (fun ε : ℝ => minEnclosingPerimeter (isoscelesTriangle ε 1) /
            (2 * Real.sqrt (ε ^ 2 + 1)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hdiv : Filter.Tendsto
            (fun ε : ℝ => minEnclosingPerimeter (isoscelesTriangle ε 1) /
              (2 * Real.sqrt (ε ^ 2 + 1)))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / 2)) :=
          Filter.Tendsto.div hP_lim hden_lim two_ne_zero
        rwa [div_self two_ne_zero] at hdiv
      refine hq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hε0] with ε ⟨hεp, hεlt⟩
      simp only [ρ, perimeterRatio,
        (inscribed_perimeter_sup_and_unattained _ (hnc_iso ε hεp)).2.2,
        hmax_iso ε ⟨hεp, hεlt.le⟩]
    have hev := (hρ_lim.eventually (gt_mem_nhds hx1)).and (Ioo_mem_nhdsGT hε0)
    obtain ⟨ε1, hρε1, hε1_pos, hε1_lt⟩ := hev.frequently.exists
    obtain ⟨ε, hεI, hρε⟩ := intermediate_value_Icc hε1_lt.le
      (hρ_cont.mono (fun t ht => ⟨lt_of_lt_of_le hε1_pos ht.1, ht.2⟩))
      ⟨hρε1.le, hρ_eq.symm ▸ hx2⟩
    exact ⟨isoscelesTriangle ε 1, hnc_iso ε (lt_of_lt_of_le hε1_pos hεI.1), hρε.symm⟩

end

end Mathoverflow429112

end
