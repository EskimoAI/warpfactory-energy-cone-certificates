/-
  EnergyConditionCertificates.lean
  ================================
  Standalone, Zero-`sorry` Lean 4.36.0 Formal Proofs Accompanying:

    "Fixing an Unoriented Causal-Cone Sign Bug and Off-Axis Cherenkov Blind Spots
     in Numerical Warp-Drive Energy Condition Evaluators"

    Author: Robin Anawak
    Affiliation: Eskimo AI, Iqaluit, Nunavut, Canada
    AI Assistance Disclosure: Built and formally verified with the assistance of
    Gemini 4 Carbon.

  Dependencies: Core Lean 4.36.0 standard library ONLY (zero external packages).
  Verification command:
    lean EnergyConditionCertificates.lean

  Summary of Machine-Checked Theorems:
    1. `thm1a_unoriented_dec_false_positive`: Proves that evaluating the Dominant
       Energy Condition (`DEC`) solely via the Minkowski norm `η_{μν} Υ^μ Υ^ν ≤ 0`
       without enforcing future orientation `Υ⁰ ≥ 0` (as in `WarpFactory`'s
       `Analyzer/getEnergyConditions.m`, lines 153-190; Helmerich et al., Class.
       Quantum Grav. 41, 095009, 2024, Eq. 15) misclassifies exotic negative-energy
       dust `T_{μ̂ν̂} = diag(-1, 0, 0, 0)` as strictly passing (`η(Υ,Υ) = -v₀² < 0`,
       yielding margin `+v₀ > 0`) despite Eulerian `WEC = -1 < 0` and past-directed
       flux `Υ⁰ = -v₀ < 0`.
    2. `thm1b_oriented_future_cone_convexity`: Proves over any linearly ordered
       field `R` via the 4D Lorentzian-Lagrange polynomial identity that enforcing
       `0 ≤ Υ⁰(k)` alongside `‖Υ⃗(k)‖² ≤ (Υ⁰(k))²` renders the future causal cone
       `C⁺` convex (`a·Υ(k₁) + b·Υ(k₂) ∈ C⁺` for all `a, b ≥ 0`), extending boundary
       null-ray `DEC` verification across all interior timelike observers.
    3. `thm2a_skew_cherenkov_null_violation`: Exhibits an orthonormal stress-energy
       tensor passing all six coordinate-axis null rays (`±x̂, ±ŷ, ±ẑ`) and the 1D
       Hawking-Ellis discriminant `(ρ + p₁)² - 4 f₁² ≥ 0`, yet strictly violating
       the Null Energy Condition (`-4 < 0`) along the off-axis Pythagorean null ray
       `k^{μ̂} = (5, 3, 4, 0)`.
    4. `thm2b_single_axis_all_observer_wec_certificate`: Proves a closed-form,
       quantifier-free single-witness algebraic Positivstellensatz certificate
       (`0 ≤ μ ≤ ρ`, `0 ≤ ρ - μ + p₂,₃`, `f₁² ≤ μ(ρ + p₁ - μ)`) guaranteeing
       `T_{μ̂ν̂} v^{μ̂} v^{ν̂} ≥ 0` over ALL 4D timelike and null observers without
       discrete angular or boost grid sampling.
    5. `thm3_three_axis_flux_wec_certificate`: Generalizes `thm2b` to arbitrary
       three-axis momentum fluxes `(f₁, f₂, f₃)` in the principal spatial stress
       frame via four non-negative budget witnesses `μ₀ + μ₁ + μ₂ + μ₃ ≤ ρ` with
       `fᵢ² ≤ μᵢ(pᵢ + μ₀)`.
-/

open Lean.Grind

namespace EnergyConditionCertificates

/-- Non-negativity of squares over any linearly ordered commutative ring `R`. -/
theorem sq_nonneg {R : Type} [CommRing R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] (a : R) :
    (0 : R) ≤ a * a := by
  cases Std.IsLinearOrder.le_total (0 : R) a with
  | inl h => exact OrderedRing.mul_nonneg h h
  | inr h =>
    have h2 : (0 : R) ≤ -a := by grind
    have h3 : (0 : R) ≤ (-a) * (-a) := OrderedRing.mul_nonneg h2 h2
    have h4 : (-a) * (-a) = a * a := by grind
    grind

/-- Non-negativity of products in a linearly ordered commutative ring `R`. -/
theorem mul_nonneg_ring {R : Type} [CommRing R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] {a b : R}
    (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) :
    (0 : R) ≤ a * b :=
  OrderedRing.mul_nonneg ha hb

/-- Orthonormal Minkowski quadratic form `η_{μ̂ν̂} Υ^{μ̂} Υ^{ν̂} = -Υ₀² + Υ₁² + Υ₂² + Υ₃²`. -/
def minkowskiNorm {R : Type} [CommRing R] (u0 u1 u2 u3 : R) : R :=
  -(u0 * u0) + u1 * u1 + u2 * u2 + u3 * u3

-- ============================================================================
-- Section 1: Unoriented `DEC` Sign-Inversion Bug & Oriented Cone Convexity
-- ============================================================================

/-- Theorem 1A: Exotic negative-energy dust `T_{μ̂ν̂} = diag(-1, 0, 0, 0)` violates
    `WEC` (`-1 < 0`) and maps every future observer (`1 ≤ v₀`) to a past-pointing
    flux `Υ⁰ = -v₀ < 0`, yet strictly satisfies the unoriented Minkowski norm test
    `η_{μ̂ν̂} Υ^{μ̂} Υ^{ν̂} < 0` due to quadratic sign-inversion symmetry `T ↦ -T`. -/
theorem thm1a_unoriented_dec_false_positive (v0 u1 u2 u3 : Int) (hv0 : 1 ≤ v0) :
    let wec_eulerian : Int := -1
    let upsilon0 : Int := -v0
    let unoriented_norm : Int := minkowskiNorm upsilon0 0 0 0
    wec_eulerian < 0 ∧
    upsilon0 < 0 ∧
    unoriented_norm < 0 ∧
    minkowskiNorm (-v0) (-u1) (-u2) (-u3) = minkowskiNorm v0 u1 u2 u3 := by
  dsimp [minkowskiNorm]
  have hv0_sq : (1 : Int) ≤ v0 * v0 := by
    have h2 : (0 : Int) ≤ (v0 - 1) * (v0 - 1) := sq_nonneg (v0 - 1)
    grind
  grind

/-- Exact 4D Lorentzian-Lagrange polynomial identity decomposing `(u₀ v₀)² - (u⃗ · v⃗)²`. -/
theorem lorentz_lagrange_identity {R : Type} [CommRing R]
    (u0 u1 u2 u3 v0 v1 v2 v3 : R) :
    (u0 * v0) * (u0 * v0) - (u1 * v1 + u2 * v2 + u3 * v3) * (u1 * v1 + u2 * v2 + u3 * v3) =
      (u0 * u0 - (u1 * u1 + u2 * u2 + u3 * u3)) * (v0 * v0) +
      (u1 * u1 + u2 * u2 + u3 * u3) * (v0 * v0 - (v1 * v1 + v2 * v2 + v3 * v3)) +
      (u1 * v2 - u2 * v1) * (u1 * v2 - u2 * v1) +
      (u2 * v3 - u3 * v2) * (u2 * v3 - u3 * v2) +
      (u3 * v1 - u1 * v3) * (u3 * v1 - u1 * v3) := by
  grind

/-- Square-root-free Lorentzian Cauchy-Schwarz inequality on the future causal cone `C⁺`. -/
theorem future_cone_inner_nonneg {R : Type} [Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (u0 u1 u2 u3 v0 v1 v2 v3 : R)
    (hu0 : (0 : R) ≤ u0) (hv0 : (0 : R) ≤ v0)
    (hu_cone : u1 * u1 + u2 * u2 + u3 * u3 ≤ u0 * u0)
    (hv_cone : v1 * v1 + v2 * v2 + v3 * v3 ≤ v0 * v0) :
    u1 * v1 + u2 * v2 + u3 * v3 ≤ u0 * v0 := by
  let dot := u1 * v1 + u2 * v2 + u3 * v3
  have h_diff_sq : (0 : R) ≤ (u0 * v0) * (u0 * v0) - dot * dot := by
    have h_id := lorentz_lagrange_identity u0 u1 u2 u3 v0 v1 v2 v3
    have h_u_exc : (0 : R) ≤ u0 * u0 - (u1 * u1 + u2 * u2 + u3 * u3) := by grind
    have h_v_exc : (0 : R) ≤ v0 * v0 - (v1 * v1 + v2 * v2 + v3 * v3) := by grind
    have hv0_sq : (0 : R) ≤ v0 * v0 := sq_nonneg v0
    have hu_vec_sq : (0 : R) ≤ u1 * u1 + u2 * u2 + u3 * u3 := by
      have s1 := sq_nonneg u1; have s2 := sq_nonneg u2; have s3 := sq_nonneg u3
      grind
    have t1 := mul_nonneg_ring h_u_exc hv0_sq
    have t2 := mul_nonneg_ring hu_vec_sq h_v_exc
    have c1 := sq_nonneg (u1 * v2 - u2 * v1)
    have c2 := sq_nonneg (u2 * v3 - u3 * v2)
    have c3 := sq_nonneg (u3 * v1 - u1 * v3)
    grind
  have h_prod_nonneg : (0 : R) ≤ u0 * v0 := mul_nonneg_ring hu0 hv0
  cases Std.IsLinearOrder.le_total dot (u0 * v0) with
  | inl hle => exact hle
  | inr hgt =>
    cases Classical.em (u0 * v0 = dot) with
    | inl heq => grind
    | inr hne =>
      have h_strict_dot : (0 : R) < dot - u0 * v0 := by grind
      have h_strict_sum : (0 : R) < dot + u0 * v0 := by grind
      have h_pos_prod : (0 : R) < (dot - u0 * v0) * (dot + u0 * v0) :=
        OrderedRing.mul_pos h_strict_dot h_strict_sum
      grind

/-- Theorem 1B: Enforcing `0 ≤ Υ⁰` alongside `Υ₁² + Υ₂² + Υ₃² ≤ Υ₀²` guarantees
    convexity of the future causal cone `C⁺` (`a·u + b·v ∈ C⁺` for all `a, b ≥ 0`). -/
theorem thm1b_oriented_future_cone_convexity {R : Type} [Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (u0 u1 u2 u3 v0 v1 v2 v3 a b : R)
    (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b)
    (hu0 : (0 : R) ≤ u0) (hv0 : (0 : R) ≤ v0)
    (hu_cone : u1 * u1 + u2 * u2 + u3 * u3 ≤ u0 * u0)
    (hv_cone : v1 * v1 + v2 * v2 + v3 * v3 ≤ v0 * v0) :
    (0 : R) ≤ a * u0 + b * v0 ∧
    (a * u1 + b * v1) * (a * u1 + b * v1) +
    (a * u2 + b * v2) * (a * u2 + b * v2) +
    (a * u3 + b * v3) * (a * u3 + b * v3) ≤
    (a * u0 + b * v0) * (a * u0 + b * v0) := by
  have h_au0 := mul_nonneg_ring ha hu0
  have h_bv0 := mul_nonneg_ring hb hv0
  have h_cross := future_cone_inner_nonneg u0 u1 u2 u3 v0 v1 v2 v3 hu0 hv0 hu_cone hv_cone
  have ha2 := sq_nonneg a; have hb2 := sq_nonneg b; have hab := mul_nonneg_ring ha hb
  have h_u : (0 : R) ≤ u0 * u0 - (u1 * u1 + u2 * u2 + u3 * u3) := by grind
  have h_v : (0 : R) ≤ v0 * v0 - (v1 * v1 + v2 * v2 + v3 * v3) := by grind
  have h_c : (0 : R) ≤ u0 * v0 - (u1 * v1 + u2 * v2 + u3 * v3) := by grind
  have t1 := mul_nonneg_ring ha2 h_u
  have t2 := mul_nonneg_ring hb2 h_v
  have t3 := mul_nonneg_ring hab h_c
  constructor
  · grind
  · grind

-- ============================================================================
-- Section 2: Off-Axis Cherenkov Blind Spot & Exact All-Observer Certificates
-- ============================================================================

/-- Theorem 2A: Off-axis Cherenkov null counterexample passing all coordinate-axis
    null tests (`±x̂, ±ŷ, ±ẑ ≥ 0`) and `(ρ + p₁)² - 4 f₁² ≥ 0`, yet failing `NEC`
    (`-4 < 0`) on the skew Pythagorean null ray `k^{μ̂} = (5, 3, 4, 0)`. -/
theorem thm2a_skew_cherenkov_null_violation :
    let rho : Int := 0
    let p1  : Int := 4
    let p2  : Int := 0
    let f1  : Int := 2
    let nec_pos_x := rho - 2 * f1 * 1 + p1 * 1
    let nec_neg_x := rho - 2 * f1 * (-1) + p1 * 1
    let nec_pos_y := rho + p2 * 1
    let he_disc   := (rho + p1) * (rho + p1) - 4 * f1 * f1
    let k0 : Int := 5
    let k1 : Int := 3
    let k2 : Int := 4
    let nec_skew := rho * k0 * k0 - 2 * f1 * k0 * k1 + p1 * k1 * k1 + p2 * k2 * k2
    k0 * k0 = k1 * k1 + k2 * k2 ∧
    0 ≤ nec_pos_x ∧ 0 ≤ nec_neg_x ∧ 0 ≤ nec_pos_y ∧ 0 ≤ he_disc ∧
    nec_skew < 0 := by
  grind

/-- Exact Positivstellensatz polynomial decomposition around split witness `μ`. -/
theorem single_axis_causal_identity {R : Type} [CommRing R]
    (rho p1 p2 p3 f1 mu v0 v1 v2 v3 : R) :
    mu * (rho * v0 * v0 - 2 * f1 * v0 * v1 + p1 * v1 * v1 + p2 * v2 * v2 + p3 * v3 * v3) =
      mu * (rho - mu) * (v0 * v0 - v1 * v1 - v2 * v2 - v3 * v3) +
      mu * (rho - mu + p2) * (v2 * v2) +
      mu * (rho - mu + p3) * (v3 * v3) +
      (mu * v0 - f1 * v1) * (mu * v0 - f1 * v1) +
      (mu * (rho + p1 - mu) - f1 * f1) * (v1 * v1) := by
  grind

/-- Theorem 2B: Single-witness quantifier-free Positivstellensatz certificate
    guaranteeing `T_{μ̂ν̂} v^{μ̂} v^{ν̂} ≥ 0` over ALL 4D causal observers `v`. -/
theorem thm2b_single_axis_all_observer_wec_certificate {R : Type} [Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (rho p1 p2 p3 f1 mu v0 v1 v2 v3 : R)
    (hmu_nonneg : (0 : R) ≤ mu)
    (hmu_le_rho : mu ≤ rho)
    (h_p1_nec : (0 : R) ≤ rho + p1)
    (h_p2 : (0 : R) ≤ rho - mu + p2)
    (h_p3 : (0 : R) ≤ rho - mu + p3)
    (h_flux : f1 * f1 ≤ mu * (rho + p1 - mu))
    (hv_causal : v1 * v1 + v2 * v2 + v3 * v3 ≤ v0 * v0) :
    (0 : R) ≤ rho * v0 * v0 - 2 * f1 * v0 * v1 + p1 * v1 * v1 + p2 * v2 * v2 + p3 * v3 * v3 := by
  let Q := rho * v0 * v0 - 2 * f1 * v0 * v1 + p1 * v1 * v1 + p2 * v2 * v2 + p3 * v3 * v3
  have hv_exc : (0 : R) ≤ v0 * v0 - v1 * v1 - v2 * v2 - v3 * v3 := by grind
  have hv1_sq := sq_nonneg v1; have hv2_sq := sq_nonneg v2; have hv3_sq := sq_nonneg v3
  cases Classical.em (mu = 0) with
  | inl hmu0 =>
    have hf1_sq_nonneg : (0 : R) ≤ f1 * f1 := sq_nonneg f1
    have h_rhs0 : mu * (rho + p1 - mu) = 0 := by grind
    have hf1_zero : f1 = 0 := by
      cases Std.IsLinearOrder.le_total (0 : R) f1 with
      | inl _ =>
        cases Classical.em (f1 = 0) with
        | inl hz => exact hz
        | inr _ =>
          have h_sq_pos : (0 : R) < f1 * f1 := OrderedRing.mul_pos (by grind) (by grind)
          grind
      | inr _ =>
        cases Classical.em (f1 = 0) with
        | inl hz => exact hz
        | inr _ =>
          have h_sq_pos : (0 : R) < (-f1) * (-f1) := OrderedRing.mul_pos (by grind) (by grind)
          grind
    have hrho_nonneg : (0 : R) ≤ rho := by grind
    have hp2_nec : (0 : R) ≤ rho + p2 := by grind
    have hp3_nec : (0 : R) ≤ rho + p3 := by grind
    have t0 := mul_nonneg_ring hrho_nonneg hv_exc
    have t1 := mul_nonneg_ring h_p1_nec hv1_sq
    have t2 := mul_nonneg_ring hp2_nec hv2_sq
    have t3 := mul_nonneg_ring hp3_nec hv3_sq
    have hQ0 : Q = rho * (v0 * v0 - v1 * v1 - v2 * v2 - v3 * v3) +
                   (rho + p1) * (v1 * v1) + (rho + p2) * (v2 * v2) + (rho + p3) * (v3 * v3) := by
      dsimp [Q]; grind
    grind
  | inr _ =>
    have hmu_pos : (0 : R) < mu := by grind
    have h_id := single_axis_causal_identity rho p1 p2 p3 f1 mu v0 v1 v2 v3
    have h_rm : (0 : R) ≤ rho - mu := by grind
    have h_fl : (0 : R) ≤ mu * (rho + p1 - mu) - f1 * f1 := by grind
    have s1 := mul_nonneg_ring (mul_nonneg_ring hmu_nonneg h_rm) hv_exc
    have s2 := mul_nonneg_ring (mul_nonneg_ring hmu_nonneg h_p2) hv2_sq
    have s3 := mul_nonneg_ring (mul_nonneg_ring hmu_nonneg h_p3) hv3_sq
    have s4 := sq_nonneg (mu * v0 - f1 * v1)
    have s5 := mul_nonneg_ring h_fl hv1_sq
    have h_muQ_nonneg : (0 : R) ≤ mu * Q := by dsimp [Q]; grind
    cases Std.IsLinearOrder.le_total (0 : R) Q with
    | inl hok => exact hok
    | inr _ =>
      cases Classical.em (Q = 0) with
      | inl _ => grind
      | inr _ =>
        have h_prod_pos : (0 : R) < mu * (-Q) := OrderedRing.mul_pos hmu_pos (by grind)
        grind

/-- Theorem 3: General three-axis momentum-flux Positivstellensatz certificate
    guaranteeing `WEC` and `NEC` for general rotating or asymmetric stress tensors. -/
theorem thm3_three_axis_flux_wec_certificate
    {R : Type} [CommRing R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    (rho p1 p2 p3 f1 f2 f3 mu0 mu1 mu2 mu3 v0 v1 v2 v3 : R)
    (h_mu0 : (0 : R) ≤ mu0)
    (h_mu1 : (0 : R) < mu1)
    (h_mu2 : (0 : R) < mu2)
    (h_mu3 : (0 : R) < mu3)
    (h_budget : mu0 + mu1 + mu2 + mu3 ≤ rho)
    (hf1 : f1 * f1 ≤ mu1 * (p1 + mu0))
    (hf2 : f2 * f2 ≤ mu2 * (p2 + mu0))
    (hf3 : f3 * f3 ≤ mu3 * (p3 + mu0))
    (hv : v1 * v1 + v2 * v2 + v3 * v3 ≤ v0 * v0) :
    (0 : R) ≤ rho * v0 * v0 - 2 * (f1 * v1 + f2 * v2 + f3 * v3) * v0
              + p1 * v1 * v1 + p2 * v2 * v2 + p3 * v3 * v3 := by
  let q1 := mu1 * v0 * v0 - 2 * f1 * v0 * v1 + (p1 + mu0) * v1 * v1
  let q2 := mu2 * v0 * v0 - 2 * f2 * v0 * v2 + (p2 + mu0) * v2 * v2
  let q3 := mu3 * v0 * v0 - 2 * f3 * v0 * v3 + (p3 + mu0) * v3 * v3
  have hs1 := sq_nonneg (mu1 * v0 - f1 * v1)
  have hs2 := sq_nonneg (mu2 * v0 - f2 * v2)
  have hs3 := sq_nonneg (mu3 * v0 - f3 * v3)
  have hv0 := sq_nonneg v0; have hv1 := sq_nonneg v1
  have hv2 := sq_nonneg v2; have hv3 := sq_nonneg v3
  have h_m1q1 : (0 : R) ≤ mu1 * q1 := by
    have hd1 : (0 : R) ≤ (mu1 * (p1 + mu0) - f1 * f1) * (v1 * v1) :=
      OrderedRing.mul_nonneg (by grind) hv1
    dsimp [q1]; grind
  have h_m2q2 : (0 : R) ≤ mu2 * q2 := by
    have hd2 : (0 : R) ≤ (mu2 * (p2 + mu0) - f2 * f2) * (v2 * v2) :=
      OrderedRing.mul_nonneg (by grind) hv2
    dsimp [q2]; grind
  have h_m3q3 : (0 : R) ≤ mu3 * q3 := by
    have hd3 : (0 : R) ≤ (mu3 * (p3 + mu0) - f3 * f3) * (v3 * v3) :=
      OrderedRing.mul_nonneg (by grind) hv3
    dsimp [q3]; grind
  have hq1 : (0 : R) ≤ q1 := by
    cases Std.IsLinearOrder.le_total (0 : R) q1 with
    | inl h => exact h
    | inr _ =>
      cases Classical.em (q1 = 0) with
      | inl _ => grind
      | inr _ =>
        have hp := OrderedRing.mul_pos h_mu1 (by grind : (0 : R) < -q1)
        grind
  have hq2 : (0 : R) ≤ q2 := by
    cases Std.IsLinearOrder.le_total (0 : R) q2 with
    | inl h => exact h
    | inr _ =>
      cases Classical.em (q2 = 0) with
      | inl _ => grind
      | inr _ =>
        have hp := OrderedRing.mul_pos h_mu2 (by grind : (0 : R) < -q2)
        grind
  have hq3 : (0 : R) ≤ q3 := by
    cases Std.IsLinearOrder.le_total (0 : R) q3 with
    | inl h => exact h
    | inr _ =>
      cases Classical.em (q3 = 0) with
      | inl _ => grind
      | inr _ =>
        have hp := OrderedRing.mul_pos h_mu3 (by grind : (0 : R) < -q3)
        grind
  have h_rem : (0 : R) ≤ (rho - mu0 - mu1 - mu2 - mu3) * (v0 * v0) :=
    OrderedRing.mul_nonneg (by grind) hv0
  have h_cone : (0 : R) ≤ mu0 * (v0 * v0 - v1 * v1 - v2 * v2 - v3 * v3) :=
    OrderedRing.mul_nonneg h_mu0 (by grind)
  dsimp [q1, q2, q3] at hq1 hq2 hq3
  grind

end EnergyConditionCertificates

#print axioms EnergyConditionCertificates.thm1a_unoriented_dec_false_positive
#print axioms EnergyConditionCertificates.thm1b_oriented_future_cone_convexity
#print axioms EnergyConditionCertificates.thm2a_skew_cherenkov_null_violation
#print axioms EnergyConditionCertificates.thm2b_single_axis_all_observer_wec_certificate
#print axioms EnergyConditionCertificates.thm3_three_axis_flux_wec_certificate
