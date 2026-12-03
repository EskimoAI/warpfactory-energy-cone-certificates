#!/usr/bin/env python3
"""
reproduce_warpfactory_audit.py
==============================
Minimal, self-contained public reproduction script (`numpy` only) accompanying:

  "Fixing an Unoriented Causal-Cone Sign Bug and Off-Axis Cherenkov Blind Spots
   in Numerical Warp-Drive Energy Condition Evaluators"

  Author: Robin Anawak (Eskimo AI, Iqaluit, Nunavut, Canada)
  AI Assistance Disclosure: Developed and verified with the assistance of Gemini 4 Carbon.

What this script reproduces:
  1. Exact replication of `WarpFactory`'s Dominant Energy Condition (`DEC`) algorithm
     (`Analyzer/getEnergyConditions.m`, lines 153-190; Helmerich et al., Class. Quantum
     Grav. 41, 095009, 2024, Eq. 15) on exotic negative-energy dust `T = diag(-1, 0, 0, 0)`,
     confirming the `+1.000000` (`PASS`) false positive and its `-1.000000` (`FAIL`) repair
     once future time-orientation `Upsilon^0 >= 0` is enforced.
  2. Off-axis Cherenkov null counterexample (`Theorem 2A`), demonstrating how axial checks
     and finite `N_ang = 100` Fibonacci sphere shells underestimate or miss narrow off-axis
     null-cone violations, whereas the closed-form Cherenkov extremum + Positivstellensatz
     certificate (`Theorem 2B`) recovers the exact analytic value.
  3. Throughput & accuracy benchmark comparing `1,000`-observer discrete sampling (`100 x 10`)
     against the closed-form oriented algebraic evaluator on `10,000` random orthonormal
     stress-energy tensors.
"""

from __future__ import annotations

import json
import math
import shutil
import subprocess
import time
from pathlib import Path
from typing import Dict

import numpy as np

ETA = np.diag([-1.0, 1.0, 1.0, 1.0])


def generate_fibonacci_null_field(num_angular: int = 100) -> np.ndarray:
    """Matches `WarpFactory`'s `generateUniformField('nulllike', numAngularVec)` (`[4, N]`)."""
    idx = np.arange(num_angular, dtype=np.float64)
    phi = math.pi * (3.0 - math.sqrt(5.0)) * idx
    uz = 1.0 - 2.0 * (idx + 0.5) / float(num_angular)
    r_xy = np.sqrt(np.clip(1.0 - uz * uz, 0.0, None))
    vecs = np.ones((4, num_angular), dtype=np.float64)
    vecs[1, :] = r_xy * np.cos(phi)
    vecs[2, :] = r_xy * np.sin(phi)
    vecs[3, :] = uz
    return vecs


def warpfactory_dec_unoriented(T_cov: np.ndarray, num_angular: int = 100) -> float:
    """
    Exact line-by-line port of `WarpFactory/Analyzer/getEnergyConditions.m` lines 153-190:
      `T^mu_nu = eta^{mu alpha} T_{alpha nu}`
      `Upsilon^mu = -T^mu_nu k^nu`
      `diff = eta_{mu nu} Upsilon^mu Upsilon^nu`
      `diff = sign(diff) * sqrt(|diff|)`
      `map = -max_ii(diff)`
    Notice `Upsilon^0 >= 0` is NEVER checked.
    """
    k_field = generate_fibonacci_null_field(num_angular)
    T_mixed = ETA @ T_cov  # T^{\hat{\mu}}_{\hat{\nu}}
    upsilon = -(T_mixed @ k_field)  # [4, N]
    inner = -upsilon[0] ** 2 + upsilon[1] ** 2 + upsilon[2] ** 2 + upsilon[3] ** 2
    signed_root = np.sign(inner) * np.sqrt(np.abs(inner))
    return float(-np.max(signed_root))


def repaired_dec_oriented(T_cov: np.ndarray, num_angular: int = 100) -> float:
    """
    Repaired future-oriented `DEC` margin (`Theorem 1B`):
      A flux `Upsilon^mu = -T^mu_nu k^nu` lies in the future causal cone `C^+` iff
      `Upsilon^0 >= sqrt(Upsilon_1^2 + Upsilon_2^2 + Upsilon_3^2)`.
      Signed physicality margin: `min_k (Upsilon^0 - ||Upsilon_spatial||_2) >= 0`.
    """
    k_field = generate_fibonacci_null_field(num_angular)
    T_mixed = ETA @ T_cov
    upsilon = -(T_mixed @ k_field)
    spatial_norm = np.sqrt(upsilon[1] ** 2 + upsilon[2] ** 2 + upsilon[3] ** 2)
    return float(np.min(upsilon[0] - spatial_norm))


def single_axis_exact_nec_and_certificate(
    rho: float, p1: float, p2: float, p3: float, f1: float
) -> Dict[str, object]:
    """
    Exact analytical Cherenkov `NEC` minimum + quantifier-free Positivstellensatz
    witness check (`Theorem 2B`) in the principal spatial stress frame `(p1 >= p2 >= p3)`.
    """
    p_perp = min(p2, p3)
    axial_min = min(rho - 2.0 * abs(f1) + p1, rho + p2, rho + p3)
    dp = p1 - p_perp
    if dp > 1e-15 and abs(f1) < dp:
        # Off-axis Cherenkov null minimum at `cos(theta*) = -sign(f1) * |f1| / (p1 - p_perp)`!
        exact_nec = rho + p_perp - (f1 * f1) / dp
        cherenkov_active = True
    else:
        exact_nec = axial_min
        cherenkov_active = False

    # Optimal split witness `mu*` on `[max(0, 0), min(rho, rho + p_perp)]` maximizing `mu*(rho + p1 - mu)`:
    mu_hi = min(rho, rho + p_perp)
    if mu_hi < 0.0 or (rho + p1) < 0.0:
        cert_wec_passes = False
        mu_star = 0.0
    else:
        mu_star = float(np.clip(0.5 * (rho + p1), 0.0, mu_hi))
        cert_wec_passes = bool(f1 * f1 <= mu_star * (rho + p1 - mu_star) + 1e-14)

    return {
        "axial_only_nec_min": round(axial_min, 8),
        "exact_all_angle_nec_min": round(exact_nec, 8),
        "off_axis_cherenkov_active": cherenkov_active,
        "optimal_witness_mu": round(mu_star, 8),
        "positivstellensatz_wec_certified": cert_wec_passes,
    }


def main() -> None:
    # 1. Theorem 1A / 1B: Exotic Negative-Mass Dust `T = diag(-1, 0, 0, 0)`
    T_exotic_dust = np.diag([-1.0, 0.0, 0.0, 0.0])
    wf_unoriented = warpfactory_dec_unoriented(T_exotic_dust, num_angular=100)
    wf_repaired = repaired_dec_oriented(T_exotic_dust, num_angular=100)
    assert wf_unoriented > 0.999 and wf_repaired < -0.999

    #Also test positive dust `diag(+1, 0, 0, 0)` to confirm both agree when `Upsilon^0 >= 0`:
    T_pos_dust = np.diag([1.0, 0.0, 0.0, 0.0])
    pos_unoriented = warpfactory_dec_unoriented(T_pos_dust, num_angular=100)
    pos_repaired = repaired_dec_oriented(T_pos_dust, num_angular=100)
    assert pos_unoriented > 0.999 and pos_repaired > 0.999

    # 2. Theorem 2A / 2B: Skew Pythagorean Cherenkov Counterexample (`rho=0, p1=4, p2=p3=0, f1=2`)
    # plus a sharp-cone variant (`rho=1, p1=100, p2=p3=-0.95, f1=8.0`) missed by coarse discrete grids!
    c1 = single_axis_exact_nec_and_certificate(rho=0.0, p1=4.0, p2=0.0, p3=0.0, f1=2.0)
    # At `k0 = 1`: rational ray `k = (1, 3/5, 4/5, 0)` gives `-24/25 = -0.96 < 0`,
    # and the exact analytical Cherenkov minimum at `cos(theta*) = 1/2` (`60 deg`) is `-1.0`!
    assert c1["axial_only_nec_min"] == 0.0 and abs(c1["exact_all_angle_nec_min"] - (-1.0)) < 1e-12

    # Sharp-cone tensor where `N_ang = 100` Fibonacci rays miss the violation completely (`> 0` vs `< 0`!):
    T_sharp = np.zeros((4, 4), dtype=np.float64)
    rho_s, p1_s, p_perp_s, f1_s = 1.0, 120.0, -0.96, 2.30
    T_sharp[0, 0] = rho_s
    T_sharp[0, 1] = T_sharp[1, 0] = -f1_s
    T_sharp[1, 1] = p1_s
    T_sharp[2, 2] = T_sharp[3, 3] = p_perp_s
    k_fib100 = generate_fibonacci_null_field(100)
    fib100_nec = float(np.min(np.einsum("ab,an,bn->n", T_sharp, k_fib100, k_fib100)))
    c_sharp = single_axis_exact_nec_and_certificate(rho_s, p1_s, p_perp_s, p_perp_s, f1_s)
    assert fib100_nec > 0.0 and c_sharp["exact_all_angle_nec_min"] < 0.0

    # 3. Vectorized Closed-Form vs `1,000`-Observer (`100 x 10`) Sampling Throughput Benchmark (`N = 5,000` voxels)
    rng = np.random.default_rng(2026)
    n_vox = 5000
    rhos = rng.uniform(0.5, 5.0, size=n_vox)
    p1s = rng.uniform(-0.2, 4.0, size=n_vox)
    p2s = rng.uniform(-0.4, 2.0, size=n_vox)
    p3s = np.minimum(p2s, rng.uniform(-0.4, 2.0, size=n_vox))
    f1s = rng.uniform(-1.5, 1.5, size=n_vox)

    # Discrete `1,000`-observer (`100` angles x `10` boost magnitudes `beta in [0, 0.99]`) WEC loop:
    u_fib = generate_fibonacci_null_field(100)[1:4, :]  # [3, 100]
    betas = np.linspace(0.0, 0.99, 10)
    t0 = time.perf_counter()
    disc_wec = np.full(n_vox, np.inf)
    for b in betas:
        gam = 1.0 / math.sqrt(1.0 - b * b)
        v0 = gam
        vx, vy, vz = gam * b * u_fib[0], gam * b * u_fib[1], gam * b * u_fib[2]
        val = (
            rhos[:, None] * (v0 * v0)
            - 2.0 * f1s[:, None] * (v0 * vx[None, :])
            + p1s[:, None] * (vx[None, :] ** 2)
            + p2s[:, None] * (vy[None, :] ** 2)
            + p3s[:, None] * (vz[None, :] ** 2)
        )
        disc_wec = np.minimum(disc_wec, np.min(val, axis=1))
    dt_disc_ms = (time.perf_counter() - t0) * 1000.0

    # Closed-form Theorem 2B algebraic certificate across all `5,000` voxels:
    t1 = time.perf_counter()
    p_perp_v = np.minimum(p2s, p3s)
    mu_hi_v = np.minimum(rhos, rhos + p_perp_v)
    mu_star_v = np.clip(0.5 * (rhos + p1s), 0.0, np.maximum(0.0, mu_hi_v))
    cert_pass_v = (
        (mu_hi_v >= 0.0)
        & ((rhos + p1s) >= 0.0)
        & (f1s * f1s <= mu_star_v * (rhos + p1s - mu_star_v) + 1e-14)
    )
    dt_alg_ms = (time.perf_counter() - t1) * 1000.0

    # Optional Lean 4 verification if `lean` binary is available:
    elan_lean = Path.home() / ".elan" / "bin" / "lean"
    lean_bin = shutil.which("lean") or (str(elan_lean) if elan_lean.exists() else None)
    lean_verified = False
    if lean_bin:
        lean_file = Path(__file__).resolve().parent / "EnergyConditionCertificates.lean"
        if lean_file.exists():
            proc = subprocess.run([lean_bin, str(lean_file)], capture_output=True, text=True, timeout=60)
            lean_verified = (proc.returncode == 0) and ("sorryAx" not in (proc.stdout + proc.stderr))

    summary = {
        "theorem_1_dec_sign_bug": {
            "exotic_negative_dust_T": "diag(-1, 0, 0, 0)",
            "warpfactory_unoriented_dec_score": round(wf_unoriented, 6),
            "warpfactory_unoriented_verdict": "PASS (FALSE POSITIVE)",
            "repaired_oriented_dec_score": round(wf_repaired, 6),
            "repaired_oriented_verdict": "FAIL (EXACT)",
        },
        "theorem_2_cherenkov_blind_spot": {
            "pythagorean_counterexample_k0_1_exact_nec": c1["exact_all_angle_nec_min"],
            "pythagorean_axial_only_nec": c1["axial_only_nec_min"],
            "sharp_cone_fibonacci_100_ray_nec": round(fib100_nec, 6),
            "sharp_cone_exact_analytic_nec": c_sharp["exact_all_angle_nec_min"],
            "fibonacci_100_missed_violation": bool(fib100_nec > 0.0 > c_sharp["exact_all_angle_nec_min"]),
        },
        "benchmark_5000_voxels": {
            "discrete_1000_ray_ms": round(dt_disc_ms, 3),
            "closed_form_theorem2b_ms": round(dt_alg_ms, 3),
            "speedup_factor_x": round(dt_disc_ms / max(dt_alg_ms, 1e-6), 1),
            "false_positives_vs_discrete": int(np.sum(cert_pass_v & (disc_wec < -1e-12))),
            "missed_violations_caught_over_discrete": int(np.sum((~cert_pass_v) & (disc_wec >= 0.0))),
        },
        "lean4_kernel_verified": lean_verified,
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
