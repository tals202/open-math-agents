-- Credit: @tals202
/-
Copyright 2026 The Formal Conjectures Authors.
Reduction of the `|V| = 3 * κ + 4` (`5 ≤ κ ≤ 40`) finite boundary residual in the dominating
sparse 1-tough regime of Written on the Wall II Conjecture 199, proving traceability for ALL
`|V| = 3 * κ + 4` with `κ ≥ 15` and reducing the remaining boundary to `5 ≤ κ ≤ 9` (`H1`)
and `10 ≤ κ ≤ 14` (`H2`).
-/
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib
open scoped Classical
open Finset SimpleGraph WrittenOnTheWallII.GraphConjecture199
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
private lemma z1 (K r s d t' g rr B2 al md : ℤ)
    (hK15 : 15 ≤ K) (hd0 : 0 ≤ d) (ht'2 : 2 ≤ t') (hg1 : 1 ≤ g) (hrr0 : 0 ≤ rr)
    (hB20 : 0 ≤ B2) (hB2al : B2 ≤ al) (hmd0 : 0 ≤ md) (hmd_le : md ≤ t')
    (hmd_mul : g * md ≤ 2 * t')
    (hmd_bal : al + 2 * (t' - md) ≤ 8 - 2 * d)
    (hmd_r3 : 2 * rr + al + 4 * (t' - md) ≤ 16 - 4 * d)
    (hK_eq : K = 2 * rr + g + B2 + 4 * d + t' - 3)
    (hs_eq : s = 3 * rr + 2 * g + B2 + 4 * d)
    (hr_eq : r = rr + g + 2 * d)
    (hDS_rg : (rr + g) * (B2 - g + t' - 1) - 2 * d * d + d + t' * (rr + g + 4 * d + t' - 5) ≤ 0)
    (hM_comb : 2 * K * s - s * s + 2 * t' * K ≤ 2 * r * K + 2 * d + 4 * t' * (s - 2 * r + 2))
    (hbad : 5 ≤ t' ∨ (t' = 4 ∧ 1 ≤ d) ∨ (t' = 3 ∧ 2 ≤ d)) :
    False := by
  have hal_ub : 0 ≤ al := by omega
  have hK_rg : 15 ≤ 2 * rr + g + B2 + 4 * d + t' - 3 := by omega
  rcases hbad with ht'5 | ⟨rfl, hd1⟩ | ⟨rfl, hd2⟩
  · by_cases hg3 : 3 ≤ g
    · have h1 : 3 * md ≤ 2 * t' := by nlinarith only [hmd_mul, hg3, hmd0]
      have h2 : t' ≤ 12 - 3 * d := by linarith only [h1, hmd_bal, hal_ub]
      by_cases hg5 : 5 ≤ g
      · have h3 : 5 * md ≤ 2 * t' := by nlinarith only [hmd_mul, hg5, hmd0]
        have h4 : 3 * t' ≤ 20 - 5 * d := by linarith only [h3, hmd_bal, hal_ub]
        have ht'_c : t' = 5 ∨ t' = 6 := by omega
        rcases ht'_c with rfl | rfl
        · have hd_c : d = 0 ∨ d = 1 := by omega
          rcases hd_c with rfl | rfl
          · have hmd_hi : md ≤ 2 := by nlinarith only [hmd_mul, hg5]
            have hmd_c : md = 1 ∨ md = 2 := by omega
            rcases hmd_c with rfl | rfl
            · have hrr0' : rr = 0 := by omega
              have hB20' : B2 = 0 := by omega
              rw [hrr0', hB20'] at hDS_rg hK_rg; nlinarith only [hDS_rg, hK_rg, hmd_mul]
            · nlinarith only [hDS_rg, hmd_mul, hg5, hB20, hrr0]
          · have hmd_hi : md ≤ 2 := by nlinarith only [hmd_mul, hg5]
            have hmd2 : md = 2 := by omega
            have hg5' : g = 5 := by nlinarith only [hmd_mul, hmd2, hg5]
            have hrr0' : rr = 0 := by omega
            have hB20' : B2 = 0 := by omega
            rw [hg5', hrr0', hB20'] at hDS_rg; linarith only [hDS_rg]
        · have hd0' : d = 0 := by omega
          have hmd_hi : md ≤ 2 := by nlinarith only [hmd_mul, hg5]
          have hmd2 : md = 2 := by omega
          have hg6 : g ≤ 6 := by nlinarith only [hmd_mul, hmd2, hg5]
          have hrr0' : rr = 0 := by omega
          have hB20' : B2 = 0 := by omega
          omega
      · have hg4 : g ≤ 4 := by omega
        have hd_le2 : d ≤ 2 := by omega
        nlinarith only [hDS_rg, hB20, hrr0, hg3, hg4, hd0, hd_le2, ht'5]
    · have hg2 : g ≤ 2 := by omega
      have hd_c : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
      rcases hd_c with rfl | rfl | rfl | rfl | rfl
      · nlinarith only [hDS_rg, hB20, hrr0, hg1, hg2, ht'5]
      · nlinarith only [hDS_rg, hB20, hrr0, hg1, hg2, ht'5]
      · nlinarith only [hDS_rg, hB20, hrr0, hg1, hg2, ht'5]
      · have hrr_ub : 2 * rr + B2 ≤ 4 := by omega
        nlinarith only [hDS_rg, hK_rg, hrr_ub, hB20, hrr0, hg1, hg2, ht'5]
      · have hrr0' : rr = 0 := by omega
        have hB20' : B2 = 0 := by omega
        rw [hrr0', hB20'] at hDS_rg hK_rg; nlinarith only [hDS_rg, hK_rg, hg1, hg2, ht'5]
  · have hd_c : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_c with rfl | rfl | rfl | rfl
    · have hmd_c : md = 1 ∨ md = 2 ∨ md = 3 ∨ md = 4 := by omega
      rcases hmd_c with rfl | rfl | rfl | rfl
      · have hrr0' : rr = 0 := by omega
        have hB20' : B2 = 0 := by omega
        omega
      · nlinarith only [hDS_rg, hmd_mul, hB20, hrr0, hg1]
      · nlinarith only [hDS_rg, hmd_mul, hB20, hrr0, hg1]
      · nlinarith only [hDS_rg, hmd_mul, hB20, hrr0, hg1]
    · have hmd_lo : 2 ≤ md := by omega
      have hg4 : g ≤ 4 := by nlinarith only [hmd_mul, hmd_lo, hg1]
      nlinarith only [hDS_rg, hg4, hB20, hrr0, hg1]
    · have hmd_lo : 3 ≤ md := by omega
      have hg2 : g ≤ 2 := by nlinarith only [hmd_mul, hmd_lo, hg1]
      have hrr_ub : 2 * rr + B2 ≤ 4 := by omega
      nlinarith only [hDS_rg, hg2, hrr_ub, hB20, hrr0, hg1]
    · have hmd4 : md = 4 := by omega
      have hg2 : g ≤ 2 := by nlinarith only [hmd_mul, hmd4, hg1]
      have hrr0' : rr = 0 := by omega
      have hB20' : B2 = 0 := by omega
      rw [hrr0', hB20'] at hDS_rg; nlinarith only [hDS_rg, hg2, hg1]
  · have hd_c : d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_c with rfl | rfl | rfl
    · have hmd_c : md = 1 ∨ md = 2 ∨ md = 3 := by omega
      rcases hmd_c with rfl | rfl | rfl
      · have hrr0' : rr = 0 := by omega
        have hB20' : B2 = 0 := by omega
        omega
      · have hg3 : g ≤ 3 := by nlinarith only [hmd_mul]
        have hrr_ub : 2 * rr + B2 ≤ 4 := by omega
        nlinarith only [hDS_rg, hg3, hrr_ub, hB20, hrr0, hg1, hK_rg]
      · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
        nlinarith only [hDS_rg, hg2, hB20, hrr0, hg1, hK_rg]
    · have hmd_lo : 2 ≤ md := by omega
      have hg3 : g ≤ 3 := by nlinarith only [hmd_mul, hmd_lo, hg1]
      have hrr_ub : 2 * rr + B2 ≤ 4 := by omega
      rw [hK_eq, hs_eq, hr_eq] at hM_comb
      nlinarith only [hDS_rg, hM_comb, hg1, hg3, hrr0, hB20, hrr_ub, hK_rg]
    · have hmd3 : md = 3 := by omega
      have hg2 : g ≤ 2 := by nlinarith only [hmd_mul, hmd3, hg1]
      have hrr0' : rr = 0 := by omega
      have hB20' : B2 = 0 := by omega
      rw [hK_eq, hs_eq, hr_eq, hrr0', hB20'] at hM_comb
      nlinarith only [hM_comb, hg1, hg2]
private lemma z2 (d g r3 r4 r4s r4o md : ℤ)
    (hK15 : 15 ≤ g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3)
    (hg1 : 1 ≤ g) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4)
    (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4) (hr4_lb : 4 * r4 + r4o ≤ r4s)
    (hr4_z : r4 = 0 → r4s = 0)
    (hmd0 : 0 ≤ md) (hmd_le : md ≤ 2)
    (hmd_mul : g * md ≤ 2 * 2)
    (hmd_bal : (r4s - 2 * r4 - r4o) + 2 * (2 - md) ≤ 8 - 2 * d)
    (hmd_r3 : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) + 4 * (2 - md) ≤ 16 - 4 * d)
    (hDS2 : 4 * (r3 + r4s - 2 * r4 + 3 * d + 2 - 2) * (g + r3 + r4 + d) +
        2 * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) + 2 * d)
    (hM2 : 2 * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) * (2 * g + 3 * r3 + r4s + 4 * d) -
        (2 * g + 3 * r3 + r4s + 4 * d) ^ 2 + 2 * 2 * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) + 2 * d +
        2 * 2 * (4 + 2 * r3 + r4s - 2 * r4 + r4o))
    (hBM : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + 2 - 3) + 2 * (g + 2 * d) * 2 +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * 2 - (g + 2 * d) * (8 - 2 * d) +
        2 * r3 * (g + r4s - r4 + 4 * d - 3) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4 + 3 * d + 2 - 2) * (r3 + r4 - d) +
        2 * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) + 2 * d)
    (hBM_noM3 : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + 2 - 3) + 2 * (g + 2 * d) * 2 +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * 2 - (g + 2 * d) * (8 - 2 * d) +
        4 * (r3 + r4s - 2 * r4 + 3 * d + 2 - 2) * (r3 + r4 - d) +
        2 * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) + 2 * d)
    (hBM_lo : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + 2 - 3) + 2 * (g + 2 * d) * 2 +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * 2 - (g + 2 * d) * (8 - 2 * d) +
        2 * r3 * (g + r4s - r4 + 4 * d - 3) - r3 * (r4s + r4o) +
        4 * (r3 + r4) +
        2 * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) + 2 * d)
    (hBM_lo0 : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + 2 - 3) + 2 * (g + 2 * d) * 2 +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * 2 - (g + 2 * d) * (8 - 2 * d) +
        4 * (r3 + r4) +
        2 * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + 2 - 3) + 2 * d)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) :
    False := by
  rcases hd with rfl | rfl | rfl | rfl
  · have hmd_c : md = 0 ∨ md = 1 ∨ md = 2 := by omega
    rcases hmd_c with rfl | rfl | rfl
    · have hr4_c : r4 = 0 ∨ r4 = 1 := by omega
      rcases hr4_c with rfl | rfl
      · obtain rfl : r4s = 0 := hr4_z rfl
        obtain rfl : r4o = 0 := by omega
        have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
        rcases hr3_c with rfl | rfl | rfl <;> nlinarith only [hBM, hBM_noM3, hBM_lo, hBM_lo0, hDS2, hK15, hg1]
      · obtain rfl : r3 = 0 := by omega
        have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
        rcases hr4o_c with rfl | rfl
        · obtain rfl : r4s = 4 := by omega
          nlinarith only [hBM_noM3, hBM_lo0, hDS2, hK15, hg1]
        · obtain rfl : r4s = 5 := by omega
          nlinarith only [hBM_noM3, hBM_lo0, hDS2, hK15, hg1]
    · have hg4 : g ≤ 4 := by nlinarith only [hmd_mul]
      have hr4_c : r4 = 0 ∨ r4 = 1 ∨ r4 = 2 := by omega
      rcases hr4_c with rfl | rfl | rfl
      · obtain rfl : r4s = 0 := hr4_z rfl
        obtain rfl : r4o = 0 := by omega
        obtain rfl : g = 4 := by omega
        obtain rfl : r3 = 4 := by omega
        linarith only [hBM]
      · have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
        rcases hr4o_c with rfl | rfl <;>
          nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg4, hr30, hr4_lb, hmd_bal, hmd_r3, hK15]
      · obtain rfl : r3 = 0 := by omega
        obtain rfl : r4o = 2 := by omega
        obtain rfl : r4s = 10 := by omega
        obtain rfl : g = 4 := by omega
        linarith only [hDS2]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM, hBM_noM3, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
  · have hmd_c : md = 0 ∨ md = 1 ∨ md = 2 := by omega
    rcases hmd_c with rfl | rfl | rfl
    · obtain rfl : r3 = 0 := by omega
      obtain rfl : r4 = 0 := by omega
      obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      nlinarith only [hBM_lo0, hK15, hg1]
    · have hg4 : g ≤ 4 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_lo0, hDS2, hM2, hg1, hg4, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_lo0, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
  · have hmd_c : md = 1 ∨ md = 2 := by omega
    rcases hmd_c with rfl | rfl
    · obtain rfl : r3 = 0 := by omega
      obtain rfl : r4 = 0 := by omega
      obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      have hg4 : g ≤ 4 := by nlinarith only [hmd_mul]
      obtain rfl : g = 4 := by omega
      linarith only [hBM_lo0]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_lo, hBM_lo0, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
  · obtain rfl : md = 2 := by omega
    have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
    obtain rfl : r3 = 0 := by omega
    obtain rfl : r4 = 0 := by omega
    obtain rfl : r4s = 0 := hr4_z rfl
    obtain rfl : r4o = 0 := by omega
    nlinarith only [hBM_lo0, hg1, hg2]
private lemma z3 (d t' g r3 r4 r4s r4o md : ℤ)
    (hK15 : 15 ≤ g + 2 * r3 + r4s - r4 + 4 * d + t' - 3)
    (hg1 : 1 ≤ g) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4)
    (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4) (hr4_lb : 4 * r4 + r4o ≤ r4s)
    (hr4_z : r4 = 0 → r4s = 0)
    (hmd0 : 0 ≤ md) (hmd_le : md ≤ t')
    (hmd_mul : g * md ≤ 2 * t')
    (hmd_bal : (r4s - 2 * r4 - r4o) + 2 * (t' - md) ≤ 8 - 2 * d)
    (hmd_r3 : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) + 4 * (t' - md) ≤ 16 - 4 * d)
    (hDS2 : 4 * (r3 + r4s - 2 * r4 + 3 * d + t' - 2) * (g + r3 + r4 + d) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) + 2 * d)
    (hM2 : 2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) * (2 * g + 3 * r3 + r4s + 4 * d) -
        (2 * g + 3 * r3 + r4s + 4 * d) ^ 2 + 2 * t' * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) + 2 * d +
        2 * t' * (4 + 2 * r3 + r4s - 2 * r4 + r4o))
    (hBM : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + t' - 3) + 2 * (g + 2 * d) * t' +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * t' - (g + 2 * d) * (8 - 2 * d) +
        2 * r3 * (g + r4s - r4 + 4 * d - 3) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4 + 3 * d + t' - 2) * (r3 + r4 - d) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) + 2 * d)
    (hBM_noM3 : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + t' - 3) + 2 * (g + 2 * d) * t' +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * t' - (g + 2 * d) * (8 - 2 * d) +
        4 * (r3 + r4s - 2 * r4 + 3 * d + t' - 2) * (r3 + r4 - d) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) + 2 * d)
    (hBM_lo : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + t' - 3) + 2 * (g + 2 * d) * t' +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * t' - (g + 2 * d) * (8 - 2 * d) +
        2 * r3 * (g + r4s - r4 + 4 * d - 3) - r3 * (r4s + r4o) +
        4 * (r3 + r4) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) + 2 * d)
    (hBM_lo0 : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + t' - 3) + 2 * (g + 2 * d) * t' +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * t' - (g + 2 * d) * (8 - 2 * d) +
        4 * (r3 + r4) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 3) + 2 * d)
    (htd : (t' = 3 ∧ (d = 0 ∨ d = 1)) ∨ (t' = 4 ∧ d = 0)) :
    False := by
  rcases htd with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · have hmd_c : md = 0 ∨ md = 1 ∨ md = 2 ∨ md = 3 := by omega
    rcases hmd_c with rfl | rfl | rfl | rfl
    · have hr4_c : r4 = 0 ∨ r4 = 1 := by omega
      rcases hr4_c with rfl | rfl
      · obtain rfl : r4s = 0 := hr4_z rfl
        obtain rfl : r4o = 0 := by omega
        have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
        rcases hr3_c with rfl | rfl | rfl <;> nlinarith only [hBM, hBM_noM3, hDS2, hK15, hg1]
      · obtain rfl : r3 = 0 := by omega
        have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
        rcases hr4o_c with rfl | rfl
        · obtain rfl : r4s = 4 := by omega
          nlinarith only [hBM_noM3, hDS2, hK15, hg1]
        · obtain rfl : r4s = 5 := by omega
          nlinarith only [hBM_noM3, hDS2, hK15, hg1]
    · have hg6 : g ≤ 6 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg6, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
    · have hg3 : g ≤ 3 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg3, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM, hBM_noM3, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
  · have hmd_c : md = 0 ∨ md = 1 ∨ md = 2 ∨ md = 3 := by omega
    rcases hmd_c with rfl | rfl | rfl | rfl
    · obtain rfl : r3 = 0 := by omega
      obtain rfl : r4 = 0 := by omega
      obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      nlinarith only [hBM_lo0, hK15, hg1]
    · have hg6 : g ≤ 6 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_lo0, hDS2, hM2, hg1, hg6, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
    · have hg3 : g ≤ 3 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_lo0, hDS2, hM2, hg1, hg3, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_lo, hBM_lo0, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
  · have hmd_c : md = 0 ∨ md = 1 ∨ md = 2 ∨ md = 3 ∨ md = 4 := by omega
    rcases hmd_c with rfl | rfl | rfl | rfl | rfl
    · obtain rfl : r3 = 0 := by omega
      obtain rfl : r4 = 0 := by omega
      obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      nlinarith only [hBM_noM3, hK15, hg1]
    · have hg8 : g ≤ 8 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg8, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
    · have hg4 : g ≤ 4 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg4, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK15]
private lemma z4
    (K r s d t' g rr B2 r3 r4 r4s r4o al md : ℤ)
    (hK15 : 15 ≤ K) (hd0 : 0 ≤ d) (hd_le4 : d ≤ 4) (ht'2 : 2 ≤ t')
    (ht_case : (t' = 2 ∧ 1 ≤ d) ∨ 3 ≤ t')
    (hg1 : 1 ≤ g) (hrr0 : 0 ≤ rr) (hB20 : 0 ≤ B2) (hB2al : B2 ≤ al)
    (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4) (hr4o0 : 0 ≤ r4o) (hr4_oddZ : r4o ≤ r4)
    (hr4_lbZ : 4 * r4 + r4o ≤ r4s) (hr4_zero : r4 = 0 → r4s = 0)
    (hal_eqZ : al = r4s - 2 * r4 - r4o) (hmd0 : 0 ≤ md) (hmd_leZ : md ≤ t')
    (hmd_mul : g * md ≤ 2 * t') (hmd_bal : al + 2 * (t' - md) ≤ 8 - 2 * d)
    (hmd_r3 : 2 * rr + al + 4 * (t' - md) ≤ 16 - 4 * d)
    (hK_eq : K = 2 * rr + g + B2 + 4 * d + t' - 3)
    (hK_full : K = g + 2 * r3 + r4s - r4 + 4 * d + t' - 3)
    (hs_rg : s = 3 * rr + 2 * g + B2 + 4 * d) (hs_full : s = 2 * g + 3 * r3 + r4s + 4 * d)
    (hr_rg : r = rr + g + 2 * d) (hr_sub : r = g + r3 + r4 + 2 * d)
    (hDS_rg : (rr + g) * (B2 - g + t' - 1) - 2 * d * d + d + t' * (rr + g + 4 * d + t' - 5) ≤ 0)
    (hM_comb : 2 * K * s - s * s + 2 * t' * K ≤ 2 * r * K + 2 * d + 4 * t' * (s - 2 * r + 2))
    (hDS2 : 4 * (K + d - r + 1) * (r - d) + t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d)
    (hM2 : 2 * K * s - s ^ 2 + 2 * t' * K ≤ 2 * r * K + 2 * d + 2 * t' * (4 + 2 * r3 + r4s - 2 * r4 + r4o))
    (hBM : 2 * (g + 2 * d) * (K + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * al - 4 * t' -
        (g + 2 * d) * (8 - 2 * d) + 2 * r3 * (K - t' - 2 * r3) - r3 * (r4s + r4o) +
        4 * (K + d - r + 1) * (r3 + r4 - d) +
        t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d)
    (hBM_noM3 : 2 * (g + 2 * d) * (K + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * al - 4 * t' -
        (g + 2 * d) * (8 - 2 * d) + 4 * (K + d - r + 1) * (r3 + r4 - d) +
        t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d)
    (hBM_lo : 2 * (g + 2 * d) * (K + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * al - 4 * t' -
        (g + 2 * d) * (8 - 2 * d) + 2 * r3 * (K - t' - 2 * r3) - r3 * (r4s + r4o) + 4 * (r3 + r4) +
        t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d)
    (hBM_lo0 : 2 * (g + 2 * d) * (K + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * al - 4 * t' -
        (g + 2 * d) * (8 - 2 * d) + 4 * (r3 + r4) +
        t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d) :
    False := by
  have htd : (t' = 2 ∧ (d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4)) ∨ (t' = 3 ∧ (d = 0 ∨ d = 1)) ∨ (t' = 4 ∧ d = 0) := by
    by_contra hnot
    have hbad : 5 ≤ t' ∨ (t' = 4 ∧ 1 ≤ d) ∨ (t' = 3 ∧ 2 ≤ d) := by omega
    exact z1 K r s d t' g rr B2 al md hK15 hd0 ht'2 hg1 hrr0 hB20 hB2al hmd0 hmd_leZ hmd_mul
      hmd_bal hmd_r3 hK_eq hs_rg hr_rg hDS_rg hM_comb hbad
  have hK15' : 15 ≤ g + 2 * r3 + r4s - r4 + 4 * d + t' - 3 := by omega
  have hq_c4 : K + d - r + 1 = r3 + r4s - 2 * r4 + 3 * d + t' - 2 := by omega
  have hK_m_c4 : K - t' - 2 * r3 = g + r4s - r4 + 4 * d - 3 := by omega
  have hK_d_c4 : K + d = g + 2 * r3 + r4s - r4 + 5 * d + t' - 3 := by omega
  have hrmd_c4 : r - d = g + r3 + r4 + d := by omega
  rw [hq_c4, hrmd_c4, hK_full, hr_sub] at hDS2
  rw [hK_full, hs_full, hr_sub] at hM2
  rw [hq_c4] at hBM hBM_noM3
  rw [hK_d_c4, hK_m_c4, hK_full, hr_sub, hal_eqZ] at hBM hBM_lo
  rw [hK_d_c4, hK_full, hr_sub, hal_eqZ] at hBM_noM3 hBM_lo0
  rcases htd with ⟨rfl, hd_c⟩ | htd34
  · exact z2 d g r3 r4 r4s r4o md hK15' hg1 hr30 hr40 hr4o0 hr4_oddZ hr4_lbZ hr4_zero
      hmd0 hmd_leZ hmd_mul (by omega) (by omega) hDS2 hM2 hBM hBM_noM3 hBM_lo hBM_lo0 hd_c
  · exact z3 d t' g r3 r4 r4s r4o md hK15' hg1 hr30 hr40 hr4o0 hr4_oddZ hr4_lbZ hr4_zero
      hmd0 hmd_leZ hmd_mul (by omega) (by omega) hDS2 hM2 hBM hBM_noM3 hBM_lo hBM_lo0 htd34
private lemma z5 (g r3 r4 r4s r4o u r2w r3m r3h mBs S_R2 : ℤ)
    (hK15 : 15 ≤ g + 2 * r3 + r4s - r4 - 2)
    (hg1 : 1 ≤ g) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4) (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4)
    (hr4_lb : 4 * r4 + r4o ≤ r4s) (hr4_z : r4 = 0 → r4s = 0)
    (heven : (r4s + r4o) % 2 = 0)
    (hslack : r4s - 2 * r4 - r4o ≤ 6) (hr34_ub : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) ≤ 12)
    (hu0 : 0 ≤ u) (h2u_ub : 2 * u ≤ 2 * r3m + r4s - 2 * r4 + r4o)
    (hr3_mid_0 : 0 ≤ r3m) (hr3_mid_le : r3m ≤ r3) (hr3_mid_hit : r3m ≤ r3h) (hr3_hit_le : r3h ≤ r3)
    (hr3_hit_u : r3 ≤ r3h + u) (hr3_hit_u1 : u ≤ 1 → r3h = r3)
    (hr2_w2_0 : 0 ≤ r2w) (hr2_w2_le : r2w ≤ g) (hr2_w2_u : g ≤ r2w + 2 * u)
    (hmBstar_0 : 0 ≤ mBs) (hmBstar_u : g ≤ mBs + u)
    (hBstar_ub : 1 ≤ mBs → (r4s - 2 * r4 - r4o) + 2 * mBs ≤ 8)
    (hw2_indiv1 : 1 ≤ r2w → (r4s - 2 * r4 - r4o) + 2 * (r2w - 1) + 2 * r3h ≤ 6)
    (hw2_indiv0 : (r4s - 2 * r4 - r4o) + 2 * r3h ≤ 6)
    (hw2_r3_1 : 1 ≤ r2w → 2 * r3 + 2 * (r4s - 2 * r4 - r4o) + 4 * (r2w - 1) + 2 * r3h ≤ 12)
    (hw2_r3_0 : 2 * r3 + 2 * (r4s - 2 * r4 - r4o) + 2 * r3h ≤ 12)
    (hS_R2_bs : 2 * mBs * (mBs - 1) ≤ S_R2) (hS_R2_0 : 0 ≤ S_R2)
    (hDS_full : 2 * (r3 + r4s - 2 * r4 - 1) * (g + r3 + r4) + (g + 2 * r3 + r4s - r4 - 2 - u) ≤
        (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 2))
    (hcomb_M3_ds : 2 * g * (g + 2 * r3 + r4s - r4 - 2) + g * (r4s - 2 * r4 - r4o) + S_R2 - 6 * g +
        2 * r3 * (g + r4s - r4 - 3) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4 - 1) * (r3 + r4) + 2 * (g + 2 * r3 + r4s - r4 - 2 - u) ≤
        2 * (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 2))
    (hcomb_M3_deg : 2 * g * (g + 2 * r3 + r4s - r4 - 2) + g * (r4s - 2 * r4 - r4o) + S_R2 - 6 * g +
        2 * r3 * (g + r4s - r4 - 3) - r3 * (r4s + r4o) +
        2 * r3m * (2 * (g + 2 * r3 + r4s - r4 - 2) - (2 * r3 + r4s - r4o)) +
        2 * (r3 - r3m) * (2 * (g + 2 * r3 + r4s - r4 - 2) - (2 * g + 2 * r3 + r4s - r4o)) +
        2 * r4 * (2 * (g + 2 * r3 + r4s - r4 - 2) - (2 * g + 2 * r3 + r4s - r4o)) +
        2 * (g + 2 * r3 + r4s - r4 - 2 - u) ≤
        2 * (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 2)) :
    False := by
  have hg_bs : 2 * g ≤ 2 * u + 8 - (r4s - 2 * r4 - r4o) := by
    by_cases hm : 1 ≤ mBs
    · have := hBstar_ub hm; omega
    · omega
  have hr4_ge2 : 2 ≤ r4 := by
    by_contra! hlt
    have hr4_c : r4 = 0 ∨ r4 = 1 := by omega
    rcases hr4_c with rfl | rfl
    · obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      by_cases hu1 : u ≤ 1
      · have := hr3_hit_u1 hu1; omega
      · by_cases hw1 : 1 ≤ r2w
        · have := hw2_r3_1 hw1; omega
        · omega
    · by_cases hu1 : u ≤ 1
      · have := hr3_hit_u1 hu1; omega
      · by_cases hw1 : 1 ≤ r2w
        · have := hw2_r3_1 hw1; omega
        · omega
  have hr4_c : r4 = 2 ∨ r4 = 3 := by omega
  rcases hr4_c with rfl | rfl
  ·
    have hr4o_c : r4o = 0 ∨ r4o = 1 ∨ r4o = 2 := by omega
    rcases hr4o_c with rfl | rfl | rfl
    · by_cases hu1 : u ≤ 1
      · have := hr3_hit_u1 hu1; omega
      · omega
    · by_cases hu1 : u ≤ 1
      · have := hr3_hit_u1 hu1; omega
      · omega
    · obtain rfl : r4s = 10 := by
        by_cases hu1 : u ≤ 1
        · have := hr3_hit_u1 hu1; omega
        · omega
      have hr3_c : r3 = 1 ∨ r3 = 2 := by omega
      rcases hr3_c with rfl | rfl
      · obtain rfl : r3m = 1 := by omega
        obtain rfl : u = 5 := by omega
        obtain rfl : g = 7 := by omega
        have hm2 : 2 ≤ mBs := by omega
        have hS4 : 4 ≤ S_R2 := by nlinarith only [hS_R2_bs, hm2]
        linarith only [hcomb_M3_ds, hS4]
      · obtain rfl : r3m = 0 := by omega
        have hu_c : u = 3 ∨ u = 4 := by omega
        rcases hu_c with rfl | rfl
        · obtain rfl : g = 5 := by omega
          linarith only [hDS_full]
        · have hg_c : g = 5 ∨ g = 6 := by omega
          rcases hg_c with rfl | rfl
          · linarith only [hDS_full]
          · have hm2 : 2 ≤ mBs := by omega
            have hS4 : 4 ≤ S_R2 := by nlinarith only [hS_R2_bs, hm2]
            linarith only [hcomb_M3_ds, hS4]
  ·
    obtain rfl : r3 = 0 := by omega
    obtain rfl : r3m = 0 := by omega
    have hr4o_c : r4o = 2 ∨ r4o = 3 := by omega
    rcases hr4o_c with rfl | rfl
    · obtain rfl : r4s = 14 := by omega
      obtain rfl : u = 5 := by omega
      obtain rfl : g = 6 := by omega
      linarith only [hDS_full]
    · obtain rfl : r4s = 15 := by omega
      have hu_c : u = 4 ∨ u = 5 ∨ u = 6 := by omega
      rcases hu_c with rfl | rfl | rfl
      · obtain rfl : g = 5 := by omega
        linarith only [hDS_full]
      · have hg_c : g = 5 ∨ g = 6 := by omega
        rcases hg_c with rfl | rfl <;> linarith only [hDS_full]
      · have hg_c : g = 5 ∨ g = 6 ∨ g = 7 := by omega
        rcases hg_c with rfl | rfl | rfl <;> linarith only [hDS_full]
private lemma z6 (g r3 r4 r4s r4o u r3m mBs S_R2 : ℤ)
    (hK15 : 15 ≤ g + 2 * r3 + r4s - r4 + 2)
    (hg1 : 1 ≤ g) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4) (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4)
    (hr4_lb : 4 * r4 + r4o ≤ r4s) (hr4_z : r4 = 0 → r4s = 0)
    (heven : (r4s + r4o) % 2 = 0)
    (hslack : r4s - 2 * r4 - r4o ≤ 4) (hr34_ub : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) ≤ 8)
    (h2u : 2 * u ≤ 2 + 2 * r3m + r4s - 2 * r4 + r4o)
    (hr3_mid_0 : 0 ≤ r3m) (hr3_mid_le : r3m ≤ r3) (hmBstar_0 : 0 ≤ mBs) (hmBstar_u : g ≤ mBs + u)
    (hBstar_ub : 1 ≤ mBs → (r4s - 2 * r4 - r4o) + 2 * mBs ≤ 6)
    (hS_bs : 2 * mBs * (mBs - 1) ≤ S_R2) (hS0 : 0 ≤ S_R2)
    (hM3_ds : 2 * (g + 2) * (g + 2 * r3 + r4s - r4 + 3) + (g + 2) * (r4s - 2 * r4 - r4o) + S_R2 - 4 * (g + 2) +
        2 * r3 * (g + r4s - r4 + 1) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4 + 2) * (r3 + r4 - 1) + 2 * (g + 2 * r3 + r4s - r4 + 3 - u) ≤
        2 * (g + 2 + r3 + r4) * (g + 2 * r3 + r4s - r4 + 2) + 2)
    (hM3_deg : 2 * (g + 2) * (g + 2 * r3 + r4s - r4 + 3) + (g + 2) * (r4s - 2 * r4 - r4o) + S_R2 - 4 * (g + 2) +
        2 * r3 * (g + r4s - r4 + 1) - r3 * (r4s + r4o) +
        2 * r3m * (2 * (g + 2 * r3 + r4s - r4 + 2) - (4 + 2 * r3 + r4s - r4o)) +
        2 * (r3 - r3m) * (2 * (g + 2 * r3 + r4s - r4 + 2) - (2 * g + 4 + 2 * r3 + r4s - r4o)) +
        2 * r4 * (2 * (g + 2 * r3 + r4s - r4 + 2) - (2 * g + 4 + 2 * r3 + r4s - r4o)) +
        2 * (g + 2 * r3 + r4s - r4 + 3 - u) ≤
        2 * (g + 2 + r3 + r4) * (g + 2 * r3 + r4s - r4 + 2) + 2) :
    False := by
  have hg_bs : 2 * g ≤ 2 * u + 6 - (r4s - 2 * r4 - r4o) := by
    by_cases hm : 1 ≤ mBs
    · have := hBstar_ub hm; omega
    · omega
  have hr4_c : r4 = 0 ∨ r4 = 1 ∨ r4 = 2 := by omega
  rcases hr4_c with rfl | rfl | rfl
  · obtain rfl : r4s = 0 := hr4_z rfl
    obtain rfl : r4o = 0 := by omega
    have hr3_c : r3 = 3 ∨ r3 = 4 := by omega
    rcases hr3_c with rfl | rfl
    · obtain rfl : r3m = 3 := by omega
      obtain rfl : u = 4 := by omega
      obtain rfl : g = 7 := by omega
      have hm3 : 3 ≤ mBs := by omega
      nlinarith only [hM3_ds, hS_bs, hm3]
    · have hrm_c : r3m = 1 ∨ r3m = 2 ∨ r3m = 3 ∨ r3m = 4 := by omega
      rcases hrm_c with rfl | rfl | rfl | rfl <;>
        nlinarith only [hM3_ds, hM3_deg, hS_bs, hS0, hmBstar_u, hmBstar_0, hK15, hg_bs, h2u]
  · have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
    rcases hr4o_c with rfl | rfl
    · have hr4s_c : r4s = 4 ∨ r4s = 6 := by omega
      rcases hr4s_c with rfl | rfl
      · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
        rcases hr3_c with rfl | rfl | rfl
        · omega
        · omega
        · nlinarith only [hM3_ds, hM3_deg, hS_bs, hS0, hmBstar_u, hmBstar_0, hK15, hg_bs, h2u, hr3_mid_0, hr3_mid_le]
      · have hr3_c : r3 = 0 ∨ r3 = 1 := by omega
        rcases hr3_c with rfl | rfl <;> omega
    · have hr4s_c : r4s = 5 ∨ r4s = 7 := by omega
      rcases hr4s_c with rfl | rfl
      · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
        rcases hr3_c with rfl | rfl | rfl
        · omega
        · omega
        · nlinarith only [hM3_ds, hM3_deg, hS_bs, hS0, hmBstar_u, hmBstar_0, hK15, hg_bs, h2u, hr3_mid_0, hr3_mid_le]
      · have hr3_c : r3 = 0 ∨ r3 = 1 := by omega
        rcases hr3_c with rfl | rfl
        · omega
        · nlinarith only [hM3_ds, hM3_deg, hS_bs, hS0, hmBstar_u, hmBstar_0, hK15, hg_bs, h2u, hr3_mid_0, hr3_mid_le]
  · obtain rfl : r3 = 0 := by omega
    obtain rfl : r4o = 2 := by omega
    obtain rfl : r4s = 10 := by omega
    have hu5 : u ≤ 5 := by omega
    have hg_c : g = 5 ∨ g = 6 := by omega
    rcases hg_c with rfl | rfl <;> linarith only [hM3_ds, hu5, hS0]
private lemma z7
    (K r r2 r3 r4 r4s r4o al u r3m mBs eXS eXW eWS eXS2 eMd eEn R3L S_R2 eMn : ℤ)
    (hK15 : 15 ≤ K) (hr2_gt : 2 < r2) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4) (hr4o0 : 0 ≤ r4o)
    (hr4_oddZ : r4o ≤ r4) (hr4_lbZ : 4 * r4 + r4o ≤ r4s) (hr4_zero : r4 = 0 → r4s = 0)
    (hevenZ : (r4s + r4o) % 2 = 0) (hal_eqZ : al = r4s - 2 * r4 - r4o)
    (hr_splitZ : r = r2 + r3 + r4) (hK_eq : K = (r2 - 2) + 2 * r3 + r4s - r4 + 2)
    (hslackZ : al ≤ 4) (hr34Z : 2 * (r3 + r4) + al ≤ 8)
    (heX_ubZ : eXS + eXW ≤ r * K + 1) (heXS_sZ : eXS2 + eMd + eEn ≤ eXS)
    (hnonR2_dsZ : 2 * (K + 1 - r + 1) * (r3 + r4 - 1) ≤ eEn)
    (hW : K ≤ eXW + eWS) (heu : eXW + u = K + 1)
    (heWS_midZ : 2 * eWS ≤ 2 * r3m + r4s - 2 * r4 + r4o)
    (hr3m0 : 0 ≤ r3m) (hr3m_le : r3m ≤ r3) (hmB0 : 0 ≤ mBs) (hmBu : r2 - 2 ≤ mBs + u)
    (hBstar_ub : 1 ≤ mBs → al + 2 * mBs ≤ 6)
    (hS_bs : 2 * mBs * (mBs - 1) ≤ S_R2) (hS0 : 0 ≤ S_R2) (hEm0 : 0 ≤ eMn)
    (heXS2_Z : 2 * r2 * (K + 1) + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + 4 * r2)
    (hM3Z : 2 * r3 * (K - 1 - 2 * r3) - r3 * (r4s + r4o) ≤ 2 * eMd + R3L)
    (hends_degZ : 2 * r3m * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o - 2 * (r2 - 2))) +
        2 * (r3 - r3m) * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o)) +
        2 * r4 * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o)) + 4 * eMn ≤ 2 * eEn) :
    False := by
  set g : ℤ := r2 - 2
  have hg1 : 1 ≤ g := by omega
  have hr2_sub : r2 = g + 2 := by omega
  have hr_sub : r = g + 2 + r3 + r4 := by omega
  have h2u : 2 * u ≤ 2 + 2 * r3m + r4s - 2 * r4 + r4o := by omega
  have hM3_ds_c : 2 * (g + 2) * (g + 2 * r3 + r4s - r4 + 3) +
      (g + 2) * (r4s - 2 * r4 - r4o) + S_R2 - 4 * (g + 2) +
      2 * r3 * (g + r4s - r4 + 1) - r3 * (r4s + r4o) +
      4 * (r3 + r4s - 2 * r4 + 2) * (r3 + r4 - 1) +
      2 * (g + 2 * r3 + r4s - r4 + 3 - u) ≤
      2 * (g + 2 + r3 + r4) * (g + 2 * r3 + r4s - r4 + 2) + 2 := by
    have hc : 2 * r2 * (K + 1) + r2 * al + S_R2 - 4 * r2 +
        2 * r3 * (K - 1 - 2 * r3) - r3 * (r4s + r4o) +
        4 * (K + 1 - r + 1) * (r3 + r4 - 1) + 2 * (K + 1 - u) ≤ 2 * r * K + 2 := by
      linarith only [heXS2_Z, hM3Z, hnonR2_dsZ, heXS_sZ, heX_ubZ, heu]
    have hq_c : K + 1 - r + 1 = r3 + r4s - 2 * r4 + 2 := by omega
    have hKm_c : K - 1 - 2 * r3 = g + r4s - r4 + 1 := by omega
    have hKd_c : K + 1 = g + 2 * r3 + r4s - r4 + 3 := by omega
    rw [hq_c, hKd_c, hKm_c, hK_eq, hr2_sub, hr_sub, hal_eqZ] at hc; exact hc
  have hM3_deg_c : 2 * (g + 2) * (g + 2 * r3 + r4s - r4 + 3) +
      (g + 2) * (r4s - 2 * r4 - r4o) + S_R2 - 4 * (g + 2) +
      2 * r3 * (g + r4s - r4 + 1) - r3 * (r4s + r4o) +
      2 * r3m * (2 * (g + 2 * r3 + r4s - r4 + 2) - (4 + 2 * r3 + r4s - r4o)) +
      2 * (r3 - r3m) * (2 * (g + 2 * r3 + r4s - r4 + 2) - (2 * g + 4 + 2 * r3 + r4s - r4o)) +
      2 * r4 * (2 * (g + 2 * r3 + r4s - r4 + 2) - (2 * g + 4 + 2 * r3 + r4s - r4o)) +
      2 * (g + 2 * r3 + r4s - r4 + 3 - u) ≤
      2 * (g + 2 + r3 + r4) * (g + 2 * r3 + r4s - r4 + 2) + 2 := by
    have hc : 2 * r2 * (K + 1) + r2 * al + S_R2 - 4 * r2 +
        2 * r3 * (K - 1 - 2 * r3) - r3 * (r4s + r4o) +
        2 * r3m * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o - 2 * g)) +
        2 * (r3 - r3m) * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o)) +
        2 * r4 * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o)) +
        2 * (K + 1 - u) ≤ 2 * r * K + 2 := by
      linarith only [heXS2_Z, hM3Z, hends_degZ, hEm0, heXS_sZ, heX_ubZ, heu]
    have hKm_c : K - 1 - 2 * r3 = g + r4s - r4 + 1 := by omega
    have hKd_c : K + 1 = g + 2 * r3 + r4s - r4 + 3 := by omega
    rw [hKd_c, hKm_c, hK_eq, hr2_sub, hr_sub, hal_eqZ] at hc
    linarith only [hc]
  exact z6 g r3 r4 r4s r4o u r3m mBs S_R2
    (by omega) hg1 hr30 hr40 hr4o0 hr4_oddZ hr4_lbZ hr4_zero hevenZ
    (by omega) (by omega) h2u hr3m0 hr3m_le hmB0 hmBu
    (fun h => by linarith only [hBstar_ub h, hal_eqZ]) hS_bs hS0 hM3_ds_c hM3_deg_c
private lemma z8 (s1 s2 c0 S : ℤ)
    (_hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) (hc0 : 0 ≤ c0) (hc0le : c0 ≤ s1)
    (hS : (s1 - c0) * (s1 - c0 - 2) + 4 * c0 * s2 - 2 * min c0 s2 * (min c0 s2 + 1) ≤ S) :
    (2 * s1 ≤ 3 * s2 → s1 * (s1 - 2) ≤ S) ∧
    (3 * s2 ≤ 2 * s1 → s1 ≤ 3 * s2 + 1 → (s1 - s2) * (s1 - s2 - 2) + 2 * s2 * (s2 - 1) ≤ S) ∧
    (3 * s2 + 1 ≤ s1 → 2 * s2 * (2 * s1 - 3 * s2 - 3) - 1 ≤ S) := by
  refine ⟨fun hle => ?_, fun h1 h2 => ?_, fun h3 => ?_⟩
  · by_cases hcs : c0 ≤ s2
    · rw [min_eq_left hcs] at hS
      by_cases h12 : s1 ≤ s2
      · nlinarith only [hS, hc0, hc0le, h12]
      · nlinarith only [hS, hc0, hcs, hle]
    · rw [min_eq_right (le_of_not_ge hcs)] at hS
      nlinarith only [hS, hs2, hcs, hc0le, hle]
  · by_cases hcs : c0 ≤ s2
    · rw [min_eq_left hcs] at hS
      nlinarith only [hS, hc0, hcs, h1]
    · rw [min_eq_right (le_of_not_ge hcs)] at hS
      nlinarith only [hS, hcs, h2]
  · by_cases hcs : c0 ≤ s2
    · rw [min_eq_left hcs] at hS
      nlinarith only [hS, hc0, hcs, h3, hs2, sq_nonneg (s1 - 3 * s2 - 1)]
    · rw [min_eq_right (le_of_not_ge hcs)] at hS
      nlinarith only [hS, sq_nonneg (c0 - (s1 - 2 * s2 - 1))]
private lemma z9 (K r2 r3 r4 r4s r4o eXW eWS2 e21 e22 md mBs S_R2 : ℤ)
    (hK15 : 15 ≤ K) (hr21 : 1 ≤ r2) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4)
    (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4) (hr4_lb : 4 * r4 + r4o ≤ r4s)
    (hr4_z : r4 = 0 → r4s = 0) (heven : (r4s + r4o) % 2 = 0)
    (hK_eq : K = r2 + 2 * r3 + r4s - r4 - 1)
    (_heXW0 : 0 ≤ eXW) (heXW_ub : eXW ≤ 2 * K)
    (heXW_lb : 2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o) ≤ eXW)
    (he21_2 : e21 ≤ 2) (he22_2 : e22 ≤ 2) (heWS2_eq : eWS2 = e21 + e22)
    (_heWS20 : 0 ≤ eWS2) (heWS2_4 : eWS2 ≤ 4)
    (hmd0 : 0 ≤ md) (hmd2 : md ≤ 2) (_hmd_mul : r2 * md ≤ eWS2)
    (hmd_bal : (r4s - 2 * r4 - r4o) + 2 * (2 - md) ≤ 8)
    (hmd_r3 : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) + 4 * (2 - md) ≤ 16)
    (_hmBs0 : 0 ≤ mBs) (hmBs_lb : r2 ≤ mBs + (2 * K - eXW))
    (hBs_grt : 1 ≤ mBs → 2 * mBs * (4 + (r4s - 2 * r4 - r4o) + (r3 + r3 % 2)) + 2 * mBs * mBs ≤
        8 + 2 * mBs * 10)
    (hS0 : 0 ≤ S_R2)
    (hS_H1 : e21 = 2 → 4 ≤ S_R2) (hS_H2 : e22 = 2 → 4 ≤ S_R2)
    (hsloss : 2 * S_R2 + r2 * (2 * r3 + 2 * (r4s - 2 * r4 - r4o) + 8) ≤ 16 * r2 + 4 * eWS2)
    (hDS : 2 * (r3 + r4s - 2 * r4) * (r2 + r3 + r4) + eXW ≤ (r2 + r3 + r4) * K)
    (hBM : 2 * r2 * K + 4 * r2 + r2 * (r4s - 2 * r4 - r4o) + S_R2 - 2 * eWS2 - 8 * r2 +
        2 * r3 * (K - 2 - 2 * r3) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4) * (r3 + r4) + 2 * eXW ≤ 2 * (r2 + r3 + r4) * K)
    (hBM0 : 2 * r2 * K + 4 * r2 + r2 * (r4s - 2 * r4 - r4o) + S_R2 - 2 * eWS2 - 8 * r2 +
        4 * (r3 + r4s - 2 * r4) * (r3 + r4) + 2 * eXW ≤ 2 * (r2 + r3 + r4) * K) :
    (r4 = 1 ∧ ((r4s = 4 ∧ r4o = 0) ∨ (r4s = 5 ∧ r4o = 1)) ∧ r3 ≤ 2 ∧ K ≤ 23) ∨
    (r4 = 0 ∧ r4s = 0 ∧ r4o = 0 ∧ (r3 = 2 ∨ r3 = 3 ∨ r3 = 4) ∧ K ≤ 27) := by
  subst hK_eq
  have hS_cap : 2 * S_R2 + r2 * (2 * r3 + 2 * (r4s - 2 * r4 - r4o) - 8) ≤ 4 * eWS2 := by linarith only [hsloss]
  have hr4_le1 : r4 ≤ 1 := by
    by_contra! hgt
    have hr4_c : r4 = 2 ∨ r4 = 3 ∨ r4 = 4 := by omega
    rcases hr4_c with rfl | rfl | rfl
    · have hr4o_c : r4o = 0 ∨ r4o = 1 ∨ r4o = 2 := by omega
      rcases hr4o_c with rfl | rfl | rfl
      · have hr4s_c : r4s = 8 ∨ r4s = 10 ∨ r4s = 12 := by omega
        rcases hr4s_c with rfl | rfl | rfl
        · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 ∨ r3 = 5 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl | rfl | rfl
          · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
            nlinarith only [hDS, hBM0, hK15, heXW_lb, heXW_ub, heWS2_4, hS0, hmBs_le, hmBs_lb]
          · have hr2_ub : r2 ≤ 8 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 1 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
          nlinarith only [hDS, hBM0, hK15, hr2_ub, hr30, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
          nlinarith only [hDS, hBM0, hK15, hr2_ub, hr30, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
      · have hr4s_c : r4s = 9 ∨ r4s = 11 ∨ r4s = 13 := by omega
        rcases hr4s_c with rfl | rfl | rfl
        · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 ∨ r3 = 5 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl | rfl | rfl
          · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
            nlinarith only [hDS, hBM0, hK15, heXW_lb, heXW_ub, heWS2_4, hS0, hmBs_le, hmBs_lb]
          · have hr2_ub : r2 ≤ 8 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 1 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
          nlinarith only [hDS, hBM0, hK15, hr2_ub, hr30, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
          nlinarith only [hDS, hBM0, hK15, hr2_ub, hr30, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
      · have hr4s_c : r4s = 10 ∨ r4s = 12 ∨ r4s = 14 := by omega
        rcases hr4s_c with rfl | rfl | rfl
        · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 ∨ r3 = 5 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl | rfl | rfl
          · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
            nlinarith only [hDS, hBM0, hK15, heXW_lb, heXW_ub, heWS2_4, hS0, hmBs_le, hmBs_lb]
          · have hr2_ub : r2 ≤ 8 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 1 := by nlinarith only [hS_cap, heWS2_4, hS0]
            nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
          nlinarith only [hDS, hBM0, hK15, hr2_ub, hr30, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
          nlinarith only [hDS, hBM0, hK15, hr2_ub, hr30, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
    · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30, hr4_lb, hr4ole]
      nlinarith only [hDS, hBM0, hK15, hr21, hr2_ub, hr30, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
    · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30, hr4_lb, hr4ole]
      nlinarith only [hDS, hBM0, hK15, hr21, hr2_ub, hr30, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
  have hr4_c : r4 = 0 ∨ r4 = 1 := by omega
  rcases hr4_c with rfl | rfl
  · right
    obtain rfl : r4s = 0 := hr4_z rfl
    obtain rfl : r4o = 0 := by omega
    have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 ∨ r3 = 5 ∨ r3 = 6 ∨ r3 = 7 ∨ r3 = 8 := by omega
    rcases hr3_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hmBs_le : mBs ≤ 6 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
      omega
    · have hmBs_le : mBs ≤ 4 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
      omega
    · have hmBs_le : mBs ≤ 4 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
      exact ⟨rfl, rfl, rfl, Or.inl rfl, by omega⟩
    · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inl rfl), by omega⟩
    · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
      exact ⟨rfl, rfl, rfl, Or.inr (Or.inr rfl), by omega⟩
    · by_cases he3 : 3 ≤ eWS2
      · have hS4 : 4 ≤ S_R2 := by
          by_cases h1 : e21 = 2
          · exact hS_H1 h1
          · exact hS_H2 (by omega)
        omega
      · omega
    · have he4 : eWS2 = 4 := by omega
      have hS4 : 4 ≤ S_R2 := hS_H1 (by omega)
      omega
    · have he3 : 3 ≤ eWS2 := by omega
      have hS4 : 4 ≤ S_R2 := by
        by_cases h1 : e21 = 2
        · exact hS_H1 h1
        · exact hS_H2 (by omega)
      omega
    · have hr2_ub : r2 ≤ 2 := by omega
      nlinarith only [hDS, hBM, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
  · left
    have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
    rcases hr4o_c with rfl | rfl
    · have hr4s_c : r4s = 4 ∨ r4s = 6 ∨ r4s = 8 ∨ r4s = 10 := by omega
      rcases hr4s_c with rfl | rfl | rfl | rfl
      · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 ∨ r3 = 5 ∨ r3 = 6 := by omega
        rcases hr3_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hmBs_le : mBs ≤ 4 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
        · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
        · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
          exact ⟨rfl, Or.inl ⟨rfl, rfl⟩, by omega, by omega⟩
        · by_cases he3 : 3 ≤ eWS2
          · have hS4 : 4 ≤ S_R2 := by
              by_cases h1 : e21 = 2
              · exact hS_H1 h1
              · exact hS_H2 (by omega)
            omega
          · omega
        · omega
        · omega
        · have hr2_ub : r2 ≤ 2 := by omega
          nlinarith only [hDS, hBM, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
      · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 ∨ r3 = 5 := by omega
        rcases hr3_c with rfl | rfl | rfl | rfl | rfl | rfl
        · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
          nlinarith only [hDS, hBM0, hK15, heXW_lb, heXW_ub, heWS2_4, hS0, hmBs_le, hmBs_lb]
        · have hr2_ub : r2 ≤ 8 := by nlinarith only [hS_cap, heWS2_4, hS0]
          nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0]
          omega
        · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
          omega
        · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
          omega
        · have hr2_ub : r2 ≤ 1 := by nlinarith only [hS_cap, heWS2_4, hS0]
          omega
      · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
        have hr3_c : r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 := by omega
        rcases hr3_c with rfl | rfl | rfl | rfl <;>
          nlinarith only [hDS, hBM0, hK15, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
      · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
        have hr3_c : r3 = 2 ∨ r3 = 3 := by omega
        rcases hr3_c with rfl | rfl <;>
          nlinarith only [hDS, hBM0, hK15, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
    · have hr4s_c : r4s = 5 ∨ r4s = 7 ∨ r4s = 9 ∨ r4s = 11 := by omega
      rcases hr4s_c with rfl | rfl | rfl | rfl
      · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 ∨ r3 = 5 ∨ r3 = 6 := by omega
        rcases hr3_c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have hmBs_le : mBs ≤ 4 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
          exact ⟨rfl, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
        · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
          exact ⟨rfl, Or.inr ⟨rfl, rfl⟩, by omega, by omega⟩
        · nlinarith only [hBM, hK15, heXW_lb, heWS2_4, hS0]
        · by_cases he3 : 3 ≤ eWS2
          · have hS4 : 4 ≤ S_R2 := by
              by_cases h1 : e21 = 2
              · exact hS_H1 h1
              · exact hS_H2 (by omega)
            omega
          · omega
        · have he4 : eWS2 = 4 := by omega
          have hS4 : 4 ≤ S_R2 := hS_H1 (by omega)
          omega
        · have he3 : 3 ≤ eWS2 := by omega
          have hS4 : 4 ≤ S_R2 := by
            by_cases h1 : e21 = 2
            · exact hS_H1 h1
            · exact hS_H2 (by omega)
          omega
        · have hr2_ub : r2 ≤ 2 := by omega
          nlinarith only [hDS, hBM, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
      · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 ∨ r3 = 5 := by omega
        rcases hr3_c with rfl | rfl | rfl | rfl | rfl | rfl
        · have hmBs_le : mBs ≤ 3 := by by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
          nlinarith only [hDS, hBM0, hK15, heXW_lb, heXW_ub, heWS2_4, hS0, hmBs_le, hmBs_lb]
        · have hr2_ub : r2 ≤ 8 := by nlinarith only [hS_cap, heWS2_4, hS0]
          nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0]
          nlinarith only [hDS, hBM, hBM0, hK15, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
          omega
        · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0]
          omega
        · have hr2_ub : r2 ≤ 1 := by nlinarith only [hS_cap, heWS2_4, hS0]
          omega
      · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
        have hr3_c : r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 := by omega
        rcases hr3_c with rfl | rfl | rfl | rfl <;>
          nlinarith only [hDS, hBM0, hK15, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
      · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hS0, hr30]
        have hr3_c : r3 = 2 ∨ r3 = 3 := by omega
        rcases hr3_c with rfl | rfl <;>
          nlinarith only [hDS, hBM0, hK15, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
private lemma z10
    (K r2 r3 r4s r4o eXW eWS2 e21 e22 ov u1 u2 m13 m23 s1 s2 r31 r32 c1 c2 R3L S_R2 : ℤ)
    (hK15 : 15 ≤ K) (hK23 : K ≤ 23) (_hr21 : 1 ≤ r2) (hr30 : 0 ≤ r3) (hr32 : r3 ≤ 2)
    (hr4_case : (r4s = 4 ∧ r4o = 0) ∨ (r4s = 5 ∧ r4o = 1))
    (hK_eq : K = r2 + 2 * r3 + r4s - 2)
    (heXW_ub : eXW ≤ 2 * K) (hu12 : u1 + u2 = 2 * K - eXW) (hu10 : 0 ≤ u1) (hu12le : u1 ≤ u2)
    (hu2_cap : 2 * u2 ≤ 4 + 2 * r3 + r4s - 2 + r4o)
    (he21_0 : 0 ≤ e21) (he21_2 : e21 ≤ 2) (he22_0 : 0 ≤ e22) (he22_2 : e22 ≤ 2)
    (heWS2_eq : eWS2 = e21 + e22)
    (_hov0 : 0 ≤ ov) (_hov1 : ov ≤ e21) (_hov2 : ov ≤ e22)
    (hm1_0 : 0 ≤ m13) (hm1_le : m13 ≤ r3) (hm1_lb : 2 * u1 ≤ 4 + 2 * m13 + r4s - 2 + r4o)
    (_hm2_0 : 0 ≤ m23) (hm2_le : m23 ≤ r3) (hm2_lb : 2 * u2 ≤ 4 + 2 * m23 + r4s - 2 + r4o)
    (hs10 : 0 ≤ s1) (hs1_le : s1 ≤ r2) (hs20 : 0 ≤ s2) (_hs2_le : s2 ≤ r2)
    (hr3s1_0 : 0 ≤ r31) (hr3s1_le : r31 ≤ r3) (hr3s2_0 : 0 ≤ r32) (hr3s2_le : r32 ≤ r3)
    (hs1_tot : r2 + r3 ≤ s1 + r31 + 2 * u1) (hs2_tot : r2 + r3 ≤ s2 + r32 + 2 * u2)
    (hs1_lb1 : r2 ≤ s1 + 2 * u1) (hs2_lb1 : r2 ≤ s2 + 2 * u2)
    (hs1_lb2 : 2 * r2 ≤ 2 * s1 + 2 * u1 + 2 * r3 + r4s - 2 + r4o + 2 * e21)
    (hs2_lb2 : 2 * r2 ≤ 2 * s2 + 2 * u2 + 2 * r3 + r4s - 2 + r4o + 2 * e22)
    (_hs1_indiv : e22 - ov < s1 → min (2 * (r2 - 1)) (2 * m23) + 6 ≤ 8)
    (_hs2_indiv : e21 - ov < s2 → min (2 * (r2 - 1)) (2 * m13) + 6 ≤ 8)
    (hR3L0 : 0 ≤ R3L) (hS0 : 0 ≤ S_R2)
    (hsloss : R3L + 2 * S_R2 + r2 * (2 * r3 + 12) ≤ 16 * r2 + 4 * eWS2)
    (_hH1_only : ov < e21 → 4 + 2 * max m13 m23 + (if e21 = 2 then 2 else 0) ≤ 8)
    (_hH2_only : ov < e22 → 4 + 2 * max m13 m23 + (if e22 = 2 then 2 else 0) ≤ 8)
    (_hH_ov : 1 ≤ ov → 2 + 2 * max m13 m23 + (if e21 = 2 ∨ e22 = 2 then 2 else 0) ≤ 8)
    (_hR3L_H : (e21 + e22 - ov) * (2 * max m13 m23) ≤ R3L)
    (_hR3L_rep1 : 2 ≤ r2 → r31 * (2 * (r2 - max 1 u2)) ≤ R3L)
    (_hR3L_rep2 : 2 ≤ r2 → r32 * (2 * (r2 - max 1 u1)) ≤ R3L)
    (hS_H1 : e21 = 2 → 4 ≤ S_R2) (_hS_H2 : e22 = 2 → 4 ≤ S_R2)
    (_hS_H12 : e21 = 2 → e22 = 2 → ov < 2 → 8 ≤ S_R2)
    (hc1_0 : 0 ≤ c1) (hc1_le : c1 ≤ s1) (hc2_0 : 0 ≤ c2) (hc2_le : c2 ≤ s2)
    (hS_s1 : (s1 - c1) * (s1 - c1 - 2) + 4 * c1 * s2 - 2 * min c1 s2 * (min c1 s2 + 1) +
        (if e21 = 2 then 4 else 0) ≤ S_R2)
    (hS_s2 : (s2 - c2) * (s2 - c2 - 2) + 4 * c2 * s1 - 2 * min c2 s1 * (min c2 s1 + 1) +
        (if e22 = 2 then 4 else 0) ≤ S_R2)
    (hBM : 2 * r2 * K + 6 * r2 + S_R2 - 2 * eWS2 - 8 * r2 +
        2 * r3 * (K - 2 - 2 * r3) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2) * (r3 + 1) + 2 * eXW ≤ 2 * (r2 + r3 + 1) * K)
    (hBM_R3L : 2 * r2 * K + 6 * r2 + S_R2 + R3L - 2 * eWS2 - 8 * r2 +
        4 * (r3 + r4s - 2) * (r3 + 1) + 2 * eXW ≤ 2 * (r2 + r3 + 1) * K) :
    False := by
  subst hK_eq
  have heXW_eq : eXW = 2 * (r2 + 2 * r3 + r4s - 2) - u1 - u2 := by omega
  subst heXW_eq
  obtain ⟨h1a, h1b, h1c⟩ := z8 s1 s2 c1 (S_R2 - (if e21 = 2 then 4 else 0)) hs10 hs20 hc1_0 hc1_le (by linarith only [hS_s1])
  obtain ⟨h2a, h2b, h2c⟩ := z8 s2 s1 c2 (S_R2 - (if e22 = 2 then 4 else 0)) hs20 hs10 hc2_0 hc2_le (by linarith only [hS_s2])
  have hS_min : min s1 s2 * (min s1 s2 - 2) ≤ S_R2 := by
    have h4a : (0 : ℤ) ≤ (if e21 = 2 then 4 else 0) := by split_ifs <;> omega
    have h4b : (0 : ℤ) ≤ (if e22 = 2 then 4 else 0) := by split_ifs <;> omega
    by_cases h12 : s1 ≤ s2
    · rw [min_eq_left h12]; linarith only [h1a (by omega), h4a]
    · rw [min_eq_right (le_of_not_ge h12)]; linarith only [h2a (by omega), h4b]
  rcases hr4_case with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
    rcases hr3_c with rfl | rfl | rfl
    · ring_nf at hBM hBM_R3L
      have h7 : 7 ≤ min s1 s2 := by omega
      have hS35 : 35 ≤ S_R2 := by nlinarith only [hS_min, h7]
      omega
    · ring_nf at hBM hBM_R3L
      have hS_ub : S_R2 ≤ 4 := by omega
      have hs_lo : 3 ≤ min s1 s2 := by omega
      have hS3 : 3 ≤ S_R2 := by nlinarith only [hS_min, hs_lo]
      have he4 : eWS2 = 4 := by omega
      have he1_2 : e21 = 2 := by omega
      have he2_2 : e22 = 2 := by omega
      have hS7 : 7 ≤ S_R2 := by
        have hs1_3 : 3 ≤ s1 := by omega
        have hs2_3 : 3 ≤ s2 := by omega
        by_cases h12 : s1 ≤ s2
        · have := h1a (by omega); rw [he1_2] at this; simp only [ite_true] at this
          nlinarith only [this, hs1_3]
        · have := h2a (by omega); rw [he2_2] at this; simp only [ite_true] at this
          nlinarith only [this, hs2_3]
      omega
    · ring_nf at hBM hBM_R3L
      have he4 : eWS2 = 4 := by omega
      have hS4 : 4 ≤ S_R2 := hS_H1 (by omega)
      omega
  · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
    rcases hr3_c with rfl | rfl | rfl
    · ring_nf at hBM hBM_R3L
      have hS_ub : S_R2 ≤ 6 := by omega
      have h4 : 4 ≤ min s1 s2 := by omega
      have hS8 : 8 ≤ S_R2 := by nlinarith only [hS_min, h4]
      omega
    · ring_nf at hBM hBM_R3L
      have he4 : eWS2 = 4 := by omega
      have hS4 : 4 ≤ S_R2 := hS_H1 (by omega)
      omega
    · ring_nf at hBM hBM_R3L; omega
private lemma z11
    (K r2 r3 eXW eWS2 e21 e22 ov u1 u2 m13 m23 w31 w32 s1 s2 r31 r32 c1 c2 R3L S_R2 : ℤ)
    (hK15 : 15 ≤ K) (hK27 : K ≤ 27) (_hr21 : 1 ≤ r2) (hr3_c : r3 = 2 ∨ r3 = 3 ∨ r3 = 4)
    (hK_eq : K = r2 + 2 * r3 - 1)
    (heXW_ub : eXW ≤ 2 * K) (hu12 : u1 + u2 = 2 * K - eXW) (hu10 : 0 ≤ u1) (hu12le : u1 ≤ u2)
    (hu2_cap : u2 ≤ 2 + r3)
    (he21_0 : 0 ≤ e21) (he21_2 : e21 ≤ 2) (he22_0 : 0 ≤ e22) (he22_2 : e22 ≤ 2)
    (heWS2_eq : eWS2 = e21 + e22)
    (hov0 : 0 ≤ ov) (hov1 : ov ≤ e21) (hov2 : ov ≤ e22)
    (hm1_0 : 0 ≤ m13) (hm1_le : m13 ≤ r3) (hm1_lb : u1 ≤ 2 + m13)
    (hm2_0 : 0 ≤ m23) (hm2_le : m23 ≤ r3) (hm2_lb : u2 ≤ 2 + m23)
    (he21_r40 : m13 = r3 → u1 ≤ r3 + e21) (he22_r40 : m23 = r3 → u2 ≤ r3 + e22)
    (heR3_1a : w31 ≤ r3 + (2 - e21)) (heR3_1b : w31 ≤ 3 * r3 - 2 * m13)
    (heR3_2a : w32 ≤ r3 + (2 - e22)) (heR3_2b : w32 ≤ 3 * r3 - 2 * m23)
    (hs10 : 0 ≤ s1) (hs1_le : s1 ≤ r2) (hs20 : 0 ≤ s2) (hs2_le : s2 ≤ r2)
    (hr3s1_0 : 0 ≤ r31) (hr3s1_le : r31 ≤ r3) (hr3s2_0 : 0 ≤ r32) (hr3s2_le : r32 ≤ r3)
    (hs1_tot : r2 + r3 ≤ s1 + r31 + 2 * u1) (hs2_tot : r2 + r3 ≤ s2 + r32 + 2 * u2)
    (hs1_lb1 : r2 ≤ s1 + 2 * u1) (hs2_lb1 : r2 ≤ s2 + 2 * u2)
    (hs1_lb2 : r2 ≤ s1 + u1 + r3 + e21) (hs2_lb2 : r2 ≤ s2 + u2 + r3 + e22)
    (hs1_indiv : e22 - ov < s1 → min (2 * (r2 - 1)) (2 * m23) + 4 ≤ 8)
    (hs2_indiv : e21 - ov < s2 → min (2 * (r2 - 1)) (2 * m13) + 4 ≤ 8)
    (hR3L0 : 0 ≤ R3L) (hS0 : 0 ≤ S_R2)
    (hsloss : R3L + 2 * S_R2 + r2 * (2 * r3 + 8) ≤ 16 * r2 + 4 * eWS2)
    (hH1_only : ov < e21 → 2 + 2 * max m13 m23 + (if e21 = 2 then 2 else 0) ≤ 8)
    (hH2_only : ov < e22 → 2 + 2 * max m13 m23 + (if e22 = 2 then 2 else 0) ≤ 8)
    (hH_ov : 1 ≤ ov → 2 * max m13 m23 + (if e21 = 2 ∨ e22 = 2 then 2 else 0) ≤ 8)
    (hR3L_H : (e21 + e22 - ov) * (2 * max m13 m23) ≤ R3L)
    (hR3L_rep1 : 2 ≤ r2 → r31 * (2 * (r2 - max 1 u2)) ≤ R3L)
    (hR3L_rep2 : 2 ≤ r2 → r32 * (2 * (r2 - max 1 u1)) ≤ R3L)
    (hS_H1 : e21 = 2 → 4 ≤ S_R2) (hS_H2 : e22 = 2 → 4 ≤ S_R2)
    (hS_H12 : e21 = 2 → e22 = 2 → ov < 2 → 8 ≤ S_R2)
    (hc1_0 : 0 ≤ c1) (hc1_le : c1 ≤ s1) (hc2_0 : 0 ≤ c2) (hc2_le : c2 ≤ s2)
    (hS_s1 : (s1 - c1) * (s1 - c1 - 2) + 4 * c1 * s2 - 2 * min c1 s2 * (min c1 s2 + 1) +
        (if e21 = 2 then 4 else 0) ≤ S_R2)
    (hS_s2 : (s2 - c2) * (s2 - c2 - 2) + 4 * c2 * s1 - 2 * min c2 s1 * (min c2 s1 + 1) +
        (if e22 = 2 then 4 else 0) ≤ S_R2)
    (hBM : 2 * r2 * K + 4 * r2 + S_R2 - 2 * eWS2 - 8 * r2 +
        2 * r3 * (K - 2 - 2 * r3) + 4 * r3 * r3 + 2 * eXW ≤ 2 * (r2 + r3) * K)
    (hBM_R3L : 2 * r2 * K + 4 * r2 + S_R2 + R3L - 2 * eWS2 - 8 * r2 +
        4 * r3 * r3 + 2 * eXW ≤ 2 * (r2 + r3) * K)
    (hBM_R3base : 2 * r2 * K + 4 * r2 + S_R2 + R3L - 2 * eWS2 - 8 * r2 +
        (6 * r3 * K + R3L - 2 * (w31 + w32) - 4 * r2 * r3 - 8 * r3 * r3) +
        2 * eXW ≤ 2 * (r2 + r3) * K) :
    False := by
  subst hK_eq
  have heXW_eq : eXW = 2 * (r2 + 2 * r3 - 1) - u1 - u2 := by omega
  subst heXW_eq
  obtain ⟨h1a, h1b, h1c⟩ := z8 s1 s2 c1 (S_R2 - (if e21 = 2 then 4 else 0)) hs10 hs20 hc1_0 hc1_le (by linarith only [hS_s1])
  obtain ⟨h2a, h2b, h2c⟩ := z8 s2 s1 c2 (S_R2 - (if e22 = 2 then 4 else 0)) hs20 hs10 hc2_0 hc2_le (by linarith only [hS_s2])
  have h4a : (0 : ℤ) ≤ (if e21 = 2 then 4 else 0) := by split_ifs <;> omega
  have h4b : (0 : ℤ) ≤ (if e22 = 2 then 4 else 0) := by split_ifs <;> omega
  have hS_min : min s1 s2 * (min s1 s2 - 2) ≤ S_R2 := by
    by_cases h12 : s1 ≤ s2
    · rw [min_eq_left h12]; linarith only [h1a (by omega), h4a]
    · rw [min_eq_right (le_of_not_ge h12)]; linarith only [h2a (by omega), h4b]
  rcases hr3_c with rfl | rfl | rfl
  ·
    ring_nf at hBM hBM_R3L hBM_R3base
    have hu2_c : u2 ≤ 3 ∨ u2 = 4 := by omega
    rcases hu2_c with hu2_3 | rfl
    · have h6 : 6 ≤ min s1 s2 := by omega
      have hS24 : 24 ≤ S_R2 := by nlinarith only [hS_min, h6]
      omega
    · obtain rfl : m23 = 2 := by omega
      have he2 : e22 = 2 := by have := he22_r40 rfl; omega
      have hmax : max m13 2 = 2 := by omega
      have hR3_lb : 4 * (e21 + 2 - ov) ≤ R3L := by
        have := hR3L_H; rw [hmax, he2] at this; linarith only [this]
      have hS_ub : S_R2 + 2 * R3L ≤ 20 + 2 * u1 := by omega
      have hR3_8 : 8 ≤ R3L := by omega
      by_cases h12 : s1 ≤ s2
      · have hs1_ge4 : 4 ≤ s1 := by omega
        by_cases hs1_ge5 : 5 ≤ s1
        · have hS15 : 15 ≤ S_R2 := by have := h1a (by omega); nlinarith only [this, h4a, hs1_ge5]
          omega
        · have hr3s1_2 : 2 ≤ r31 := by omega
          have hrep := hR3L_rep1 (by omega)
          have hmax4 : max 1 (4 : ℤ) = 4 := by decide
          rw [hmax4] at hrep; nlinarith only [hrep, hr3s1_2, hS_ub, hS0, hK15, hu12le]
      · have hs2_ge4 : 4 ≤ s2 := by omega
        by_cases hs2_ge5 : 5 ≤ s2
        · have hS19 : 19 ≤ S_R2 := by
            have := h2a (by omega); rw [he2] at this; simp only [ite_true] at this
            nlinarith only [this, hs2_ge5]
          omega
        · have hr3s2_2 : 2 ≤ r32 := by omega
          have hrep := hR3L_rep2 (by omega)
          have hmax4 : max 1 u1 ≤ 4 := by omega
          nlinarith only [hrep, hr3s2_2, hmax4, hS_ub, hS0, hK15, hu12le]
  ·
    ring_nf at hBM hBM_R3L hBM_R3base
    have hu2_le4 : u2 ≤ 4 := by
      by_contra! h5
      obtain rfl : u2 = 5 := by omega
      obtain rfl : m23 = 3 := by omega
      have he2 : e22 = 2 := by have := he22_r40 rfl; omega
      have hmax : max m13 3 = 3 := by omega
      have hov_2 : ov = 2 := by
        by_contra hne; have := hH2_only (by omega); rw [hmax, he2] at this; simp at this
      have hS4 : 4 ≤ S_R2 := hS_H2 he2
      have hs1_0 : s1 = 0 := by
        by_contra hpos
        have := hs1_indiv (by omega)
        have : min (2 * (r2 - 1)) 6 = 6 := by omega
        omega
      have hr2_10 : r2 = 10 := by omega
      have hr3s1_3 : 3 ≤ r31 := by omega
      have hrep := hR3L_rep1 (by omega)
      have hmax5 : max 1 (5 : ℤ) = 5 := by decide
      rw [hmax5] at hrep
      nlinarith only [hrep, hr3s1_3, hsloss, hS4, hr2_10, heWS2_eq, he21_2, he22_2]
    have hu2_c : u2 ≤ 3 ∨ u2 = 4 := by omega
    rcases hu2_c with hu2_3 | rfl
    · by_cases h5 : 5 ≤ min s1 s2
      · have hS15 : 15 ≤ S_R2 := by nlinarith only [hS_min, h5]
        omega
      · have hr2_10 : r2 = 10 := by omega
        have hr3s : 3 ≤ r31 ∨ 3 ≤ r32 := by
          by_cases h : s1 ≤ 4
          · left; omega
          · right; omega
        have hR42 : 42 ≤ R3L := by
          rcases hr3s with h | h
          · have hrep := hR3L_rep1 (by omega); have hm : max 1 u2 ≤ 3 := by omega
            nlinarith only [hrep, h, hm, hr2_10]
          · have hrep := hR3L_rep2 (by omega); have hm : max 1 u1 ≤ 3 := by omega
            nlinarith only [hrep, h, hm, hr2_10]
        omega
    · have hm2_2 : m23 = 2 := by
        by_contra hne
        have hm2_3 : m23 = 3 := by omega
        by_cases he2 : e22 = 2
        · have hmax : max m13 3 = 3 := by omega
          have hov_2 : ov = 2 := by
            by_contra hne2; have := hH2_only (by omega); rw [hm2_3, hmax, he2] at this; simp at this
          have := hs1_indiv (by omega)
          have hmin : min (2 * (r2 - 1)) (2 * m23) = 6 := by omega
          omega
        · have := hs1_indiv (by omega)
          have hmin : min (2 * (r2 - 1)) (2 * m23) = 6 := by omega
          omega
      have hS_R3_ub : S_R2 + 2 * R3L ≤ 20 + 2 * u1 := by omega
      have hR3_H : 4 * (e21 + e22 - ov) ≤ R3L := by
        have h := hR3L_H; have hm : 2 ≤ max m13 m23 := by omega
        nlinarith only [h, hm, hov1, he22_0]
      have hr3s2_le1 : r32 ≤ 1 := by
        by_contra! h2; have hrep := hR3L_rep2 (by omega); have hm : max 1 u1 ≤ 4 := by omega
        nlinarith only [hrep, h2, hm, hS_R3_ub, hS0, hK15, hu12le]
      have hr3s1_le1 : r31 ≤ 1 := by
        by_contra! h2; have hrep := hR3L_rep1 (by omega); have hm : max 1 (4 : ℤ) = 4 := by decide
        rw [hm] at hrep; nlinarith only [hrep, h2, hS_R3_ub, hS0, hK15, hu12le]
      have hr3s2_0' : r32 = 0 := by
        by_contra hne
        have h1 : 1 ≤ r32 := by omega
        have hrep := hR3L_rep2 (by omega); have hm : max 1 u1 ≤ 4 := by omega
        have hR12 : 12 ≤ R3L := by nlinarith only [hrep, h1, hm, hK15]
        have h4 : 4 ≤ min s1 s2 := by omega
        have hS8 : 8 ≤ S_R2 := by nlinarith only [hS_min, h4]
        omega
      have hr3s1_0' : r31 = 0 := by
        by_contra hne
        have h1 : 1 ≤ r31 := by omega
        have hrep := hR3L_rep1 (by omega); have hm : max 1 (4 : ℤ) = 4 := by decide
        rw [hm] at hrep
        have hR12 : 12 ≤ R3L := by nlinarith only [hrep, h1, hK15]
        have h4 : 4 ≤ min s1 s2 := by omega
        have hS8 : 8 ≤ S_R2 := by nlinarith only [hS_min, h4]
        omega
      have h5 : 5 ≤ min s1 s2 := by omega
      have hS15 : 15 ≤ S_R2 := by nlinarith only [hS_min, h5]
      have heWS_le2 : eWS2 ≤ 2 := by omega
      omega
  ·
    ring_nf at hBM hBM_R3L hBM_R3base
    have hm2_le2 : m23 ≤ 2 := by
      by_contra! hm2_3
      have hmax : 3 ≤ max m13 m23 := by omega
      have he1_le1 : e21 ≤ 1 := by
        by_contra! h2; obtain rfl : e21 = 2 := by omega
        have hS4 : 4 ≤ S_R2 := hS_H1 rfl
        have hov2' : ov = 2 := by
          by_contra hne; have := hH1_only (by omega); simp only [ite_true] at this; omega
        have hR12 : 12 ≤ R3L := by have := hR3L_H; nlinarith only [this, hmax, hov2', hov2]
        omega
      have he2_le1 : e22 ≤ 1 := by
        by_contra! h2; obtain rfl : e22 = 2 := by omega
        have hS4 : 4 ≤ S_R2 := hS_H2 rfl
        have hov2' : ov = 2 := by
          by_contra hne; have := hH2_only (by omega); simp only [ite_true] at this; omega
        have hR12 : 12 ≤ R3L := by have := hR3L_H; nlinarith only [this, hmax, hov2', hov1]
        omega
      have hu2_le5 : u2 ≤ 5 := by
        by_cases hm4 : m23 = 4
        · have := he22_r40 hm4; omega
        · omega
      have hs1_le_d : s1 ≤ e22 - ov := by
        by_contra! hgt; have := hs1_indiv hgt
        have hmin : 6 ≤ min (2 * (r2 - 1)) (2 * m23) := by omega
        omega
      have hr3s1_le1 : r31 ≤ 1 := by
        by_contra! h2; have hrep := hR3L_rep1 (by omega); have hm : max 1 u2 ≤ 5 := by omega
        nlinarith only [hrep, h2, hm, hsloss, hS0, hK15, heWS2_eq, he1_le1, he2_le1]
      have hu1_5 : u1 = 5 := by omega
      have hu2_5 : u2 = 5 := by omega
      have hr2_8 : r2 = 8 := by omega
      have hs1_1 : s1 = 1 := by omega
      have he2_1 : e22 = 1 := by omega
      have hov_0 : ov = 0 := by omega
      have hm1_3 : 3 ≤ m13 := by omega
      have hs2_le_d : s2 ≤ e21 - ov := by
        by_contra! hgt; have := hs2_indiv hgt
        have hmin : 6 ≤ min (2 * (r2 - 1)) (2 * m13) := by omega
        omega
      have hr3s2_le1 : r32 ≤ 1 := by
        by_contra! h2; have hrep := hR3L_rep2 (by omega); have hm : max 1 u1 ≤ 5 := by omega
        nlinarith only [hrep, h2, hm, hsloss, hS0, hr2_8, heWS2_eq, he1_le1, he2_le1]
      have hs2_1 : s2 = 1 := by omega
      have he1_1 : e21 = 1 := by omega
      have hR12 : 12 ≤ R3L := by
        have := hR3L_H; nlinarith only [this, hmax, he1_1, he2_1, hov_0]
      omega
    have hu2_le4 : u2 ≤ 4 := by omega
    have hr3s1_le1 : r31 ≤ 1 := by
      by_contra! h2; have hrep := hR3L_rep1 (by omega); have hm : max 1 u2 ≤ 4 := by omega
      have hR16 : 16 ≤ R3L := by nlinarith only [hrep, h2, hm, hK15]
      have he4 : eWS2 = 4 := by omega
      have hS4 : 4 ≤ S_R2 := hS_H1 (by omega)
      omega
    have hr3s2_le1 : r32 ≤ 1 := by
      by_contra! h2; have hrep := hR3L_rep2 (by omega); have hm : max 1 u1 ≤ 4 := by omega
      have hR16 : 16 ≤ R3L := by nlinarith only [hrep, h2, hm, hK15]
      have he4 : eWS2 = 4 := by omega
      have hS4 : 4 ≤ S_R2 := hS_H1 (by omega)
      omega
    have hmin3 : 3 ≤ min s1 s2 := by omega
    have hs1_3 : 3 ≤ s1 := by omega
    have hs2_3 : 3 ≤ s2 := by omega
    have hS_plus4 : (e21 = 2 ∨ e22 = 2) → min s1 s2 * (min s1 s2 - 2) + 4 ≤ S_R2 := by
      rintro (he | he)
      · by_cases h12 : s1 ≤ s2
        · rw [min_eq_left h12]; have := h1a (by omega); rw [he] at this; simp only [ite_true] at this; linarith only [this]
        · rw [min_eq_right (le_of_not_ge h12)]
          by_cases h12' : 2 * s1 ≤ 3 * s2
          · have := h1a h12'; rw [he] at this; simp only [ite_true] at this
            nlinarith only [this, h12, hs1_3, hs2_3]
          · by_cases hb : s1 ≤ 3 * s2 + 1
            · have := h1b (by omega) hb; rw [he] at this; simp only [ite_true] at this
              nlinarith only [this, h12', hs2_3]
            · have := h1c (by omega); rw [he] at this; simp only [ite_true] at this
              nlinarith only [this, hb, hs2_3]
      · by_cases h12 : s2 ≤ s1
        · rw [min_eq_right h12]; have := h2a (by omega); rw [he] at this; simp only [ite_true] at this; linarith only [this]
        · rw [min_eq_left (le_of_not_ge h12)]
          by_cases h12' : 2 * s2 ≤ 3 * s1
          · have := h2a h12'; rw [he] at this; simp only [ite_true] at this
            nlinarith only [this, h12, hs1_3, hs2_3]
          · by_cases hb : s2 ≤ 3 * s1 + 1
            · have := h2b (by omega) hb; rw [he] at this; simp only [ite_true] at this
              nlinarith only [this, h12', hs1_3]
            · have := h2c (by omega); rw [he] at this; simp only [ite_true] at this
              nlinarith only [this, hb, hs1_3]
    have hS3 : 3 ≤ S_R2 := by nlinarith only [hS_min, hmin3]
    have hr3s_zero : r31 = 0 ∧ r32 = 0 := by
      constructor <;> by_contra hne
      · have h1 : 1 ≤ r31 := by omega
        have hrep := hR3L_rep1 (by omega); have hm : max 1 u2 ≤ 4 := by omega
        have hR8 : 8 ≤ R3L := by nlinarith only [hrep, h1, hm, hK15]
        have he3 : 3 ≤ eWS2 := by omega
        have hS7 : 7 ≤ S_R2 := by
          have hor : e21 = 2 ∨ e22 = 2 := by
            by_cases h : e21 = 2
            · exact Or.inl h
            · exact Or.inr (by omega)
          have := hS_plus4 hor
          nlinarith only [this, hmin3]
        omega
      · have h1 : 1 ≤ r32 := by omega
        have hrep := hR3L_rep2 (by omega); have hm : max 1 u1 ≤ 4 := by omega
        have hR8 : 8 ≤ R3L := by nlinarith only [hrep, h1, hm, hK15]
        have he3 : 3 ≤ eWS2 := by omega
        have hS7 : 7 ≤ S_R2 := by
          have hor : e21 = 2 ∨ e22 = 2 := by
            by_cases h : e21 = 2
            · exact Or.inl h
            · exact Or.inr (by omega)
          have := hS_plus4 hor
          nlinarith only [this, hmin3]
        omega
    have hmin4 : 4 ≤ min s1 s2 := by omega
    have hS8 : 8 ≤ S_R2 := by nlinarith only [hS_min, hmin4]
    have he4 : eWS2 = 4 := by omega
    have hS12 : 12 ≤ S_R2 := by
      have := hS_plus4 (Or.inl (by omega))
      nlinarith only [this, hmin4]
    omega
private lemma z12
    (K k q r s t r2 r3 r4 r4S r4O eXS eXW eWS al eWS2 mDg
      eXS2 eMd eNe R3L : ℕ)
    (hK15 : 15 ≤ K) (_hK40 : K ≤ 40)
    (hKk : K ≤ k) (hd_le_c : k - K ≤ 4) (_hr2 : 2 ≤ r) (hrq : r + q = k)
    (ht_case : (t = 3 ∧ 1 ≤ k - K) ∨ 4 ≤ t)
    (hr2_gt_2d : 2 * (k - K) < r2)
    (hr_split : r2 + r3 + r4 = r)
    (hs_split : 2 * r2 + 3 * r3 + r4S = s)
    (hr4_zero : r4 = 0 → r4S = 0)
    (hr4_lb : 4 * r4 + r4O ≤ r4S)
    (hr4_odd_le : r4O ≤ r4)
    (hal_eq : r4S - 2 * r4 - r4O = al)
    (hn : k + q + s + t = 3 * K + 4)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (heXS_split : eXS2 + eMd + eNe ≤ eXS)
    (hnonR2_ds : 2 * (q + 1) * (r - r2) ≤ eNe + 2 * (q + 1) * (k - K))
    (hnonR2_lb : 2 * (r - r2) ≤ eNe)
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_cap : 2 * eWS ≤ (t - 1) * (4 + 2 * r3 + r4S - 2 * r4 + r4O))
    (heWS2_ub : eWS2 ≤ 2 * (t - 1))
    (hminDwG_le : mDg ≤ t - 1)
    (hminDwG_mul : (r2 - 2 * (k - K)) * mDg ≤ eWS2)
    (hminDwG_bal : al + 2 * (t - 1 - mDg) ≤ 8 - 2 * (k - K))
    (hminDwG_r3 : 2 * (r - r2) + al + 4 * (t - 1 - mDg) ≤ 2 * (8 - 2 * (k - K)))
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS)
    (heXS2_bal : 2 * r2 * k + 2 * r2 * (t - 1) + r2 * al + R3L ≤
        2 * eXS2 + 2 * eWS2 + r2 * (8 - 2 * (k - K)))
    (hM3 : 2 * r3 * K ≤ 2 * eMd + R3L + 2 * r3 * (t - 1) + 4 * r3 * r3 + r3 * (r4S + r4O)) :
    False := by
  have ht3 : 3 ≤ t := ht_case.elim (fun h => by linarith only [h.1]) (fun h => by linarith only [h])
  have ht1 : 1 ≤ t := by linarith only [ht3]
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set t' : ℤ := (t : ℤ) - 1
  set g : ℤ := (r2 : ℤ) - 2 * d
  set rr : ℤ := (r3 : ℤ) + (r4 : ℤ)
  set B2 : ℤ := (r4S : ℤ) - 3 * (r4 : ℤ)
  have hd_cast : ((k - K : ℕ) : ℤ) = d := Int.ofNat_sub hKk
  have ht_cast : ((t - 1 : ℕ) : ℤ) = t' := Int.ofNat_sub ht1
  have hslack_cast : ((8 - 2 * (k - K) : ℕ) : ℤ) = 8 - 2 * d := by
    rw [Int.ofNat_sub (by linarith only [hd_le_c])]; push_cast; rw [hd_cast]
  have hr_sub_cast : ((r - r2 : ℕ) : ℤ) = (r3 : ℤ) + (r4 : ℤ) := by
    have : r - r2 = r3 + r4 := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
    exact_mod_cast this
  have hd0 : 0 ≤ d := by have h : (K : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hKk; linarith only [h]
  have hd_le4 : d ≤ 4 := by have h : ((k - K : ℕ) : ℤ) ≤ 4 := (by exact_mod_cast hd_le_c); linarith only [h, hd_cast]
  have ht'2 : 2 ≤ t' := by have h : (3 : ℤ) ≤ (t : ℤ) := (by exact_mod_cast ht3); linarith only [h]
  have hg1 : 1 ≤ g := by
    have h1 := Int.ofNat_lt.mpr hr2_gt_2d; push_cast at h1; rw [hd_cast] at h1; linarith only [h1]
  have hrr0 : 0 ≤ rr := by positivity
  have hr4_lbZ : 4 * (r4 : ℤ) + (r4O : ℤ) ≤ (r4S : ℤ) := by exact_mod_cast hr4_lb
  have hr4_oddZ : (r4O : ℤ) ≤ (r4 : ℤ) := by exact_mod_cast hr4_odd_le
  have hB20 : 0 ≤ B2 := by linarith only [hr4_lbZ, show (0 : ℤ) ≤ (r4 : ℤ) by positivity, show (0 : ℤ) ≤ (r4O : ℤ) by positivity]
  have hal_eqZ : (al : ℤ) = (r4S : ℤ) - 2 * (r4 : ℤ) - (r4O : ℤ) := by
    have hle : 2 * r4 + r4O ≤ r4S := by linarith only [hr4_lb]
    have h1 : r4S - 2 * r4 - r4O + (2 * r4 + r4O) = r4S := by
      rw [Nat.sub_sub]; exact Nat.sub_add_cancel hle
    have h2 : (al : ℤ) + (2 * (r4 : ℤ) + (r4O : ℤ)) = (r4S : ℤ) := by
      rw [← hal_eq]; exact_mod_cast h1
    linarith only [h2]
  have hB2al : B2 ≤ (al : ℤ) := by linarith only [hal_eqZ, hr4_oddZ]
  have hr_splitZ : (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) = (r : ℤ) := by exact_mod_cast hr_split
  have hs_splitZ : 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4S : ℤ) = (s : ℤ) := by exact_mod_cast hs_split
  have hrqZ : (r : ℤ) + (q : ℤ) = (k : ℤ) := by exact_mod_cast hrq
  have hnZ : (k : ℤ) + (q : ℤ) + (s : ℤ) + (t : ℤ) = 3 * (K : ℤ) + 4 := by exact_mod_cast hn
  have hq_eq : (q : ℤ) = (K : ℤ) + d - (r : ℤ) := by linarith only [hrqZ]
  have hr_rg : (r : ℤ) = rr + g + 2 * d := by linarith only [hr_splitZ]
  have hs_rg : (s : ℤ) = 3 * rr + 2 * g + B2 + 4 * d := by linarith only [hs_splitZ]
  have hK_eq : (K : ℤ) = 2 * rr + g + B2 + 4 * d + t' - 3 := by linarith only [hnZ, hrqZ, hs_rg, hr_rg]
  have hK_full : (K : ℤ) = g + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) + 4 * d + t' - 3 := by linarith only [hK_eq]
  have hs_full : (s : ℤ) = 2 * g + 3 * (r3 : ℤ) + (r4S : ℤ) + 4 * d := by linarith only [hs_rg]
  have hr_sub : (r : ℤ) = g + (r3 : ℤ) + (r4 : ℤ) + 2 * d := by linarith only [hr_rg]
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    have h := Int.ofNat_le.mpr heX_ub; push_cast at h; rwa [hd_cast] at h
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
    have h := Int.ofNat_le.mpr hDS; push_cast at h; rwa [hd_cast] at h
  have heW_lbZ : t' * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by
    have h := Int.ofNat_le.mpr heW_lb; push_cast at h; rwa [ht_cast] at h
  have heWS_capZ : 2 * (eWS : ℤ) ≤ t' * (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ)) := by
    have h := Int.ofNat_le.mpr heWS_cap; push_cast at h; rw [ht_cast] at h
    have hle : 2 * r4 ≤ 4 + 2 * r3 + r4S := by linarith only [hr4_lb]
    rw [Int.ofNat_sub hle] at h; push_cast at h; exact h
  have heWS_std : (eWS : ℤ) ≤ t' * ((s : ℤ) - 2 * (r : ℤ) + 2) := by
    have hle : 4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) ≤ 2 * ((s : ℤ) - 2 * (r : ℤ) + 2) := by
      linarith only [hs_splitZ, hr_splitZ, hr4_lbZ, hr4_oddZ]
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ t' by linarith only [ht'2])
    linarith only [heWS_capZ, hmul]
  have heXW_lb1 : t' * (rr + g + 4 * d + t' - 5) ≤ (eXW : ℤ) := by
    have h1 : t' * ((K : ℤ) - ((s : ℤ) - 2 * (r : ℤ) + 2)) ≤ (eXW : ℤ) := by linarith only [heW_lbZ, heWS_std]
    have hid : (K : ℤ) - ((s : ℤ) - 2 * (r : ℤ) + 2) = rr + g + 4 * d + t' - 5 := by
      rw [hK_eq, hs_rg, hr_rg]; ring
    rwa [hid] at h1
  have hDS_rg : (rr + g) * (B2 - g + t' - 1) - 2 * d * d + d + t' * (rr + g + 4 * d + t' - 5) ≤ 0 := by
    have h1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
      linarith only [heX_ubZ, hDSZ]
    have hid : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) - ((r : ℤ) * (K : ℤ) + d) =
        (rr + g) * (B2 - g + t' - 1) - 2 * d * d + d := by
      rw [hq_eq, hK_eq, hr_rg]; ring
    linarith only [h1, hid, heXW_lb1]
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by exact_mod_cast hMantel
  have hM_comb : 2 * (K : ℤ) * (s : ℤ) - (s : ℤ) * (s : ℤ) + 2 * t' * (K : ℤ) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d + 4 * t' * ((s : ℤ) - 2 * (r : ℤ) + 2) := by
    linarith only [hMantelZ, heX_ubZ, heW_lbZ, heWS_std]
  have heXW_lb2 : t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ))) ≤ 2 * (eXW : ℤ) := by
    linarith only [heW_lbZ, heWS_capZ]
  have hDS2 : 4 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r : ℤ) - d) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ))) ≤ 2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    rw [hq_eq] at hDSZ; linarith only [heX_ubZ, hDSZ, heXW_lb2]
  have hM2 : 2 * (K : ℤ) * (s : ℤ) - (s : ℤ) ^ 2 + 2 * t' * (K : ℤ) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d + 2 * t' * (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ)) := by
    have hsq : (s : ℤ) ^ 2 = (s : ℤ) * (s : ℤ) := sq (s : ℤ)
    rw [hsq]; linarith only [hMantelZ, heX_ubZ, heW_lbZ, heWS_capZ]
  have heXS_sZ : (eXS2 : ℤ) + (eMd : ℤ) + (eNe : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
  have hnonR2_dsZ : 2 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ) - d) ≤ (eNe : ℤ) := by
    have h := Int.ofNat_le.mpr hnonR2_ds; push_cast at h; rw [hr_sub_cast, hd_cast, hq_eq] at h; linarith only [h]
  have hnonR2_lbZ : 2 * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eNe : ℤ) := by
    have h := Int.ofNat_le.mpr hnonR2_lb; push_cast at h; rwa [hr_sub_cast] at h
  have heXS2_Z : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) + (R3L : ℤ) ≤
      2 * (eXS2 : ℤ) + 4 * t' + (g + 2 * d) * (8 - 2 * d) := by
    have h := Int.ofNat_le.mpr heXS2_bal; push_cast at h; rw [ht_cast, hslack_cast] at h
    have h2 := Int.ofNat_le.mpr heWS2_ub; push_cast at h2; rw [ht_cast] at h2
    have hr2g : (r2 : ℤ) = g + 2 * d := by ring
    have hkd : (k : ℤ) = (K : ℤ) + d := by ring
    rw [hr2g, hkd] at h; linarith only [h, h2]
  have hM3Z : 2 * (r3 : ℤ) * ((K : ℤ) - t' - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) ≤
      2 * (eMd : ℤ) + (R3L : ℤ) := by
    have h := Int.ofNat_le.mpr hM3; push_cast at h; rw [ht_cast] at h; linarith only [h]
  have hBM : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) - 4 * t' -
      (g + 2 * d) * (8 - 2 * d) + 2 * (r3 : ℤ) * ((K : ℤ) - t' - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) +
      4 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ) - d) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ))) ≤ 2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    linarith only [heXS2_Z, hM3Z, hnonR2_dsZ, heXS_sZ, heX_ubZ, heXW_lb2]
  have hBM_noM3 : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) - 4 * t' -
      (g + 2 * d) * (8 - 2 * d) + 4 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ) - d) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ))) ≤ 2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    have hR0 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
    have hm0 : (0 : ℤ) ≤ (eMd : ℤ) := by positivity
    linarith only [heXS2_Z, hR0, hm0, hnonR2_dsZ, heXS_sZ, heX_ubZ, heXW_lb2]
  have hBM_lo : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) - 4 * t' -
      (g + 2 * d) * (8 - 2 * d) + 2 * (r3 : ℤ) * ((K : ℤ) - t' - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) +
      4 * ((r3 : ℤ) + (r4 : ℤ)) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ))) ≤ 2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    linarith only [heXS2_Z, hM3Z, hnonR2_lbZ, heXS_sZ, heX_ubZ, heXW_lb2]
  have hBM_lo0 : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) - 4 * t' -
      (g + 2 * d) * (8 - 2 * d) + 4 * ((r3 : ℤ) + (r4 : ℤ)) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ))) ≤ 2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    have hR0 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
    have hm0 : (0 : ℤ) ≤ (eMd : ℤ) := by positivity
    linarith only [heXS2_Z, hR0, hm0, hnonR2_lbZ, heXS_sZ, heX_ubZ, heXW_lb2]
  have hmd_leZ : (mDg : ℤ) ≤ t' := by have h := Int.ofNat_le.mpr hminDwG_le; rwa [ht_cast] at h
  have hmd_mul : g * (mDg : ℤ) ≤ 2 * t' := by
    have h1 := Int.ofNat_le.mpr hminDwG_mul; push_cast at h1
    rw [Int.ofNat_sub (le_of_lt hr2_gt_2d)] at h1; push_cast at h1; rw [hd_cast] at h1
    change g * (mDg : ℤ) ≤ (eWS2 : ℤ) at h1
    have h2 := Int.ofNat_le.mpr heWS2_ub; push_cast at h2; rw [ht_cast] at h2
    linarith only [h1, h2]
  have hmd_bal : (al : ℤ) + 2 * (t' - (mDg : ℤ)) ≤ 8 - 2 * d := by
    have h := Int.ofNat_le.mpr hminDwG_bal; push_cast at h
    rw [Int.ofNat_sub hminDwG_le, ht_cast, hslack_cast] at h; exact h
  have hmd_r3 : 2 * rr + (al : ℤ) + 4 * (t' - (mDg : ℤ)) ≤ 16 - 4 * d := by
    have h := Int.ofNat_le.mpr hminDwG_r3; push_cast at h
    rw [hr_sub_cast, Int.ofNat_sub hminDwG_le, ht_cast, hslack_cast] at h; linarith only [h]
  have htd_c : (t' = 2 ∧ 1 ≤ d) ∨ 3 ≤ t' := by
    rcases ht_case with ⟨ht3', hd1⟩ | ht4
    · left
      have ht'e : t' = 2 := by have h : (t : ℤ) = 3 := (by exact_mod_cast ht3'); linarith only [h]
      have hd1' : 1 ≤ d := by have h : (1 : ℤ) ≤ ((k - K : ℕ) : ℤ) := (by exact_mod_cast hd1); linarith only [h, hd_cast]
      exact ⟨ht'e, hd1'⟩
    · right; have h : (4 : ℤ) ≤ (t : ℤ) := (by exact_mod_cast ht4); linarith only [h]
  exact z4 (K : ℤ) (r : ℤ) (s : ℤ) d t' g rr B2 (r3 : ℤ) (r4 : ℤ) (r4S : ℤ) (r4O : ℤ)
    (al : ℤ) (mDg : ℤ) (by exact_mod_cast hK15) hd0 hd_le4 ht'2 htd_c hg1 hrr0 hB20 hB2al
    (by positivity) (by positivity) (by positivity) hr4_oddZ hr4_lbZ
    (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h)) hal_eqZ (by positivity)
    hmd_leZ hmd_mul hmd_bal hmd_r3 hK_eq hK_full hs_rg hs_full hr_rg hr_sub
    hDS_rg hM_comb hDS2 hM2 hBM hBM_noM3 hBM_lo hBM_lo0
private lemma z13
    (K q r s r2 r3 r4 r4S r4O eXS eXW eWS al
      u r2w r3m r3h mBs eXS2 eMd eEn R3L S_R2 eMn : ℕ)
    (hK15 : 15 ≤ K) (hrq : r + q = K) (hr2_pos : 1 ≤ r2)
    (hr_split : r2 + r3 + r4 = r) (hs_split : 2 * r2 + 3 * r3 + r4S = s)
    (hr4_zero : r4 = 0 → r4S = 0) (hr4_lb : 4 * r4 + r4O ≤ r4S) (hr4_odd_le : r4O ≤ r4)
    (hal_eq : r4S - 2 * r4 - r4O = al) (heven : (r4S + r4O) % 2 = 0)
    (hn : K + q + s + 2 = 3 * K + 4) (hslack : al + 2 ≤ 8) (hr34_ub : 2 * (r - r2) + al ≤ 12)
    (heX_ub : eXS + eXW ≤ r * K) (hDS : 2 * (q + 1) * r ≤ eXS2 + eEn)
    (heXS_split : eXS2 + eMd + eEn ≤ eXS) (hnonR2_ds : 2 * (q + 1) * (r - r2) ≤ eEn)
    (heW_lb : K ≤ eXW + eWS) (heXW_u : eXW + u = K)
    (heWS_mid : 2 * eWS ≤ 2 * r3m + r4S - 2 * r4 + r4O)
    (hr3_mid_le : r3m ≤ r3) (hr3_mid_hit : r3m ≤ r3h) (hr3_hit_le : r3h ≤ r3)
    (hr3_hit_u : r3 ≤ r3h + u) (hr3_hit_u1 : u ≤ 1 → r3h = r3)
    (hr2_w2_le : r2w ≤ r2) (hr2_w2_u : r2 ≤ r2w + 2 * u)
    (hmBstar_u : r2 ≤ mBs + u) (hBstar_ub : 1 ≤ mBs → al + 2 * mBs ≤ 8)
    (hw2_indiv1 : 1 ≤ r2w → al + 2 * (r2w - 1) + 2 * r3h ≤ 6)
    (hw2_indiv0 : al + 2 * r3h ≤ 6)
    (hw2_r3_1 : 1 ≤ r2w → 2 * r3 + 2 * al + 4 * (r2w - 1) + 2 * r3h ≤ 12)
    (hw2_r3_0 : 2 * r3 + 2 * al + 2 * r3h ≤ 12)
    (hS_R2_bs : 2 * mBs * (mBs - 1) ≤ S_R2)
    (heXS2_bal : 2 * r2 * K + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + 6 * r2)
    (hM3 : 2 * r3 * K ≤ 2 * eMd + R3L + 2 * r3m + 4 * r3 * r3 + r3 * (r4S + r4O))
    (hends_deg : (r3 + r4) * (2 * K + r4O) + 2 * r3m * r2 + 2 * eMn ≤
        eEn + (r3 + r4) * (2 * r2 + 2 * r3 + r4S)) :
    False := by
  have hr4_lbZ : 4 * (r4 : ℤ) + (r4O : ℤ) ≤ (r4S : ℤ) := by exact_mod_cast hr4_lb
  have hr4_oddZ : (r4O : ℤ) ≤ (r4 : ℤ) := by exact_mod_cast hr4_odd_le
  have hal_eqZ : (al : ℤ) = (r4S : ℤ) - 2 * (r4 : ℤ) - (r4O : ℤ) := by
    have hle : 2 * r4 + r4O ≤ r4S := by linarith only [hr4_lb]
    have h1 : r4S - 2 * r4 - r4O + (2 * r4 + r4O) = r4S := by
      rw [Nat.sub_sub]; exact Nat.sub_add_cancel hle
    have h2 : (al : ℤ) + (2 * (r4 : ℤ) + (r4O : ℤ)) = (r4S : ℤ) := by
      rw [← hal_eq]; exact_mod_cast h1
    linarith only [h2]
  have hr_sub_cast : ((r - r2 : ℕ) : ℤ) = (r3 : ℤ) + (r4 : ℤ) := by
    have : r - r2 = r3 + r4 := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
    exact_mod_cast this
  have hr_g : (r : ℤ) = (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) := by exact_mod_cast hr_split.symm
  have hs_g : (s : ℤ) = 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4S : ℤ) := by exact_mod_cast hs_split.symm
  have hrqZ : (r : ℤ) + (q : ℤ) = (K : ℤ) := by exact_mod_cast hrq
  have hnZ : (K : ℤ) + (q : ℤ) + (s : ℤ) + 2 = 3 * (K : ℤ) + 4 := by exact_mod_cast hn
  have hK_c4 : (K : ℤ) = (r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2 := by
    linarith only [hnZ, hrqZ, hs_g, hr_g]
  have hq_c4 : (q : ℤ) + 1 = (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) - 1 := by
    linarith only [hrqZ, hK_c4, hr_g]
  have hKm_c4 : (K : ℤ) - 1 - 2 * (r3 : ℤ) = (r2 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 3 := by linarith only [hK_c4]
  have hW : (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by exact_mod_cast heW_lb
  have heu : (eXW : ℤ) = (K : ℤ) - (u : ℤ) := by
    have huZ : (eXW : ℤ) + (u : ℤ) = (K : ℤ) := by exact_mod_cast heXW_u
    linarith only [huZ]
  have heWS_midZ : 2 * (eWS : ℤ) ≤ 2 * (r3m : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) := by
    have h := Int.ofNat_le.mpr heWS_mid; push_cast at h
    have hle : 2 * r4 ≤ 2 * r3m + r4S := by linarith only [hr4_lb]
    rw [Int.ofNat_sub hle] at h; push_cast at h; exact h
  have h2u : 2 * (u : ℤ) ≤ 2 * (r3m : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) := by
    linarith only [hW, heu, heWS_midZ]
  have hendsZ := OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.p1_t2_hends_cast
    K K r2 r3 r4 r4S r4O r3m eEn eMn le_rfl (by simp [Nat.sub_self]; omega) hr4_lb hr3_mid_le
    (by simpa [Nat.sub_self] using hends_deg)
  have hsimp : 2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4O : ℤ) - 2 * ((r2 : ℤ) - 2 * ((K : ℤ) - (K : ℤ))) =
      2 * (r3 : ℤ) + (r4S : ℤ) - (r4O : ℤ) := by ring
  rw [hsimp] at hendsZ
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) := by exact_mod_cast heX_ub
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS2 : ℤ) + (eEn : ℤ) := by exact_mod_cast hDS
  have heXS_sZ : (eXS2 : ℤ) + (eMd : ℤ) + (eEn : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
  have hnonR2_dsZ : 2 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eEn : ℤ) := by
    have h := Int.ofNat_le.mpr hnonR2_ds; push_cast at h; rwa [hr_sub_cast] at h
  have heXS2_Z : 2 * (r2 : ℤ) * (K : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) ≤ 2 * (eXS2 : ℤ) + 6 * (r2 : ℤ) := by
    exact_mod_cast heXS2_bal
  have hM3Z : 2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) ≤
      2 * (eMd : ℤ) + (R3L : ℤ) := by
    have h := Int.ofNat_le.mpr hM3; push_cast at h
    have hrm : (r3m : ℤ) ≤ (r3 : ℤ) := by exact_mod_cast hr3_mid_le
    linarith only [h, hrm]
  have hDS_c : 2 * ((r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) - 1) * ((r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ)) +
      (((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) - (u : ℤ)) ≤
      ((r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ)) * ((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) := by
    have hm0 : (0 : ℤ) ≤ (eMd : ℤ) := by positivity
    have h : 2 * ((q : ℤ) + 1) * (r : ℤ) + ((K : ℤ) - (u : ℤ)) ≤ (r : ℤ) * (K : ℤ) := by
      rw [heu] at heX_ubZ; linarith only [hDSZ, heXS_sZ, hm0, heX_ubZ]
    rw [hq_c4, hK_c4, hr_g] at h; exact h
  have hM3_ds_c : 2 * (r2 : ℤ) * ((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) +
      (r2 : ℤ) * ((r4S : ℤ) - 2 * (r4 : ℤ) - (r4O : ℤ)) + (S_R2 : ℤ) - 6 * (r2 : ℤ) +
      2 * (r3 : ℤ) * ((r2 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 3) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) +
      4 * ((r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) - 1) * ((r3 : ℤ) + (r4 : ℤ)) +
      2 * (((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) - (u : ℤ)) ≤
      2 * ((r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ)) * ((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) := by
    have h : 2 * (r2 : ℤ) * (K : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 6 * (r2 : ℤ) +
        2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) +
        4 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) + 2 * ((K : ℤ) - (u : ℤ)) ≤ 2 * (r : ℤ) * (K : ℤ) := by
      rw [heu] at heX_ubZ; linarith only [heXS2_Z, hM3Z, hnonR2_dsZ, heXS_sZ, heX_ubZ]
    rw [hq_c4, hKm_c4, hK_c4, hr_g, hal_eqZ] at h; exact h
  have hM3_deg_c : 2 * (r2 : ℤ) * ((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) +
      (r2 : ℤ) * ((r4S : ℤ) - 2 * (r4 : ℤ) - (r4O : ℤ)) + (S_R2 : ℤ) - 6 * (r2 : ℤ) +
      2 * (r3 : ℤ) * ((r2 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 3) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) +
      2 * (r3m : ℤ) * (2 * ((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) - (2 * (r3 : ℤ) + (r4S : ℤ) - (r4O : ℤ))) +
      2 * ((r3 : ℤ) - (r3m : ℤ)) * (2 * ((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4O : ℤ))) +
      2 * (r4 : ℤ) * (2 * ((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4O : ℤ))) +
      2 * (((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) - (u : ℤ)) ≤
      2 * ((r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ)) * ((r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 2) := by
    have hEm0 : (0 : ℤ) ≤ (eMn : ℤ) := by positivity
    have h : 2 * (r2 : ℤ) * (K : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 6 * (r2 : ℤ) +
        2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) +
        2 * (r3m : ℤ) * (2 * (K : ℤ) - (2 * (r3 : ℤ) + (r4S : ℤ) - (r4O : ℤ))) +
        2 * ((r3 : ℤ) - (r3m : ℤ)) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4O : ℤ))) +
        2 * (r4 : ℤ) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4O : ℤ))) +
        2 * ((K : ℤ) - (u : ℤ)) ≤ 2 * (r : ℤ) * (K : ℤ) := by
      rw [heu] at heX_ubZ; linarith only [heXS2_Z, hM3Z, hendsZ, hEm0, heXS_sZ, heX_ubZ]
    rw [hKm_c4, hK_c4, hr_g, hal_eqZ] at h; exact h
  have hS_bs : 2 * (mBs : ℤ) * ((mBs : ℤ) - 1) ≤ (S_R2 : ℤ) := by
    by_cases hm : 1 ≤ mBs
    · have h := Int.ofNat_le.mpr hS_R2_bs; push_cast [hm] at h; exact h
    · have h0 : mBs = 0 := Nat.eq_zero_of_not_pos hm; rw [h0]; simp
  have hslackZ : (al : ℤ) ≤ 6 := by have h := Int.ofNat_le.mpr hslack; push_cast at h; linarith only [h]
  have hr34Z : 2 * ((r3 : ℤ) + (r4 : ℤ)) + (al : ℤ) ≤ 12 := by
    have h := Int.ofNat_le.mpr hr34_ub; push_cast at h; rw [hr_sub_cast] at h; linarith only [h]
  exact z5 (r2 : ℤ) (r3 : ℤ) (r4 : ℤ) (r4S : ℤ) (r4O : ℤ) (u : ℤ) (r2w : ℤ)
    (r3m : ℤ) (r3h : ℤ) (mBs : ℤ) (S_R2 : ℤ)
    (by have h : (15 : ℤ) ≤ (K : ℤ) := (by exact_mod_cast hK15); linarith only [h, hK_c4])
    (by exact_mod_cast hr2_pos) (by positivity) (by positivity) (by positivity)
    hr4_oddZ hr4_lbZ (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h)) (by exact_mod_cast heven)
    (by linarith only [hslackZ, hal_eqZ]) (by linarith only [hr34Z, hal_eqZ])
    (by positivity) h2u (by positivity) (by exact_mod_cast hr3_mid_le) (by exact_mod_cast hr3_mid_hit)
    (by exact_mod_cast hr3_hit_le) (by exact_mod_cast hr3_hit_u)
    (fun h => by exact_mod_cast hr3_hit_u1 (by exact_mod_cast h))
    (by positivity) (by exact_mod_cast hr2_w2_le) (by exact_mod_cast hr2_w2_u) (by positivity)
    (by exact_mod_cast hmBstar_u)
    (fun h => by have h1 : (al : ℤ) + 2 * (mBs : ℤ) ≤ 8 := (by exact_mod_cast hBstar_ub (by exact_mod_cast h)); linarith only [h1, hal_eqZ])
    (fun h => by have hw1 : 1 ≤ r2w := (by exact_mod_cast h); have h1 := Int.ofNat_le.mpr (hw2_indiv1 hw1); push_cast [hw1] at h1; linarith only [h1, hal_eqZ])
    (by have h1 := Int.ofNat_le.mpr hw2_indiv0; push_cast at h1; linarith only [h1, hal_eqZ])
    (fun h => by have hw1 : 1 ≤ r2w := (by exact_mod_cast h); have h1 := Int.ofNat_le.mpr (hw2_r3_1 hw1); push_cast [hw1] at h1; linarith only [h1, hal_eqZ])
    (by have h1 := Int.ofNat_le.mpr hw2_r3_0; push_cast at h1; linarith only [h1, hal_eqZ])
    hS_bs (by positivity) hDS_c (by linarith only [hM3_ds_c]) (by linarith only [hM3_deg_c])
private lemma z14
    (K k q r s r2 r3 r4 r4S r4O eXS eXW eWS al
      u r2w r3m r3h mBs eXS2 eMd eEn R3L S_R2 eMn : ℕ)
    (hK15 : 15 ≤ K) (_hK40 : K ≤ 40)
    (hKk : K ≤ k) (_hr2 : 2 ≤ r) (hrq : r + q = k)
    (hr2_gt_2d : 2 * (k - K) < r2)
    (hr_split : r2 + r3 + r4 = r) (hs_split : 2 * r2 + 3 * r3 + r4S = s)
    (hr4_zero : r4 = 0 → r4S = 0) (hr4_lb : 4 * r4 + r4O ≤ r4S) (hr4_odd_le : r4O ≤ r4)
    (hal_eq : r4S - 2 * r4 - r4O = al) (heven : (r4S + r4O) % 2 = 0)
    (hn : k + q + s + 2 = 3 * K + 4) (hslack : al + 2 * (k - K) + 2 ≤ 8)
    (hr34_ub : 2 * (r - r2) + al ≤ 2 * (8 - 2 * (k - K) - 2))
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS2 + eEn + 2 * (q + 1) * (k - K))
    (heXS_split : eXS2 + eMd + eEn ≤ eXS)
    (hnonR2_ds : 2 * (q + 1) * (r - r2) ≤ eEn + 2 * (q + 1) * (k - K))
    (hnonR2_lb : 2 * (r - r2) ≤ eEn)
    (heW_lb : K ≤ eXW + eWS) (heXW_u : eXW + u = k)
    (heWS_mid : 2 * eWS ≤ 2 * r3m + r4S - 2 * r4 + r4O)
    (hr3_mid_le : r3m ≤ r3) (hr3_mid_hit : r3m ≤ r3h) (hr3_hit_le : r3h ≤ r3)
    (hr3_hit_u : r3 ≤ r3h + u) (hr3_hit_u1 : u ≤ 1 → r3h = r3)
    (hr2_w2_le : r2w ≤ r2) (hr2_w2_u : r2 ≤ r2w + 2 * u)
    (hmBstar_u : r2 - 2 * (k - K) ≤ mBs + u)
    (hBstar_ub : 1 ≤ mBs → al + 2 * mBs ≤ 8 - 2 * (k - K))
    (hw2_indiv1 : 1 ≤ r2w → al + 2 * (r2w - 1) + 2 * r3h ≤ 8 - 2 * (k - K) - 2)
    (hw2_indiv0 : al + 2 * r3h ≤ 8 - 2 * (k - K) - 2)
    (hw2_r3_1 : 1 ≤ r2w → 2 * r3 + 2 * al + 4 * (r2w - 1) + 2 * r3h ≤ 2 * (8 - 2 * (k - K) - 2))
    (hw2_r3_0 : 2 * r3 + 2 * al + 2 * r3h ≤ 2 * (8 - 2 * (k - K) - 2))
    (_hS_R2_w2 : 2 * ((r2 - 2 * (k - K)) * r2w - r2w) ≤ S_R2)
    (hS_R2_bs : 2 * mBs * (mBs - 1) ≤ S_R2)
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS)
    (heXS2_bal : 2 * r2 * k + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + r2 * (8 - 2 * (k - K) - 2))
    (hM3 : 2 * r3 * K ≤ 2 * eMd + R3L + 2 * r3m + 4 * r3 * r3 + r3 * (r4S + r4O))
    (_hM3_nonmid : 2 * (r3 - r3m) * K ≤ 2 * eMd + 2 * eMn + 4 * (r3 - r3m) * r3 + (r3 - r3m) * (r4S + r4O))
    (hends_deg : (r3 + r4) * (2 * K + r4O) + 2 * r3m * (r2 - 2 * (k - K)) + 2 * eMn ≤
        eEn + (r3 + r4) * (2 * r2 + 2 * r3 + r4S)) :
    False := by
  by_cases hd0_nat : k = K
  · subst hd0_nat
    exact z13 k q r s r2 r3 r4 r4S r4O eXS eXW eWS al
      u r2w r3m r3h mBs eXS2 eMd eEn R3L S_R2 eMn hK15 hrq
      (by simp [Nat.sub_self] at hr2_gt_2d; omega) hr_split hs_split hr4_zero hr4_lb hr4_odd_le hal_eq heven hn
      (by simpa [Nat.sub_self] using hslack) (by simpa [Nat.sub_self] using hr34_ub)
      (by simpa [Nat.sub_self] using heX_ub) (by simpa [Nat.sub_self] using hDS) heXS_split
      (by simpa [Nat.sub_self] using hnonR2_ds) heW_lb heXW_u heWS_mid
      hr3_mid_le hr3_mid_hit hr3_hit_le hr3_hit_u hr3_hit_u1 hr2_w2_le hr2_w2_u
      (by simpa [Nat.sub_self] using hmBstar_u)
      (fun hm => by simpa [Nat.sub_self] using hBstar_ub hm)
      (fun hw => by simpa [Nat.sub_self] using hw2_indiv1 hw)
      (by simpa [Nat.sub_self] using hw2_indiv0)
      (fun hw => by simpa [Nat.sub_self] using hw2_r3_1 hw)
      (by simpa [Nat.sub_self] using hw2_r3_0)
      hS_R2_bs (by simp [Nat.sub_self] at heXS2_bal; linarith only [heXS2_bal]) hM3
      (by simpa [Nat.sub_self] using hends_deg)
  · have hlt : K < k := lt_of_le_of_ne hKk (Ne.symm hd0_nat)
    have hd_cast : ((k - K : ℕ) : ℤ) = (k : ℤ) - (K : ℤ) := Int.ofNat_sub hKk
    have hslack_le : 2 * (k - K) + 2 ≤ 8 := by linarith only [hslack]
    have hslack_cast : ((8 - 2 * (k - K) - 2 : ℕ) : ℤ) = 8 - 2 * ((k : ℤ) - (K : ℤ)) - 2 := by
      have : 8 - 2 * (k - K) - 2 = 8 - (2 * (k - K) + 2) := Nat.sub_sub ..
      rw [this, Int.ofNat_sub hslack_le]; push_cast; rw [hd_cast]; ring
    have hr_sub_cast : ((r - r2 : ℕ) : ℤ) = (r3 : ℤ) + (r4 : ℤ) := by
      have : r - r2 = r3 + r4 := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
      exact_mod_cast this
    set d : ℤ := (k : ℤ) - (K : ℤ)
    set g : ℤ := (r2 : ℤ) - 2 * d
    have hg1 : 1 ≤ g := by
      have h1 := Int.ofNat_lt.mpr hr2_gt_2d; push_cast at h1; rw [hd_cast] at h1; linarith only [h1]
    have hr_splitZ : (r : ℤ) = (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) := by exact_mod_cast hr_split.symm
    have hs_splitZ : (s : ℤ) = 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4S : ℤ) := by exact_mod_cast hs_split.symm
    have hrqZ : (r : ℤ) + (q : ℤ) = (k : ℤ) := by exact_mod_cast hrq
    have hnZ : (k : ℤ) + (q : ℤ) + (s : ℤ) + 2 = 3 * (K : ℤ) + 4 := by exact_mod_cast hn
    have hr4_lbZ : 4 * (r4 : ℤ) + (r4O : ℤ) ≤ (r4S : ℤ) := by exact_mod_cast hr4_lb
    have hr4_oddZ : (r4O : ℤ) ≤ (r4 : ℤ) := by exact_mod_cast hr4_odd_le
    have hal_eqZ : (al : ℤ) = (r4S : ℤ) - 2 * (r4 : ℤ) - (r4O : ℤ) := by
      have hle : 2 * r4 + r4O ≤ r4S := by linarith only [hr4_lb]
      have h1 : r4S - 2 * r4 - r4O + (2 * r4 + r4O) = r4S := by
        rw [Nat.sub_sub]; exact Nat.sub_add_cancel hle
      have h2 : (al : ℤ) + (2 * (r4 : ℤ) + (r4O : ℤ)) = (r4S : ℤ) := by
        rw [← hal_eq]; exact_mod_cast h1
      linarith only [h2]
    have hK_eq : (K : ℤ) = g + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) + 4 * d - 2 := by
      linarith only [hnZ, hrqZ, hs_splitZ, hr_splitZ]
    have hq_eq : (q : ℤ) = (K : ℤ) + d - (r : ℤ) := by linarith only [hrqZ]
    have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
      have h := Int.ofNat_le.mpr heX_ub; push_cast at h; rwa [hd_cast] at h
    have heXS_sZ : (eXS2 : ℤ) + (eMd : ℤ) + (eEn : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
    have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
      have h := Int.ofNat_le.mpr hDS; push_cast at h; rw [hd_cast] at h
      have hm0 : (0 : ℤ) ≤ (eMd : ℤ) := by positivity
      linarith only [h, heXS_sZ, hm0]
    have hnonR2_dsZ : 2 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ) - d) ≤ (eEn : ℤ) := by
      have h := Int.ofNat_le.mpr hnonR2_ds; push_cast at h; rw [hr_sub_cast, hd_cast, hq_eq] at h; linarith only [h]
    have hnonR2_lbZ : 2 * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eEn : ℤ) := by
      have h := Int.ofNat_le.mpr hnonR2_lb; push_cast at h; rwa [hr_sub_cast] at h
    have heuZ : (eXW : ℤ) + (u : ℤ) = (K : ℤ) + d := by
      have h : (eXW : ℤ) + (u : ℤ) = (k : ℤ) := by exact_mod_cast heXW_u
      linarith only [h]
    have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) ^ 2 + 2 * (eWS : ℤ) := by
      have h : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by exact_mod_cast hMantel
      rw [sq]; exact h
    have heWS_midZ : 2 * (eWS : ℤ) ≤ 2 * (r3m : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) := by
      have h := Int.ofNat_le.mpr heWS_mid; push_cast at h
      have hle : 2 * r4 ≤ 2 * r3m + r4S := by linarith only [hr4_lb]
      rw [Int.ofNat_sub hle] at h; push_cast at h; exact h
    have heXS2_Z : 2 * (r2 : ℤ) * ((K : ℤ) + d) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) ≤
        2 * (eXS2 : ℤ) + (r2 : ℤ) * (8 - 2 * d - 2) := by
      have h := Int.ofNat_le.mpr heXS2_bal; push_cast at h
      rw [hslack_cast, show (k : ℤ) = (K : ℤ) + d by linarith] at h; exact h
    have hM3Z : 2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) ≤
        2 * (eMd : ℤ) + (R3L : ℤ) := by
      have h := Int.ofNat_le.mpr hM3; push_cast at h
      have hrm : (r3m : ℤ) ≤ (r3 : ℤ) := by exact_mod_cast hr3_mid_le
      linarith only [h, hrm]
    have hends_degZ := OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.p1_t2_hends_cast
      K k r2 r3 r4 r4S r4O r3m eEn eMn hKk hr2_gt_2d hr4_lb hr3_mid_le hends_deg
    have hslackZ : (al : ℤ) ≤ 8 - 2 * d - 2 := by
      have h := Int.ofNat_le.mpr hslack; push_cast at h; rw [hd_cast] at h; linarith only [h]
    have hr34Z : 2 * ((r3 : ℤ) + (r4 : ℤ)) + (al : ℤ) ≤ 16 - 4 * d - 4 := by
      have h := Int.ofNat_le.mpr hr34_ub; push_cast at h; rw [hr_sub_cast, hslack_cast] at h; linarith only [h]
    have hd_nat : k - K = 1 ∨ k - K = 2 ∨ k - K = 3 := by clear * - hlt hslack; omega
    rcases hd_nat with hd1 | hd23
    · have hd1Z : d = 1 := by rw [← hd_cast, hd1]; rfl
      have hg_eq : g = (r2 : ℤ) - 2 := by linarith only [hd1Z]
      have hmBu : (r2 : ℤ) - 2 ≤ (mBs : ℤ) + (u : ℤ) := by
        have h := Int.ofNat_le.mpr hmBstar_u; push_cast at h
        rw [Int.ofNat_sub (le_of_lt hr2_gt_2d)] at h; push_cast at h; rw [hd_cast, hd1Z] at h; linarith only [h]
      have hS_bs : 2 * (mBs : ℤ) * ((mBs : ℤ) - 1) ≤ (S_R2 : ℤ) := by
        by_cases hm : 1 ≤ mBs
        · have h := Int.ofNat_le.mpr hS_R2_bs; push_cast [hm] at h; exact h
        · have h0 : mBs = 0 := Nat.eq_zero_of_not_pos hm; rw [h0]; simp
      have hBstar_Z : (1 : ℤ) ≤ (mBs : ℤ) → (al : ℤ) + 2 * (mBs : ℤ) ≤ 6 := by
        intro hm; have h1 := Int.ofNat_le.mpr (hBstar_ub (by exact_mod_cast hm))
        rw [hd1] at h1; push_cast at h1; exact h1
      rw [hd1Z] at hK_eq hslackZ hr34Z heX_ubZ hnonR2_dsZ heuZ heXS2_Z
      exact z7 (K : ℤ) (r : ℤ) (r2 : ℤ) (r3 : ℤ) (r4 : ℤ) (r4S : ℤ) (r4O : ℤ)
        (al : ℤ) (u : ℤ) (r3m : ℤ) (mBs : ℤ) (eXS : ℤ) (eXW : ℤ) (eWS : ℤ)
        (eXS2 : ℤ) (eMd : ℤ) (eEn : ℤ) (R3L : ℤ) (S_R2 : ℤ) (eMn : ℤ)
        (by exact_mod_cast hK15) (by linarith only [hg1, hg_eq]) (by positivity) (by positivity) (by positivity)
        hr4_oddZ hr4_lbZ (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h)) (by exact_mod_cast heven) hal_eqZ
        hr_splitZ (by linarith only [hK_eq, hg_eq]) (by linarith only [hslackZ]) (by linarith only [hr34Z])
        heX_ubZ heXS_sZ hnonR2_dsZ (by exact_mod_cast heW_lb) heuZ heWS_midZ
        (by positivity) (by exact_mod_cast hr3_mid_le) (by positivity) hmBu hBstar_Z hS_bs (by positivity) (by positivity)
        (by linarith only [heXS2_Z]) hM3Z (by have hd1' : (k : ℤ) - (K : ℤ) = 1 := hd1Z; simpa only [hd1', mul_one] using hends_degZ)
    · have hd23Z : d = 2 ∨ d = 3 := hd23.imp (fun h => by rw [← hd_cast, h]; rfl) (fun h => by rw [← hd_cast, h]; rfl)
      exact OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.p1_t2_easy_dpos_wrap
        4 (K : ℤ) d g (q : ℤ) (r : ℤ) (s : ℤ) (r2 : ℤ) (r3 : ℤ) (r4 : ℤ) (r4S : ℤ) (r4O : ℤ)
        (al : ℤ) (r3m : ℤ) (eXS : ℤ) (eXW : ℤ) (eWS : ℤ) (eXS2 : ℤ) (eMd : ℤ) (eEn : ℤ)
        (R3L : ℤ) (S_R2 : ℤ) (eMn : ℤ) (Or.inr ⟨rfl, by exact_mod_cast hK15, hd23Z⟩)
        hg1 (by positivity) (by positivity) (by positivity) hr4_oddZ hr4_lbZ
        (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h)) hal_eqZ
        (by linarith) hr_splitZ hs_splitZ hq_eq (by linarith only [hK_eq])
        (by linarith only [hslackZ]) (by linarith only [hr34Z]) heX_ubZ hDSZ heXS_sZ hnonR2_lbZ
        (by exact_mod_cast heW_lb) heWS_midZ (by positivity) (by exact_mod_cast hr3_mid_le)
        (by positivity) (by positivity) (by positivity) (by positivity)
        hMantelZ (by linarith only [heXS2_Z]) hM3Z hends_degZ
private lemma z15
    (K q r s r2 r3 r4 r4S r4O al
      eXS eXW eWS eWS2 e21 e22 ov mDg
      eXS2 eMd e3e e4e w31 w32 R3L S_R2
      mBs u1 u2 m13 m23 s1 s2 r31 r32 c1 c2 : ℕ)
    (hK15 : 15 ≤ K) (_hr2 : 2 ≤ r) (hrq : r + q = K) (hr2_pos : 1 ≤ r2)
    (hr_split : r2 + r3 + r4 = r) (hs_split : 2 * r2 + 3 * r3 + r4S = s)
    (hr4_zero : r4 = 0 → r4S = 0) (hr4_lb : 4 * r4 + r4O ≤ r4S) (hr4_odd_le : r4O ≤ r4)
    (hal_eq : r4S - 2 * r4 - r4O = al) (heven : (r4S + r4O) % 2 = 0)
    (hn : K + q + s + 3 = 3 * K + 4)
    (heX_ub : eXS + eXW ≤ r * K) (heXW_ub : eXW ≤ 2 * K)
    (hDS : 2 * (q + 1) * r ≤ eXS)
    (heXS_split : eXS2 + eMd + e3e + e4e ≤ eXS)
    (hR34_ds : 2 * (q + 1) * (r3 + r4) ≤ e3e + e4e)
    (heW_lb : 2 * K ≤ eXW + eWS)
    (heWS_cap : eWS ≤ 4 + 2 * r3 + r4S - 2 * r4 + r4O)
    (hu12 : u1 + u2 = 2 * K - eXW) (hu1_le_u2 : u1 ≤ u2)
    (hu2_cap : 2 * u2 ≤ 4 + 2 * r3 + r4S - 2 * r4 + r4O)
    (he21_2 : e21 ≤ 2) (he22_2 : e22 ≤ 2) (heWS2_eq : eWS2 = e21 + e22)
    (hov1 : ov ≤ e21) (hov2 : ov ≤ e22)
    (hm1_le : m13 ≤ r3) (hm1_lb : 2 * u1 ≤ 4 + 2 * m13 + r4S - 2 * r4 + r4O)
    (hm2_le : m23 ≤ r3) (hm2_lb : 2 * u2 ≤ 4 + 2 * m23 + r4S - 2 * r4 + r4O)
    (he21_r40 : r4 = 0 → m13 = r3 → u1 ≤ r3 + e21)
    (he22_r40 : r4 = 0 → m23 = r3 → u2 ≤ r3 + e22)
    (heR3_1a : w31 ≤ r3 + (2 - e21)) (heR3_1b : w31 + 2 * m13 ≤ 3 * r3)
    (heR3_2a : w32 ≤ r3 + (2 - e22)) (heR3_2b : w32 + 2 * m23 ≤ 3 * r3)
    (hminDwG_le : mDg ≤ 2) (hminDwG_mul : r2 * mDg ≤ eWS2)
    (hminDwG_bal : al + 2 * (2 - mDg) ≤ 8)
    (hminDwG_r3 : 2 * (r3 + r4) + al + 4 * (2 - mDg) ≤ 16)
    (hmBstar_lb : r2 ≤ mBs + (2 * K - eXW))
    (hBs_grt : 1 ≤ mBs → 2 * mBs * (4 + al + (r3 + r3 % 2)) + 2 * mBs * mBs ≤ 8 + 2 * mBs * 10)
    (hsloss : R3L + 2 * S_R2 + r2 * (2 * r3 + 2 * al + 8) ≤ 16 * r2 + 4 * eWS2)
    (heXS2_bal : 2 * r2 * K + 4 * r2 + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + 2 * eWS2 + 8 * r2)
    (hM3 : 2 * r3 * K ≤ 2 * eMd + R3L + 4 * r3 + 4 * r3 * r3 + r3 * (r4S + r4O))
    (heXS_R3_bal : 6 * r3 * K + R3L ≤ 2 * (eMd + e3e) + 2 * (w31 + w32) +
        4 * r2 * r3 + 8 * r3 * r3 + r3 * (3 * r4S - r4O))
    (hH1_only : ov < e21 → 2 + al + 2 * max m13 m23 + (if e21 = 2 then 2 else 0) ≤ 8)
    (hH2_only : ov < e22 → 2 + al + 2 * max m13 m23 + (if e22 = 2 then 2 else 0) ≤ 8)
    (hH_ov : 1 ≤ ov → al + 2 * max m13 m23 + (if e21 = 2 ∨ e22 = 2 then 2 else 0) ≤ 8)
    (hR3L_H : (e21 + e22 - ov) * (2 * max m13 m23) ≤ R3L)
    (hs1_le : s1 ≤ r2) (hs2_le : s2 ≤ r2) (hr3s1_le : r31 ≤ r3) (hr3s2_le : r32 ≤ r3)
    (hs1_tot : r2 + r3 ≤ s1 + r31 + 2 * u1) (hs2_tot : r2 + r3 ≤ s2 + r32 + 2 * u2)
    (hs1_lb1 : r2 ≤ s1 + 2 * u1) (hs2_lb1 : r2 ≤ s2 + 2 * u2)
    (hs1_lb2 : 2 * r2 ≤ 2 * s1 + 2 * u1 + 2 * r3 + r4S - 2 * r4 + r4O + 2 * e21)
    (hs2_lb2 : 2 * r2 ≤ 2 * s2 + 2 * u2 + 2 * r3 + r4S - 2 * r4 + r4O + 2 * e22)
    (hs1_indiv : e22 - ov < s1 → min (2 * (r2 - 1)) (2 * m23) + 4 + al ≤ 8)
    (hs2_indiv : e21 - ov < s2 → min (2 * (r2 - 1)) (2 * m13) + 4 + al ≤ 8)
    (hR3L_rep1 : 2 ≤ r2 → r31 * (2 * (r2 - max 1 u2)) ≤ R3L)
    (hR3L_rep2 : 2 ≤ r2 → r32 * (2 * (r2 - max 1 u1)) ≤ R3L)
    (hS_H1 : e21 = 2 → 4 ≤ S_R2) (hS_H2 : e22 = 2 → 4 ≤ S_R2)
    (hS_H12 : e21 = 2 → e22 = 2 → ov < 2 → 8 ≤ S_R2)
    (hc1_le : c1 ≤ s1) (hc2_le : c2 ≤ s2)
    (hS_s1 : ((s1 : ℤ) - (c1 : ℤ)) * ((s1 : ℤ) - (c1 : ℤ) - 2) + 4 * (c1 : ℤ) * (s2 : ℤ) -
        2 * min (c1 : ℤ) (s2 : ℤ) * (min (c1 : ℤ) (s2 : ℤ) + 1) + (if e21 = 2 then 4 else 0) ≤ (S_R2 : ℤ))
    (hS_s2 : ((s2 : ℤ) - (c2 : ℤ)) * ((s2 : ℤ) - (c2 : ℤ) - 2) + 4 * (c2 : ℤ) * (s1 : ℤ) -
        2 * min (c2 : ℤ) (s1 : ℤ) * (min (c2 : ℤ) (s1 : ℤ) + 1) + (if e22 = 2 then 4 else 0) ≤ (S_R2 : ℤ)) :
    False := by
  have hr4_lbZ : 4 * (r4 : ℤ) + (r4O : ℤ) ≤ (r4S : ℤ) := by exact_mod_cast hr4_lb
  have hr4_oddZ : (r4O : ℤ) ≤ (r4 : ℤ) := by exact_mod_cast hr4_odd_le
  have hal_eqZ : (al : ℤ) = (r4S : ℤ) - 2 * (r4 : ℤ) - (r4O : ℤ) := by
    have hle : 2 * r4 + r4O ≤ r4S := by linarith only [hr4_lb]
    have h1 : r4S - 2 * r4 - r4O + (2 * r4 + r4O) = r4S := by
      rw [Nat.sub_sub]; exact Nat.sub_add_cancel hle
    have h2 : (al : ℤ) + (2 * (r4 : ℤ) + (r4O : ℤ)) = (r4S : ℤ) := by
      rw [← hal_eq]; exact_mod_cast h1
    linarith only [h2]
  have hr_splitZ : (r : ℤ) = (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) := by exact_mod_cast hr_split.symm
  have hs_splitZ : (s : ℤ) = 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4S : ℤ) := by exact_mod_cast hs_split.symm
  have hrqZ : (r : ℤ) + (q : ℤ) = (K : ℤ) := by exact_mod_cast hrq
  have hnZ : (K : ℤ) + (q : ℤ) + (s : ℤ) + 3 = 3 * (K : ℤ) + 4 := by exact_mod_cast hn
  have hK_eq : (K : ℤ) = (r2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - (r4 : ℤ) - 1 := by
    linarith only [hnZ, hrqZ, hs_splitZ, hr_splitZ]
  have hq_eq : (q : ℤ) = (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) - 1 := by
    linarith only [hrqZ, hK_eq, hr_splitZ]
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) := by exact_mod_cast heX_ub
  have heXW_ubZ : (eXW : ℤ) ≤ 2 * (K : ℤ) := by exact_mod_cast heXW_ub
  have hmiss_cast : ((2 * K - eXW : ℕ) : ℤ) = 2 * (K : ℤ) - (eXW : ℤ) := by
    rw [Int.ofNat_sub heXW_ub]; push_cast; rfl
  have heWS_capZ : (eWS : ℤ) ≤ 4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) := by
    have h := Int.ofNat_le.mpr heWS_cap
    have hle : 2 * r4 ≤ 4 + 2 * r3 + r4S := by linarith only [hr4_lb]
    rw [Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have heXW_lbZ : 2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ)) ≤ (eXW : ℤ) := by
    have hW : 2 * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by exact_mod_cast heW_lb
    linarith only [hW, heWS_capZ]
  have heXS_sZ : (eXS2 : ℤ) + (eMd : ℤ) + (e3e : ℤ) + (e4e : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
  have hDS_c : 2 * ((q : ℤ) + 1) * (r : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) := by
    have h : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast hDS
    linarith only [h, heX_ubZ]
  have hR34_dsZ : 2 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) ≤ (e3e : ℤ) + (e4e : ℤ) := by exact_mod_cast hR34_ds
  have heXS2_Z : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) ≤
      2 * (eXS2 : ℤ) + 2 * (eWS2 : ℤ) + 8 * (r2 : ℤ) := by exact_mod_cast heXS2_bal
  have hM3Z : 2 * (r3 : ℤ) * ((K : ℤ) - 2 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) ≤
      2 * (eMd : ℤ) + (R3L : ℤ) := by
    have h := Int.ofNat_le.mpr hM3; push_cast at h; linarith only [h]
  have hBM : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 2 * (eWS2 : ℤ) -
      8 * (r2 : ℤ) + 2 * (r3 : ℤ) * ((K : ℤ) - 2 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4S : ℤ) + (r4O : ℤ)) +
      4 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) + 2 * (eXW : ℤ) ≤ 2 * (r : ℤ) * (K : ℤ) := by
    linarith only [heXS2_Z, hM3Z, hR34_dsZ, heXS_sZ, heX_ubZ]
  have hBM_R3L : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) - 2 * (eWS2 : ℤ) -
      8 * (r2 : ℤ) + 4 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) + 2 * (eXW : ℤ) ≤ 2 * (r : ℤ) * (K : ℤ) := by
    have hm0 : (0 : ℤ) ≤ (eMd : ℤ) := by positivity
    linarith only [heXS2_Z, hm0, hR34_dsZ, heXS_sZ, heX_ubZ]
  have hBM0 : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 2 * (eWS2 : ℤ) -
      8 * (r2 : ℤ) + 4 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) + 2 * (eXW : ℤ) ≤ 2 * (r : ℤ) * (K : ℤ) := by
    have hR0 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
    linarith only [hBM_R3L, hR0]
  have heWS2_eqZ : (eWS2 : ℤ) = (e21 : ℤ) + (e22 : ℤ) := by exact_mod_cast heWS2_eq
  have heWS2_4Z : (eWS2 : ℤ) ≤ 4 := by
    have h1 : (e21 : ℤ) ≤ 2 := by exact_mod_cast he21_2
    have h2 : (e22 : ℤ) ≤ 2 := by exact_mod_cast he22_2
    linarith only [heWS2_eqZ, h1, h2]
  have hmd_balZ : (al : ℤ) + 2 * (2 - (mDg : ℤ)) ≤ 8 := by
    have h := Int.ofNat_le.mpr hminDwG_bal; push_cast [hminDwG_le] at h; exact h
  have hmd_r3Z : 2 * ((r3 : ℤ) + (r4 : ℤ)) + (al : ℤ) + 4 * (2 - (mDg : ℤ)) ≤ 16 := by
    have h := Int.ofNat_le.mpr hminDwG_r3; push_cast [hminDwG_le] at h; exact h
  have hslossZ : (R3L : ℤ) + 2 * (S_R2 : ℤ) + (r2 : ℤ) * (2 * (r3 : ℤ) + 2 * (al : ℤ) + 8) ≤
      16 * (r2 : ℤ) + 4 * (eWS2 : ℤ) := by exact_mod_cast hsloss
  have hu12Z : (u1 : ℤ) + (u2 : ℤ) = 2 * (K : ℤ) - (eXW : ℤ) := by
    have h : ((u1 + u2 : ℕ) : ℤ) = ((2 * K - eXW : ℕ) : ℤ) := congrArg _ hu12
    push_cast at h; rwa [hmiss_cast] at h
  have hu2_capZ : 2 * (u2 : ℤ) ≤ 4 + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) := by
    have h := Int.ofNat_le.mpr hu2_cap
    have hle : 2 * r4 ≤ 4 + 2 * r3 + r4S := by linarith only [hr4_lb]
    rw [Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hm1_lbZ : 2 * (u1 : ℤ) ≤ 4 + 2 * (m13 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) := by
    have h := Int.ofNat_le.mpr hm1_lb
    have hle : 2 * r4 ≤ 4 + 2 * m13 + r4S := by linarith only [hr4_lb]
    rw [Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hm2_lbZ : 2 * (u2 : ℤ) ≤ 4 + 2 * (m23 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) := by
    have h := Int.ofNat_le.mpr hm2_lb
    have hle : 2 * r4 ≤ 4 + 2 * m23 + r4S := by linarith only [hr4_lb]
    rw [Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hR3_H_Z : ((e21 : ℤ) + (e22 : ℤ) - (ov : ℤ)) * (2 * max (m13 : ℤ) (m23 : ℤ)) ≤ (R3L : ℤ) := by
    have h := Int.ofNat_le.mpr hR3L_H
    have hle : ov ≤ e21 + e22 := by linarith only [hov1]
    rw [Nat.cast_mul, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hBM_R3base : r4 = 0 → 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) - 2 * (eWS2 : ℤ) -
      8 * (r2 : ℤ) +
      (6 * (r3 : ℤ) * (K : ℤ) + (R3L : ℤ) - 2 * ((w31 : ℤ) + (w32 : ℤ)) - 4 * (r2 : ℤ) * (r3 : ℤ) -
        8 * (r3 : ℤ) * (r3 : ℤ)) + 2 * (eXW : ℤ) ≤ 2 * ((r2 : ℤ) + (r3 : ℤ)) * (K : ℤ) := by
    intro hr40
    have hr4s0 : r4S = 0 := hr4_zero hr40
    have hr4o0 : r4O = 0 := Nat.eq_zero_of_le_zero (hr40 ▸ hr4_odd_le)
    have hR3Z : 6 * (r3 : ℤ) * (K : ℤ) + (R3L : ℤ) ≤ 2 * ((eMd : ℤ) + (e3e : ℤ)) +
        2 * ((w31 : ℤ) + (w32 : ℤ)) + 4 * (r2 : ℤ) * (r3 : ℤ) + 8 * (r3 : ℤ) * (r3 : ℤ) := by
      have h := Int.ofNat_le.mpr heXS_R3_bal
      rw [hr4s0, hr4o0] at h; push_cast at h; linarith only [h]
    have hal0 : (al : ℤ) = 0 := by
      have : (r4 : ℤ) = 0 := by exact_mod_cast hr40
      have : (r4S : ℤ) = 0 := by exact_mod_cast hr4s0
      have : (r4O : ℤ) = 0 := by exact_mod_cast hr4o0
      linarith only [hal_eqZ, ‹(r4 : ℤ) = 0›, ‹(r4S : ℤ) = 0›, ‹(r4O : ℤ) = 0›]
    have hr_sub : (r : ℤ) = (r2 : ℤ) + (r3 : ℤ) := by
      have : (r4 : ℤ) = 0 := by exact_mod_cast hr40
      linarith only [hr_splitZ, this]
    have he40 : (0 : ℤ) ≤ (e4e : ℤ) := by positivity
    rw [hal0] at heXS2_Z; rw [hr_sub] at heX_ubZ
    linarith only [heXS2_Z, hR3Z, heXS_sZ, heX_ubZ, he40]
  have hmBs_lbZ : (r2 : ℤ) ≤ (mBs : ℤ) + (2 * (K : ℤ) - (eXW : ℤ)) := by
    have h := Int.ofNat_le.mpr hmBstar_lb; push_cast at h; rwa [hmiss_cast] at h
  have hrep1Z : (2 : ℤ) ≤ (r2 : ℤ) → (r31 : ℤ) * (2 * ((r2 : ℤ) - max 1 (u2 : ℤ))) ≤ (R3L : ℤ) := by
    intro h2
    have h := Int.ofNat_le.mpr (hR3L_rep1 (by exact_mod_cast h2))
    by_cases hle : max 1 u2 ≤ r2
    · rw [Nat.cast_mul, Nat.cast_mul, Int.ofNat_sub hle] at h; push_cast at h; exact h
    · have hneg : (r2 : ℤ) - max 1 (u2 : ℤ) ≤ 0 := by
        have h1 : (r2 : ℤ) < max 1 (u2 : ℤ) := by exact_mod_cast Nat.lt_of_not_ge hle
        linarith only [h1]
      have h0 : (0 : ℤ) ≤ (r31 : ℤ) := by positivity
      have hR0 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
      nlinarith only [hneg, h0, hR0]
  have hrep2Z : (2 : ℤ) ≤ (r2 : ℤ) → (r32 : ℤ) * (2 * ((r2 : ℤ) - max 1 (u1 : ℤ))) ≤ (R3L : ℤ) := by
    intro h2
    have h := Int.ofNat_le.mpr (hR3L_rep2 (by exact_mod_cast h2))
    by_cases hle : max 1 u1 ≤ r2
    · rw [Nat.cast_mul, Nat.cast_mul, Int.ofNat_sub hle] at h; push_cast at h; exact h
    · have hneg : (r2 : ℤ) - max 1 (u1 : ℤ) ≤ 0 := by
        have h1 : (r2 : ℤ) < max 1 (u1 : ℤ) := by exact_mod_cast Nat.lt_of_not_ge hle
        linarith only [h1]
      have h0 : (0 : ℤ) ≤ (r32 : ℤ) := by positivity
      have hR0 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
      nlinarith only [hneg, h0, hR0]
  have heR3_1aZ : (w31 : ℤ) ≤ (r3 : ℤ) + (2 - (e21 : ℤ)) := by
    have h := Int.ofNat_le.mpr heR3_1a; rw [Nat.cast_add, Int.ofNat_sub he21_2] at h; push_cast at h; exact h
  have heR3_1bZ : (w31 : ℤ) ≤ 3 * (r3 : ℤ) - 2 * (m13 : ℤ) := by
    have h : (w31 : ℤ) + 2 * (m13 : ℤ) ≤ 3 * (r3 : ℤ) := by exact_mod_cast heR3_1b
    linarith only [h]
  have heR3_2aZ : (w32 : ℤ) ≤ (r3 : ℤ) + (2 - (e22 : ℤ)) := by
    have h := Int.ofNat_le.mpr heR3_2a; rw [Nat.cast_add, Int.ofNat_sub he22_2] at h; push_cast at h; exact h
  have heR3_2bZ : (w32 : ℤ) ≤ 3 * (r3 : ℤ) - 2 * (m23 : ℤ) := by
    have h : (w32 : ℤ) + 2 * (m23 : ℤ) ≤ 3 * (r3 : ℤ) := by exact_mod_cast heR3_2b
    linarith only [h]
  rw [hq_eq, hr_splitZ] at hDS_c hBM hBM_R3L hBM0
  rw [hal_eqZ] at hmd_balZ hmd_r3Z hslossZ hBM hBM_R3L hBM0
  have hfilt := z9 (K : ℤ) (r2 : ℤ) (r3 : ℤ) (r4 : ℤ) (r4S : ℤ) (r4O : ℤ)
    (eXW : ℤ) (eWS2 : ℤ) (e21 : ℤ) (e22 : ℤ) (mDg : ℤ) (mBs : ℤ) (S_R2 : ℤ)
    (by exact_mod_cast hK15) (by exact_mod_cast hr2_pos) (by positivity) (by positivity)
    (by positivity) hr4_oddZ hr4_lbZ (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h))
    (by exact_mod_cast heven) (by linarith only [hK_eq]) (by positivity) heXW_ubZ heXW_lbZ
    (by exact_mod_cast he21_2) (by exact_mod_cast he22_2) heWS2_eqZ (by positivity) heWS2_4Z
    (by positivity) (by exact_mod_cast hminDwG_le) (by exact_mod_cast hminDwG_mul)
    (by linarith only [hmd_balZ]) (by linarith only [hmd_r3Z])
    (by positivity) hmBs_lbZ
    (fun h => by
      have hm1 : 1 ≤ mBs := by exact_mod_cast h
      have hbZ : 2 * (mBs : ℤ) * (4 + (al : ℤ) + ((r3 : ℤ) + (r3 : ℤ) % 2)) + 2 * (mBs : ℤ) * (mBs : ℤ) ≤
          8 + 2 * (mBs : ℤ) * 10 := by exact_mod_cast hBs_grt hm1
      rw [hal_eqZ] at hbZ; exact hbZ)
    (by positivity)
    (fun h => by exact_mod_cast hS_H1 (by exact_mod_cast h))
    (fun h => by exact_mod_cast hS_H2 (by exact_mod_cast h))
    (by have hR0 : (0 : ℤ) ≤ (R3L : ℤ) := (by positivity); linarith only [hslossZ, hR0])
    (by linarith only [hDS_c]) (by linarith only [hBM]) (by linarith only [hBM0])
  have hs1_lb2Z : 2 * (r2 : ℤ) ≤ 2 * (s1 : ℤ) + 2 * (u1 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) + 2 * (e21 : ℤ) := by
    have h := Int.ofNat_le.mpr hs1_lb2
    have hle : 2 * r4 ≤ 2 * s1 + 2 * u1 + 2 * r3 + r4S := by linarith only [hr4_lb]
    rw [Nat.cast_add, Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hs2_lb2Z : 2 * (r2 : ℤ) ≤ 2 * (s2 : ℤ) + 2 * (u2 : ℤ) + 2 * (r3 : ℤ) + (r4S : ℤ) - 2 * (r4 : ℤ) + (r4O : ℤ) + 2 * (e22 : ℤ) := by
    have h := Int.ofNat_le.mpr hs2_lb2
    have hle : 2 * r4 ≤ 2 * s2 + 2 * u2 + 2 * r3 + r4S := by linarith only [hr4_lb]
    rw [Nat.cast_add, Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hs1_indZ : (e22 : ℤ) - (ov : ℤ) < (s1 : ℤ) → min (2 * ((r2 : ℤ) - 1)) (2 * (m23 : ℤ)) + 4 + (al : ℤ) ≤ 8 := by
    intro hlt
    have hltn : e22 - ov < s1 := by
      have : ((e22 - ov : ℕ) : ℤ) < (s1 : ℤ) := by rw [Int.ofNat_sub hov2]; exact hlt
      exact_mod_cast this
    have h := Int.ofNat_le.mpr (hs1_indiv hltn)
    push_cast [hr2_pos] at h; exact h
  have hs2_indZ : (e21 : ℤ) - (ov : ℤ) < (s2 : ℤ) → min (2 * ((r2 : ℤ) - 1)) (2 * (m13 : ℤ)) + 4 + (al : ℤ) ≤ 8 := by
    intro hlt
    have hltn : e21 - ov < s2 := by
      have : ((e21 - ov : ℕ) : ℤ) < (s2 : ℤ) := by rw [Int.ofNat_sub hov1]; exact hlt
      exact_mod_cast this
    have h := Int.ofNat_le.mpr (hs2_indiv hltn)
    push_cast [hr2_pos] at h; exact h
  have hS_s1Z : ((s1 : ℤ) - (c1 : ℤ)) * ((s1 : ℤ) - (c1 : ℤ) - 2) + 4 * (c1 : ℤ) * (s2 : ℤ) -
      2 * min (c1 : ℤ) (s2 : ℤ) * (min (c1 : ℤ) (s2 : ℤ) + 1) + (if (e21 : ℤ) = 2 then 4 else 0) ≤ (S_R2 : ℤ) := by
    by_cases he : e21 = 2
    · simpa only [he, Nat.cast_ofNat, ite_true] using hS_s1
    · have heZ : (e21 : ℤ) ≠ 2 := fun h => he (by exact_mod_cast h)
      simpa only [he, heZ, ite_false] using hS_s1
  have hS_s2Z : ((s2 : ℤ) - (c2 : ℤ)) * ((s2 : ℤ) - (c2 : ℤ) - 2) + 4 * (c2 : ℤ) * (s1 : ℤ) -
      2 * min (c2 : ℤ) (s1 : ℤ) * (min (c2 : ℤ) (s1 : ℤ) + 1) + (if (e22 : ℤ) = 2 then 4 else 0) ≤ (S_R2 : ℤ) := by
    by_cases he : e22 = 2
    · simpa only [he, Nat.cast_ofNat, ite_true] using hS_s2
    · have heZ : (e22 : ℤ) ≠ 2 := fun h => he (by exact_mod_cast h)
      simpa only [he, heZ, ite_false] using hS_s2
  rcases hfilt with ⟨hr4_1, hr4_case, hr3_2, hK_23⟩ | ⟨hr4_0, hr4s_0, hr4o_0, hr3_c, hK_27⟩
  · have hal2 : (al : ℤ) = 2 := by
      rcases hr4_case with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith only [hal_eqZ, hr4_1, h1, h2]
    rw [hr4_1] at hK_eq hu2_capZ hm1_lbZ hm2_lbZ hs1_lb2Z hs2_lb2Z hBM hBM_R3L
    exact z10 (K : ℤ) (r2 : ℤ) (r3 : ℤ) (r4S : ℤ) (r4O : ℤ)
      (eXW : ℤ) (eWS2 : ℤ) (e21 : ℤ) (e22 : ℤ) (ov : ℤ) (u1 : ℤ) (u2 : ℤ)
      (m13 : ℤ) (m23 : ℤ) (s1 : ℤ) (s2 : ℤ) (r31 : ℤ) (r32 : ℤ) (c1 : ℤ) (c2 : ℤ) (R3L : ℤ) (S_R2 : ℤ)
      (by exact_mod_cast hK15) hK_23 (by exact_mod_cast hr2_pos) (by positivity) hr3_2 hr4_case
      (by linarith only [hK_eq]) heXW_ubZ hu12Z (by positivity) (by exact_mod_cast hu1_le_u2)
      (by linarith only [hu2_capZ]) (by positivity) (by exact_mod_cast he21_2)
      (by positivity) (by exact_mod_cast he22_2) heWS2_eqZ
      (by positivity) (by exact_mod_cast hov1) (by exact_mod_cast hov2)
      (by positivity) (by exact_mod_cast hm1_le) (by linarith only [hm1_lbZ])
      (by positivity) (by exact_mod_cast hm2_le) (by linarith only [hm2_lbZ])
      (by positivity) (by exact_mod_cast hs1_le) (by positivity) (by exact_mod_cast hs2_le)
      (by positivity) (by exact_mod_cast hr3s1_le) (by positivity) (by exact_mod_cast hr3s2_le)
      (by exact_mod_cast hs1_tot) (by exact_mod_cast hs2_tot)
      (by exact_mod_cast hs1_lb1) (by exact_mod_cast hs2_lb1)
      (by linarith only [hs1_lb2Z]) (by linarith only [hs2_lb2Z])
      (fun h => by linarith only [hs1_indZ h, hal2]) (fun h => by linarith only [hs2_indZ h, hal2])
      (by positivity) (by positivity) (by rw [← hal_eqZ, hal2] at hslossZ; linarith only [hslossZ])
      (fun h => by
        have hlt : ov < e21 := by exact_mod_cast h
        have h1 := Int.ofNat_le.mpr (hH1_only hlt); push_cast at h1
        by_cases he : e21 = 2
        · simp only [he, Nat.cast_ofNat, ite_true] at h1 ⊢; linarith only [h1, hal2]
        · have heZ : (e21 : ℤ) ≠ 2 := fun h' => he (by exact_mod_cast h')
          simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal2])
      (fun h => by
        have hlt : ov < e22 := by exact_mod_cast h
        have h1 := Int.ofNat_le.mpr (hH2_only hlt); push_cast at h1
        by_cases he : e22 = 2
        · simp only [he, Nat.cast_ofNat, ite_true] at h1 ⊢; linarith only [h1, hal2]
        · have heZ : (e22 : ℤ) ≠ 2 := fun h' => he (by exact_mod_cast h')
          simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal2])
      (fun h => by
        have h1n : 1 ≤ ov := by exact_mod_cast h
        have h1 := Int.ofNat_le.mpr (hH_ov h1n); push_cast at h1
        by_cases he : e21 = 2 ∨ e22 = 2
        · have heZ : (e21 : ℤ) = 2 ∨ (e22 : ℤ) = 2 := he.imp (fun x => by exact_mod_cast x) (fun x => by exact_mod_cast x)
          simp only [he, heZ, ite_true] at h1 ⊢; linarith only [h1, hal2]
        · have heZ : ¬ ((e21 : ℤ) = 2 ∨ (e22 : ℤ) = 2) := fun h' => he (h'.imp (fun x => by exact_mod_cast x) (fun x => by exact_mod_cast x))
          simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal2])
      hR3_H_Z hrep1Z hrep2Z
      (fun h => by exact_mod_cast hS_H1 (by exact_mod_cast h))
      (fun h => by exact_mod_cast hS_H2 (by exact_mod_cast h))
      (fun h1 h2 h3 => by exact_mod_cast hS_H12 (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3))
      (by positivity) (by exact_mod_cast hc1_le) (by positivity) (by exact_mod_cast hc2_le)
      hS_s1Z hS_s2Z
      (by rw [show (r4S : ℤ) - 2 * 1 - (r4O : ℤ) = 2 by linarith only [hal_eqZ, hal2, hr4_1]] at hBM; linarith only [hBM])
      (by rw [show (r4S : ℤ) - 2 * 1 - (r4O : ℤ) = 2 by linarith only [hal_eqZ, hal2, hr4_1]] at hBM_R3L; linarith only [hBM_R3L])
  · have hr4_0n : r4 = 0 := by exact_mod_cast hr4_0
    have hR3b := hBM_R3base hr4_0n
    have hal0 : (al : ℤ) = 0 := by linarith only [hal_eqZ, hr4_0, hr4s_0, hr4o_0]
    rw [hr4_0, hr4s_0] at hK_eq
    rw [hr4_0, hr4s_0, hr4o_0] at hu2_capZ hm1_lbZ hm2_lbZ hs1_lb2Z hs2_lb2Z hslossZ hBM hBM_R3L
    exact z11 (K : ℤ) (r2 : ℤ) (r3 : ℤ) (eXW : ℤ) (eWS2 : ℤ) (e21 : ℤ) (e22 : ℤ)
      (ov : ℤ) (u1 : ℤ) (u2 : ℤ) (m13 : ℤ) (m23 : ℤ) (w31 : ℤ) (w32 : ℤ)
      (s1 : ℤ) (s2 : ℤ) (r31 : ℤ) (r32 : ℤ) (c1 : ℤ) (c2 : ℤ) (R3L : ℤ) (S_R2 : ℤ)
      (by exact_mod_cast hK15) hK_27 (by exact_mod_cast hr2_pos) hr3_c (by linarith only [hK_eq])
      heXW_ubZ hu12Z (by positivity) (by exact_mod_cast hu1_le_u2) (by linarith only [hu2_capZ])
      (by positivity) (by exact_mod_cast he21_2) (by positivity) (by exact_mod_cast he22_2) heWS2_eqZ
      (by positivity) (by exact_mod_cast hov1) (by exact_mod_cast hov2)
      (by positivity) (by exact_mod_cast hm1_le) (by linarith only [hm1_lbZ])
      (by positivity) (by exact_mod_cast hm2_le) (by linarith only [hm2_lbZ])
      (fun h => by exact_mod_cast he21_r40 hr4_0n (by exact_mod_cast h))
      (fun h => by exact_mod_cast he22_r40 hr4_0n (by exact_mod_cast h))
      heR3_1aZ heR3_1bZ heR3_2aZ heR3_2bZ
      (by positivity) (by exact_mod_cast hs1_le) (by positivity) (by exact_mod_cast hs2_le)
      (by positivity) (by exact_mod_cast hr3s1_le) (by positivity) (by exact_mod_cast hr3s2_le)
      (by exact_mod_cast hs1_tot) (by exact_mod_cast hs2_tot)
      (by exact_mod_cast hs1_lb1) (by exact_mod_cast hs2_lb1)
      (by linarith only [hs1_lb2Z]) (by linarith only [hs2_lb2Z])
      (fun h => by linarith only [hs1_indZ h, hal0]) (fun h => by linarith only [hs2_indZ h, hal0])
      (by positivity) (by positivity) (by linarith only [hslossZ])
      (fun h => by
        have hlt : ov < e21 := by exact_mod_cast h
        have h1 := Int.ofNat_le.mpr (hH1_only hlt); push_cast at h1
        by_cases he : e21 = 2
        · simp only [he, Nat.cast_ofNat, ite_true] at h1 ⊢; linarith only [h1, hal0]
        · have heZ : (e21 : ℤ) ≠ 2 := fun h' => he (by exact_mod_cast h')
          simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal0])
      (fun h => by
        have hlt : ov < e22 := by exact_mod_cast h
        have h1 := Int.ofNat_le.mpr (hH2_only hlt); push_cast at h1
        by_cases he : e22 = 2
        · simp only [he, Nat.cast_ofNat, ite_true] at h1 ⊢; linarith only [h1, hal0]
        · have heZ : (e22 : ℤ) ≠ 2 := fun h' => he (by exact_mod_cast h')
          simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal0])
      (fun h => by
        have h1n : 1 ≤ ov := by exact_mod_cast h
        have h1 := Int.ofNat_le.mpr (hH_ov h1n); push_cast at h1
        by_cases he : e21 = 2 ∨ e22 = 2
        · have heZ : (e21 : ℤ) = 2 ∨ (e22 : ℤ) = 2 := he.imp (fun x => by exact_mod_cast x) (fun x => by exact_mod_cast x)
          simp only [he, heZ, ite_true] at h1 ⊢; linarith only [h1, hal0]
        · have heZ : ¬ ((e21 : ℤ) = 2 ∨ (e22 : ℤ) = 2) := fun h' => he (h'.imp (fun x => by exact_mod_cast x) (fun x => by exact_mod_cast x))
          simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal0])
      hR3_H_Z hrep1Z hrep2Z
      (fun h => by exact_mod_cast hS_H1 (by exact_mod_cast h))
      (fun h => by exact_mod_cast hS_H2 (by exact_mod_cast h))
      (fun h1 h2 h3 => by exact_mod_cast hS_H12 (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3))
      (by positivity) (by exact_mod_cast hc1_le) (by positivity) (by exact_mod_cast hc2_le)
      hS_s1Z hS_s2Z (by linarith only [hBM]) (by linarith only [hBM_R3L])
      (by linarith only [hR3b])
section
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
private def SP (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj
private def SC (G : SimpleGraph V) (C : List V) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
    ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h)
omit [Fintype V] [DecidableEq V] in
private theorem isChain_reverse {L : List V} (h : L.IsChain G.Adj) :
    L.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun _ _ hab => hab.symm)
omit [Fintype V] [DecidableEq V] in
private theorem isChain_append_of_adj {P Q : List V}
    (hP : P.IsChain G.Adj) (hQ : Q.IsChain G.Adj)
    (hPne : P ≠ []) (hQne : Q ≠ [])
    (hadj : G.Adj (P.getLast hPne) (Q.head hQne)) :
    (P ++ Q).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨hP, hQ, fun a ha b hb => ?_⟩
  rw [List.getLast?_eq_some_getLast hPne] at ha
  rw [List.head?_eq_some_head hQne] at hb
  cases ha; cases hb; exact hadj
omit [Fintype V] [DecidableEq V] in
private theorem isChain_adj_getElem {L : List V} (h : L.IsChain G.Adj)
    {i : ℕ} (hi : i + 1 < L.length) :
    G.Adj L[i] L[i + 1] :=
  List.isChain_iff_getElem.mp h i hi
omit [Fintype V] [DecidableEq V] in
private theorem isSimpleCycle_adj_mod {C : List V} (hC : SC G C) (i : ℕ) :
    G.Adj (C[i % C.length]'(Nat.mod_lt i (by have := hC.1; omega)))
      (C[(i + 1) % C.length]'(Nat.mod_lt (i + 1) (by have := hC.1; omega))) := by
  have hc : 3 ≤ C.length := hC.1
  let r := i % C.length
  have hr : r < C.length := Nat.mod_lt i (by omega)
  by_cases hlast : r + 1 < C.length
  · have hmod : (i + 1) % C.length = r + 1 := by
      have h1 : (i + 1) % C.length = (i % C.length + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < C.length)]
      rw [h1, Nat.mod_eq_of_lt hlast]
    have hadj := isChain_adj_getElem hC.2.2.1 hlast
    simpa [r, hmod] using hadj
  · have hr_eq : r = C.length - 1 := by omega
    have hmod : (i + 1) % C.length = 0 := by
      have h1 : (i + 1) % C.length = (i % C.length + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < C.length)]
      rw [h1]
      change (r + 1) % C.length = 0
      rw [hr_eq, Nat.sub_add_cancel (by omega), Nat.mod_self]
    obtain ⟨hne, hcl⟩ := hC.2.2.2
    have hgl : C.getLast hne = C[C.length - 1]'(by omega) := List.getLast_eq_getElem hne
    have hhd : C.head hne = C[0]'(by omega) := List.head_eq_getElem_zero hne
    rw [hgl, hhd] at hcl
    have h1 : C[i % C.length]'(Nat.mod_lt i (by omega)) = C[C.length - 1]'(by omega) := by
      congr 1
    have h2 : C[(i + 1) % C.length]'(Nat.mod_lt (i + 1) (by omega)) = C[0]'(by omega) := by
      congr 1
    rw [h1, h2]
    exact hcl
private lemma z16 : ∀ (L : ℕ) (A : Finset (Fin L)),
    (∀ a b : Fin L, a.val + 1 = b.val → ¬ (a ∈ A ∧ b ∈ A)) →
    2 * A.card ≤ L + L % 2 := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro A hA
    by_cases hL2 : L < 2
    · by_cases hL0 : L = 0
      · subst hL0; have : A = ∅ := eq_empty_of_isEmpty A; simp [this]
      · have hL1 : L = 1 := by omega
        subst hL1
        have hle : A.card ≤ Fintype.card (Fin 1) := card_le_univ A
        simp at hle; omega
    · let L' := L - 2
      let f : Fin L' → Fin L := fun i => ⟨i.val, by omega⟩
      have hf : Function.Injective f := fun a b h => Fin.ext (congrArg (fun x : Fin L => x.val) h)
      let A' : Finset (Fin L') := univ.filter (fun i => f i ∈ A)
      have hA' : ∀ a b : Fin L', a.val + 1 = b.val → ¬ (a ∈ A' ∧ b ∈ A') := by
        intro a b hab ⟨ha, hb⟩
        exact hA (f a) (f b) hab ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
      have hih := ih L' (by omega) A' hA'
      let x0 : Fin L := ⟨L', by omega⟩
      let x1 : Fin L := ⟨L' + 1, by omega⟩
      have hnotboth : ¬ (x0 ∈ A ∧ x1 ∈ A) := hA x0 x1 rfl
      have hcard_le : A.card ≤ A'.card + 1 := by
        have hsub : A ⊆ A'.image f ∪ (if x0 ∈ A then {x0} else if x1 ∈ A then {x1} else ∅) := by
          intro a ha
          by_cases hlt : a.val < L'
          · exact mem_union_left _ (mem_image.mpr ⟨⟨a.val, hlt⟩,
              mem_filter.mpr ⟨mem_univ _, by simpa [f] using ha⟩, Fin.ext rfl⟩)
          · apply mem_union_right
            by_cases hx0 : a = x0
            · subst hx0; simp [ha]
            · have hx1 : a = x1 := Fin.ext (by
                have ha_lt := a.isLt
                have hne : a.val ≠ L' := fun e => hx0 (Fin.ext e)
                dsimp only [x1]; omega)
              subst hx1
              have hx0_not : x0 ∉ A := fun h => hnotboth ⟨h, ha⟩
              simp [hx0_not, ha]
        have h1 := card_le_card hsub
        have h2 : (A'.image f ∪ (if x0 ∈ A then {x0} else if x1 ∈ A then {x1} else ∅)).card ≤
            (A'.image f).card + (if x0 ∈ A then ({x0} : Finset (Fin L)) else if x1 ∈ A then {x1} else ∅).card :=
          card_union_le _ _
        rw [card_image_of_injective _ hf] at h2
        have h3 : (if x0 ∈ A then ({x0} : Finset (Fin L)) else if x1 ∈ A then {x1} else ∅).card ≤ 1 := by
          split_ifs <;> simp
        omega
      have hmod : L % 2 = L' % 2 := by
        have : L = L' + 2 := by omega
        rw [this, Nat.add_mod_right]
      omega
omit [Fintype V] [DecidableEq V] in
private theorem walk_of_chain_aux : ∀ (a : V) (t : List V),
    (a :: t).IsChain G.Adj →
    ∃ p : G.Walk a ((a :: t).getLast (List.cons_ne_nil a t)), p.support = a :: t
  | a, [], _ => ⟨Walk.nil, rfl⟩
  | a, b :: t, hch => by
    have hab : G.Adj a b := (List.isChain_cons_cons.mp hch).1
    have hch' : (b :: t).IsChain G.Adj := (List.isChain_cons_cons.mp hch).2
    obtain ⟨p, hp⟩ := walk_of_chain_aux b t hch'
    refine ⟨Walk.cons hab (p.copy rfl (List.getLast_cons (List.cons_ne_nil b t)).symm), ?_⟩
    rw [Walk.support_cons, Walk.support_copy, hp]
omit [Fintype V] [DecidableEq V] in
private theorem walk_of_chain : ∀ (L : List V) (hne : L ≠ []),
    L.IsChain G.Adj →
    ∃ p : G.Walk (L.head hne) (L.getLast hne), p.support = L
  | [], hne, _ => (hne rfl).elim
  | a :: t, _, hch => walk_of_chain_aux a t hch
private theorem hamiltonian_of_list_chain (L : List V)
    (hL : SP G L) (hlen : L.length = Fintype.card V) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨hne, hnodup, hch⟩ := hL
  obtain ⟨p, hp⟩ := walk_of_chain L hne hch
  refine ⟨L.head hne, L.getLast hne, p, fun v => ?_⟩
  rw [hp]
  have hmem : v ∈ L := by
    have hsub : L.toFinset ⊆ univ := subset_univ _
    have hcard : L.toFinset.card = (univ : Finset V).card := by
      rw [List.toFinset_card_of_nodup hnodup, hlen, card_univ]
    have heq : L.toFinset = univ := eq_of_subset_of_card_le hsub (by omega)
    exact List.mem_toFinset.mp (heq.symm ▸ mem_univ v)
  exact List.count_eq_one_of_mem hnodup hmem
private def cP (c i : ℕ) : ℕ := (i + c - 1) % c
private def cN (c i : ℕ) : ℕ := (i + 1) % c
private lemma z17 {c i : ℕ} (hc : 0 < c) : cP c i < c := Nat.mod_lt _ hc
private lemma z18 {c i : ℕ} (hc : 0 < c) : cN c i < c := Nat.mod_lt _ hc
private lemma z19 {c i : ℕ} (hc : 1 ≤ c) (hi : i < c) :
    cP c (cN c i) = i := by
  unfold cP cN
  by_cases h : i + 1 < c
  · rw [Nat.mod_eq_of_lt h]
    have : i + 1 + c - 1 = i + c := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have : i + 1 = c := by omega
    rw [this, Nat.mod_self]
    have h2 : 0 + c - 1 = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]
private lemma z20 {c i : ℕ} (hc : 1 ≤ c) (hi : i < c) :
    cN c (cP c i) = i := by
  unfold cP cN
  by_cases h : i = 0
  · subst h
    have : 0 + c - 1 = c - 1 := by omega
    rw [this, Nat.mod_eq_of_lt (by omega : c - 1 < c)]
    have h2 : c - 1 + 1 = c := by omega
    rw [h2, Nat.mod_self]
  · have : i + c - 1 = (i - 1) + c := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < c)]
    have h2 : i - 1 + 1 = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]
private lemma z21 {c i j : ℕ} (hc : 1 ≤ c) (hi : i < c) (hj : j < c)
    (h : cN c i = cN c j) : i = j := by
  have h1 := z19 hc hi
  have h2 := z19 hc hj
  rw [← h1, ← h2, h]
private lemma z22 {c p q : ℕ} (hp : p < c) (hq : q < c) :
    (p + (q + c - p) % c) % c = q := by
  by_cases hle : p ≤ q
  · have hmod : (q + c - p) % c = q - p := by
      have : q + c - p = (q - p) + c := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have : p + (q - p) = q := by omega
    rw [this, Nat.mod_eq_of_lt hq]
  · have hmod : (q + c - p) % c = q + c - p := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have : p + (q + c - p) = q + c := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hq]
private lemma z23 {c i m p : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) (hp : p < c)
    (him : (i + m) % c = p) : (i + (m - 1)) % c = cP c p := by
  apply z21 hc (Nat.mod_lt _ (by omega)) (z17 (by omega))
  rw [z20 hc hp]
  unfold cN
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : i + (m - 1) + 1 = i + m := by omega
  rw [this, him]
private lemma z24 {c i m p : ℕ} (hp : p < c)
    (him : (i + m) % c = p) : (i + (m + 1)) % c = cN c p := by
  unfold cN
  calc (i + (m + 1)) % c = ((i + m) % c + 1 % c) % c := by
        rw [← Nat.add_mod, Nat.add_assoc]
    _ = (p % c + 1 % c) % c := by rw [him, Nat.mod_eq_of_lt hp]
    _ = (p + 1) % c := (Nat.add_mod p 1 c).symm
private def cA (C : List V) (i : ℕ) : List V := C.drop i ++ C.take i
omit [Fintype V] [DecidableEq V] in
private lemma z25 {C : List V} {i : ℕ} (hi : i ≤ C.length) :
    (cA C i).length = C.length := by
  simp only [cA, List.length_append, List.length_drop, List.length_take]
  omega
omit [Fintype V] [DecidableEq V] in
private lemma z26 {C : List V} {i : ℕ} {z : V} :
    z ∈ cA C i ↔ z ∈ C := by
  simp only [cA, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    rw [← List.take_append_drop i C, List.mem_append] at h
    exact h.symm
omit [Fintype V] [DecidableEq V] in
private lemma z27 {C : List V} (hnd : C.Nodup) (i : ℕ) :
    (cA C i).Nodup := by
  have h1 : (C.take i ++ C.drop i).Nodup := by rw [List.take_append_drop]; exact hnd
  rw [List.nodup_append] at h1
  rw [cA, List.nodup_append]
  exact ⟨h1.2.1, h1.1, fun a ha b hb => (h1.2.2 b hb a ha).symm⟩
omit [Fintype V] [DecidableEq V] in
private lemma z28 {C : List V} (hC : SC G C) {i : ℕ}
    (hi : i < C.length) : SP G (cA C i) := by
  have hlen : (cA C i).length = C.length := z25 (by omega)
  have hne : cA C i ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  refine ⟨hne, z27 hC.2.1 i, ?_⟩
  by_cases hi0 : i = 0
  · subst hi0; simp [cA]; exact hC.2.2.1
  · have hdne : C.drop i ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_drop, List.length_nil] at this; omega
    have htne : C.take i ≠ [] := by
      intro h; have := congrArg List.length h
      simp only [List.length_take, List.length_nil] at this; omega
    apply isChain_append_of_adj (hC.2.2.1.drop i) (hC.2.2.1.take i) hdne htne
    have h1 : (C.drop i).getLast hdne = C.getLast hC.2.2.2.1 := by simp [List.getLast_drop]
    have h2 : (C.take i).head htne = C.head hC.2.2.2.1 := by
      rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero]; simp
    rw [h1, h2]; exact hC.2.2.2.2
omit [Fintype V] [DecidableEq V] in
private lemma z29 {C : List V} {i m : ℕ} (hi : i < C.length) (hm : m < C.length) :
    (cA C i)[m]'(by rw [z25 (by omega)]; exact hm) =
      C[(i + m) % C.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [cA]
  by_cases h : m < C.length - i
  · rw [List.getElem_append_left (by simp only [List.length_drop]; omega), List.getElem_drop]
    congr 1; rw [Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_right (by simp only [List.length_drop]; omega), List.getElem_take]
    congr 1
    rw [List.length_drop]
    have heq : i + m = (m - (C.length - i)) + C.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
omit [Fintype V] [DecidableEq V] in
private lemma z30 {C : List V} {i : ℕ} (hi : i < C.length) (hne : cA C i ≠ []) :
    (cA C i).getLast hne = C[cP C.length i]'(z17 (by omega)) := by
  rw [List.getLast_eq_getElem]
  have hlen : (cA C i).length = C.length := z25 (by omega)
  have hget : (cA C i)[(cA C i).length - 1]'(by omega) =
      (cA C i)[C.length - 1]'(by omega) := by congr 1; omega
  rw [hget, z29 hi (by omega)]
  congr 1; unfold cP; congr 1; omega
private lemma z31 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (X Y S : Finset V) (w : V)
    (hdisjXY : Disjoint X Y) (hdisjXS : Disjoint X S) (hdisjYS : Disjoint Y S)
    (hwX : w ∉ X) (hwS : w ∉ S)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (x u : V) (hx : x ∈ X) (hu : u ∈ S) (hxu : G.Adj x u) :
    (G.neighborFinset x ∩ insert w Y).card ≤ (G.neighborFinset u ∩ X).card := by
  let A := G.neighborFinset x ∩ insert w Y
  let B := G.neighborFinset u \ X
  have hAi : G.IsIndepSet (A : Set V) := by
    intro a ha b hb _ hab
    have haY : a ∈ insert w Y := (mem_inter.mp (mem_coe.mp ha)).2
    have hbY : b ∈ insert w Y := (mem_inter.mp (mem_coe.mp hb)).2
    have hbX : b ∈ X := hNsub a haY ((G.mem_neighborFinset a b).mpr hab)
    rcases mem_insert.mp hbY with rfl | hbY'
    · exact hwX hbX
    · exact Finset.disjoint_left.mp hdisjXY hbX hbY'
  have hBi : G.IsIndepSet (B : Set V) := by
    intro a ha b hb hne
    exact isIndepSet_neighborSet_of_triangleFree G htri u
      ((G.mem_neighborFinset u a).mp (mem_sdiff.mp (mem_coe.mp ha)).1)
      ((G.mem_neighborFinset u b).mp (mem_sdiff.mp (mem_coe.mp hb)).1) hne
  have hAB : ∀ a ∈ A, ∀ b ∈ B, a ≠ b ∧ ¬ G.Adj a b := by
    intro a ha b hb
    have haY : a ∈ insert w Y := (mem_inter.mp ha).2
    have hbnotX : b ∉ X := (mem_sdiff.mp hb).2
    have hne : a ≠ b := by
      intro e; subst e
      have huX : u ∈ X := hNsub a haY ((G.mem_neighborFinset a u).mpr
        ((G.mem_neighborFinset u a).mp (mem_sdiff.mp hb).1).symm)
      exact Finset.disjoint_left.mp hdisjXS huX hu
    have hnadj : ¬ G.Adj a b := fun hab => hbnotX (hNsub a haY ((G.mem_neighborFinset a b).mpr hab))
    exact ⟨hne, hnadj⟩
  have hAs : ∀ a ∈ A, G.Adj x a ∧ ¬ G.Adj u a := by
    intro a ha
    have hxa : G.Adj x a := (G.mem_neighborFinset x a).mp (mem_inter.mp ha).1
    have haY : a ∈ insert w Y := (mem_inter.mp ha).2
    exact ⟨hxa, fun hua => Finset.disjoint_left.mp hdisjXS
      (hNsub a haY ((G.mem_neighborFinset a u).mpr hua.symm)) hu⟩
  have hBt : ∀ b ∈ B, G.Adj u b ∧ ¬ G.Adj x b := by
    intro b hb
    have hub : G.Adj u b := (G.mem_neighborFinset u b).mp (mem_sdiff.mp hb).1
    exact ⟨hub, fun hxb => isIndepSet_neighborSet_of_triangleFree G htri x hxu hxb hub.ne hub⟩
  have huA : u ∉ A := fun h => by
    rcases mem_insert.mp (mem_inter.mp h).2 with rfl | huY
    · exact hwS hu
    · exact Finset.disjoint_left.mp hdisjYS huY hu
  have hxB : x ∉ B := fun h => (mem_sdiff.mp h).2 hx
  have hds := double_star_bound x u hxu A B hAi hBi hAB hAs hBt huA hxB
  dsimp only [A] at hds
  have hdeg_u : vertexConnectivity G ≤ (G.neighborFinset u).card := connectivity_le_neighbor_card u
  have hsplit : (G.neighborFinset u ∩ X).card + B.card = (G.neighborFinset u).card :=
    card_inter_add_card_sdiff (G.neighborFinset u) X
  omega
private noncomputable def aL (C : List V) (X : Finset V) (i : Fin C.length) : ℕ := by
  classical
  exact if h : ∃ s, 1 ≤ s ∧ s < C.length ∧
      C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X
    then Nat.find h else 1
private noncomputable def gL (C : List V) (X : Finset V) (i : Fin C.length) : ℕ :=
  aL C X i - 1
private noncomputable def nX (C : List V) (X : Finset V) (i : Fin C.length) : Fin C.length :=
  ⟨(i.val + aL C X i) % C.length, Nat.mod_lt _ (by have := i.isLt; omega)⟩
private noncomputable def oA (C : List V) (X : Finset V) (i : Fin C.length) : Finset V :=
  (Icc 1 (gL C X i)).image
    (fun s => C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)))
private def gE (C : List V) (i : Fin C.length) : V :=
  C[cN C.length i.val]'(z18 (by have := i.isLt; omega))
private noncomputable def gR (C : List V) (X : Finset V) (i : Fin C.length) : V :=
  C[(i.val + gL C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega))
omit [Fintype V] in
private lemma z32 {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    1 ≤ aL C X i ∧ aL C X i < C.length ∧
      C[(i.val + aL C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X ∧
      ∀ s, 1 ≤ s → s < aL C X i →
        C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ X := by
  classical
  have hex : ∃ s, 1 ≤ s ∧ s < C.length ∧
      C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X := by
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < X.card)
    obtain ⟨x, hxX, hne⟩ : ∃ x ∈ X, x ≠ C[i.val]'i.isLt := by
      by_cases h1 : x1 = C[i.val]'i.isLt
      · exact ⟨x2, hx2, fun e => hx12 (h1.trans e.symm)⟩
      · exact ⟨x1, hx1, h1⟩
    have hxC : x ∈ C := List.mem_toFinset.mp (hXsub hxX)
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxC
    let s := (j + C.length - i.val) % C.length
    have hs_lt : s < C.length := Nat.mod_lt _ (by have := i.isLt; omega)
    have his : (i.val + s) % C.length = j := z22 i.isLt hj
    have hs1 : 1 ≤ s := by
      by_contra! hs0
      have hs0' : s = 0 := by omega
      rw [hs0', add_zero, Nat.mod_eq_of_lt i.isLt] at his
      exact hne (hjx ▸ (by congr 1; exact his.symm))
    exact ⟨s, hs1, hs_lt, by simpa [his, hjx] using hxX⟩
  have hdef : aL C X i = Nat.find hex := by
    unfold aL; exact dif_pos hex
  rw [hdef]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, fun s hs1 hslt hsX => ?_⟩
  exact Nat.find_min hex hslt ⟨hs1, by omega, hsX⟩
omit [Fintype V] in
private lemma z33 {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ j : Fin C.length, ¬ (C[j.val]'j.isLt ∈ X ∧
      C[cN C.length j.val]'(z18 (by have := j.isLt; omega)) ∈ X))
    (i : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) :
    2 ≤ aL C X i := by
  obtain ⟨h1, _, hmem, _⟩ := z32 hXsub hX2 i
  by_contra! hlt
  have heq : aL C X i = 1 := by omega
  rw [heq] at hmem
  exact hW1b i ⟨hiX, hmem⟩
omit [Fintype V] in
private lemma z34 {C : List V} {X : Finset V} (hnd : C.Nodup)
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    (oA C X i).card = gL C X i := by
  obtain ⟨h1, hlt, _, _⟩ := z32 hXsub hX2 i
  unfold oA
  rw [card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro s1 hs1 s2 hs2 heq
    have hs1' := mem_Icc.mp (mem_coe.mp hs1)
    have hs2' := mem_Icc.mp (mem_coe.mp hs2)
    have hmod := (List.Nodup.getElem_inj_iff hnd).mp heq
    have hsub1 : (i.val + s1) % C.length = (i.val + s2) % C.length := hmod
    have hlt1 : s1 < C.length := by unfold gL at hs1'; omega
    have hlt2 : s2 < C.length := by unfold gL at hs2'; omega
    have hcancel : ∀ a b, a < C.length → b < C.length →
        (i.val + a) % C.length = (i.val + b) % C.length → a = b := by
      intro a b ha hb hab
      have h1' : (i.val + a + (C.length - i.val)) % C.length = a := by
        have : i.val + a + (C.length - i.val) = a + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
      have h2' : (i.val + b + (C.length - i.val)) % C.length = b := by
        have : i.val + b + (C.length - i.val) = b + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
      rw [← h1', ← h2', Nat.add_mod (i.val + a), Nat.add_mod (i.val + b), hab]
    exact hcancel s1 s2 hlt1 hlt2 hsub1
omit [Fintype V] in
private lemma z35 {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    Disjoint (oA C X i) X := by
  obtain ⟨h1, _, _, hmin⟩ := z32 hXsub hX2 i
  rw [Finset.disjoint_left]
  intro z hz
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
  have hs' := mem_Icc.mp hs
  exact hmin s hs'.1 (by unfold gL at hs'; omega)
omit [Fintype V] in
private lemma z36 {C : List V} {X : Finset V} (hnd : C.Nodup)
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    {i j : Fin C.length} (hiX : C[i.val]'i.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X) (hij : i ≠ j) :
    Disjoint (oA C X i) (oA C X j) := by
  obtain ⟨h1i, hlti, _, hmini⟩ := z32 hXsub hX2 i
  obtain ⟨h1j, hltj, _, hminj⟩ := z32 hXsub hX2 j
  rw [Finset.disjoint_left]
  intro z hzi hzj
  obtain ⟨s1, hs1, rfl⟩ := mem_image.mp hzi
  obtain ⟨s2, hs2, heq⟩ := mem_image.mp hzj
  have hs1' := mem_Icc.mp hs1
  have hs2' := mem_Icc.mp hs2
  have hmod : (j.val + s2) % C.length = (i.val + s1) % C.length :=
    (List.Nodup.getElem_inj_iff hnd).mp heq
  have hlt1 : s1 < aL C X i := by unfold gL at hs1'; omega
  have hlt2 : s2 < aL C X j := by unfold gL at hs2'; omega
  by_cases hle : s1 ≤ s2
  · by_cases heq_s : s1 = s2
    · subst heq_s
      have h1' : (j.val + s1 + (C.length - s1)) % C.length = j.val := by
        have : j.val + s1 + (C.length - s1) = j.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      have h2' : (i.val + s1 + (C.length - s1)) % C.length = i.val := by
        have : i.val + s1 + (C.length - s1) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have hij' : j.val = i.val := by
        rw [← h1', ← h2', Nat.add_mod (j.val + s1), Nat.add_mod (i.val + s1), hmod]
      exact hij (Fin.ext hij'.symm)
    ·
      have hstep : (j.val + (s2 - s1)) % C.length = i.val := by
        have h1' : (j.val + (s2 - s1) + s1) % C.length = (i.val + s1) % C.length := by
          have : j.val + (s2 - s1) + s1 = j.val + s2 := by omega
          rw [this, hmod]
        have h2' : ((j.val + (s2 - s1)) % C.length + s1) % C.length = (i.val + s1) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1'
        have h3' : ((j.val + (s2 - s1)) % C.length + s1 + (C.length - s1)) % C.length =
            (j.val + (s2 - s1)) % C.length := by
          have : (j.val + (s2 - s1)) % C.length + s1 + (C.length - s1) =
              (j.val + (s2 - s1)) % C.length + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
        have h4' : (i.val + s1 + (C.length - s1)) % C.length = i.val := by
          have : i.val + s1 + (C.length - s1) = i.val + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
        rw [← h3', ← h4', Nat.add_mod ((j.val + (s2 - s1)) % C.length + s1),
          Nat.add_mod (i.val + s1), h2']
      exact hminj (s2 - s1) (by omega) (by omega) (by simpa [hstep] using hiX)
  ·
    have hstep : (i.val + (s1 - s2)) % C.length = j.val := by
      have h1' : (i.val + (s1 - s2) + s2) % C.length = (j.val + s2) % C.length := by
        have : i.val + (s1 - s2) + s2 = i.val + s1 := by omega
        rw [this, hmod]
      have h2' : ((i.val + (s1 - s2)) % C.length + s2) % C.length = (j.val + s2) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact h1'
      have h3' : ((i.val + (s1 - s2)) % C.length + s2 + (C.length - s2)) % C.length =
          (i.val + (s1 - s2)) % C.length := by
        have : (i.val + (s1 - s2)) % C.length + s2 + (C.length - s2) =
            (i.val + (s1 - s2)) % C.length + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
      have h4' : (j.val + s2 + (C.length - s2)) % C.length = j.val := by
        have : j.val + s2 + (C.length - s2) = j.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      rw [← h3', ← h4', Nat.add_mod ((i.val + (s1 - s2)) % C.length + s2),
        Nat.add_mod (j.val + s2), h2']
    exact hmini (s1 - s2) (by omega) (by omega) (by simpa [hstep] using hjX)
omit [Fintype V] in
private lemma z37 {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) :
    Set.InjOn (nX C X) (↑((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)) : Set (Fin C.length)) := by
  intro i hi j hj heq
  have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_coe.mp hi)).2
  have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_coe.mp hj)).2
  obtain ⟨h1i, hlti, _, hmini⟩ := z32 hXsub hX2 i
  obtain ⟨h1j, hltj, _, hminj⟩ := z32 hXsub hX2 j
  have hmod : (i.val + aL C X i) % C.length = (j.val + aL C X j) % C.length :=
    congrArg Fin.val heq
  by_cases hlt : aL C X i < aL C X j
  · have hstep : (j.val + (aL C X j - aL C X i)) % C.length = i.val := by
      have h1' : ((j.val + (aL C X j - aL C X i)) % C.length + aL C X i) % C.length =
          (i.val + aL C X i) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.val + (aL C X j - aL C X i) + aL C X i = j.val + aL C X j := by omega
        rw [this, hmod]
      have h3' : ((j.val + (aL C X j - aL C X i)) % C.length + aL C X i +
          (C.length - aL C X i)) % C.length = (j.val + (aL C X j - aL C X i)) % C.length := by
        have : (j.val + (aL C X j - aL C X i)) % C.length + aL C X i + (C.length - aL C X i) =
            (j.val + (aL C X j - aL C X i)) % C.length + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
      have h4' : (i.val + aL C X i + (C.length - aL C X i)) % C.length = i.val := by
        have : i.val + aL C X i + (C.length - aL C X i) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [← h3', ← h4', Nat.add_mod ((j.val + (aL C X j - aL C X i)) % C.length + aL C X i),
        Nat.add_mod (i.val + aL C X i), h1']
    exact (hminj (aL C X j - aL C X i) (by omega) (by omega) (by simpa [hstep] using hiX)).elim
  · by_cases hgt : aL C X j < aL C X i
    · have hstep : (i.val + (aL C X i - aL C X j)) % C.length = j.val := by
        have h1' : ((i.val + (aL C X i - aL C X j)) % C.length + aL C X j) % C.length =
            (j.val + aL C X j) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.val + (aL C X i - aL C X j) + aL C X j = i.val + aL C X i := by omega
          rw [this, hmod]
        have h3' : ((i.val + (aL C X i - aL C X j)) % C.length + aL C X j +
            (C.length - aL C X j)) % C.length = (i.val + (aL C X i - aL C X j)) % C.length := by
          have : (i.val + (aL C X i - aL C X j)) % C.length + aL C X j + (C.length - aL C X j) =
              (i.val + (aL C X i - aL C X j)) % C.length + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
        have h4' : (j.val + aL C X j + (C.length - aL C X j)) % C.length = j.val := by
          have : j.val + aL C X j + (C.length - aL C X j) = j.val + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        rw [← h3', ← h4', Nat.add_mod ((i.val + (aL C X i - aL C X j)) % C.length + aL C X j),
          Nat.add_mod (j.val + aL C X j), h1']
      exact (hmini (aL C X i - aL C X j) (by omega) (by omega) (by simpa [hstep] using hjX)).elim
    · have heq_len : aL C X i = aL C X j := by omega
      rw [heq_len] at hmod
      have h1' : (i.val + aL C X j + (C.length - aL C X j)) % C.length = i.val := by
        have : i.val + aL C X j + (C.length - aL C X j) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have h2' : (j.val + aL C X j + (C.length - aL C X j)) % C.length = j.val := by
        have : j.val + aL C X j + (C.length - aL C X j) = j.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact Fin.ext (by rw [← h1', ← h2', Nat.add_mod (i.val + aL C X j),
        Nat.add_mod (j.val + aL C X j), hmod])
omit [Fintype V] in
private lemma z38 {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) :
    C.toFinset \ X = ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).biUnion
      (oA C X) := by
  classical
  ext z
  simp only [mem_sdiff, List.mem_toFinset, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hzC, hznotX⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hzC
    have hex_back : ∃ s, 1 ≤ s ∧ s < C.length ∧
        C[(p + C.length - s) % C.length]'(Nat.mod_lt _ (by omega)) ∈ X := by
      have h1 : 0 < X.card := by omega
      obtain ⟨x, hxX⟩ := card_pos.mp h1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hXsub hxX))
      let s := (p + C.length - i) % C.length
      have hs_lt : s < C.length := Nat.mod_lt _ (by omega)
      have his : (i + s) % C.length = p := z22 hi hp
      have hs1 : 1 ≤ s := by
        by_contra! hs0
        have hs0' : s = 0 := by omega
        rw [hs0', add_zero, Nat.mod_eq_of_lt hi] at his
        exact hznotX (by simpa [his] using hxX)
      have hback : (p + C.length - s) % C.length = i := by
        have h1' : ((p + C.length - s) % C.length + s) % C.length = (i + s) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : p + C.length - s + s = p + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp, his]
        have h3' : ((p + C.length - s) % C.length + s + (C.length - s)) % C.length =
            (p + C.length - s) % C.length := by
          have : (p + C.length - s) % C.length + s + (C.length - s) =
              (p + C.length - s) % C.length + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
        have h4' : (i + s + (C.length - s)) % C.length = i := by
          have : i + s + (C.length - s) = i + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        rw [← h3', ← h4', Nat.add_mod ((p + C.length - s) % C.length + s),
          Nat.add_mod (i + s), h1']
      exact ⟨s, hs1, hs_lt, by simpa [hback] using hxX⟩
    let s := Nat.find hex_back
    have hs_spec := Nat.find_spec hex_back
    let i : Fin C.length := ⟨(p + C.length - s) % C.length, Nat.mod_lt _ (by omega)⟩
    have his : (i.val + s) % C.length = p := by
      dsimp only [i]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : p + C.length - s + s = p + C.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hp]
    have hs_lt_arc : s < aL C X i := by
      obtain ⟨_, _, hmem, _⟩ := z32 hXsub hX2 i
      by_contra! hle
      have hlt_or_eq : aL C X i < s ∨ aL C X i = s := by omega
      rcases hlt_or_eq with hlt | heq
      · have hdiff : (p + C.length - (s - aL C X i)) % C.length =
            (i.val + aL C X i) % C.length := by
          have h1' : (p + C.length - (s - aL C X i)) % C.length =
              ((i.val + s) % C.length + C.length - (s - aL C X i)) % C.length := by rw [his]
          rw [h1']
          have h2' : (i.val + s) % C.length + C.length - (s - aL C X i) =
              (i.val + s) % C.length + (C.length - (s - aL C X i)) := by omega
          rw [h2', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h3' : i.val + s + (C.length - (s - aL C X i)) =
              (i.val + aL C X i) + C.length := by omega
          rw [h3', Nat.add_mod_right]
        exact Nat.find_min hex_back (by omega : s - aL C X i < s)
          ⟨by omega, by omega, by simpa [hdiff] using hmem⟩
      · have hget : C[(i.val + aL C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) =
            C[p]'hp := by congr 1; rw [heq, his]
        exact hznotX (hget ▸ hmem)
    refine ⟨i, hs_spec.2.2, mem_image.mpr ⟨s, mem_Icc.mpr ⟨hs_spec.1, by unfold gL; omega⟩, ?_⟩⟩
    congr 1
  · rintro ⟨i, _, hz⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    exact ⟨List.getElem_mem _, fun hx => Finset.disjoint_left.mp (z35 hXsub hX2 i) hz hx⟩
omit [Fintype V] in
private lemma z39 [DecidableRel G.Adj]
    (C : List V) (hC : SC G C) (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (_hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_Y := IX.filter (fun i => gL C X i = 1)
    let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
    let S := C.toFinset \ (X ∪ Y)
    IX.card = X.card ∧
    IX_Y.card = Y.card ∧
    IX_S.card + Y.card = X.card ∧
    S = IX_S.biUnion (oA C X) ∧
    S.card = ∑ i ∈ IX_S, gL C X i ∧
    (∀ i ∈ IX_S, gE C i ∈ oA C X i ∧ gR C X i ∈ oA C X i ∧
      gE C i ≠ gR C X i ∧
      G.Adj (C[i.val]'i.isLt) (gE C i) ∧
      G.Adj (C[(nX C X i).val]'(nX C X i).isLt) (gR C X i)) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_Y := IX.filter (fun i => gL C X i = 1)
  let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
  let S := C.toFinset \ (X ∪ Y)
  have hIX_card : IX.card = X.card := by
    have hbij : IX.image (fun i : Fin C.length => C[i.val]'i.isLt) = X := by
      ext x
      simp only [mem_image, IX, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hx
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hXsub hx))
        exact ⟨⟨idx, hidx⟩, hx, rfl⟩
    rw [← hbij, card_image_of_injective _ (fun a b h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))]
  have hseg_ge1 : ∀ i ∈ IX, 1 ≤ gL C X i := fun i hi => by
    have := z33 hXsub hX2 hW1b i (mem_filter.mp hi).2
    unfold gL; omega
  have hseg1_iff : ∀ i ∈ IX, gL C X i = 1 ↔ gE C i ∈ Y := by
    intro i hi
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp hi).2
    obtain ⟨h1, hlt, hmem, hmin⟩ := z32 hXsub hX2 i
    have h2 : 2 ≤ aL C X i := z33 hXsub hX2 hW1b i hiX
    let p : Fin C.length := ⟨cN C.length i.val, z18 (by omega)⟩
    have hp_prev : cP C.length p.val = i.val := z19 (by omega) i.isLt
    have hp_next : cN C.length p.val = (i.val + 2) % C.length := by
      unfold p cN; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    constructor
    · intro hlen1
      have harc2 : aL C X i = 2 := by unfold gL at hlen1; omega
      rw [harc2] at hmem
      exact (hYiff p).mpr ⟨by simpa [hp_prev] using hiX, by simpa [hp_next] using hmem⟩
    · intro hpY
      have hboth := (hYiff p).mp hpY
      have h2X : C[(i.val + 2) % C.length]'(Nat.mod_lt _ (by omega)) ∈ X := by
        simpa [hp_next] using hboth.2
      have hle2 : aL C X i ≤ 2 := by
        by_contra! hgt2
        exact hmin 2 (by omega) hgt2 h2X
      unfold gL; omega
  have hIX_Y_card : IX_Y.card = Y.card := by
    have hbij : IX_Y.image (gE C) = Y := by
      ext y
      simp only [mem_image, IX_Y, mem_filter]
      constructor
      · rintro ⟨i, ⟨hiIX, hlen1⟩, rfl⟩
        exact (hseg1_iff i hiIX).mp hlen1
      · intro hyY
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hYsub hyY))
        have hboth := (hYiff ⟨idx, hidx⟩).mp hyY
        let i : Fin C.length := ⟨cP C.length idx, z17 (by omega)⟩
        have hiIX : i ∈ IX := mem_filter.mpr ⟨mem_univ i, hboth.1⟩
        have hsegL_eq : gE C i = C[idx]'hidx := by
          unfold gE; congr 1; exact z20 (by omega) hidx
        exact ⟨i, ⟨hiIX, (hseg1_iff i hiIX).mpr (hsegL_eq.symm ▸ hyY)⟩, hsegL_eq⟩
    rw [← hbij, card_image_of_injective _ (fun a b h => by
      have h1 := (List.Nodup.getElem_inj_iff hC.2.1).mp h
      exact Fin.ext (z21 (by omega) a.isLt b.isLt h1))]
  have hIX_part : IX_Y ∪ IX_S = IX ∧ Disjoint IX_Y IX_S := by
    constructor
    · ext i
      simp only [mem_union, IX_Y, IX_S, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        have := hseg_ge1 i hi
        by_cases h1 : gL C X i = 1
        · exact Or.inl ⟨hi, h1⟩
        · exact Or.inr ⟨hi, by omega⟩
    · rw [Finset.disjoint_left]
      intro i h1 h2
      have := (mem_filter.mp h1).2
      have := (mem_filter.mp h2).2
      omega
  have hIX_sum : IX_S.card + Y.card = X.card := by
    have := card_union_of_disjoint hIX_part.2
    rw [hIX_part.1, hIX_card, hIX_Y_card] at this
    omega
  have hopen_disj_Y : ∀ i ∈ IX_S, Disjoint (oA C X i) Y := by
    intro i hi
    have hiIX : i ∈ IX := (mem_filter.mp hi).1
    have hlen2 : 2 ≤ gL C X i := (mem_filter.mp hi).2
    obtain ⟨_, hlt, _, hmin⟩ := z32 hXsub hX2 i
    rw [Finset.disjoint_left]
    intro z hz hzY
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    have hs' := mem_Icc.mp hs
    let p : Fin C.length := ⟨(i.val + s) % C.length, Nat.mod_lt _ (by omega)⟩
    have hboth := (hYiff p).mp hzY
    by_cases hs1 : s = 1
    · have hn : cN C.length p.val = (i.val + 2) % C.length := by
        have := z24 p.isLt (show (i.val + s) % C.length = p.val from rfl)
        rw [hs1] at this; exact this.symm
      exact hmin 2 (by omega) (by unfold gL at hlen2; omega) (by simpa [hn] using hboth.2)
    · have hp' : cP C.length p.val = (i.val + (s - 1)) % C.length :=
        (z23 (by omega) (by omega) p.isLt rfl).symm
      exact hmin (s - 1) (by omega) (by unfold gL at hs'; omega) (by simpa [hp'] using hboth.1)
  have hopen_eq_Y : ∀ i ∈ IX_Y, oA C X i = {gE C i} := by
    intro i hi
    have hlen1 : gL C X i = 1 := (mem_filter.mp hi).2
    ext z
    simp only [oA, hlen1, Icc_self, image_singleton, mem_singleton, gE, cN]
  have hS_eq : S = IX_S.biUnion (oA C X) := by
    ext z
    constructor
    · intro hzS
      have hzC : z ∈ C.toFinset := (mem_sdiff.mp hzS).1
      have hznotXY : z ∉ X ∪ Y := (mem_sdiff.mp hzS).2
      have hznotX : z ∉ X := fun h => hznotXY (mem_union_left Y h)
      have hznotY : z ∉ Y := fun h => hznotXY (mem_union_right X h)
      have hmem : z ∈ C.toFinset \ X := mem_sdiff.mpr ⟨hzC, hznotX⟩
      rw [z38 hXsub hX2] at hmem
      obtain ⟨i, hiIX, hzi⟩ := mem_biUnion.mp hmem
      have hlen_ne1 : gL C X i ≠ 1 := by
        intro h1
        have hiY : i ∈ IX_Y := mem_filter.mpr ⟨hiIX, h1⟩
        rw [hopen_eq_Y i hiY, mem_singleton] at hzi
        exact hznotY (hzi ▸ (hseg1_iff i hiIX).mp h1)
      have hge1 := hseg_ge1 i hiIX
      exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hiIX, by omega⟩, hzi⟩
    · intro hz
      obtain ⟨i, hiS, hzi⟩ := mem_biUnion.mp hz
      have hiIX : i ∈ IX := (mem_filter.mp hiS).1
      have hzCX : z ∈ C.toFinset \ X := by
        rw [z38 hXsub hX2]
        exact mem_biUnion.mpr ⟨i, hiIX, hzi⟩
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hzCX).1, fun h => ?_⟩
      rcases mem_union.mp h with hX | hY
      · exact (mem_sdiff.mp hzCX).2 hX
      · exact Finset.disjoint_left.mp (hopen_disj_Y i hiS) hzi hY
  have hpair_disj : (IX_S : Set (Fin C.length)).PairwiseDisjoint (oA C X) := by
    intro i hi j hj hij
    exact z36 hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp hi)).1).2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp hj)).1).2 hij
  have hS_card : S.card = ∑ i ∈ IX_S, gL C X i := by
    rw [hS_eq, card_biUnion hpair_disj]
    exact sum_congr rfl fun i _ => z34 hC.2.1 hXsub hX2 i
  have hends : ∀ i ∈ IX_S, gE C i ∈ oA C X i ∧ gR C X i ∈ oA C X i ∧
      gE C i ≠ gR C X i ∧
      G.Adj (C[i.val]'i.isLt) (gE C i) ∧
      G.Adj (C[(nX C X i).val]'(nX C X i).isLt) (gR C X i) := by
    intro i hi
    have hlen2 : 2 ≤ gL C X i := (mem_filter.mp hi).2
    obtain ⟨h1, hlt, _, _⟩ := z32 hXsub hX2 i
    have hLmem : gE C i ∈ oA C X i :=
      mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hRmem : gR C X i ∈ oA C X i :=
      mem_image.mpr ⟨gL C X i, mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    have hne : gE C i ≠ gR C X i := by
      intro heq
      have hmod := (List.Nodup.getElem_inj_iff hC.2.1).mp heq
      have h1' : (i.val + 1 + (C.length - i.val)) % C.length = 1 := by
        have : i.val + 1 + (C.length - i.val) = 1 + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2' : (i.val + gL C X i + (C.length - i.val)) % C.length = gL C X i := by
        have : i.val + gL C X i + (C.length - i.val) = gL C X i + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold gL; omega)]
      have hmod' : (i.val + 1) % C.length = (i.val + gL C X i) % C.length := by
        simpa [gE, gR, cN] using hmod
      have h3 : 1 = gL C X i := by
        rw [← h1', ← h2', Nat.add_mod (i.val + 1), Nat.add_mod (i.val + gL C X i), hmod']
      omega
    have hadjL : G.Adj (C[i.val]'i.isLt) (gE C i) := by
      have hstep := isSimpleCycle_adj_mod hC i.val
      simpa [gE, cN, Nat.mod_eq_of_lt i.isLt] using hstep
    have hadjR : G.Adj (C[(nX C X i).val]'(nX C X i).isLt) (gR C X i) := by
      have hstep := isSimpleCycle_adj_mod hC ((i.val + gL C X i) % C.length)
      have hmod0 : (i.val + gL C X i) % C.length % C.length = (i.val + gL C X i) % C.length :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have hnext_eq : ((i.val + gL C X i) % C.length + 1) % C.length = (nX C X i).val := by
        unfold nX gL
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have hstep' : G.Adj (gR C X i) (C[(nX C X i).val]'(nX C X i).isLt) := by
        simpa [gR, hmod0, hnext_eq] using hstep
      exact hstep'.symm
    exact ⟨hLmem, hRmem, hne, hadjL, hadjR⟩
  exact ⟨hIX_card, hIX_Y_card, hIX_sum, hS_eq, hS_card, hends⟩
private lemma z40 [DecidableRel G.Adj]
    (C : List V) (hc3 : 3 ≤ C.length) (X : Finset V) (a0 b0 : V)
    (j : Fin C.length) (hj3 : gL C X j = 3)
    (hdisj_ab : Disjoint (G.neighborFinset a0) (G.neighborFinset b0))
    (hcard2 : (G.neighborFinset a0 ∩ oA C X j).card +
        (G.neighborFinset b0 ∩ oA C X j).card = 2)
    (hno_consec : ∀ a b : Fin (gL C X j), a.val + 1 = b.val →
      ¬ (C[(j.val + a.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
          G.neighborFinset a0 ∪ G.neighborFinset b0 ∧
         C[(j.val + b.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
          G.neighborFinset a0 ∪ G.neighborFinset b0)) :
    (G.Adj a0 (gE C j) ∨ G.Adj b0 (gE C j)) ∧
    (G.Adj a0 (gR C X j) ∨ G.Adj b0 (gR C X j)) := by
  have hsum2 : ((G.neighborFinset a0 ∩ oA C X j) ∪ (G.neighborFinset b0 ∩ oA C X j)).card = 2 := by
    rw [card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left)]; exact hcard2
  let v0 := C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
  let v1 := C[(j.val + 2) % C.length]'(Nat.mod_lt _ (by omega))
  let v2 := C[(j.val + 3) % C.length]'(Nat.mod_lt _ (by omega))
  have hopen3 : oA C X j = {v0, v1, v2} := by
    ext z; simp only [oA, hj3, mem_image, mem_Icc, mem_insert, mem_singleton, v0, v1, v2]
    constructor
    · rintro ⟨s, ⟨hs1, hs3⟩, rfl⟩
      have hc : s = 1 ∨ s = 2 ∨ s = 3 := by omega
      rcases hc with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨3, ⟨by omega, le_rfl⟩, rfl⟩
  have hmid_not : v1 ∉ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
    intro hv1
    have hv0_not : v0 ∉ G.neighborFinset a0 ∪ G.neighborFinset b0 := fun hv0 =>
      hno_consec ⟨0, by omega⟩ ⟨1, by omega⟩ rfl ⟨hv0, hv1⟩
    have hv2_not : v2 ∉ G.neighborFinset a0 ∪ G.neighborFinset b0 := fun hv2 =>
      hno_consec ⟨1, by omega⟩ ⟨2, by omega⟩ rfl ⟨hv1, hv2⟩
    have hsub1 : (G.neighborFinset a0 ∩ oA C X j) ∪ (G.neighborFinset b0 ∩ oA C X j) ⊆ {v1} := by
      intro z hz
      have hnb : z ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
        rcases mem_union.mp hz with h | h
        · exact mem_union_left _ (mem_inter.mp h).1
        · exact mem_union_right _ (mem_inter.mp h).1
      have ho : z ∈ oA C X j := by
        rcases mem_union.mp hz with h | h <;> exact (mem_inter.mp h).2
      rw [hopen3] at ho
      rcases mem_insert.mp ho with rfl | ho2
      · exact (hv0_not hnb).elim
      · rcases mem_insert.mp ho2 with rfl | ho3
        · exact mem_singleton_self _
        · rw [mem_singleton.mp ho3] at hnb; exact (hv2_not hnb).elim
    have := card_le_card hsub1; rw [hsum2, card_singleton] at this; omega
  have hsub02 : (G.neighborFinset a0 ∩ oA C X j) ∪ (G.neighborFinset b0 ∩ oA C X j) ⊆ {v0, v2} := by
    intro z hz
    have hnb : z ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
      rcases mem_union.mp hz with h | h
      · exact mem_union_left _ (mem_inter.mp h).1
      · exact mem_union_right _ (mem_inter.mp h).1
    have ho : z ∈ oA C X j := by
      rcases mem_union.mp hz with h | h <;> exact (mem_inter.mp h).2
    rw [hopen3] at ho
    rcases mem_insert.mp ho with rfl | ho2
    · exact mem_insert_self _ _
    · rcases mem_insert.mp ho2 with rfl | ho3
      · exact (hmid_not hnb).elim
      · exact mem_insert_of_mem ho3
  have heq02 : (G.neighborFinset a0 ∩ oA C X j) ∪ (G.neighborFinset b0 ∩ oA C X j) = {v0, v2} :=
    eq_of_subset_of_card_le hsub02 (by rw [hsum2]; exact card_le_two)
  have hv0_in : v0 ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
    have h1 : v0 ∈ (G.neighborFinset a0 ∩ oA C X j) ∪ (G.neighborFinset b0 ∩ oA C X j) :=
      heq02.symm ▸ mem_insert_self v0 {v2}
    rcases mem_union.mp h1 with h | h
    · exact mem_union_left _ (mem_inter.mp h).1
    · exact mem_union_right _ (mem_inter.mp h).1
  have hv2_in : v2 ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
    have h1 : v2 ∈ (G.neighborFinset a0 ∩ oA C X j) ∪ (G.neighborFinset b0 ∩ oA C X j) :=
      heq02.symm ▸ mem_insert_of_mem (mem_singleton_self v2)
    rcases mem_union.mp h1 with h | h
    · exact mem_union_left _ (mem_inter.mp h).1
    · exact mem_union_right _ (mem_inter.mp h).1
  constructor
  · rcases mem_union.mp hv0_in with h | h
    · exact Or.inl ((G.mem_neighborFinset a0 _).mp h)
    · exact Or.inr ((G.mem_neighborFinset b0 _).mp h)
  · rcases mem_union.mp hv2_in with h | h
    · exact Or.inl (by simpa [gR, hj3] using (G.mem_neighborFinset a0 _).mp h)
    · exact Or.inr (by simpa [gR, hj3] using (G.mem_neighborFinset b0 _).mp h)
private lemma z41 [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C) (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (_hwX : w ∉ X) (_hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hW3 : ∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
      C[i1.val]'i1.isLt ∈ X →
      C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
      (∀ s, 1 ≤ s → s ≤ len →
        C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
      C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
      ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : gL C X i0 = 2) :
    let K := vertexConnectivity G
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
    let W' := (univ \ C.toFinset).erase w
    let a0 := gE C i0
    let b0 := gR C X i0
    Disjoint (G.neighborFinset a0) (G.neighborFinset b0) ∧
    (G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card ≤ X.card ∧
    (G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card ≤ W'.card ∧
    (∀ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card) ≤
        gL C X j + gL C X j % 2 ∧
      (2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card) =
          gL C X j + gL C X j % 2 → gL C X j = 3 →
        (G.Adj a0 (gE C j) ∨ G.Adj b0 (gE C j)) ∧
        (G.Adj a0 (gR C X j) ∨ G.Adj b0 (gR C X j)))) ∧
    4 * K ≤ 2 * ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) +
      2 * ((G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i0,
        2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card) ∧
    2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i0, (2 * gL C X j - 2) =
      2 * (Fintype.card V - X.card) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let K := vertexConnectivity G
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  let W' := W.erase w
  let a0 := gE C i0
  let b0 := gR C X i0
  obtain ⟨_, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (oA C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, gL C X i at hS_card
  change ∀ i ∈ IX_S, gE C i ∈ oA C X i ∧ gR C X i ∈ oA C X i ∧
    gE C i ≠ gR C X i ∧ G.Adj (C[i.val]'i.isLt) (gE C i) ∧
    G.Adj (C[(nX C X i).val]'(nX C X i).isLt) (gR C X i) at hends
  have hi0S : i0 ∈ IX_S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i0, hi0X⟩, by omega⟩
  have ha0b0 : G.Adj a0 b0 := by
    have hstep := isSimpleCycle_adj_mod hC (cN C.length i0.val)
    have h1 : cN C.length i0.val % C.length = cN C.length i0.val :=
      Nat.mod_eq_of_lt (z18 (by omega))
    have h2 : (cN C.length i0.val + 1) % C.length = (i0.val + gL C X i0) % C.length := by
      rw [hi0_len]; unfold cN; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [a0, b0, gE, gR, h1, h2] using hstep
  have hdisj_ab : Disjoint (G.neighborFinset a0) (G.neighborFinset b0) := by
    rw [Finset.disjoint_left]
    intro z hza hzb
    exact isIndepSet_neighborSet_of_triangleFree G htri a0 ha0b0
      ((G.mem_neighborFinset a0 z).mp hza)
      ((G.mem_neighborFinset b0 z).mp hzb).ne ((G.mem_neighborFinset b0 z).mp hzb)
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS =>
    (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have ha0S : a0 ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, hi0S, (hends i0 hi0S).1⟩
  have hb0S : b0 ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, hi0S, (hends i0 hi0S).2.1⟩
  have hopen_i0 : oA C X i0 = {a0, b0} := by
    ext z
    simp only [oA, hi0_len, mem_image, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      have hcase : s = 1 ∨ s = 2 := by omega
      rcases hcase with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [b0, gR, hi0_len])
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, le_rfl⟩, by simp [b0, gR, hi0_len]⟩
  have hdisj_ab_Y : ∀ z ∈ insert w Y, z ∉ G.neighborFinset a0 ∧ z ∉ G.neighborFinset b0 := by
    intro z hz
    constructor <;> intro h
    · exact Finset.disjoint_left.mp hdisjXS
        (hNsub z hz ((G.mem_neighborFinset z a0).mpr ((G.mem_neighborFinset a0 z).mp h).symm)) ha0S
    · exact Finset.disjoint_left.mp hdisjXS
        (hNsub z hz ((G.mem_neighborFinset z b0).mpr ((G.mem_neighborFinset b0 z).mp h).symm)) hb0S
  have hno_consec_j : ∀ j ∈ IX_S.erase i0,
      ∀ a b : Fin (gL C X j), a.val + 1 = b.val →
        ¬ (C[(j.val + a.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
            G.neighborFinset a0 ∪ G.neighborFinset b0 ∧
           C[(j.val + b.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
            G.neighborFinset a0 ∪ G.neighborFinset b0) := by
    intro j hj a b hab ⟨hfa, hfb⟩
    have hjne : j ≠ i0 := (mem_erase.mp hj).1
    have hjS : j ∈ IX_S := (mem_erase.mp hj).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    let fa := C[(j.val + a.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    let fb := C[(j.val + b.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    have hadj_ab : G.Adj fa fb := by
      have hstep := isSimpleCycle_adj_mod hC ((j.val + a.val + 1) % C.length)
      have h1 : (j.val + a.val + 1) % C.length % C.length = (j.val + a.val + 1) % C.length :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have h2 : ((j.val + a.val + 1) % C.length + 1) % C.length = (j.val + b.val + 1) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      simpa [fa, fb, h1, h2] using hstep
    have hW3_prep : ∀ (m : ℕ), m = ((j.val + a.val + 1) % C.length + C.length - i0.val) % C.length →
        2 + 1 < m ∧ m + 1 < C.length ∧
        (i0.val + m) % C.length = (j.val + a.val + 1) % C.length ∧
        (i0.val + m + 1) % C.length = (j.val + b.val + 1) % C.length ∧
        C[(i0.val + m) % C.length]'(Nat.mod_lt _ (by omega)) ∉ X ∪ Y ∧
        C[(i0.val + m + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∉ X ∪ Y := by
      intro m hm
      have hmlt : m < C.length := hm ▸ Nat.mod_lt _ (by omega)
      have him : (i0.val + m) % C.length = (j.val + a.val + 1) % C.length :=
        hm ▸ z22 i0.isLt (Nat.mod_lt _ (by omega))
      have him1 : (i0.val + m + 1) % C.length = (j.val + b.val + 1) % C.length := by
        have h1 := z24 (Nat.mod_lt _ (by omega)) him
        have h2 : i0.val + m + 1 = i0.val + (m + 1) := by omega
        rw [h2, h1]; unfold cN
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have hfa_open : fa ∈ oA C X j :=
        mem_image.mpr ⟨a.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [fa, Nat.add_assoc]⟩
      have hfb_open : fb ∈ oA C X j :=
        mem_image.mpr ⟨b.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [fb, Nat.add_assoc]⟩
      have hfa_S : fa ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, hfa_open⟩
      have hfb_S : fb ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, hfb_open⟩
      obtain ⟨_, _, hnextX, _⟩ := z32 hXsub hX2 i0
      have harc3 : aL C X i0 = 3 := by unfold gL at hi0_len; omega
      have h3m : 2 + 1 < m := by
        by_contra! hle
        have hdisj_ij := z36 hC.2.1 hXsub hX2 hi0X hjX hjne.symm
        have hcase : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
        rcases hcase with h0 | h1 | h2 | h3
        · rw [h0, add_zero, Nat.mod_eq_of_lt i0.isLt] at him
          exact (mem_sdiff.mp hfa_S).2 (mem_union_left Y (by simpa [fa, ← him] using hi0X))
        · exact Finset.disjoint_left.mp hdisj_ij
            (mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩) (by simpa [fa, ← him, h1] using hfa_open)
        · exact Finset.disjoint_left.mp hdisj_ij
            (mem_image.mpr ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩) (by simpa [fa, ← him, h2] using hfa_open)
        · rw [h3] at him
          exact (mem_sdiff.mp hfa_S).2 (mem_union_left Y (by simpa [fa, ← him, ← harc3] using hnextX))
      have hmc : m + 1 < C.length := by
        by_contra! hge
        have hm_last : m = C.length - 1 := by omega
        have h0 : (i0.val + m + 1) % C.length = i0.val := by
          have : i0.val + m + 1 = i0.val + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i0.isLt]
        rw [h0] at him1
        exact (mem_sdiff.mp hfb_S).2 (mem_union_left Y (by simpa [fb, ← him1] using hi0X))
      exact ⟨h3m, hmc, him, him1, by simpa [fa, him] using (mem_sdiff.mp hfa_S).2,
        by simpa [fb, him1] using (mem_sdiff.mp hfb_S).2⟩
    rcases mem_union.mp hfa with ha1 | ha2 <;> rcases mem_union.mp hfb with hb1 | hb2
    · exact isIndepSet_neighborSet_of_triangleFree G htri a0
        ((G.mem_neighborFinset a0 _).mp ha1) ((G.mem_neighborFinset a0 _).mp hb1) hadj_ab.ne hadj_ab
    · let m := ((j.val + a.val + 1) % C.length + C.length - i0.val) % C.length
      obtain ⟨h3m, hmc, him, him1, hm_not, hm1_not⟩ := hW3_prep m rfl
      obtain ⟨_, _, hnextX, hmin_i0⟩ := z32 hXsub hX2 i0
      have harc3 : aL C X i0 = 3 := by unfold gL at hi0_len; omega
      have hW3' := hW3 i0 2 m le_rfl h3m hmc hi0X (by simpa [harc3] using hnextX)
        (fun s hs1 hs2 => hmin_i0 s hs1 (by omega)) hm_not hm1_not
      exact hW3'.1 ⟨by simpa [a0, gE, cN, him] using (G.mem_neighborFinset a0 _).mp ha1,
        by simpa [b0, gR, hi0_len, him1] using (G.mem_neighborFinset b0 _).mp hb2⟩
    · let m := ((j.val + a.val + 1) % C.length + C.length - i0.val) % C.length
      obtain ⟨h3m, hmc, him, him1, hm_not, hm1_not⟩ := hW3_prep m rfl
      obtain ⟨_, _, hnextX, hmin_i0⟩ := z32 hXsub hX2 i0
      have harc3 : aL C X i0 = 3 := by unfold gL at hi0_len; omega
      have hW3' := hW3 i0 2 m le_rfl h3m hmc hi0X (by simpa [harc3] using hnextX)
        (fun s hs1 hs2 => hmin_i0 s hs1 (by omega)) hm_not hm1_not
      exact hW3'.2 ⟨by simpa [b0, gR, hi0_len, him] using (G.mem_neighborFinset b0 _).mp ha2,
        by simpa [a0, gE, cN, him1] using (G.mem_neighborFinset a0 _).mp hb1⟩
    · exact isIndepSet_neighborSet_of_triangleFree G htri b0
        ((G.mem_neighborFinset b0 _).mp ha2) ((G.mem_neighborFinset b0 _).mp hb2) hadj_ab.ne hadj_ab
  have hper_j : ∀ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card) ≤
        gL C X j + gL C X j % 2 := by
    intro j hj
    let L := gL C X j
    let f : Fin L → V := fun s => C[(j.val + s.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    let A : Finset (Fin L) := univ.filter (fun s => f s ∈ G.neighborFinset a0 ∪ G.neighborFinset b0)
    have hcard_le : (G.neighborFinset a0 ∩ oA C X j).card +
        (G.neighborFinset b0 ∩ oA C X j).card ≤ A.card := by
      have hd : Disjoint (G.neighborFinset a0 ∩ oA C X j) (G.neighborFinset b0 ∩ oA C X j) :=
        hdisj_ab.mono inter_subset_left inter_subset_left
      rw [← card_union_of_disjoint hd]
      have hsub : (G.neighborFinset a0 ∩ oA C X j) ∪ (G.neighborFinset b0 ∩ oA C X j) ⊆ A.image f := by
        intro z hz
        have hopen : z ∈ oA C X j := by
          rcases mem_union.mp hz with h | h <;> exact (mem_inter.mp h).2
        have hnb : z ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
          rcases mem_union.mp hz with h | h
          · exact mem_union_left _ (mem_inter.mp h).1
          · exact mem_union_right _ (mem_inter.mp h).1
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hopen
        have hs' := mem_Icc.mp hs
        refine mem_image.mpr ⟨⟨s - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · have : j.val + (s - 1) + 1 = j.val + s := by omega
          simpa [f, this] using hnb
        · have : j.val + (s - 1) + 1 = j.val + s := by omega
          simp [f, this]
      exact (card_le_card hsub).trans card_image_le
    have hsharp := z16 L A (fun a b hab ⟨ha, hb⟩ =>
      hno_consec_j j hj a b hab ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
    omega
  have hdeg_split : ∀ u ∈ ({a0, b0} : Finset V),
      (G.neighborFinset u).card =
        (G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ W').card +
        (G.neighborFinset u ∩ oA C X i0).card +
        ∑ j ∈ IX_S.erase i0, (G.neighborFinset u ∩ oA C X j).card := by
    intro u hu
    have hu_notY : ∀ z ∈ insert w Y, z ∉ G.neighborFinset u := by
      rcases mem_insert.mp hu with rfl | hu2
      · exact fun z hz => (hdisj_ab_Y z hz).1
      · rw [mem_singleton.mp hu2]; exact fun z hz => (hdisj_ab_Y z hz).2
    have hdisj_arcs : (IX_S.erase i0 : Set (Fin C.length)).PairwiseDisjoint
        (fun j => G.neighborFinset u ∩ oA C X j) := by
      intro a ha b hb hab
      exact (z36 hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp (mem_erase.mp (mem_coe.mp ha)).2).1).2
        (mem_filter.mp (mem_filter.mp (mem_erase.mp (mem_coe.mp hb)).2).1).2 hab).mono
        inter_subset_right inter_subset_right
    let Srest := (IX_S.erase i0).biUnion (oA C X)
    have hrest_card : (G.neighborFinset u ∩ Srest).card =
        ∑ j ∈ IX_S.erase i0, (G.neighborFinset u ∩ oA C X j).card := by
      have : G.neighborFinset u ∩ Srest =
          (IX_S.erase i0).biUnion (fun j => G.neighborFinset u ∩ oA C X j) := inter_biUnion _ _ _
      rw [this, card_biUnion hdisj_arcs]
    rw [← hrest_card]
    have hU : G.neighborFinset u =
        (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ W') ∪
        (G.neighborFinset u ∩ oA C X i0) ∪ (G.neighborFinset u ∩ Srest) := by
      ext z
      simp only [mem_union, mem_inter]
      constructor
      · intro hz
        by_cases hzC : z ∈ C.toFinset
        · by_cases hzX : z ∈ X
          · exact Or.inl (Or.inl (Or.inl ⟨hz, hzX⟩))
          · by_cases hzY : z ∈ Y
            · exact (hu_notY z (mem_insert_of_mem hzY) hz).elim
            · have hzS : z ∈ S := mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩
              rw [hS_eq] at hzS
              obtain ⟨j, hjS, hzj⟩ := mem_biUnion.mp hzS
              by_cases hji : j = i0
              · subst hji; exact Or.inl (Or.inr ⟨hz, hzj⟩)
              · exact Or.inr ⟨hz, mem_biUnion.mpr ⟨j, mem_erase.mpr ⟨hji, hjS⟩, hzj⟩⟩
        · have hzw : z ≠ w := fun e => hu_notY w (mem_insert_self w Y) (e ▸ hz)
          exact Or.inl (Or.inl (Or.inr ⟨hz, mem_erase.mpr ⟨hzw, mem_sdiff.mpr ⟨mem_univ z, hzC⟩⟩⟩))
      · rintro (((h | h) | h) | h) <;> exact h.1
    have hd1 : Disjoint (G.neighborFinset u ∩ X) (G.neighborFinset u ∩ W') :=
      (Finset.disjoint_left.mpr fun z hzX hzW =>
        (mem_sdiff.mp (mem_erase.mp hzW).2).2 (hXsub hzX)).mono inter_subset_right inter_subset_right
    have hd2 : Disjoint ((G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ W'))
        (G.neighborFinset u ∩ oA C X i0) := by
      rw [disjoint_union_left]
      exact ⟨(z35 hXsub hX2 i0).symm.mono inter_subset_right inter_subset_right,
        (Finset.disjoint_left.mpr fun z hzW hzO =>
          (mem_sdiff.mp (mem_erase.mp hzW).2).2 (mem_sdiff.mp (hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, hi0S, hzO⟩)).1).mono
          inter_subset_right inter_subset_right⟩
    have hd3 : Disjoint ((G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ W') ∪
        (G.neighborFinset u ∩ oA C X i0)) (G.neighborFinset u ∩ Srest) := by
      rw [disjoint_union_left, disjoint_union_left]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact (Finset.disjoint_left.mpr fun z hzX hzR => by
          obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hzR
          exact Finset.disjoint_left.mp (z35 hXsub hX2 j) hzj hzX).mono
          inter_subset_right inter_subset_right
      · exact (Finset.disjoint_left.mpr fun z hzW hzR => by
          obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzR
          exact (mem_sdiff.mp (mem_erase.mp hzW).2).2
            (mem_sdiff.mp (hS_eq.symm ▸ mem_biUnion.mpr ⟨j, (mem_erase.mp hj).2, hzj⟩)).1).mono
          inter_subset_right inter_subset_right
      · exact (Finset.disjoint_left.mpr fun z hzO hzR => by
          obtain ⟨j, hj, hzj⟩ := mem_biUnion.mp hzR
          have hjne : j ≠ i0 := (mem_erase.mp hj).1
          have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_erase.mp hj).2).1).2
          exact Finset.disjoint_left.mp (z36 hC.2.1 hXsub hX2 hi0X hjX hjne.symm) hzO hzj).mono
          inter_subset_right inter_subset_right
    conv_lhs => rw [hU]
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hi0_nb_a : (G.neighborFinset a0 ∩ oA C X i0).card = 1 := by
    have heq : G.neighborFinset a0 ∩ oA C X i0 = {b0} := by
      ext z; rw [hopen_i0]; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl⟩; exact (h1.ne rfl).elim; rfl
      · rintro rfl; exact ⟨ha0b0, Or.inr rfl⟩
    rw [heq, card_singleton]
  have hi0_nb_b : (G.neighborFinset b0 ∩ oA C X i0).card = 1 := by
    have heq : G.neighborFinset b0 ∩ oA C X i0 = {a0} := by
      ext z; rw [hopen_i0]; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl⟩; rfl; exact (h1.ne rfl).elim
      · rintro rfl; exact ⟨ha0b0.symm, Or.inl rfl⟩
    rw [heq, card_singleton]
  have hX_le : (G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card ≤ X.card := by
    rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hW'_le : (G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card ≤ W'.card := by
    rw [← card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left)]
    exact card_le_card (union_subset inter_subset_right inter_subset_right)
  have hsum_2L : ∑ j ∈ IX_S.erase i0, (2 * gL C X j - 2) + 2 * (IX_S.card - 1) =
      2 * (S.card - 2) := by
    have h1 : ∑ j ∈ IX_S.erase i0, ((2 * gL C X j - 2) + 2) =
        ∑ j ∈ IX_S.erase i0, (2 * gL C X j) :=
      sum_congr rfl fun j hj => by
        have h2 : 2 ≤ gL C X j := (mem_filter.mp (mem_erase.mp hj).2).2; omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem hi0S] at h1
    have h2 : ∑ j ∈ IX_S.erase i0, (2 * gL C X j) = 2 * ∑ j ∈ IX_S.erase i0, gL C X j := by
      rw [mul_sum]
    have h3 : (∑ j ∈ IX_S.erase i0, gL C X j) + gL C X i0 = S.card := by
      rw [hS_card, add_comm]; exact add_sum_erase _ _ hi0S
    rw [hi0_len] at h3
    omega
  have hcard_all : X.card + Y.card + S.card + W.card = Fintype.card V := by
    have h1 : S.card + (X ∪ Y).card = C.toFinset.card :=
      card_sdiff_add_card_eq_card (union_subset hXsub hYsub)
    have h2 : W.card + C.toFinset.card = (univ : Finset V).card :=
      card_sdiff_add_card_eq_card (subset_univ C.toFinset)
    rw [card_union_of_disjoint hdisjXY] at h1
    rw [card_univ] at h2
    omega
  have hwW : w ∈ W := mem_sdiff.mpr ⟨mem_univ w, by simpa using hw⟩
  have hW'_card : W'.card + 1 = W.card := by
    have h1 : W'.card = W.card - 1 := card_erase_of_mem hwW
    have hpos : 1 ≤ W.card := card_pos.mpr ⟨w, hwW⟩
    omega
  have hda : K ≤ (G.neighborFinset a0).card := connectivity_le_neighbor_card a0
  have hdb : K ≤ (G.neighborFinset b0).card := connectivity_le_neighbor_card b0
  have hsplit_a := hdeg_split a0 (mem_insert_self a0 {b0})
  have hsplit_b := hdeg_split b0 (mem_insert_of_mem (mem_singleton_self b0))
  rw [hi0_nb_a] at hsplit_a
  rw [hi0_nb_b] at hsplit_b
  have hsum_ab_rest : 2 * ((∑ j ∈ IX_S.erase i0, (G.neighborFinset a0 ∩ oA C X j).card) +
      (∑ j ∈ IX_S.erase i0, (G.neighborFinset b0 ∩ oA C X j).card)) =
      ∑ j ∈ IX_S.erase i0, 2 * ((G.neighborFinset a0 ∩ oA C X j).card +
        (G.neighborFinset b0 ∩ oA C X j).card) := by
    rw [← sum_add_distrib, mul_sum]
  have hIX_S_pos : 1 ≤ IX_S.card := card_pos.mpr ⟨i0, hi0S⟩
  have hS_ge2 : 2 ≤ S.card := by
    have := add_sum_erase IX_S (gL C X) hi0S
    rw [← hS_card, hi0_len] at this; omega
  have h4K : 4 * K ≤ 2 * ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) +
      2 * ((G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i0,
        2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card) := by
    linarith
  have htot : 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i0, (2 * gL C X j - 2) =
      2 * (Fintype.card V - X.card) := by omega
  dsimp only
  refine ⟨hdisj_ab, hX_le, hW'_le, fun j hj => ⟨hper_j j hj, fun heq hj3 =>
    z40 C hc3 X a0 b0 j hj3 hdisj_ab (by
      have heq' : 2 * ((G.neighborFinset a0 ∩ oA C X j).card +
          (G.neighborFinset b0 ∩ oA C X j).card) = gL C X j + gL C X j % 2 := heq
      omega) (hno_consec_j j hj)⟩,
    h4K, htot⟩
omit [Fintype V] in
private lemma z42 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C)
    (hCmax : ∀ D : List V, SC G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cN C.length i.val]'(z18 (by have := i.isLt; omega)))
              (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cP C.length i.val]'(z17 (by have := i.isLt; omega)))
              (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))
    (i0 j : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X)
    (hi0_len : gL C X i0 = 2) (hj_len : gL C X j = 3)
    (hw_x1 : G.Adj w (C[i0.val]'i0.isLt))
    (hw_x2 : G.Adj w (C[(nX C X i0).val]'(nX C X i0).isLt))
    (hu_hit : G.Adj (gE C i0) (C[j.val]'j.isLt) ∨ G.Adj (gR C X i0) (C[j.val]'j.isLt))
    (hv_hit : G.Adj (gE C i0) (C[(nX C X j).val]'(nX C X j).isLt) ∨
      G.Adj (gR C X i0) (C[(nX C X j).val]'(nX C X j).isLt))
    (hj_ends : (G.Adj (gE C i0) (gE C j) ∨ G.Adj (gR C X i0) (gE C j)) ∧
      (G.Adj (gE C i0) (gR C X j) ∨ G.Adj (gR C X i0) (gR C X j))) :
    False := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  have hij : i0 ≠ j := fun e => by subst e; omega
  let a0 := gE C i0
  let b0 := gR C X i0
  let aj := gE C j
  let mj := C[(j.val + 2) % C.length]'(Nat.mod_lt _ (by omega))
  let bj := gR C X j
  have hna0_aj : ¬ G.Adj a0 aj := hW2a i0 j hij hi0X hjX
  have hnb0_bj : ¬ G.Adj b0 bj := by
    let n0 := nX C X i0
    let nj := nX C X j
    have hn0X : C[n0.val]'n0.isLt ∈ X := (z32 hXsub hX2 i0).2.2.1
    have hnjX : C[nj.val]'nj.isLt ∈ X := (z32 hXsub hX2 j).2.2.1
    have hn_ne : n0 ≠ nj := fun e => hij (z37 hXsub hX2
      (mem_filter.mpr ⟨mem_univ i0, hi0X⟩) (mem_filter.mpr ⟨mem_univ j, hjX⟩) e)
    have hprev0 : cP C.length n0.val = (i0.val + gL C X i0) % C.length := by
      have harc3 : aL C X i0 = 3 := by unfold gL at hi0_len; omega
      have h1 := z23 (by omega) (by omega : 1 ≤ aL C X i0) n0.isLt rfl
      simpa [gL] using h1.symm
    have hprevj : cP C.length nj.val = (j.val + gL C X j) % C.length := by
      have harc4 : aL C X j = 4 := by unfold gL at hj_len; omega
      have h1 := z23 (by omega) (by omega : 1 ≤ aL C X j) nj.isLt rfl
      simpa [gL] using h1.symm
    have := hW2b n0 nj hn_ne hn0X hnjX
    simpa [b0, bj, gR, hprev0, hprevj] using this
  have hb0_aj : G.Adj b0 aj := hj_ends.1.resolve_left hna0_aj
  have ha0_bj : G.Adj a0 bj := hj_ends.2.resolve_right hnb0_bj
  let u := C[j.val]'j.isLt
  let v := C[(nX C X j).val]'(nX C X j).isLt
  let x1 := C[i0.val]'i0.isLt
  let x2 := C[(nX C X i0).val]'(nX C X i0).isLt
  have hvX : v ∈ X := (z32 hXsub hX2 j).2.2.1
  have hx2X : x2 ∈ X := (z32 hXsub hX2 i0).2.2.1
  have hu_aj : G.Adj u aj := by
    have hstep := isSimpleCycle_adj_mod hC j.val
    simpa [u, aj, gE, cN, Nat.mod_eq_of_lt j.isLt] using hstep
  have hv_bj : G.Adj v bj := by
    have hstep := isSimpleCycle_adj_mod hC ((j.val + gL C X j) % C.length)
    have hmod0 : (j.val + gL C X j) % C.length % C.length = (j.val + gL C X j) % C.length :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have h1j : 1 ≤ aL C X j := (z32 hXsub hX2 j).1
    have hnext_eq : ((j.val + gL C X j) % C.length + 1) % C.length = (nX C X j).val := by
      dsimp only [nX]; unfold gL; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have hstep' : G.Adj bj v := by simpa [v, bj, gR, hmod0, hnext_eq] using hstep
    exact hstep'.symm
  have hu_a0 : G.Adj u a0 := by
    have hnu_b0 : ¬ G.Adj b0 u := fun h =>
      isIndepSet_neighborSet_of_triangleFree G htri aj hu_aj.symm hb0_aj.symm h.ne.symm h.symm
    exact (hu_hit.resolve_right hnu_b0).symm
  have hv_b0 : G.Adj v b0 := by
    have hnv_a0 : ¬ G.Adj a0 v := fun h =>
      isIndepSet_neighborSet_of_triangleFree G htri bj hv_bj.symm ha0_bj.symm h.ne.symm h.symm
    exact (hv_hit.resolve_left hnv_a0).symm
  have haj_mj : G.Adj aj mj := by
    have hstep := isSimpleCycle_adj_mod hC ((j.val + 1) % C.length)
    have h1 : (j.val + 1) % C.length % C.length = (j.val + 1) % C.length := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have h2 : ((j.val + 1) % C.length + 1) % C.length = (j.val + 2) % C.length := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [aj, gE, cN, mj, h1, h2] using hstep
  have hmj_bj : G.Adj mj bj := by
    have hstep := isSimpleCycle_adj_mod hC ((j.val + 2) % C.length)
    have h1 : (j.val + 2) % C.length % C.length = (j.val + 2) % C.length := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have h2 : ((j.val + 2) % C.length + 1) % C.length = (j.val + gL C X j) % C.length := by
      rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [mj, bj, gR, h1, h2] using hstep
  let s0 := cN C.length i0.val
  have hs0 : s0 < C.length := z18 (by omega)
  let L0 := cA C s0
  have hL0path := z28 hC hs0
  have hL0len : L0.length = C.length := z25 (by omega)
  let p := (cN C.length j.val + C.length - s0) % C.length
  have hplt : p < C.length := Nat.mod_lt _ (by omega)
  have hsp : (s0 + p) % C.length = cN C.length j.val := z22 hs0 (z18 (by omega))
  have harc3 : aL C X i0 = 3 := by unfold gL at hi0_len; omega
  have harc4 : aL C X j = 4 := by unfold gL at hj_len; omega
  have hL0_0 : L0[0]'(by omega) = a0 := by
    rw [z29 hs0 (by omega)]; congr 1; simp [s0, Nat.mod_eq_of_lt hs0]
  have hL0_1 : L0[1]'(by omega) = b0 := by
    rw [z29 hs0 (by omega)]; congr 1
    unfold s0 cN; rw [hi0_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_2 : L0[2]'(by omega) = x2 := by
    rw [z29 hs0 (by omega)]; congr 1
    dsimp only [s0, cN, nX]; rw [harc3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_last : L0[C.length - 1]'(by omega) = x1 := by
    have h1 := z30 hs0 hL0path.1
    rw [List.getLast_eq_getElem] at h1
    have h2 : L0[L0.length - 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
    rw [← h2, h1]; congr 1; exact z19 (by omega) i0.isLt
  have hL0_p : L0[p]'(by omega) = aj := by
    rw [z29 hs0 hplt]; congr 1
  have hp_ge3 : 3 ≤ p := by
    by_contra! hlt
    have hdisj_ij := z36 hC.2.1 hXsub hX2 hi0X hjX hij
    have haj_open : aj ∈ oA C X j := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hcase : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hcase with h0 | h1 | h2
    · have hp0 : L0[p]'(by omega) = L0[0]'(by omega) := by congr 1
      have heq : aj = a0 := hL0_p.symm.trans (hp0.trans hL0_0)
      have ha0_open : a0 ∈ oA C X i0 := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hdisj_ij ha0_open (heq ▸ haj_open)
    · have hp1 : L0[p]'(by omega) = L0[1]'(by omega) := by congr 1
      have heq : aj = b0 := hL0_p.symm.trans (hp1.trans hL0_1)
      have hb0_open : b0 ∈ oA C X i0 :=
        mem_image.mpr ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [b0, gR, hi0_len]⟩
      exact Finset.disjoint_left.mp hdisj_ij hb0_open (heq ▸ haj_open)
    · have hp2 : L0[p]'(by omega) = L0[2]'(by omega) := by congr 1
      have heq : aj = x2 := hL0_p.symm.trans (hp2.trans hL0_2)
      exact Finset.disjoint_left.mp (z35 hXsub hX2 j) haj_open (heq ▸ hx2X)
  have hp_lt3 : p + 3 < C.length := by
    by_contra! hge
    have hopen_disj := z35 hXsub hX2 j
    have hcase : p = C.length - 1 ∨ p = C.length - 2 ∨ p = C.length - 3 := by omega
    rcases hcase with h1 | h2 | h3
    · have hp1 : L0[p]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1
      have heq : aj = x1 := hL0_p.symm.trans (hp1.trans hL0_last)
      have haj_open : aj ∈ oA C X j := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hopen_disj haj_open (heq ▸ hi0X)
    · have hmj_eq : L0[p + 1]'(by omega) = mj := by
        rw [z29 hs0 (by omega)]; congr 1
        have h' := z24 (z18 (by omega)) hsp
        unfold cN at h'; rw [Nat.add_mod ((j.val + 1) % C.length), Nat.mod_mod, ← Nat.add_mod] at h'; exact h'
      have hp1 : L0[p + 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
      have heq : mj = x1 := hmj_eq.symm.trans (hp1.trans hL0_last)
      have hmj_open : mj ∈ oA C X j := mem_image.mpr ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hopen_disj hmj_open (heq ▸ hi0X)
    · have hbj_eq : L0[p + 2]'(by omega) = bj := by
        rw [z29 hs0 (by omega)]; congr 1
        have h' : (s0 + (p + 2)) % C.length = ((s0 + p) % C.length + 2) % C.length := by
          rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h', hsp]; unfold cN; rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hp2 : L0[p + 2]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
      have heq : bj = x1 := hbj_eq.symm.trans (hp2.trans hL0_last)
      have hbj_open : bj ∈ oA C X j :=
        mem_image.mpr ⟨3, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [bj, gR, hj_len]⟩
      exact Finset.disjoint_left.mp hopen_disj hbj_open (heq ▸ hi0X)
  have hL0_pm1 : L0[p - 1]'(by omega) = u := by
    rw [z29 hs0 (by omega)]; congr 1
    have h1 := z23 (by omega) (by omega) (z18 (by omega)) hsp
    rwa [z19 (by omega) j.isLt] at h1
  have hL0_p1 : L0[p + 1]'(by omega) = mj := by
    rw [z29 hs0 (by omega)]; congr 1
    have h1 := z24 (z18 (by omega)) hsp
    unfold cN at h1; rw [Nat.add_mod ((j.val + 1) % C.length), Nat.mod_mod, ← Nat.add_mod] at h1; exact h1
  have hL0_p2 : L0[p + 2]'(by omega) = bj := by
    rw [z29 hs0 (by omega)]; congr 1
    have h' : (s0 + (p + 2)) % C.length = ((s0 + p) % C.length + 2) % C.length := by
      rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h', hsp]; unfold cN; rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_p3 : L0[p + 3]'(by omega) = v := by
    rw [z29 hs0 (by omega)]; congr 1
    have h' : (s0 + (p + 3)) % C.length = ((s0 + p) % C.length + 3) % C.length := by
      rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h', hsp]; dsimp only [cN, nX]; rw [harc4, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  let P1 := (L0.drop 2).take (p - 2)
  let P2 := L0.drop (p + 3)
  have hP1len : P1.length = p - 2 := by simp [P1, hL0len]; omega
  have hP2len : P2.length = C.length - (p + 3) := by simp [P2, hL0len]
  have hP1ne : P1 ≠ [] := by intro h; rw [h] at hP1len; simp at hP1len; omega
  have hP2ne : P2 ≠ [] := by intro h; rw [h] at hP2len; simp at hP2len; omega
  have hL0split : L0 = [a0, b0] ++ P1 ++ [aj, mj, bj] ++ P2 := by
    have htake2 : L0.take 2 = [a0, b0] := by
      have h1 := List.take_succ_eq_append_getElem (l := L0) (i := 1) (by omega)
      have h0 := List.take_succ_eq_append_getElem (l := L0) (i := 0) (by omega)
      simp only [List.take_zero, List.nil_append] at h0
      rw [h1, h0, hL0_0, hL0_1]; rfl
    have htake3 : (L0.drop p).take 3 = [aj, mj, bj] := by
      have h2 := List.take_succ_eq_append_getElem (l := L0.drop p) (i := 2) (by simp [hL0len]; omega)
      have h1 := List.take_succ_eq_append_getElem (l := L0.drop p) (i := 1) (by simp [hL0len]; omega)
      have h0 := List.take_succ_eq_append_getElem (l := L0.drop p) (i := 0) (by simp [hL0len]; omega)
      simp only [List.take_zero, List.nil_append, List.getElem_drop, add_zero] at h0 h1 h2
      rw [h2, h1, h0, hL0_p, hL0_p1, hL0_p2]; rfl
    have hmid : [aj, mj, bj] ++ P2 = L0.drop p := by
      have hd : P2 = (L0.drop p).drop 3 := by simp only [P2, List.drop_drop]
      rw [← htake3, hd, List.take_append_drop]
    have hmid2 : P1 ++ ([aj, mj, bj] ++ P2) = L0.drop 2 := by
      rw [hmid]
      have hd : L0.drop p = (L0.drop 2).drop (p - 2) := by rw [List.drop_drop]; congr 1; omega
      rw [hd, List.take_append_drop]
    rw [List.append_assoc, List.append_assoc, hmid2, ← htake2, List.take_append_drop]
  let D := [w] ++ P1 ++ [a0, bj, mj, aj, b0] ++ P2
  have hDlen : D.length = C.length + 1 := by simp [D, hP1len, hP2len]; omega
  have hDne : D ≠ [] := by simp [D]
  have hDnodup : D.Nodup := by
    have hn : L0.Nodup := hL0path.2.1
    rw [hL0split, List.nodup_append, List.nodup_append, List.nodup_append] at hn
    rcases hn with ⟨⟨⟨hab_nd, hP1_nd, hd_ab_P1⟩, h3_nd, hd_abP1_3⟩, hP2_nd, hd_rest_P2⟩
    have hw_notL0 : w ∉ L0 := fun h => hw (z26.mp h)
    rw [hL0split] at hw_notL0
    have h5_nd : ([a0, bj, mj, aj, b0] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hab_nd h3_nd ⊢
      have hd_a0_3 : ∀ z ∈ ([aj, mj, bj] : List V), a0 ≠ z := fun z hz =>
        hd_abP1_3 a0 (List.mem_append_left _ (by simp)) z hz
      have hd_b0_3 : ∀ z ∈ ([aj, mj, bj] : List V), b0 ≠ z := fun z hz =>
        hd_abP1_3 b0 (List.mem_append_left _ (by simp)) z hz
      refine ⟨⟨hd_a0_3 bj (by simp), hd_a0_3 mj (by simp), hd_a0_3 aj (by simp), hab_nd⟩,
        ⟨Ne.symm h3_nd.2, Ne.symm h3_nd.1.2, (hd_b0_3 bj (by simp)).symm⟩,
        ⟨Ne.symm h3_nd.1.1, (hd_b0_3 mj (by simp)).symm⟩, (hd_b0_3 aj (by simp)).symm⟩
    rw [List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨List.nodup_singleton w, hP1_nd, fun a ha b hb => by
      rw [List.mem_singleton.mp ha]; intro e; subst e
      exact hw_notL0 (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb)))⟩,
      h5_nd, fun a ha b hb => ?_⟩, hP2_nd, fun a ha b hb => ?_⟩
    · rcases List.mem_append.mp ha with haw | haP1
      · rw [List.mem_singleton.mp haw]; intro e; subst e
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact hw_notL0 (by simp)
        · exact hw_notL0 (by simp)
        · exact hw_notL0 (by simp)
        · exact hw_notL0 (by simp)
        · exact hw_notL0 (by simp)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact (hd_ab_P1 a0 (by simp) a haP1).symm
        · exact hd_abP1_3 a (List.mem_append_right _ haP1) bj (by simp)
        · exact hd_abP1_3 a (List.mem_append_right _ haP1) mj (by simp)
        · exact hd_abP1_3 a (List.mem_append_right _ haP1) aj (by simp)
        · exact (hd_ab_P1 b0 (by simp) a haP1).symm
    · rcases List.mem_append.mp ha with ha1 | ha5
      · rcases List.mem_append.mp ha1 with haw | haP1
        · rw [List.mem_singleton.mp haw]; intro e; subst e
          exact hw_notL0 (List.mem_append_right _ hb)
        · exact hd_rest_P2 a (List.mem_append_left _ (List.mem_append_right _ haP1)) b hb
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha5
        rcases ha5 with rfl | rfl | rfl | rfl | rfl
        · exact hd_rest_P2 a0 (by simp) b hb
        · exact hd_rest_P2 bj (by simp) b hb
        · exact hd_rest_P2 mj (by simp) b hb
        · exact hd_rest_P2 aj (by simp) b hb
        · exact hd_rest_P2 b0 (by simp) b hb
  have hP1head : P1.head hP1ne = x2 := by
    rw [List.head_eq_getElem_zero]; simp only [P1, List.getElem_take, List.getElem_drop, add_zero]; exact hL0_2
  have hP1last : P1.getLast hP1ne = u := by
    rw [List.getLast_eq_getElem]
    have ha : P1[P1.length - 1]'(by omega) = P1[p - 2 - 1]'(by rw [hP1len]; omega) := by congr 1; omega
    rw [ha]; simp only [P1, List.getElem_take, List.getElem_drop]
    have hb : L0[2 + (p - 2 - 1)]'(by omega) = L0[p - 1]'(by omega) := by congr 1; omega
    rw [hb, hL0_pm1]
  have hP2head : P2.head hP2ne = v := by
    rw [List.head_eq_getElem_zero]; simp only [P2, List.getElem_drop, add_zero]; exact hL0_p3
  have hP2last : P2.getLast hP2ne = x1 := by
    simp only [P2, List.getLast_drop]
    rw [List.getLast_eq_getElem]
    have hb : L0[L0.length - 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
    rw [hb, hL0_last]
  have hDchain : D.IsChain G.Adj := by
    have h1 : ([w] ++ P1).IsChain G.Adj :=
      isChain_append_of_adj (by simp) ((hL0path.2.2.drop 2).take (p - 2)) (by simp) hP1ne
        (by rw [List.getLast_singleton, hP1head]; exact hw_x2)
    have h5ch : ([a0, bj, mj, aj, b0] : List V).IsChain G.Adj := by
      simp [List.isChain_cons_cons, ha0_bj, hmj_bj.symm, haj_mj.symm, hb0_aj.symm]
    have h2 : ([w] ++ P1 ++ [a0, bj, mj, aj, b0]).IsChain G.Adj :=
      isChain_append_of_adj h1 h5ch (by simp) (by simp)
        (by rw [List.getLast_append_of_ne_nil _ hP1ne, hP1last, List.head_cons]; exact hu_a0)
    exact isChain_append_of_adj h2 (hL0path.2.2.drop (p + 3)) (by simp) hP2ne
      (by rw [List.getLast_append_of_ne_nil _ (by simp), List.getLast_cons (by simp),
        List.getLast_cons (by simp), List.getLast_cons (by simp), List.getLast_cons (by simp),
        List.getLast_singleton, hP2head]; exact hv_b0.symm)
  have hDhead : D.head hDne = w := by simp [D]
  have hDlast : D.getLast hDne = x1 := by
    rw [List.getLast_append_of_ne_nil _ hP2ne, hP2last]
  have hDcyc : SC G D :=
    ⟨by omega, hDnodup, hDchain, hDne, by rw [hDlast, hDhead]; exact hw_x1.symm⟩
  have := hCmax D hDcyc
  omega
private lemma z43 {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.Nonempty) (f : α → ℕ) :
    ∃ x ∈ U, U.card * f x ≤ ∑ y ∈ U, f y := by
  obtain ⟨x, hxU, hxmin⟩ := exists_min_image U f hU
  refine ⟨x, hxU, ?_⟩
  calc U.card * f x = ∑ _y ∈ U, f x := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ U, f y := sum_le_sum hxmin
private lemma z44 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C)
    (hCmax : ∀ D : List V, SC G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset)
    (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cN C.length i.val]'(z18 (by have := i.isLt; omega)))
              (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cP C.length i.val]'(z17 (by have := i.isLt; omega)))
              (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : gL C X i0 = 2)
    (hw_x1 : G.Adj w (C[i0.val]'i0.isLt))
    (hw_x2 : G.Adj w (C[(nX C X i0).val]'(nX C X i0).isLt))
    (hbal_seg : ∀ j ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter (fun i => 2 ≤ gL C X i) |>.erase i0,
      2 * ((G.neighborFinset (gE C i0) ∩ oA C X j).card + (G.neighborFinset (gR C X i0) ∩ oA C X j).card) ≤
        gL C X j + gL C X j % 2 ∧
      (2 * ((G.neighborFinset (gE C i0) ∩ oA C X j).card + (G.neighborFinset (gR C X i0) ∩ oA C X j).card) =
          gL C X j + gL C X j % 2 → gL C X j = 3 →
        (G.Adj (gE C i0) (gE C j) ∨ G.Adj (gR C X i0) (gE C j)) ∧
        (G.Adj (gE C i0) (gR C X j) ∨ G.Adj (gR C X i0) (gR C X j))))
    (hdisj_ab : Disjoint (G.neighborFinset (gE C i0)) (G.neighborFinset (gR C X i0))) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
    let R3 := IX_S.filter (fun i => gL C X i = 3)
    let a0 := gE C i0
    let b0 := gR C X i0
    let mX := X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card)
    let r3Loss := ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card))
    2 * R3.card ≤ 4 * mX + r3Loss := by
  classical
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
  let R3 := IX_S.filter (fun i => gL C X i = 3)
  let a0 := gE C i0
  let b0 := gR C X i0
  let M := X \ ((G.neighborFinset a0 ∩ X) ∪ (G.neighborFinset b0 ∩ X))
  have hM_card : M.card = X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) := by
    have hsub : (G.neighborFinset a0 ∩ X) ∪ (G.neighborFinset b0 ∩ X) ⊆ X :=
      union_subset inter_subset_right inter_subset_right
    have hd : Disjoint (G.neighborFinset a0 ∩ X) (G.neighborFinset b0 ∩ X) :=
      hdisj_ab.mono inter_subset_left inter_subset_left
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint hd]
  let R3_bad := R3.filter (fun j => C[j.val]'j.isLt ∈ M ∨ C[(nX C X j).val]'(nX C X j).isLt ∈ M)
  let R3_good := R3.filter (fun j => ¬ (C[j.val]'j.isLt ∈ M ∨ C[(nX C X j).val]'(nX C X j).isLt ∈ M))
  have hR3_split : R3_bad.card + R3_good.card = R3.card :=
    card_filter_add_card_filter_not (s := R3)
      (p := fun j => C[j.val]'j.isLt ∈ M ∨ C[(nX C X j).val]'(nX C X j).isLt ∈ M)
  have hbad_le : R3_bad.card ≤ 2 * M.card := by
    let BL := R3.filter (fun j => C[j.val]'j.isLt ∈ M)
    let BR := R3.filter (fun j => C[(nX C X j).val]'(nX C X j).isLt ∈ M)
    have hsub : R3_bad ⊆ BL ∪ BR := fun j hj => by
      rcases (mem_filter.mp hj).2 with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hj).1, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hj).1, h2⟩)
    have hBL : BL.card ≤ M.card := by
      have hinj : Set.InjOn (fun j : Fin C.length => C[j.val]'j.isLt) (BL : Set (Fin C.length)) :=
        fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
      have himg : BL.image (fun j : Fin C.length => C[j.val]'j.isLt) ⊆ M := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2
      rw [← card_image_of_injOn hinj]; exact card_le_card himg
    have hBR : BR.card ≤ M.card := by
      have hinj : Set.InjOn (fun j : Fin C.length => C[(nX C X j).val]'(nX C X j).isLt) (BR : Set (Fin C.length)) :=
        fun a ha b hb heq => z37 hXsub hX2
          (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
          (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq))
      have himg : BR.image (fun j : Fin C.length => C[(nX C X j).val]'(nX C X j).isLt) ⊆ M := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2
      rw [← card_image_of_injOn hinj]; exact card_le_card himg
    exact (card_le_card hsub).trans ((card_union_le BL BR).trans (by omega))
  have hgood_loss : 2 * R3_good.card ≤ ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card)) := by
    calc 2 * R3_good.card = ∑ _j ∈ R3_good, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R3_good, ((gL C X j + gL C X j % 2) -
            2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card)) := by
          refine sum_le_sum fun j hj => ?_
          have hjR3 : j ∈ R3 := (mem_filter.mp hj).1
          have hjS : j ∈ IX_S := (mem_filter.mp hjR3).1
          have hj3 : gL C X j = 3 := (mem_filter.mp hjR3).2
          have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
          have hjne : j ≠ i0 := fun e => by subst e; omega
          have hbal := hbal_seg j (mem_erase.mpr ⟨hjne, hjS⟩)
          have hnotM := (mem_filter.mp hj).2
          have hu_notM : C[j.val]'j.isLt ∉ M := fun h => hnotM (Or.inl h)
          have hv_notM : C[(nX C X j).val]'(nX C X j).isLt ∉ M := fun h => hnotM (Or.inr h)
          have hu_hit : G.Adj a0 (C[j.val]'j.isLt) ∨ G.Adj b0 (C[j.val]'j.isLt) := by
            by_contra hnone
            exact hu_notM (mem_sdiff.mpr ⟨hjX, by simp [G.mem_neighborFinset, not_or.mp hnone]⟩)
          have hv_hit : G.Adj a0 (C[(nX C X j).val]'(nX C X j).isLt) ∨
              G.Adj b0 (C[(nX C X j).val]'(nX C X j).isLt) := by
            by_contra hnone
            exact hv_notM (mem_sdiff.mpr ⟨(z32 hXsub hX2 j).2.2.1,
              by simp [G.mem_neighborFinset, not_or.mp hnone]⟩)
          have hne_eq : 2 * ((G.neighborFinset a0 ∩ oA C X j).card +
              (G.neighborFinset b0 ∩ oA C X j).card) ≠ gL C X j + gL C X j % 2 := fun heq =>
            z42 htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i0 j hi0X hjX hi0_len hj3
              hw_x1 hw_x2 hu_hit hv_hit (hbal.2 heq hj3)
          have hle : 2 * ((G.neighborFinset a0 ∩ oA C X j).card +
              (G.neighborFinset b0 ∩ oA C X j).card) ≤ gL C X j + gL C X j % 2 := hbal.1
          rw [hj3] at hle hne_eq ⊢
          omega
      _ ≤ ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
            2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card)) :=
          sum_le_sum_of_subset (filter_subset _ _)
  dsimp only
  change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card)) +
    ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ oA C X j).card + (G.neighborFinset b0 ∩ oA C X j).card))
  omega
private def CE (D : List V) (u v : V) : Prop :=
  ∃ idx : Fin D.length, D[idx.val]'idx.isLt = u ∧
    D[(idx.val + 1) % D.length]'(Nat.mod_lt _ (by have := idx.isLt; omega)) = v
omit [Fintype V] [DecidableEq V] in
private lemma z45 {D : List V} (hD : SC G D) {u v : V} (he : CE D u v) :
    G.Adj u v := by
  obtain ⟨idx, h1, h2⟩ := he
  simpa [Nat.mod_eq_of_lt idx.isLt, h1, h2] using isSimpleCycle_adj_mod hD idx.val
omit [Fintype V] [DecidableEq V] in
private lemma z46 {D : List V} {u v : V} (he : CE D u v) : u ∈ D := by
  obtain ⟨idx, h1, _⟩ := he; rw [← h1]; exact List.getElem_mem _
omit [Fintype V] [DecidableEq V] in
private lemma z47 {D : List V} {u v : V} (he : CE D u v) : v ∈ D := by
  obtain ⟨idx, _, h2⟩ := he; rw [← h2]; exact List.getElem_mem _
omit [Fintype V] [DecidableEq V] in
private lemma z48
    (D : List V) (hD : SC G D) {u v : V} (he : CE D u v) :
    ∃ (P : List V) (hP : SP G P), P.length = D.length ∧
      P.head hP.1 = v ∧ P.getLast hP.1 = u ∧ ∀ z, z ∈ P ↔ z ∈ D := by
  obtain ⟨idx, hdu, hdv⟩ := he
  have hD3 : 3 ≤ D.length := hD.1
  let j := (idx.val + 1) % D.length
  have hj : j < D.length := Nat.mod_lt _ (by omega)
  let P := cA D j
  have hP : SP G P := z28 hD hj
  have hPlen : P.length = D.length := z25 (by omega)
  refine ⟨P, hP, hPlen, ?_, ?_, fun z => z26⟩
  · rw [List.head_eq_getElem_zero, z29 hj (by omega)]
    simpa [j, Nat.add_zero, Nat.mod_eq_of_lt hj] using hdv
  · rw [List.getLast_eq_getElem]
    have hget : P[P.length - 1]'(by omega) = P[D.length - 1]'(by omega) := by congr 1; omega
    rw [hget, z29 hj (by omega)]
    have hmod : (j + (D.length - 1)) % D.length = idx.val := by
      dsimp only [j]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show idx.val + 1 + (D.length - 1) = idx.val + D.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
    simpa [hmod] using hdu
omit [Fintype V] [DecidableEq V] in
private lemma z49
    (D : List V) (hD : SC G D) {u v : V} (he : CE D u v) :
    ∃ (P : List V) (hP : SP G P), P.length = D.length ∧
      P.head hP.1 = u ∧ P.getLast hP.1 = v ∧ ∀ z, z ∈ P ↔ z ∈ D := by
  obtain ⟨Q, hQ, hQlen, hQhead, hQlast, hQmem⟩ := z48 D hD he
  have hRne : Q.reverse ≠ [] := by simp [hQ.1]
  have hR : SP G Q.reverse := ⟨hRne, List.nodup_reverse.mpr hQ.2.1, isChain_reverse hQ.2.2⟩
  refine ⟨Q.reverse, hR, by simp [hQlen], ?_, ?_, fun z => by simp [hQmem]⟩
  · rw [List.head_reverse]; exact hQlast
  · rw [List.getLast_reverse]; exact hQhead
private structure SR (V : Type) where
  x1 : V
  a : V
  b : V
  x2 : V
  w : V
omit [Fintype V] [DecidableEq V] in
private lemma z50
    (D : List V) (hD : SC G D) (hD4 : 4 ≤ D.length)
    (k : ℕ) (hk : k < D.length) (w : V) (hw : w ∉ D)
    (hadj_prev : G.Adj (D[(k + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega))) w)
    (hadj_next : G.Adj w (D[(k + 2) % D.length]'(Nat.mod_lt _ (by omega)))) :
    let a := D[k]'hk
    let b := D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega))
    ∃ D' : List V,
      SC G D' ∧
      D'.length = D.length - 1 ∧
      (∀ z : V, z ∈ D' ↔ z = w ∨ (z ∈ D ∧ z ≠ a ∧ z ≠ b)) ∧
      (∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → CE D u v → CE D' u v) := by
  classical
  let a := D[k]'hk
  let b := D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega))
  let A := cA D k
  have hApath : SP G A := z28 hD hk
  have hAlen : A.length = D.length := z25 (by omega)
  have hA0 : A[0]'(by omega) = a := by rw [z29 hk (by omega)]; simp [a, Nat.mod_eq_of_lt hk]
  have hA1 : A[1]'(by omega) = b := by rw [z29 hk (by omega)]
  let R := A.drop 2
  have hRlen : R.length = D.length - 2 := by simp [R, hAlen]
  have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
  have hRnd : R.Nodup := hApath.2.1.drop
  have hRchain : R.IsChain G.Adj := hApath.2.2.drop 2
  have hw_notR : w ∉ R := fun h => hw (z26.mp (List.mem_of_mem_drop h))
  let D' := w :: R
  have hD'len : D'.length = D.length - 1 := by simp [D', hRlen]; omega
  have hD'nd : D'.Nodup := List.nodup_cons.mpr ⟨hw_notR, hRnd⟩
  have hR0 : R[0]'(by omega) = D[(k + 2) % D.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [R, List.getElem_drop, Nat.add_zero]; rw [z29 hk (by omega)]
  have hRlast : R.getLast hRne = D[(k + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getLast_eq_getElem]; simp only [R, List.getElem_drop, hRlen]
    have h1 : A[2 + (D.length - 2 - 1)]'(by omega) = A[D.length - 1]'(by omega) := by congr 1; omega
    rw [h1, z29 hk (by omega)]; congr 1; rw [show k + (D.length - 1) = k + D.length - 1 by omega]
  have hD'chain : D'.IsChain G.Adj := by
    refine List.isChain_cons.mpr ⟨fun x hx => ?_, hRchain⟩
    have hx0 : x = R[0]'(by omega) := by
      rw [← List.head_eq_getElem_zero hRne]; rw [List.head?_eq_some_head hRne] at hx
      exact (Option.some.inj hx).symm
    rw [hx0, hR0]; exact hadj_next
  have hD'cyc : SC G D' :=
    ⟨by omega, hD'nd, hD'chain, List.cons_ne_nil w R, by rw [List.getLast_cons hRne, hRlast]; exact hadj_prev⟩
  have hA_split : A = [a, b] ++ R := by
    have h1 := List.take_append_drop 2 A
    have ht2 : A.take 2 = [a, b] := by
      apply List.ext_getElem
      · simp [hAlen]; omega
      · intro i hi1 hi2; have : i = 0 ∨ i = 1 := by simp at hi2; omega
        rcases this with rfl | rfl <;> simp [hA0, hA1]
    rw [ht2] at h1; exact h1.symm
  have hmem : ∀ z : V, z ∈ D' ↔ z = w ∨ (z ∈ D ∧ z ≠ a ∧ z ≠ b) := by
    intro z; simp only [D', List.mem_cons]
    constructor
    · rintro (rfl | hzR)
      · exact Or.inl rfl
      · refine Or.inr ⟨z26.mp (List.mem_of_mem_drop hzR), ?_, ?_⟩
        · intro hza; subst hza
          have hnd2 : ([a, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp hnd2).1 (List.mem_cons_of_mem b hzR)
        · intro hzb; subst hzb
          have hnd2 : ([a, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1 hzR
    · rintro (rfl | ⟨hzD, hza, hzb⟩)
      · exact Or.inl rfl
      · right; have hzA : z ∈ A := z26.mpr hzD; rw [hA_split] at hzA
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hzA
        rcases hzA with rfl | rfl | hzR
        · exact (hza rfl).elim
        · exact (hzb rfl).elim
        · exact hzR
  have hedge : ∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → CE D u v → CE D' u v := by
    intro u v hua hub hva hvb ⟨idx, hdu, hdv⟩
    let m := (idx.val + D.length - k) % D.length
    have hm_lt : m < D.length := Nat.mod_lt _ (by omega)
    have hkm : (k + m) % D.length = idx.val := by
      dsimp only [m]
      by_cases hle : k ≤ idx.val
      · have h1 : (idx.val + D.length - k) % D.length = idx.val - k := by
          rw [show idx.val + D.length - k = (idx.val - k) + D.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show k + (idx.val - k) = idx.val by omega, Nat.mod_eq_of_lt idx.isLt]
      · have h1 : (idx.val + D.length - k) % D.length = idx.val + D.length - k := Nat.mod_eq_of_lt (by omega)
        rw [h1, show k + (idx.val + D.length - k) = idx.val + D.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
    have hAu : A[m]'(by omega) = u := by rw [z29 hk hm_lt]; simpa [hkm] using hdu
    have hAv : A[(m + 1) % D.length]'(by rw [hAlen]; exact Nat.mod_lt _ (by omega)) = v := by
      rw [z29 hk (Nat.mod_lt _ (by omega))]
      have h1 : (k + (m + 1) % D.length) % D.length = (idx.val + 1) % D.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k + (m + 1) = (k + m) + 1 by omega,
            Nat.add_mod, hkm, ← Nat.mod_eq_of_lt idx.isLt, ← Nat.add_mod, Nat.mod_eq_of_lt idx.isLt]
      simpa [h1] using hdv
    have hm_ge2 : 2 ≤ m := by
      by_contra! hm2; have : m = 0 ∨ m = 1 := by omega
      rcases this with hm0 | hm1
      · simp only [hm0] at hAu; exact hua (hAu.symm.trans hA0)
      · simp only [hm1] at hAu; exact hub (hAu.symm.trans hA1)
    have hm_lt_last : m + 1 < D.length := by
      by_contra! hge; have hmod0 : (m + 1) % D.length = 0 := by rw [show m + 1 = D.length by omega, Nat.mod_self]
      simp only [hmod0] at hAv; exact hva (hAv.symm.trans hA0)
    refine ⟨⟨m - 1, by omega⟩, ?_, ?_⟩
    · dsimp only [D']
      have hget : (w :: R)[m - 1]'(by rw [List.length_cons, hRlen]; omega) =
          (w :: R)[(m - 2) + 1]'(by rw [List.length_cons, hRlen]; omega) := by congr 1; omega
      rw [hget, List.getElem_cons_succ]; simp only [R, List.getElem_drop]
      simpa [show 2 + (m - 2) = m by omega] using hAu
    · have hmod_m : (m - 1 + 1) % D'.length = m := by rw [show m - 1 + 1 = m by omega, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod_m]; dsimp only [D']
      have hget : (w :: R)[m]'(by rw [List.length_cons, hRlen]; omega) =
          (w :: R)[(m - 1) + 1]'(by rw [List.length_cons, hRlen]; omega) := by congr 1; omega
      rw [hget, List.getElem_cons_succ]; simp only [R, List.getElem_drop]
      have hmod_v : (m + 1) % D.length = m + 1 := Nat.mod_eq_of_lt hm_lt_last
      simp only [hmod_v] at hAv
      simpa [show 2 + (m - 1) = m + 1 by omega] using hAv
  exact ⟨D', hD'cyc, hD'len, hmem, hedge⟩
omit [Fintype V] [DecidableEq V] in
private lemma z51
    (D : List V) (hD : SC G D) (hD4 : 4 ≤ D.length)
    (r : SR V) (hw : r.w ∉ D)
    (he1 : CE D r.x1 r.a) (he2 : CE D r.a r.b) (he3 : CE D r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2) :
    ∃ D' : List V,
      SC G D' ∧
      D'.length = D.length - 1 ∧
      (∀ z : V, z ∈ D' ↔ z = r.w ∨ (z ∈ D ∧ z ≠ r.a ∧ z ≠ r.b)) ∧
      (∀ u v : V, u ≠ r.a → u ≠ r.b → v ≠ r.a → v ≠ r.b → CE D u v → CE D' u v) := by
  obtain ⟨k, hka, hkb⟩ := he2
  obtain ⟨k1, hk1x, hk1a⟩ := he1
  obtain ⟨k3, hk3b, hk3x⟩ := he3
  have hk1_next : (k1.val + 1) % D.length = k.val :=
    (List.Nodup.getElem_inj_iff hD.2.1).mp (hk1a.trans hka.symm)
  have hk_prev : (k.val + D.length - 1) % D.length = k1.val := by
    rw [← hk1_next]
    by_cases hlast : k1.val + 1 < D.length
    · rw [Nat.mod_eq_of_lt hlast, show k1.val + 1 + D.length - 1 = k1.val + D.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
    · have hk1eq : k1.val = D.length - 1 := by omega
      rw [show k1.val + 1 = D.length by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]; exact hk1eq.symm
  have hk3_eq : k3.val = (k.val + 1) % D.length :=
    (List.Nodup.getElem_inj_iff hD.2.1).mp (hk3b.trans hkb.symm)
  have hk_next2 : (k.val + 2) % D.length = (k3.val + 1) % D.length := by
    rw [hk3_eq]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hadj_prev : G.Adj (D[(k.val + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega))) r.w := by
    have heq : D[(k.val + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega)) = r.x1 := by
      simpa [hk_prev] using hk1x
    rw [heq]; exact hadj1
  have hadj_next : G.Adj r.w (D[(k.val + 2) % D.length]'(Nat.mod_lt _ (by omega))) := by
    have heq : D[(k.val + 2) % D.length]'(Nat.mod_lt _ (by omega)) = r.x2 := by
      simpa [hk_next2] using hk3x
    rw [heq]; exact hadj2
  simpa [hka, hkb] using z50 D hD hD4 k.val k.isLt r.w hw hadj_prev hadj_next
omit [Fintype V] [DecidableEq V] in
private lemma z52
    (D : List V) (hD : SC G D) (hD5 : 5 ≤ D.length)
    (k : ℕ) (hk : k < D.length) (w : V) (hw : w ∉ D)
    (hadj_prev : G.Adj (D[(k + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega))) w)
    (hadj_next : G.Adj w (D[(k + 3) % D.length]'(Nat.mod_lt _ (by omega)))) :
    let a := D[k]'hk
    let m := D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega))
    let b := D[(k + 2) % D.length]'(Nat.mod_lt _ (by omega))
    ∃ D' : List V,
      SC G D' ∧
      D'.length = D.length - 2 ∧
      (∀ z : V, z ∈ D' ↔ z = w ∨ (z ∈ D ∧ z ≠ a ∧ z ≠ m ∧ z ≠ b)) ∧
      (∀ u v : V, u ≠ a → u ≠ m → u ≠ b → v ≠ a → v ≠ m → v ≠ b →
        CE D u v → CE D' u v) := by
  classical
  let a := D[k]'hk
  let m := D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega))
  let b := D[(k + 2) % D.length]'(Nat.mod_lt _ (by omega))
  let A := cA D k
  have hApath : SP G A := z28 hD hk
  have hAlen : A.length = D.length := z25 (by omega)
  have hA0 : A[0]'(by omega) = a := by rw [z29 hk (by omega)]; simp [a, Nat.mod_eq_of_lt hk]
  have hA1 : A[1]'(by omega) = m := by rw [z29 hk (by omega)]
  have hA2 : A[2]'(by omega) = b := by rw [z29 hk (by omega)]
  let R := A.drop 3
  have hRlen : R.length = D.length - 3 := by simp [R, hAlen]
  have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
  have hRnd : R.Nodup := hApath.2.1.drop
  have hRchain : R.IsChain G.Adj := hApath.2.2.drop 3
  have hw_notR : w ∉ R := fun h => hw (z26.mp (List.mem_of_mem_drop h))
  let D' := w :: R
  have hD'len : D'.length = D.length - 2 := by simp [D', hRlen]; omega
  have hD'nd : D'.Nodup := List.nodup_cons.mpr ⟨hw_notR, hRnd⟩
  have hR0 : R[0]'(by omega) = D[(k + 3) % D.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [R, List.getElem_drop, Nat.add_zero]; rw [z29 hk (by omega)]
  have hRlast : R.getLast hRne = D[(k + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getLast_eq_getElem]; simp only [R, List.getElem_drop, hRlen]
    have h1 : A[3 + (D.length - 3 - 1)]'(by omega) = A[D.length - 1]'(by omega) := by congr 1; omega
    rw [h1, z29 hk (by omega)]; congr 1; rw [show k + (D.length - 1) = k + D.length - 1 by omega]
  have hD'chain : D'.IsChain G.Adj := by
    refine List.isChain_cons.mpr ⟨fun x hx => ?_, hRchain⟩
    have hx0 : x = R[0]'(by omega) := by
      rw [← List.head_eq_getElem_zero hRne]; rw [List.head?_eq_some_head hRne] at hx
      exact (Option.some.inj hx).symm
    rw [hx0, hR0]; exact hadj_next
  have hD'cyc : SC G D' :=
    ⟨by omega, hD'nd, hD'chain, List.cons_ne_nil w R, by rw [List.getLast_cons hRne, hRlast]; exact hadj_prev⟩
  have hA_split : A = [a, m, b] ++ R := by
    have h1 := List.take_append_drop 3 A
    have ht3 : A.take 3 = [a, m, b] := by
      apply List.ext_getElem
      · simp [hAlen]; omega
      · intro i hi1 hi2; have : i = 0 ∨ i = 1 ∨ i = 2 := by simp at hi2; omega
        rcases this with rfl | rfl | rfl <;> simp [hA0, hA1, hA2]
    rw [ht3] at h1; exact h1.symm
  have hmem : ∀ z : V, z ∈ D' ↔ z = w ∨ (z ∈ D ∧ z ≠ a ∧ z ≠ m ∧ z ≠ b) := by
    intro z; simp only [D', List.mem_cons]
    constructor
    · rintro (rfl | hzR)
      · exact Or.inl rfl
      · refine Or.inr ⟨z26.mp (List.mem_of_mem_drop hzR), ?_, ?_, ?_⟩
        · intro e; subst e
          have hnd3 : ([a, m, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp hnd3).1 (List.mem_cons_of_mem m (List.mem_cons_of_mem b hzR))
        · intro e; subst e
          have hnd3 : ([a, m, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).1 (List.mem_cons_of_mem b hzR)
        · intro e; subst e
          have hnd3 : ([a, m, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd3).2).2).1 hzR
    · rintro (rfl | ⟨hzD, hza, hzm, hzb⟩)
      · exact Or.inl rfl
      · right; have hzA : z ∈ A := z26.mpr hzD; rw [hA_split] at hzA
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hzA
        rcases hzA with rfl | rfl | rfl | hzR
        · exact (hza rfl).elim
        · exact (hzm rfl).elim
        · exact (hzb rfl).elim
        · exact hzR
  have hedge : ∀ u v : V, u ≠ a → u ≠ m → u ≠ b → v ≠ a → v ≠ m → v ≠ b →
      CE D u v → CE D' u v := by
    intro u v hua hum hub hva hvm hvb ⟨idx, hdu, hdv⟩
    let r0 := (idx.val + D.length - k) % D.length
    have hr0_lt : r0 < D.length := Nat.mod_lt _ (by omega)
    have hkr0 : (k + r0) % D.length = idx.val := by
      dsimp only [r0]
      by_cases hle : k ≤ idx.val
      · have h1 : (idx.val + D.length - k) % D.length = idx.val - k := by
          rw [show idx.val + D.length - k = (idx.val - k) + D.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [h1, show k + (idx.val - k) = idx.val by omega, Nat.mod_eq_of_lt idx.isLt]
      · have h1 : (idx.val + D.length - k) % D.length = idx.val + D.length - k := Nat.mod_eq_of_lt (by omega)
        rw [h1, show k + (idx.val + D.length - k) = idx.val + D.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
    have hAu : A[r0]'(by omega) = u := by rw [z29 hk hr0_lt]; simpa [hkr0] using hdu
    have hAv : A[(r0 + 1) % D.length]'(by rw [hAlen]; exact Nat.mod_lt _ (by omega)) = v := by
      rw [z29 hk (Nat.mod_lt _ (by omega))]
      have h1 : (k + (r0 + 1) % D.length) % D.length = (idx.val + 1) % D.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show k + (r0 + 1) = (k + r0) + 1 by omega,
            Nat.add_mod, hkr0, ← Nat.mod_eq_of_lt idx.isLt, ← Nat.add_mod, Nat.mod_eq_of_lt idx.isLt]
      simpa [h1] using hdv
    have hr0_ge3 : 3 ≤ r0 := by
      by_contra! hr3; have : r0 = 0 ∨ r0 = 1 ∨ r0 = 2 := by omega
      rcases this with e | e | e
      · simp only [e] at hAu; exact hua (hAu.symm.trans hA0)
      · simp only [e] at hAu; exact hum (hAu.symm.trans hA1)
      · simp only [e] at hAu; exact hub (hAu.symm.trans hA2)
    have hr0_lt_last : r0 + 1 < D.length := by
      by_contra! hge; have hmod0 : (r0 + 1) % D.length = 0 := by rw [show r0 + 1 = D.length by omega, Nat.mod_self]
      simp only [hmod0] at hAv; exact hva (hAv.symm.trans hA0)
    refine ⟨⟨r0 - 2, by omega⟩, ?_, ?_⟩
    · dsimp only [D']
      have hget : (w :: R)[r0 - 2]'(by rw [List.length_cons, hRlen]; omega) =
          (w :: R)[(r0 - 3) + 1]'(by rw [List.length_cons, hRlen]; omega) := by congr 1; omega
      rw [hget, List.getElem_cons_succ]; simp only [R, List.getElem_drop]
      simpa [show 3 + (r0 - 3) = r0 by omega] using hAu
    · have hmod_r : (r0 - 2 + 1) % D'.length = r0 - 1 := by
        rw [show r0 - 2 + 1 = r0 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      simp only [hmod_r]; dsimp only [D']
      have hget : (w :: R)[r0 - 1]'(by rw [List.length_cons, hRlen]; omega) =
          (w :: R)[(r0 - 2) + 1]'(by rw [List.length_cons, hRlen]; omega) := by congr 1; omega
      rw [hget, List.getElem_cons_succ]; simp only [R, List.getElem_drop]
      have hmod_v : (r0 + 1) % D.length = r0 + 1 := Nat.mod_eq_of_lt hr0_lt_last
      simp only [hmod_v] at hAv
      simpa [show 3 + (r0 - 2) = r0 + 1 by omega] using hAv
  exact ⟨D', hD'cyc, hD'len, hmem, hedge⟩
omit [Fintype V] [DecidableEq V] in
private lemma z53
    (D : List V) (hD : SC G D) (hD5 : 5 ≤ D.length)
    (x1 a m b x2 w : V) (hw : w ∉ D)
    (he1 : CE D x1 a) (he2 : CE D a m) (he3 : CE D m b) (he4 : CE D b x2)
    (hadj1 : G.Adj x1 w) (hadj2 : G.Adj w x2) :
    ∃ D' : List V,
      SC G D' ∧
      D'.length = D.length - 2 ∧
      (∀ z : V, z ∈ D' ↔ z = w ∨ (z ∈ D ∧ z ≠ a ∧ z ≠ m ∧ z ≠ b)) ∧
      (∀ u v : V, u ≠ a → u ≠ m → u ≠ b → v ≠ a → v ≠ m → v ≠ b →
        CE D u v → CE D' u v) := by
  obtain ⟨k, hka, hkm⟩ := he2
  obtain ⟨k1, hk1x, hk1a⟩ := he1
  obtain ⟨k3, hk3m, hk3b⟩ := he3
  obtain ⟨k4, hk4b, hk4x⟩ := he4
  have hk1_next : (k1.val + 1) % D.length = k.val :=
    (List.Nodup.getElem_inj_iff hD.2.1).mp (hk1a.trans hka.symm)
  have hk_prev : (k.val + D.length - 1) % D.length = k1.val := by
    rw [← hk1_next]
    by_cases hlast : k1.val + 1 < D.length
    · rw [Nat.mod_eq_of_lt hlast, show k1.val + 1 + D.length - 1 = k1.val + D.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k1.isLt]
    · have hk1eq : k1.val = D.length - 1 := by omega
      rw [show k1.val + 1 = D.length by omega, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega)]; exact hk1eq.symm
  have hk3_eq : k3.val = (k.val + 1) % D.length :=
    (List.Nodup.getElem_inj_iff hD.2.1).mp (hk3m.trans hkm.symm)
  have hk4_eq : k4.val = (k.val + 2) % D.length := by
    have h1 : k4.val = (k3.val + 1) % D.length :=
      (List.Nodup.getElem_inj_iff hD.2.1).mp (hk4b.trans hk3b.symm)
    rw [h1, hk3_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hk_next3 : (k.val + 3) % D.length = (k4.val + 1) % D.length := by
    rw [hk4_eq]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hkb : D[(k.val + 2) % D.length]'(Nat.mod_lt _ (by omega)) = b := by
    simpa [hk4_eq] using hk4b
  have hadj_prev : G.Adj (D[(k.val + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega))) w := by
    have : D[(k.val + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega)) = x1 := by simpa [hk_prev] using hk1x
    rw [this]; exact hadj1
  have hadj_next : G.Adj w (D[(k.val + 3) % D.length]'(Nat.mod_lt _ (by omega))) := by
    have : D[(k.val + 3) % D.length]'(Nat.mod_lt _ (by omega)) = x2 := by simpa [hk_next3] using hk4x
    rw [this]; exact hadj2
  simpa [hka, hkm, hkb] using z52 D hD hD5 k.val k.isLt w hw hadj_prev hadj_next
omit [Fintype V] [DecidableEq V] in
private lemma z54
    (C : List V) (hC : SC G C)
    (hCmax : ∀ D : List V, SC G D → D.length ≤ C.length)
    (hC4 : 4 ≤ C.length)
    (r : SR V) (u : V)
    (hw : r.w ∉ C) (hu : u ∉ C) (hu_ne : u ≠ r.w)
    (he1 : CE C r.x1 r.a) (he2 : CE C r.a r.b) (he3 : CE C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (x y : V) (he : CE C x y)
    (hx_a : x ≠ r.a) (hx_b : x ≠ r.b) (hy_a : y ≠ r.a) (hy_b : y ≠ r.b)
    (hcases : (G.Adj u r.a ∧ ((G.Adj u x ∧ G.Adj r.b y) ∨ (G.Adj u y ∧ G.Adj r.b x))) ∨
              (G.Adj u r.b ∧ ((G.Adj u x ∧ G.Adj r.a y) ∨ (G.Adj u y ∧ G.Adj r.a x)))) :
    False := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    z51 C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : CE D x y := hDedge x y hx_a hx_b hy_a hy_b he
  have hab : G.Adj r.a r.b := z45 hC he2
  have haC : r.a ∈ C := z46 he2
  have hbC : r.b ∈ C := z47 he2
  have hkill : ∀ (P : List V) (hP : SP G P) (v1 v2 v3 : V),
      P.length = D.length → (∀ z, z ∈ P ↔ z ∈ D) →
      ([v1, v2, v3] : List V).Nodup → ([v1, v2, v3] : List V).IsChain G.Adj →
      v1 ∉ P → v2 ∉ P → v3 ∉ P →
      G.Adj (P.getLast hP.1) v1 → G.Adj v3 (P.head hP.1) → False := by
    intro P hP v1 v2 v3 hPlen hPmem h3nd h3ch hv1 hv2 hv3 hlast hhead
    let D2 := P ++ [v1, v2, v3]
    have hD2nd : D2.Nodup := List.nodup_append.mpr ⟨hP.2.1, h3nd, fun z hzP w hw3 heq => by
      subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hw3
      rcases hw3 with rfl | rfl | rfl; exact hv1 hzP; exact hv2 hzP; exact hv3 hzP⟩
    have hD2ch : D2.IsChain G.Adj := isChain_append_of_adj hP.2.2 h3ch hP.1 (by simp) (by simpa using hlast)
    have hD2ne : D2 ≠ [] := by simp [D2]
    have hD2len3 : 3 ≤ D2.length := by simp only [D2, List.length_append, List.length_cons, List.length_nil, hPlen, hDlen]; omega
    have hD2cyc : SC G D2 := ⟨hD2len3, hD2nd, hD2ch, hD2ne, by
      dsimp only [D2]
      rw [List.getLast_append_of_ne_nil _ (by simp : ([v1, v2, v3] : List V) ≠ []),
          List.getLast_cons (by simp : ([v2, v3] : List V) ≠ []),
          List.getLast_cons (by simp : ([v3] : List V) ≠ []),
          List.getLast_singleton,
          List.head_append_of_ne_nil hP.1]; exact hhead⟩
    have := hCmax D2 hD2cyc
    simp only [D2, List.length_append, List.length_cons, List.length_nil, hPlen, hDlen] at this; omega
  have ha_notD : r.a ∉ D := fun h => by
    rcases (hDmem r.a).mp h with hEq | ⟨_, hne, _⟩; exact hw (hEq ▸ haC); exact hne rfl
  have hb_notD : r.b ∉ D := fun h => by
    rcases (hDmem r.b).mp h with hEq | ⟨_, _, hne⟩; exact hw (hEq ▸ hbC); exact hne rfl
  have hu_notD : u ∉ D := fun h => by
    rcases (hDmem u).mp h with hEq | ⟨hInC, _, _⟩; exact hu_ne hEq; exact hu hInC
  have hua_ne : u ≠ r.a := fun e => hu (e ▸ haC)
  have hub_ne : u ≠ r.b := fun e => hu (e ▸ hbC)
  rcases hcases with ⟨hua, ⟨hux, hby⟩ | ⟨huy, hbx⟩⟩ | ⟨hub, ⟨hux, hay⟩ | ⟨huy, hax⟩⟩
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z48 D hD heD
    exact hkill P hP u r.a r.b hPlen hPmem (by simp [hua_ne, hub_ne, hab.ne])
      (by simp [List.isChain_cons_cons, hua, hab])
      (fun h => hu_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hux.symm) (by rw [hPhead]; exact hby)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z49 D hD heD
    exact hkill P hP u r.a r.b hPlen hPmem (by simp [hua_ne, hub_ne, hab.ne])
      (by simp [List.isChain_cons_cons, hua, hab])
      (fun h => hu_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact huy.symm) (by rw [hPhead]; exact hbx)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z48 D hD heD
    exact hkill P hP u r.b r.a hPlen hPmem (by simp [hub_ne, hua_ne, hab.ne.symm])
      (by simp [List.isChain_cons_cons, hub, hab.symm])
      (fun h => hu_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hux.symm) (by rw [hPhead]; exact hay)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z49 D hD heD
    exact hkill P hP u r.b r.a hPlen hPmem (by simp [hub_ne, hua_ne, hab.ne.symm])
      (by simp [List.isChain_cons_cons, hub, hab.symm])
      (fun h => hu_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact huy.symm) (by rw [hPhead]; exact hax)
private lemma z55
    (C : List V) (hC : SC G C)
    (r : SR V) (w1 w2 : V)
    (hcard : C.length + 3 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (hw : r.w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ r.w) (hw2_ne : w2 ≠ r.w) (hw12_ne : w1 ≠ w2)
    (he1 : CE C r.x1 r.a) (he2 : CE C r.a r.b) (he3 : CE C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (u v : V) (he : CE C u v)
    (hu_a : u ≠ r.a) (hu_b : u ≠ r.b) (hv_a : v ≠ r.a) (hv_b : v ≠ r.b)
    (hcases : (G.Adj w1 r.a ∧ ((G.Adj w2 u ∧ (G.Adj w1 v ∨ G.Adj r.b v)) ∨
                               (G.Adj w2 v ∧ (G.Adj w1 u ∨ G.Adj r.b u)))) ∨
              (G.Adj w1 r.b ∧ ((G.Adj w2 u ∧ (G.Adj w1 v ∨ G.Adj r.a v)) ∨
                               (G.Adj w2 v ∧ (G.Adj w1 u ∨ G.Adj r.a u))))) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    z51 C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : CE D u v := hDedge u v hu_a hu_b hv_a hv_b he
  have hab : G.Adj r.a r.b := z45 hC he2
  have haC : r.a ∈ C := z46 he2
  have hbC : r.b ∈ C := z47 he2
  have ha_notD : r.a ∉ D := fun h => by
    rcases (hDmem r.a).mp h with hEq | ⟨_, hne, _⟩; exact hw (hEq ▸ haC); exact hne rfl
  have hb_notD : r.b ∉ D := fun h => by
    rcases (hDmem r.b).mp h with hEq | ⟨_, _, hne⟩; exact hw (hEq ▸ hbC); exact hne rfl
  have hw1_notD : w1 ∉ D := fun h => by
    rcases (hDmem w1).mp h with hEq | ⟨hInC, _, _⟩; exact hw1_ne hEq; exact hw1 hInC
  have hw2_notD : w2 ∉ D := fun h => by
    rcases (hDmem w2).mp h with hEq | ⟨hInC, _, _⟩; exact hw2_ne hEq; exact hw2 hInC
  have hw1a_ne : w1 ≠ r.a := fun e => hw1 (e ▸ haC)
  have hw1b_ne : w1 ≠ r.b := fun e => hw1 (e ▸ hbC)
  have hw2a_ne : w2 ≠ r.a := fun e => hw2 (e ▸ haC)
  have hw2b_ne : w2 ≠ r.b := fun e => hw2 (e ▸ hbC)
  have hbuild : ∀ (P : List V) (hP : SP G P) (v1 v2 v3 : V),
      P.length = D.length → (∀ z, z ∈ P ↔ z ∈ D) →
      ([v1, v2, v3] : List V).Nodup → ([v1, v2, v3] : List V).IsChain G.Adj →
      v1 ∉ P → v2 ∉ P → v3 ∉ P → w2 ≠ v1 → w2 ≠ v2 → w2 ≠ v3 →
      G.Adj w2 (P.head hP.1) → G.Adj (P.getLast hP.1) v1 →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
    intro P hP v1 v2 v3 hPlen hPmem h3nd h3ch hv1 hv2 hv3 h21 h22 h23 hw2_h hlast
    let H := [w2] ++ P ++ [v1, v2, v3]
    have h1_nd : ([w2] ++ P).Nodup := List.nodup_cons.mpr ⟨fun h => hw2_notD ((hPmem _).mp h), hP.2.1⟩
    have hH_nd : H.Nodup := List.nodup_append.mpr ⟨h1_nd, h3nd, fun z hz y hy heq => by
      subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases List.mem_cons.mp hz with rfl | hzP
      · rcases hy with rfl | rfl | rfl; exact h21 rfl; exact h22 rfl; exact h23 rfl
      · rcases hy with rfl | rfl | rfl; exact hv1 hzP; exact hv2 hzP; exact hv3 hzP⟩
    have h1_ch : ([w2] ++ P).IsChain G.Adj :=
      isChain_append_of_adj (List.isChain_singleton w2) hP.2.2 (by simp) hP.1 (by simpa using hw2_h)
    have hH_ch : H.IsChain G.Adj :=
      isChain_append_of_adj h1_ch h3ch (by simp) (by simp)
        (by rw [List.getLast_append_of_ne_nil _ hP.1, List.head_cons]; exact hlast)
    exact hamiltonian_of_list_chain H ⟨by simp [H], hH_nd, hH_ch⟩ (by simp [H, hPlen, hDlen]; omega)
  rcases hcases with ⟨hw1a, ⟨hw2u, h_v⟩ | ⟨hw2v, h_u⟩⟩ | ⟨hw1b, ⟨hw2u, h_v⟩ | ⟨hw2v, h_u⟩⟩
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z49 D hD heD
    rcases h_v with h1v | hbv
    · exact hbuild P hP w1 r.a r.b hPlen hPmem (by simp [hw1a_ne, hw1b_ne, hab.ne])
        (by simp [List.isChain_cons_cons, hw1a, hab])
        (fun h => hw1_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h))
        hw12_ne.symm hw2a_ne hw2b_ne (by rw [hPhead]; exact hw2u) (by rw [hPlast]; exact h1v.symm)
    · exact hbuild P hP r.b r.a w1 hPlen hPmem (by simp [hab.ne.symm, hw1b_ne.symm, hw1a_ne.symm])
        (by simp [List.isChain_cons_cons, hab.symm, hw1a.symm])
        (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
        hw2b_ne hw2a_ne hw12_ne.symm (by rw [hPhead]; exact hw2u) (by rw [hPlast]; exact hbv.symm)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z48 D hD heD
    rcases h_u with h1u | hbu
    · exact hbuild P hP w1 r.a r.b hPlen hPmem (by simp [hw1a_ne, hw1b_ne, hab.ne])
        (by simp [List.isChain_cons_cons, hw1a, hab])
        (fun h => hw1_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h))
        hw12_ne.symm hw2a_ne hw2b_ne (by rw [hPhead]; exact hw2v) (by rw [hPlast]; exact h1u.symm)
    · exact hbuild P hP r.b r.a w1 hPlen hPmem (by simp [hab.ne.symm, hw1b_ne.symm, hw1a_ne.symm])
        (by simp [List.isChain_cons_cons, hab.symm, hw1a.symm])
        (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
        hw2b_ne hw2a_ne hw12_ne.symm (by rw [hPhead]; exact hw2v) (by rw [hPlast]; exact hbu.symm)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z49 D hD heD
    rcases h_v with h1v | hav
    · exact hbuild P hP w1 r.b r.a hPlen hPmem (by simp [hw1b_ne, hw1a_ne, hab.ne.symm])
        (by simp [List.isChain_cons_cons, hw1b, hab.symm])
        (fun h => hw1_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h))
        hw12_ne.symm hw2b_ne hw2a_ne (by rw [hPhead]; exact hw2u) (by rw [hPlast]; exact h1v.symm)
    · exact hbuild P hP r.a r.b w1 hPlen hPmem (by simp [hab.ne, hw1a_ne.symm, hw1b_ne.symm])
        (by simp [List.isChain_cons_cons, hab, hw1b.symm])
        (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
        hw2a_ne hw2b_ne hw12_ne.symm (by rw [hPhead]; exact hw2u) (by rw [hPlast]; exact hav.symm)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z48 D hD heD
    rcases h_u with h1u | hau
    · exact hbuild P hP w1 r.b r.a hPlen hPmem (by simp [hw1b_ne, hw1a_ne, hab.ne.symm])
        (by simp [List.isChain_cons_cons, hw1b, hab.symm])
        (fun h => hw1_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h))
        hw12_ne.symm hw2b_ne hw2a_ne (by rw [hPhead]; exact hw2v) (by rw [hPlast]; exact h1u.symm)
    · exact hbuild P hP r.a r.b w1 hPlen hPmem (by simp [hab.ne, hw1a_ne.symm, hw1b_ne.symm])
        (by simp [List.isChain_cons_cons, hab, hw1b.symm])
        (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
        hw2a_ne hw2b_ne hw12_ne.symm (by rw [hPhead]; exact hw2v) (by rw [hPlast]; exact hau.symm)
private lemma z56
    (C : List V) (hC : SC G C)
    (hcard : C.length + 3 = Fintype.card V) (hC6 : 6 ≤ C.length)
    (ri : SR V) (xj aj mj bj xj2 w1 w2 : V)
    (hwi : ri.w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ ri.w) (hw2_ne : w2 ≠ ri.w) (hw12_ne : w1 ≠ w2)
    (hei1 : CE C ri.x1 ri.a) (hei2 : CE C ri.a ri.b) (hei3 : CE C ri.b ri.x2)
    (hadji1 : G.Adj ri.x1 ri.w) (hadji2 : G.Adj ri.w ri.x2)
    (hej1 : CE C xj aj) (hej2 : CE C aj mj) (hej3 : CE C mj bj) (hej4 : CE C bj xj2)
    (hadjj1 : G.Adj xj w1) (hadjj2 : G.Adj w1 xj2)
    (hdisj_ij : aj ≠ ri.a ∧ aj ≠ ri.b ∧ mj ≠ ri.a ∧ mj ≠ ri.b ∧ bj ≠ ri.a ∧ bj ≠ ri.b ∧
      xj ≠ ri.a ∧ xj ≠ ri.b ∧ xj2 ≠ ri.a ∧ xj2 ≠ ri.b)
    (u v : V) (he : CE C u v)
    (hdisj_uv : u ≠ ri.a ∧ u ≠ ri.b ∧ u ≠ aj ∧ u ≠ mj ∧ u ≠ bj ∧
      v ≠ ri.a ∧ v ≠ ri.b ∧ v ≠ aj ∧ v ≠ mj ∧ v ≠ bj)
    (hcases : (G.Adj ri.a bj ∧ G.Adj u aj ∧ G.Adj v w2) ∨
              (G.Adj ri.b aj ∧ G.Adj v bj ∧ G.Adj u w2)) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D1, hD1, hD1len, hD1mem, hD1edge⟩ :=
    z51 C hC (by omega) ri hwi hei1 hei2 hei3 hadji1 hadji2
  have hw1_notD1 : w1 ∉ D1 := fun h => by
    rcases (hD1mem w1).mp h with hEq | ⟨hInC, _, _⟩; exact hw1_ne hEq; exact hw1 hInC
  have hej1' := hD1edge xj aj hdisj_ij.2.2.2.2.2.2.1 hdisj_ij.2.2.2.2.2.2.2.1 hdisj_ij.1 hdisj_ij.2.1 hej1
  have hej2' := hD1edge aj mj hdisj_ij.1 hdisj_ij.2.1 hdisj_ij.2.2.1 hdisj_ij.2.2.2.1 hej2
  have hej3' := hD1edge mj bj hdisj_ij.2.2.1 hdisj_ij.2.2.2.1 hdisj_ij.2.2.2.2.1 hdisj_ij.2.2.2.2.2.1 hej3
  have hej4' := hD1edge bj xj2 hdisj_ij.2.2.2.2.1 hdisj_ij.2.2.2.2.2.1 hdisj_ij.2.2.2.2.2.2.2.2.1 hdisj_ij.2.2.2.2.2.2.2.2.2 hej4
  obtain ⟨D2, hD2, hD2len, hD2mem, hD2edge⟩ :=
    z53 D1 hD1 (by omega) xj aj mj bj xj2 w1 hw1_notD1 hej1' hej2' hej3' hej4' hadjj1 hadjj2
  have he_D1 : CE D1 u v := hD1edge u v hdisj_uv.1 hdisj_uv.2.1 hdisj_uv.2.2.2.2.2.1 hdisj_uv.2.2.2.2.2.2.1 he
  have he_D2 : CE D2 u v := hD2edge u v hdisj_uv.2.2.1 hdisj_uv.2.2.2.1 hdisj_uv.2.2.2.2.1
    hdisj_uv.2.2.2.2.2.2.2.1 hdisj_uv.2.2.2.2.2.2.2.2.1 hdisj_uv.2.2.2.2.2.2.2.2.2 he_D1
  have hab : G.Adj ri.a ri.b := z45 hC hei2
  have hajmj : G.Adj aj mj := z45 hC hej2
  have hmjbj : G.Adj mj bj := z45 hC hej3
  have haj_ne_bj : aj ≠ bj := by
    intro e; obtain ⟨k2, ha2, hm2⟩ := hej2; obtain ⟨k3, hm3, hb3⟩ := hej3
    have hk3 : k3.val = (k2.val + 1) % C.length := (List.Nodup.getElem_inj_iff hC.2.1).mp (hm3.trans hm2.symm)
    have h2 : (k2.val + 2) % C.length = (k3.val + 1) % C.length := by
      rw [hk3]; symm; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hinj := (List.Nodup.getElem_inj_iff hC.2.1).mp (ha2.trans (e.trans hb3.symm))
    rw [← h2] at hinj
    have hlt := k2.isLt
    by_cases hlt2 : k2.val + 2 < C.length
    · rw [Nat.mod_eq_of_lt hlt2] at hinj; omega
    · rw [show k2.val + 2 = (k2.val + 2 - C.length) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hinj; omega
  have h5_notD2 : ∀ z ∈ ([aj, mj, bj, ri.a, ri.b] : List V), z ∉ D2 ∧ z ≠ w2 := by
    intro z hz
    have hzC : z ∈ C := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact z46 hej2
      · exact z47 hej2
      · exact z47 hej3
      · exact z46 hei2
      · exact z47 hei2
    refine ⟨fun h => ?_, fun e => hw2 (e ▸ hzC)⟩
    rcases (hD2mem z).mp h with rfl | ⟨hzD1, hza, hzm, hzb⟩
    · exact hw1 hzC
    · rcases (hD1mem z).mp hzD1 with rfl | ⟨_, hzia, hzib⟩
      · exact hwi hzC
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        · exact hza rfl
        · exact hzm rfl
        · exact hzb rfl
        · exact hzia rfl
        · exact hzib rfl
  have hw2_notD2 : w2 ∉ D2 := fun h => by
    rcases (hD2mem w2).mp h with hEq | ⟨hzD1, _, _, _⟩
    · exact hw12_ne hEq.symm
    · rcases (hD1mem w2).mp hzD1 with hEq | ⟨hInC, _, _⟩
      · exact hw2_ne hEq
      · exact hw2 hInC
  have h5nd : ([aj, mj, bj, ri.a, ri.b] : List V).Nodup := by
    simp [hajmj.ne, haj_ne_bj, hdisj_ij.1, hdisj_ij.2.1, hmjbj.ne, hdisj_ij.2.2.1, hdisj_ij.2.2.2.1,
      hdisj_ij.2.2.2.2.1, hdisj_ij.2.2.2.2.2.1, hab.ne]
  rcases hcases with ⟨ha_bj, hu_aj, hv_w2⟩ | ⟨hb_aj, hv_bj, hu_w2⟩
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z48 D2 hD2 he_D2
    let H := [w2] ++ P ++ [aj, mj, bj, ri.a, ri.b]
    have h1nd : ([w2] ++ P).Nodup := List.nodup_cons.mpr ⟨fun h => hw2_notD2 ((hPmem _).mp h), hP.2.1⟩
    have hHnd : H.Nodup := List.nodup_append.mpr ⟨h1nd, h5nd, fun z hz y hy heq => by
      subst heq
      rcases List.mem_cons.mp hz with rfl | hzP
      · exact (h5_notD2 _ hy).2 rfl
      · exact (h5_notD2 _ hy).1 ((hPmem _).mp hzP)⟩
    have h1ch : ([w2] ++ P).IsChain G.Adj :=
      isChain_append_of_adj (List.isChain_singleton w2) hP.2.2 (by simp) hP.1 (by rw [List.getLast_singleton, hPhead]; exact hv_w2.symm)
    have h5ch : ([aj, mj, bj, ri.a, ri.b] : List V).IsChain G.Adj := by
      simp [List.isChain_cons_cons, hajmj, hmjbj, ha_bj.symm, hab]
    have hHch : H.IsChain G.Adj :=
      isChain_append_of_adj h1ch h5ch (by simp) (by simp)
        (by rw [List.getLast_append_of_ne_nil _ hP.1, hPlast, List.head_cons]; exact hu_aj)
    exact hamiltonian_of_list_chain H ⟨by simp [H], hHnd, hHch⟩ (by simp [H, hPlen, hD2len, hD1len]; omega)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z49 D2 hD2 he_D2
    let L5 := [bj, mj, aj, ri.b, ri.a]
    have hL5nd : L5.Nodup := by
      simp [L5, hmjbj.ne.symm, haj_ne_bj.symm, hdisj_ij.2.2.2.2.2.1, hdisj_ij.2.2.2.2.1,
        hajmj.ne.symm, hdisj_ij.2.2.2.1, hdisj_ij.2.2.1, hdisj_ij.2.1, hdisj_ij.1, hab.ne.symm]
    let H := [w2] ++ P ++ L5
    have h1nd : ([w2] ++ P).Nodup := List.nodup_cons.mpr ⟨fun h => hw2_notD2 ((hPmem _).mp h), hP.2.1⟩
    have hHnd : H.Nodup := List.nodup_append.mpr ⟨h1nd, hL5nd, fun z hz y hy heq => by
      subst heq
      have hy' : z ∈ ([aj, mj, bj, ri.a, ri.b] : List V) := by
        simp only [L5, List.mem_cons, List.not_mem_nil, or_false] at hy ⊢; tauto
      rcases List.mem_cons.mp hz with rfl | hzP
      · exact (h5_notD2 _ hy').2 rfl
      · exact (h5_notD2 _ hy').1 ((hPmem _).mp hzP)⟩
    have h1ch : ([w2] ++ P).IsChain G.Adj :=
      isChain_append_of_adj (List.isChain_singleton w2) hP.2.2 (by simp) hP.1 (by rw [List.getLast_singleton, hPhead]; exact hu_w2.symm)
    have h5ch : L5.IsChain G.Adj := by
      simp [L5, List.isChain_cons_cons, hmjbj.symm, hajmj.symm, hb_aj.symm, hab.symm]
    have hHch : H.IsChain G.Adj :=
      isChain_append_of_adj h1ch h5ch (by simp) (by simp)
        (by rw [List.getLast_append_of_ne_nil _ hP.1, hPlast, List.head_cons]; exact hv_bj)
    exact hamiltonian_of_list_chain H ⟨by simp [H], hHnd, hHch⟩ (by simp [H, L5, hPlen, hD2len, hD1len]; omega)
omit [Fintype V] [DecidableEq V] in
private lemma z57 :
    ∀ (rs : List (SR V)) (C : List V),
      SC G C →
      rs.length + 3 ≤ C.length →
      (rs.map (·.w)).Nodup →
      (∀ r ∈ rs, r.w ∉ C) →
      (∀ r ∈ rs, CE C r.x1 r.a ∧ CE C r.a r.b ∧ CE C r.b r.x2 ∧
        G.Adj r.x1 r.w ∧ G.Adj r.w r.x2) →
      (∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 ≠ r2 →
        r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
        r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b) →
      rs.Nodup →
      ∃ D : List V,
        SC G D ∧
        D.length = C.length - rs.length ∧
        (∀ z : V, z ∈ D ↔ (∃ r ∈ rs, z = r.w) ∨ (z ∈ C ∧ ∀ r ∈ rs, z ≠ r.a ∧ z ≠ r.b)) ∧
        (∀ u v : V, (∀ r ∈ rs, u ≠ r.a ∧ u ≠ r.b ∧ v ≠ r.a ∧ v ≠ r.b) →
          CE C u v → CE D u v) := by
  intro rs
  induction rs with
  | nil =>
    intro C hC _ _ _ _ _ _
    exact ⟨C, hC, by simp, fun z => by simp, fun _ _ _ h => h⟩
  | cons r0 tl ih =>
    intro C hC hlen hndW hWout hEdges hDisj hndRs
    have hr0_not_tl : r0 ∉ tl := (List.nodup_cons.mp hndRs).1
    have htl_nd : tl.Nodup := (List.nodup_cons.mp hndRs).2
    have hC4 : 4 ≤ C.length := by simp at hlen; omega
    have hE0 := hEdges r0 (List.mem_cons_self ..)
    obtain ⟨C1, hC1, hC1len, hC1mem, hC1edge⟩ :=
      z51 C hC hC4 r0 (hWout r0 (List.mem_cons_self ..))
        hE0.1 hE0.2.1 hE0.2.2.1 hE0.2.2.2.1 hE0.2.2.2.2
    have htl_ndW : (tl.map (·.w)).Nodup := (List.nodup_cons.mp hndW).2
    have hr0w_not_tlW : r0.w ∉ tl.map (·.w) := (List.nodup_cons.mp hndW).1
    have htl_Wout : ∀ r ∈ tl, r.w ∉ C1 := by
      intro r hr hw1
      rcases (hC1mem r.w).mp hw1 with hEq | ⟨hInC, _, _⟩
      · exact hr0w_not_tlW (List.mem_map.mpr ⟨r, hr, hEq⟩)
      · exact hWout r (List.mem_cons_of_mem r0 hr) hInC
    have htl_Edges : ∀ r ∈ tl, CE C1 r.x1 r.a ∧ CE C1 r.a r.b ∧
        CE C1 r.b r.x2 ∧ G.Adj r.x1 r.w ∧ G.Adj r.w r.x2 := by
      intro r hr
      have hne : r ≠ r0 := fun e => hr0_not_tl (e ▸ hr)
      have hd := hDisj r (List.mem_cons_of_mem r0 hr) r0 (List.mem_cons_self ..) hne
      have hEr := hEdges r (List.mem_cons_of_mem r0 hr)
      exact ⟨hC1edge _ _ hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.1 hd.2.1 hEr.1,
             hC1edge _ _ hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 hEr.2.1,
             hC1edge _ _ hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2 hEr.2.2.1,
             hEr.2.2.2.1, hEr.2.2.2.2⟩
    have htl_Disj : ∀ r1 ∈ tl, ∀ r2 ∈ tl, r1 ≠ r2 →
        r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
        r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b :=
      fun r1 h1 r2 h2 => hDisj r1 (List.mem_cons_of_mem r0 h1) r2 (List.mem_cons_of_mem r0 h2)
    obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
      ih C1 hC1 (by simp at hlen; omega) htl_ndW htl_Wout htl_Edges htl_Disj htl_nd
    refine ⟨D, hD, by simp at hDlen ⊢; omega, ?_, ?_⟩
    · intro z
      rw [hDmem z]
      constructor
      · rintro (⟨r, hr, rfl⟩ | ⟨hz1, hnot_tl⟩)
        · exact Or.inl ⟨r, List.mem_cons_of_mem r0 hr, rfl⟩
        · rcases (hC1mem z).mp hz1 with rfl | ⟨hzC, hza0, hzb0⟩
          · exact Or.inl ⟨r0, List.mem_cons_self .., rfl⟩
          · refine Or.inr ⟨hzC, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact ⟨hza0, hzb0⟩
            · exact hnot_tl r hr'
      · rintro (⟨r, hr, rfl⟩ | ⟨hzC, hnot_all⟩)
        · rcases List.mem_cons.mp hr with hEq | hr'
          · right
            rw [hEq]
            refine ⟨(hC1mem r0.w).mpr (Or.inl rfl), fun r' hr' => ?_⟩
            have hEr' := hEdges r' (List.mem_cons_of_mem r0 hr')
            have ha_inC : r'.a ∈ C := by
              obtain ⟨idx, h1, _⟩ := hEr'.2.1; rw [← h1]; exact List.getElem_mem _
            have hb_inC : r'.b ∈ C := by
              obtain ⟨idx, _, h2⟩ := hEr'.2.1; rw [← h2]; exact List.getElem_mem _
            exact ⟨fun h => hWout r0 (List.mem_cons_self ..) (h ▸ ha_inC),
                   fun h => hWout r0 (List.mem_cons_self ..) (h ▸ hb_inC)⟩
          · exact Or.inl ⟨r, hr', rfl⟩
        · right
          have h0 := hnot_all r0 (List.mem_cons_self ..)
          exact ⟨(hC1mem z).mpr (Or.inr ⟨hzC, h0.1, h0.2⟩), fun r hr => hnot_all r (List.mem_cons_of_mem r0 hr)⟩
    · intro u v huv he
      have h0 := huv r0 (List.mem_cons_self ..)
      exact hDedge u v (fun r hr => huv r (List.mem_cons_of_mem r0 hr))
        (hC1edge u v h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 he)
omit [Fintype V] [DecidableEq V] in
private lemma z58 :
    ∀ (ps : List (V × V)) (hne : ps ≠ []),
      (∀ p ∈ ps, G.Adj p.1 p.2) →
      ps.IsChain (fun p q => G.Adj p.1 q.2) →
      (ps.map Prod.fst).Nodup →
      (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2) →
      ∃ (L : List V) (hL : SP G L),
        L.length = 2 * ps.length ∧
        L.head hL.1 = (ps.head hne).2 ∧
        L.getLast hL.1 = (ps.getLast hne).1 ∧
        ∀ z : V, z ∈ L ↔ ∃ p ∈ ps, z = p.1 ∨ z = p.2 := by
  intro ps
  induction ps with
  | nil => intro h; exact (h rfl).elim
  | cons p0 tl ih =>
    intro hne hadj_in hchain hnd1 hnd2 hdisj12
    have hp0 := hadj_in p0 (List.mem_cons_self ..)
    have hp0_ne : p0.1 ≠ p0.2 := hdisj12 p0 (List.mem_cons_self ..) p0 (List.mem_cons_self ..)
    cases tl with
    | nil =>
      have hnd : ([p0.2, p0.1] : List V).Nodup := by simp [Ne.symm hp0_ne]
      have hch : ([p0.2, p0.1] : List V).IsChain G.Adj := by
        simp [List.isChain_cons_cons, hp0.symm]
      refine ⟨[p0.2, p0.1], ⟨by simp, hnd, hch⟩, by simp, by simp, by simp,
        fun z => by simp [or_comm]⟩
    | cons p1 tl' =>
      have htl_ne : p1 :: tl' ≠ [] := List.cons_ne_nil p1 tl'
      obtain ⟨L1, hL1, hL1len, hL1head, hL1last, hL1mem⟩ :=
        ih htl_ne
          (fun p hp => hadj_in p (List.mem_cons_of_mem p0 hp))
          (List.isChain_cons_cons.mp hchain).2
          (List.nodup_cons.mp hnd1).2
          (List.nodup_cons.mp hnd2).2
          (fun p hp q hq => hdisj12 p (List.mem_cons_of_mem p0 hp) q (List.mem_cons_of_mem p0 hq))
      let L := [p0.2, p0.1] ++ L1
      have hp01_notL1 : p0.1 ∉ L1 := by
        intro hmem
        obtain ⟨q, hq, hEq | hEq⟩ := (hL1mem p0.1).mp hmem
        · exact (List.nodup_cons.mp hnd1).1 (List.mem_map.mpr ⟨q, hq, hEq.symm⟩)
        · exact hdisj12 p0 (List.mem_cons_self ..) q (List.mem_cons_of_mem p0 hq) hEq
      have hp02_notL1 : p0.2 ∉ L1 := by
        intro hmem
        obtain ⟨q, hq, hEq | hEq⟩ := (hL1mem p0.2).mp hmem
        · exact hdisj12 q (List.mem_cons_of_mem p0 hq) p0 (List.mem_cons_self ..) hEq.symm
        · exact (List.nodup_cons.mp hnd2).1 (List.mem_map.mpr ⟨q, hq, hEq.symm⟩)
      have hLnd : L.Nodup := by
        dsimp only [L]
        simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
        exact ⟨⟨hp0_ne.symm, hp02_notL1⟩, hp01_notL1, hL1.2.1⟩
      have hLch : L.IsChain G.Adj := by
        have h2ch : ([p0.2, p0.1] : List V).IsChain G.Adj := by
          simp [List.isChain_cons_cons, hp0.symm]
        have hcross : G.Adj p0.1 p1.2 := (List.isChain_cons_cons.mp hchain).1
        exact isChain_append_of_adj h2ch hL1.2.2 (by simp) hL1.1 (by
          rw [List.getLast_cons (by simp), List.getLast_singleton, hL1head]; exact hcross)
      refine ⟨L, ⟨by simp [L], hLnd, hLch⟩, by simp [L, hL1len]; omega, by simp [L], ?_, ?_⟩
      · dsimp only [L]
        rw [List.getLast_append_of_ne_nil _ hL1.1, hL1last]
        exact congrArg Prod.fst (List.getLast_cons htl_ne).symm
      · intro z
        simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, hL1mem]
        constructor
        · rintro ((rfl | rfl) | ⟨q, hq, hq'⟩)
          · exact ⟨p0, Or.inl rfl, Or.inr rfl⟩
          · exact ⟨p0, Or.inl rfl, Or.inl rfl⟩
          · exact ⟨q, Or.inr hq, hq'⟩
        · rintro ⟨q, hq | hqtl, hq'⟩
          · subst hq; exact Or.inl hq'.symm
          · exact Or.inr ⟨q, hqtl, hq'⟩
omit [Fintype V] in
private lemma z59
    (C : List V) (hC : SC G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (i : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) :
    CE C (C[i.val]'i.isLt) (gE C i) ∧
    CE C (gR C X i) (C[(nX C X i).val]'(nX C X i).isLt) ∧
    (gL C X i = 2 → CE C (gE C i) (gR C X i)) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  have h2a : 2 ≤ aL C X i := z33 hXsub hX2 hW1b i hiX
  refine ⟨⟨i, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨⟨(i.val + gL C X i) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [nX]
    congr 1
    rw [Nat.mod_add_mod]
    have hadd : gL C X i + 1 = aL C X i := by unfold gL; omega
    rw [Nat.add_assoc, hadd]
  · intro hlen2
    refine ⟨⟨(i.val + 1) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [gR]
    congr 1
    rw [Nat.mod_add_mod, hlen2]
omit [Fintype V] in
private lemma z60
    (C : List V) (hC : SC G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (i1 i2 : Fin C.length) (hi1X : C[i1.val]'i1.isLt ∈ X) (hi2X : C[i2.val]'i2.isLt ∈ X)
    (h1 : 2 ≤ gL C X i1) (h2 : 2 ≤ gL C X i2) (hne : i1 ≠ i2) :
    gE C i1 ≠ gE C i2 ∧ gE C i1 ≠ gR C X i2 ∧
    gR C X i1 ≠ gE C i2 ∧ gR C X i1 ≠ gR C X i2 ∧
    C[i1.val]'i1.isLt ≠ gE C i2 ∧ C[i1.val]'i1.isLt ≠ gR C X i2 ∧
    C[(nX C X i1).val]'(nX C X i1).isLt ≠ gE C i2 ∧
    C[(nX C X i1).val]'(nX C X i1).isLt ≠ gR C X i2 := by
  have hd_arc := z36 hC.2.1 hXsub hX2 hi1X hi2X hne
  have hd_X := z35 hXsub hX2 i2
  have hL1 : gE C i1 ∈ oA C X i1 :=
    mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hR1 : gR C X i1 ∈ oA C X i1 :=
    mem_image.mpr ⟨gL C X i1, mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hL2 : gE C i2 ∈ oA C X i2 :=
    mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hR2 : gR C X i2 ∈ oA C X i2 :=
    mem_image.mpr ⟨gL C X i2, mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hnx1X : C[(nX C X i1).val]'(nX C X i1).isLt ∈ X := (z32 hXsub hX2 i1).2.2.1
  exact ⟨
    fun e => Finset.disjoint_left.mp hd_arc hL1 (e ▸ hL2),
    fun e => Finset.disjoint_left.mp hd_arc hL1 (e ▸ hR2),
    fun e => Finset.disjoint_left.mp hd_arc hR1 (e ▸ hL2),
    fun e => Finset.disjoint_left.mp hd_arc hR1 (e ▸ hR2),
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hL2) hi1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hR2) hi1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hL2) hnx1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hR2) hnx1X⟩
omit [Fintype V] in
private def gM (C : List V) (i : Fin C.length) : V :=
  C[(i.val + 2) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt))
omit [Fintype V] in
private noncomputable def gIX (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (univ : Finset (Fin C.length)).filter (fun t => C[t.val]'t.isLt ∈ X)
omit [Fintype V] in
private noncomputable def gIS (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (gIX C X).filter (fun t => 2 ≤ gL C X t)
omit [Fintype V] in
private noncomputable def g2 (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (gIS C X).filter (fun t => gL C X t = 2)
omit [Fintype V] in
private noncomputable def g3 (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (gIS C X).filter (fun t => gL C X t = 3)
omit [Fintype V] in
private noncomputable def g4 (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (gIS C X).filter (fun t => 4 ≤ gL C X t)
omit [Fintype V] in
private lemma z61
    (C : List V) (hC : SC G C)
    (X : Finset V) (_hXsub : X ⊆ C.toFinset) (_hX2 : 2 ≤ X.card)
    (i : Fin C.length) (hi2 : gL C X i = 2) :
    oA C X i = {gE C i, gR C X i} ∧ G.Adj (gE C i) (gR C X i) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  refine ⟨?_, ?_⟩
  · ext z
    simp only [oA, hi2, mem_image, mem_Icc, mem_insert, mem_singleton, gE, gR, cN]
    constructor
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have hmc : m = 1 ∨ m = 2 := by omega
      rcases hmc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, le_rfl⟩, rfl⟩
  · have hstep := isSimpleCycle_adj_mod hC (cN C.length i.val)
    have h1 : cN C.length i.val % C.length = cN C.length i.val :=
      Nat.mod_eq_of_lt (z18 hc0)
    have h2 : (cN C.length i.val + 1) % C.length = (i.val + gL C X i) % C.length := by
      rw [hi2]; unfold cN; rw [Nat.mod_add_mod]
    simpa [gE, gR, h1, h2] using hstep
omit [Fintype V] in
private lemma z62
    (C : List V) (hC : SC G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (j : Fin C.length) (hj3 : gL C X j = 3) :
    oA C X j = {gE C j, gM C j, gR C X j} ∧
    gE C j ≠ gM C j ∧ gM C j ≠ gR C X j ∧ gE C j ≠ gR C X j ∧
    CE C (gE C j) (gM C j) ∧ CE C (gM C j) (gR C X j) ∧
    G.Adj (gE C j) (gM C j) ∧ G.Adj (gM C j) (gR C X j) := by
  have hc3 : 3 ≤ C.length := hC.1
  have hc0 : 0 < C.length := by omega
  have hlt : aL C X j < C.length := (z32 hXsub hX2 j).2.1
  have h4lt : 4 ≤ C.length := by unfold gL at hj3; omega
  have he1 : CE C (gE C j) (gM C j) := by
    refine ⟨⟨(j.val + 1) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [gM]; congr 1; rw [Nat.mod_add_mod]
  have he2 : CE C (gM C j) (gR C X j) := by
    refine ⟨⟨(j.val + 2) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [gR]; congr 1; rw [hj3, Nat.mod_add_mod]
  have ha1 : G.Adj (gE C j) (gM C j) := z45 hC he1
  have ha2 : G.Adj (gM C j) (gR C X j) := z45 hC he2
  have hneLR : gE C j ≠ gR C X j := by
    intro e
    have hinj := (List.Nodup.getElem_inj_iff hC.2.1).mp e
    dsimp only [gE, gR, cN] at hinj
    rw [hj3] at hinj
    have hltj := j.isLt
    have h1 : (j.val + 1) % C.length = (j.val + 3) % C.length := hinj
    have hmod : ((j.val + 1) + 2) % C.length = (j.val + 1) % C.length := by
      rw [show j.val + 1 + 2 = j.val + 3 by omega, h1]
    set a := (j.val + 1) % C.length
    have ha_lt : a < C.length := Nat.mod_lt _ hc0
    have hmod2 : (a + 2) % C.length = a := by
      have : (a + 2) % C.length = (j.val + 1 + 2) % C.length := Nat.mod_add_mod _ _ _
      rw [this, hmod]
    by_cases h2 : a + 2 < C.length
    · rw [Nat.mod_eq_of_lt h2] at hmod2; omega
    · rw [show a + 2 = (a + 2 - C.length) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
  have hopen : oA C X j = {gE C j, gM C j, gR C X j} := by
    ext z
    simp only [oA, hj3, mem_image, mem_Icc, mem_insert, mem_singleton, gE, gM, gR, cN]
    constructor
    · rintro ⟨m, ⟨hm1, hm3⟩, rfl⟩
      have hmc : m = 1 ∨ m = 2 ∨ m = 3 := by omega
      rcases hmc with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, by omega⟩, rfl⟩
      · exact ⟨3, ⟨by omega, le_rfl⟩, rfl⟩
  exact ⟨hopen, ha1.ne, ha2.ne, hneLR, he1, he2, ha1, ha2⟩
private lemma z63
    (C : List V) (hC : SC G C)
    (rs : List (SR V)) (hrs_ne : rs ≠ [])
    (wLast : V) (hwLast_notC : wLast ∉ C) (hwLast_notW : ∀ r ∈ rs, wLast ≠ r.w)
    (hcard : C.length + rs.length + 1 = Fintype.card V)
    (hClen : rs.length + 3 ≤ C.length)
    (hndW : (rs.map (·.w)).Nodup)
    (hWout : ∀ r ∈ rs, r.w ∉ C)
    (hEdges : ∀ r ∈ rs, CE C r.x1 r.a ∧ CE C r.a r.b ∧ CE C r.b r.x2 ∧
      G.Adj r.x1 r.w ∧ G.Adj r.w r.x2)
    (hDisj : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 ≠ r2 →
      r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
      r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b)
    (hndRs : rs.Nodup)
    (uLast vLast : V) (heLast : CE C uLast vLast)
    (hLast_disj : ∀ r ∈ rs, uLast ≠ r.a ∧ uLast ≠ r.b ∧ vLast ≠ r.a ∧ vLast ≠ r.b)
    (hLast_w : G.Adj uLast wLast)
    (hChain : rs.IsChain (fun r1 r2 => G.Adj r1.a r2.b))
    (hCrossFirst : G.Adj vLast (rs.head hrs_ne).b) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    z57 rs C hC hClen hndW hWout hEdges hDisj hndRs
  have heD : CE D uLast vLast := hDedge uLast vLast hLast_disj heLast
  obtain ⟨P0, hP0, hP0len, hP0head, hP0last, hP0mem⟩ := z48 D hD heD
  let P := P0.reverse
  have hPne : P ≠ [] := by simp [P, hP0.1]
  have hP : SP G P := ⟨hPne, List.nodup_reverse.mpr hP0.2.1, isChain_reverse hP0.2.2⟩
  have hPlen : P.length = D.length := by simp [P, hP0len]
  have hPhead : P.head hPne = uLast := by rw [List.head_reverse]; exact hP0last
  have hPlast : P.getLast hPne = vLast := by rw [List.getLast_reverse]; exact hP0head
  have hPmem : ∀ z, z ∈ P ↔ z ∈ D := fun z => by simp [P, hP0mem]
  let ps : List (V × V) := rs.map (fun r => (r.a, r.b))
  have hps_ne : ps ≠ [] := by simp [ps, hrs_ne]
  have hps_adj : ∀ p ∈ ps, G.Adj p.1 p.2 := by
    intro p hp; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact z45 hC (hEdges r hr).2.1
  have hps_chain : ps.IsChain (fun p q => G.Adj p.1 q.2) := by
    dsimp only [ps]; rw [List.isChain_map]; exact hChain
  have hps_nd1 : (ps.map Prod.fst).Nodup := by
    have hmap : ps.map Prod.fst = rs.map (·.a) := by simp [ps, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_map_iff_inj_on hndRs]
    intro r1 h1 r2 h2 heq; by_contra hne; exact (hDisj r1 h1 r2 h2 hne).1 heq
  have hps_nd2 : (ps.map Prod.snd).Nodup := by
    have hmap : ps.map Prod.snd = rs.map (·.b) := by simp [ps, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_map_iff_inj_on hndRs]
    intro r1 h1 r2 h2 heq; by_contra hne; exact (hDisj r1 h1 r2 h2 hne).2.2.2.1 heq
  have hps_disj12 : ∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hq
    by_cases h12 : r1 = r2
    · subst h12; exact (hps_adj (r1.a, r1.b) (List.mem_map.mpr ⟨r1, hr1, rfl⟩)).ne
    · exact (hDisj r1 hr1 r2 hr2 h12).2.1
  obtain ⟨L, hL, hLlen, hLhead, _, hLmem⟩ :=
    z58 ps hps_ne hps_adj hps_chain hps_nd1 hps_nd2 hps_disj12
  have hLhead_eq : L.head hL.1 = (rs.head hrs_ne).b := by
    rw [hLhead]; dsimp only [ps]; rw [List.head_map]
  have hL_disj_P : ∀ z, z ∈ L → z ∉ P := by
    intro z hzL hzP
    obtain ⟨p, hp, hzp⟩ := (hLmem z).mp hzL
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    rcases (hDmem z).mp ((hPmem z).mp hzP) with ⟨r', hr', rfl⟩ | ⟨_, hnot_ab⟩
    · exact hWout r' hr' (hzp.elim (fun e => e ▸ z46 (hEdges r hr).2.1)
        (fun e => e ▸ z47 (hEdges r hr).2.1))
    · exact hzp.elim (hnot_ab r hr).1 (hnot_ab r hr).2
  have hwLast_notP : wLast ∉ P := fun hmem => by
    rcases (hDmem wLast).mp ((hPmem wLast).mp hmem) with ⟨r, hr, hEq⟩ | ⟨hInC, _⟩
    · exact hwLast_notW r hr hEq
    · exact hwLast_notC hInC
  have hwLast_notL : wLast ∉ L := fun hmem => by
    obtain ⟨p, hp, hzp⟩ := (hLmem wLast).mp hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact hwLast_notC (hzp.elim (fun e => e ▸ z46 (hEdges r hr).2.1)
      (fun e => e ▸ z47 (hEdges r hr).2.1))
  let H := [wLast] ++ P ++ L
  have h1_nd : ([wLast] ++ P).Nodup := List.nodup_cons.mpr ⟨hwLast_notP, hP.2.1⟩
  have hH_nd : H.Nodup := List.nodup_append.mpr ⟨h1_nd, hL.2.1, fun z hz1 y hyL heq => by
    subst heq; rcases List.mem_cons.mp hz1 with rfl | hzP
    · exact hwLast_notL hyL
    · exact hL_disj_P z hyL hzP⟩
  have h1_ch : ([wLast] ++ P).IsChain G.Adj :=
    isChain_append_of_adj (List.isChain_singleton wLast) hP.2.2 (by simp) hPne
      (by rw [List.getLast_singleton, hPhead]; exact hLast_w.symm)
  have hH_ch : H.IsChain G.Adj :=
    isChain_append_of_adj h1_ch hL.2.2 (by simp) hL.1
      (by rw [List.getLast_append_of_ne_nil _ hPne, hPlast, hLhead_eq]; exact hCrossFirst)
  have hH_len : H.length = Fintype.card V := by
    simp only [H, List.length_append, List.length_singleton, hPlen, hDlen, hLlen, ps, List.length_map]; omega
  exact hamiltonian_of_list_chain H ⟨by simp [H], hH_nd, hH_ch⟩ hH_len
omit [Fintype V] in
private lemma z64
    (C : List V) (hC : SC G C)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)) :
    let IX_S := gIS C X
    let R2 := g2 C X
    let R3 := g3 C X
    let R4 := g4 C X
    let S := C.toFinset \ (X ∪ Y)
    let r4S := ∑ j ∈ R4, gL C X j
    let r4O := (R4.filter (fun j => gL C X j % 2 = 1)).card
    let al := ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
    R2.card + R3.card + R4.card = IX_S.card ∧
    2 * R2.card + 3 * R3.card + r4S = S.card ∧
    (R4.card = 0 → r4S = 0) ∧
    4 * R4.card + r4O ≤ r4S ∧
    r4O ≤ R4.card ∧
    r4S - 2 * R4.card - r4O = al ∧
    (r4S + r4O) % 2 = 0 := by
  classical
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
  let R2 := IX_S.filter (fun i => gL C X i = 2)
  let R3 := IX_S.filter (fun i => gL C X i = 3)
  let R4 := IX_S.filter (fun i => 4 ≤ gL C X i)
  let S := C.toFinset \ (X ∪ Y)
  obtain ⟨_, _, _, _, hS_card, _⟩ := z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S.card = ∑ i ∈ IX_S, gL C X i at hS_card
  have hd23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun j h2 h3 => by
    have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h3).2; omega
  have hd24 : Disjoint R2 R4 := Finset.disjoint_left.mpr fun j h2 h4 => by
    have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h4).2; omega
  have hd34 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun j h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; omega
  have hunion : R2 ∪ R3 ∪ R4 = IX_S := by
    ext j; simp only [mem_union, mem_filter, R2, R3, R4]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hj; have h2 := (mem_filter.mp hj).2
      by_cases e2 : gL C X j = 2
      · exact Or.inl (Or.inl ⟨hj, e2⟩)
      · by_cases e3 : gL C X j = 3
        · exact Or.inl (Or.inr ⟨hj, e3⟩)
        · exact Or.inr ⟨hj, by omega⟩
  have hcard_split : R2.card + R3.card + R4.card = IX_S.card := by
    rw [← card_union_of_disjoint hd23, ← card_union_of_disjoint (disjoint_union_left.mpr ⟨hd24, hd34⟩), hunion]
  have hs_split : 2 * R2.card + 3 * R3.card + ∑ j ∈ R4, gL C X j = S.card := by
    rw [hS_card, ← hunion, sum_union (disjoint_union_left.mpr ⟨hd24, hd34⟩), sum_union hd23]
    have h2 : ∑ j ∈ R2, gL C X j = 2 * R2.card := by
      rw [sum_congr rfl fun j hj => (mem_filter.mp hj).2, sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ j ∈ R3, gL C X j = 3 * R3.card := by
      rw [sum_congr rfl fun j hj => (mem_filter.mp hj).2, sum_const, smul_eq_mul, mul_comm]
    rw [h2, h3]
  have hr4_zero : R4.card = 0 → ∑ j ∈ R4, gL C X j = 0 := fun h => by
    rw [card_eq_zero.mp h]; simp
  have hodd_sum : (R4.filter (fun j => gL C X j % 2 = 1)).card = ∑ j ∈ R4, gL C X j % 2 := by
    rw [card_filter]
    exact sum_congr rfl fun j _ => by
      by_cases h : gL C X j % 2 = 1
      · rw [if_pos h, h]
      · rw [if_neg h]; omega
  have hr4_lb : 4 * R4.card + (R4.filter (fun j => gL C X j % 2 = 1)).card ≤ ∑ j ∈ R4, gL C X j := by
    rw [hodd_sum, show 4 * R4.card = ∑ _j ∈ R4, 4 by rw [sum_const, smul_eq_mul, mul_comm], ← sum_add_distrib]
    exact sum_le_sum fun j hj => by have h4 := (mem_filter.mp hj).2; omega
  have hr4_odd_le : (R4.filter (fun j => gL C X j % 2 = 1)).card ≤ R4.card :=
    card_le_card (filter_subset _ _)
  have hal_eq : (∑ j ∈ R4, gL C X j) - 2 * R4.card - (R4.filter (fun j => gL C X j % 2 = 1)).card =
      ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2)) := by
    rw [← hunion, sum_union (disjoint_union_left.mpr ⟨hd24, hd34⟩), sum_union hd23]
    have h2 : ∑ j ∈ R2, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2)) = 0 :=
      sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2]; rfl
    have h3 : ∑ j ∈ R3, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2)) = 0 :=
      sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2]; rfl
    rw [h2, h3, zero_add, zero_add, hodd_sum]
    have hadd : (∑ j ∈ R4, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))) +
        2 * R4.card + ∑ j ∈ R4, gL C X j % 2 = ∑ j ∈ R4, gL C X j := by
      rw [show 2 * R4.card = ∑ _j ∈ R4, 2 by rw [sum_const, smul_eq_mul, mul_comm],
        ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j hj => by have h4 := (mem_filter.mp hj).2; omega
    omega
  have heven : ((∑ j ∈ R4, gL C X j) + (R4.filter (fun j => gL C X j % 2 = 1)).card) % 2 = 0 := by
    rw [hodd_sum, ← sum_add_distrib]
    have h : Even (∑ j ∈ R4, (gL C X j + gL C X j % 2)) :=
      even_sum _ fun j _ => ⟨(gL C X j + gL C X j % 2) / 2, by omega⟩
    obtain ⟨m, hm⟩ := h; omega
  exact ⟨hcard_split, hs_split, hr4_zero, hr4_lb, hr4_odd_le, hal_eq, heven⟩
private lemma z65 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (C : List V) (hC : SC G C) (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hX2 : 2 ≤ X.card)
    (T : Finset (Fin C.length))
    (hT : T ⊆ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ gL C X i)) :
    let K := vertexConnectivity G
    2 * (Y.card + 1) * T.card ≤
      (∑ i ∈ T, ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)) +
      2 * (Y.card + 1) * (X.card - K) := by
  classical
  let K := vertexConnectivity G
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
  let S := C.toFinset \ (X ∪ Y)
  change T ⊆ IX_S at hT
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (oA C X) at hS_eq
  change ∀ i ∈ IX_S, _ at hends
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS => (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS => (mem_sdiff.mp hS).2 (mem_union_right X hy)
  have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  have hswapY : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
      ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := by
    have h1 : ∀ x ∈ X, (G.neighborFinset x ∩ insert w Y).card = ∑ y ∈ insert w Y, if G.Adj x y then 1 else 0 := by
      intro x _; rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ y ∈ insert w Y, (G.neighborFinset y ∩ X).card = ∑ x ∈ X, if G.Adj x y then 1 else 0 := by
      intro y _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun y hy => (h2 y hy).symm]
  have hXY_sum : (Y.card + 1) * K ≤ ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card := by
    rw [hswapY]
    calc (Y.card + 1) * K = ∑ _y ∈ insert w Y, K := by rw [sum_const, smul_eq_mul, card_insert_of_notMem hwY]
      _ ≤ ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := sum_le_sum fun y hy => by
          rw [inter_eq_left.mpr (hNsub y hy)]; exact connectivity_le_neighbor_card y
  have hsub_lb : ∀ U : Finset V, U ⊆ X → U.card = T.card →
      (Y.card + 1) * T.card ≤
        (∑ x ∈ U, (G.neighborFinset x ∩ insert w Y).card) + (Y.card + 1) * (X.card - K) := by
    intro U hUX hUc
    have hsplit : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
        (∑ x ∈ U, (G.neighborFinset x ∩ insert w Y).card) +
        (∑ x ∈ X \ U, (G.neighborFinset x ∩ insert w Y).card) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hUX]
    have hrest : ∑ x ∈ X \ U, (G.neighborFinset x ∩ insert w Y).card ≤ (X.card - T.card) * (Y.card + 1) := by
      calc ∑ x ∈ X \ U, (G.neighborFinset x ∩ insert w Y).card
          ≤ ∑ _x ∈ X \ U, (Y.card + 1) := sum_le_sum fun x _ => by
            have := card_le_card (inter_subset_right (s₁ := G.neighborFinset x) (s₂ := insert w Y))
            rwa [card_insert_of_notMem hwY] at this
        _ = (X \ U).card * (Y.card + 1) := by rw [sum_const, smul_eq_mul]
        _ = (X.card - T.card) * (Y.card + 1) := by rw [card_sdiff_of_subset hUX, hUc]
    have hT_le_X : T.card ≤ X.card := by rw [← hUc]; exact card_le_card hUX
    have hmul : (Y.card + 1) * T.card + (X.card - T.card) * (Y.card + 1) =
        (Y.card + 1) * K + (Y.card + 1) * (X.card - K) := by
      zify [hT_le_X, hK_le_X]; ring
    omega
  let TL : Finset V := T.image (fun i => C[i.val]'i.isLt)
  let TR : Finset V := T.image (fun i => C[(nX C X i).val]'(nX C X i).isLt)
  have hTL_sub : TL ⊆ X := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp (mem_filter.mp (hT hi)).1).2
  have hTR_sub : TR ⊆ X := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (z32 hXsub hX2 i).2.2.1
  have hTL_inj : Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (T : Set (Fin C.length)) :=
    fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hTR_inj : Set.InjOn (fun i : Fin C.length => C[(nX C X i).val]'(nX C X i).isLt) (T : Set (Fin C.length)) :=
    fun a ha b hb h => z37 hXsub hX2 (mem_filter.mp (hT ha)).1 (mem_filter.mp (hT hb)).1
      (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hL_sum := hsub_lb TL hTL_sub (card_image_of_injOn hTL_inj)
  have hR_sum := hsub_lb TR hTR_sub (card_image_of_injOn hTR_inj)
  have hL_le : ∑ x ∈ TL, (G.neighborFinset x ∩ insert w Y).card ≤ ∑ i ∈ T, (G.neighborFinset (gE C i) ∩ X).card := by
    rw [sum_image hTL_inj]
    refine sum_le_sum fun i hi => ?_
    have hiS := hT hi
    exact z31 htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
      (C[i.val]'i.isLt) (gE C i) (mem_filter.mp (mem_filter.mp hiS).1).2
      (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hiS, (hends i hiS).1⟩) (hends i hiS).2.2.2.1
  have hR_le : ∑ x ∈ TR, (G.neighborFinset x ∩ insert w Y).card ≤ ∑ i ∈ T, (G.neighborFinset (gR C X i) ∩ X).card := by
    rw [sum_image hTR_inj]
    refine sum_le_sum fun i hi => ?_
    have hiS := hT hi
    exact z31 htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
      (C[(nX C X i).val]'(nX C X i).isLt) (gR C X i) (z32 hXsub hX2 i).2.2.1
      (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hiS, (hends i hiS).2.1⟩) (hends i hiS).2.2.2.2
  rw [sum_add_distrib]; linarith only [hL_sum, hR_sum, hL_le, hR_le]
private lemma z66 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (j : Fin C.length) (a b : ℕ) (_ha : 1 ≤ a) (_hb : b ≤ gL C X j) (hab : a ≤ b)
    (v : V) :
    let subArc := (Icc a b).image (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)))
    2 * (G.neighborFinset v ∩ subArc).card ≤ (b - a + 1) + (b - a + 1) % 2 := by
  classical
  have hc0 : 0 < C.length := by have := hC.1; omega
  have hlen_lt : gL C X j < C.length := by
    have := (z32 hXsub hX2 j).2.1; unfold gL; omega
  let L := b - a + 1
  let f : Fin L → V := fun t => C[(j.val + (a + t.val)) % C.length]'(Nat.mod_lt _ hc0)
  let A : Finset (Fin L) := univ.filter (fun t => G.Adj v (f t))
  have hno_consec : ∀ p q : Fin L, p.val + 1 = q.val → ¬ (p ∈ A ∧ q ∈ A) := by
    rintro p q hpq ⟨h1, h2⟩
    have ha1 : G.Adj v (f p) := (mem_filter.mp h1).2
    have ha2 : G.Adj v (f q) := (mem_filter.mp h2).2
    have hadj : G.Adj (f p) (f q) := by
      have hstep := isSimpleCycle_adj_mod hC (j.val + (a + p.val))
      simpa [f, Nat.add_assoc, hpq] using hstep
    exact htri {v, f p, f q}
      (by simp [isNClique_iff, isClique_iff, Set.Pairwise, ha1, ha2, hadj,
        ha1.symm, ha2.symm, hadj.symm, ha1.ne, ha2.ne, hadj.ne, ha1.ne.symm, ha2.ne.symm, hadj.ne.symm])
  have hA_le : 2 * A.card ≤ L + L % 2 := by
    have h := z16 L A hno_consec; omega
  have hsub : G.neighborFinset v ∩ (Icc a b).image
      (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ hc0)) ⊆ A.image f := by
    intro z hz
    obtain ⟨hzv, hza⟩ := mem_inter.mp hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hza
    have hm' := mem_Icc.mp hm
    refine mem_image.mpr ⟨⟨m - a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa [f, Nat.add_sub_of_le hm'.1] using (G.mem_neighborFinset v _).mp hzv
    · simp [f, Nat.add_sub_of_le hm'.1]
  have hc_le : (G.neighborFinset v ∩ (Icc a b).image
      (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ hc0))).card ≤ A.card :=
    (card_le_card hsub).trans card_image_le
  dsimp only; omega
private lemma z67 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C) (w w' : V) (hw' : w' ∉ C) (hw'_ne : w' ≠ w)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cN C.length i.val]'(z18 (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cP C.length i.val]'(z17 (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cP C.length j.val]'(z17 (by have := j.isLt; omega)))))) :
    let IX_S := gIS C X
    let R2 := g2 C X
    let R3 := g3 C X
    let R4 := g4 C X
    let S := C.toFinset \ (X ∪ Y)
    let r4S := ∑ j ∈ R4, gL C X j
    let r4O := (R4.filter (fun j => gL C X j % 2 = 1)).card
    let H := R2.filter (fun i => G.Adj w' (gE C i) ∨ G.Adj w' (gR C X i))
    let m_r3 := (R3.filter (fun j => G.Adj w' (gM C j))).card
    let eR3 := ∑ j ∈ R3, (G.neighborFinset w' ∩ oA C X j).card
    let EL_nonR2 := (R3 ∪ R4).filter (fun j => G.Adj w' (gE C j))
    let ER_nonR2 := (R3 ∪ R4).filter (fun j => G.Adj w' (gR C X j))
    H.card = ∑ i ∈ R2, ((if G.Adj w' (gE C i) then 1 else 0) + (if G.Adj w' (gR C X i) then 1 else 0)) ∧
    H.card + EL_nonR2.card + ER_nonR2.card ≤ 2 ∧
    H.card ≤ R2.card ∧
    2 * (G.neighborFinset w' ∩ S).card ≤
      2 * (H.card + EL_nonR2.card + ER_nonR2.card) + 2 * m_r3 + r4S - 2 * R4.card + r4O ∧
    eR3 ≤ R3.card + (2 - H.card) ∧
    eR3 + 2 * m_r3 ≤ 3 * R3.card ∧
    (R4.card = 0 → m_r3 = R3.card → (G.neighborFinset w' ∩ S).card ≤ R3.card + H.card) ∧
    ((∀ i ∈ IX_S, ¬ G.Adj w' (gE C i) ∧ ¬ G.Adj w' (gR C X i)) →
      2 * (G.neighborFinset w' ∩ S).card ≤ 2 * m_r3 + r4S - 2 * R4.card + r4O) := by
  classical
  have hc0 : 0 < C.length := by have := hC.1; omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
  let R2 := IX_S.filter (fun i => gL C X i = 2)
  let R3 := IX_S.filter (fun i => gL C X i = 3)
  let R4 := IX_S.filter (fun i => 4 ≤ gL C X i)
  let S := C.toFinset \ (X ∪ Y)
  let r4S := ∑ j ∈ R4, gL C X j
  let r4O := (R4.filter (fun j => gL C X j % 2 = 1)).card
  let H := R2.filter (fun i => G.Adj w' (gE C i) ∨ G.Adj w' (gR C X i))
  let m_r3 := (R3.filter (fun j => G.Adj w' (gM C j))).card
  let eR3 := ∑ j ∈ R3, (G.neighborFinset w' ∩ oA C X j).card
  let EL_nonR2 := (R3 ∪ R4).filter (fun j => G.Adj w' (gE C j))
  let ER_nonR2 := (R3 ∪ R4).filter (fun j => G.Adj w' (gR C X j))
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (oA C X) at hS_eq
  change ∀ i ∈ IX_S, _ at hends
  have hprev_eq : ∀ i ∈ IX_S, gR C X i =
      C[cP C.length (nX C X i).val]'(z17 hc0) := by
    intro i hi
    have h2a := z33 hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [gR, nX]; congr 1
    have hp := z19 (c := C.length) (i := (i.val + gL C X i) % C.length)
      (by omega) (Nat.mod_lt _ hc0)
    unfold cN at hp
    have hadd : gL C X i + 1 = aL C X i := by unfold gL; omega
    have hmod : ((i.val + gL C X i) % C.length + 1) % C.length = (i.val + aL C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hp; exact hp.symm
  let AL := IX_S.filter (fun i => G.Adj w' (gE C i))
  let AR := IX_S.filter (fun i => G.Adj w' (gR C X i))
  have hAL1 : AL.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    by_contra hne
    exact (hW2' w' hw' hw'_ne).1 a b hne
      (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).2
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).2
      ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
  have hAR1 : AR.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
    by_contra hne
    have h1 := (mem_filter.mp ha).2; rw [hprev_eq a (mem_filter.mp ha).1] at h1
    have h2 := (mem_filter.mp hb).2; rw [hprev_eq b (mem_filter.mp hb).1] at h2
    exact (hW2' w' hw' hw'_ne).2 (nX C X a) (nX C X b)
      (fun e => hne (z37 hXsub hX2 (mem_filter.mp (mem_filter.mp ha).1).1
        (mem_filter.mp (mem_filter.mp hb).1).1 e))
      (z32 hXsub hX2 a).2.2.1 (z32 hXsub hX2 b).2.2.1 ⟨h1, h2⟩
  have hH_not_both : ∀ i ∈ R2, ¬ (G.Adj w' (gE C i) ∧ G.Adj w' (gR C X i)) := by
    rintro i hi ⟨h1, h2⟩
    have hab := (z61 C hC X hXsub hX2 i (mem_filter.mp hi).2).2
    exact htri {w', gE C i, gR C X i}
      (by simp [isNClique_iff, isClique_iff, Set.Pairwise, h1, h2, hab,
        h1.symm, h2.symm, hab.symm, h1.ne, h2.ne, hab.ne, h1.ne.symm, h2.ne.symm, hab.ne.symm])
  have hH_eq : H.card = ∑ i ∈ R2, ((if G.Adj w' (gE C i) then 1 else 0) + (if G.Adj w' (gR C X i) then 1 else 0)) := by
    rw [card_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases h1 : G.Adj w' (gE C i)
    · have h2 : ¬ G.Adj w' (gR C X i) := fun h => hH_not_both i hi ⟨h1, h⟩
      simp [h1, h2]
    · by_cases h2 : G.Adj w' (gR C X i)
      · simp [h1, h2]
      · simp [h1, h2]
  have hH_split : H.card = (R2.filter (fun i => G.Adj w' (gE C i))).card +
      (R2.filter (fun i => G.Adj w' (gR C X i))).card := by
    rw [hH_eq, sum_add_distrib, ← card_filter, ← card_filter]
  have hdisj2_34 : Disjoint R2 (R3 ∪ R4) := Finset.disjoint_left.mpr fun j h2 h34 => by
    have a := (mem_filter.mp h2).2
    rcases mem_union.mp h34 with h3 | h4
    · have b := (mem_filter.mp h3).2; omega
    · have b := (mem_filter.mp h4).2; omega
  have hL_tot : (R2.filter (fun i => G.Adj w' (gE C i))).card + EL_nonR2.card ≤ AL.card := by
    rw [← card_union_of_disjoint (hdisj2_34.mono (filter_subset _ _) (filter_subset _ _))]
    refine card_le_card fun i hi => ?_
    rcases mem_union.mp hi with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    · rcases mem_union.mp (mem_filter.mp h).1 with h3 | h4
      · exact mem_filter.mpr ⟨(mem_filter.mp h3).1, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h4).1, (mem_filter.mp h).2⟩
  have hR_tot : (R2.filter (fun i => G.Adj w' (gR C X i))).card + ER_nonR2.card ≤ AR.card := by
    rw [← card_union_of_disjoint (hdisj2_34.mono (filter_subset _ _) (filter_subset _ _))]
    refine card_le_card fun i hi => ?_
    rcases mem_union.mp hi with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    · rcases mem_union.mp (mem_filter.mp h).1 with h3 | h4
      · exact mem_filter.mpr ⟨(mem_filter.mp h3).1, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h4).1, (mem_filter.mp h).2⟩
  have hends_le2 : H.card + EL_nonR2.card + ER_nonR2.card ≤ 2 := by omega
  have hH_le_R2 : H.card ≤ R2.card := card_le_card (filter_subset _ _)
  have hdisj23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun j h2 h3 => by
    have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h3).2; omega
  have hdisj34 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun j h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; omega
  have hpart_S : (G.neighborFinset w' ∩ S).card =
      (∑ i ∈ R2, (G.neighborFinset w' ∩ oA C X i).card) +
      (∑ j ∈ R3, (G.neighborFinset w' ∩ oA C X j).card) +
      (∑ j ∈ R4, (G.neighborFinset w' ∩ oA C X j).card) := by
    have hdisj_oa : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun i => G.neighborFinset w' ∩ oA C X i) :=
      fun a ha b hb hne => (z36 hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hne).mono
        inter_subset_right inter_subset_right
    have heq : G.neighborFinset w' ∩ S = IX_S.biUnion (fun i => G.neighborFinset w' ∩ oA C X i) := by
      rw [hS_eq, inter_biUnion]
    rw [heq, card_biUnion hdisj_oa]
    have hunion : R2 ∪ R3 ∪ R4 = IX_S := by
      ext j; simp only [mem_union, mem_filter, R2, R3, R4]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hj; have h2 := (mem_filter.mp hj).2
        by_cases e2 : gL C X j = 2
        · exact Or.inl (Or.inl ⟨hj, e2⟩)
        · by_cases e3 : gL C X j = 3
          · exact Or.inl (Or.inr ⟨hj, e3⟩)
          · exact Or.inr ⟨hj, by omega⟩
    rw [← hunion, sum_union (disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun j h2 h4 => by
      have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h4).2; omega, hdisj34⟩), sum_union hdisj23]
  have hR2_sum : ∑ i ∈ R2, (G.neighborFinset w' ∩ oA C X i).card = H.card := by
    rw [hH_eq]
    refine sum_congr rfl fun i hi => ?_
    have ho := (z61 C hC X hXsub hX2 i (mem_filter.mp hi).2).1
    have hne := (hends i (mem_filter.mp hi).1).2.2.1
    rw [ho]; by_cases h1 : G.Adj w' (gE C i) <;> by_cases h2 : G.Adj w' (gR C X i)
    · exact (hH_not_both i hi ⟨h1, h2⟩).elim
    · have : G.neighborFinset w' ∩ {gE C i, gR C X i} = {gE C i} := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl⟩; exact rfl; exact (h2 h).elim
        · rintro rfl; exact ⟨h1, Or.inl rfl⟩
      rw [this]; simp [h1, h2]
    · have : G.neighborFinset w' ∩ {gE C i, gR C X i} = {gR C X i} := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl⟩; exact (h1 h).elim; exact rfl
        · rintro rfl; exact ⟨h2, Or.inr rfl⟩
      rw [this]; simp [h1, h2]
    · have : G.neighborFinset w' ∩ {gE C i, gR C X i} = ∅ := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl | rfl⟩; exact h1 h; exact h2 h
      rw [this]; simp [h1, h2]
  have hR3_each : ∀ j ∈ R3,
      (G.neighborFinset w' ∩ oA C X j).card =
        (if G.Adj w' (gE C j) then 1 else 0) + (if G.Adj w' (gM C j) then 1 else 0) +
        (if G.Adj w' (gR C X j) then 1 else 0) ∧
      (G.Adj w' (gM C j) → ¬ G.Adj w' (gE C j) ∧ ¬ G.Adj w' (gR C X j)) := by
    intro j hj
    obtain ⟨ho, hLM, hMR, hLR, _, _, ha1, ha2⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hj).2
    have hmid_no : G.Adj w' (gM C j) → ¬ G.Adj w' (gE C j) ∧ ¬ G.Adj w' (gR C X j) := fun hm =>
      ⟨fun h1 => htri {w', gE C j, gM C j} (by simp [isNClique_iff, isClique_iff,
        Set.Pairwise, h1, hm, ha1, h1.symm, hm.symm, ha1.symm, h1.ne, hm.ne, ha1.ne, h1.ne.symm, hm.ne.symm, ha1.ne.symm]),
       fun h2 => htri {w', gM C j, gR C X j} (by simp [isNClique_iff, isClique_iff,
        Set.Pairwise, hm, h2, ha2, hm.symm, h2.symm, ha2.symm, hm.ne, h2.ne, ha2.ne, hm.ne.symm, h2.ne.symm, ha2.ne.symm])⟩
    refine ⟨?_, hmid_no⟩
    rw [ho, show G.neighborFinset w' ∩ {gE C j, gM C j, gR C X j} =
        ({gE C j, gM C j, gR C X j} : Finset V).filter (fun z => G.Adj w' z) by
      ext z; simp [mem_inter, G.mem_neighborFinset, and_comm]]
    rw [card_filter, sum_insert (by simp [hLM, hLR]), sum_insert (by simp [hMR]), sum_singleton]; omega
  have hR3_sum : eR3 = (R3.filter (fun j => G.Adj w' (gE C j))).card +
      (R3.filter (fun j => G.Adj w' (gR C X j))).card + m_r3 := by
    dsimp only [eR3, m_r3]
    rw [sum_congr rfl fun j hj => (hR3_each j hj).1, sum_add_distrib, sum_add_distrib,
      ← card_filter, ← card_filter, ← card_filter]; omega
  have hR3_1b : eR3 + 2 * m_r3 ≤ 3 * R3.card := by
    dsimp only [eR3, m_r3]
    rw [card_filter, show 2 * ∑ j ∈ R3, (if G.Adj w' (gM C j) then 1 else 0) =
        ∑ j ∈ R3, 2 * (if G.Adj w' (gM C j) then 1 else 0) by rw [mul_sum],
      ← sum_add_distrib, show 3 * R3.card = ∑ _j ∈ R3, 3 by rw [sum_const, smul_eq_mul, mul_comm]]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨heq, hno⟩ := hR3_each j hj
    rw [heq]
    by_cases hm : G.Adj w' (gM C j)
    · obtain ⟨h1, h2⟩ := hno hm; simp [hm, h1, h2]
    · simp only [hm, ite_false]; split_ifs <;> omega
  have hR4_each : ∀ j ∈ R4,
      2 * (G.neighborFinset w' ∩ oA C X j).card ≤
        2 * ((if G.Adj w' (gE C j) then 1 else 0) + (if G.Adj w' (gR C X j) then 1 else 0)) +
        (gL C X j - 2) + gL C X j % 2 := by
    intro j hj
    have h4 : 4 ≤ gL C X j := (mem_filter.mp hj).2
    let midArc := (Icc 2 (gL C X j - 1)).image
      (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ hc0))
    have hsub : G.neighborFinset w' ∩ oA C X j ⊆
        (G.neighborFinset w' ∩ {gE C j}) ∪ (G.neighborFinset w' ∩ {gR C X j}) ∪
        (G.neighborFinset w' ∩ midArc) := by
      intro z hz
      obtain ⟨hzw, hzo⟩ := mem_inter.mp hz
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
      have hm' := mem_Icc.mp hm
      by_cases hm1 : m = 1
      · subst hm1; exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hzw, mem_singleton.mpr rfl⟩))
      · by_cases hml : m = gL C X j
        · subst hml; exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hzw, mem_singleton.mpr rfl⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hzw, mem_image.mpr ⟨m, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le ((G.neighborFinset w' ∩ {gE C j}) ∪ (G.neighborFinset w' ∩ {gR C X j}))
      (G.neighborFinset w' ∩ midArc)
    have h3 := card_union_le (G.neighborFinset w' ∩ {gE C j}) (G.neighborFinset w' ∩ {gR C X j})
    have hL : (G.neighborFinset w' ∩ {gE C j}).card = if G.Adj w' (gE C j) then 1 else 0 := by
      by_cases h : G.Adj w' (gE C j)
      · rw [if_pos h, show G.neighborFinset w' ∩ {gE C j} = {gE C j} by
          ext z; simp [G.mem_neighborFinset, h]]; simp
      · rw [if_neg h, show G.neighborFinset w' ∩ {gE C j} = ∅ by
          ext z; simp [G.mem_neighborFinset]; rintro hz rfl; exact h hz]; simp
    have hR : (G.neighborFinset w' ∩ {gR C X j}).card = if G.Adj w' (gR C X j) then 1 else 0 := by
      by_cases h : G.Adj w' (gR C X j)
      · rw [if_pos h, show G.neighborFinset w' ∩ {gR C X j} = {gR C X j} by
          ext z; simp [G.mem_neighborFinset, h]]; simp
      · rw [if_neg h, show G.neighborFinset w' ∩ {gR C X j} = ∅ by
          ext z; simp [G.mem_neighborFinset]; rintro hz rfl; exact h hz]; simp
    have hmid := z66 htri C hC X hXsub hX2 j 2 (gL C X j - 1) (by omega) (by omega) (by omega) w'
    have hlen : gL C X j - 1 - 2 + 1 = gL C X j - 2 := by omega
    have hmod : (gL C X j - 2) % 2 = gL C X j % 2 := by omega
    change 2 * (G.neighborFinset w' ∩ midArc).card ≤ _ at hmid
    rw [hlen, hmod] at hmid
    omega
  have hodd_sum : r4O = ∑ j ∈ R4, gL C X j % 2 := by
    dsimp only [r4O]; rw [card_filter]
    exact sum_congr rfl fun j _ => by by_cases h : gL C X j % 2 = 1 <;> [rw [if_pos h, h]; (rw [if_neg h]; omega)]
  have hR4_sum : 2 * (∑ j ∈ R4, (G.neighborFinset w' ∩ oA C X j).card) ≤
      2 * ((R4.filter (fun j => G.Adj w' (gE C j))).card + (R4.filter (fun j => G.Adj w' (gR C X j))).card) +
      (r4S - 2 * R4.card) + r4O := by
    rw [mul_sum]
    calc ∑ j ∈ R4, 2 * (G.neighborFinset w' ∩ oA C X j).card
        ≤ ∑ j ∈ R4, (2 * ((if G.Adj w' (gE C j) then 1 else 0) + (if G.Adj w' (gR C X j) then 1 else 0)) +
            (gL C X j - 2) + gL C X j % 2) := sum_le_sum hR4_each
      _ = 2 * ((R4.filter (fun j => G.Adj w' (gE C j))).card + (R4.filter (fun j => G.Adj w' (gR C X j))).card) +
          (∑ j ∈ R4, (gL C X j - 2)) + r4O := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, ← card_filter, ← card_filter, hodd_sum]
      _ = _ := by
          have hsub : (∑ j ∈ R4, (gL C X j - 2)) + 2 * R4.card = r4S := by
            dsimp only [r4S]
            rw [show 2 * R4.card = ∑ _j ∈ R4, 2 by rw [sum_const, smul_eq_mul, mul_comm], ← sum_add_distrib]
            exact sum_congr rfl fun j hj => Nat.sub_add_cancel (by have := (mem_filter.mp hj).2; omega)
          omega
  have hEL_eq : EL_nonR2.card = (R3.filter (fun j => G.Adj w' (gE C j))).card +
      (R4.filter (fun j => G.Adj w' (gE C j))).card := by
    dsimp only [EL_nonR2]; rw [filter_union, card_union_of_disjoint (hdisj34.mono (filter_subset _ _) (filter_subset _ _))]
  have hER_eq : ER_nonR2.card = (R3.filter (fun j => G.Adj w' (gR C X j))).card +
      (R4.filter (fun j => G.Adj w' (gR C X j))).card := by
    dsimp only [ER_nonR2]; rw [filter_union, card_union_of_disjoint (hdisj34.mono (filter_subset _ _) (filter_subset _ _))]
  have h2R4_le : 2 * R4.card ≤ r4S := by
    dsimp only [r4S]
    calc 2 * R4.card = ∑ _j ∈ R4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R4, gL C X j := sum_le_sum fun j hj => by have := (mem_filter.mp hj).2; omega
  have hmain_cap : 2 * (G.neighborFinset w' ∩ S).card ≤
      2 * (H.card + EL_nonR2.card + ER_nonR2.card) + 2 * m_r3 + r4S - 2 * R4.card + r4O := by
    omega
  have hm_le : m_r3 ≤ R3.card := card_le_card (filter_subset _ _)
  have heR3_1a : eR3 ≤ R3.card + (2 - H.card) := by
    rw [hR3_sum]; omega
  have hr40_imp : R4.card = 0 → m_r3 = R3.card → (G.neighborFinset w' ∩ S).card ≤ R3.card + H.card := by
    intro hr40 hm_eq
    have hR4_e : R4 = ∅ := card_eq_zero.mp hr40
    have hsum4 : ∑ j ∈ R4, (G.neighborFinset w' ∩ oA C X j).card = 0 := by rw [hR4_e]; simp
    have hall_m : ∀ j ∈ R3, G.Adj w' (gM C j) := by
      have hsub := eq_of_subset_of_card_le (filter_subset (fun j => G.Adj w' (gM C j)) R3) (by omega)
      intro j hj; rw [← hsub] at hj; exact (mem_filter.mp hj).2
    have hR3_le : eR3 ≤ R3.card := by
      dsimp only [eR3]
      calc ∑ j ∈ R3, (G.neighborFinset w' ∩ oA C X j).card
          ≤ ∑ _j ∈ R3, 1 := sum_le_sum fun j hj => by
              obtain ⟨heq, hno⟩ := hR3_each j hj
              have hm := hall_m j hj; obtain ⟨h1, h2⟩ := hno hm
              rw [heq]; simp [hm, h1, h2]
        _ = R3.card := by rw [sum_const, smul_eq_mul, mul_one]
    omega
  have hno_ends : (∀ i ∈ IX_S, ¬ G.Adj w' (gE C i) ∧ ¬ G.Adj w' (gR C X i)) →
      2 * (G.neighborFinset w' ∩ S).card ≤ 2 * m_r3 + r4S - 2 * R4.card + r4O := by
    intro hno
    have hH0 : H.card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi h =>
      h.elim (hno i (mem_filter.mp hi).1).1 (hno i (mem_filter.mp hi).1).2)
    have hEL0 : EL_nonR2.card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj =>
      (hno j (by rcases mem_union.mp hj with h3 | h4 <;> exact (mem_filter.mp ‹_›).1)).1)
    have hER0 : ER_nonR2.card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj =>
      (hno j (by rcases mem_union.mp hj with h3 | h4 <;> exact (mem_filter.mp ‹_›).1)).2)
    omega
  exact ⟨hH_eq, hends_le2, hH_le_R2, hmain_cap, heR3_1a, hR3_1b, hr40_imp, hno_ends⟩
private lemma z68 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hW3 : ∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
      C[i1.val]'i1.isLt ∈ X →
      C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
      (∀ s, 1 ≤ s → s ≤ len →
        C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
      C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
      ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (i j : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X)
    (hi2 : gL C X i = 2) (hj3 : gL C X j = 3) :
    ((G.Adj (gM C j) (gE C i) ∨ G.Adj (gM C j) (gR C X i)) →
      (G.neighborFinset (gE C j) ∩ oA C X i).card +
      (G.neighborFinset (gR C X j) ∩ oA C X i).card = 0 ∧
      (G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card = 1) ∧
    (G.neighborFinset (gM C j) ∩ oA C X i).card ≤ 1 ∧
    2 * (G.neighborFinset (gM C j) ∩ oA C X i).card ≤
      4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
               (G.neighborFinset (gR C X i) ∩ oA C X j).card) := by
  classical
  have hc0 : 0 < C.length := by have := hC.1; omega
  obtain ⟨hopen_i, hab_i⟩ := z61 C hC X hXsub hX2 i hi2
  obtain ⟨hopen_j, hLM, hMR, hLR, _, _, hajmj, hmjbj⟩ := z62 C hC X hXsub hX2 j hj3
  obtain ⟨_, _, _, hS_eq, _, _⟩ := z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  have hnot_both_m : ¬ (G.Adj (gM C j) (gE C i) ∧ G.Adj (gM C j) (gR C X i)) := by
    rintro ⟨h1, h2⟩
    exact htri {gM C j, gE C i, gR C X i}
      (by simp [isNClique_iff, isClique_iff, Set.Pairwise, h1, h2, hab_i,
        h1.symm, h2.symm, hab_i.symm, h1.ne, h2.ne, hab_i.ne, h1.ne.symm, h2.ne.symm, hab_i.ne.symm])
  have hm_le1 : (G.neighborFinset (gM C j) ∩ oA C X i).card ≤ 1 := by
    rw [hopen_i]
    refine card_le_one.mpr fun x hx y hy => ?_
    have hxa := (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1
    have hya := (G.mem_neighborFinset _ _).mp (mem_inter.mp hy).1
    rcases mem_insert.mp (mem_inter.mp hx).2 with rfl | hx2
    · rcases mem_insert.mp (mem_inter.mp hy).2 with rfl | hy2
      · rfl
      · rw [mem_singleton.mp hy2] at hya; exact (hnot_both_m ⟨hxa, hya⟩).elim
    · rw [mem_singleton.mp hx2] at hxa ⊢
      rcases mem_insert.mp (mem_inter.mp hy).2 with rfl | hy2
      · exact (hnot_both_m ⟨hya, hxa⟩).elim
      · exact (mem_singleton.mp hy2).symm
  have hij : i ≠ j := fun e => by subst e; omega
  let d := (j.val + C.length - i.val) % C.length
  have hd_lt : d < C.length := Nat.mod_lt _ hc0
  have hd_add : (i.val + d) % C.length = j.val := by
    dsimp only [d]; have := z22 i.isLt j.isLt; exact this
  have hspec_i := z32 hXsub hX2 i
  have harc_i : aL C X i = 3 := by unfold gL at hi2; omega
  have hd_ge3 : 3 ≤ d := by
    by_contra! hlt
    have hne0 : d ≠ 0 := fun h0 => hij (Fin.ext (by rw [← hd_add, h0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]))
    have := hspec_i.2.2.2 d (by omega) (by omega)
    exact this (by simpa [hd_add] using hjX)
  have hd_le : d + 4 ≤ C.length := by
    by_contra! hgt
    have hpos : 1 ≤ C.length - d := by omega
    have hle3 : C.length - d ≤ 3 := by omega
    have hspec_j := z32 hXsub hX2 j
    have harc_j : aL C X j = 4 := by unfold gL at hj3; omega
    have hmod : (j.val + (C.length - d)) % C.length = i.val := by
      rw [← hd_add, Nat.mod_add_mod, show i.val + d + (C.length - d) = i.val + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact hspec_j.2.2.2 (C.length - d) hpos (by omega) (by simpa [hmod] using hiX)
  have hjS : j ∈ ((univ : Finset (Fin C.length)).filter (fun t => C[t.val]'t.isLt ∈ X)).filter
      (fun t => 2 ≤ gL C X t) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hjX⟩, by omega⟩
  have hmemS : ∀ z ∈ oA C X j, z ∉ X ∪ Y := fun z hz =>
    (mem_sdiff.mp (hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, hz⟩)).2
  have hnotX_i : ∀ s, 1 ≤ s → s ≤ 2 → C[(i.val + s) % C.length]'(Nat.mod_lt _ hc0) ∉ X :=
    fun s hs1 hs2 => hspec_i.2.2.2 s hs1 (by omega)
  have hi_nextX : C[(i.val + 2 + 1) % C.length]'(Nat.mod_lt _ hc0) ∈ X := by
    simpa [harc_i, Nat.add_assoc] using hspec_i.2.2.1
  have hpos_aj : C[(i.val + (d + 1)) % C.length]'(Nat.mod_lt _ hc0) = gE C j := by
    dsimp only [gE, cN]; congr 1
    rw [show i.val + (d + 1) = (i.val + d) + 1 by omega, ← Nat.mod_add_mod, hd_add]
  have hpos_mj : C[(i.val + (d + 2)) % C.length]'(Nat.mod_lt _ hc0) = gM C j := by
    dsimp only [gM]; congr 1
    rw [show i.val + (d + 2) = (i.val + d) + 2 by omega, ← Nat.mod_add_mod, hd_add]
  have hpos_bj : C[(i.val + (d + 3)) % C.length]'(Nat.mod_lt _ hc0) = gR C X j := by
    dsimp only [gR]; congr 1
    rw [hj3, show i.val + (d + 3) = (i.val + d) + 3 by omega, ← Nat.mod_add_mod, hd_add]
  have hW3_1 := hW3 i 2 (d + 1) le_rfl (by omega) (by omega) hiX hi_nextX hnotX_i
    (hpos_aj ▸ hmemS _ (hopen_j ▸ by simp)) (by
      have : i.val + (d + 1) + 1 = i.val + (d + 2) := by omega
      simpa [this, hpos_mj] using hmemS _ (hopen_j ▸ by simp))
  have hW3_2 := hW3 i 2 (d + 2) le_rfl (by omega) (by omega) hiX hi_nextX hnotX_i
    (hpos_mj ▸ hmemS _ (hopen_j ▸ by simp)) (by
      have : i.val + (d + 2) + 1 = i.val + (d + 3) := by omega
      simpa [this, hpos_bj] using hmemS _ (hopen_j ▸ by simp))
  have hsegL_i : C[(i.val + 1) % C.length]'(Nat.mod_lt _ hc0) = gE C i := rfl
  have hsegR_i : C[(i.val + 2) % C.length]'(Nat.mod_lt _ hc0) = gR C X i := by
    dsimp only [gR]; congr 1; rw [hi2]
  have hW3_1' : ¬ (G.Adj (gE C i) (gE C j) ∧ G.Adj (gR C X i) (gM C j)) ∧
      ¬ (G.Adj (gR C X i) (gE C j) ∧ G.Adj (gE C i) (gM C j)) := by
    simpa [hsegL_i, hsegR_i, hpos_aj, show i.val + (d + 1) + 1 = i.val + (d + 2) by omega, hpos_mj] using hW3_1
  have hW3_2' : ¬ (G.Adj (gE C i) (gM C j) ∧ G.Adj (gR C X i) (gR C X j)) ∧
      ¬ (G.Adj (gR C X i) (gM C j) ∧ G.Adj (gE C i) (gR C X j)) := by
    simpa [hsegL_i, hsegR_i, hpos_mj, show i.val + (d + 2) + 1 = i.val + (d + 3) by omega, hpos_bj] using hW3_2
  have hexcl : (G.Adj (gM C j) (gE C i) ∨ G.Adj (gM C j) (gR C X i)) →
      (G.neighborFinset (gE C j) ∩ oA C X i).card +
      (G.neighborFinset (gR C X j) ∩ oA C X i).card = 0 ∧
      (G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card = 1 := by
    intro hm
    have hno_ends : ¬ G.Adj (gE C j) (gE C i) ∧ ¬ G.Adj (gE C j) (gR C X i) ∧
        ¬ G.Adj (gR C X j) (gE C i) ∧ ¬ G.Adj (gR C X j) (gR C X i) := by
      rcases hm with hma | hmb
      · refine ⟨fun h => htri {gE C i, gE C j, gM C j} (by simp [isNClique_iff,
            isClique_iff, Set.Pairwise, h, h.symm, hma, hma.symm, hajmj, hajmj.symm,
            h.ne, h.ne.symm, hma.ne, hma.ne.symm, hajmj.ne, hajmj.ne.symm]),
          fun h => hW3_1'.2 ⟨h.symm, hma.symm⟩,
          fun h => htri {gE C i, gM C j, gR C X j} (by simp [isNClique_iff,
            isClique_iff, Set.Pairwise, h, h.symm, hma, hma.symm, hmjbj, hmjbj.symm,
            h.ne, h.ne.symm, hma.ne, hma.ne.symm, hmjbj.ne, hmjbj.ne.symm]),
          fun h => hW3_2'.1 ⟨hma.symm, h.symm⟩⟩
      · refine ⟨fun h => hW3_1'.1 ⟨h.symm, hmb.symm⟩,
          fun h => htri {gR C X i, gE C j, gM C j} (by simp [isNClique_iff,
            isClique_iff, Set.Pairwise, h, h.symm, hmb, hmb.symm, hajmj, hajmj.symm,
            h.ne, h.ne.symm, hmb.ne, hmb.ne.symm, hajmj.ne, hajmj.ne.symm]),
          fun h => hW3_2'.2 ⟨hmb.symm, h.symm⟩,
          fun h => htri {gR C X i, gM C j, gR C X j} (by simp [isNClique_iff,
            isClique_iff, Set.Pairwise, h, h.symm, hmb, hmb.symm, hmjbj, hmjbj.symm,
            h.ne, h.ne.symm, hmb.ne, hmb.ne.symm, hmjbj.ne, hmjbj.ne.symm])⟩
    have h0L : G.neighborFinset (gE C j) ∩ oA C X i = ∅ := by
      rw [hopen_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hno_ends.1 h; exact hno_ends.2.1 h
    have h0R : G.neighborFinset (gR C X j) ∩ oA C X i = ∅ := by
      rw [hopen_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hno_ends.2.2.1 h; exact hno_ends.2.2.2 h
    have h1 : (G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card = 1 := by
      rcases hm with hma | hmb
      · have hmb' : ¬ G.Adj (gM C j) (gR C X i) := fun h => hnot_both_m ⟨hma, h⟩
        have hA : G.neighborFinset (gE C i) ∩ oA C X j = {gM C j} := by
          rw [hopen_j]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h, rfl | rfl | rfl⟩
            · exact (hno_ends.1 h.symm).elim
            · rfl
            · exact (hno_ends.2.2.1 h.symm).elim
          · rintro rfl; exact ⟨hma.symm, Or.inr (Or.inl rfl)⟩
        have hB : G.neighborFinset (gR C X i) ∩ oA C X j = ∅ := by
          rw [hopen_j]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨h, rfl | rfl | rfl⟩
          · exact hno_ends.2.1 h.symm
          · exact hmb' h.symm
          · exact hno_ends.2.2.2 h.symm
        rw [hA, hB]; simp
      · have hma' : ¬ G.Adj (gM C j) (gE C i) := fun h => hnot_both_m ⟨h, hmb⟩
        have hA : G.neighborFinset (gE C i) ∩ oA C X j = ∅ := by
          rw [hopen_j]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨h, rfl | rfl | rfl⟩
          · exact hno_ends.1 h.symm
          · exact hma' h.symm
          · exact hno_ends.2.2.1 h.symm
        have hB : G.neighborFinset (gR C X i) ∩ oA C X j = {gM C j} := by
          rw [hopen_j]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h, rfl | rfl | rfl⟩
            · exact (hno_ends.2.1 h.symm).elim
            · rfl
            · exact (hno_ends.2.2.2 h.symm).elim
          · rintro rfl; exact ⟨hmb.symm, Or.inr (Or.inl rfl)⟩
        rw [hA, hB]; simp
    exact ⟨by rw [h0L, h0R]; simp, h1⟩
  refine ⟨hexcl, hm_le1, ?_⟩
  by_cases hm : G.Adj (gM C j) (gE C i) ∨ G.Adj (gM C j) (gR C X i)
  · have h1 := (hexcl hm).2; omega
  · have h0 : G.neighborFinset (gM C j) ∩ oA C X i = ∅ := by
      rw [hopen_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hm (Or.inl h); exact hm (Or.inr h)
    rw [h0]; simp
private lemma z69 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C) (w : V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cN C.length i.val]'(z18 (by have := i.isLt; omega)))
              (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cP C.length i.val]'(z17 (by have := i.isLt; omega)))
              (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))
    (hW3 : ∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
      C[i1.val]'i1.isLt ∈ X →
      C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
      (∀ s, 1 ≤ s → s ≤ len →
        C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
      C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
      ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))))) :
    let K := vertexConnectivity G
    let W' := (univ \ C.toFinset).erase w
    let R2 := g2 C X
    let R3 := g3 C X
    let R4 := g4 C X
    let S := C.toFinset \ (X ∪ Y)
    let r4S := ∑ j ∈ R4, gL C X j
    let r4O := (R4.filter (fun j => gL C X j % 2 = 1)).card
    let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
    let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)
    let eMd := ∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ X).card
    let e3e := ∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)
    let e4e := ∑ j ∈ R4, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)
    let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card))
    let eWS_R3 := ∑ u ∈ W', ∑ j ∈ R3, (G.neighborFinset u ∩ oA C X j).card
    eXS2 + eMd + e3e + e4e ≤ eXS ∧
    2 * (R3.card + R4.card) ≤ e3e + e4e ∧
    (∀ R3_sub : Finset (Fin C.length), R3_sub ⊆ R3 →
      2 * R3_sub.card * K ≤ 2 * (∑ j ∈ R3_sub, (G.neighborFinset (gM C j) ∩ X).card) +
        2 * (∑ j ∈ R3_sub, ∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) +
        2 * (∑ j ∈ R3_sub, (G.neighborFinset (gM C j) ∩ W').card) +
        4 * R3_sub.card * R3.card + R3_sub.card * (r4S + r4O)) ∧
    2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) ≤ R3L ∧
    6 * R3.card * K + R3L ≤ 2 * (eMd + e3e) + 2 * eWS_R3 +
      4 * R2.card * R3.card + 8 * R3.card * R3.card + R3.card * (3 * r4S - r4O) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  let K := vertexConnectivity G
  let W' := (univ \ C.toFinset).erase w
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ gL C X i)
  let R2 := IX_S.filter (fun i => gL C X i = 2)
  let R3 := IX_S.filter (fun i => gL C X i = 3)
  let R4 := IX_S.filter (fun i => 4 ≤ gL C X i)
  let S := C.toFinset \ (X ∪ Y)
  let r4S := ∑ j ∈ R4, gL C X j
  let r4O := (R4.filter (fun j => gL C X j % 2 = 1)).card
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (oA C X) at hS_eq
  change ∀ i ∈ IX_S, _ at hends
  have hdisj23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun j h2 h3 => by
    have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h3).2; omega
  have hdisj24 : Disjoint R2 R4 := Finset.disjoint_left.mpr fun j h2 h4 => by
    have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h4).2; omega
  have hdisj34 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun j h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; omega
  have hunion : R2 ∪ R3 ∪ R4 = IX_S := by
    ext j; simp only [mem_union, mem_filter, R2, R3, R4]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro hj; have h2 := (mem_filter.mp hj).2
      by_cases e2 : gL C X j = 2
      · exact Or.inl (Or.inl ⟨hj, e2⟩)
      · by_cases e3 : gL C X j = 3
        · exact Or.inl (Or.inr ⟨hj, e3⟩)
        · exact Or.inr ⟨hj, by omega⟩
  have hdisj_oa : (IX_S : Set (Fin C.length)).PairwiseDisjoint (oA C X) :=
    fun a ha b hb hne => z36 hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hne
  have hsum_S : ∀ f : V → ℕ, ∑ u ∈ S, f u =
      (∑ i ∈ R2, ∑ u ∈ oA C X i, f u) + (∑ j ∈ R3, ∑ u ∈ oA C X j, f u) +
      (∑ j ∈ R4, ∑ u ∈ oA C X j, f u) := by
    intro f
    rw [hS_eq, sum_biUnion hdisj_oa, ← hunion,
      sum_union (disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩), sum_union hdisj23]
  have heXS_split : (∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)) +
      (∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ X).card) +
      (∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) +
      (∑ j ∈ R4, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) ≤
      ∑ u ∈ S, (G.neighborFinset u ∩ X).card := by
    rw [hsum_S]
    have h2 : ∑ i ∈ R2, ∑ u ∈ oA C X i, (G.neighborFinset u ∩ X).card =
        ∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card) :=
      sum_congr rfl fun i hi => by
        rw [(z61 C hC X hXsub hX2 i (mem_filter.mp hi).2).1,
          sum_pair (hends i (mem_filter.mp hi).1).2.2.1]
    have h3 : ∑ j ∈ R3, ∑ u ∈ oA C X j, (G.neighborFinset u ∩ X).card =
        (∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ X).card) +
        (∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨ho, hLM, hMR, hLR, _, _, _, _⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hj).2
      rw [ho, sum_insert (by simp [hLM, hLR]), sum_insert (by simp [hMR]), sum_singleton]; omega
    have h4 : ∑ j ∈ R4, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card) ≤
        ∑ j ∈ R4, ∑ u ∈ oA C X j, (G.neighborFinset u ∩ X).card :=
      sum_le_sum fun j hj => by
        have hsub : ({gE C j, gR C X j} : Finset V) ⊆ oA C X j :=
          insert_subset (hends j (mem_filter.mp hj).1).1 (singleton_subset_iff.mpr (hends j (mem_filter.mp hj).1).2.1)
        have hp := sum_pair (f := fun u => (G.neighborFinset u ∩ X).card) (hends j (mem_filter.mp hj).1).2.2.1
        rw [← hp]
        exact sum_le_sum_of_subset hsub
    rw [h2, h3]; omega
  have hend_lb : ∀ j ∈ IX_S, 2 ≤ (G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card := by
    intro j hj
    have hL : 1 ≤ (G.neighborFinset (gE C j) ∩ X).card :=
      card_pos.mpr ⟨C[j.val]'j.isLt, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends j hj).2.2.2.1.symm,
        (mem_filter.mp (mem_filter.mp hj).1).2⟩⟩
    have hR : 1 ≤ (G.neighborFinset (gR C X j) ∩ X).card :=
      card_pos.mpr ⟨C[(nX C X j).val]'(nX C X j).isLt,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends j hj).2.2.2.2.symm, (z32 hXsub hX2 j).2.2.1⟩⟩
    omega
  have hnonR2_lb : 2 * (R3.card + R4.card) ≤
      (∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) +
      (∑ j ∈ R4, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) := by
    have h3 : 2 * R3.card ≤ ∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card) := by
      calc 2 * R3.card = ∑ _j ∈ R3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun j hj => hend_lb j (mem_filter.mp hj).1
    have h4 : 2 * R4.card ≤ ∑ j ∈ R4, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card) := by
      calc 2 * R4.card = ∑ _j ∈ R4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun j hj => hend_lb j (mem_filter.mp hj).1
    omega
  have hdeg_split : ∀ u ∈ S,
      K ≤ (G.neighborFinset u ∩ X).card +
        (∑ i ∈ R2, (G.neighborFinset u ∩ oA C X i).card) +
        (∑ j ∈ R3, (G.neighborFinset u ∩ oA C X j).card) +
        (∑ j ∈ R4, (G.neighborFinset u ∩ oA C X j).card) +
        (G.neighborFinset u ∩ W').card := by
    intro u huS
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) ∪ (G.neighborFinset u ∩ W') := by
      intro z hz
      by_cases hzC : z ∈ C.toFinset
      · by_cases hzX : z ∈ X
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩))
        · have hznotY : z ∉ Y := fun hy =>
            (mem_sdiff.mp huS).2 (mem_union_left Y (hNsub z (mem_insert_of_mem hy)
              ((G.mem_neighborFinset z u).mpr ((G.mem_neighborFinset u z).mp hz).symm)))
          exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩))
      · have hzw : z ≠ w := fun e => (mem_sdiff.mp huS).2 (mem_union_left Y
          (hNsub w (mem_insert_self w Y) ((G.mem_neighborFinset w u).mpr (e ▸ ((G.mem_neighborFinset u z).mp hz).symm))))
        exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_erase.mpr ⟨hzw, mem_sdiff.mpr ⟨mem_univ z, hzC⟩⟩⟩)
    have hc1 := (connectivity_le_neighbor_card u).trans ((card_le_card hsub).trans
      ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)))
    have hS_part : (G.neighborFinset u ∩ S).card =
        (∑ i ∈ R2, (G.neighborFinset u ∩ oA C X i).card) +
        (∑ j ∈ R3, (G.neighborFinset u ∩ oA C X j).card) +
        (∑ j ∈ R4, (G.neighborFinset u ∩ oA C X j).card) := by
      have hd : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun i => G.neighborFinset u ∩ oA C X i) :=
        fun a ha b hb hne => (hdisj_oa ha hb hne).mono inter_subset_right inter_subset_right
      rw [hS_eq, inter_biUnion, card_biUnion hd, ← hunion,
        sum_union (disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩), sum_union hdisj23]
    omega
  have hodd_sum : r4O = ∑ j ∈ R4, gL C X j % 2 := by
    dsimp only [r4O]; rw [card_filter]
    exact sum_congr rfl fun j _ => by by_cases h : gL C X j % 2 = 1 <;> [rw [if_pos h, h]; (rw [if_neg h]; omega)]
  have htri_arc : ∀ v : V, ∀ j ∈ IX_S,
      2 * (G.neighborFinset v ∩ oA C X j).card ≤ gL C X j + gL C X j % 2 := fun v j hj => by
    have h := z66 htri C hC X hXsub hX2 j 1 (gL C X j) le_rfl le_rfl
      (by have := (mem_filter.mp hj).2; omega) v
    have hlen : gL C X j - 1 + 1 = gL C X j := by have := (mem_filter.mp hj).2; omega
    dsimp only at h; rw [hlen] at h; exact h
  have hM3_any : ∀ R3_sub : Finset (Fin C.length), R3_sub ⊆ R3 →
      2 * R3_sub.card * K ≤ 2 * (∑ j ∈ R3_sub, (G.neighborFinset (gM C j) ∩ X).card) +
        2 * (∑ j ∈ R3_sub, ∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) +
        2 * (∑ j ∈ R3_sub, (G.neighborFinset (gM C j) ∩ W').card) +
        4 * R3_sub.card * R3.card + R3_sub.card * (r4S + r4O) := by
    intro R3_sub hsub
    have hper : ∀ j ∈ R3_sub,
        2 * K ≤ 2 * (G.neighborFinset (gM C j) ∩ X).card +
          2 * (∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) +
          2 * (G.neighborFinset (gM C j) ∩ W').card + 4 * R3.card + (r4S + r4O) := by
      intro j hj
      have hj3 := hsub hj
      have hmS : gM C j ∈ S := by
        obtain ⟨ho, _, _, _, _, _, _, _⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hj3).2
        exact hS_eq.symm ▸ mem_biUnion.mpr ⟨j, (mem_filter.mp hj3).1, ho ▸ by simp⟩
      have hd := hdeg_split (gM C j) hmS
      have h3 : 2 * (∑ j' ∈ R3, (G.neighborFinset (gM C j) ∩ oA C X j').card) ≤ 4 * R3.card := by
        rw [mul_sum]
        calc ∑ j' ∈ R3, 2 * (G.neighborFinset (gM C j) ∩ oA C X j').card
            ≤ ∑ _j' ∈ R3, 4 := sum_le_sum fun j' hj' => by
                have h := htri_arc (gM C j) j' (mem_filter.mp hj').1
                rw [(mem_filter.mp hj').2] at h; exact h
          _ = 4 * R3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h4 : 2 * (∑ j' ∈ R4, (G.neighborFinset (gM C j) ∩ oA C X j').card) ≤ r4S + r4O := by
        rw [mul_sum, hodd_sum, show r4S = ∑ j' ∈ R4, gL C X j' from rfl, ← sum_add_distrib]
        exact sum_le_sum fun j' hj' => htri_arc (gM C j) j' (mem_filter.mp hj').1
      omega
    calc 2 * R3_sub.card * K = ∑ _j ∈ R3_sub, 2 * K := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ j ∈ R3_sub, (2 * (G.neighborFinset (gM C j) ∩ X).card +
            2 * (∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) +
            2 * (G.neighborFinset (gM C j) ∩ W').card + 4 * R3.card + (r4S + r4O)) := sum_le_sum hper
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
            ← mul_sum, ← mul_sum, ← mul_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul]; ring
  have hmid_le_R3L : 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) ≤
      ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj =>
      (z68 htri C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW3 i j
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).2
        (mem_filter.mp hi).2 (mem_filter.mp hj).2).2.2
  have hprev_eq : ∀ i ∈ IX_S, gR C X i =
      C[cP C.length (nX C X i).val]'(z17 hc0) := by
    intro i hi
    have h2a := z33 hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [gR, nX]; congr 1
    have hp := z19 (c := C.length) (i := (i.val + gL C X i) % C.length)
      (by omega) (Nat.mod_lt _ hc0)
    unfold cN at hp
    have hadd : gL C X i + 1 = aL C X i := by unfold gL; omega
    have hmod : ((i.val + gL C X i) % C.length + 1) % C.length = (i.val + aL C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hp; exact hp.symm
  have hend_arc_le : ∀ j ∈ IX_S, ∀ j' ∈ IX_S,
      (G.neighborFinset (gE C j) ∩ oA C X j').card ≤ gL C X j' / 2 ∧
      (G.neighborFinset (gR C X j) ∩ oA C X j').card ≤ gL C X j' / 2 := by
    intro j hj j' hj'
    have hL_not : ¬ G.Adj (gE C j) (gE C j') := by
      by_cases hjj : j = j'
      · subst hjj; exact G.loopless.irrefl _
      · exact hW2a j j' hjj (mem_filter.mp (mem_filter.mp hj).1).2 (mem_filter.mp (mem_filter.mp hj').1).2
    have hR_not : ¬ G.Adj (gR C X j) (gR C X j') := by
      by_cases hjj : j = j'
      · subst hjj; exact G.loopless.irrefl _
      · rw [hprev_eq j hj, hprev_eq j' hj']
        exact hW2b (nX C X j) (nX C X j')
          (fun e => hjj (z37 hXsub hX2 (mem_filter.mp hj).1 (mem_filter.mp hj').1 e))
          (z32 hXsub hX2 j).2.2.1 (z32 hXsub hX2 j').2.2.1
    have h2' : 2 ≤ gL C X j' := (mem_filter.mp hj').2
    refine ⟨?_, ?_⟩
    · let subL := (Icc 2 (gL C X j')).image
        (fun m => C[(j'.val + m) % C.length]'(Nat.mod_lt _ hc0))
      have hsub : G.neighborFinset (gE C j) ∩ oA C X j' ⊆ G.neighborFinset (gE C j) ∩ subL := by
        intro z hz; obtain ⟨hza, hzo⟩ := mem_inter.mp hz; obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
        have hm' := mem_Icc.mp hm
        by_cases hm1 : m = 1
        · subst hm1; exact (hL_not ((G.mem_neighborFinset _ _).mp hza)).elim
        · exact mem_inter.mpr ⟨hza, mem_image.mpr ⟨m, mem_Icc.mpr ⟨by omega, hm'.2⟩, rfl⟩⟩
      have h1 := z66 htri C hC X hXsub hX2 j' 2 (gL C X j') (by omega) le_rfl (by omega) (gE C j)
      have h2 := card_le_card hsub; change 2 * (G.neighborFinset (gE C j) ∩ subL).card ≤ _ at h1; omega
    · let subR := (Icc 1 (gL C X j' - 1)).image
        (fun m => C[(j'.val + m) % C.length]'(Nat.mod_lt _ hc0))
      have hsub : G.neighborFinset (gR C X j) ∩ oA C X j' ⊆ G.neighborFinset (gR C X j) ∩ subR := by
        intro z hz; obtain ⟨hza, hzo⟩ := mem_inter.mp hz; obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
        have hm' := mem_Icc.mp hm
        by_cases hml : m = gL C X j'
        · subst hml; exact (hR_not ((G.mem_neighborFinset _ _).mp hza)).elim
        · exact mem_inter.mpr ⟨hza, mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm'.1, by omega⟩, rfl⟩⟩
      have h1 := z66 htri C hC X hXsub hX2 j' 1 (gL C X j' - 1) le_rfl (by omega) (by omega) (gR C X j)
      have h2 := card_le_card hsub; change 2 * (G.neighborFinset (gR C X j) ∩ subR).card ≤ _ at h1; omega
  have heXS_R3_bal : 6 * R3.card * K +
      (∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤
      2 * ((∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ X).card) +
        (∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card))) +
      2 * (∑ u ∈ W', ∑ j ∈ R3, (G.neighborFinset u ∩ oA C X j).card) +
      4 * R2.card * R3.card + 8 * R3.card * R3.card + R3.card * (3 * r4S - r4O) := by
    have hW_swap : ∑ u ∈ W', ∑ j ∈ R3, (G.neighborFinset u ∩ oA C X j).card =
        ∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ W').card + (G.neighborFinset (gM C j) ∩ W').card +
          (G.neighborFinset (gR C X j) ∩ W').card) := by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨ho, hLM, hMR, hLR, _, _, _, _⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hj).2
      have h1 : ∀ u ∈ W', (G.neighborFinset u ∩ oA C X j).card =
          ∑ z ∈ oA C X j, if G.Adj u z then 1 else 0 := fun u _ => by
        rw [← card_filter]; congr 1; ext z; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ z ∈ oA C X j, (G.neighborFinset z ∩ W').card =
          ∑ u ∈ W', if G.Adj u z then 1 else 0 := fun z _ => by
        rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun z hz => (h2 z hz).symm,
        ho, sum_insert (by simp [hLM, hLR]), sum_insert (by simp [hMR]), sum_singleton]; omega
    have hR2_swap : ∀ j ∈ R3, ∀ i ∈ R2,
        (G.neighborFinset (gE C j) ∩ oA C X i).card +
        (G.neighborFinset (gM C j) ∩ oA C X i).card +
        (G.neighborFinset (gR C X j) ∩ oA C X i).card =
        (G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card := by
      intro j hj i hi
      obtain ⟨ho_i, _⟩ := z61 C hC X hXsub hX2 i (mem_filter.mp hi).2
      obtain ⟨ho_j, hLM, hMR, hLR, _, _, _, _⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hj).2
      have hne_i := (hends i (mem_filter.mp hi).1).2.2.1
      have hLHS : (G.neighborFinset (gE C j) ∩ oA C X i).card +
          (G.neighborFinset (gM C j) ∩ oA C X i).card +
          (G.neighborFinset (gR C X j) ∩ oA C X i).card =
          ∑ z ∈ oA C X j, ∑ y ∈ oA C X i, if G.Adj z y then 1 else 0 := by
        rw [ho_j, sum_insert (by simp [hLM, hLR]), sum_insert (by simp [hMR]), sum_singleton]
        have hf : ∀ z : V, (G.neighborFinset z ∩ oA C X i).card = ∑ y ∈ oA C X i, if G.Adj z y then 1 else 0 :=
          fun z => by rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
        rw [hf, hf, hf]; omega
      have hRHS : (G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card =
          ∑ y ∈ oA C X i, ∑ z ∈ oA C X j, if G.Adj z y then 1 else 0 := by
        rw [ho_i, sum_pair hne_i]
        have hf : ∀ y : V, (G.neighborFinset y ∩ oA C X j).card = ∑ z ∈ oA C X j, if G.Adj z y then 1 else 0 :=
          fun y => by rw [← card_filter]; congr 1; ext z; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
        rw [hf, hf]
      rw [hLHS, sum_comm, ← hRHS]
    have hR4_sub : r4O ≤ 3 * r4S := by
      have : r4O ≤ R4.card := card_le_card (filter_subset _ _)
      have : 4 * R4.card ≤ r4S := by
        dsimp only [r4S]
        calc 4 * R4.card = ∑ _j ∈ R4, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ R4, gL C X j := sum_le_sum fun j hj => (mem_filter.mp hj).2
      omega
    have hper : ∀ j ∈ R3,
        6 * K + (∑ i ∈ R2, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤
        2 * ((G.neighborFinset (gM C j) ∩ X).card +
            ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) +
        2 * ((G.neighborFinset (gE C j) ∩ W').card + (G.neighborFinset (gM C j) ∩ W').card +
            (G.neighborFinset (gR C X j) ∩ W').card) +
        4 * R2.card + 8 * R3.card + (3 * r4S - r4O) := by
      intro j hj
      obtain ⟨ho, _, _, _, _, _, _, _⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hj).2
      have hjS := (mem_filter.mp hj).1
      have hLS : gE C j ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, ho ▸ by simp⟩
      have hMS : gM C j ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, ho ▸ by simp⟩
      have hRS : gR C X j ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, ho ▸ by simp⟩
      have dL := hdeg_split (gE C j) hLS
      have dM := hdeg_split (gM C j) hMS
      have dR := hdeg_split (gR C X j) hRS
      have hR2_id : 2 * ((∑ i ∈ R2, (G.neighborFinset (gE C j) ∩ oA C X i).card) +
            (∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) +
            (∑ i ∈ R2, (G.neighborFinset (gR C X j) ∩ oA C X i).card)) +
          (∑ i ∈ R2, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤ 4 * R2.card := by
        rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib,
          show 4 * R2.card = ∑ _i ∈ R2, 4 by rw [sum_const, smul_eq_mul, mul_comm]]
        refine sum_le_sum fun i hi => ?_
        rw [hR2_swap j hj i hi]
        have hle4 : 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card) ≤ 4 := by
          have ha := htri_arc (gE C i) j hjS; have hb := htri_arc (gR C X i) j hjS
          have hne_both : ∀ z ∈ oA C X j, ¬ (G.Adj (gE C i) z ∧ G.Adj (gR C X i) z) := by
            rintro z _ ⟨h1, h2⟩
            have hab := (z61 C hC X hXsub hX2 i (mem_filter.mp hi).2).2
            exact htri {z, gE C i, gR C X i} (by simp [isNClique_iff, isClique_iff,
              Set.Pairwise, h1, h2, hab, h1.symm, h2.symm, hab.symm, h1.ne, h2.ne, hab.ne, h1.ne.symm, h2.ne.symm, hab.ne.symm])
          by_cases hm : G.Adj (gM C j) (gE C i) ∨ G.Adj (gM C j) (gR C X i)
          · have h1 := (z68 htri C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW3 i j
              (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
              (mem_filter.mp (mem_filter.mp hjS).1).2 (mem_filter.mp hi).2 (mem_filter.mp hj).2).1 hm
            omega
          · have hd : Disjoint (G.neighborFinset (gE C i) ∩ oA C X j)
                (G.neighborFinset (gR C X i) ∩ oA C X j) :=
              Finset.disjoint_left.mpr fun z h1 h2 => hne_both z (mem_inter.mp h1).2
                ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp h1).1, (G.mem_neighborFinset _ _).mp (mem_inter.mp h2).1⟩
            have hsub : (G.neighborFinset (gE C i) ∩ oA C X j) ∪
                (G.neighborFinset (gR C X i) ∩ oA C X j) ⊆ {gE C j, gR C X j} := by
              intro z hz
              rcases mem_union.mp hz with h1 | h2
              · have hzo := ho ▸ (mem_inter.mp h1).2
                rcases mem_insert.mp hzo with rfl | hzo'
                · simp
                · rcases mem_insert.mp hzo' with rfl | hzo''
                  · exact (hm (Or.inl ((G.mem_neighborFinset _ _).mp (mem_inter.mp h1).1).symm)).elim
                  · rw [mem_singleton.mp hzo'']; simp
              · have hzo := ho ▸ (mem_inter.mp h2).2
                rcases mem_insert.mp hzo with rfl | hzo'
                · simp
                · rcases mem_insert.mp hzo' with rfl | hzo''
                  · exact (hm (Or.inr ((G.mem_neighborFinset _ _).mp (mem_inter.mp h2).1).symm)).elim
                  · rw [mem_singleton.mp hzo'']; simp
            have hc1 := card_le_card hsub
            have hc2 := card_insert_le (gE C j) {gR C X j}
            simp only [card_singleton] at hc2
            rw [card_union_of_disjoint hd] at hc1; omega
        omega
      have hR3_bd : 2 * ((∑ j' ∈ R3, (G.neighborFinset (gE C j) ∩ oA C X j').card) +
            (∑ j' ∈ R3, (G.neighborFinset (gM C j) ∩ oA C X j').card) +
            (∑ j' ∈ R3, (G.neighborFinset (gR C X j) ∩ oA C X j').card)) ≤ 8 * R3.card := by
        rw [← sum_add_distrib, ← sum_add_distrib, mul_sum,
          show 8 * R3.card = ∑ _j' ∈ R3, 8 by rw [sum_const, smul_eq_mul, mul_comm]]
        refine sum_le_sum fun j' hj' => ?_
        have h1 := hend_arc_le j hjS j' (mem_filter.mp hj').1
        have h2 := htri_arc (gM C j) j' (mem_filter.mp hj').1
        rw [(mem_filter.mp hj').2] at h1 h2; omega
      have hR4_bd : 2 * ((∑ j' ∈ R4, (G.neighborFinset (gE C j) ∩ oA C X j').card) +
            (∑ j' ∈ R4, (G.neighborFinset (gM C j) ∩ oA C X j').card) +
            (∑ j' ∈ R4, (G.neighborFinset (gR C X j) ∩ oA C X j').card)) ≤ 3 * r4S - r4O := by
        have hle : 2 * ((∑ j' ∈ R4, (G.neighborFinset (gE C j) ∩ oA C X j').card) +
              (∑ j' ∈ R4, (G.neighborFinset (gM C j) ∩ oA C X j').card) +
              (∑ j' ∈ R4, (G.neighborFinset (gR C X j) ∩ oA C X j').card)) + r4O ≤ 3 * r4S := by
          rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, hodd_sum, ← sum_add_distrib,
            show 3 * r4S = ∑ j' ∈ R4, 3 * gL C X j' by dsimp only [r4S]; rw [mul_sum]]
          refine sum_le_sum fun j' hj' => ?_
          have h1 := hend_arc_le j hjS j' (mem_filter.mp hj').1
          have h2 := htri_arc (gM C j) j' (mem_filter.mp hj').1
          omega
        omega
      omega
    rw [hW_swap]
    calc 6 * R3.card * K + (∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card)))
        = ∑ j ∈ R3, (6 * K + ∑ i ∈ R2, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) := by
          rw [sum_comm, sum_add_distrib, sum_const, smul_eq_mul]; ring
      _ ≤ ∑ j ∈ R3, (2 * ((G.neighborFinset (gM C j) ∩ X).card +
              ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) +
            2 * ((G.neighborFinset (gE C j) ∩ W').card + (G.neighborFinset (gM C j) ∩ W').card +
              (G.neighborFinset (gR C X j) ∩ W').card) +
            4 * R2.card + 8 * R3.card + (3 * r4S - r4O)) := sum_le_sum hper
      _ = _ := by
          have hsp : ∑ j ∈ R3, ((G.neighborFinset (gM C j) ∩ X).card +
                ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) =
              (∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ X).card) +
              (∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)) :=
            sum_add_distrib
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
            ← mul_sum, ← mul_sum, hsp, sum_const, sum_const, sum_const,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  exact ⟨heXS_split, hnonR2_lb, hM3_any, hmid_le_R3L, heXS_R3_bal⟩
omit [Fintype V] [DecidableEq V] in
private lemma z70
    (C : List V) (hC : SC G C)
    (hCmax : ∀ D : List V, SC G D → D.length ≤ C.length) (hC4 : 4 ≤ C.length)
    (r : SR V) (w1 : V) (hw : r.w ∉ C) (hw1 : w1 ∉ C) (hw1_ne : w1 ≠ r.w)
    (he1 : CE C r.x1 r.a) (he2 : CE C r.a r.b) (he3 : CE C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (u v : V) (he : CE C u v)
    (hu_a : u ≠ r.a) (hu_b : u ≠ r.b) (hv_a : v ≠ r.a) (hv_b : v ≠ r.b)
    (hcases : (G.Adj w1 r.a ∧ ((G.Adj r.b u ∧ G.Adj w1 v) ∨ (G.Adj r.b v ∧ G.Adj w1 u))) ∨
              (G.Adj w1 r.b ∧ ((G.Adj r.a u ∧ G.Adj w1 v) ∨ (G.Adj r.a v ∧ G.Adj w1 u)))) :
    False := by
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    z51 C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : CE D u v := hDedge u v hu_a hu_b hv_a hv_b he
  have hab : G.Adj r.a r.b := z45 hC he2
  have haC : r.a ∈ C := z46 he2
  have hbC : r.b ∈ C := z47 he2
  have ha_notD : r.a ∉ D := fun h => by
    rcases (hDmem r.a).mp h with hEq | ⟨_, hne, _⟩; exact hw (hEq ▸ haC); exact hne rfl
  have hb_notD : r.b ∉ D := fun h => by
    rcases (hDmem r.b).mp h with hEq | ⟨_, _, hne⟩; exact hw (hEq ▸ hbC); exact hne rfl
  have hw1_notD : w1 ∉ D := fun h => by
    rcases (hDmem w1).mp h with hEq | ⟨hInC, _, _⟩; exact hw1_ne hEq; exact hw1 hInC
  have hw1a_ne : w1 ≠ r.a := fun e => hw1 (e ▸ haC)
  have hw1b_ne : w1 ≠ r.b := fun e => hw1 (e ▸ hbC)
  have hkill : ∀ (P : List V) (hP : SP G P) (v1 v2 v3 : V),
      P.length = D.length → (∀ z, z ∈ P ↔ z ∈ D) →
      ([v1, v2, v3] : List V).Nodup → ([v1, v2, v3] : List V).IsChain G.Adj →
      v1 ∉ P → v2 ∉ P → v3 ∉ P →
      G.Adj (P.getLast hP.1) v1 → G.Adj v3 (P.head hP.1) → False := by
    intro P hP v1 v2 v3 hPlen hPmem h3nd h3ch hv1 hv2 hv3 hlast hhead
    let E := P ++ [v1, v2, v3]
    have hEnd : E.Nodup := List.nodup_append.mpr ⟨hP.2.1, h3nd, fun z hz y hy heq => by
      subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl; exact hv1 hz; exact hv2 hz; exact hv3 hz⟩
    have hEch : E.IsChain G.Adj := isChain_append_of_adj hP.2.2 h3ch hP.1 (by simp) (by simpa using hlast)
    have hEcyc : SC G E := ⟨by simp [E, hPlen, hDlen], hEnd, hEch, by simp [E], by
      rw [List.getLast_append_of_ne_nil _ (by simp), List.head_append_of_ne_nil hP.1]
      simpa using hhead⟩
    have := hCmax E hEcyc; simp [E, hPlen, hDlen] at this; omega
  rcases hcases with ⟨hw1a, ⟨hbu, hw1v⟩ | ⟨hbv, hw1u⟩⟩ | ⟨hw1b, ⟨hau, hw1v⟩ | ⟨hav, hw1u⟩⟩
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z48 D hD heD
    exact hkill P hP r.b r.a w1 hPlen hPmem (by simp [hab.ne.symm, hw1b_ne.symm, hw1a_ne.symm])
      (by simp [List.isChain_cons_cons, hab.symm, hw1a.symm])
      (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hbu.symm) (by rw [hPhead]; exact hw1v)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z49 D hD heD
    exact hkill P hP r.b r.a w1 hPlen hPmem (by simp [hab.ne.symm, hw1b_ne.symm, hw1a_ne.symm])
      (by simp [List.isChain_cons_cons, hab.symm, hw1a.symm])
      (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hbv.symm) (by rw [hPhead]; exact hw1u)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z48 D hD heD
    exact hkill P hP r.a r.b w1 hPlen hPmem (by simp [hab.ne, hw1a_ne.symm, hw1b_ne.symm])
      (by simp [List.isChain_cons_cons, hab, hw1b.symm])
      (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hau.symm) (by rw [hPhead]; exact hw1v)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := z49 D hD heD
    exact hkill P hP r.a r.b w1 hPlen hPmem (by simp [hab.ne, hw1a_ne.symm, hw1b_ne.symm])
      (by simp [List.isChain_cons_cons, hab, hw1b.symm])
      (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hav.symm) (by rw [hPhead]; exact hw1u)
private lemma z71 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C)
    (hCmax : ∀ D : List V, SC G D → D.length ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w w1 w2 : V) (hw : w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ w) (hw2_ne : w2 ≠ w) (hw12_ne : w1 ≠ w2)
    (hcard_t3 : C.length + 3 = Fintype.card V) (hC5 : 5 ≤ C.length)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G) (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cN C.length i.val]'(z18 (by have := i.isLt; omega)))
              (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cP C.length i.val]'(z17 (by have := i.isLt; omega)))
              (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cN C.length i.val]'(z18 (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cP C.length i.val]'(z17 (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))))
    (hW'_eq : (univ \ C.toFinset).erase w = {w1, w2})
    (c : ℕ)
    (hbal_R2 : ∀ i ∈ g2 C X,
      2 * (X.card - ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)) +
      2 * (2 - ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card)) +
      (∑ j ∈ gIS C X, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))) +
      (∑ j ∈ (gIS C X).erase i, ((gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
             (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤ 2 * c ∧
      (G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card ≤ 2 ∧
      Disjoint (G.neighborFinset (gE C i)) (G.neighborFinset (gR C X i)) ∧
      (∀ j ∈ (gIS C X).erase i,
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) ≤
          gL C X j + gL C X j % 2 ∧
        (2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) =
            gL C X j + gL C X j % 2 → gL C X j = 3 →
          (G.Adj (gE C i) (gE C j) ∨ G.Adj (gR C X i) (gE C j)) ∧
          (G.Adj (gE C i) (gR C X j) ∨ G.Adj (gR C X i) (gR C X j))))) :
    let IX_S := gIS C X
    let R2 := g2 C X
    let R3 := g3 C X
    let al := ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
    let H1 := R2.filter (fun i => G.Adj w1 (gE C i) ∨ G.Adj w1 (gR C X i))
    let H2 := R2.filter (fun i => G.Adj w2 (gE C i) ∨ G.Adj w2 (gR C X i))
    let ov := (H1 ∩ H2).card
    let m13 := (R3.filter (fun j => G.Adj w1 (gM C j))).card
    let m23 := (R3.filter (fun j => G.Adj w2 (gM C j))).card
    let Bstar := R2.filter (fun i => (G.Adj w1 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[i.val]'i.isLt)) ∧
      (G.Adj w1 (C[(nX C X i).val]'(nX C X i).isLt) ∨ G.Adj w2 (C[(nX C X i).val]'(nX C X i).isLt)))
    let eXW := (G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card
    let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card))
    let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card))
    R2.card ≤ Bstar.card + (2 * X.card - eXW) ∧
    (1 ≤ Bstar.card → 2 * Bstar.card * (4 + al + (R3.card + R3.card % 2)) + 2 * Bstar.card * Bstar.card ≤
      8 + 2 * Bstar.card * (2 * c + 2)) ∧
    (∀ i1 ∈ H1, ∀ i2 ∈ H1, i1 ≠ i2 →
      (G.neighborFinset (gE C i1) ∩ oA C X i2).card + (G.neighborFinset (gR C X i1) ∩ oA C X i2).card = 0) ∧
    (∀ i1 ∈ H2, ∀ i2 ∈ H2, i1 ≠ i2 →
      (G.neighborFinset (gE C i1) ∩ oA C X i2).card + (G.neighborFinset (gR C X i1) ∩ oA C X i2).card = 0) ∧
    (H1.card = 2 → 4 ≤ S_R2) ∧ (H2.card = 2 → 4 ≤ S_R2) ∧
    (H1.card = 2 → H2.card = 2 → ov < 2 → 8 ≤ S_R2) ∧
    (ov < H1.card → 2 + al + 2 * max m13 m23 + (if H1.card = 2 then 2 else 0) ≤ 2 * c) ∧
    (ov < H2.card → 2 + al + 2 * max m13 m23 + (if H2.card = 2 then 2 else 0) ≤ 2 * c) ∧
    (1 ≤ ov → al + 2 * max m13 m23 + (if H1.card = 2 ∨ H2.card = 2 then 2 else 0) ≤ 2 * c) ∧
    (H1.card + H2.card - ov) * (2 * max m13 m23) ≤ R3L := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  let IX := gIX C X
  let IX_S := gIS C X
  let R2 := g2 C X
  let R3 := g3 C X
  let al := ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
  let H1 := R2.filter (fun i => G.Adj w1 (gE C i) ∨ G.Adj w1 (gR C X i))
  let H2 := R2.filter (fun i => G.Adj w2 (gE C i) ∨ G.Adj w2 (gR C X i))
  let ov := (H1 ∩ H2).card
  let m13 := (R3.filter (fun j => G.Adj w1 (gM C j))).card
  let m23 := (R3.filter (fun j => G.Adj w2 (gM C j))).card
  let Bstar := R2.filter (fun i => (G.Adj w1 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[i.val]'i.isLt)) ∧
    (G.Adj w1 (C[(nX C X i).val]'(nX C X i).isLt) ∨ G.Adj w2 (C[(nX C X i).val]'(nX C X i).isLt)))
  obtain ⟨_, _, _, _, _, hends⟩ := z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change ∀ i ∈ IX_S, _ at hends
  have hw_all : ∀ x ∈ X, G.Adj w x := by
    have hsub : G.neighborFinset w ⊆ X := hNsub w (mem_insert_self w Y)
    have heq : G.neighborFinset w = X := eq_of_subset_of_card_le hsub
      (hX_eq_K.symm ▸ connectivity_le_neighbor_card w)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hprev_eq : ∀ i ∈ IX_S, gR C X i =
      C[cP C.length (nX C X i).val]'(z17 hc0) := by
    intro i hi
    have h2a := z33 hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [gR, nX]; congr 1
    have hp := z19 (c := C.length) (i := (i.val + gL C X i) % C.length)
      (by omega) (Nat.mod_lt _ hc0)
    unfold cN at hp
    have hadd : gL C X i + 1 = aL C X i := by unfold gL; omega
    have hmod : ((i.val + gL C X i) % C.length + 1) % C.length = (i.val + aL C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hp; exact hp.symm
  have hL_inj : ∀ T : Finset (Fin C.length), Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (T : Set (Fin C.length)) :=
    fun _ a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hR_inj : ∀ T : Finset (Fin C.length), T ⊆ IX_S →
      Set.InjOn (fun i : Fin C.length => C[(nX C X i).val]'(nX C X i).isLt) (T : Set (Fin C.length)) :=
    fun T hT a ha b hb h => z37 hXsub hX2 (mem_filter.mp (hT ha)).1 (mem_filter.mp (hT hb)).1
      (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hmBs_lb : R2.card ≤ Bstar.card + (2 * X.card - ((G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card)) := by
    let U1 := X \ (G.neighborFinset w1 ∩ X)
    let U2 := X \ (G.neighborFinset w2 ∩ X)
    have hU1 : U1.card = X.card - (G.neighborFinset w1 ∩ X).card := card_sdiff_of_subset inter_subset_right
    have hU2 : U2.card = X.card - (G.neighborFinset w2 ∩ X).card := card_sdiff_of_subset inter_subset_right
    have hsub : R2 \ Bstar ⊆ (R2.filter (fun i => C[i.val]'i.isLt ∈ U1 ∪ U2)) ∪
        (R2.filter (fun i => C[(nX C X i).val]'(nX C X i).isLt ∈ U1 ∩ U2)) := by
      intro i hi; have hiR2 := (mem_sdiff.mp hi).1
      have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2
      have hnxX : C[(nX C X i).val]'(nX C X i).isLt ∈ X := (z32 hXsub hX2 i).2.2.1
      by_cases h1 : G.Adj w1 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[i.val]'i.isLt)
      · have h2 : ¬ G.Adj w1 (C[(nX C X i).val]'(nX C X i).isLt) ∧
            ¬ G.Adj w2 (C[(nX C X i).val]'(nX C X i).isLt) := by
          constructor <;> intro ha <;> exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiR2, h1, by tauto⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hiR2, mem_inter.mpr
          ⟨mem_sdiff.mpr ⟨hnxX, by simp [G.mem_neighborFinset, h2.1]⟩,
           mem_sdiff.mpr ⟨hnxX, by simp [G.mem_neighborFinset, h2.2]⟩⟩⟩)
      · have hor : ¬ G.Adj w1 (C[i.val]'i.isLt) ∨ ¬ G.Adj w2 (C[i.val]'i.isLt) := by tauto
        exact mem_union_left _ (mem_filter.mpr ⟨hiR2, hor.elim
          (fun hn => mem_union_left _ (mem_sdiff.mpr ⟨hiX, by simp [G.mem_neighborFinset, hn]⟩))
          (fun hn => mem_union_right _ (mem_sdiff.mpr ⟨hiX, by simp [G.mem_neighborFinset, hn]⟩))⟩)
    have hL : (R2.filter (fun i => C[i.val]'i.isLt ∈ U1 ∪ U2)).card ≤ (U1 ∪ U2).card := by
      rw [← card_image_of_injOn (hL_inj _)]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hR : (R2.filter (fun i => C[(nX C X i).val]'(nX C X i).isLt ∈ U1 ∩ U2)).card ≤ (U1 ∩ U2).card := by
      rw [← card_image_of_injOn (hR_inj _ ((filter_subset _ _).trans (show R2 ⊆ IX_S from filter_subset _ _)))]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hun := card_union_add_card_inter U1 U2
    have hdiff := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (filter_subset _ _)] at hdiff
    have h1le : (G.neighborFinset w1 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    have h2le : (G.neighborFinset w2 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    have hB_le : Bstar.card ≤ R2.card := card_le_card (filter_subset _ _)
    change R2.card - Bstar.card ≤ _ at hdiff
    omega
  have hBs_grt : 1 ≤ Bstar.card →
      2 * Bstar.card * (4 + al + (R3.card + R3.card % 2)) + 2 * Bstar.card * Bstar.card ≤
      8 + 2 * Bstar.card * (2 * c + 2) := by
    intro _
    let D : Fin C.length → Fin C.length → Prop := fun i j => i ≠ j ∧ G.Adj (gE C i) (gR C X j)
    have hnoP3 : ∀ L : List (Fin C.length), L.Nodup → (∀ i ∈ L, i ∈ Bstar) → L.IsChain D → L.length ≤ 2 := by
      intro L hLnd hLB hLch
      by_contra! hgt
      match L, hgt with
      | i1 :: i2 :: i3 :: rest, _ =>
        have hnd123 : i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hLnd
          exact ⟨hLnd.1.1, hLnd.1.2.1, hLnd.2.1.1⟩
        have h12 : G.Adj (gE C i1) (gR C X i2) := (List.isChain_cons_cons.mp hLch).1.2
        have h23 : G.Adj (gE C i2) (gR C X i3) := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hLch).2).1.2
        have hi1B : i1 ∈ Bstar := hLB i1 (by simp)
        have hi2B : i2 ∈ Bstar := hLB i2 (by simp)
        have hi3B : i3 ∈ Bstar := hLB i3 (by simp)
        have hi1R2 := (mem_filter.mp hi1B).1; have hi2R2 := (mem_filter.mp hi2B).1; have hi3R2 := (mem_filter.mp hi3B).1
        have hi1X : C[i1.val]'i1.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi1R2).1).1).2
        have hi2X : C[i2.val]'i2.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi2R2).1).1).2
        have hi3X : C[i3.val]'i3.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi3R2).1).1).2
        have hkill_wa : ∀ (wa wb : V), wa ∉ C → wb ∉ C → wa ≠ w → wb ≠ w → wa ≠ wb →
            G.Adj wb (C[i1.val]'i1.isLt) → G.Adj wa (C[i2.val]'i2.isLt) →
            G.Adj wa (C[(nX C X i2).val]'(nX C X i2).isLt) → False := by
          intro wa wb hwa hwb hwa_ne hwb_ne hwab hwb1 hwa2 hwa2'
          let r2 : SR V := { x1 := C[i2.val]'i2.isLt, a := gE C i2, b := gR C X i2, x2 := C[(nX C X i2).val]'(nX C X i2).isLt, w := wa }
          let r3 : SR V := { x1 := C[i3.val]'i3.isLt, a := gE C i3, b := gR C X i3, x2 := C[(nX C X i3).val]'(nX C X i3).isLt, w := w }
          obtain ⟨he1_1, _, _⟩ := z59 C hC X hXsub hX2 hW1b i1 hi1X
          obtain ⟨he2_1, he2_3, he2_2⟩ := z59 C hC X hXsub hX2 hW1b i2 hi2X
          obtain ⟨he3_1, he3_3, he3_2⟩ := z59 C hC X hXsub hX2 hW1b i3 hi3X
          have hd23 := z60 C hC X hXsub hX2 i2 i3 hi2X hi3X (by rw [(mem_filter.mp hi2R2).2]) (by rw [(mem_filter.mp hi3R2).2]) hnd123.2.2
          have hd32 := z60 C hC X hXsub hX2 i3 i2 hi3X hi2X (by rw [(mem_filter.mp hi3R2).2]) (by rw [(mem_filter.mp hi2R2).2]) hnd123.2.2.symm
          have hd12 := z60 C hC X hXsub hX2 i1 i2 hi1X hi2X (by rw [(mem_filter.mp hi1R2).2]) (by rw [(mem_filter.mp hi2R2).2]) hnd123.1
          have hd13 := z60 C hC X hXsub hX2 i1 i3 hi1X hi3X (by rw [(mem_filter.mp hi1R2).2]) (by rw [(mem_filter.mp hi3R2).2]) hnd123.2.1
          have hr23_ne : r2 ≠ r3 := fun e => hwa_ne (congrArg SR.w e)
          exact hnoHam (z63 C hC [r2, r3] (by simp) wb hwb
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; exact hwab.symm; exact hwb_ne)
            (by simp; omega) (by simp; omega) (by simp [r2, r3, hwa_ne])
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; exact hwa; exact hw)
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨he2_1, he2_2 (mem_filter.mp hi2R2).2, he2_3, hwa2.symm, hwa2'⟩
              · exact ⟨he3_1, he3_2 (mem_filter.mp hi3R2).2, he3_3, (hw_all _ hi3X).symm, hw_all _ (z32 hXsub hX2 i3).2.2.1⟩)
            (fun a ha b hb hne => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact (hne rfl).elim
              · exact hd23
              · exact hd32
              · exact (hne rfl).elim)
            (by simp [hr23_ne]) (C[i1.val]'i1.isLt) (gE C i1) he1_1
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨hd12.2.2.2.2.1, hd12.2.2.2.2.2.1, hd12.1, hd12.2.1⟩
              · exact ⟨hd13.2.2.2.2.1, hd13.2.2.2.2.2.1, hd13.1, hd13.2.1⟩)
            hwb1.symm (by simp [List.isChain_cons_cons, r2, r3, h23]) (by simpa [r2] using h12))
        rcases (mem_filter.mp hi2B).2.2 with h1' | h2'
        · exact hkill_wa w1 w2 hw1 hw2 hw1_ne hw2_ne hw12_ne (mem_filter.mp hi1B).2.1.2 (mem_filter.mp hi2B).2.1.1 h1'
        · exact hkill_wa w2 w1 hw2 hw1 hw2_ne hw1_ne hw12_ne.symm (mem_filter.mp hi1B).2.1.1 (mem_filter.mp hi2B).2.1.2 h2'
    obtain ⟨f, hf⟩ := gallai_roy_coloring
      Bstar D (fun _ _ h => h.1 rfl) 2 (by omega) hnoP3
    have hturan := turan_nonedge_count
      Bstar D 2 f hf
    let NonEdges := (Bstar ×ˢ Bstar).filter (fun p => p.1 ≠ p.2 ∧ ¬ D p.1 p.2 ∧ ¬ D p.2 p.1)
    change Bstar.card * Bstar.card ≤ 2 * NonEdges.card + 2 * Bstar.card at hturan
    have hNE_le_loss : 2 * NonEdges.card ≤ ∑ i ∈ Bstar, ∑ j ∈ Bstar.erase i, (2 - 2 *
        ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
      have hne_sum : NonEdges.card = ∑ i ∈ Bstar, (Bstar.erase i |>.filter (fun j => ¬ D i j ∧ ¬ D j i)).card := by
        dsimp only [NonEdges]
        rw [card_filter, sum_product]
        refine sum_congr rfl fun i _ => ?_
        conv_rhs => rw [card_filter, ← filter_ne' Bstar i, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [hne_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hiR2 := (mem_filter.mp hi).1; have hiS := (mem_filter.mp hiR2).1
      calc 2 * (Bstar.erase i |>.filter (fun j => ¬ D i j ∧ ¬ D j i)).card
          = ∑ _j ∈ (Bstar.erase i).filter (fun j => ¬ D i j ∧ ¬ D j i), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ j ∈ (Bstar.erase i).filter (fun j => ¬ D i j ∧ ¬ D j i), (2 - 2 *
              ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) :=
            sum_congr rfl fun j hj => by
              have hjE := (mem_filter.mp hj).1; have hne := (mem_erase.mp hjE).1
              have hjR2 := (mem_filter.mp (mem_erase.mp hjE).2).1; have hjS := (mem_filter.mp hjR2).1
              have h1 : ¬ G.Adj (gE C i) (gR C X j) := fun h => (mem_filter.mp hj).2.1 ⟨hne.symm, h⟩
              have h2 : ¬ G.Adj (gR C X i) (gE C j) := fun h => (mem_filter.mp hj).2.2 ⟨hne, h.symm⟩
              have hLL : ¬ G.Adj (gE C i) (gE C j) := hW2a i j hne.symm (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2
              have hRR : ¬ G.Adj (gR C X i) (gR C X j) := by
                rw [hprev_eq i hiS, hprev_eq j hjS]
                exact hW2b (nX C X i) (nX C X j) (fun e => hne.symm (z37 hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
                  (z32 hXsub hX2 i).2.2.1 (z32 hXsub hX2 j).2.2.1
              have ho := (z61 C hC X hXsub hX2 j (mem_filter.mp hjR2).2).1
              have hA : G.neighborFinset (gE C i) ∩ oA C X j = ∅ := by
                rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
                rintro ⟨h, rfl | rfl⟩; exact hLL h; exact h1 h
              have hB : G.neighborFinset (gR C X i) ∩ oA C X j = ∅ := by
                rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
                rintro ⟨h, rfl | rfl⟩; exact h2 h; exact hRR h
              rw [hA, hB]; simp
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have heWS2_Bs : ∑ i ∈ Bstar, ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card) ≤ 2 := by
      have hL0 : ∀ i ∈ Bstar, (G.neighborFinset (gE C i) ∩ {w1, w2}).card = 0 := by
        intro i hi
        have hiS := (mem_filter.mp (mem_filter.mp hi).1).1
        have hca := (hends i hiS).2.2.2.1
        have h1 : ¬ G.Adj (gE C i) w1 := fun h => htri {w1, C[i.val]'i.isLt, gE C i}
          (by have hw1c := (mem_filter.mp hi).2.1.1
              simp [isNClique_iff, isClique_iff, Set.Pairwise, hw1c, hca, h,
                hw1c.symm, hca.symm, h.symm, hw1c.ne, hca.ne, h.ne, hw1c.ne.symm, hca.ne.symm, h.ne.symm])
        have h2 : ¬ G.Adj (gE C i) w2 := fun h => htri {w2, C[i.val]'i.isLt, gE C i}
          (by have hw2c := (mem_filter.mp hi).2.1.2
              simp [isNClique_iff, isClique_iff, Set.Pairwise, hw2c, hca, h,
                hw2c.symm, hca.symm, h.symm, hw2c.ne, hca.ne, h.ne, hw2c.ne.symm, hca.ne.symm, h.ne.symm])
        rw [card_eq_zero]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl | rfl⟩; exact h1 h; exact h2 h
      have hR_split : ∑ i ∈ Bstar, (G.neighborFinset (gR C X i) ∩ {w1, w2}).card =
          (Bstar.filter (fun i => G.Adj w1 (gR C X i))).card + (Bstar.filter (fun i => G.Adj w2 (gR C X i))).card := by
        rw [card_filter, card_filter, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [show G.neighborFinset (gR C X i) ∩ {w1, w2} = ({w1, w2} : Finset V).filter (fun z => G.Adj z (gR C X i)) by
          ext z; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]]
        rw [card_filter, sum_pair hw12_ne]
      have hR1 : ∀ (wu : V), wu ∉ C → wu ≠ w → (Bstar.filter (fun i => G.Adj wu (gR C X i))).card ≤ 1 := by
        intro wu hwu hwu_ne
        refine card_le_one.mpr fun a ha b hb => ?_
        by_contra hne
        have haS := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
        have hbS := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
        have h1 := (mem_filter.mp ha).2; rw [hprev_eq a haS] at h1
        have h2 := (mem_filter.mp hb).2; rw [hprev_eq b hbS] at h2
        exact (hW2' wu hwu hwu_ne).2 (nX C X a) (nX C X b)
          (fun e => hne (z37 hXsub hX2 (mem_filter.mp haS).1 (mem_filter.mp hbS).1 e))
          (z32 hXsub hX2 a).2.2.1 (z32 hXsub hX2 b).2.2.1 ⟨h1, h2⟩
      rw [sum_congr rfl fun i hi => by rw [hL0 i hi, zero_add], hR_split]
      have := hR1 w1 hw1 hw1_ne; have := hR1 w2 hw2 hw2_ne; omega
    have hper_Bs : ∀ i ∈ Bstar,
        4 + al + (R3.card + R3.card % 2) +
        (∑ j ∈ Bstar.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤
        2 * ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card) + 2 * c := by
      intro i hi
      have hiR2 := (mem_filter.mp hi).1; have hiS := (mem_filter.mp hiR2).1
      have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
      have hb := hbal_R2 i hiR2
      have hr3_cnt := z44 htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i hiX (mem_filter.mp hiR2).2
        (hw_all _ hiX) (hw_all _ (z32 hXsub hX2 i).2.2.1) hb.2.2.2 hb.2.2.1
      change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)) +
        ∑ j ∈ R3, ((gL C X j + gL C X j % 2) - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card)) at hr3_cnt
      have hdisj_BR : Disjoint (Bstar.erase i) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (mem_filter.mp (mem_filter.mp (mem_erase.mp h1).2).1).2
        have b := (mem_filter.mp h2).2; omega
      have hsub_B : Bstar.erase i ⊆ IX_S.erase i := erase_subset_erase i ((filter_subset _ _).trans (filter_subset _ _))
      have hsub_R : R3 ⊆ IX_S.erase i := fun j hj => mem_erase.mpr ⟨fun e => by
        subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
      have hsum_split : (∑ j ∈ Bstar.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
          (∑ j ∈ R3, ((gL C X j + gL C X j % 2) - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤
          ∑ j ∈ IX_S.erase i, ((gL C X j + gL C X j % 2) - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
        have hBeq : ∑ j ∈ Bstar.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
              (G.neighborFinset (gR C X i) ∩ oA C X j).card)) =
            ∑ j ∈ Bstar.erase i, ((gL C X j + gL C X j % 2) - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
              (G.neighborFinset (gR C X i) ∩ oA C X j).card)) :=
          sum_congr rfl fun j hj => by rw [(mem_filter.mp (mem_filter.mp (mem_erase.mp hj).2).1).2]
        rw [hBeq, ← sum_union hdisj_BR]; exact sum_le_sum_of_subset (union_subset hsub_B hsub_R)
      have heven_r3L : Even (∑ j ∈ R3, ((gL C X j + gL C X j % 2) - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) :=
        even_sum _ fun j hj => by
          have hj3 := (mem_filter.mp hj).2
          rw [hj3]; refine ⟨2 - ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card), ?_⟩; omega
      obtain ⟨mr, hmr⟩ := heven_r3L
      have := hb.1; have := hb.2.1; dsimp only [al, IX_S] at this hsum_split ⊢; omega
    have hsum_Bs := sum_le_sum hper_Bs
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hsum_Bs
    nlinarith only [hsum_Bs, heWS2_Bs, hNE_le_loss, hturan]
  have hH_pair : ∀ (wu : V), wu ∉ C → wu ≠ w →
      ∀ i1 ∈ R2, ∀ i2 ∈ R2, i1 ≠ i2 →
      (G.Adj wu (gE C i1) ∨ G.Adj wu (gR C X i1)) →
      (G.Adj wu (gE C i2) ∨ G.Adj wu (gR C X i2)) →
      (G.neighborFinset (gE C i1) ∩ oA C X i2).card + (G.neighborFinset (gR C X i1) ∩ oA C X i2).card = 0 := by
    intro wu hwu hwu_ne i1 hi1 i2 hi2 hne h1 h2
    have hi1S := (mem_filter.mp hi1).1; have hi2S := (mem_filter.mp hi2).1
    have hi1X : C[i1.val]'i1.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi1S).1).2
    have hi2X : C[i2.val]'i2.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi2S).1).2
    have hLL : ¬ G.Adj (gE C i1) (gE C i2) := hW2a i1 i2 hne hi1X hi2X
    have hRR : ¬ G.Adj (gR C X i1) (gR C X i2) := by
      rw [hprev_eq i1 hi1S, hprev_eq i2 hi2S]
      exact hW2b (nX C X i1) (nX C X i2) (fun e => hne (z37 hXsub hX2 (mem_filter.mp hi1S).1 (mem_filter.mp hi2S).1 e))
        (z32 hXsub hX2 i1).2.2.1 (z32 hXsub hX2 i2).2.2.1
    have hnot_bothL : ¬ (G.Adj wu (gE C i1) ∧ G.Adj wu (gE C i2)) := (hW2' wu hwu hwu_ne).1 i1 i2 hne hi1X hi2X
    have hnot_bothR : ¬ (G.Adj wu (gR C X i1) ∧ G.Adj wu (gR C X i2)) := by
      rw [hprev_eq i1 hi1S, hprev_eq i2 hi2S]
      exact (hW2' wu hwu hwu_ne).2 (nX C X i1) (nX C X i2)
        (fun e => hne (z37 hXsub hX2 (mem_filter.mp hi1S).1 (mem_filter.mp hi2S).1 e))
        (z32 hXsub hX2 i1).2.2.1 (z32 hXsub hX2 i2).2.2.1
    obtain ⟨he1_1, he1_3, he1_2⟩ := z59 C hC X hXsub hX2 hW1b i1 hi1X
    obtain ⟨_, _, he2_2⟩ := z59 C hC X hXsub hX2 hW1b i2 hi2X
    have hd := z60 C hC X hXsub hX2 i2 i1 hi2X hi1X (by rw [(mem_filter.mp hi2).2]) (by rw [(mem_filter.mp hi1).2]) hne.symm
    let r1 : SR V := { x1 := C[i1.val]'i1.isLt, a := gE C i1, b := gR C X i1, x2 := C[(nX C X i1).val]'(nX C X i1).isLt, w := w }
    have hno_cross : ¬ G.Adj (gE C i1) (gR C X i2) ∧ ¬ G.Adj (gR C X i1) (gE C i2) := by
      rcases h1 with h1L | h1R <;> rcases h2 with h2L | h2R
      · exact (hnot_bothL ⟨h1L, h2L⟩).elim
      · refine ⟨fun h => htri {wu, gE C i1, gR C X i2} (by simp [isNClique_iff, isClique_iff,
            Set.Pairwise, h1L, h2R, h, h1L.symm, h2R.symm, h.symm, h1L.ne, h2R.ne, h.ne, h1L.ne.symm, h2R.ne.symm, h.ne.symm]),
          fun h => z70 C hC hCmax (by omega) r1 wu hw hwu hwu_ne he1_1 (he1_2 (mem_filter.mp hi1).2) he1_3
            (hw_all _ hi1X).symm (hw_all _ (z32 hXsub hX2 i1).2.2.1)
            (gE C i2) (gR C X i2) (he2_2 (mem_filter.mp hi2).2) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
            (Or.inl ⟨h1L, Or.inl ⟨h, h2R⟩⟩)⟩
      · refine ⟨fun h => z70 C hC hCmax (by omega) r1 wu hw hwu hwu_ne he1_1 (he1_2 (mem_filter.mp hi1).2) he1_3
            (hw_all _ hi1X).symm (hw_all _ (z32 hXsub hX2 i1).2.2.1)
            (gE C i2) (gR C X i2) (he2_2 (mem_filter.mp hi2).2) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
            (Or.inr ⟨h1R, Or.inr ⟨h, h2L⟩⟩),
          fun h => htri {wu, gR C X i1, gE C i2} (by simp [isNClique_iff, isClique_iff,
            Set.Pairwise, h1R, h2L, h, h1R.symm, h2L.symm, h.symm, h1R.ne, h2L.ne, h.ne, h1R.ne.symm, h2L.ne.symm, h.ne.symm])⟩
      · exact (hnot_bothR ⟨h1R, h2R⟩).elim
    have ho := (z61 C hC X hXsub hX2 i2 (mem_filter.mp hi2).2).1
    have hA : G.neighborFinset (gE C i1) ∩ oA C X i2 = ∅ := by
      rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hLL h; exact hno_cross.1 h
    have hB : G.neighborFinset (gR C X i1) ∩ oA C X i2 = ∅ := by
      rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hno_cross.2 h; exact hRR h
    rw [hA, hB]; simp
  have hH1_zero : ∀ i1 ∈ H1, ∀ i2 ∈ H1, i1 ≠ i2 →
      (G.neighborFinset (gE C i1) ∩ oA C X i2).card + (G.neighborFinset (gR C X i1) ∩ oA C X i2).card = 0 :=
    fun i1 h1 i2 h2 hne => hH_pair w1 hw1 hw1_ne i1 (mem_filter.mp h1).1 i2 (mem_filter.mp h2).1 hne (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hH2_zero : ∀ i1 ∈ H2, ∀ i2 ∈ H2, i1 ≠ i2 →
      (G.neighborFinset (gE C i1) ∩ oA C X i2).card + (G.neighborFinset (gR C X i1) ∩ oA C X i2).card = 0 :=
    fun i1 h1 i2 h2 hne => hH_pair w2 hw2 hw2_ne i1 (mem_filter.mp h1).1 i2 (mem_filter.mp h2).1 hne (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hpair_S_R2 : ∀ P : Finset (Fin C.length × Fin C.length),
      (∀ p ∈ P, p.1 ∈ R2 ∧ p.2 ∈ R2 ∧ p.1 ≠ p.2 ∧
        (G.neighborFinset (gE C p.1) ∩ oA C X p.2).card + (G.neighborFinset (gR C X p.1) ∩ oA C X p.2).card = 0) →
      2 * P.card ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
    intro P hP
    let All := R2.biUnion (fun i => (R2.erase i).image (fun j => (i, j)))
    have hP_sub : P ⊆ All := fun p hp => mem_biUnion.mpr ⟨p.1, (hP p hp).1,
      mem_image.mpr ⟨p.2, mem_erase.mpr ⟨(hP p hp).2.2.1.symm, (hP p hp).2.1⟩, rfl⟩⟩
    have hdisj : (R2 : Set (Fin C.length)).PairwiseDisjoint (fun i => (R2.erase i).image (fun j => (i, j))) :=
      fun a _ b _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    have hAll_sum : ∑ p ∈ All, (2 - 2 * ((G.neighborFinset (gE C p.1) ∩ oA C X p.2).card +
        (G.neighborFinset (gR C X p.1) ∩ oA C X p.2).card)) =
        ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
      rw [sum_biUnion hdisj]
      refine sum_congr rfl fun i _ => sum_image (fun a _ b _ h => congrArg Prod.snd h)
    calc 2 * P.card = ∑ _p ∈ P, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ p ∈ P, (2 - 2 * ((G.neighborFinset (gE C p.1) ∩ oA C X p.2).card +
            (G.neighborFinset (gR C X p.1) ∩ oA C X p.2).card)) :=
          sum_congr rfl fun p hp => by rw [(hP p hp).2.2.2]
      _ ≤ ∑ p ∈ All, _ := sum_le_sum_of_subset hP_sub
      _ = _ := hAll_sum
  have hS_H1 : H1.card = 2 → 4 ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 *
      ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
    intro h2; obtain ⟨a, b, hab, hH1_eq⟩ := card_eq_two.mp h2
    have ha : a ∈ H1 := hH1_eq.symm ▸ by simp
    have hb : b ∈ H1 := hH1_eq.symm ▸ by simp
    have hP := hpair_S_R2 {(a, b), (b, a)} fun p hp => by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
      · exact ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1, hab, hH1_zero a ha b hb hab⟩
      · exact ⟨(mem_filter.mp hb).1, (mem_filter.mp ha).1, hab.symm, hH1_zero b hb a ha hab.symm⟩
    rw [card_pair (by intro e; exact hab (congrArg Prod.fst e))] at hP; exact hP
  have hS_H2 : H2.card = 2 → 4 ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 *
      ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
    intro h2; obtain ⟨a, b, hab, hH2_eq⟩ := card_eq_two.mp h2
    have ha : a ∈ H2 := hH2_eq.symm ▸ by simp
    have hb : b ∈ H2 := hH2_eq.symm ▸ by simp
    have hP := hpair_S_R2 {(a, b), (b, a)} fun p hp => by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
      · exact ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1, hab, hH2_zero a ha b hb hab⟩
      · exact ⟨(mem_filter.mp hb).1, (mem_filter.mp ha).1, hab.symm, hH2_zero b hb a ha hab.symm⟩
    rw [card_pair (by intro e; exact hab (congrArg Prod.fst e))] at hP; exact hP
  have hS_H12 : H1.card = 2 → H2.card = 2 → ov < 2 → 8 ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 *
      ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
    intro h1 h2 hov
    obtain ⟨a, b, hab, hH1_eq⟩ := card_eq_two.mp h1
    obtain ⟨u, v, huv, hH2_eq⟩ := card_eq_two.mp h2
    have ha : a ∈ H1 := hH1_eq.symm ▸ by simp
    have hb : b ∈ H1 := hH1_eq.symm ▸ by simp
    have hu : u ∈ H2 := hH2_eq.symm ▸ by simp
    have hv : v ∈ H2 := hH2_eq.symm ▸ by simp
    have hdisjP : Disjoint ({(a, b), (b, a)} : Finset (Fin C.length × Fin C.length)) {(u, v), (v, u)} := by
      rw [Finset.disjoint_left]; intro p hp1 hp2
      have hset_eq : H1 = H2 := by
        simp only [mem_insert, mem_singleton] at hp1 hp2
        rcases hp1 with rfl | rfl <;> rcases hp2 with heq | heq <;>
          (have h1' := congrArg Prod.fst heq; have h2' := congrArg Prod.snd heq; subst h1'; subst h2';
           rw [hH1_eq, hH2_eq]; try (ext z; simp [or_comm]))
      have hov2 : ov = 2 := by dsimp only [ov]; rw [hset_eq, inter_self, h2]
      omega
    have hP := hpair_S_R2 ({(a, b), (b, a)} ∪ {(u, v), (v, u)}) fun p hp => by
      rcases mem_union.mp hp with hp1 | hp2
      · simp only [mem_insert, mem_singleton] at hp1; rcases hp1 with rfl | rfl
        · exact ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1, hab, hH1_zero a ha b hb hab⟩
        · exact ⟨(mem_filter.mp hb).1, (mem_filter.mp ha).1, hab.symm, hH1_zero b hb a ha hab.symm⟩
      · simp only [mem_insert, mem_singleton] at hp2; rcases hp2 with rfl | rfl
        · exact ⟨(mem_filter.mp hu).1, (mem_filter.mp hv).1, huv, hH2_zero u hu v hv huv⟩
        · exact ⟨(mem_filter.mp hv).1, (mem_filter.mp hu).1, huv.symm, hH2_zero v hv u hu huv.symm⟩
    rw [card_union_of_disjoint hdisjP, card_pair (by intro e; exact hab (congrArg Prod.fst e)),
      card_pair (by intro e; exact huv (congrArg Prod.fst e))] at hP; exact hP
  have hH_r3_loss : ∀ i ∈ H1 ∪ H2, ∀ j ∈ R3,
      (G.Adj w1 (gM C j) ∨ G.Adj w2 (gM C j)) →
      2 ≤ 4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) := by
    intro i hi j hj hmj
    have hiR2 : i ∈ R2 := by rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp h).1
    have hiS := (mem_filter.mp hiR2).1; have hjS := (mem_filter.mp hj).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    have hij : i ≠ j := fun e => by subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hj).2; omega
    have hbal := (hbal_R2 i hiR2).2.2.2 j (mem_erase.mpr ⟨hij.symm, hjS⟩)
    have hne4 : 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) ≠ 4 := by
      intro heq
      obtain ⟨hL_hit, hR_hit⟩ := hbal.2 (by rw [(mem_filter.mp hj).2]; exact heq) (mem_filter.mp hj).2
      have hLL : ¬ G.Adj (gE C i) (gE C j) := hW2a i j hij hiX hjX
      have hRR : ¬ G.Adj (gR C X i) (gR C X j) := by
        rw [hprev_eq i hiS, hprev_eq j hjS]
        exact hW2b (nX C X i) (nX C X j) (fun e => hij (z37 hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
          (z32 hXsub hX2 i).2.2.1 (z32 hXsub hX2 j).2.2.1
      have hba : G.Adj (gR C X i) (gE C j) := hL_hit.resolve_left hLL
      have hab : G.Adj (gE C i) (gR C X j) := hR_hit.resolve_right hRR
      obtain ⟨he1, he3, he2_imp⟩ := z59 C hC X hXsub hX2 hW1b i hiX
      have he2 := he2_imp (mem_filter.mp hiR2).2
      obtain ⟨ho_j, _, _, _, hej1, hej2, _, _⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hj).2
      have hd_arc := z36 hC.2.1 hXsub hX2 hiX hjX hij
      have hdisj_i : ∀ z ∈ oA C X j, z ≠ gE C i ∧ z ≠ gR C X i := fun z hz =>
        ⟨fun e => Finset.disjoint_left.mp hd_arc (hends i hiS).1 (e ▸ hz),
         fun e => Finset.disjoint_left.mp hd_arc (hends i hiS).2.1 (e ▸ hz)⟩
      have ha_d := hdisj_i (gE C j) (ho_j ▸ by simp)
      have hm_d := hdisj_i (gM C j) (ho_j ▸ by simp)
      have hb_d := hdisj_i (gR C X j) (ho_j ▸ by simp)
      let ri : SR V := { x1 := C[i.val]'i.isLt, a := gE C i, b := gR C X i, x2 := C[(nX C X i).val]'(nX C X i).isLt, w := w }
      have hsame : ∀ (wu : V), wu ∉ C → wu ≠ w → (G.Adj wu (gE C i) ∨ G.Adj wu (gR C X i)) → G.Adj wu (gM C j) → False := by
        intro wu hwu hwu_ne hwi hwm
        rcases hwi with hwa | hwb
        · exact z70 C hC hCmax (by omega) ri wu hw hwu hwu_ne he1 he2 he3
            (hw_all _ hiX).symm (hw_all _ (z32 hXsub hX2 i).2.2.1)
            (gE C j) (gM C j) hej1 ha_d.1 ha_d.2 hm_d.1 hm_d.2 (Or.inl ⟨hwa, Or.inl ⟨hba, hwm⟩⟩)
        · exact z70 C hC hCmax (by omega) ri wu hw hwu hwu_ne he1 he2 he3
            (hw_all _ hiX).symm (hw_all _ (z32 hXsub hX2 i).2.2.1)
            (gM C j) (gR C X j) hej2 hm_d.1 hm_d.2 hb_d.1 hb_d.2 (Or.inr ⟨hwb, Or.inr ⟨hab, hwm⟩⟩)
      have hdiff : ∀ (wa wb : V), wa ∉ C → wb ∉ C → wa ≠ w → wb ≠ w → wa ≠ wb →
          (G.Adj wa (gE C i) ∨ G.Adj wa (gR C X i)) → G.Adj wb (gM C j) → False := by
        intro wa wb hwa hwb hwa_ne hwb_ne hwab hwi hwm
        rcases hwi with hwa' | hwb'
        · exact hnoHam (z55 C hC ri wa wb hcard_t3 (by omega) hw hwa hwb
            hwa_ne hwb_ne hwab he1 he2 he3 (hw_all _ hiX).symm (hw_all _ (z32 hXsub hX2 i).2.2.1)
            (gE C j) (gM C j) hej1 ha_d.1 ha_d.2 hm_d.1 hm_d.2 (Or.inl ⟨hwa', Or.inr ⟨hwm, Or.inr hba⟩⟩))
        · exact hnoHam (z55 C hC ri wa wb hcard_t3 (by omega) hw hwa hwb
            hwa_ne hwb_ne hwab he1 he2 he3 (hw_all _ hiX).symm (hw_all _ (z32 hXsub hX2 i).2.2.1)
            (gM C j) (gR C X j) hej2 hm_d.1 hm_d.2 hb_d.1 hb_d.2 (Or.inr ⟨hwb', Or.inl ⟨hwm, Or.inr hab⟩⟩))
      rcases mem_union.mp hi with hi1 | hi2 <;> rcases hmj with hm1 | hm2
      · exact hsame w1 hw1 hw1_ne (mem_filter.mp hi1).2 hm1
      · exact hdiff w1 w2 hw1 hw2 hw1_ne hw2_ne hw12_ne (mem_filter.mp hi1).2 hm2
      · exact hdiff w2 w1 hw2 hw1 hw2_ne hw1_ne hw12_ne.symm (mem_filter.mp hi2).2 hm1
      · exact hsame w2 hw2 hw2_ne (mem_filter.mp hi2).2 hm2
    have hle := hbal.1; rw [(mem_filter.mp hj).2] at hle; omega
  let R3_M := R3.filter (fun j => G.Adj w1 (gM C j) ∨ G.Adj w2 (gM C j))
  have hmax_le_M : max m13 m23 ≤ R3_M.card := max_le
    (card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inl (mem_filter.mp hj).2⟩)
    (card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inr (mem_filter.mp hj).2⟩)
  have hR3L_per_H : ∀ i ∈ H1 ∪ H2,
      2 * max m13 m23 ≤ ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
    intro i hi
    calc 2 * max m13 m23 ≤ 2 * R3_M.card := Nat.mul_le_mul_left 2 hmax_le_M
      _ = ∑ _j ∈ R3_M, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R3_M, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card)) :=
          sum_le_sum fun j hj => hH_r3_loss i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hR3L_H : (H1.card + H2.card - ov) * (2 * max m13 m23) ≤
      ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
    have hu_card : (H1 ∪ H2).card = H1.card + H2.card - ov := by
      have := card_union_add_card_inter H1 H2; dsimp only [ov]; omega
    calc (H1.card + H2.card - ov) * (2 * max m13 m23)
        = ∑ _i ∈ H1 ∪ H2, (2 * max m13 m23) := by rw [sum_const, smul_eq_mul, hu_card]
      _ ≤ ∑ i ∈ H1 ∪ H2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := sum_le_sum hR3L_per_H
      _ ≤ _ := sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
  have hdw_eq : ∀ i ∈ R2,
      (G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card =
        (if i ∈ H1 then 1 else 0) + (if i ∈ H2 then 1 else 0) := by
    intro i hi
    have hnot_both : ∀ wu : V, ¬ (G.Adj wu (gE C i) ∧ G.Adj wu (gR C X i)) := by
      rintro wu ⟨h1, h2⟩
      have hab := (z61 C hC X hXsub hX2 i (mem_filter.mp hi).2).2
      exact htri {wu, gE C i, gR C X i} (by simp [isNClique_iff, isClique_iff,
        Set.Pairwise, h1, h2, hab, h1.symm, h2.symm, hab.symm, h1.ne, h2.ne, hab.ne, h1.ne.symm, h2.ne.symm, hab.ne.symm])
    have h1 : ∀ z : V, (G.neighborFinset z ∩ {w1, w2}).card = (if G.Adj w1 z then 1 else 0) + (if G.Adj w2 z then 1 else 0) := by
      intro z
      rw [show G.neighborFinset z ∩ {w1, w2} = ({w1, w2} : Finset V).filter (fun u => G.Adj u z) by
        ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm], card_filter, sum_pair hw12_ne]
    rw [h1, h1]
    have hm1 : (if i ∈ H1 then 1 else 0) = (if G.Adj w1 (gE C i) then 1 else 0) + (if G.Adj w1 (gR C X i) then 1 else 0) := by
      by_cases ha : G.Adj w1 (gE C i)
      · have hb : ¬ G.Adj w1 (gR C X i) := fun h => hnot_both w1 ⟨ha, h⟩
        simp [H1, hi, ha, hb]
      · by_cases hb : G.Adj w1 (gR C X i) <;> simp [H1, hi, ha, hb]
    have hm2 : (if i ∈ H2 then 1 else 0) = (if G.Adj w2 (gE C i) then 1 else 0) + (if G.Adj w2 (gR C X i) then 1 else 0) := by
      by_cases ha : G.Adj w2 (gE C i)
      · have hb : ¬ G.Adj w2 (gR C X i) := fun h => hnot_both w2 ⟨ha, h⟩
        simp [H2, hi, ha, hb]
      · by_cases hb : G.Adj w2 (gR C X i) <;> simp [H2, hi, ha, hb]
    omega
  have hH_eval : ∀ i ∈ H1 ∪ H2,
      2 * (2 - ((if i ∈ H1 then 1 else 0) + (if i ∈ H2 then 1 else 0))) + al + 2 * max m13 m23 +
      (if (i ∈ H1 ∧ H1.card = 2) ∨ (i ∈ H2 ∧ H2.card = 2) then 2 else 0) ≤ 2 * c := by
    intro i hi
    have hiR2 : i ∈ R2 := by rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp h).1
    have hb := (hbal_R2 i hiR2).1
    rw [hdw_eq i hiR2] at hb
    have hsub_R3 : R3 ⊆ IX_S.erase i := fun j hj => mem_erase.mpr ⟨fun e => by
      subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
    have hR3_term : 2 * max m13 m23 ≤ ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
      have heq : ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card)) =
          ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
            2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [← heq]; exact hR3L_per_H i hi
    by_cases h2 : (i ∈ H1 ∧ H1.card = 2) ∨ (i ∈ H2 ∧ H2.card = 2)
    · rw [if_pos h2]
      have hex_j : ∃ j ∈ R2.erase i,
          (G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card = 0 := by
        rcases h2 with ⟨hi1, hc2⟩ | ⟨hi2, hc2⟩
        · obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (H1.erase i).card by rw [card_erase_of_mem hi1, hc2]; omega)
          exact ⟨j, mem_erase.mpr ⟨(mem_erase.mp hj).1, (mem_filter.mp (mem_erase.mp hj).2).1⟩,
            hH1_zero i hi1 j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm⟩
        · obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (H2.erase i).card by rw [card_erase_of_mem hi2, hc2]; omega)
          exact ⟨j, mem_erase.mpr ⟨(mem_erase.mp hj).1, (mem_filter.mp (mem_erase.mp hj).2).1⟩,
            hH2_zero i hi2 j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm⟩
      obtain ⟨j0, hj0, hj0_z⟩ := hex_j
      have hj0_notR3 : j0 ∉ R3 := fun h => by
        have := (mem_filter.mp (mem_erase.mp hj0).2).2; have := (mem_filter.mp h).2; omega
      have hsub_ins : insert j0 R3 ⊆ IX_S.erase i := insert_subset
        (mem_erase.mpr ⟨(mem_erase.mp hj0).1, (mem_filter.mp (mem_erase.mp hj0).2).1⟩) hsub_R3
      have hsum_ins := sum_le_sum_of_subset (f := fun j => (gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) hsub_ins
      rw [sum_insert hj0_notR3, (mem_filter.mp (mem_erase.mp hj0).2).2, hj0_z] at hsum_ins
      dsimp only [al, IX_S] at hb hsum_ins ⊢; omega
    · rw [if_neg h2]
      have hsum := sum_le_sum_of_subset (f := fun j => (gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) hsub_R3
      dsimp only [al, IX_S] at hb hsum ⊢; omega
  have hH1_only : ov < H1.card → 2 + al + 2 * max m13 m23 + (if H1.card = 2 then 2 else 0) ≤ 2 * c := by
    intro hlt
    have hpos : 0 < (H1 \ H2).card := by
      have : (H1 \ H2).card + ov = H1.card := by dsimp only [ov]; rw [card_sdiff_add_card_inter]
      omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    have hi1 := (mem_sdiff.mp hi).1; have hi2 := (mem_sdiff.mp hi).2
    have h := hH_eval i (mem_union_left _ hi1)
    simp only [hi1, hi2, ite_true, ite_false, true_and, false_and, or_false] at h; omega
  have hH2_only : ov < H2.card → 2 + al + 2 * max m13 m23 + (if H2.card = 2 then 2 else 0) ≤ 2 * c := by
    intro hlt
    have hpos : 0 < (H2 \ H1).card := by
      have : (H2 \ H1).card + ov = H2.card := by dsimp only [ov]; rw [inter_comm, card_sdiff_add_card_inter]
      omega
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    have hi2 := (mem_sdiff.mp hi).1; have hi1 := (mem_sdiff.mp hi).2
    have h := hH_eval i (mem_union_right _ hi2)
    simp only [hi1, hi2, ite_true, ite_false, true_and, false_and, false_or] at h; omega
  have hH_ov : 1 ≤ ov → al + 2 * max m13 m23 + (if H1.card = 2 ∨ H2.card = 2 then 2 else 0) ≤ 2 * c := by
    intro hpos
    obtain ⟨i, hi⟩ := card_pos.mp hpos
    have hi1 := (mem_inter.mp hi).1; have hi2 := (mem_inter.mp hi).2
    have h := hH_eval i (mem_union_left _ hi1)
    simp only [hi1, hi2, ite_true, true_and] at h; omega
  exact ⟨hmBs_lb, hBs_grt, hH1_zero, hH2_zero, hS_H1, hS_H2, hS_H12, hH1_only, hH2_only, hH_ov, hR3L_H⟩
private lemma z72 {α : Type*} [DecidableEq α]
    (R2 Sa Ca Sb Ha A1 : Finset α) (f : α → α → ℕ)
    (hCa_sub : Ca ⊆ Sa) (hA1_sub : A1 ⊆ Sa \ Ca) (hdisj_Sa_Ha : Disjoint Sa Ha)
    (hSa_R2 : Sa ⊆ R2) (hSb_R2 : Sb ⊆ R2) (hHa_R2 : Ha ⊆ R2)
    (hA1_zero : ∀ i ∈ A1, ∀ j ∈ A1, i ≠ j → f i j = 0)
    (hB1_zero : ∀ i ∈ (Sa \ Ca) \ A1, ∀ j ∈ (Sa \ Ca) \ A1, i ≠ j → f i j = 0)
    (hCa_Sb_zero : ∀ i ∈ Ca, ∀ j ∈ Sb, i ≠ j → f i j = 0)
    (hSb_Ca_zero : ∀ i ∈ Sb, ∀ j ∈ Ca, i ≠ j → f i j = 0)
    (hHa_zero : ∀ i ∈ Ha, ∀ j ∈ Ha, i ≠ j → f i j = 0) :
    ((Sa.card : ℤ) - (Ca.card : ℤ)) * ((Sa.card : ℤ) - (Ca.card : ℤ) - 2) +
      4 * (Ca.card : ℤ) * (Sb.card : ℤ) -
      2 * min (Ca.card : ℤ) (Sb.card : ℤ) * (min (Ca.card : ℤ) (Sb.card : ℤ) + 1) +
      (if Ha.card = 2 then 4 else 0) ≤
      ((∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * f i j) : ℕ) : ℤ) := by
  let U := Sa \ Ca
  let B1 := U \ A1
  have hCa_le : Ca.card ≤ Sa.card := card_le_card hCa_sub
  let P1 := ((A1 ×ˢ A1) ∪ (B1 ×ˢ B1)).filter (fun p => p.1 ≠ p.2)
  let P2 := ((Ca ×ˢ Sb) ∪ (Sb ×ˢ Ca)).filter (fun p => p.1 ≠ p.2)
  let P3 := if Ha.card = 2 then (Ha ×ˢ Ha).filter (fun p => p.1 ≠ p.2) else ∅
  have hP12_disj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have hp1 : p.1 ∈ U ∧ p.2 ∈ U := by
      rcases mem_union.mp (mem_filter.mp h1).1 with hA | hB
      · exact ⟨hA1_sub (mem_product.mp hA).1, hA1_sub (mem_product.mp hA).2⟩
      · exact ⟨(mem_sdiff.mp (mem_product.mp hB).1).1, (mem_sdiff.mp (mem_product.mp hB).2).1⟩
    rcases mem_union.mp (mem_filter.mp h2).1 with hL | hR
    · exact (mem_sdiff.mp hp1.1).2 (mem_product.mp hL).1
    · exact (mem_sdiff.mp hp1.2).2 (mem_product.mp hR).2
  have hP13_disj : Disjoint P1 P3 := Finset.disjoint_left.mpr fun p h1 h3 => by
    by_cases h2 : Ha.card = 2
    · simp only [P3, if_pos h2, mem_filter, mem_product] at h3
      have hp1Sa : p.1 ∈ Sa := by
        rcases mem_union.mp (mem_filter.mp h1).1 with hA | hB
        · exact (mem_sdiff.mp (hA1_sub (mem_product.mp hA).1)).1
        · exact (mem_sdiff.mp (mem_sdiff.mp (mem_product.mp hB).1).1).1
      exact Finset.disjoint_left.mp hdisj_Sa_Ha hp1Sa h3.1.1
    · simp only [P3, if_neg h2, notMem_empty] at h3
  have hP23_disj : Disjoint P2 P3 := Finset.disjoint_left.mpr fun p h2 h3 => by
    by_cases hH2 : Ha.card = 2
    · simp only [P3, if_pos hH2, mem_filter, mem_product] at h3
      rcases mem_union.mp (mem_filter.mp h2).1 with hL | hR
      · exact Finset.disjoint_left.mp hdisj_Sa_Ha (hCa_sub (mem_product.mp hL).1) h3.1.1
      · exact Finset.disjoint_left.mp hdisj_Sa_Ha (hCa_sub (mem_product.mp hR).2) h3.1.2
    · simp only [P3, if_neg hH2, notMem_empty] at h3
  have hP_zero : ∀ p ∈ P1 ∪ P2 ∪ P3, p.1 ∈ R2 ∧ p.2 ∈ R2 ∧ p.1 ≠ p.2 ∧ f p.1 p.2 = 0 := by
    intro p hp
    rcases mem_union.mp hp with h12 | h3
    · rcases mem_union.mp h12 with h1 | h2
      · have hne := (mem_filter.mp h1).2
        rcases mem_union.mp (mem_filter.mp h1).1 with hA | hB
        · have ha1 := (mem_product.mp hA).1; have ha2 := (mem_product.mp hA).2
          exact ⟨hSa_R2 (mem_sdiff.mp (hA1_sub ha1)).1, hSa_R2 (mem_sdiff.mp (hA1_sub ha2)).1, hne, hA1_zero p.1 ha1 p.2 ha2 hne⟩
        · have hb1 := (mem_product.mp hB).1; have hb2 := (mem_product.mp hB).2
          exact ⟨hSa_R2 (mem_sdiff.mp (mem_sdiff.mp hb1).1).1, hSa_R2 (mem_sdiff.mp (mem_sdiff.mp hb2).1).1, hne, hB1_zero p.1 hb1 p.2 hb2 hne⟩
      · have hne := (mem_filter.mp h2).2
        rcases mem_union.mp (mem_filter.mp h2).1 with hL | hR
        · have hc1 := (mem_product.mp hL).1; have hs2 := (mem_product.mp hL).2
          exact ⟨hSa_R2 (hCa_sub hc1), hSb_R2 hs2, hne, hCa_Sb_zero p.1 hc1 p.2 hs2 hne⟩
        · have hs1 := (mem_product.mp hR).1; have hc2 := (mem_product.mp hR).2
          exact ⟨hSb_R2 hs1, hSa_R2 (hCa_sub hc2), hne, hSb_Ca_zero p.1 hs1 p.2 hc2 hne⟩
    · by_cases hH2 : Ha.card = 2
      · simp only [P3, if_pos hH2, mem_filter, mem_product] at h3
        exact ⟨hHa_R2 h3.1.1, hHa_R2 h3.1.2, h3.2, hHa_zero p.1 h3.1.1 p.2 h3.1.2 h3.2⟩
      · simp only [P3, if_neg hH2, notMem_empty] at h3
  have h2P_le_S : 2 * (P1.card + P2.card + P3.card) ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * f i j) := by
    let All := R2.biUnion (fun i => (R2.erase i).image (fun j => (i, j)))
    have hdisjA : (R2 : Set α).PairwiseDisjoint (fun i => (R2.erase i).image (fun j => (i, j))) :=
      fun a _ b _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    have hAll_sum : ∑ p ∈ All, (2 - 2 * f p.1 p.2) = ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * f i j) := by
      rw [sum_biUnion hdisjA]
      exact sum_congr rfl fun i _ => sum_image (fun a _ b _ h => congrArg Prod.snd h)
    have hsub : P1 ∪ P2 ∪ P3 ⊆ All := fun p hp => mem_biUnion.mpr ⟨p.1, (hP_zero p hp).1,
      mem_image.mpr ⟨p.2, mem_erase.mpr ⟨(hP_zero p hp).2.2.1.symm, (hP_zero p hp).2.1⟩, rfl⟩⟩
    have hc : (P1 ∪ P2 ∪ P3).card = P1.card + P2.card + P3.card := by
      rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hP13_disj, hP23_disj⟩), card_union_of_disjoint hP12_disj]
    calc 2 * (P1.card + P2.card + P3.card) = ∑ _p ∈ P1 ∪ P2 ∪ P3, 2 := by rw [sum_const, smul_eq_mul, hc, mul_comm]
      _ = ∑ p ∈ P1 ∪ P2 ∪ P3, (2 - 2 * f p.1 p.2) := sum_congr rfl fun p hp => by rw [(hP_zero p hp).2.2.2]
      _ ≤ ∑ p ∈ All, (2 - 2 * f p.1 p.2) := sum_le_sum_of_subset hsub
      _ = _ := hAll_sum
  have hoff_diag : ∀ A B : Finset α, ((A ×ˢ B).filter (fun p => p.1 ≠ p.2)).card = A.card * B.card - (A ∩ B).card := by
    intro A B
    have hcomp : ((A ×ˢ B).filter (fun p => p.1 = p.2)).card = (A ∩ B).card := by
      rw [← card_image_of_injOn (f := fun x : α => (x, x)) (fun a _ b _ h => congrArg Prod.fst h)]
      congr 1; ext ⟨x, y⟩; simp only [mem_filter, mem_product, mem_image, mem_inter]
      constructor
      · rintro ⟨⟨hx, hy⟩, rfl⟩; exact ⟨x, ⟨hx, hy⟩, rfl⟩
      · rintro ⟨z, ⟨hzA, hzB⟩, h⟩; cases h; exact ⟨⟨hzA, hzB⟩, rfl⟩
    have htot := card_filter_add_card_filter_not (s := A ×ˢ B) (p := fun p => p.1 = p.2)
    simp only [ne_eq] at htot ⊢; rw [card_product, hcomp] at htot; omega
  have hP1_c : ((Sa.card : ℤ) - (Ca.card : ℤ)) * ((Sa.card : ℤ) - (Ca.card : ℤ) - 2) ≤ 2 * (P1.card : ℤ) := by
    have hdAB : Disjoint A1 B1 := disjoint_sdiff
    have hAB_sum : A1.card + B1.card = U.card := by
      dsimp only [B1]; rw [add_comm, card_sdiff_add_card_eq_card hA1_sub]
    have hU_c : U.card = Sa.card - Ca.card := card_sdiff_of_subset hCa_sub
    have hd_prod : Disjoint ((A1 ×ˢ A1).filter (fun p => p.1 ≠ p.2)) ((B1 ×ˢ B1).filter (fun p => p.1 ≠ p.2)) :=
      Finset.disjoint_left.mpr fun p h1 h2 =>
        Finset.disjoint_left.mp hdAB (mem_product.mp (mem_filter.mp h1).1).1 (mem_product.mp (mem_filter.mp h2).1).1
    have hP1_eq : P1.card = (A1.card * A1.card - A1.card) + (B1.card * B1.card - B1.card) := by
      dsimp only [P1]; rw [filter_union, card_union_of_disjoint hd_prod, hoff_diag, hoff_diag, inter_self, inter_self]
    have hA_le : A1.card ≤ A1.card * A1.card := Nat.le_mul_self _
    have hB_le : B1.card ≤ B1.card * B1.card := Nat.le_mul_self _
    have hP1_Z : (P1.card : ℤ) = (A1.card : ℤ) * (A1.card : ℤ) - (A1.card : ℤ) + ((B1.card : ℤ) * (B1.card : ℤ) - (B1.card : ℤ)) := by
      rw [hP1_eq, Nat.cast_add, Int.ofNat_sub hA_le, Int.ofNat_sub hB_le]; push_cast; rfl
    have hAB_Z : (A1.card : ℤ) + (B1.card : ℤ) = (Sa.card : ℤ) - (Ca.card : ℤ) := by
      have h1 : (A1.card : ℤ) + (B1.card : ℤ) = (U.card : ℤ) := by exact_mod_cast hAB_sum
      rw [h1, hU_c, Int.ofNat_sub hCa_le]
    nlinarith only [hP1_Z, hAB_Z, sq_nonneg ((A1.card : ℤ) - (B1.card : ℤ))]
  have hP2_c : 4 * (Ca.card : ℤ) * (Sb.card : ℤ) -
      2 * min (Ca.card : ℤ) (Sb.card : ℤ) * (min (Ca.card : ℤ) (Sb.card : ℤ) + 1) ≤ 2 * (P2.card : ℤ) := by
    let Q1 := (Ca ×ˢ Sb).filter (fun p => p.1 ≠ p.2)
    let Q2 := (Sb ×ˢ Ca).filter (fun p => p.1 ≠ p.2)
    have hP2_u : P2 = Q1 ∪ Q2 := filter_union ..
    have hQ12_i : Q1 ∩ Q2 = ((Ca ∩ Sb) ×ˢ (Ca ∩ Sb)).filter (fun p => p.1 ≠ p.2) := by
      ext ⟨x, y⟩; simp only [Q1, Q2, mem_inter, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hx, hy⟩, hne⟩, ⟨hx2, hy2⟩, _⟩; exact ⟨⟨⟨hx, hx2⟩, ⟨hy2, hy⟩⟩, hne⟩
      · rintro ⟨⟨⟨hx, hx2⟩, ⟨hy2, hy⟩⟩, hne⟩; exact ⟨⟨⟨hx, hy⟩, hne⟩, ⟨⟨hx2, hy2⟩, hne⟩⟩
    have h1 := card_union_add_card_inter Q1 Q2
    rw [← hP2_u, hQ12_i, hoff_diag, hoff_diag, hoff_diag, inter_self, inter_comm Sb Ca] at h1
    set m := (Ca ∩ Sb).card
    have hm1 : m ≤ Ca.card := card_le_card inter_subset_left
    have hm2 : m ≤ Sb.card := card_le_card inter_subset_right
    have hm_le_prod : m ≤ Ca.card * Sb.card := by
      by_cases h0 : Sb.card = 0
      · rw [h0] at hm2; omega
      · exact hm1.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0))
    have hm_le_sq : m ≤ m * m := Nat.le_mul_self m
    have hm_le_prod2 : m ≤ Sb.card * Ca.card := by rwa [mul_comm]
    have hP2_Z : (P2.card : ℤ) = 2 * (Ca.card : ℤ) * (Sb.card : ℤ) - (m : ℤ) * ((m : ℤ) + 1) := by
      have hZ := congrArg (Nat.cast (R := ℤ)) h1
      rw [Nat.cast_add, Nat.cast_add, Int.ofNat_sub hm_le_sq, Int.ofNat_sub hm_le_prod, Int.ofNat_sub hm_le_prod2] at hZ
      push_cast at hZ; linarith only [hZ]
    have hm_min : (m : ℤ) ≤ min (Ca.card : ℤ) (Sb.card : ℤ) := le_min (by exact_mod_cast hm1) (by exact_mod_cast hm2)
    have hm0 : (0 : ℤ) ≤ (m : ℤ) := by positivity
    nlinarith only [hP2_Z, hm_min, hm0]
  have hP3_c : (if Ha.card = 2 then (4 : ℤ) else 0) ≤ 2 * (P3.card : ℤ) := by
    by_cases h2 : Ha.card = 2
    · simp only [P3, if_pos h2]; rw [hoff_diag, inter_self, h2]; norm_num
    · simp only [P3, if_neg h2]; simp
  have h2P_Z : 2 * ((P1.card : ℤ) + (P2.card : ℤ) + (P3.card : ℤ)) ≤
      ((∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * f i j) : ℕ) : ℤ) := by exact_mod_cast h2P_le_S
  linarith only [hP1_c, hP2_c, hP3_c, h2P_Z]
private lemma z73 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C)
    (hCmax : ∀ D : List V, SC G D → D.length ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w wa wb : V) (hw : w ∉ C) (hwa : wa ∉ C) (hwb : wb ∉ C)
    (hwa_ne : wa ≠ w) (hwb_ne : wb ≠ w) (hwab : wa ≠ wb)
    (hcard_t3 : C.length + 3 = Fintype.card V) (hC6 : 6 ≤ C.length)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G) (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cN C.length i.val]'(z18 (by have := i.isLt; omega)))
              (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cP C.length i.val]'(z17 (by have := i.isLt; omega)))
              (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cN C.length i.val]'(z18 (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cP C.length i.val]'(z17 (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))))
    (hwa_deg : X.card ≤ (G.neighborFinset wa ∩ X).card + (G.neighborFinset wa ∩ (C.toFinset \ (X ∪ Y))).card)
    (hHa_zero : ∀ i1 ∈ (g2 C X).filter (fun i => G.Adj wa (gE C i) ∨ G.Adj wa (gR C X i)),
      ∀ i2 ∈ (g2 C X).filter (fun i => G.Adj wa (gE C i) ∨ G.Adj wa (gR C X i)), i1 ≠ i2 →
      (G.neighborFinset (gE C i1) ∩ oA C X i2).card + (G.neighborFinset (gR C X i1) ∩ oA C X i2).card = 0)
    (c : ℕ)
    (hbal_R2 : ∀ i ∈ g2 C X,
      2 * (X.card - ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)) +
      2 * (2 - ((G.neighborFinset (gE C i) ∩ {wa, wb}).card + (G.neighborFinset (gR C X i) ∩ {wa, wb}).card)) +
      (∑ j ∈ gIS C X, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))) +
      (∑ j ∈ (gIS C X).erase i, ((gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
             (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤ 2 * c ∧
      (∀ j ∈ (gIS C X).erase i,
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) ≤
          gL C X j + gL C X j % 2 ∧
        (2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) =
            gL C X j + gL C X j % 2 → gL C X j = 3 →
          (G.Adj (gE C i) (gE C j) ∨ G.Adj (gR C X i) (gE C j)) ∧
          (G.Adj (gE C i) (gR C X j) ∨ G.Adj (gR C X i) (gR C X j))))) :
    let IX_S := gIS C X
    let R2 := g2 C X
    let R3 := g3 C X
    let R4 := g4 C X
    let r4S := ∑ j ∈ R4, gL C X j
    let r4O := (R4.filter (fun j => gL C X j % 2 = 1)).card
    let al := ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
    let Ha := R2.filter (fun i => G.Adj wa (gE C i) ∨ G.Adj wa (gR C X i))
    let Hb := R2.filter (fun i => G.Adj wb (gE C i) ∨ G.Adj wb (gR C X i))
    let Sa := R2.filter (fun i => G.Adj wa (C[i.val]'i.isLt) ∧ G.Adj wa (C[(nX C X i).val]'(nX C X i).isLt))
    let Sb := R2.filter (fun i => G.Adj wb (C[i.val]'i.isLt) ∧ G.Adj wb (C[(nX C X i).val]'(nX C X i).isLt))
    let R3_Sa := R3.filter (fun j => G.Adj wa (C[j.val]'j.isLt) ∧ G.Adj wa (C[(nX C X j).val]'(nX C X j).isLt))
    let ua := X.card - (G.neighborFinset wa ∩ X).card
    let ub := X.card - (G.neighborFinset wb ∩ X).card
    let mb_r3 := (R3.filter (fun j => G.Adj wb (gM C j))).card
    let Ca := Sa.filter (fun i => (∃ k ∈ Sa.erase i, G.Adj (gE C k) (gR C X i)) ∧
      (∃ l ∈ Sa.erase i, G.Adj (gE C i) (gR C X l)))
    let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card))
    let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card))
    Sa.card ≤ R2.card ∧ R3_Sa.card ≤ R3.card ∧
    R2.card + R3.card ≤ Sa.card + R3_Sa.card + 2 * ua ∧
    R2.card ≤ Sa.card + 2 * ua ∧
    2 * R2.card ≤ 2 * Sa.card + 2 * ua + 2 * R3.card + r4S - 2 * R4.card + r4O + 2 * Ha.card ∧
    (Hb.card - (Ha ∩ Hb).card < Sa.card → min (2 * (R2.card - 1)) (2 * mb_r3) + 4 + al ≤ 2 * c) ∧
    (2 ≤ R2.card → R3_Sa.card * (2 * (R2.card - max 1 ub)) ≤ R3L) ∧
    Ca.card ≤ Sa.card ∧
    ((Sa.card : ℤ) - (Ca.card : ℤ)) * ((Sa.card : ℤ) - (Ca.card : ℤ) - 2) + 4 * (Ca.card : ℤ) * (Sb.card : ℤ) -
      2 * min (Ca.card : ℤ) (Sb.card : ℤ) * (min (Ca.card : ℤ) (Sb.card : ℤ) + 1) +
      (if Ha.card = 2 then 4 else 0) ≤ (S_R2 : ℤ) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  let IX := gIX C X
  let IX_S := gIS C X
  let R2 := g2 C X
  let R3 := g3 C X
  let R4 := g4 C X
  let r4S := ∑ j ∈ R4, gL C X j
  let r4O := (R4.filter (fun j => gL C X j % 2 = 1)).card
  let al := ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
  let Ha := R2.filter (fun i => G.Adj wa (gE C i) ∨ G.Adj wa (gR C X i))
  let Hb := R2.filter (fun i => G.Adj wb (gE C i) ∨ G.Adj wb (gR C X i))
  let Sa := R2.filter (fun i => G.Adj wa (C[i.val]'i.isLt) ∧ G.Adj wa (C[(nX C X i).val]'(nX C X i).isLt))
  let Sb := R2.filter (fun i => G.Adj wb (C[i.val]'i.isLt) ∧ G.Adj wb (C[(nX C X i).val]'(nX C X i).isLt))
  let R3_Sa := R3.filter (fun j => G.Adj wa (C[j.val]'j.isLt) ∧ G.Adj wa (C[(nX C X j).val]'(nX C X j).isLt))
  let Ua := X \ (G.neighborFinset wa ∩ X)
  let Ub := X \ (G.neighborFinset wb ∩ X)
  let ua := X.card - (G.neighborFinset wa ∩ X).card
  let ub := X.card - (G.neighborFinset wb ∩ X).card
  have hUa_c : Ua.card = ua := card_sdiff_of_subset inter_subset_right
  have hUb_c : Ub.card = ub := card_sdiff_of_subset inter_subset_right
  let mb_r3 := (R3.filter (fun j => G.Adj wb (gM C j))).card
  let Ca := Sa.filter (fun i => (∃ k ∈ Sa.erase i, G.Adj (gE C k) (gR C X i)) ∧
    (∃ l ∈ Sa.erase i, G.Adj (gE C i) (gR C X l)))
  obtain ⟨_, _, _, _, _, hends⟩ := z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change ∀ i ∈ IX_S, _ at hends
  have hw_all : ∀ x ∈ X, G.Adj w x := by
    have heq : G.neighborFinset w = X := eq_of_subset_of_card_le (hNsub w (mem_insert_self w Y))
      (hX_eq_K.symm ▸ connectivity_le_neighbor_card w)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hprev_eq : ∀ i ∈ IX_S, gR C X i = C[cP C.length (nX C X i).val]'(z17 hc0) := by
    intro i hi; have h2a := z33 hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [gR, nX]; congr 1
    have hp := z19 (c := C.length) (i := (i.val + gL C X i) % C.length) (by omega) (Nat.mod_lt _ hc0)
    unfold cN at hp
    have hmod : ((i.val + gL C X i) % C.length + 1) % C.length = (i.val + aL C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, show gL C X i + 1 = aL C X i by unfold gL; omega]
    rw [hmod] at hp; exact hp.symm
  have hL_inj : ∀ T : Finset (Fin C.length), Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (T : Set (Fin C.length)) :=
    fun _ a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hR_inj : ∀ T : Finset (Fin C.length), T ⊆ IX_S →
      Set.InjOn (fun i : Fin C.length => C[(nX C X i).val]'(nX C X i).isLt) (T : Set (Fin C.length)) :=
    fun T hT a ha b hb h => z37 hXsub hX2 (mem_filter.mp (hT ha)).1 (mem_filter.mp (hT hb)).1
      (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hSa_le : Sa.card ≤ R2.card := card_le_card (filter_subset _ _)
  have hR3Sa_le : R3_Sa.card ≤ R3.card := card_le_card (filter_subset _ _)
  have hmiss_bd : ∀ T : Finset (Fin C.length), T ⊆ IX_S →
      T.card ≤ (T.filter (fun i => G.Adj wa (C[i.val]'i.isLt) ∧ G.Adj wa (C[(nX C X i).val]'(nX C X i).isLt))).card + 2 * ua := by
    intro T hT
    let Ts := T.filter (fun i => G.Adj wa (C[i.val]'i.isLt) ∧ G.Adj wa (C[(nX C X i).val]'(nX C X i).isLt))
    have hsub : T \ Ts ⊆ (T.filter (fun i => C[i.val]'i.isLt ∈ Ua)) ∪
        (T.filter (fun i => C[(nX C X i).val]'(nX C X i).isLt ∈ Ua)) := by
      intro i hi; have hiT := (mem_sdiff.mp hi).1
      have h1 : ¬ (G.Adj wa (C[i.val]'i.isLt) ∧ G.Adj wa (C[(nX C X i).val]'(nX C X i).isLt)) :=
        fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiT, h⟩)
      by_cases ha : G.Adj wa (C[i.val]'i.isLt)
      · exact mem_union_right _ (mem_filter.mpr ⟨hiT, mem_sdiff.mpr ⟨(z32 hXsub hX2 i).2.2.1,
          by simp [G.mem_neighborFinset, show ¬ G.Adj wa _ from fun hb => h1 ⟨ha, hb⟩]⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hiT, mem_sdiff.mpr
          ⟨(mem_filter.mp (mem_filter.mp (hT hiT)).1).2, by simp [G.mem_neighborFinset, ha]⟩⟩)
    have hL : (T.filter (fun i => C[i.val]'i.isLt ∈ Ua)).card ≤ Ua.card := by
      rw [← card_image_of_injOn (hL_inj _)]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hR : (T.filter (fun i => C[(nX C X i).val]'(nX C X i).isLt ∈ Ua)).card ≤ Ua.card := by
      rw [← card_image_of_injOn (hR_inj _ ((filter_subset _ _).trans hT))]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hdiff := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (show Ts ⊆ T from filter_subset _ _)] at hdiff
    change T.card ≤ Ts.card + 2 * ua; omega
  have hs1_lb1 : R2.card ≤ Sa.card + 2 * ua := hmiss_bd R2 (filter_subset _ _)
  have hs1_tot : R2.card + R3.card ≤ Sa.card + R3_Sa.card + 2 * ua := by
    have hd23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun j h2 h3 => by
      have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h3).2; omega
    have h := hmiss_bd (R2 ∪ R3) (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hd23, filter_union,
      card_union_of_disjoint (hd23.mono (filter_subset _ _) (filter_subset _ _))] at h
    exact h
  have hs1_lb2 : 2 * R2.card ≤ 2 * Sa.card + 2 * ua + 2 * R3.card + r4S - 2 * R4.card + r4O + 2 * Ha.card := by
    have hsharp := z67 htri C hC w wa hwa hwa_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
    let EL := (R3 ∪ R4).filter (fun j => G.Adj wa (gE C j))
    let ER := (R3 ∪ R4).filter (fun j => G.Adj wa (gR C X j))
    have hcap := hsharp.2.2.2.1
    have hma_le : (R3.filter (fun j => G.Adj wa (gM C j))).card ≤ R3.card := card_le_card (filter_subset _ _)
    have hua_le_S : ua ≤ (G.neighborFinset wa ∩ (C.toFinset \ (X ∪ Y))).card := by
      dsimp only [ua]; omega
    have h2ua : 2 * ua ≤ 2 * (Ha.card + EL.card + ER.card) + 2 * R3.card + r4S - 2 * R4.card + r4O := by
      change 2 * (G.neighborFinset wa ∩ (C.toFinset \ (X ∪ Y))).card ≤
        2 * (Ha.card + EL.card + ER.card) + 2 * (R3.filter (fun j => G.Adj wa (gM C j))).card +
        r4S - 2 * R4.card + r4O at hcap
      omega
    have hdisj2_34 : Disjoint R2 (R3 ∪ R4) := Finset.disjoint_left.mpr fun j h2 h34 => by
      have a := (mem_filter.mp h2).2
      rcases mem_union.mp h34 with h3 | h4 <;> [have b := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2] <;> omega
    have hEL_sub : EL.image (fun j => C[j.val]'j.isLt) ⊆ Ua := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hjS : j ∈ IX_S := by rcases mem_union.mp (mem_filter.mp hj).1 with h | h <;> exact (mem_filter.mp h).1
      have hnot : ¬ G.Adj wa (C[j.val]'j.isLt) := fun h => htri {wa, C[j.val]'j.isLt, gE C j}
        (by have hca := (hends j hjS).2.2.2.1; have hwaL := (mem_filter.mp hj).2
            simp [isNClique_iff, isClique_iff, Set.Pairwise, h, hca, hwaL,
              h.symm, hca.symm, hwaL.symm, h.ne, hca.ne, hwaL.ne, h.ne.symm, hca.ne.symm, hwaL.ne.symm])
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp hjS).1).2, by simp [G.mem_neighborFinset, hnot]⟩
    have hER_sub : ER.image (fun j => C[(nX C X j).val]'(nX C X j).isLt) ⊆ Ua := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hjS : j ∈ IX_S := by rcases mem_union.mp (mem_filter.mp hj).1 with h | h <;> exact (mem_filter.mp h).1
      have hnot : ¬ G.Adj wa (C[(nX C X j).val]'(nX C X j).isLt) := fun h => htri {wa, C[(nX C X j).val]'(nX C X j).isLt, gR C X j}
        (by have hcb := (hends j hjS).2.2.2.2; have hwaR := (mem_filter.mp hj).2
            simp [isNClique_iff, isClique_iff, Set.Pairwise, h, hcb, hwaR,
              h.symm, hcb.symm, hwaR.symm, h.ne, hcb.ne, hwaR.ne, h.ne.symm, hcb.ne.symm, hwaR.ne.symm])
      exact mem_sdiff.mpr ⟨(z32 hXsub hX2 j).2.2.1, by simp [G.mem_neighborFinset, hnot]⟩
    let UaL := R2.filter (fun i => C[i.val]'i.isLt ∈ Ua)
    let UaR := R2.filter (fun i => C[(nX C X i).val]'(nX C X i).isLt ∈ Ua)
    have hL_bd : UaL.card + EL.card ≤ ua := by
      have hd : Disjoint (UaL.image (fun i => C[i.val]'i.isLt)) (EL.image (fun j => C[j.val]'j.isLt)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp h1; obtain ⟨j, hj, heq⟩ := mem_image.mp h2
          have : i = j := Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq.symm)
          subst this; exact Finset.disjoint_left.mp hdisj2_34 (mem_filter.mp hi).1 (mem_filter.mp hj).1
      have hUaL_sub : UaL.image (fun i => C[i.val]'i.isLt) ⊆ Ua := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
      have hc := card_le_card (union_subset hUaL_sub hEL_sub)
      rw [card_union_of_disjoint hd, card_image_of_injOn (hL_inj _), card_image_of_injOn (hL_inj _), hUa_c] at hc; exact hc
    have hR_bd : UaR.card + ER.card ≤ ua := by
      have hER_IX : ER ⊆ IX_S := (filter_subset _ _).trans (union_subset (filter_subset _ _) (filter_subset _ _))
      have hd : Disjoint (UaR.image (fun i => C[(nX C X i).val]'(nX C X i).isLt))
          (ER.image (fun j => C[(nX C X j).val]'(nX C X j).isLt)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨i, hi, rfl⟩ := mem_image.mp h1; obtain ⟨j, hj, heq⟩ := mem_image.mp h2
          have : i = j := z37 hXsub hX2 (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
            (mem_filter.mp (hER_IX hj)).1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq.symm))
          subst this; exact Finset.disjoint_left.mp hdisj2_34 (mem_filter.mp hi).1 (mem_filter.mp hj).1
      have hUaR_sub : UaR.image (fun i => C[(nX C X i).val]'(nX C X i).isLt) ⊆ Ua := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
      have hc := card_le_card (union_subset hUaR_sub hER_sub)
      rw [card_union_of_disjoint hd, card_image_of_injOn (hR_inj _ ((filter_subset _ _).trans (show R2 ⊆ IX_S from filter_subset _ _))),
        card_image_of_injOn (hR_inj _ hER_IX), hUa_c] at hc; exact hc
    have hr4_lb : 4 * R4.card ≤ r4S := by
      calc 4 * R4.card = ∑ _j ∈ R4, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j ∈ R4, gL C X j := sum_le_sum fun j hj => (mem_filter.mp hj).2
    have hdiff_sub : R2 \ Sa ⊆ UaL ∪ UaR := by
      intro i hi; have hiR2 := (mem_sdiff.mp hi).1
      have h1 : ¬ (G.Adj wa (C[i.val]'i.isLt) ∧ G.Adj wa (C[(nX C X i).val]'(nX C X i).isLt)) :=
        fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiR2, h⟩)
      by_cases ha : G.Adj wa (C[i.val]'i.isLt)
      · exact mem_union_right _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr ⟨(z32 hXsub hX2 i).2.2.1,
          by simp [G.mem_neighborFinset, show ¬ G.Adj wa _ from fun hb => h1 ⟨ha, hb⟩]⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr
          ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2, by simp [G.mem_neighborFinset, ha]⟩⟩)
    have hdiff := (card_le_card hdiff_sub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (show Sa ⊆ R2 from filter_subset _ _)] at hdiff
    omega
  have hdisj_Sa_Ha : Disjoint Sa Ha := Finset.disjoint_left.mpr fun i hS hH => by
    have hiS := (mem_filter.mp (mem_filter.mp hS).1).1
    rcases (mem_filter.mp hH).2 with hL | hR
    · exact htri {wa, C[i.val]'i.isLt, gE C i}
        (by have h1 := (mem_filter.mp hS).2.1; have h2 := (hends i hiS).2.2.2.1
            simp [isNClique_iff, isClique_iff, Set.Pairwise, h1, h2, hL,
              h1.symm, h2.symm, hL.symm, h1.ne, h2.ne, hL.ne, h1.ne.symm, h2.ne.symm, hL.ne.symm])
    · exact htri {wa, C[(nX C X i).val]'(nX C X i).isLt, gR C X i}
        (by have h1 := (mem_filter.mp hS).2.2; have h2 := (hends i hiS).2.2.2.2
            simp [isNClique_iff, isClique_iff, Set.Pairwise, h1, h2, hR,
              h1.symm, h2.symm, hR.symm, h1.ne, h2.ne, hR.ne, h1.ne.symm, h2.ne.symm, hR.ne.symm])
  have htwo_ins : ∀ i1 ∈ R2, ∀ i2 ∈ R2, i1 ≠ i2 →
      G.Adj (gE C i1) (gR C X i2) → (i1 ∈ Sa ∨ i2 ∈ Sa) →
      ∀ u v : V, CE C u v →
      u ≠ gE C i1 → u ≠ gR C X i1 → u ≠ gE C i2 → u ≠ gR C X i2 →
      v ≠ gE C i1 → v ≠ gR C X i1 → v ≠ gE C i2 → v ≠ gR C X i2 →
      ((G.Adj (gE C i2) u ∧ G.Adj v wb) ∨ (G.Adj (gR C X i1) v ∧ G.Adj u wb) ∨
       (G.Adj (gE C i2) v ∧ G.Adj u wb) ∨ (G.Adj (gR C X i1) u ∧ G.Adj v wb)) → False := by
    intro i1 hi1 i2 hi2 h12 hadj12 hSa_or u v he hu1a hu1b hu2a hu2b hv1a hv1b hv2a hv2b hcase
    have hi1S := (mem_filter.mp hi1).1; have hi2S := (mem_filter.mp hi2).1
    have hi1X : C[i1.val]'i1.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi1S).1).2
    have hi2X : C[i2.val]'i2.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi2S).1).2
    obtain ⟨he1_1, he1_3, he1_2⟩ := z59 C hC X hXsub hX2 hW1b i1 hi1X
    obtain ⟨he2_1, he2_3, he2_2⟩ := z59 C hC X hXsub hX2 hW1b i2 hi2X
    have hd12 := z60 C hC X hXsub hX2 i1 i2 hi1X hi2X (by rw [(mem_filter.mp hi1).2]) (by rw [(mem_filter.mp hi2).2]) h12
    have hd21 := z60 C hC X hXsub hX2 i2 i1 hi2X hi1X (by rw [(mem_filter.mp hi2).2]) (by rw [(mem_filter.mp hi1).2]) h12.symm
    have hrun : ∀ (w_i1 w_i2 : V), w_i1 ∉ C → w_i2 ∉ C → w_i1 ≠ w_i2 → wb ≠ w_i1 → wb ≠ w_i2 →
        G.Adj w_i1 (C[i1.val]'i1.isLt) → G.Adj w_i1 (C[(nX C X i1).val]'(nX C X i1).isLt) →
        G.Adj w_i2 (C[i2.val]'i2.isLt) → G.Adj w_i2 (C[(nX C X i2).val]'(nX C X i2).isLt) → False := by
      intro w_i1 w_i2 hw_1 hw_2 hw12_ne hwb1 hwb2 h1L h1R h2L h2R
      let r1 : SR V := { x1 := C[i1.val]'i1.isLt, a := gE C i1, b := gR C X i1, x2 := C[(nX C X i1).val]'(nX C X i1).isLt, w := w_i1 }
      let r2 : SR V := { x1 := C[i2.val]'i2.isLt, a := gE C i2, b := gR C X i2, x2 := C[(nX C X i2).val]'(nX C X i2).isLt, w := w_i2 }
      have hr12_ne : r1 ≠ r2 := fun e => hw12_ne (congrArg SR.w e)
      obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ := z57 [r1, r2] C hC (by simp; omega)
        (by simp [r1, r2, hw12_ne]) (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; exact hw_1; exact hw_2)
        (fun r hr => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · exact ⟨he1_1, he1_2 (mem_filter.mp hi1).2, he1_3, h1L.symm, h1R⟩
          · exact ⟨he2_1, he2_2 (mem_filter.mp hi2).2, he2_3, h2L.symm, h2R⟩)
        (fun a ha b hb hne => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · exact hd12
          · exact hd21
          · exact (hne rfl).elim) (by simp [hr12_ne])
      have heD : CE D u v := hDedge u v (fun r hr => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl; exact ⟨hu1a, hu1b, hv1a, hv1b⟩; exact ⟨hu2a, hu2b, hv2a, hv2b⟩) he
      have hab1 : G.Adj (gE C i1) (gR C X i1) := z45 hC (he1_2 (mem_filter.mp hi1).2)
      have hab2 : G.Adj (gE C i2) (gR C X i2) := z45 hC (he2_2 (mem_filter.mp hi2).2)
      let L4 : List V := [gR C X i1, gE C i1, gR C X i2, gE C i2]
      have hL4nd : L4.Nodup := by
        simp [L4, hab1.ne.symm, hd12.2.2.2.1, hd12.2.2.1, hd12.2.1, hd12.1, hab2.ne.symm]
      have hL4ch : L4.IsChain G.Adj := by
        simp [L4, List.isChain_cons_cons, hab1.symm, hadj12, hab2.symm]
      have hL4_notD : ∀ z ∈ L4, z ∉ D ∧ z ≠ wb := by
        intro z hz
        have hzC : z ∈ C := by
          simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact z47 (he1_2 (mem_filter.mp hi1).2)
          · exact z46 (he1_2 (mem_filter.mp hi1).2)
          · exact z47 (he2_2 (mem_filter.mp hi2).2)
          · exact z46 (he2_2 (mem_filter.mp hi2).2)
        refine ⟨fun h => ?_, fun e => hwb (e ▸ hzC)⟩
        rcases (hDmem z).mp h with ⟨r, hr, rfl⟩ | ⟨_, hnot⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl; exact hw_1 hzC; exact hw_2 hzC
        · simp only [L4, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact (hnot r1 (by simp)).2 rfl
          · exact (hnot r1 (by simp)).1 rfl
          · exact (hnot r2 (by simp)).2 rfl
          · exact (hnot r2 (by simp)).1 rfl
      have hwb_notD : wb ∉ D := fun h => by
        rcases (hDmem wb).mp h with ⟨r, hr, hEq⟩ | ⟨hC', _⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl; exact hwb1 hEq; exact hwb2 hEq
        · exact hwb hC'
      have hfinish : ∀ (L P : List V) (hP : SP G P),
          L.length = 4 → L.Nodup → L.IsChain G.Adj → (∀ z ∈ L, z ∉ D ∧ z ≠ wb) →
          P.length = D.length → (∀ z, z ∈ P ↔ z ∈ D) →
          (∃ hL : L ≠ [], G.Adj (L.getLast hL) (P.head hP.1)) → G.Adj (P.getLast hP.1) wb → False := by
        intro L P hP hLlen hLnd hLch hLnot hPlen hPmem ⟨hLne, hjoin⟩ hlast
        let H := L ++ P ++ [wb]
        have h1nd : (L ++ P).Nodup := List.nodup_append.mpr ⟨hLnd, hP.2.1, fun z hz y hy heq =>
          (hLnot z hz).1 ((hPmem z).mp (heq ▸ hy))⟩
        have hHnd : H.Nodup := List.nodup_append.mpr ⟨h1nd, List.nodup_singleton wb, fun z hz y hy heq => by
          simp only [List.mem_singleton] at hy; subst hy; subst heq
          exact (List.mem_append.mp hz).elim (fun h => (hLnot _ h).2 rfl) (fun h => hwb_notD ((hPmem _).mp h))⟩
        have h1ch : (L ++ P).IsChain G.Adj := isChain_append_of_adj hLch hP.2.2 hLne hP.1 hjoin
        have hHch : H.IsChain G.Adj := isChain_append_of_adj h1ch (List.isChain_singleton wb)
          (by simp [hLne]) (by simp) (by rw [List.getLast_append_of_ne_nil _ hP.1, List.head_singleton]; exact hlast)
        exact hnoHam (hamiltonian_of_list_chain H ⟨by simp [H, hLne], hHnd, hHch⟩
          (by simp [H, hLlen, hPlen, hDlen]; omega))
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨P, hP, hPlen, hPhd, hPlast, hPmem⟩ := z49 D hD heD
        exact hfinish L4 P hP (by simp [L4]) hL4nd hL4ch hL4_notD hPlen hPmem
          ⟨by simp [L4], by rw [hPhd]; exact h1⟩ (by rw [hPlast]; exact h2)
      · obtain ⟨P, hP, hPlen, hPhd, hPlast, hPmem⟩ := z48 D hD heD
        exact hfinish L4.reverse P hP (by simp [L4]) (List.nodup_reverse.mpr hL4nd) (isChain_reverse hL4ch)
          (fun z hz => hL4_notD z (List.mem_reverse.mp hz)) hPlen hPmem
          ⟨by simp [L4], by rw [hPhd]; exact h1⟩ (by rw [hPlast]; exact h2)
      · obtain ⟨P, hP, hPlen, hPhd, hPlast, hPmem⟩ := z48 D hD heD
        exact hfinish L4 P hP (by simp [L4]) hL4nd hL4ch hL4_notD hPlen hPmem
          ⟨by simp [L4], by rw [hPhd]; exact h1⟩ (by rw [hPlast]; exact h2)
      · obtain ⟨P, hP, hPlen, hPhd, hPlast, hPmem⟩ := z49 D hD heD
        exact hfinish L4.reverse P hP (by simp [L4]) (List.nodup_reverse.mpr hL4nd) (isChain_reverse hL4ch)
          (fun z hz => hL4_notD z (List.mem_reverse.mp hz)) hPlen hPmem
          ⟨by simp [L4], by rw [hPhd]; exact h1⟩ (by rw [hPlast]; exact h2)
    rcases hSa_or with h1 | h2
    · exact hrun wa w hwa hw hwa_ne hwab.symm hwb_ne (mem_filter.mp h1).2.1 (mem_filter.mp h1).2.2
        (hw_all _ hi2X) (hw_all _ (z32 hXsub hX2 i2).2.2.1)
    · exact hrun w wa hw hwa hwa_ne.symm hwb_ne hwab.symm (hw_all _ hi1X) (hw_all _ (z32 hXsub hX2 i1).2.2.1)
        (mem_filter.mp h2).2.1 (mem_filter.mp h2).2.2
  have hs1_indiv : Hb.card - (Ha ∩ Hb).card < Sa.card → min (2 * (R2.card - 1)) (2 * mb_r3) + 4 + al ≤ 2 * c := by
    intro hlt
    have hsub_Hb : Sa ∩ Hb ⊆ Hb \ Ha := fun i hi =>
      mem_sdiff.mpr ⟨(mem_inter.mp hi).2, Finset.disjoint_left.mp hdisj_Sa_Ha (mem_inter.mp hi).1⟩
    have hcard_inter : (Sa ∩ Hb).card ≤ Hb.card - (Ha ∩ Hb).card := by
      have h1 := card_le_card hsub_Hb
      have h2 : (Hb \ Ha).card + (Ha ∩ Hb).card = Hb.card := by rw [inter_comm, card_sdiff_add_card_inter]
      omega
    have hpos : 0 < (Sa \ Hb).card := by
      have := card_sdiff_add_card_inter Sa Hb; omega
    obtain ⟨i0, hi0⟩ := card_pos.mp hpos
    have hi0S_a := (mem_sdiff.mp hi0).1
    have hi0R2 := (mem_filter.mp hi0S_a).1; have hi0S := (mem_filter.mp hi0R2).1
    have hi0_notHa : i0 ∉ Ha := Finset.disjoint_left.mp hdisj_Sa_Ha hi0S_a
    have hi0_notHb : i0 ∉ Hb := (mem_sdiff.mp hi0).2
    have hdw0 : (G.neighborFinset (gE C i0) ∩ {wa, wb}).card + (G.neighborFinset (gR C X i0) ∩ {wa, wb}).card = 0 := by
      have hna : ¬ G.Adj wa (gE C i0) ∧ ¬ G.Adj wa (gR C X i0) :=
        ⟨fun h => hi0_notHa (mem_filter.mpr ⟨hi0R2, Or.inl h⟩), fun h => hi0_notHa (mem_filter.mpr ⟨hi0R2, Or.inr h⟩)⟩
      have hnb : ¬ G.Adj wb (gE C i0) ∧ ¬ G.Adj wb (gR C X i0) :=
        ⟨fun h => hi0_notHb (mem_filter.mpr ⟨hi0R2, Or.inl h⟩), fun h => hi0_notHb (mem_filter.mpr ⟨hi0R2, Or.inr h⟩)⟩
      have h1 : G.neighborFinset (gE C i0) ∩ {wa, wb} = ∅ := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl | rfl⟩; exact hna.1 h.symm; exact hnb.1 h.symm
      have h2 : G.neighborFinset (gR C X i0) ∩ {wa, wb} = ∅ := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl | rfl⟩; exact hna.2 h.symm; exact hnb.2 h.symm
      rw [h1, h2]; simp
    have hb0 := (hbal_R2 i0 hi0R2).1
    rw [hdw0] at hb0
    by_cases hex : ∃ i' ∈ R2.erase i0, G.Adj (gE C i0) (gR C X i') ∨ G.Adj (gR C X i0) (gE C i')
    · obtain ⟨i', hi', hedge⟩ := hex
      have hi'R2 := (mem_erase.mp hi').2; have hne' := (mem_erase.mp hi').1
      have hsub_R3 : R3.filter (fun j => G.Adj wb (gM C j)) ⊆ IX_S.erase i0 := fun j hj =>
        mem_erase.mpr ⟨fun e => by subst e; have := (mem_filter.mp hi0R2).2; have := (mem_filter.mp (mem_filter.mp hj).1).2; omega,
          (mem_filter.mp (mem_filter.mp hj).1).1⟩
      have hr3_loss : 2 * mb_r3 ≤ ∑ j ∈ IX_S.erase i0, ((gL C X j + gL C X j % 2) -
          2 * ((G.neighborFinset (gE C i0) ∩ oA C X j).card + (G.neighborFinset (gR C X i0) ∩ oA C X j).card)) := by
        calc 2 * mb_r3 = ∑ _j ∈ R3.filter (fun j => G.Adj wb (gM C j)), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ R3.filter (fun j => G.Adj wb (gM C j)), ((gL C X j + gL C X j % 2) -
                2 * ((G.neighborFinset (gE C i0) ∩ oA C X j).card + (G.neighborFinset (gR C X i0) ∩ oA C X j).card)) := by
              refine sum_le_sum fun j hj => ?_
              have hjR3 := (mem_filter.mp hj).1; have hjS := (mem_filter.mp hjR3).1
              have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
              have hi0X : C[i0.val]'i0.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi0S).1).2
              have hi'X : C[i'.val]'i'.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi'R2).1).1).2
              have h0j : i0 ≠ j := fun e => by subst e; have := (mem_filter.mp hi0R2).2; have := (mem_filter.mp hjR3).2; omega
              have h'j : i' ≠ j := fun e => by subst e; have := (mem_filter.mp hi'R2).2; have := (mem_filter.mp hjR3).2; omega
              have hbal := (hbal_R2 i0 hi0R2).2 j (mem_erase.mpr ⟨h0j.symm, hjS⟩)
              have hne4 : 2 * ((G.neighborFinset (gE C i0) ∩ oA C X j).card + (G.neighborFinset (gR C X i0) ∩ oA C X j).card) ≠ 4 := by
                intro heq
                obtain ⟨hL_hit, hR_hit⟩ := hbal.2 (by rw [(mem_filter.mp hjR3).2]; exact heq) (mem_filter.mp hjR3).2
                have hLL : ¬ G.Adj (gE C i0) (gE C j) := hW2a i0 j h0j hi0X hjX
                have hRR : ¬ G.Adj (gR C X i0) (gR C X j) := by
                  rw [hprev_eq i0 hi0S, hprev_eq j hjS]
                  exact hW2b (nX C X i0) (nX C X j) (fun e => h0j (z37 hXsub hX2 (mem_filter.mp hi0S).1 (mem_filter.mp hjS).1 e))
                    (z32 hXsub hX2 i0).2.2.1 (z32 hXsub hX2 j).2.2.1
                have hba : G.Adj (gR C X i0) (gE C j) := hL_hit.resolve_left hLL
                have hab : G.Adj (gE C i0) (gR C X j) := hR_hit.resolve_right hRR
                obtain ⟨ho_j, _, _, _, hej1, hej2, _, _⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hjR3).2
                have hd0j := z36 hC.2.1 hXsub hX2 hi0X hjX h0j
                have hd'j := z36 hC.2.1 hXsub hX2 hi'X hjX h'j
                have hdisj : ∀ z ∈ oA C X j, z ≠ gE C i0 ∧ z ≠ gR C X i0 ∧ z ≠ gE C i' ∧ z ≠ gR C X i' := fun z hz =>
                  ⟨fun e => Finset.disjoint_left.mp hd0j (hends i0 hi0S).1 (e ▸ hz),
                   fun e => Finset.disjoint_left.mp hd0j (hends i0 hi0S).2.1 (e ▸ hz),
                   fun e => Finset.disjoint_left.mp hd'j (hends i' (mem_filter.mp hi'R2).1).1 (e ▸ hz),
                   fun e => Finset.disjoint_left.mp hd'j (hends i' (mem_filter.mp hi'R2).1).2.1 (e ▸ hz)⟩
                have ha_d := hdisj (gE C j) (ho_j ▸ by simp)
                have hm_d := hdisj (gM C j) (ho_j ▸ by simp)
                have hb_d := hdisj (gR C X j) (ho_j ▸ by simp)
                rcases hedge with h0' | h'0
                · exact htwo_ins i0 hi0R2 i' hi'R2 hne'.symm h0' (Or.inl hi0S_a) (gE C j) (gM C j) hej1
                    ha_d.1 ha_d.2.1 ha_d.2.2.1 ha_d.2.2.2 hm_d.1 hm_d.2.1 hm_d.2.2.1 hm_d.2.2.2
                    (Or.inr (Or.inr (Or.inr ⟨hba, (mem_filter.mp hj).2.symm⟩)))
                · exact htwo_ins i' hi'R2 i0 hi0R2 hne' h'0.symm (Or.inr hi0S_a) (gM C j) (gR C X j) hej2
                    hm_d.2.2.1 hm_d.2.2.2 hm_d.1 hm_d.2.1 hb_d.2.2.1 hb_d.2.2.2 hb_d.1 hb_d.2.1
                    (Or.inr (Or.inr (Or.inl ⟨hab, (mem_filter.mp hj).2.symm⟩)))
              have hle := hbal.1; rw [(mem_filter.mp hjR3).2] at hle ⊢; omega
          _ ≤ _ := sum_le_sum_of_subset hsub_R3
      have hmin : min (2 * (R2.card - 1)) (2 * mb_r3) ≤ 2 * mb_r3 := min_le_right _ _
      dsimp only [al, IX_S] at hb0 hr3_loss ⊢; omega
    · push Not at hex
      have hsub_R2 : R2.erase i0 ⊆ IX_S.erase i0 := erase_subset_erase i0 (filter_subset _ _)
      have hr2_loss : 2 * (R2.card - 1) ≤ ∑ j ∈ IX_S.erase i0, ((gL C X j + gL C X j % 2) -
          2 * ((G.neighborFinset (gE C i0) ∩ oA C X j).card + (G.neighborFinset (gR C X i0) ∩ oA C X j).card)) := by
        calc 2 * (R2.card - 1) = ∑ _j ∈ R2.erase i0, 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hi0R2, mul_comm]
          _ = ∑ j ∈ R2.erase i0, ((gL C X j + gL C X j % 2) -
                2 * ((G.neighborFinset (gE C i0) ∩ oA C X j).card + (G.neighborFinset (gR C X i0) ∩ oA C X j).card)) := by
              refine sum_congr rfl fun j hj => ?_
              have hjR2 := (mem_erase.mp hj).2; have hne := (mem_erase.mp hj).1
              have hjS := (mem_filter.mp hjR2).1
              have hLL : ¬ G.Adj (gE C i0) (gE C j) := hW2a i0 j hne.symm (mem_filter.mp (mem_filter.mp hi0S).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2
              have hRR : ¬ G.Adj (gR C X i0) (gR C X j) := by
                rw [hprev_eq i0 hi0S, hprev_eq j hjS]
                exact hW2b (nX C X i0) (nX C X j) (fun e => hne.symm (z37 hXsub hX2 (mem_filter.mp hi0S).1 (mem_filter.mp hjS).1 e))
                  (z32 hXsub hX2 i0).2.2.1 (z32 hXsub hX2 j).2.2.1
              have ho := (z61 C hC X hXsub hX2 j (mem_filter.mp hjR2).2).1
              have hA : G.neighborFinset (gE C i0) ∩ oA C X j = ∅ := by
                rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
                rintro ⟨h, rfl | rfl⟩; exact hLL h; exact (hex j hj).1 h
              have hB : G.neighborFinset (gR C X i0) ∩ oA C X j = ∅ := by
                rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
                rintro ⟨h, rfl | rfl⟩; exact (hex j hj).2 h; exact hRR h
              rw [hA, hB, (mem_filter.mp hjR2).2]; simp
          _ ≤ _ := sum_le_sum_of_subset hsub_R2
      have hmin : min (2 * (R2.card - 1)) (2 * mb_r3) ≤ 2 * (R2.card - 1) := min_le_left _ _
      dsimp only [al, IX_S] at hb0 hr2_loss ⊢; omega
  have hR3L_rep : 2 ≤ R2.card → R3_Sa.card * (2 * (R2.card - max 1 ub)) ≤
      ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
    intro _
    rw [sum_comm]
    calc R3_Sa.card * (2 * (R2.card - max 1 ub)) = ∑ _j ∈ R3_Sa, (2 * (R2.card - max 1 ub)) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ j ∈ R3_Sa, ∑ i ∈ R2, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
          refine sum_le_sum fun j hj => ?_
          have hjR3 := (mem_filter.mp hj).1; have hjS := (mem_filter.mp hjR3).1
          have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
          let Gj := R2.filter (fun i => 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card) = 4)
          have hGj_le : Gj.card ≤ max 1 ub := by
            by_cases h1 : Gj.card ≤ 1
            · exact h1.trans (le_max_left _ _)
            · refine le_trans ?_ (le_max_right 1 ub)
              have himg : Gj.image (fun i => C[i.val]'i.isLt) ⊆ Ub := fun x hx => by
                obtain ⟨i2, hi2G, rfl⟩ := mem_image.mp hx
                have hi2R2 := (mem_filter.mp hi2G).1; have hi2S := (mem_filter.mp hi2R2).1
                have hi2X : C[i2.val]'i2.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi2S).1).2
                refine mem_sdiff.mpr ⟨hi2X, fun hwb_in => ?_⟩
                have hwb_i2 : G.Adj wb (C[i2.val]'i2.isLt) := (G.mem_neighborFinset wb _).mp (mem_inter.mp hwb_in).1
                obtain ⟨i1, hi1E⟩ := card_pos.mp (show 0 < (Gj.erase i2).card by rw [card_erase_of_mem hi2G]; omega)
                have hi1G := (mem_erase.mp hi1E).2; have h12 := (mem_erase.mp hi1E).1
                have hi1R2 := (mem_filter.mp hi1G).1; have hi1S := (mem_filter.mp hi1R2).1
                have hi1X : C[i1.val]'i1.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi1S).1).2
                have h1j : i1 ≠ j := fun e => by subst e; have := (mem_filter.mp hi1R2).2; have := (mem_filter.mp hjR3).2; omega
                have h2j : i2 ≠ j := fun e => by subst e; have := (mem_filter.mp hi2R2).2; have := (mem_filter.mp hjR3).2; omega
                have hba1 : G.Adj (gR C X i1) (gE C j) := by
                  have hbal := (hbal_R2 i1 hi1R2).2 j (mem_erase.mpr ⟨h1j.symm, hjS⟩)
                  have ⟨hL, _⟩ := hbal.2 (by rw [(mem_filter.mp hjR3).2]; exact (mem_filter.mp hi1G).2) (mem_filter.mp hjR3).2
                  exact hL.resolve_left (hW2a i1 j h1j hi1X hjX)
                have hab2 : G.Adj (gE C i2) (gR C X j) := by
                  have hbal := (hbal_R2 i2 hi2R2).2 j (mem_erase.mpr ⟨h2j.symm, hjS⟩)
                  have ⟨_, hR⟩ := hbal.2 (by rw [(mem_filter.mp hjR3).2]; exact (mem_filter.mp hi2G).2) (mem_filter.mp hjR3).2
                  refine hR.resolve_right ?_
                  rw [hprev_eq i2 hi2S, hprev_eq j hjS]
                  exact hW2b (nX C X i2) (nX C X j) (fun e => h2j (z37 hXsub hX2 (mem_filter.mp hi2S).1 (mem_filter.mp hjS).1 e))
                    (z32 hXsub hX2 i2).2.2.1 (z32 hXsub hX2 j).2.2.1
                obtain ⟨he1_1, he1_3, he1_2⟩ := z59 C hC X hXsub hX2 hW1b i1 hi1X
                obtain ⟨he2_1, _, _⟩ := z59 C hC X hXsub hX2 hW1b i2 hi2X
                obtain ⟨hej_1, hej_4, _⟩ := z59 C hC X hXsub hX2 hW1b j hjX
                obtain ⟨ho_j, _, _, _, hej_2, hej_3, _, _⟩ := z62 C hC X hXsub hX2 j (mem_filter.mp hjR3).2
                have hd1j := z36 hC.2.1 hXsub hX2 hi1X hjX h1j
                have hd2j := z36 hC.2.1 hXsub hX2 hi2X hjX h2j
                have hd21 := z60 C hC X hXsub hX2 i2 i1 hi2X hi1X (by rw [(mem_filter.mp hi2R2).2]) (by rw [(mem_filter.mp hi1R2).2]) h12.symm
                have hdX1 := z35 hXsub hX2 i1
                have hdXj := z35 hXsub hX2 j
                have hnx_jX : C[(nX C X j).val]'(nX C X j).isLt ∈ X := (z32 hXsub hX2 j).2.2.1
                let ri1 : SR V := { x1 := C[i1.val]'i1.isLt, a := gE C i1, b := gR C X i1, x2 := C[(nX C X i1).val]'(nX C X i1).isLt, w := w }
                exact hnoHam (z56 C hC hcard_t3 hC6 ri1
                  (C[j.val]'j.isLt) (gE C j) (gM C j) (gR C X j) (C[(nX C X j).val]'(nX C X j).isLt)
                  wa wb hw hwa hwb hwa_ne hwb_ne hwab
                  he1_1 (he1_2 (mem_filter.mp hi1R2).2) he1_3 (hw_all _ hi1X).symm (hw_all _ (z32 hXsub hX2 i1).2.2.1)
                  hej_1 hej_2 hej_3 hej_4 (mem_filter.mp hj).2.1.symm (mem_filter.mp hj).2.2
                  ⟨fun e => Finset.disjoint_left.mp hd1j (hends i1 hi1S).1 (by dsimp only [ri1] at e; rw [← e, ho_j]; simp),
                   fun e => Finset.disjoint_left.mp hd1j (hends i1 hi1S).2.1 (by dsimp only [ri1] at e; rw [← e, ho_j]; simp),
                   fun e => Finset.disjoint_left.mp hd1j (hends i1 hi1S).1 (by dsimp only [ri1] at e; rw [← e, ho_j]; simp),
                   fun e => Finset.disjoint_left.mp hd1j (hends i1 hi1S).2.1 (by dsimp only [ri1] at e; rw [← e, ho_j]; simp),
                   fun e => Finset.disjoint_left.mp hd1j (hends i1 hi1S).1 (by dsimp only [ri1] at e; rw [← e, ho_j]; simp),
                   fun e => Finset.disjoint_left.mp hd1j (hends i1 hi1S).2.1 (by dsimp only [ri1] at e; rw [← e, ho_j]; simp),
                   fun e => Finset.disjoint_left.mp hdX1 (by dsimp only [ri1] at e; rw [e]; exact (hends i1 hi1S).1) hjX,
                   fun e => Finset.disjoint_left.mp hdX1 (by dsimp only [ri1] at e; rw [e]; exact (hends i1 hi1S).2.1) hjX,
                   fun e => Finset.disjoint_left.mp hdX1 (by dsimp only [ri1] at e; rw [e]; exact (hends i1 hi1S).1) hnx_jX,
                   fun e => Finset.disjoint_left.mp hdX1 (by dsimp only [ri1] at e; rw [e]; exact (hends i1 hi1S).2.1) hnx_jX⟩
                  (C[i2.val]'i2.isLt) (gE C i2) he2_1
                  ⟨hd21.2.2.2.2.1, hd21.2.2.2.2.2.1,
                   fun e => Finset.disjoint_left.mp hdXj (by rw [e, ho_j]; simp) hi2X,
                   fun e => Finset.disjoint_left.mp hdXj (by rw [e, ho_j]; simp) hi2X,
                   fun e => Finset.disjoint_left.mp hdXj (by rw [e, ho_j]; simp) hi2X,
                   hd21.1, hd21.2.1,
                   fun e => Finset.disjoint_left.mp hd2j (hends i2 hi2S).1 (by rw [e, ho_j]; simp),
                   fun e => Finset.disjoint_left.mp hd2j (hends i2 hi2S).1 (by rw [e, ho_j]; simp),
                   fun e => Finset.disjoint_left.mp hd2j (hends i2 hi2S).1 (by rw [e, ho_j]; simp)⟩
                  (Or.inr ⟨hba1, hab2, hwb_i2.symm⟩))
              have hc := card_le_card himg
              rw [card_image_of_injOn (hL_inj _), hUb_c] at hc; exact hc
          calc 2 * (R2.card - max 1 ub) ≤ 2 * (R2 \ Gj).card := by
                rw [card_sdiff_of_subset (show Gj ⊆ R2 from filter_subset _ _)]; omega
            _ = ∑ _i ∈ R2 \ Gj, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ i ∈ R2 \ Gj, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
                  (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := sum_le_sum fun i hi => by
                have hiR2 := (mem_sdiff.mp hi).1
                have hne4 : 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
                    (G.neighborFinset (gR C X i) ∩ oA C X j).card) ≠ 4 :=
                  fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiR2, h⟩)
                have hne_ij : i ≠ j := fun e => by subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hjR3).2; omega
                have hle := ((hbal_R2 i hiR2).2 j (mem_erase.mpr ⟨hne_ij.symm, hjS⟩)).1
                rw [(mem_filter.mp hjR3).2] at hle; omega
            _ ≤ _ := sum_le_sum_of_subset sdiff_subset
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hCa_le : Ca.card ≤ Sa.card := card_le_card (filter_subset _ _)
  have hno_both_cross : ∀ i ∈ R2, ∀ j ∈ R2, i ≠ j → ¬ (G.Adj (gE C i) (gR C X j) ∧ G.Adj (gR C X i) (gE C j)) := by
    rintro i hi j hj hij ⟨h1, h2⟩
    have hiS := (mem_filter.mp hi).1; have hjS := (mem_filter.mp hj).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    obtain ⟨he1, he3, he2⟩ := z59 C hC X hXsub hX2 hW1b i hiX
    obtain ⟨_, _, hej2⟩ := z59 C hC X hXsub hX2 hW1b j hjX
    have hd := z60 C hC X hXsub hX2 j i hjX hiX (by rw [(mem_filter.mp hj).2]) (by rw [(mem_filter.mp hi).2]) hij.symm
    let ri : SR V := { x1 := C[i.val]'i.isLt, a := gE C i, b := gR C X i, x2 := C[(nX C X i).val]'(nX C X i).isLt, w := w }
    obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ := z51 C hC (by omega) ri hw he1 (he2 (mem_filter.mp hi).2) he3
      (hw_all _ hiX).symm (hw_all _ (z32 hXsub hX2 i).2.2.1)
    have heD := hDedge (gE C j) (gR C X j) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1 (hej2 (mem_filter.mp hj).2)
    obtain ⟨P, hP, hPlen, hPhd, hPlast, hPmem⟩ := z48 D hD heD
    have hab : G.Adj (gE C i) (gR C X i) := z45 hC (he2 (mem_filter.mp hi).2)
    have ha_notP : gE C i ∉ P := fun h => by
      rcases (hDmem _).mp ((hPmem _).mp h) with e | ⟨_, hne, _⟩
      · dsimp only [ri] at e; exact hw (e ▸ z46 (he2 (mem_filter.mp hi).2))
      · exact hne rfl
    have hb_notP : gR C X i ∉ P := fun h => by
      rcases (hDmem _).mp ((hPmem _).mp h) with e | ⟨_, _, hne⟩
      · dsimp only [ri] at e; exact hw (e ▸ z47 (he2 (mem_filter.mp hi).2))
      · exact hne rfl
    let E := P ++ [gR C X i, gE C i]
    have hEcyc : SC G E := ⟨by simp [E, hPlen, hDlen]; omega,
      List.nodup_append.mpr ⟨hP.2.1, by simp [hab.ne.symm], fun z hz y hy heq => by
        subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl; exact hb_notP hz; exact ha_notP hz⟩,
      isChain_append_of_adj hP.2.2 (by simp [List.isChain_cons_cons, hab.symm]) hP.1 (by simp)
        (by rw [List.head_cons, hPlast]; exact h2.symm),
      by simp [E], by rw [List.getLast_append_of_ne_nil _ (by simp), List.head_append_of_ne_nil hP.1, hPhd]; simpa using h1⟩
    have := hCmax E hEcyc; simp [E, hPlen, hDlen] at this; omega
  have hzero_of_nc : ∀ i ∈ R2, ∀ j ∈ R2, i ≠ j →
      ¬ G.Adj (gE C i) (gR C X j) → ¬ G.Adj (gR C X i) (gE C j) →
      (G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card = 0 := by
    intro i hi j hj hij h1 h2
    have hiS := (mem_filter.mp hi).1; have hjS := (mem_filter.mp hj).1
    have hLL : ¬ G.Adj (gE C i) (gE C j) := hW2a i j hij (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2
    have hRR : ¬ G.Adj (gR C X i) (gR C X j) := by
      rw [hprev_eq i hiS, hprev_eq j hjS]
      exact hW2b (nX C X i) (nX C X j) (fun e => hij (z37 hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
        (z32 hXsub hX2 i).2.2.1 (z32 hXsub hX2 j).2.2.1
    have ho := (z61 C hC X hXsub hX2 j (mem_filter.mp hj).2).1
    have hA : G.neighborFinset (gE C i) ∩ oA C X j = ∅ := by
      rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hLL h; exact h1 h
    have hB : G.neighborFinset (gR C X i) ∩ oA C X j = ∅ := by
      rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact h2 h; exact hRR h
    rw [hA, hB]; simp
  have hCa_Sb_zero : ∀ i ∈ Ca, ∀ j ∈ Sb, i ≠ j →
      (G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card = 0 := by
    intro i hi j hj hij
    have hiSa := (mem_filter.mp hi).1; have hiR2 := (mem_filter.mp hiSa).1; have hjR2 := (mem_filter.mp hj).1
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hjR2).1).1).2
    obtain ⟨hej1, hej3, _⟩ := z59 C hC X hXsub hX2 hW1b j hjX
    refine hzero_of_nc i hiR2 j hjR2 hij (fun hab => ?_) (fun hba => ?_)
    · obtain ⟨k, hkE, hki⟩ := (mem_filter.mp hi).2.1
      have hkSa := (mem_erase.mp hkE).2; have hkR2 := (mem_filter.mp hkSa).1; have hki_ne := (mem_erase.mp hkE).1
      have hkj : k ≠ j := fun e => by subst e; exact hno_both_cross i hiR2 k hkR2 hij ⟨hab, hki.symm⟩
      have hdj_k := z60 C hC X hXsub hX2 j k hjX (mem_filter.mp (mem_filter.mp (mem_filter.mp hkR2).1).1).2
        (by rw [(mem_filter.mp hjR2).2]) (by rw [(mem_filter.mp hkR2).2]) hkj.symm
      have hdj_i := z60 C hC X hXsub hX2 j i hjX (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2
        (by rw [(mem_filter.mp hjR2).2]) (by rw [(mem_filter.mp hiR2).2]) hij.symm
      exact htwo_ins k hkR2 i hiR2 hki_ne hki (Or.inl hkSa) (gR C X j) (C[(nX C X j).val]'(nX C X j).isLt) hej3
        hdj_k.2.2.1 hdj_k.2.2.2.1 hdj_i.2.2.1 hdj_i.2.2.2.1
        hdj_k.2.2.2.2.2.2.1 hdj_k.2.2.2.2.2.2.2 hdj_i.2.2.2.2.2.2.1 hdj_i.2.2.2.2.2.2.2
        (Or.inl ⟨hab, (mem_filter.mp hj).2.2.symm⟩)
    · obtain ⟨l, hlE, hil⟩ := (mem_filter.mp hi).2.2
      have hlSa := (mem_erase.mp hlE).2; have hlR2 := (mem_filter.mp hlSa).1; have hli_ne := (mem_erase.mp hlE).1
      have hlj : l ≠ j := fun e => by subst e; exact hno_both_cross i hiR2 l hlR2 hij ⟨hil, hba⟩
      have hdj_i := z60 C hC X hXsub hX2 j i hjX (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2
        (by rw [(mem_filter.mp hjR2).2]) (by rw [(mem_filter.mp hiR2).2]) hij.symm
      have hdj_l := z60 C hC X hXsub hX2 j l hjX (mem_filter.mp (mem_filter.mp (mem_filter.mp hlR2).1).1).2
        (by rw [(mem_filter.mp hjR2).2]) (by rw [(mem_filter.mp hlR2).2]) hlj.symm
      exact htwo_ins i hiR2 l hlR2 hli_ne.symm hil (Or.inl hiSa) (C[j.val]'j.isLt) (gE C j) hej1
        hdj_i.2.2.2.2.1 hdj_i.2.2.2.2.2.1 hdj_l.2.2.2.2.1 hdj_l.2.2.2.2.2.1
        hdj_i.1 hdj_i.2.1 hdj_l.1 hdj_l.2.1
        (Or.inr (Or.inl ⟨hba, (mem_filter.mp hj).2.1.symm⟩))
  let U := Sa \ Ca
  let A1 := U.filter (fun i => ¬ ∃ k ∈ Sa.erase i, G.Adj (gE C k) (gR C X i))
  let B1 := U \ A1
  have hA1_ind : ∀ i ∈ A1, ∀ j ∈ A1, i ≠ j →
      (G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card = 0 := by
    intro i hi j hj hij
    have hiSa := (mem_sdiff.mp (mem_filter.mp hi).1).1; have hjSa := (mem_sdiff.mp (mem_filter.mp hj).1).1
    exact hzero_of_nc i (mem_filter.mp hiSa).1 j (mem_filter.mp hjSa).1 hij
      (fun h => (mem_filter.mp hj).2 ⟨i, mem_erase.mpr ⟨hij, hiSa⟩, h⟩)
      (fun h => (mem_filter.mp hi).2 ⟨j, mem_erase.mpr ⟨hij.symm, hjSa⟩, h.symm⟩)
  have hB1_ind : ∀ i ∈ B1, ∀ j ∈ B1, i ≠ j →
      (G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card = 0 := by
    intro i hi j hj hij
    have hiU := (mem_sdiff.mp hi).1; have hjU := (mem_sdiff.mp hj).1
    have hiSa := (mem_sdiff.mp hiU).1; have hjSa := (mem_sdiff.mp hjU).1
    have hi_in : ∃ k ∈ Sa.erase i, G.Adj (gE C k) (gR C X i) := by
      by_contra h; exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiU, h⟩)
    have hj_in : ∃ k ∈ Sa.erase j, G.Adj (gE C k) (gR C X j) := by
      by_contra h; exact (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hjU, h⟩)
    exact hzero_of_nc i (mem_filter.mp hiSa).1 j (mem_filter.mp hjSa).1 hij
      (fun h => (mem_sdiff.mp hiU).2 (mem_filter.mpr ⟨hiSa, hi_in, ⟨j, mem_erase.mpr ⟨hij.symm, hjSa⟩, h⟩⟩))
      (fun h => (mem_sdiff.mp hjU).2 (mem_filter.mpr ⟨hjSa, hj_in, ⟨i, mem_erase.mpr ⟨hij, hiSa⟩, h.symm⟩⟩))
  have hSb_Ca_zero : ∀ i ∈ Sb, ∀ j ∈ Ca, i ≠ j →
      (G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card = 0 := by
    intro i hi j hj hij
    have hsym := hCa_Sb_zero j hj i hi hij.symm
    have ho1 := (z61 C hC X hXsub hX2 i (mem_filter.mp (mem_filter.mp hi).1).2).1
    have ho2 := (z61 C hC X hXsub hX2 j (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).2).1
    have hA0 : G.neighborFinset (gE C j) ∩ oA C X i = ∅ := card_eq_zero.mp (by omega)
    have hB0 : G.neighborFinset (gR C X j) ∩ oA C X i = ∅ := card_eq_zero.mp (by omega)
    have h1' : G.neighborFinset (gE C i) ∩ oA C X j = ∅ := by
      rw [ho2]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩
      · exact notMem_empty (gE C i) (hA0 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, ho1 ▸ by simp⟩)
      · exact notMem_empty (gE C i) (hB0 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, ho1 ▸ by simp⟩)
    have h2' : G.neighborFinset (gR C X i) ∩ oA C X j = ∅ := by
      rw [ho2]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩
      · exact notMem_empty (gR C X i) (hA0 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, ho1 ▸ by simp⟩)
      · exact notMem_empty (gR C X i) (hB0 ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, ho1 ▸ by simp⟩)
    rw [h1', h2']; simp
  have hS_s1 := z72 R2 Sa Ca Sb Ha A1
    (fun i j => (G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)
    (filter_subset _ _) (filter_subset _ _) hdisj_Sa_Ha (filter_subset _ _) (filter_subset _ _) (filter_subset _ _)
    hA1_ind hB1_ind hCa_Sb_zero hSb_Ca_zero hHa_zero
  exact ⟨hSa_le, hR3Sa_le, hs1_tot, hs1_lb1, hs1_lb2, hs1_indiv, hR3L_rep, hCa_le, hS_s1⟩
private lemma z74 [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G) (htri : G.CliqueFree 3)
    (c : ℕ) (hcard : Fintype.card V = 3 * vertexConnectivity G + c)
    (C : List V) (hC : SC G C)
    (w w1 w2 : V) (hw : w ∉ C) (hw12_ne : w1 ≠ w2)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y) (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hW3 : ∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
      C[i1.val]'i1.isLt ∈ X →
      C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
      (∀ s, 1 ≤ s → s ≤ len →
        C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
      C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
      ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (hW'_eq : (univ \ C.toFinset).erase w = {w1, w2}) :
    ∀ i ∈ g2 C X,
      2 * (X.card - ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)) +
      2 * (2 - ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card)) +
      (∑ j ∈ gIS C X, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))) +
      (∑ j ∈ (gIS C X).erase i, ((gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
             (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤ 2 * c ∧
      (G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card ≤ 2 ∧
      Disjoint (G.neighborFinset (gE C i)) (G.neighborFinset (gR C X i)) ∧
      (∀ j ∈ (gIS C X).erase i,
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) ≤
          gL C X j + gL C X j % 2 ∧
        (2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) =
            gL C X j + gL C X j % 2 → gL C X j = 3 →
          (G.Adj (gE C i) (gE C j) ∨ G.Adj (gR C X i) (gE C j)) ∧
          (G.Adj (gE C i) (gR C X j) ∨ G.Adj (gR C X i) (gR C X j)))) := by
  let K := vertexConnectivity G
  let W' := (univ \ C.toFinset).erase w
  let IX_S := gIS C X
  let al := ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
  have hW'2 : W'.card = 2 := by dsimp only [W']; rw [hW'_eq, card_pair hw12_ne]
  intro i hiR2
  have hiS := (mem_filter.mp hiR2).1
  have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
  have hi2 : gL C X i = 2 := (mem_filter.mp hiR2).2
  obtain ⟨hdisj_ab, hXub, hWub, hseg_ub, h4K, htot⟩ :=
    z41 hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3 i hiX hi2
  change 4 * K ≤ 2 * ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card) +
    2 * ((G.neighborFinset (gE C i) ∩ W').card + (G.neighborFinset (gR C X i) ∩ W').card) + 4 +
    ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card) at h4K
  change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i, (2 * gL C X j - 2) =
    2 * (Fintype.card V - X.card) at htot
  change ∀ j ∈ IX_S.erase i, _ at hseg_ub
  change (G.neighborFinset (gE C i) ∩ W').card + (G.neighborFinset (gR C X i) ∩ W').card ≤ W'.card at hWub
  rw [hW'2] at htot hWub; dsimp only [W'] at hWub h4K; rw [hW'_eq] at hWub h4K
  have hauto_erase : ∑ j ∈ IX_S.erase i, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2)) = al := by
    have h := add_sum_erase IX_S (fun j => (2 * gL C X j - 2) - (gL C X j + gL C X j % 2)) hiS
    have h0 : (2 * gL C X i - 2) - (gL C X i + gL C X i % 2) = 0 := by rw [hi2]
    rw [h0, zero_add] at h; exact h
  have hsplit1 : ∑ j ∈ IX_S.erase i, (2 * gL C X j - 2) =
      al + ∑ j ∈ IX_S.erase i, (gL C X j + gL C X j % 2) := by
    rw [← hauto_erase, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by have := (mem_filter.mp (mem_erase.mp hj).2).2; omega
  have hsplit2 : (∑ j ∈ IX_S.erase i, ((gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
             (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
      ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
        (G.neighborFinset (gR C X i) ∩ oA C X j).card) =
      ∑ j ∈ IX_S.erase i, (gL C X j + gL C X j % 2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => Nat.sub_add_cancel (hseg_ub j hj).1
  dsimp only [K, IX_S] at h4K htot hsplit2; dsimp only [al, IX_S] at hsplit1
  exact ⟨by clear * - h4K htot hsplit1 hsplit2 hXub hWub hX_eq_K hcard; omega, hWub, hdisj_ab, hseg_ub⟩
private lemma z75 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : SC G C)
    (hCmax : ∀ D : List V, SC G D → D.length ≤ C.length)
    (w w1 w2 : V) (hw : w ∉ C)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G) (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cN C.length i.val]'(z18 (by have := i.isLt; omega)))
              (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cP C.length i.val]'(z17 (by have := i.isLt; omega)))
              (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))
    (c : ℕ)
    (hbal_R2 : ∀ i ∈ g2 C X,
      2 * (X.card - ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)) +
      2 * (2 - ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card)) +
      (∑ j ∈ gIS C X, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))) +
      (∑ j ∈ (gIS C X).erase i, ((gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
             (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤ 2 * c ∧
      (G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card ≤ 2 ∧
      Disjoint (G.neighborFinset (gE C i)) (G.neighborFinset (gR C X i)) ∧
      (∀ j ∈ (gIS C X).erase i,
        2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) ≤
          gL C X j + gL C X j % 2 ∧
        (2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card) =
            gL C X j + gL C X j % 2 → gL C X j = 3 →
          (G.Adj (gE C i) (gE C j) ∨ G.Adj (gR C X i) (gE C j)) ∧
          (G.Adj (gE C i) (gR C X j) ∨ G.Adj (gR C X i) (gR C X j)))))
    (hR2_ne : (g2 C X).Nonempty)
    (h2R4 : 2 * (g4 C X).card ≤ ∑ j ∈ gIS C X, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))) :
    let K := vertexConnectivity G
    let R2 := g2 C X
    let R3 := g3 C X
    let R4 := g4 C X
    let al := ∑ j ∈ gIS C X, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
    let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)
    let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card)
    let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card))
    let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
      (G.neighborFinset (gR C X i) ∩ oA C X j).card))
    (2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L ≤ 2 * eXS2 + 2 * eWS2 + 2 * c * R2.card) ∧
    (R3L + 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8) ≤ 4 * c * R2.card + 4 * eWS2) ∧
    (∃ mDg : ℕ, mDg ≤ 2 ∧ R2.card * mDg ≤ eWS2 ∧ al + 2 * (2 - mDg) ≤ 2 * c ∧
      2 * (R3.card + R4.card) + al + 4 * (2 - mDg) ≤ 4 * c) := by
  let K := vertexConnectivity G
  let IX_S := gIS C X
  let R2 := g2 C X
  let R3 := g3 C X
  let R4 := g4 C X
  let al := ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
  let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)
  let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card)
  let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
    (G.neighborFinset (gR C X i) ∩ oA C X j).card))
  let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
    (G.neighborFinset (gR C X i) ∩ oA C X j).card))
  have hw_all : ∀ x ∈ X, G.Adj w x := by
    have heq : G.neighborFinset w = X := eq_of_subset_of_card_le (hNsub w (mem_insert_self w Y))
      (hX_eq_K.symm ▸ connectivity_le_neighbor_card w)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have heXS2_bal : 2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L ≤
      2 * eXS2 + 2 * eWS2 + 2 * c * R2.card := by
    have hper : ∀ i ∈ R2,
        2 * K + 4 + al +
        (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
        (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤
        2 * ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card) +
        2 * ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card) + 2 * c := by
      intro i hi; obtain ⟨hb, hWub, _, _⟩ := hbal_R2 i hi
      have hsub : R2.erase i ∪ R3 ⊆ IX_S.erase i := union_subset (erase_subset_erase i (filter_subset _ _))
        (fun j hj => mem_erase.mpr ⟨fun e => by subst e; have a := (mem_filter.mp hi).2; have b := (mem_filter.mp hj).2; clear * - a b; omega,
          (mem_filter.mp hj).1⟩)
      have hd : Disjoint (R2.erase i) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (mem_filter.mp (mem_erase.mp h1).2).2; have b := (mem_filter.mp h2).2; clear * - a b; omega
      have hle : (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
          (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤
          ∑ j ∈ IX_S.erase i, ((gL C X j + gL C X j % 2) -
            2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
                 (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
        have h1 : ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card)) =
            ∑ j ∈ R2.erase i, ((gL C X j + gL C X j % 2) -
              2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
                   (G.neighborFinset (gR C X i) ∩ oA C X j).card)) :=
          sum_congr rfl fun j hj => by rw [(mem_filter.mp (mem_erase.mp hj).2).2]
        have h2 : ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card)) =
            ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
              2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
                   (G.neighborFinset (gR C X i) ∩ oA C X j).card)) :=
          sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
        rw [h1, h2, ← sum_union hd]; exact sum_le_sum_of_subset hsub
      dsimp only [IX_S] at hle; dsimp only [al, IX_S, K]; clear * - hb hWub hle hX_eq_K; omega
    calc 2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L
        = ∑ i ∈ R2, (2 * K + 4 + al +
            (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
              (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
            (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
              (G.neighborFinset (gR C X i) ∩ oA C X j).card)))) := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
            sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      _ ≤ ∑ i ∈ R2, (2 * ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card) +
            2 * ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card) + 2 * c) :=
          sum_le_sum hper
      _ = 2 * eXS2 + 2 * eWS2 + 2 * c * R2.card := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, smul_eq_mul]; ring
  have hsloss : R3L + 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8) ≤ 4 * c * R2.card + 4 * eWS2 := by
    have hper : ∀ i ∈ R2,
        (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
        2 * (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
        (2 * R3.card + 2 * al + 8) ≤
        4 * c + 4 * ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card) := by
      intro i hi; obtain ⟨hb, hWub, hdisj_i, hseg_i⟩ := hbal_R2 i hi
      have h3 := z44 htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2 (mem_filter.mp hi).2
        (hw_all _ (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2)
        (hw_all _ (z32 hXsub hX2 i).2.2.1) hseg_i hdisj_i
      change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)) +
        ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
          2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) at h3
      have hsub : R2.erase i ∪ R3 ⊆ IX_S.erase i := union_subset (erase_subset_erase i (filter_subset _ _))
        (fun j hj => mem_erase.mpr ⟨fun e => by subst e; have a := (mem_filter.mp hi).2; have b := (mem_filter.mp hj).2; clear * - a b; omega,
          (mem_filter.mp hj).1⟩)
      have hd : Disjoint (R2.erase i) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (mem_filter.mp (mem_erase.mp h1).2).2; have b := (mem_filter.mp h2).2; clear * - a b; omega
      have hsum_le : (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
          (∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
            2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card))) ≤
          ∑ j ∈ IX_S.erase i, ((gL C X j + gL C X j % 2) -
            2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) := by
        have h1 : ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card)) =
            ∑ j ∈ R2.erase i, ((gL C X j + gL C X j % 2) -
              2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) :=
          sum_congr rfl fun j hj => by rw [(mem_filter.mp (mem_erase.mp hj).2).2]
        rw [h1, ← sum_union hd]; exact sum_le_sum_of_subset hsub
      have hR3_eq : ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
          (G.neighborFinset (gR C X i) ∩ oA C X j).card)) =
          ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
            2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card + (G.neighborFinset (gR C X i) ∩ oA C X j).card)) :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hR3_eq]; dsimp only [IX_S] at hsum_le; dsimp only [al, IX_S]; clear * - hb hWub h3 hsum_le; omega
    calc R3L + 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8)
        = ∑ i ∈ R2, ((∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) +
          2 * (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
            (G.neighborFinset (gR C X i) ∩ oA C X j).card))) + (2 * R3.card + 2 * al + 8)) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ R2, (4 * c + 4 * ((G.neighborFinset (gE C i) ∩ {w1, w2}).card +
            (G.neighborFinset (gR C X i) ∩ {w1, w2}).card)) := sum_le_sum hper
      _ = 4 * c * R2.card + 4 * eWS2 := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]; ring
  obtain ⟨ig, higR2, hig_pig⟩ := z43 R2 hR2_ne
    (fun i => (G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card)
  let mDg := (G.neighborFinset (gE C ig) ∩ {w1, w2}).card + (G.neighborFinset (gR C X ig) ∩ {w1, w2}).card
  have hminDwG_le : mDg ≤ 2 := (hbal_R2 ig higR2).2.1
  have hminDwG_bal : al + 2 * (2 - mDg) ≤ 2 * c := by have h1 := (hbal_R2 ig higR2).1; dsimp only [al, IX_S]; clear * - h1; omega
  have hminDwG_r3 : 2 * (R3.card + R4.card) + al + 4 * (2 - mDg) ≤ 4 * c := by
    obtain ⟨hb, _, hdisj_g, hseg_g⟩ := hbal_R2 ig higR2
    have h3 := z44 htri C hC hCmax w hw X hXsub hX2 hW2a hW2b ig
      (mem_filter.mp (mem_filter.mp (mem_filter.mp higR2).1).1).2 (mem_filter.mp higR2).2
      (hw_all _ (mem_filter.mp (mem_filter.mp (mem_filter.mp higR2).1).1).2)
      (hw_all _ (z32 hXsub hX2 ig).2.2.1) hseg_g hdisj_g
    change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (gE C ig) ∩ X).card + (G.neighborFinset (gR C X ig) ∩ X).card)) +
      ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
        2 * ((G.neighborFinset (gE C ig) ∩ oA C X j).card + (G.neighborFinset (gR C X ig) ∩ oA C X j).card)) at h3
    have hR3_sub : R3 ⊆ IX_S.erase ig := fun j hj => mem_erase.mpr
      ⟨fun e => by subst e; have a := (mem_filter.mp higR2).2; have b := (mem_filter.mp hj).2; clear * - a b; omega, (mem_filter.mp hj).1⟩
    have hloss_le : ∑ j ∈ R3, ((gL C X j + gL C X j % 2) -
          2 * ((G.neighborFinset (gE C ig) ∩ oA C X j).card + (G.neighborFinset (gR C X ig) ∩ oA C X j).card)) ≤
        ∑ j ∈ IX_S.erase ig, ((gL C X j + gL C X j % 2) -
          2 * ((G.neighborFinset (gE C ig) ∩ oA C X j).card + (G.neighborFinset (gR C X ig) ∩ oA C X j).card)) :=
      sum_le_sum_of_subset hR3_sub
    dsimp only [IX_S] at hloss_le; dsimp only [al, IX_S, R4]; clear * - hb h3 hloss_le h2R4; omega
  exact ⟨heXS2_bal, hsloss, ⟨mDg, hminDwG_le, hig_pig, hminDwG_bal, hminDwG_r3⟩⟩
private lemma z76 [DecidableRel G.Adj]
    (hK15 : 15 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = 3 * vertexConnectivity G + 4)
    (C : List V) (hC : SC G C)
    (hCmax : ∀ D : List V, SC G D → D.length ≤ C.length)
    (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w w1 w2 : V) (hw : w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ w) (hw2_ne : w2 ≠ w) (hw12_ne : w1 ≠ w2)
    (hcard_t3 : C.length + 3 = Fintype.card V) (hC6 : 6 ≤ C.length)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y) (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G) (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cP C.length i.val]'(z17 (by have := i.isLt; omega)) ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cN C.length i.val]'(z18 (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cN C.length i.val]'(z18 (by have := i.isLt; omega)))
              (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cP C.length i.val]'(z17 (by have := i.isLt; omega)))
              (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cN C.length i.val]'(z18 (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cN C.length j.val]'(z18 (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cP C.length i.val]'(z17 (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cP C.length j.val]'(z17 (by have := j.isLt; omega))))))
    (hW3 : ∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
      C[i1.val]'i1.isLt ∈ X →
      C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∈ X →
      (∀ s, 1 ≤ s → s ≤ len →
        C[(i1.val + s) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X) →
      C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)) ∉ X ∪ Y →
      ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))) ∧
      ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega))) ∧
         G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (hW'_eq : (univ \ C.toFinset).erase w = {w1, w2})
    (heX_ub : (∑ u ∈ C.toFinset \ (X ∪ Y), (G.neighborFinset u ∩ X).card) +
      ((G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card) ≤ (X.card - Y.card) * vertexConnectivity G)
    (hDS : 2 * (Y.card + 1) * (X.card - Y.card) ≤ ∑ u ∈ C.toFinset \ (X ∪ Y), (G.neighborFinset u ∩ X).card)
    (heW_lb : 2 * vertexConnectivity G ≤
      ((G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card) +
      ((G.neighborFinset w1 ∩ (C.toFinset \ (X ∪ Y))).card + (G.neighborFinset w2 ∩ (C.toFinset \ (X ∪ Y))).card))
    (hr2 : 2 ≤ X.card - Y.card)
    (hn : X.card + Y.card + (C.toFinset \ (X ∪ Y)).card + 3 = 3 * vertexConnectivity G + 4)
    (hu_ord : X.card - (G.neighborFinset w1 ∩ X).card ≤ X.card - (G.neighborFinset w2 ∩ X).card) :
    False := by
  let K := vertexConnectivity G
  let W' := (univ \ C.toFinset).erase w
  let IX := gIX C X
  let IX_S := gIS C X
  let R2 := g2 C X
  let R3 := g3 C X
  let R4 := g4 C X
  let S := C.toFinset \ (X ∪ Y)
  have hK5 : 5 ≤ K := by clear * - hK15; omega
  obtain ⟨_, _, hIX_sum, _, _, _⟩ := z39 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  have hIX_eq : IX_S.card = X.card - Y.card := by clear * - hIX_sum; omega
  obtain ⟨hr_split, hs_split, hr4_zero, hr4_lb, hr4_odd_le, hal_eq, heven⟩ :=
    z64 C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  let r4S := ∑ j ∈ R4, gL C X j
  let r4O := (R4.filter (fun j => gL C X j % 2 = 1)).card
  let al := ∑ j ∈ IX_S, ((2 * gL C X j - 2) - (gL C X j + gL C X j % 2))
  change R2.card + R3.card + R4.card = IX_S.card at hr_split
  change 2 * R2.card + 3 * R3.card + r4S = S.card at hs_split
  change R4.card = 0 → r4S = 0 at hr4_zero
  change 4 * R4.card + r4O ≤ r4S at hr4_lb
  change r4O ≤ R4.card at hr4_odd_le
  change r4S - 2 * R4.card - r4O = al at hal_eq
  change (r4S + r4O) % 2 = 0 at heven
  have hr2_pos : 1 ≤ R2.card := by
    by_contra! h0
    have hR2_0 : R2.card = 0 := by omega
    have h3r : 3 * IX_S.card ≤ S.card := by clear * - hr_split hs_split hr4_lb hR2_0; omega
    have h2Y_K : 2 * (Y.card + 1) ≤ vertexConnectivity G := by
      have hmul : 2 * (Y.card + 1) * (X.card - Y.card) ≤ (X.card - Y.card) * vertexConnectivity G := by
        clear * - hDS heX_ub; omega
      have hpos : 0 < X.card - Y.card := by clear * - hr2; omega
      exact Nat.le_of_mul_le_mul_right (by rw [mul_comm (X.card - Y.card)] at hmul; exact hmul) hpos
    change X.card + Y.card + S.card + 3 = 3 * vertexConnectivity G + 4 at hn
    clear * - hX_eq_K hIX_sum hn h3r hr2 hIX_eq h2Y_K; omega
  have hR2_ne : R2.Nonempty := card_pos.mp hr2_pos
  have hw_deg : ∀ u ∈ ({w1, w2} : Finset V), K ≤ (G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ S).card := by
    intro u hu
    have hu_notC : u ∉ C := by rcases mem_insert.mp hu with rfl | h; exact hw1; rw [mem_singleton.mp h]; exact hw2
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) := by
      intro z hz
      by_cases hzC : z ∈ C.toFinset
      · by_cases hzX : z ∈ X
        · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
        · have hznotY : z ∉ Y := fun hy => hu_notC (List.mem_toFinset.mp (hXsub (hNsub z (mem_insert_of_mem hy)
            ((G.mem_neighborFinset z u).mpr ((G.mem_neighborFinset u z).mp hz).symm))))
          exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩)
      · exact (hdom u z hu_notC (fun h => hzC (List.mem_toFinset.mpr h)) ((G.mem_neighborFinset u z).mp hz)).elim
    exact (connectivity_le_neighbor_card u).trans ((card_le_card hsub).trans (card_union_le _ _))
  have hw1_deg : X.card ≤ (G.neighborFinset w1 ∩ X).card + (G.neighborFinset w1 ∩ S).card := by
    rw [hX_eq_K]; exact hw_deg w1 (mem_insert_self w1 {w2})
  have hw2_deg : X.card ≤ (G.neighborFinset w2 ∩ X).card + (G.neighborFinset w2 ∩ S).card := by
    rw [hX_eq_K]; exact hw_deg w2 (mem_insert_of_mem (mem_singleton_self w2))
  have hW'2 : W'.card = 2 := by dsimp only [W']; rw [hW'_eq, card_pair hw12_ne]
  have hbal_R2 := z74 hK5 htri 4 hcard C hC w w1 w2 hw hw12_ne X Y hXsub hYsub hdisjXY
    hwX hwY hNsub hX_eq_K hYiff hW1b hW3 hW'_eq
  have h2R4_al : 2 * R4.card ≤ al := by clear * - hr4_lb hr4_odd_le hal_eq; omega
  obtain ⟨heXS2_bal, hsloss, ⟨mDg, hminDwG_le, hig_pig, hminDwG_bal, hminDwG_r3⟩⟩ :=
    z75 htri C hC hCmax w w1 w2 hw X Y hXsub hNsub hX_eq_K hX2 hW2a hW2b 4 hbal_R2 hR2_ne h2R4_al
  let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
  let eXW := (G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card
  let eWS := (G.neighborFinset w1 ∩ S).card + (G.neighborFinset w2 ∩ S).card
  let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ X).card + (G.neighborFinset (gR C X i) ∩ X).card)
  let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (gE C i) ∩ {w1, w2}).card + (G.neighborFinset (gR C X i) ∩ {w1, w2}).card)
  let eMd := ∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ X).card
  let e3e := ∑ j ∈ R3, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)
  let e4e := ∑ j ∈ R4, ((G.neighborFinset (gE C j) ∩ X).card + (G.neighborFinset (gR C X j) ∩ X).card)
  let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
    (G.neighborFinset (gR C X i) ∩ oA C X j).card))
  let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (gE C i) ∩ oA C X j).card +
    (G.neighborFinset (gR C X i) ∩ oA C X j).card))
  let H1 := R2.filter (fun i => G.Adj w1 (gE C i) ∨ G.Adj w1 (gR C X i))
  let H2 := R2.filter (fun i => G.Adj w2 (gE C i) ∨ G.Adj w2 (gR C X i))
  let ov := (H1 ∩ H2).card
  let m13 := (R3.filter (fun j => G.Adj w1 (gM C j))).card
  let m23 := (R3.filter (fun j => G.Adj w2 (gM C j))).card
  let u1 := X.card - (G.neighborFinset w1 ∩ X).card
  let u2 := X.card - (G.neighborFinset w2 ∩ X).card
  let w31 := ∑ j ∈ R3, (G.neighborFinset w1 ∩ oA C X j).card
  let w32 := ∑ j ∈ R3, (G.neighborFinset w2 ∩ oA C X j).card
  obtain ⟨hH1_eq, h1_le2, _, h1_cap, h1_r3a, h1_r3b, h1_r40, _⟩ :=
    z67 htri C hC w w1 hw1 hw1_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
  obtain ⟨hH2_eq, h2_le2, _, h2_cap, h2_r3a, h2_r3b, h2_r40, _⟩ :=
    z67 htri C hC w w2 hw2 hw2_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
  obtain ⟨heXS_split, _, hM3_any, hmid_le_R3L, heXS_R3_bal⟩ :=
    z69 htri C hC w X Y hXsub hYsub hdisjXY hNsub hX2 hYiff hW1b hW2a hW2b hW3
  obtain ⟨hmBs_lb, hBs_grt, hH1_zero, hH2_zero, hS_H1, hS_H2, hS_H12, hH1_only, hH2_only, hH_ov, hR3L_H⟩ :=
    z71 htri C hC hCmax hnoHam w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne
      hcard_t3 (by clear * - hC6; omega) X Y hXsub hYsub hdisjXY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW'_eq 4 hbal_R2
  obtain ⟨hs1_le, hr3s1_le, hs1_tot, hs1_lb1, hs1_lb2, hs1_indiv, hR3L_rep1, hc1_le, hS_s1⟩ :=
    z73 htri C hC hCmax hnoHam w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne
      hcard_t3 hC6 X Y hXsub hYsub hdisjXY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2'
      hw1_deg hH1_zero 4 (fun i hi => ⟨(hbal_R2 i hi).1, (hbal_R2 i hi).2.2.2⟩)
  obtain ⟨hs2_le, hr3s2_le, hs2_tot, hs2_lb1, hs2_lb2, hs2_indiv, hR3L_rep2, hc2_le, hS_s2⟩ :=
    z73 htri C hC hCmax hnoHam w w2 w1 hw hw2 hw1 hw2_ne hw1_ne hw12_ne.symm
      hcard_t3 hC6 X Y hXsub hYsub hdisjXY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2'
      hw2_deg hH2_zero 4 (fun i hi => by
        have h := hbal_R2 i hi
        rw [pair_comm]; exact ⟨h.1, h.2.2.2⟩)
  have heWS2_eq : eWS2 = H1.card + H2.card := by
    have hswap : ∀ u : V, ∑ i ∈ R2, (G.neighborFinset u ∩ oA C X i).card =
        ∑ i ∈ R2, ((if G.Adj u (gE C i) then 1 else 0) + (if G.Adj u (gR C X i) then 1 else 0)) := by
      intro u; refine sum_congr rfl fun i hi => ?_
      have ho := (z61 C hC X hXsub hX2 i (mem_filter.mp hi).2).1
      have hne : gE C i ≠ gR C X i := (z61 C hC X hXsub hX2 i (mem_filter.mp hi).2).2.ne
      rw [ho, show G.neighborFinset u ∩ {gE C i, gR C X i} =
          ({gE C i, gR C X i} : Finset V).filter (fun z => G.Adj u z) by
        ext z; simp [G.mem_neighborFinset, and_comm]]
      rw [card_filter, sum_pair hne]
    have hsum_w : eWS2 = (∑ i ∈ R2, (G.neighborFinset w1 ∩ oA C X i).card) +
        (∑ i ∈ R2, (G.neighborFinset w2 ∩ oA C X i).card) := by
      rw [hswap w1, hswap w2, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hL : (G.neighborFinset (gE C i) ∩ {w1, w2}).card =
          (if G.Adj w1 (gE C i) then 1 else 0) + (if G.Adj w2 (gE C i) then 1 else 0) := by
        rw [show G.neighborFinset (gE C i) ∩ {w1, w2} = ({w1, w2} : Finset V).filter (fun z => G.Adj z (gE C i)) by
          ext z; simp [G.mem_neighborFinset, adj_comm, and_comm], card_filter, sum_pair hw12_ne]
      have hR : (G.neighborFinset (gR C X i) ∩ {w1, w2}).card =
          (if G.Adj w1 (gR C X i) then 1 else 0) + (if G.Adj w2 (gR C X i) then 1 else 0) := by
        rw [show G.neighborFinset (gR C X i) ∩ {w1, w2} = ({w1, w2} : Finset V).filter (fun z => G.Adj z (gR C X i)) by
          ext z; simp [G.mem_neighborFinset, adj_comm, and_comm], card_filter, sum_pair hw12_ne]
      rw [hL, hR]; omega
    rw [hsum_w, hswap w1, hswap w2]; change H1.card = _ at hH1_eq; change H2.card = _ at hH2_eq; rw [← hH1_eq, ← hH2_eq]
  change 2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L ≤ 2 * eXS2 + 2 * eWS2 + 8 * R2.card at heXS2_bal
  change R3L + 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8) ≤ 16 * R2.card + 4 * eWS2 at hsloss
  change R2.card * mDg ≤ eWS2 at hig_pig
  change al + 2 * (2 - mDg) ≤ 8 at hminDwG_bal
  change 2 * (R3.card + R4.card) + al + 4 * (2 - mDg) ≤ 16 at hminDwG_r3
  have hdisj34 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun j h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; clear * - a b; omega
  have hnonR2_ds : 2 * (Y.card + 1) * (R3.card + R4.card) ≤ e3e + e4e := by
    have h := z65 htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY
      hNsub hYiff hW1b hX2 (R3 ∪ R4) (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hdisj34, sum_union hdisj34] at h
    have h0 : X.card - vertexConnectivity G = 0 := by clear * - hX_eq_K; omega
    dsimp only at h; rw [h0, mul_zero, add_zero] at h; exact h
  have hM3_all : 2 * R3.card * K ≤ 2 * eMd + R3L + 4 * R3.card + 4 * R3.card * R3.card + R3.card * (r4S + r4O) := by
    have hm := hM3_any R3 Subset.rfl
    have hW_le : ∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ W').card ≤ 2 * R3.card := by
      calc ∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ W').card
          ≤ ∑ _j ∈ R3, W'.card := sum_le_sum fun j _ => card_le_card inter_subset_right
        _ = 2 * R3.card := by rw [sum_const, smul_eq_mul, hW'2]; ring
    change 2 * R3.card * K ≤ 2 * eMd + 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) +
      2 * (∑ j ∈ R3, (G.neighborFinset (gM C j) ∩ W').card) +
      4 * R3.card * R3.card + R3.card * (r4S + r4O) at hm
    change 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (gM C j) ∩ oA C X i).card) ≤ R3L at hmid_le_R3L
    clear * - hm hmid_le_R3L hW_le; omega
  have heXS_R3_bal' : 6 * R3.card * K + R3L ≤ 2 * (eMd + e3e) + 2 * (w31 + w32) +
      4 * R2.card * R3.card + 8 * R3.card * R3.card + R3.card * (3 * r4S - r4O) := by
    change 6 * R3.card * K + R3L ≤ 2 * (eMd + e3e) +
      2 * (∑ u ∈ W', ∑ j ∈ R3, (G.neighborFinset u ∩ oA C X j).card) +
      4 * R2.card * R3.card + 8 * R3.card * R3.card + R3.card * (3 * r4S - r4O) at heXS_R3_bal
    dsimp only [W'] at heXS_R3_bal; rwa [hW'_eq, sum_pair hw12_ne] at heXS_R3_bal
  have heXW_ub : eXW ≤ 2 * K := by
    have h1 : (G.neighborFinset w1 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    have h2 : (G.neighborFinset w2 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    clear * - h1 h2 hX_eq_K; omega
  have h2R4 : 2 * R4.card ≤ r4S := by clear * - hr4_lb; omega
  have hm1_le : m13 ≤ R3.card := card_le_card (filter_subset _ _)
  have hm2_le : m23 ≤ R3.card := card_le_card (filter_subset _ _)
  have h1_cap' : 2 * (G.neighborFinset w1 ∩ S).card ≤ 4 + 2 * m13 + r4S - 2 * R4.card + r4O := by
    change _ + _ + _ ≤ 2 at h1_le2
    change 2 * (G.neighborFinset w1 ∩ S).card ≤ 2 * (_ + _ + _) + 2 * m13 + r4S - 2 * R4.card + r4O at h1_cap
    clear * - h1_le2 h1_cap h2R4; omega
  have h2_cap' : 2 * (G.neighborFinset w2 ∩ S).card ≤ 4 + 2 * m23 + r4S - 2 * R4.card + r4O := by
    change _ + _ + _ ≤ 2 at h2_le2
    change 2 * (G.neighborFinset w2 ∩ S).card ≤ 2 * (_ + _ + _) + 2 * m23 + r4S - 2 * R4.card + r4O at h2_cap
    clear * - h2_le2 h2_cap h2R4; omega
  have heWS_cap : eWS ≤ 4 + 2 * R3.card + r4S - 2 * R4.card + r4O := by
    clear * - h1_cap' h2_cap' hm1_le hm2_le h2R4; omega
  have hu12 : u1 + u2 = 2 * K - eXW := by
    have h1 : (G.neighborFinset w1 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    have h2 : (G.neighborFinset w2 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    clear * - h1 h2 hX_eq_K; omega
  have hm1_lb : 2 * u1 ≤ 4 + 2 * m13 + r4S - 2 * R4.card + r4O := by
    clear * - hw1_deg h1_cap'; omega
  have hm2_lb : 2 * u2 ≤ 4 + 2 * m23 + r4S - 2 * R4.card + r4O := by
    clear * - hw2_deg h2_cap'; omega
  have hu2_cap : 2 * u2 ≤ 4 + 2 * R3.card + r4S - 2 * R4.card + r4O := by
    clear * - hm2_lb hm2_le h2R4; omega
  have he21_r40 : R4.card = 0 → m13 = R3.card → u1 ≤ R3.card + H1.card := fun hr40 hm => by
    have h := h1_r40 hr40 hm; change (G.neighborFinset w1 ∩ S).card ≤ R3.card + H1.card at h; clear * - h hw1_deg; omega
  have he22_r40 : R4.card = 0 → m23 = R3.card → u2 ≤ R3.card + H2.card := fun hr40 hm => by
    have h := h2_r40 hr40 hm; change (G.neighborFinset w2 ∩ S).card ≤ R3.card + H2.card at h; clear * - h hw2_deg; omega
  have hs2_indiv' : H1.card - ov < (R2.filter (fun i => G.Adj w2 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[(nX C X i).val]'(nX C X i).isLt))).card →
      min (2 * (R2.card - 1)) (2 * m13) + 4 + al ≤ 8 := by
    intro hlt; exact hs2_indiv (by rw [inter_comm]; exact hlt)
  exact z15 K Y.card IX_S.card S.card R2.card R3.card R4.card r4S r4O al
    eXS eXW eWS eWS2 H1.card H2.card ov mDg eXS2 eMd e3e e4e w31 w32 R3L S_R2
    _ u1 u2 m13 m23 _ _ _ _ _ _
    hK15 (by clear * - hr2 hIX_eq; omega) (by clear * - hIX_sum hX_eq_K; omega) hr2_pos
    hr_split hs_split hr4_zero hr4_lb hr4_odd_le hal_eq heven (by change X.card + Y.card + S.card + 3 = 3 * K + 4 at hn; clear * - hn hX_eq_K; omega)
    (by rwa [hIX_eq]) heXW_ub (by rwa [hIX_eq]) heXS_split hnonR2_ds heW_lb heWS_cap
    hu12 hu_ord hu2_cap (by change H1.card + _ + _ ≤ 2 at h1_le2; clear * - h1_le2; omega) (by change H2.card + _ + _ ≤ 2 at h2_le2; clear * - h2_le2; omega) heWS2_eq
    (card_le_card inter_subset_left) (card_le_card inter_subset_right)
    hm1_le hm1_lb hm2_le hm2_lb he21_r40 he22_r40 h1_r3a h1_r3b h2_r3a h2_r3b
    hminDwG_le hig_pig hminDwG_bal hminDwG_r3 (by dsimp only [K]; rw [← hX_eq_K]; exact hmBs_lb) hBs_grt
    hsloss heXS2_bal hM3_all heXS_R3_bal'
    hH1_only hH2_only hH_ov hR3L_H
    hs1_le hs2_le hr3s1_le hr3s2_le hs1_tot hs2_tot hs1_lb1 hs2_lb1 hs1_lb2 hs2_lb2
    hs1_indiv hs2_indiv' hR3L_rep1 hR3L_rep2 hS_H1 hS_H2 hS_H12 hc1_le hc2_le hS_s1 hS_s2
theorem hamiltonian_path_of_card_eq_three_mul_add_four_of_dom_ge_15 [DecidableRel G.Adj]
    (hG : G.Connected) (hK15 : 15 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = 3 * vertexConnectivity G + 4)
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length)
    (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  by_cases hK41 : 41 ≤ vertexConnectivity G
  · exact hamiltonian_path_of_card_eq_three_mul_add_four_of_dom_large hG hK41 ht htough htri hcard C hC hCge hCmax
  · have hK40 : vertexConnectivity G ≤ 40 := by omega
    have hK5 : 5 ≤ vertexConnectivity G := by omega
    exact OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.dom_sparse_3k_plus_c_of_killers
      hG hK5 ht htough htri 4 (Or.inr ⟨rfl, hK15, hK40⟩) hcard C hC hCge hCmax
      (fun k q r s r2 r3 r4 r4S r4O eXS eXW eWS al u r2w r3m r3h mBs
          eXS2 eMd eEn R3L S_R2 eMn =>
        z14 (vertexConnectivity G) k q r s r2 r3 r4 r4S r4O eXS eXW eWS al
          u r2w r3m r3h mBs eXS2 eMd eEn R3L S_R2 eMn hK15 hK40)
      (fun k q r s t r2 r3 r4 r4S r4O eXS eXW eWS al eWS2 mDg eXS2 eMd eNe R3L =>
        z12 (vertexConnectivity G) k q r s t r2 r3 r4 r4S r4O
          eXS eXW eWS al eWS2 mDg eXS2 eMd eNe R3L hK15 hK40)
      (fun _ hnoHam w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne hcard_t3 _
          X Y hXsub hYsub hdisjXY hwX hwY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW3 hW'_eq
          heX_ub hDS heW_lb hr2 hn => by
        have hC6 : 6 ≤ C.length := by omega
        by_cases hord : X.card - (G.neighborFinset w1 ∩ X).card ≤ X.card - (G.neighborFinset w2 ∩ X).card
        · exact z76 hK15 ht htri hcard C hC hCmax hdom hnoHam
            w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne hcard_t3 hC6
            X Y hXsub hYsub hdisjXY hwX hwY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW3 hW'_eq
            heX_ub hDS heW_lb hr2 hn hord
        · exact z76 hK15 ht htri hcard C hC hCmax hdom hnoHam
            w w2 w1 hw hw2 hw1 hw2_ne hw1_ne hw12_ne.symm hcard_t3 hC6
            X Y hXsub hYsub hdisjXY hwX hwY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW3
            (by rw [hW'_eq, pair_comm])
            (by linarith only [heX_ub]) hDS (by linarith only [heW_lb]) hr2 hn (by omega))
end
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 5 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (2 * vertexConnectivity G + 1) * G.indepNum + 2 * vertexConnectivity G + 1 ≤
      Fintype.card V * (vertexConnectivity G + 1) →
    Fintype.card V = 3 * vertexConnectivity G + 4 →
    vertexConnectivity G ≤ 9 →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))) →
    (∃ C : List V, 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
      (∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h)) ∧
      2 * vertexConnectivity G ≤ C.length ∧
      (∀ D : List V, 3 ≤ D.length → D.Nodup → D.IsChain G.Adj →
        (∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) → D.length ≤ C.length) ∧
      ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → Gᶜ.Connected → 10 ≤ vertexConnectivity G →
    vertexConnectivity G + 2 ≤ G.indepNum →
    largestInducedTreeSize G - 2 ≤ vertexConnectivity G →
    (∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card) →
    ¬ G.IsBipartite → G.CliqueFree 3 →
    (∀ u v : V, G.dist u v ≤ 3) →
    (2 * vertexConnectivity G + 1) * G.indepNum + 2 * vertexConnectivity G + 1 ≤
      Fintype.card V * (vertexConnectivity G + 1) →
    Fintype.card V = 3 * vertexConnectivity G + 4 →
    vertexConnectivity G ≤ 14 →
    (∃ c : Fin 5 → V, Function.Injective c ∧
      (∀ i : Fin 5, G.Adj (c i) (c (i + 1))) ∧
      (∀ i : Fin 5, ¬ G.Adj (c i) (c (i + 2)))) →
    (∃ C : List V, 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧
      (∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h)) ∧
      2 * vertexConnectivity G ≤ C.length ∧
      (∀ D : List V, 3 ≤ D.length → D.Nodup → D.IsChain G.Adj →
        (∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) → D.length ≤ C.length) ∧
      ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v) →
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian
theorem main : H1 → H2 →
    OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  classical
  intro hlo hmid V _ _ G hG hGc hk5 halpha ht htough hbi htri hdiam hds h3k4 _ hc5 hCex
  obtain ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩ := hCex
  have hCmax' : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length := fun D hD => hCmax D hD.1 hD.2.1 hD.2.2.1 hD.2.2.2
  by_cases hk15 : 15 ≤ vertexConnectivity G
  · exact hamiltonian_path_of_card_eq_three_mul_add_four_of_dom_ge_15 hG hk15 ht htough htri h3k4
      C ⟨hC1, hC2, hC3, hC4⟩ hCge hCmax' hdom
  · by_cases hk10 : 10 ≤ vertexConnectivity G
    · exact hmid G hG hGc hk10 halpha ht htough hbi htri hdiam hds h3k4 (by omega) hc5
        ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩
    · exact hlo G hG hGc hk5 halpha ht htough hbi htri hdiam hds h3k4 (by omega) hc5
        ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩
end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
