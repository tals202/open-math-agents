-- Credit: @tals202
/-
Copyright 2026 The Formal Conjectures Authors.
Direct proof of `H1` (`|V| = 3 * κ + 3, 5 ≤ κ ≤ 8`) in the dominating sparse 1-tough
regime of Written on the Wall II Conjecture 199, completing traceability for ALL `|V| = 3 * κ + 3`
with `κ ≥ 5` when combined with the parent reduction (`κ ≥ 9`).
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

namespace OMA.C199H1SmallProof

/- ### Pure Arithmetic Killers for `c = 3, t = 3, d = 0, 5 ≤ K ≤ 8` -/

private lemma t3_d0_filter_c3 (K r2 r3 r4 r4s r4o eXW eWS2 md mBstar S_R2 : ℤ)
    (hK5 : 5 ≤ K) (hr21 : 1 ≤ r2) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4)
    (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4) (hr4_lb : 4 * r4 + r4o ≤ r4s)
    (hr4_z : r4 = 0 → r4s = 0) (heven : (r4s + r4o) % 2 = 0)
    (hK_eq : K = r2 + 2 * r3 + r4s - r4)
    (_heXW0 : 0 ≤ eXW) (heXW_ub : eXW ≤ 2 * K)
    (heXW_lb : 2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o) ≤ eXW)
    (_heWS20 : 0 ≤ eWS2) (heWS2_4 : eWS2 ≤ 4)
    (hmd0 : 0 ≤ md) (hmd2 : md ≤ 2) (_hmd_mul : r2 * md ≤ eWS2)
    (hmd_bal : (r4s - 2 * r4 - r4o) + 2 * (2 - md) ≤ 6)
    (hmd_r3 : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) + 4 * (2 - md) ≤ 12)
    (hmBs0 : 0 ≤ mBstar) (hmBs_lb : r2 ≤ mBstar + (2 * K - eXW))
    (hBs_grt : 1 ≤ mBstar → 2 * mBstar * (4 + (r4s - 2 * r4 - r4o) + (r3 + r3 % 2)) + 2 * mBstar * mBstar ≤
        8 + 2 * mBstar * 8)
    (hS0 : 0 ≤ S_R2)
    (hsloss : 2 * S_R2 + r2 * (2 * r3 + 2 * (r4s - 2 * r4 - r4o) + 8) ≤ 12 * r2 + 4 * eWS2)
    (hDS : 2 * (r3 + r4s - 2 * r4 + 1) * (r2 + r3 + r4) + eXW ≤ (r2 + r3 + r4) * K)
    (hBM : 2 * r2 * K + 4 * r2 + r2 * (r4s - 2 * r4 - r4o) + S_R2 - 2 * eWS2 - 6 * r2 +
        2 * r3 * (K - 2 - 2 * r3) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4 + 1) * (r3 + r4) + 2 * eXW ≤ 2 * (r2 + r3 + r4) * K)
    (hBM0 : 2 * r2 * K + 4 * r2 + r2 * (r4s - 2 * r4 - r4o) + S_R2 - 2 * eWS2 - 6 * r2 +
        4 * (r3 + r4s - 2 * r4 + 1) * (r3 + r4) + 2 * eXW ≤ 2 * (r2 + r3 + r4) * K) :
    r4 = 0 ∧ r4s = 0 ∧ r4o = 0 ∧ r3 ≤ 2 ∧ K ≤ 8 := by
  subst hK_eq
  have hm_ub : 2 * (r2 + 2 * r3 + r4s - r4) - eXW ≤ 4 + 2 * r3 + r4s - 2 * r4 + r4o := by omega
  have hS_cap : r2 * (2 * r3 + 2 * (r4s - 2 * r4 - r4o) - 4) ≤ 4 * eWS2 := by linarith only [hsloss, hS0]
  have hr4_eq0 : r4 = 0 := by
    by_contra hne
    have hr4_c : r4 = 1 ∨ r4 = 2 ∨ r4 = 3 := by omega
    rcases hr4_c with rfl | rfl | rfl
    · -- r4 = 1: al >= 2, so 2*r3 + 2*al - 4 >= 2*r3 >= 0!
      have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
      rcases hr4o_c with rfl | rfl
      · have hr4s_c : r4s = 4 ∨ r4s = 6 ∨ r4s = 8 := by omega
        rcases hr4s_c with rfl | rfl | rfl
        · -- r4=1, r4o=0, r4s=4 (al=2, r3 <= 4, missW <= 6 + 2*r3)
          have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl | rfl
          · have hmBs_le : mBstar ≤ 3 := by
              by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
            have hr2_ub : r2 ≤ 9 := by omega
            nlinarith only [hDS, hBM0, hr21, hr2_ub, hK5, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 8 := by nlinarith only [hS_cap, heWS2_4]
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4]
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4]
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4]
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · -- r4=1, r4o=0, r4s=6 (al=4, r3 <= 3)
          have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hr30]
          have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl <;>
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · -- r4=1, r4o=0, r4s=8 (al=6, r3 <= 2, md = 2 => r2 <= 2)
          have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hr30]
          have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
          rcases hr3_c with rfl | rfl | rfl <;>
            nlinarith only [hDS, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
      · have hr4s_c : r4s = 5 ∨ r4s = 7 ∨ r4s = 9 := by omega
        rcases hr4s_c with rfl | rfl | rfl
        · -- r4=1, r4o=1, r4s=5 (al=2, r3 <= 4)
          have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl | rfl
          · have hmBs_le : mBstar ≤ 3 := by
              by_contra! h; have := hBs_grt (by omega); norm_num at this; nlinarith only [this, h]
            have hr2_ub : r2 ≤ 11 := by omega
            nlinarith only [hDS, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 8 := by nlinarith only [hS_cap, heWS2_4]
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4]
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4]
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
          · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4]
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hr30]
          have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl <;>
            nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
        · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hr30]
          have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
          rcases hr3_c with rfl | rfl | rfl <;>
            nlinarith only [hDS, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
    · -- r4 = 2: al >= 4 => 2*r3 + 2*al - 4 >= 4 => r2 <= 4!
      have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hr30, hr4_lb, hr4ole]
      nlinarith only [hDS, hBM0, hr21, hr2_ub, hr30, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
    · -- r4 = 3: al = 6, r3 <= 1, md = 2 => r2 <= 2
      have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hr30, hr4_lb, hr4ole]
      nlinarith only [hDS, hBM0, hr21, hr2_ub, hr30, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
  subst hr4_eq0
  obtain rfl : r4s = 0 := hr4_z rfl
  obtain rfl : r4o = 0 := by omega
  have hr3_le2 : r3 ≤ 2 := by
    by_contra! hgt
    have hr3_c : r3 = 3 ∨ r3 = 4 ∨ r3 = 5 ∨ r3 = 6 := by omega
    rcases hr3_c with rfl | rfl | rfl | rfl
    · have hr2_ub : r2 ≤ 8 := by nlinarith only [hS_cap, heWS2_4]
      nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
    · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4]
      nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
    · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4]
      nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
    · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4]
      nlinarith only [hDS, hBM, hBM0, hr21, hr2_ub, heXW_lb, heXW_ub, heWS2_4, hS0]
  have hK_le8 : r2 + 2 * r3 + 0 - 0 ≤ 8 := by
    have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
    rcases hr3_c with rfl | rfl | rfl
    · by_contra! hK9
      linarith only [hBM0, heXW_lb, heWS2_4, hS0, hK9]
    · by_contra! hK9
      have hr2_ge7 : 7 ≤ r2 := by omega
      nlinarith only [hBM, heXW_lb, heWS2_4, hS0, hr2_ge7]
    · by_contra! hK9
      have hr2_ge5 : 5 ≤ r2 := by omega
      nlinarith only [hBM, heXW_lb, heWS2_4, hS0, hr2_ge5]
  exact ⟨rfl, rfl, rfl, hr3_le2, hK_le8⟩

/-- Kills ALL `c = 3, t = 3, d = 0` with `r4 = 0, r3 ≤ 2, K ≤ 8` EXCEPT `(K ∈ {5, 6}, r3 = 0)`. -/
private lemma t3_d0_kill_c3 (K r2 r3 eXW eWS2 e2_w1 e2_w2 ov u1 u2 m1_r3 m2_r3 eWS_R3_1 eWS_R3_2 R3L S_R2 : ℤ)
    (hK5 : 5 ≤ K) (hK8 : K ≤ 8) (hr21 : 1 ≤ r2) (hr30 : 0 ≤ r3) (hr32 : r3 ≤ 2)
    (hK_eq : K = r2 + 2 * r3) (hnot56 : ¬ ((K = 5 ∨ K = 6) ∧ r3 = 0))
    (heXW_ub : eXW ≤ 2 * K) (hu12 : u1 + u2 = 2 * K - eXW) (hu10 : 0 ≤ u1) (hu12le : u1 ≤ u2)
    (hu2_cap : u2 ≤ 2 + r3)
    (he21_0 : 0 ≤ e2_w1) (he21_2 : e2_w1 ≤ 2) (he21_r2 : e2_w1 ≤ r2)
    (he22_0 : 0 ≤ e2_w2) (he22_2 : e2_w2 ≤ 2) (he22_r2 : e2_w2 ≤ r2)
    (heWS2_eq : eWS2 = e2_w1 + e2_w2)
    (hov0 : 0 ≤ ov) (hov1 : ov ≤ e2_w1) (hov2 : ov ≤ e2_w2) (hov_lb : e2_w1 + e2_w2 ≤ r2 + ov)
    (hm1_0 : 0 ≤ m1_r3) (hm1_le : m1_r3 ≤ r3) (hm1_lb : u1 ≤ 2 + m1_r3)
    (hm2_0 : 0 ≤ m2_r3) (hm2_le : m2_r3 ≤ r3) (hm2_lb : u2 ≤ 2 + m2_r3)
    (he21_r40 : m1_r3 = r3 → u1 ≤ r3 + e2_w1) (he22_r40 : m2_r3 = r3 → u2 ≤ r3 + e2_w2)
    (heR3_1a : eWS_R3_1 ≤ r3 + (2 - e2_w1)) (heR3_1b : eWS_R3_1 ≤ 3 * r3 - 2 * m1_r3)
    (heR3_2a : eWS_R3_2 ≤ r3 + (2 - e2_w2)) (heR3_2b : eWS_R3_2 ≤ 3 * r3 - 2 * m2_r3)
    (hR3L0 : 0 ≤ R3L) (hS0 : 0 ≤ S_R2)
    (hsloss : R3L + 2 * S_R2 + r2 * (2 * r3 + 8) ≤ 12 * r2 + 4 * eWS2)
    (hH1_only : ov < e2_w1 → 2 + 2 * max m1_r3 m2_r3 + (if e2_w1 = 2 then 2 else 0) ≤ 6)
    (hH2_only : ov < e2_w2 → 2 + 2 * max m1_r3 m2_r3 + (if e2_w2 = 2 then 2 else 0) ≤ 6)
    (hH_ov : 1 ≤ ov → 2 * max m1_r3 m2_r3 + (if e2_w1 = 2 ∨ e2_w2 = 2 then 2 else 0) ≤ 6)
    (hR3L_H : (e2_w1 + e2_w2 - ov) * (2 * max m1_r3 m2_r3) ≤ R3L)
    (hS_H1 : e2_w1 = 2 → 4 ≤ S_R2) (hS_H2 : e2_w2 = 2 → 4 ≤ S_R2)
    (hS_H12 : e2_w1 = 2 → e2_w2 = 2 → ov < 2 → 8 ≤ S_R2)
    (hBM : 2 * r2 * K + 4 * r2 + S_R2 - 2 * eWS2 - 6 * r2 +
        2 * r3 * (K - 2 - 2 * r3) + 4 * (r3 + 1) * r3 + 2 * eXW ≤ 2 * (r2 + r3) * K)
    (hBM_R3L : 2 * r2 * K + 4 * r2 + S_R2 + R3L - 2 * eWS2 - 6 * r2 +
        4 * (r3 + 1) * r3 + 2 * eXW ≤ 2 * (r2 + r3) * K)
    (hBM_R3base : 2 * r2 * K + 4 * r2 + S_R2 + R3L - 2 * eWS2 - 6 * r2 +
        (6 * r3 * K + R3L - 2 * (eWS_R3_1 + eWS_R3_2) - 4 * r2 * r3 - 8 * r3 * r3) +
        2 * eXW ≤ 2 * (r2 + r3) * K) :
    False := by
  subst hK_eq
  have heXW_eq : eXW = 2 * (r2 + 2 * r3) - u1 - u2 := by omega
  subst heXW_eq
  have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
  rcases hr3_c with rfl | rfl | rfl
  · -- r3 = 0: K = r2 in {7, 8}!
    ring_nf at hBM hBM_R3L hBM_R3base
    have hK7 : 7 ≤ r2 := by omega
    obtain rfl : m1_r3 = 0 := by omega
    obtain rfl : m2_r3 = 0 := by omega
    have hu1_le : u1 ≤ e2_w1 := by have := he21_r40 rfl; omega
    have hu2_le : u2 ≤ e2_w2 := by have := he22_r40 rfl; omega
    have he4 : eWS2 = 4 := by omega
    have hS4 : 4 ≤ S_R2 := hS_H1 (by omega)
    omega
  · -- r3 = 1: K = r2 + 2, K in {5, 6, 7, 8}, r2 in {3, 4, 5, 6}
    ring_nf at hBM hBM_R3L hBM_R3base
    have hm_c : (m1_r3 = 0 ∧ m2_r3 = 0) ∨ (m1_r3 = 0 ∧ m2_r3 = 1) ∨ (m1_r3 = 1 ∧ m2_r3 = 1) ∨ (m1_r3 = 1 ∧ m2_r3 = 0) := by omega
    rcases hm_c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have he3 : 3 ≤ eWS2 := by omega
      have hS4 : 4 ≤ S_R2 := by
        by_cases h1 : e2_w1 = 2
        · exact hS_H1 h1
        · exact hS_H2 (by omega)
      omega
    · have hu2_e : u2 ≤ 1 + e2_w2 := he22_r40 rfl
      have hR3_lb : 2 * (e2_w1 + e2_w2 - ov) ≤ R3L := by
        have h := hR3L_H; simp only [show max (0 : ℤ) 1 = 1 by decide] at h; linarith only [h]
      by_cases hw2 : e2_w2 = 2
      · have hS4 : 4 ≤ S_R2 := hS_H2 hw2
        omega
      · have he3 : 3 ≤ eWS2 := by omega
        have hS4 : 4 ≤ S_R2 := hS_H1 (by omega)
        omega
    · have hu1_e : u1 ≤ 1 + e2_w1 := he21_r40 rfl
      have hu2_e : u2 ≤ 1 + e2_w2 := he22_r40 rfl
      have hR3_lb : 2 * (e2_w1 + e2_w2 - ov) ≤ R3L := by
        have h := hR3L_H; simp only [show max (1 : ℤ) 1 = 1 by decide] at h; linarith only [h]
      by_cases h1 : e2_w1 = 2
      · have hS4 : 4 ≤ S_R2 := hS_H1 h1
        by_cases h2 : e2_w2 = 2
        · by_cases hov2' : ov < 2
          · have hS8 : 8 ≤ S_R2 := hS_H12 h1 h2 hov2'
            omega
          · omega
        · omega
      · by_cases h2 : e2_w2 = 2
        · have hS4 : 4 ≤ S_R2 := hS_H2 h2
          omega
        · omega
    · have he3 : 3 ≤ eWS2 := by omega
      have hS4 : 4 ≤ S_R2 := by
        by_cases h1 : e2_w1 = 2
        · exact hS_H1 h1
        · exact hS_H2 (by omega)
      omega
  · -- r3 = 2: K = r2 + 4
    ring_nf at hBM hBM_R3L hBM_R3base
    by_cases hu2_4 : u2 = 4
    · obtain rfl : m2_r3 = 2 := by omega
      have he2 : e2_w2 = 2 := by have := he22_r40 rfl; omega
      have hS4 : 4 ≤ S_R2 := hS_H2 he2
      have hmax : max m1_r3 2 = 2 := by omega
      have hov_eq2 : ov = 2 := by
        by_contra hne; have := hH2_only (by omega); rw [hmax, he2] at this; simp at this
      have hR3_8 : 8 ≤ R3L := by
        have := hR3L_H; rw [hmax] at this; nlinarith only [this, hov_eq2, he2, hov1]
      omega
    · have he3 : 3 ≤ eWS2 := by omega
      have hS4 : 4 ≤ S_R2 := by
        by_cases h1 : e2_w1 = 2
        · exact hS_H1 h1
        · exact hS_H2 (by omega)
      omega


private lemma p1_t3_d0_kill_c3
    (K q r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al eWS2 minDwG
      eXS2 eXS_mid eXS_R3_ends eXS_R4_ends R3L S_R2
      mBstar e2_w1 e2_w2 ov u1 u2 m1_r3 m2_r3 eWS_R3_1 eWS_R3_2 : ℕ)
    (hK5 : 5 ≤ K) (hnot56 : ¬ ((K = 5 ∨ K = 6) ∧ r = K ∧ r2 = K))
    (hr2_pos : 1 ≤ r2) (_hr2 : 2 ≤ r) (hrq : r + q = K)
    (hr_split : r2 + r3 + r4 = r) (hs_split : 2 * r2 + 3 * r3 + r4_sum = s)
    (hr4_zero : r4 = 0 → r4_sum = 0) (hr4_lb : 4 * r4 + r4_odd ≤ r4_sum) (hr4_odd_le : r4_odd ≤ r4)
    (hal_eq : r4_sum - 2 * r4 - r4_odd = al) (heven : (r4_sum + r4_odd) % 2 = 0)
    (hn : K + q + s + 3 = 3 * K + 3)
    (heX_ub : eXS + eXW ≤ r * K) (hDS : 2 * (q + 1) * r ≤ eXS)
    (heXS_split : eXS2 + eXS_mid + eXS_R3_ends + eXS_R4_ends ≤ eXS)
    (hnonR2_ds : 2 * (q + 1) * (r3 + r4) ≤ eXS_R3_ends + eXS_R4_ends)
    (heW_lb : 2 * K ≤ eXW + eWS) (heXW_ub : eXW ≤ 2 * K)
    (heWS_cap : eWS ≤ 4 + 2 * r3 + r4_sum - 2 * r4 + r4_odd)
    (heWS2_eq : eWS2 = e2_w1 + e2_w2)
    (he21_2 : e2_w1 ≤ 2) (he21_r2 : e2_w1 ≤ r2) (he22_2 : e2_w2 ≤ 2) (he22_r2 : e2_w2 ≤ r2)
    (hov1 : ov ≤ e2_w1) (hov2 : ov ≤ e2_w2) (hov_lb : e2_w1 + e2_w2 ≤ r2 + ov)
    (hminDwG_le : minDwG ≤ 2) (hminDwG_mul : r2 * minDwG ≤ eWS2)
    (hminDwG_bal : al + 2 * (2 - minDwG) ≤ 6)
    (hminDwG_r3 : 2 * (r3 + r4) + al + 4 * (2 - minDwG) ≤ 12)
    (hsloss : R3L + 2 * S_R2 + r2 * (2 * r3 + 2 * al + 8) ≤ 12 * r2 + 4 * eWS2)
    (heXS2_bal : 2 * r2 * K + 4 * r2 + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + 2 * eWS2 + 6 * r2)
    (hM3 : 2 * r3 * K ≤ 2 * eXS_mid + R3L + 4 * r3 + 4 * r3 * r3 + r3 * (r4_sum + r4_odd))
    (heXS_R3_bal : 6 * r3 * K + R3L ≤ 2 * (eXS_mid + eXS_R3_ends) + 2 * (eWS_R3_1 + eWS_R3_2) +
        4 * r2 * r3 + 8 * r3 * r3 + r3 * (3 * r4_sum - r4_odd))
    (hmBstar_lb : r2 ≤ mBstar + (2 * K - eXW))
    (hBs_grt : 1 ≤ mBstar → 2 * mBstar * (4 + al + (r3 + r3 % 2)) + 2 * mBstar * mBstar ≤
        8 + 2 * mBstar * 8)
    (hu12 : u1 + u2 = 2 * K - eXW) (hu1_le_u2 : u1 ≤ u2)
    (hu2_cap : 2 * u2 ≤ 4 + 2 * r3 + r4_sum - 2 * r4 + r4_odd)
    (hm1_le : m1_r3 ≤ r3) (hm1_lb : 2 * u1 ≤ 4 + 2 * m1_r3 + r4_sum - 2 * r4 + r4_odd)
    (hm2_le : m2_r3 ≤ r3) (hm2_lb : 2 * u2 ≤ 4 + 2 * m2_r3 + r4_sum - 2 * r4 + r4_odd)
    (he21_r40 : r4 = 0 → m1_r3 = r3 → u1 ≤ r3 + e2_w1)
    (he22_r40 : r4 = 0 → m2_r3 = r3 → u2 ≤ r3 + e2_w2)
    (heR3_1a : eWS_R3_1 ≤ r3 + (2 - e2_w1)) (heR3_1b : eWS_R3_1 + 2 * m1_r3 ≤ 3 * r3)
    (heR3_2a : eWS_R3_2 ≤ r3 + (2 - e2_w2)) (heR3_2b : eWS_R3_2 + 2 * m2_r3 ≤ 3 * r3)
    (hH1_only : ov < e2_w1 → 2 + al + 2 * max m1_r3 m2_r3 + (if e2_w1 = 2 then 2 else 0) ≤ 6)
    (hH2_only : ov < e2_w2 → 2 + al + 2 * max m1_r3 m2_r3 + (if e2_w2 = 2 then 2 else 0) ≤ 6)
    (hH_ov : 1 ≤ ov → al + 2 * max m1_r3 m2_r3 + (if e2_w1 = 2 ∨ e2_w2 = 2 then 2 else 0) ≤ 6)
    (hR3L_H : (e2_w1 + e2_w2 - ov) * (2 * max m1_r3 m2_r3) ≤ R3L)
    (hS_H1 : e2_w1 = 2 → 4 ≤ S_R2) (hS_H2 : e2_w2 = 2 → 4 ≤ S_R2)
    (hS_H12 : e2_w1 = 2 → e2_w2 = 2 → ov < 2 → 8 ≤ S_R2) :
    False := by
  have hr_splitZ : (r : ℤ) = (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) := by exact_mod_cast hr_split.symm
  have hs_splitZ : 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4_sum : ℤ) = (s : ℤ) := by exact_mod_cast hs_split
  have hrqZ : (r : ℤ) + (q : ℤ) = (K : ℤ) := by exact_mod_cast hrq
  have hnZ : (K : ℤ) + (q : ℤ) + (s : ℤ) + 3 = 3 * (K : ℤ) + 3 := by exact_mod_cast hn
  have hr4_lbZ : 4 * (r4 : ℤ) + (r4_odd : ℤ) ≤ (r4_sum : ℤ) := by exact_mod_cast hr4_lb
  have hr4_oddZ : (r4_odd : ℤ) ≤ (r4 : ℤ) := by exact_mod_cast hr4_odd_le
  have hal_eqZ : (al : ℤ) = (r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ) := by
    have hle : 2 * r4 + r4_odd ≤ r4_sum := by linarith only [hr4_lb]
    have h1 : r4_sum - 2 * r4 - r4_odd + (2 * r4 + r4_odd) = r4_sum := by
      rw [Nat.sub_sub]; exact Nat.sub_add_cancel hle
    have h2 : (al : ℤ) + (2 * (r4 : ℤ) + (r4_odd : ℤ)) = (r4_sum : ℤ) := by
      rw [← hal_eq]; exact_mod_cast h1
    linarith only [h2]
  have hK_eq : (K : ℤ) = (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4 : ℤ) := by
    linarith only [hnZ, hrqZ, hs_splitZ, hr_splitZ]
  have hq_eq : (q : ℤ) = (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) := by
    linarith only [hrqZ, hK_eq, hr_splitZ]
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) := by exact_mod_cast heX_ub
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast hDS
  have hDS_c : 2 * ((q : ℤ) + 1) * (r : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) := by linarith only [hDSZ, heX_ubZ]
  have heXS_sZ : (eXS2 : ℤ) + (eXS_mid : ℤ) + (eXS_R3_ends : ℤ) + (eXS_R4_ends : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
  have hnonR2_dsZ : 2 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eXS_R3_ends : ℤ) + (eXS_R4_ends : ℤ) := by exact_mod_cast hnonR2_ds
  have heW_lbZ : 2 * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by exact_mod_cast heW_lb
  have heXW_ubZ : (eXW : ℤ) ≤ 2 * (K : ℤ) := by exact_mod_cast heXW_ub
  have hmiss_cast : ((2 * K - eXW : ℕ) : ℤ) = 2 * (K : ℤ) - (eXW : ℤ) := by
    rw [Int.ofNat_sub heXW_ub]; push_cast; rfl
  have heWS_capZ : (eWS : ℤ) ≤ 4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ) := by
    have h := Int.ofNat_le.mpr heWS_cap
    have hle : 2 * r4 ≤ 4 + 2 * r3 + r4_sum := by linarith only [hr4_lb]
    rw [Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have heXW_lbZ : 2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ)) ≤ (eXW : ℤ) := by
    linarith only [heW_lbZ, heWS_capZ]
  have heXS2_Z : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) ≤
      2 * (eXS2 : ℤ) + 2 * (eWS2 : ℤ) + 6 * (r2 : ℤ) := by exact_mod_cast heXS2_bal
  have hM3Z : 2 * (r3 : ℤ) * ((K : ℤ) - 2 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
      2 * (eXS_mid : ℤ) + (R3L : ℤ) := by
    have h := Int.ofNat_le.mpr hM3; push_cast at h; linarith only [h]
  have hBM : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 2 * (eWS2 : ℤ) -
      6 * (r2 : ℤ) + 2 * (r3 : ℤ) * ((K : ℤ) - 2 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) +
      4 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) + 2 * (eXW : ℤ) ≤ 2 * (r : ℤ) * (K : ℤ) := by
    linarith only [heXS2_Z, hM3Z, hnonR2_dsZ, heXS_sZ, heX_ubZ]
  have hBM_R3L : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) - 2 * (eWS2 : ℤ) -
      6 * (r2 : ℤ) + 4 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) + 2 * (eXW : ℤ) ≤ 2 * (r : ℤ) * (K : ℤ) := by
    have hm0 : (0 : ℤ) ≤ (eXS_mid : ℤ) := by positivity
    linarith only [heXS2_Z, hm0, hnonR2_dsZ, heXS_sZ, heX_ubZ]
  have hBM0 : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 2 * (eWS2 : ℤ) -
      6 * (r2 : ℤ) + 4 * ((q : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) + 2 * (eXW : ℤ) ≤ 2 * (r : ℤ) * (K : ℤ) := by
    have hR0 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
    linarith only [hBM_R3L, hR0]
  have heWS2_eqZ : (eWS2 : ℤ) = (e2_w1 : ℤ) + (e2_w2 : ℤ) := by exact_mod_cast heWS2_eq
  have heWS2_4Z : (eWS2 : ℤ) ≤ 4 := by
    have h1 : (e2_w1 : ℤ) ≤ 2 := by exact_mod_cast he21_2
    have h2 : (e2_w2 : ℤ) ≤ 2 := by exact_mod_cast he22_2
    linarith only [heWS2_eqZ, h1, h2]
  have hmd_balZ : (al : ℤ) + 2 * (2 - (minDwG : ℤ)) ≤ 6 := by
    have h := Int.ofNat_le.mpr hminDwG_bal; push_cast [hminDwG_le] at h; exact h
  have hmd_r3Z : 2 * ((r3 : ℤ) + (r4 : ℤ)) + (al : ℤ) + 4 * (2 - (minDwG : ℤ)) ≤ 12 := by
    have h := Int.ofNat_le.mpr hminDwG_r3; push_cast [hminDwG_le] at h; exact h
  have hslossZ : (R3L : ℤ) + 2 * (S_R2 : ℤ) + (r2 : ℤ) * (2 * (r3 : ℤ) + 2 * (al : ℤ) + 8) ≤
      12 * (r2 : ℤ) + 4 * (eWS2 : ℤ) := by exact_mod_cast hsloss
  have hu12Z : (u1 : ℤ) + (u2 : ℤ) = 2 * (K : ℤ) - (eXW : ℤ) := by
    have h : ((u1 + u2 : ℕ) : ℤ) = ((2 * K - eXW : ℕ) : ℤ) := congrArg _ hu12
    push_cast at h; rwa [hmiss_cast] at h
  have hu2_capZ : 2 * (u2 : ℤ) ≤ 4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ) := by
    have h := Int.ofNat_le.mpr hu2_cap
    have hle : 2 * r4 ≤ 4 + 2 * r3 + r4_sum := by linarith only [hr4_lb]
    rw [Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hm1_lbZ : 2 * (u1 : ℤ) ≤ 4 + 2 * (m1_r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ) := by
    have h := Int.ofNat_le.mpr hm1_lb
    have hle : 2 * r4 ≤ 4 + 2 * m1_r3 + r4_sum := by linarith only [hr4_lb]
    rw [Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hm2_lbZ : 2 * (u2 : ℤ) ≤ 4 + 2 * (m2_r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ) := by
    have h := Int.ofNat_le.mpr hm2_lb
    have hle : 2 * r4 ≤ 4 + 2 * m2_r3 + r4_sum := by linarith only [hr4_lb]
    rw [Nat.cast_add, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hR3_H_Z : ((e2_w1 : ℤ) + (e2_w2 : ℤ) - (ov : ℤ)) * (2 * max (m1_r3 : ℤ) (m2_r3 : ℤ)) ≤ (R3L : ℤ) := by
    have h := Int.ofNat_le.mpr hR3L_H
    have hle : ov ≤ e2_w1 + e2_w2 := by linarith only [hov1]
    rw [Nat.cast_mul, Int.ofNat_sub hle] at h; push_cast at h; exact h
  have hBM_R3base : r4 = 0 → 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) - 2 * (eWS2 : ℤ) -
      6 * (r2 : ℤ) +
      (6 * (r3 : ℤ) * (K : ℤ) + (R3L : ℤ) - 2 * ((eWS_R3_1 : ℤ) + (eWS_R3_2 : ℤ)) - 4 * (r2 : ℤ) * (r3 : ℤ) -
        8 * (r3 : ℤ) * (r3 : ℤ)) + 2 * (eXW : ℤ) ≤ 2 * ((r2 : ℤ) + (r3 : ℤ)) * (K : ℤ) := by
    intro hr40
    have hr4s0 : r4_sum = 0 := hr4_zero hr40
    have hr4o0 : r4_odd = 0 := Nat.eq_zero_of_le_zero (hr40 ▸ hr4_odd_le)
    have hR3Z : 6 * (r3 : ℤ) * (K : ℤ) + (R3L : ℤ) ≤ 2 * ((eXS_mid : ℤ) + (eXS_R3_ends : ℤ)) +
        2 * ((eWS_R3_1 : ℤ) + (eWS_R3_2 : ℤ)) + 4 * (r2 : ℤ) * (r3 : ℤ) + 8 * (r3 : ℤ) * (r3 : ℤ) := by
      have h := Int.ofNat_le.mpr heXS_R3_bal
      rw [hr4s0, hr4o0] at h; push_cast at h; linarith only [h]
    have hal0 : (al : ℤ) = 0 := by
      have : (r4 : ℤ) = 0 := by exact_mod_cast hr40
      have : (r4_sum : ℤ) = 0 := by exact_mod_cast hr4s0
      have : (r4_odd : ℤ) = 0 := by exact_mod_cast hr4o0
      linarith only [hal_eqZ, ‹(r4 : ℤ) = 0›, ‹(r4_sum : ℤ) = 0›, ‹(r4_odd : ℤ) = 0›]
    have hr_sub : (r : ℤ) = (r2 : ℤ) + (r3 : ℤ) := by
      have : (r4 : ℤ) = 0 := by exact_mod_cast hr40
      linarith only [hr_splitZ, this]
    have he40 : (0 : ℤ) ≤ (eXS_R4_ends : ℤ) := by positivity
    rw [hal0] at heXS2_Z; rw [hr_sub] at heX_ubZ
    linarith only [heXS2_Z, hR3Z, heXS_sZ, heX_ubZ, he40]
  have hmBs_lbZ : (r2 : ℤ) ≤ (mBstar : ℤ) + (2 * (K : ℤ) - (eXW : ℤ)) := by
    have h := Int.ofNat_le.mpr hmBstar_lb; push_cast at h; rwa [hmiss_cast] at h
  have heR3_1aZ : (eWS_R3_1 : ℤ) ≤ (r3 : ℤ) + (2 - (e2_w1 : ℤ)) := by
    have h := Int.ofNat_le.mpr heR3_1a; rw [Nat.cast_add, Int.ofNat_sub he21_2] at h; push_cast at h; exact h
  have heR3_1bZ : (eWS_R3_1 : ℤ) ≤ 3 * (r3 : ℤ) - 2 * (m1_r3 : ℤ) := by
    have h : (eWS_R3_1 : ℤ) + 2 * (m1_r3 : ℤ) ≤ 3 * (r3 : ℤ) := by exact_mod_cast heR3_1b
    linarith only [h]
  have heR3_2aZ : (eWS_R3_2 : ℤ) ≤ (r3 : ℤ) + (2 - (e2_w2 : ℤ)) := by
    have h := Int.ofNat_le.mpr heR3_2a; rw [Nat.cast_add, Int.ofNat_sub he22_2] at h; push_cast at h; exact h
  have heR3_2bZ : (eWS_R3_2 : ℤ) ≤ 3 * (r3 : ℤ) - 2 * (m2_r3 : ℤ) := by
    have h : (eWS_R3_2 : ℤ) + 2 * (m2_r3 : ℤ) ≤ 3 * (r3 : ℤ) := by exact_mod_cast heR3_2b
    linarith only [h]
  rw [hq_eq, hr_splitZ] at hDS_c hBM hBM_R3L hBM0
  rw [hal_eqZ] at hmd_balZ hmd_r3Z hslossZ hBM hBM_R3L hBM0
  have hfilt := t3_d0_filter_c3 (K : ℤ) (r2 : ℤ) (r3 : ℤ) (r4 : ℤ) (r4_sum : ℤ) (r4_odd : ℤ)
    (eXW : ℤ) (eWS2 : ℤ) (minDwG : ℤ) (mBstar : ℤ) (S_R2 : ℤ)
    (by exact_mod_cast hK5) (by exact_mod_cast hr2_pos) (by positivity) (by positivity)
    (by positivity) hr4_oddZ hr4_lbZ (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h))
    (by exact_mod_cast heven) (by linarith only [hK_eq]) (by positivity) heXW_ubZ heXW_lbZ
    (by positivity) heWS2_4Z (by positivity) (by exact_mod_cast hminDwG_le)
    (by exact_mod_cast hminDwG_mul) (by linarith only [hmd_balZ]) (by linarith only [hmd_r3Z])
    (by positivity) hmBs_lbZ
    (fun h => by
      have hm1 : 1 ≤ mBstar := by exact_mod_cast h
      have hbZ : 2 * (mBstar : ℤ) * (4 + (al : ℤ) + ((r3 : ℤ) + (r3 : ℤ) % 2)) + 2 * (mBstar : ℤ) * (mBstar : ℤ) ≤
          8 + 2 * (mBstar : ℤ) * 8 := by exact_mod_cast hBs_grt hm1
      rw [hal_eqZ] at hbZ; exact hbZ)
    (by positivity) (by
      have hR0 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
      linarith only [hslossZ, hR0])
    (by linarith only [hDS_c]) (by linarith only [hBM]) (by linarith only [hBM0])
  obtain ⟨hr4_0, hr4s_0, hr4o_0, hr3_2, hK_8⟩ := hfilt
  have hr4_0n : r4 = 0 := by exact_mod_cast hr4_0
  have hR3b := hBM_R3base hr4_0n
  rw [hr4_0, hr4s_0] at hK_eq
  rw [hr4_0, hr4s_0, hr4o_0] at hu2_capZ hm1_lbZ hm2_lbZ hslossZ hBM hBM_R3L
  have hnot56Z : ¬ (((K : ℤ) = 5 ∨ (K : ℤ) = 6) ∧ (r3 : ℤ) = 0) := by
    rintro ⟨h56, hr3z⟩
    have hr3n : r3 = 0 := by exact_mod_cast hr3z
    have h56n : K = 5 ∨ K = 6 := h56.imp (fun h => by exact_mod_cast h) (fun h => by exact_mod_cast h)
    have hr2n : r2 = K := by
      have : (r2 : ℤ) = (K : ℤ) := by linarith only [hK_eq, hr3z]
      exact_mod_cast this
    exact hnot56 ⟨h56n, by linarith only [hr_split, hr3n, hr4_0n, hr2n], hr2n⟩
  exact t3_d0_kill_c3 (K : ℤ) (r2 : ℤ) (r3 : ℤ) (eXW : ℤ) (eWS2 : ℤ) (e2_w1 : ℤ) (e2_w2 : ℤ)
    (ov : ℤ) (u1 : ℤ) (u2 : ℤ) (m1_r3 : ℤ) (m2_r3 : ℤ) (eWS_R3_1 : ℤ) (eWS_R3_2 : ℤ) (R3L : ℤ) (S_R2 : ℤ)
    (by exact_mod_cast hK5) hK_8 (by exact_mod_cast hr2_pos) (by positivity) hr3_2
    (by linarith only [hK_eq]) hnot56Z heXW_ubZ hu12Z (by positivity) (by exact_mod_cast hu1_le_u2)
    (by linarith only [hu2_capZ]) (by positivity) (by exact_mod_cast he21_2) (by exact_mod_cast he21_r2)
    (by positivity) (by exact_mod_cast he22_2) (by exact_mod_cast he22_r2) heWS2_eqZ
    (by positivity) (by exact_mod_cast hov1) (by exact_mod_cast hov2) (by exact_mod_cast hov_lb)
    (by positivity) (by exact_mod_cast hm1_le) (by linarith only [hm1_lbZ])
    (by positivity) (by exact_mod_cast hm2_le) (by linarith only [hm2_lbZ])
    (fun h => by exact_mod_cast he21_r40 hr4_0n (by exact_mod_cast h))
    (fun h => by exact_mod_cast he22_r40 hr4_0n (by exact_mod_cast h))
    heR3_1aZ heR3_1bZ heR3_2aZ heR3_2bZ (by positivity) (by positivity)
    (by linarith only [hslossZ])
    (fun h => by
      have hlt : ov < e2_w1 := by exact_mod_cast h
      have h1 := Int.ofNat_le.mpr (hH1_only hlt); push_cast at h1
      have hal0 : (al : ℤ) = 0 := by linarith only [hal_eqZ, hr4_0, hr4s_0, hr4o_0]
      by_cases he : e2_w1 = 2
      · simp only [he, Nat.cast_ofNat, ite_true] at h1 ⊢; linarith only [h1, hal0]
      · have heZ : (e2_w1 : ℤ) ≠ 2 := fun h' => he (by exact_mod_cast h')
        simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal0])
    (fun h => by
      have hlt : ov < e2_w2 := by exact_mod_cast h
      have h1 := Int.ofNat_le.mpr (hH2_only hlt); push_cast at h1
      have hal0 : (al : ℤ) = 0 := by linarith only [hal_eqZ, hr4_0, hr4s_0, hr4o_0]
      by_cases he : e2_w2 = 2
      · simp only [he, Nat.cast_ofNat, ite_true] at h1 ⊢; linarith only [h1, hal0]
      · have heZ : (e2_w2 : ℤ) ≠ 2 := fun h' => he (by exact_mod_cast h')
        simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal0])
    (fun h => by
      have h1n : 1 ≤ ov := by exact_mod_cast h
      have h1 := Int.ofNat_le.mpr (hH_ov h1n); push_cast at h1
      have hal0 : (al : ℤ) = 0 := by linarith only [hal_eqZ, hr4_0, hr4s_0, hr4o_0]
      by_cases he : e2_w1 = 2 ∨ e2_w2 = 2
      · have heZ : (e2_w1 : ℤ) = 2 ∨ (e2_w2 : ℤ) = 2 := he.imp (fun x => by exact_mod_cast x) (fun x => by exact_mod_cast x)
        simp only [he, heZ, ite_true] at h1 ⊢; linarith only [h1, hal0]
      · have heZ : ¬ ((e2_w1 : ℤ) = 2 ∨ (e2_w2 : ℤ) = 2) := fun h' => he (h'.imp (fun x => by exact_mod_cast x) (fun x => by exact_mod_cast x))
        simp only [he, heZ, ite_false] at h1 ⊢; linarith only [h1, hal0])
    hR3_H_Z
    (fun h => by exact_mod_cast hS_H1 (by exact_mod_cast h))
    (fun h => by exact_mod_cast hS_H2 (by exact_mod_cast h))
    (fun h1 h2 h3 => by exact_mod_cast hS_H12 (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3))
    (by linarith only [hBM]) (by linarith only [hBM_R3L]) (by push_cast at hR3b; linarith only [hR3b])


section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

private def IsSimplePath (G : SimpleGraph V) (L : List V) : Prop :=
  L ≠ [] ∧ L.Nodup ∧ L.IsChain G.Adj

private def IsSimpleCycle (G : SimpleGraph V) (C : List V) : Prop :=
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
private theorem isSimpleCycle_adj_mod {C : List V} (hC : IsSimpleCycle G C) (i : ℕ) :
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

private lemma no_consec_card_le_sharp : ∀ (L : ℕ) (A : Finset (Fin L)),
    (∀ a b : Fin L, a.val + 1 = b.val → ¬ (a ∈ A ∧ b ∈ A)) →
    2 * A.card ≤ L + L % 2 := by
  intro L
  induction L using Nat.strong_induction_on with
  | h L ih =>
    intro A hA
    by_cases hL2 : L < 2
    · by_cases hL0 : L = 0
      · subst hL0; have : A = ∅ := Finset.eq_empty_of_isEmpty A; simp [this]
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
    (hL : IsSimplePath G L) (hlen : L.length = Fintype.card V) :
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

/- ### Existence of a longest cycle of length `≥ 2κ` -/


private def cycPrev (c i : ℕ) : ℕ := (i + c - 1) % c
private def cycNext (c i : ℕ) : ℕ := (i + 1) % c

private lemma cycPrev_lt {c i : ℕ} (hc : 0 < c) : cycPrev c i < c := Nat.mod_lt _ hc
private lemma cycNext_lt {c i : ℕ} (hc : 0 < c) : cycNext c i < c := Nat.mod_lt _ hc

private lemma cycPrev_cycNext {c i : ℕ} (hc : 1 ≤ c) (hi : i < c) :
    cycPrev c (cycNext c i) = i := by
  unfold cycPrev cycNext
  by_cases h : i + 1 < c
  · rw [Nat.mod_eq_of_lt h]
    have : i + 1 + c - 1 = i + c := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · have : i + 1 = c := by omega
    rw [this, Nat.mod_self]
    have h2 : 0 + c - 1 = i := by omega
    rw [h2, Nat.mod_eq_of_lt hi]

private lemma cycNext_cycPrev {c i : ℕ} (hc : 1 ≤ c) (hi : i < c) :
    cycNext c (cycPrev c i) = i := by
  unfold cycPrev cycNext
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

private lemma cycNext_ne_self {c i : ℕ} (hc : 2 ≤ c) (hi : i < c) : cycNext c i ≠ i := by
  unfold cycNext
  by_cases h : i + 1 < c
  · rw [Nat.mod_eq_of_lt h]; omega
  · have : i + 1 = c := by omega
    rw [this, Nat.mod_self]; omega

private lemma cycNext_inj {c i j : ℕ} (hc : 1 ≤ c) (hi : i < c) (hj : j < c)
    (h : cycNext c i = cycNext c j) : i = j := by
  have h1 := cycPrev_cycNext hc hi
  have h2 := cycPrev_cycNext hc hj
  rw [← h1, ← h2, h]

private lemma cycPrev_inj {c i j : ℕ} (hc : 1 ≤ c) (hi : i < c) (hj : j < c)
    (h : cycPrev c i = cycPrev c j) : i = j := by
  have h1 := cycNext_cycPrev hc hi
  have h2 := cycNext_cycPrev hc hj
  rw [← h1, ← h2, h]

private lemma cycSub_add {c p q : ℕ} (hp : p < c) (hq : q < c) :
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

private lemma cycAdd_pred {c i m p : ℕ} (hc : 1 ≤ c) (hm : 1 ≤ m) (hp : p < c)
    (him : (i + m) % c = p) : (i + (m - 1)) % c = cycPrev c p := by
  apply cycNext_inj hc (Nat.mod_lt _ (by omega)) (cycPrev_lt (by omega))
  rw [cycNext_cycPrev hc hp]
  unfold cycNext
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have : i + (m - 1) + 1 = i + m := by omega
  rw [this, him]

private lemma cycAdd_succ {c i m p : ℕ} (hp : p < c)
    (him : (i + m) % c = p) : (i + (m + 1)) % c = cycNext c p := by
  unfold cycNext
  calc (i + (m + 1)) % c = ((i + m) % c + 1 % c) % c := by
        rw [← Nat.add_mod, Nat.add_assoc]
    _ = (p % c + 1 % c) % c := by rw [him, Nat.mod_eq_of_lt hp]
    _ = (p + 1) % c := (Nat.add_mod p 1 c).symm

private def cycleArc (C : List V) (i : ℕ) : List V := C.drop i ++ C.take i

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_length {C : List V} {i : ℕ} (hi : i ≤ C.length) :
    (cycleArc C i).length = C.length := by
  simp only [cycleArc, List.length_append, List.length_drop, List.length_take]
  omega

omit [Fintype V] [DecidableEq V] in
private lemma mem_cycleArc {C : List V} {i : ℕ} {z : V} :
    z ∈ cycleArc C i ↔ z ∈ C := by
  simp only [cycleArc, List.mem_append]
  constructor
  · rintro (h | h)
    · exact List.mem_of_mem_drop h
    · exact List.mem_of_mem_take h
  · intro h
    rw [← List.take_append_drop i C, List.mem_append] at h
    exact h.symm

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_nodup {C : List V} (hnd : C.Nodup) (i : ℕ) :
    (cycleArc C i).Nodup := by
  have h1 : (C.take i ++ C.drop i).Nodup := by rw [List.take_append_drop]; exact hnd
  rw [List.nodup_append] at h1
  rw [cycleArc, List.nodup_append]
  exact ⟨h1.2.1, h1.1, fun a ha b hb => (h1.2.2 b hb a ha).symm⟩

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_isSimplePath {C : List V} (hC : IsSimpleCycle G C) {i : ℕ}
    (hi : i < C.length) : IsSimplePath G (cycleArc C i) := by
  have hlen : (cycleArc C i).length = C.length := cycleArc_length (by omega)
  have hne : cycleArc C i ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
  refine ⟨hne, cycleArc_nodup hC.2.1 i, ?_⟩
  by_cases hi0 : i = 0
  · subst hi0; simp [cycleArc]; exact hC.2.2.1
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
private lemma cycleArc_getElem {C : List V} {i m : ℕ} (hi : i < C.length) (hm : m < C.length) :
    (cycleArc C i)[m]'(by rw [cycleArc_length (by omega)]; exact hm) =
      C[(i + m) % C.length]'(Nat.mod_lt _ (by omega)) := by
  simp only [cycleArc]
  by_cases h : m < C.length - i
  · rw [List.getElem_append_left (by simp only [List.length_drop]; omega), List.getElem_drop]
    congr 1; rw [Nat.mod_eq_of_lt (by omega)]
  · rw [List.getElem_append_right (by simp only [List.length_drop]; omega), List.getElem_take]
    congr 1
    rw [List.length_drop]
    have heq : i + m = (m - (C.length - i)) + C.length := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_head {C : List V} {i : ℕ} (hi : i < C.length) (hne : cycleArc C i ≠ []) :
    (cycleArc C i).head hne = C[i]'hi := by
  rw [List.head_eq_getElem_zero, cycleArc_getElem hi (by omega)]
  congr 1; simp [Nat.mod_eq_of_lt hi]

omit [Fintype V] [DecidableEq V] in
private lemma cycleArc_getLast {C : List V} {i : ℕ} (hi : i < C.length) (hne : cycleArc C i ≠ []) :
    (cycleArc C i).getLast hne = C[cycPrev C.length i]'(cycPrev_lt (by omega)) := by
  rw [List.getLast_eq_getElem]
  have hlen : (cycleArc C i).length = C.length := cycleArc_length (by omega)
  have hget : (cycleArc C i)[(cycleArc C i).length - 1]'(by omega) =
      (cycleArc C i)[C.length - 1]'(by omega) := by congr 1; omega
  rw [hget, cycleArc_getElem hi (by omega)]
  congr 1; unfold cycPrev; congr 1; omega


private lemma double_star_cross_XS [DecidableRel G.Adj]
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

private noncomputable def arcLen (C : List V) (X : Finset V) (i : Fin C.length) : ℕ := by
  classical
  exact if h : ∃ s, 1 ≤ s ∧ s < C.length ∧
      C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X
    then Nat.find h else 1

private noncomputable def segLen (C : List V) (X : Finset V) (i : Fin C.length) : ℕ :=
  arcLen C X i - 1

private noncomputable def nextX (C : List V) (X : Finset V) (i : Fin C.length) : Fin C.length :=
  ⟨(i.val + arcLen C X i) % C.length, Nat.mod_lt _ (by have := i.isLt; omega)⟩

private noncomputable def openArc (C : List V) (X : Finset V) (i : Fin C.length) : Finset V :=
  (Finset.Icc 1 (segLen C X i)).image
    (fun s => C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)))

private def segL (C : List V) (i : Fin C.length) : V :=
  C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))

private noncomputable def segR (C : List V) (X : Finset V) (i : Fin C.length) : V :=
  C[(i.val + segLen C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega))

omit [Fintype V] in
private lemma arcLen_spec {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    1 ≤ arcLen C X i ∧ arcLen C X i < C.length ∧
      C[(i.val + arcLen C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X ∧
      ∀ s, 1 ≤ s → s < arcLen C X i →
        C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ X := by
  classical
  have hex : ∃ s, 1 ≤ s ∧ s < C.length ∧
      C[(i.val + s) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∈ X := by
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp (by omega : 1 < X.card)
    obtain ⟨x, hxX, hne⟩ : ∃ x ∈ X, x ≠ C[i.val]'i.isLt := by
      by_cases h1 : x1 = C[i.val]'i.isLt
      · exact ⟨x2, hx2, fun e => hx12 (h1.trans e.symm)⟩
      · exact ⟨x1, hx1, h1⟩
    have hxC : x ∈ C := List.mem_toFinset.mp (hXsub hxX)
    obtain ⟨j, hj, hjx⟩ := List.getElem_of_mem hxC
    let s := (j + C.length - i.val) % C.length
    have hs_lt : s < C.length := Nat.mod_lt _ (by have := i.isLt; omega)
    have his : (i.val + s) % C.length = j := cycSub_add i.isLt hj
    have hs1 : 1 ≤ s := by
      by_contra! hs0
      have hs0' : s = 0 := by omega
      rw [hs0', add_zero, Nat.mod_eq_of_lt i.isLt] at his
      exact hne (hjx ▸ (by congr 1; exact his.symm))
    exact ⟨s, hs1, hs_lt, by simpa [his, hjx] using hxX⟩
  have hdef : arcLen C X i = Nat.find hex := by
    unfold arcLen; exact dif_pos hex
  rw [hdef]
  have hspec := Nat.find_spec hex
  refine ⟨hspec.1, hspec.2.1, hspec.2.2, fun s hs1 hslt hsX => ?_⟩
  exact Nat.find_min hex hslt ⟨hs1, by omega, hsX⟩

omit [Fintype V] in
private lemma two_le_arcLen {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ j : Fin C.length, ¬ (C[j.val]'j.isLt ∈ X ∧
      C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega)) ∈ X))
    (i : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) :
    2 ≤ arcLen C X i := by
  obtain ⟨h1, _, hmem, _⟩ := arcLen_spec hXsub hX2 i
  by_contra! hlt
  have heq : arcLen C X i = 1 := by omega
  rw [heq] at hmem
  exact hW1b i ⟨hiX, hmem⟩

omit [Fintype V] in
private lemma openArc_card {C : List V} {X : Finset V} (hnd : C.Nodup)
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    (openArc C X i).card = segLen C X i := by
  obtain ⟨h1, hlt, _, _⟩ := arcLen_spec hXsub hX2 i
  unfold openArc
  rw [card_image_of_injOn]
  · simp [Nat.card_Icc]
  · intro s1 hs1 s2 hs2 heq
    have hs1' := mem_Icc.mp (mem_coe.mp hs1)
    have hs2' := mem_Icc.mp (mem_coe.mp hs2)
    have hmod := (List.Nodup.getElem_inj_iff hnd).mp heq
    have hsub1 : (i.val + s1) % C.length = (i.val + s2) % C.length := hmod
    have hlt1 : s1 < C.length := by unfold segLen at hs1'; omega
    have hlt2 : s2 < C.length := by unfold segLen at hs2'; omega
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
private lemma openArc_disjoint_X {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) (i : Fin C.length) :
    Disjoint (openArc C X i) X := by
  obtain ⟨h1, _, _, hmin⟩ := arcLen_spec hXsub hX2 i
  rw [Finset.disjoint_left]
  intro z hz
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
  have hs' := mem_Icc.mp hs
  exact hmin s hs'.1 (by unfold segLen at hs'; omega)

omit [Fintype V] in
private lemma openArc_disjoint_openArc {C : List V} {X : Finset V} (hnd : C.Nodup)
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    {i j : Fin C.length} (hiX : C[i.val]'i.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X) (hij : i ≠ j) :
    Disjoint (openArc C X i) (openArc C X j) := by
  obtain ⟨h1i, hlti, _, hmini⟩ := arcLen_spec hXsub hX2 i
  obtain ⟨h1j, hltj, _, hminj⟩ := arcLen_spec hXsub hX2 j
  rw [Finset.disjoint_left]
  intro z hzi hzj
  obtain ⟨s1, hs1, rfl⟩ := mem_image.mp hzi
  obtain ⟨s2, hs2, heq⟩ := mem_image.mp hzj
  have hs1' := mem_Icc.mp hs1
  have hs2' := mem_Icc.mp hs2
  have hmod : (j.val + s2) % C.length = (i.val + s1) % C.length :=
    (List.Nodup.getElem_inj_iff hnd).mp heq
  have hlt1 : s1 < arcLen C X i := by unfold segLen at hs1'; omega
  have hlt2 : s2 < arcLen C X j := by unfold segLen at hs2'; omega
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
    · -- s1 < s2: then (j + (s2 - s1)) % C.length = i ∈ X, contradicting hminj!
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
  · -- s2 < s1: then (i + (s1 - s2)) % C.length = j ∈ X, contradicting hmini!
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
private lemma nextX_injOn {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) :
    Set.InjOn (nextX C X) (↑((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)) : Set (Fin C.length)) := by
  intro i hi j hj heq
  have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_coe.mp hi)).2
  have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_coe.mp hj)).2
  obtain ⟨h1i, hlti, _, hmini⟩ := arcLen_spec hXsub hX2 i
  obtain ⟨h1j, hltj, _, hminj⟩ := arcLen_spec hXsub hX2 j
  have hmod : (i.val + arcLen C X i) % C.length = (j.val + arcLen C X j) % C.length :=
    congrArg Fin.val heq
  by_cases hlt : arcLen C X i < arcLen C X j
  · have hstep : (j.val + (arcLen C X j - arcLen C X i)) % C.length = i.val := by
      have h1' : ((j.val + (arcLen C X j - arcLen C X i)) % C.length + arcLen C X i) % C.length =
          (i.val + arcLen C X i) % C.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : j.val + (arcLen C X j - arcLen C X i) + arcLen C X i = j.val + arcLen C X j := by omega
        rw [this, hmod]
      have h3' : ((j.val + (arcLen C X j - arcLen C X i)) % C.length + arcLen C X i +
          (C.length - arcLen C X i)) % C.length = (j.val + (arcLen C X j - arcLen C X i)) % C.length := by
        have : (j.val + (arcLen C X j - arcLen C X i)) % C.length + arcLen C X i + (C.length - arcLen C X i) =
            (j.val + (arcLen C X j - arcLen C X i)) % C.length + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
      have h4' : (i.val + arcLen C X i + (C.length - arcLen C X i)) % C.length = i.val := by
        have : i.val + arcLen C X i + (C.length - arcLen C X i) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      rw [← h3', ← h4', Nat.add_mod ((j.val + (arcLen C X j - arcLen C X i)) % C.length + arcLen C X i),
        Nat.add_mod (i.val + arcLen C X i), h1']
    exact (hminj (arcLen C X j - arcLen C X i) (by omega) (by omega) (by simpa [hstep] using hiX)).elim
  · by_cases hgt : arcLen C X j < arcLen C X i
    · have hstep : (i.val + (arcLen C X i - arcLen C X j)) % C.length = j.val := by
        have h1' : ((i.val + (arcLen C X i - arcLen C X j)) % C.length + arcLen C X j) % C.length =
            (j.val + arcLen C X j) % C.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have : i.val + (arcLen C X i - arcLen C X j) + arcLen C X j = i.val + arcLen C X i := by omega
          rw [this, hmod]
        have h3' : ((i.val + (arcLen C X i - arcLen C X j)) % C.length + arcLen C X j +
            (C.length - arcLen C X j)) % C.length = (i.val + (arcLen C X i - arcLen C X j)) % C.length := by
          have : (i.val + (arcLen C X i - arcLen C X j)) % C.length + arcLen C X j + (C.length - arcLen C X j) =
              (i.val + (arcLen C X i - arcLen C X j)) % C.length + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.mod_lt _ (by have := i.isLt; omega))]
        have h4' : (j.val + arcLen C X j + (C.length - arcLen C X j)) % C.length = j.val := by
          have : j.val + arcLen C X j + (C.length - arcLen C X j) = j.val + C.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        rw [← h3', ← h4', Nat.add_mod ((i.val + (arcLen C X i - arcLen C X j)) % C.length + arcLen C X j),
          Nat.add_mod (j.val + arcLen C X j), h1']
      exact (hmini (arcLen C X i - arcLen C X j) (by omega) (by omega) (by simpa [hstep] using hjX)).elim
    · have heq_len : arcLen C X i = arcLen C X j := by omega
      rw [heq_len] at hmod
      have h1' : (i.val + arcLen C X j + (C.length - arcLen C X j)) % C.length = i.val := by
        have : i.val + arcLen C X j + (C.length - arcLen C X j) = i.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      have h2' : (j.val + arcLen C X j + (C.length - arcLen C X j)) % C.length = j.val := by
        have : j.val + arcLen C X j + (C.length - arcLen C X j) = j.val + C.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact Fin.ext (by rw [← h1', ← h2', Nat.add_mod (i.val + arcLen C X j),
        Nat.add_mod (j.val + arcLen C X j), hmod])

omit [Fintype V] in
private lemma sdiff_X_eq_biUnion_openArc {C : List V} {X : Finset V}
    (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card) :
    C.toFinset \ X = ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).biUnion
      (openArc C X) := by
  classical
  ext z
  simp only [mem_sdiff, List.mem_toFinset, mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨hzC, hznotX⟩
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hzC
    have hex_back : ∃ s, 1 ≤ s ∧ s < C.length ∧
        C[(p + C.length - s) % C.length]'(Nat.mod_lt _ (by omega)) ∈ X := by
      have h1 : 0 < X.card := by omega
      obtain ⟨x, hxX⟩ := Finset.card_pos.mp h1
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hXsub hxX))
      let s := (p + C.length - i) % C.length
      have hs_lt : s < C.length := Nat.mod_lt _ (by omega)
      have his : (i + s) % C.length = p := cycSub_add hi hp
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
    have hs_lt_arc : s < arcLen C X i := by
      obtain ⟨_, _, hmem, _⟩ := arcLen_spec hXsub hX2 i
      by_contra! hle
      have hlt_or_eq : arcLen C X i < s ∨ arcLen C X i = s := by omega
      rcases hlt_or_eq with hlt | heq
      · have hdiff : (p + C.length - (s - arcLen C X i)) % C.length =
            (i.val + arcLen C X i) % C.length := by
          have h1' : (p + C.length - (s - arcLen C X i)) % C.length =
              ((i.val + s) % C.length + C.length - (s - arcLen C X i)) % C.length := by rw [his]
          rw [h1']
          have h2' : (i.val + s) % C.length + C.length - (s - arcLen C X i) =
              (i.val + s) % C.length + (C.length - (s - arcLen C X i)) := by omega
          rw [h2', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have h3' : i.val + s + (C.length - (s - arcLen C X i)) =
              (i.val + arcLen C X i) + C.length := by omega
          rw [h3', Nat.add_mod_right]
        exact Nat.find_min hex_back (by omega : s - arcLen C X i < s)
          ⟨by omega, by omega, by simpa [hdiff] using hmem⟩
      · have hget : C[(i.val + arcLen C X i) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) =
            C[p]'hp := by congr 1; rw [heq, his]
        exact hznotX (hget ▸ hmem)
    refine ⟨i, hs_spec.2.2, mem_image.mpr ⟨s, mem_Icc.mpr ⟨hs_spec.1, by unfold segLen; omega⟩, ?_⟩⟩
    congr 1
  · rintro ⟨i, _, hz⟩
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    exact ⟨List.getElem_mem _, fun hx => Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 i) hz hx⟩

omit [Fintype V] in
private lemma seg_partition_summary [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C) (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (_hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_Y := IX.filter (fun i => segLen C X i = 1)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    IX.card = X.card ∧
    IX_Y.card = Y.card ∧
    IX_S.card + Y.card = X.card ∧
    S = IX_S.biUnion (openArc C X) ∧
    S.card = ∑ i ∈ IX_S, segLen C X i ∧
    (∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
      segL C i ≠ segR C X i ∧
      G.Adj (C[i.val]'i.isLt) (segL C i) ∧
      G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i)) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_Y := IX.filter (fun i => segLen C X i = 1)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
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
  have hseg_ge1 : ∀ i ∈ IX, 1 ≤ segLen C X i := fun i hi => by
    have := two_le_arcLen hXsub hX2 hW1b i (mem_filter.mp hi).2
    unfold segLen; omega
  have hseg1_iff : ∀ i ∈ IX, segLen C X i = 1 ↔ segL C i ∈ Y := by
    intro i hi
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp hi).2
    obtain ⟨h1, hlt, hmem, hmin⟩ := arcLen_spec hXsub hX2 i
    have h2 : 2 ≤ arcLen C X i := two_le_arcLen hXsub hX2 hW1b i hiX
    let p : Fin C.length := ⟨cycNext C.length i.val, cycNext_lt (by omega)⟩
    have hp_prev : cycPrev C.length p.val = i.val := cycPrev_cycNext (by omega) i.isLt
    have hp_next : cycNext C.length p.val = (i.val + 2) % C.length := by
      unfold p cycNext; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    constructor
    · intro hlen1
      have harc2 : arcLen C X i = 2 := by unfold segLen at hlen1; omega
      rw [harc2] at hmem
      exact (hYiff p).mpr ⟨by simpa [hp_prev] using hiX, by simpa [hp_next] using hmem⟩
    · intro hpY
      have hboth := (hYiff p).mp hpY
      have h2X : C[(i.val + 2) % C.length]'(Nat.mod_lt _ (by omega)) ∈ X := by
        simpa [hp_next] using hboth.2
      have hle2 : arcLen C X i ≤ 2 := by
        by_contra! hgt2
        exact hmin 2 (by omega) hgt2 h2X
      unfold segLen; omega
  have hIX_Y_card : IX_Y.card = Y.card := by
    have hbij : IX_Y.image (segL C) = Y := by
      ext y
      simp only [mem_image, IX_Y, mem_filter]
      constructor
      · rintro ⟨i, ⟨hiIX, hlen1⟩, rfl⟩
        exact (hseg1_iff i hiIX).mp hlen1
      · intro hyY
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hYsub hyY))
        have hboth := (hYiff ⟨idx, hidx⟩).mp hyY
        let i : Fin C.length := ⟨cycPrev C.length idx, cycPrev_lt (by omega)⟩
        have hiIX : i ∈ IX := mem_filter.mpr ⟨mem_univ i, hboth.1⟩
        have hsegL_eq : segL C i = C[idx]'hidx := by
          unfold segL; congr 1; exact cycNext_cycPrev (by omega) hidx
        exact ⟨i, ⟨hiIX, (hseg1_iff i hiIX).mpr (hsegL_eq.symm ▸ hyY)⟩, hsegL_eq⟩
    rw [← hbij, card_image_of_injective _ (fun a b h => by
      have h1 := (List.Nodup.getElem_inj_iff hC.2.1).mp h
      exact Fin.ext (cycNext_inj (by omega) a.isLt b.isLt h1))]
  have hIX_part : IX_Y ∪ IX_S = IX ∧ Disjoint IX_Y IX_S := by
    constructor
    · ext i
      simp only [mem_union, IX_Y, IX_S, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hi
        have := hseg_ge1 i hi
        by_cases h1 : segLen C X i = 1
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
  have hopen_disj_Y : ∀ i ∈ IX_S, Disjoint (openArc C X i) Y := by
    intro i hi
    have hiIX : i ∈ IX := (mem_filter.mp hi).1
    have hlen2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
    obtain ⟨_, hlt, _, hmin⟩ := arcLen_spec hXsub hX2 i
    rw [Finset.disjoint_left]
    intro z hz hzY
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
    have hs' := mem_Icc.mp hs
    let p : Fin C.length := ⟨(i.val + s) % C.length, Nat.mod_lt _ (by omega)⟩
    have hboth := (hYiff p).mp hzY
    by_cases hs1 : s = 1
    · have hn : cycNext C.length p.val = (i.val + 2) % C.length := by
        have := cycAdd_succ p.isLt (show (i.val + s) % C.length = p.val from rfl)
        rw [hs1] at this; exact this.symm
      exact hmin 2 (by omega) (by unfold segLen at hlen2; omega) (by simpa [hn] using hboth.2)
    · have hp' : cycPrev C.length p.val = (i.val + (s - 1)) % C.length :=
        (cycAdd_pred (by omega) (by omega) p.isLt rfl).symm
      exact hmin (s - 1) (by omega) (by unfold segLen at hs'; omega) (by simpa [hp'] using hboth.1)
  have hopen_eq_Y : ∀ i ∈ IX_Y, openArc C X i = {segL C i} := by
    intro i hi
    have hlen1 : segLen C X i = 1 := (mem_filter.mp hi).2
    ext z
    simp only [openArc, hlen1, Finset.Icc_self, image_singleton, mem_singleton, segL, cycNext]
  have hS_eq : S = IX_S.biUnion (openArc C X) := by
    ext z
    constructor
    · intro hzS
      have hzC : z ∈ C.toFinset := (mem_sdiff.mp hzS).1
      have hznotXY : z ∉ X ∪ Y := (mem_sdiff.mp hzS).2
      have hznotX : z ∉ X := fun h => hznotXY (mem_union_left Y h)
      have hznotY : z ∉ Y := fun h => hznotXY (mem_union_right X h)
      have hmem : z ∈ C.toFinset \ X := mem_sdiff.mpr ⟨hzC, hznotX⟩
      rw [sdiff_X_eq_biUnion_openArc hXsub hX2] at hmem
      obtain ⟨i, hiIX, hzi⟩ := mem_biUnion.mp hmem
      have hlen_ne1 : segLen C X i ≠ 1 := by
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
        rw [sdiff_X_eq_biUnion_openArc hXsub hX2]
        exact mem_biUnion.mpr ⟨i, hiIX, hzi⟩
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hzCX).1, fun h => ?_⟩
      rcases mem_union.mp h with hX | hY
      · exact (mem_sdiff.mp hzCX).2 hX
      · exact Finset.disjoint_left.mp (hopen_disj_Y i hiS) hzi hY
  have hpair_disj : (IX_S : Set (Fin C.length)).PairwiseDisjoint (openArc C X) := by
    intro i hi j hj hij
    exact openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp hi)).1).2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp hj)).1).2 hij
  have hS_card : S.card = ∑ i ∈ IX_S, segLen C X i := by
    rw [hS_eq, card_biUnion hpair_disj]
    exact sum_congr rfl fun i _ => openArc_card hC.2.1 hXsub hX2 i
  have hends : ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
      segL C i ≠ segR C X i ∧
      G.Adj (C[i.val]'i.isLt) (segL C i) ∧
      G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) := by
    intro i hi
    have hlen2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
    obtain ⟨h1, hlt, _, _⟩ := arcLen_spec hXsub hX2 i
    have hLmem : segL C i ∈ openArc C X i :=
      mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hRmem : segR C X i ∈ openArc C X i :=
      mem_image.mpr ⟨segLen C X i, mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
    have hne : segL C i ≠ segR C X i := by
      intro heq
      have hmod := (List.Nodup.getElem_inj_iff hC.2.1).mp heq
      have h1' : (i.val + 1 + (C.length - i.val)) % C.length = 1 := by
        have : i.val + 1 + (C.length - i.val) = 1 + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2' : (i.val + segLen C X i + (C.length - i.val)) % C.length = segLen C X i := by
        have : i.val + segLen C X i + (C.length - i.val) = segLen C X i + C.length := by have := i.isLt; omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by unfold segLen; omega)]
      have hmod' : (i.val + 1) % C.length = (i.val + segLen C X i) % C.length := by
        simpa [segL, segR, cycNext] using hmod
      have h3 : 1 = segLen C X i := by
        rw [← h1', ← h2', Nat.add_mod (i.val + 1), Nat.add_mod (i.val + segLen C X i), hmod']
      omega
    have hadjL : G.Adj (C[i.val]'i.isLt) (segL C i) := by
      have hstep := isSimpleCycle_adj_mod hC i.val
      simpa [segL, cycNext, Nat.mod_eq_of_lt i.isLt] using hstep
    have hadjR : G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) := by
      have hstep := isSimpleCycle_adj_mod hC ((i.val + segLen C X i) % C.length)
      have hmod0 : (i.val + segLen C X i) % C.length % C.length = (i.val + segLen C X i) % C.length :=
        Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
      have hnext_eq : ((i.val + segLen C X i) % C.length + 1) % C.length = (nextX C X i).val := by
        unfold nextX segLen
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      have hstep' : G.Adj (segR C X i) (C[(nextX C X i).val]'(nextX C X i).isLt) := by
        simpa [segR, hmod0, hnext_eq] using hstep
      exact hstep'.symm
    exact ⟨hLmem, hRmem, hne, hadjL, hadjR⟩
  exact ⟨hIX_card, hIX_Y_card, hIX_sum, hS_eq, hS_card, hends⟩


private lemma size2_seg3_ends_of_card2 [DecidableRel G.Adj]
    (C : List V) (hc3 : 3 ≤ C.length) (X : Finset V) (a0 b0 : V)
    (j : Fin C.length) (hj3 : segLen C X j = 3)
    (hdisj_ab : Disjoint (G.neighborFinset a0) (G.neighborFinset b0))
    (hcard2 : (G.neighborFinset a0 ∩ openArc C X j).card +
        (G.neighborFinset b0 ∩ openArc C X j).card = 2)
    (hno_consec : ∀ a b : Fin (segLen C X j), a.val + 1 = b.val →
      ¬ (C[(j.val + a.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
          G.neighborFinset a0 ∪ G.neighborFinset b0 ∧
         C[(j.val + b.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∈
          G.neighborFinset a0 ∪ G.neighborFinset b0)) :
    (G.Adj a0 (segL C j) ∨ G.Adj b0 (segL C j)) ∧
    (G.Adj a0 (segR C X j) ∨ G.Adj b0 (segR C X j)) := by
  have hsum2 : ((G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j)).card = 2 := by
    rw [card_union_of_disjoint (hdisj_ab.mono inter_subset_left inter_subset_left)]; exact hcard2
  let v0 := C[(j.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
  let v1 := C[(j.val + 2) % C.length]'(Nat.mod_lt _ (by omega))
  let v2 := C[(j.val + 3) % C.length]'(Nat.mod_lt _ (by omega))
  have hopen3 : openArc C X j = {v0, v1, v2} := by
    ext z; simp only [openArc, hj3, mem_image, mem_Icc, mem_insert, mem_singleton, v0, v1, v2]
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
    have hsub1 : (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) ⊆ {v1} := by
      intro z hz
      have hnb : z ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
        rcases mem_union.mp hz with h | h
        · exact mem_union_left _ (mem_inter.mp h).1
        · exact mem_union_right _ (mem_inter.mp h).1
      have ho : z ∈ openArc C X j := by
        rcases mem_union.mp hz with h | h <;> exact (mem_inter.mp h).2
      rw [hopen3] at ho
      rcases mem_insert.mp ho with rfl | ho2
      · exact (hv0_not hnb).elim
      · rcases mem_insert.mp ho2 with rfl | ho3
        · exact mem_singleton_self _
        · rw [mem_singleton.mp ho3] at hnb; exact (hv2_not hnb).elim
    have := card_le_card hsub1; rw [hsum2, card_singleton] at this; omega
  have hsub02 : (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) ⊆ {v0, v2} := by
    intro z hz
    have hnb : z ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
      rcases mem_union.mp hz with h | h
      · exact mem_union_left _ (mem_inter.mp h).1
      · exact mem_union_right _ (mem_inter.mp h).1
    have ho : z ∈ openArc C X j := by
      rcases mem_union.mp hz with h | h <;> exact (mem_inter.mp h).2
    rw [hopen3] at ho
    rcases mem_insert.mp ho with rfl | ho2
    · exact mem_insert_self _ _
    · rcases mem_insert.mp ho2 with rfl | ho3
      · exact (hmid_not hnb).elim
      · exact mem_insert_of_mem ho3
  have heq02 : (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) = {v0, v2} :=
    eq_of_subset_of_card_le hsub02 (by rw [hsum2]; exact card_le_two)
  have hv0_in : v0 ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
    have h1 : v0 ∈ (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) :=
      heq02.symm ▸ mem_insert_self v0 {v2}
    rcases mem_union.mp h1 with h | h
    · exact mem_union_left _ (mem_inter.mp h).1
    · exact mem_union_right _ (mem_inter.mp h).1
  have hv2_in : v2 ∈ G.neighborFinset a0 ∪ G.neighborFinset b0 := by
    have h1 : v2 ∈ (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) :=
      heq02.symm ▸ mem_insert_of_mem (mem_singleton_self v2)
    rcases mem_union.mp h1 with h | h
    · exact mem_union_left _ (mem_inter.mp h).1
    · exact mem_union_right _ (mem_inter.mp h).1
  constructor
  · rcases mem_union.mp hv0_in with h | h
    · exact Or.inl ((G.mem_neighborFinset a0 _).mp h)
    · exact Or.inr ((G.mem_neighborFinset b0 _).mp h)
  · rcases mem_union.mp hv2_in with h | h
    · exact Or.inl (by simpa [segR, hj3] using (G.mem_neighborFinset a0 _).mp h)
    · exact Or.inr (by simpa [segR, hj3] using (G.mem_neighborFinset b0 _).mp h)


private lemma size2_seg_balance [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (_hwX : w ∉ X) (_hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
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
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : segLen C X i0 = 2) :
    let K := vertexConnectivity G
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let W' := (univ \ C.toFinset).erase w
    let a0 := segL C i0
    let b0 := segR C X i0
    Disjoint (G.neighborFinset a0) (G.neighborFinset b0) ∧
    (G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card ≤ X.card ∧
    (G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card ≤ W'.card ∧
    (∀ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) ≤
        segLen C X j + segLen C X j % 2 ∧
      (2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) =
          segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
        (G.Adj a0 (segL C j) ∨ G.Adj b0 (segL C j)) ∧
        (G.Adj a0 (segR C X j) ∨ G.Adj b0 (segR C X j)))) ∧
    4 * K ≤ 2 * ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) +
      2 * ((G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i0,
        2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) ∧
    2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) =
      2 * (Fintype.card V - X.card) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let K := vertexConnectivity G
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  let W' := W.erase w
  let a0 := segL C i0
  let b0 := segR C X i0
  obtain ⟨_, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hi0S : i0 ∈ IX_S := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i0, hi0X⟩, by omega⟩
  have ha0b0 : G.Adj a0 b0 := by
    have hstep := isSimpleCycle_adj_mod hC (cycNext C.length i0.val)
    have h1 : cycNext C.length i0.val % C.length = cycNext C.length i0.val :=
      Nat.mod_eq_of_lt (cycNext_lt (by omega))
    have h2 : (cycNext C.length i0.val + 1) % C.length = (i0.val + segLen C X i0) % C.length := by
      rw [hi0_len]; unfold cycNext; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [a0, b0, segL, segR, h1, h2] using hstep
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
  have hopen_i0 : openArc C X i0 = {a0, b0} := by
    ext z
    simp only [openArc, hi0_len, mem_image, mem_Icc, mem_insert, mem_singleton]
    constructor
    · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
      have hcase : s = 1 ∨ s = 2 := by omega
      rcases hcase with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (by simp [b0, segR, hi0_len])
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, le_rfl⟩, by simp [b0, segR, hi0_len]⟩
  have hdisj_ab_Y : ∀ z ∈ insert w Y, z ∉ G.neighborFinset a0 ∧ z ∉ G.neighborFinset b0 := by
    intro z hz
    constructor <;> intro h
    · exact Finset.disjoint_left.mp hdisjXS
        (hNsub z hz ((G.mem_neighborFinset z a0).mpr ((G.mem_neighborFinset a0 z).mp h).symm)) ha0S
    · exact Finset.disjoint_left.mp hdisjXS
        (hNsub z hz ((G.mem_neighborFinset z b0).mpr ((G.mem_neighborFinset b0 z).mp h).symm)) hb0S
  have hno_consec_j : ∀ j ∈ IX_S.erase i0,
      ∀ a b : Fin (segLen C X j), a.val + 1 = b.val →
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
        hm ▸ cycSub_add i0.isLt (Nat.mod_lt _ (by omega))
      have him1 : (i0.val + m + 1) % C.length = (j.val + b.val + 1) % C.length := by
        have h1 := cycAdd_succ (Nat.mod_lt _ (by omega)) him
        have h2 : i0.val + m + 1 = i0.val + (m + 1) := by omega
        rw [h2, h1]; unfold cycNext
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
      have hfa_open : fa ∈ openArc C X j :=
        mem_image.mpr ⟨a.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [fa, Nat.add_assoc]⟩
      have hfb_open : fb ∈ openArc C X j :=
        mem_image.mpr ⟨b.val + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [fb, Nat.add_assoc]⟩
      have hfa_S : fa ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, hfa_open⟩
      have hfb_S : fb ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, hfb_open⟩
      obtain ⟨_, _, hnextX, _⟩ := arcLen_spec hXsub hX2 i0
      have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
      have h3m : 2 + 1 < m := by
        by_contra! hle
        have hdisj_ij := openArc_disjoint_openArc hC.2.1 hXsub hX2 hi0X hjX hjne.symm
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
      obtain ⟨_, _, hnextX, hmin_i0⟩ := arcLen_spec hXsub hX2 i0
      have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
      have hW3' := hW3 i0 2 m le_rfl h3m hmc hi0X (by simpa [harc3] using hnextX)
        (fun s hs1 hs2 => hmin_i0 s hs1 (by omega)) hm_not hm1_not
      exact hW3'.1 ⟨by simpa [a0, segL, cycNext, him] using (G.mem_neighborFinset a0 _).mp ha1,
        by simpa [b0, segR, hi0_len, him1] using (G.mem_neighborFinset b0 _).mp hb2⟩
    · let m := ((j.val + a.val + 1) % C.length + C.length - i0.val) % C.length
      obtain ⟨h3m, hmc, him, him1, hm_not, hm1_not⟩ := hW3_prep m rfl
      obtain ⟨_, _, hnextX, hmin_i0⟩ := arcLen_spec hXsub hX2 i0
      have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
      have hW3' := hW3 i0 2 m le_rfl h3m hmc hi0X (by simpa [harc3] using hnextX)
        (fun s hs1 hs2 => hmin_i0 s hs1 (by omega)) hm_not hm1_not
      exact hW3'.2 ⟨by simpa [b0, segR, hi0_len, him] using (G.mem_neighborFinset b0 _).mp ha2,
        by simpa [a0, segL, cycNext, him1] using (G.mem_neighborFinset a0 _).mp hb1⟩
    · exact isIndepSet_neighborSet_of_triangleFree G htri b0
        ((G.mem_neighborFinset b0 _).mp ha2) ((G.mem_neighborFinset b0 _).mp hb2) hadj_ab.ne hadj_ab
  have hper_j : ∀ j ∈ IX_S.erase i0,
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) ≤
        segLen C X j + segLen C X j % 2 := by
    intro j hj
    let L := segLen C X j
    let f : Fin L → V := fun s => C[(j.val + s.val + 1) % C.length]'(Nat.mod_lt _ (by omega))
    let A : Finset (Fin L) := univ.filter (fun s => f s ∈ G.neighborFinset a0 ∪ G.neighborFinset b0)
    have hcard_le : (G.neighborFinset a0 ∩ openArc C X j).card +
        (G.neighborFinset b0 ∩ openArc C X j).card ≤ A.card := by
      have hd : Disjoint (G.neighborFinset a0 ∩ openArc C X j) (G.neighborFinset b0 ∩ openArc C X j) :=
        hdisj_ab.mono inter_subset_left inter_subset_left
      rw [← card_union_of_disjoint hd]
      have hsub : (G.neighborFinset a0 ∩ openArc C X j) ∪ (G.neighborFinset b0 ∩ openArc C X j) ⊆ A.image f := by
        intro z hz
        have hopen : z ∈ openArc C X j := by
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
    have hsharp := no_consec_card_le_sharp L A (fun a b hab ⟨ha, hb⟩ =>
      hno_consec_j j hj a b hab ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
    omega
  have hdeg_split : ∀ u ∈ ({a0, b0} : Finset V),
      (G.neighborFinset u).card =
        (G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ W').card +
        (G.neighborFinset u ∩ openArc C X i0).card +
        ∑ j ∈ IX_S.erase i0, (G.neighborFinset u ∩ openArc C X j).card := by
    intro u hu
    have hu_notY : ∀ z ∈ insert w Y, z ∉ G.neighborFinset u := by
      rcases mem_insert.mp hu with rfl | hu2
      · exact fun z hz => (hdisj_ab_Y z hz).1
      · rw [mem_singleton.mp hu2]; exact fun z hz => (hdisj_ab_Y z hz).2
    have hdisj_arcs : (IX_S.erase i0 : Set (Fin C.length)).PairwiseDisjoint
        (fun j => G.neighborFinset u ∩ openArc C X j) := by
      intro a ha b hb hab
      exact (openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp (mem_erase.mp (mem_coe.mp ha)).2).1).2
        (mem_filter.mp (mem_filter.mp (mem_erase.mp (mem_coe.mp hb)).2).1).2 hab).mono
        inter_subset_right inter_subset_right
    let Srest := (IX_S.erase i0).biUnion (openArc C X)
    have hrest_card : (G.neighborFinset u ∩ Srest).card =
        ∑ j ∈ IX_S.erase i0, (G.neighborFinset u ∩ openArc C X j).card := by
      have : G.neighborFinset u ∩ Srest =
          (IX_S.erase i0).biUnion (fun j => G.neighborFinset u ∩ openArc C X j) := inter_biUnion _ _ _
      rw [this, card_biUnion hdisj_arcs]
    rw [← hrest_card]
    have hU : G.neighborFinset u =
        (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ W') ∪
        (G.neighborFinset u ∩ openArc C X i0) ∪ (G.neighborFinset u ∩ Srest) := by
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
        (G.neighborFinset u ∩ openArc C X i0) := by
      rw [Finset.disjoint_union_left]
      exact ⟨(openArc_disjoint_X hXsub hX2 i0).symm.mono inter_subset_right inter_subset_right,
        (Finset.disjoint_left.mpr fun z hzW hzO =>
          (mem_sdiff.mp (mem_erase.mp hzW).2).2 (mem_sdiff.mp (hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, hi0S, hzO⟩)).1).mono
          inter_subset_right inter_subset_right⟩
    have hd3 : Disjoint ((G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ W') ∪
        (G.neighborFinset u ∩ openArc C X i0)) (G.neighborFinset u ∩ Srest) := by
      rw [Finset.disjoint_union_left, Finset.disjoint_union_left]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact (Finset.disjoint_left.mpr fun z hzX hzR => by
          obtain ⟨j, _, hzj⟩ := mem_biUnion.mp hzR
          exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 j) hzj hzX).mono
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
          exact Finset.disjoint_left.mp (openArc_disjoint_openArc hC.2.1 hXsub hX2 hi0X hjX hjne.symm) hzO hzj).mono
          inter_subset_right inter_subset_right
    conv_lhs => rw [hU]
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  have hi0_nb_a : (G.neighborFinset a0 ∩ openArc C X i0).card = 1 := by
    have heq : G.neighborFinset a0 ∩ openArc C X i0 = {b0} := by
      ext z; rw [hopen_i0]; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, rfl | rfl⟩; exact (h1.ne rfl).elim; rfl
      · rintro rfl; exact ⟨ha0b0, Or.inr rfl⟩
    rw [heq, card_singleton]
  have hi0_nb_b : (G.neighborFinset b0 ∩ openArc C X i0).card = 1 := by
    have heq : G.neighborFinset b0 ∩ openArc C X i0 = {a0} := by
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
  have hsum_2L : ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) + 2 * (IX_S.card - 1) =
      2 * (S.card - 2) := by
    have h1 : ∑ j ∈ IX_S.erase i0, ((2 * segLen C X j - 2) + 2) =
        ∑ j ∈ IX_S.erase i0, (2 * segLen C X j) :=
      sum_congr rfl fun j hj => by
        have h2 : 2 ≤ segLen C X j := (mem_filter.mp (mem_erase.mp hj).2).2; omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_erase_of_mem hi0S] at h1
    have h2 : ∑ j ∈ IX_S.erase i0, (2 * segLen C X j) = 2 * ∑ j ∈ IX_S.erase i0, segLen C X j := by
      rw [mul_sum]
    have h3 : (∑ j ∈ IX_S.erase i0, segLen C X j) + segLen C X i0 = S.card := by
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
    have hpos : 1 ≤ W.card := Finset.card_pos.mpr ⟨w, hwW⟩
    omega
  have hda : K ≤ (G.neighborFinset a0).card := connectivity_le_neighbor_card a0
  have hdb : K ≤ (G.neighborFinset b0).card := connectivity_le_neighbor_card b0
  have hsplit_a := hdeg_split a0 (mem_insert_self a0 {b0})
  have hsplit_b := hdeg_split b0 (mem_insert_of_mem (mem_singleton_self b0))
  rw [hi0_nb_a] at hsplit_a
  rw [hi0_nb_b] at hsplit_b
  have hsum_ab_rest : 2 * ((∑ j ∈ IX_S.erase i0, (G.neighborFinset a0 ∩ openArc C X j).card) +
      (∑ j ∈ IX_S.erase i0, (G.neighborFinset b0 ∩ openArc C X j).card)) =
      ∑ j ∈ IX_S.erase i0, 2 * ((G.neighborFinset a0 ∩ openArc C X j).card +
        (G.neighborFinset b0 ∩ openArc C X j).card) := by
    rw [← sum_add_distrib, mul_sum]
  have hIX_S_pos : 1 ≤ IX_S.card := Finset.card_pos.mpr ⟨i0, hi0S⟩
  have hS_ge2 : 2 ≤ S.card := by
    have := add_sum_erase IX_S (segLen C X) hi0S
    rw [← hS_card, hi0_len] at this; omega
  have h4K : 4 * K ≤ 2 * ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) +
      2 * ((G.neighborFinset a0 ∩ W').card + (G.neighborFinset b0 ∩ W').card) + 4 +
      ∑ j ∈ IX_S.erase i0,
        2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card) := by
    linarith
  have htot : 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i0, (2 * segLen C X j - 2) =
      2 * (Fintype.card V - X.card) := by omega
  dsimp only
  refine ⟨hdisj_ab, hX_le, hW'_le, fun j hj => ⟨hper_j j hj, fun heq hj3 =>
    size2_seg3_ends_of_card2 C hc3 X a0 b0 j hj3 hdisj_ab (by
      have heq' : 2 * ((G.neighborFinset a0 ∩ openArc C X j).card +
          (G.neighborFinset b0 ∩ openArc C X j).card) = segLen C X j + segLen C X j % 2 := heq
      omega) (hno_consec_j j hj)⟩,
    h4K, htot⟩

/- ### Subcase A (`t = 2`) and Subcase B (`t ≥ 3`) for `|V| = 3 * κ + 1` -/


/- ### Generalized `size2_kill_seg3` (only requires `C[i0], C[nextX i0] ∈ N(w)` and `C[j], C[nextX j]` hit by `{a0, b0}`) -/

omit [Fintype V] in
private lemma size2_kill_seg3_gen [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (i0 j : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X)
    (hi0_len : segLen C X i0 = 2) (hj_len : segLen C X j = 3)
    (hw_x1 : G.Adj w (C[i0.val]'i0.isLt))
    (hw_x2 : G.Adj w (C[(nextX C X i0).val]'(nextX C X i0).isLt))
    (hu_hit : G.Adj (segL C i0) (C[j.val]'j.isLt) ∨ G.Adj (segR C X i0) (C[j.val]'j.isLt))
    (hv_hit : G.Adj (segL C i0) (C[(nextX C X j).val]'(nextX C X j).isLt) ∨
      G.Adj (segR C X i0) (C[(nextX C X j).val]'(nextX C X j).isLt))
    (hj_ends : (G.Adj (segL C i0) (segL C j) ∨ G.Adj (segR C X i0) (segL C j)) ∧
      (G.Adj (segL C i0) (segR C X j) ∨ G.Adj (segR C X i0) (segR C X j))) :
    False := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  have hij : i0 ≠ j := fun e => by subst e; omega
  let a0 := segL C i0
  let b0 := segR C X i0
  let aj := segL C j
  let mj := C[(j.val + 2) % C.length]'(Nat.mod_lt _ (by omega))
  let bj := segR C X j
  have hna0_aj : ¬ G.Adj a0 aj := hW2a i0 j hij hi0X hjX
  have hnb0_bj : ¬ G.Adj b0 bj := by
    let n0 := nextX C X i0
    let nj := nextX C X j
    have hn0X : C[n0.val]'n0.isLt ∈ X := (arcLen_spec hXsub hX2 i0).2.2.1
    have hnjX : C[nj.val]'nj.isLt ∈ X := (arcLen_spec hXsub hX2 j).2.2.1
    have hn_ne : n0 ≠ nj := fun e => hij (nextX_injOn hXsub hX2
      (mem_filter.mpr ⟨mem_univ i0, hi0X⟩) (mem_filter.mpr ⟨mem_univ j, hjX⟩) e)
    have hprev0 : cycPrev C.length n0.val = (i0.val + segLen C X i0) % C.length := by
      have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
      have h1 := cycAdd_pred (by omega) (by omega : 1 ≤ arcLen C X i0) n0.isLt rfl
      simpa [segLen] using h1.symm
    have hprevj : cycPrev C.length nj.val = (j.val + segLen C X j) % C.length := by
      have harc4 : arcLen C X j = 4 := by unfold segLen at hj_len; omega
      have h1 := cycAdd_pred (by omega) (by omega : 1 ≤ arcLen C X j) nj.isLt rfl
      simpa [segLen] using h1.symm
    have := hW2b n0 nj hn_ne hn0X hnjX
    simpa [b0, bj, segR, hprev0, hprevj] using this
  have hb0_aj : G.Adj b0 aj := hj_ends.1.resolve_left hna0_aj
  have ha0_bj : G.Adj a0 bj := hj_ends.2.resolve_right hnb0_bj
  let u := C[j.val]'j.isLt
  let v := C[(nextX C X j).val]'(nextX C X j).isLt
  let x1 := C[i0.val]'i0.isLt
  let x2 := C[(nextX C X i0).val]'(nextX C X i0).isLt
  have hvX : v ∈ X := (arcLen_spec hXsub hX2 j).2.2.1
  have hx2X : x2 ∈ X := (arcLen_spec hXsub hX2 i0).2.2.1
  have hu_aj : G.Adj u aj := by
    have hstep := isSimpleCycle_adj_mod hC j.val
    simpa [u, aj, segL, cycNext, Nat.mod_eq_of_lt j.isLt] using hstep
  have hv_bj : G.Adj v bj := by
    have hstep := isSimpleCycle_adj_mod hC ((j.val + segLen C X j) % C.length)
    have hmod0 : (j.val + segLen C X j) % C.length % C.length = (j.val + segLen C X j) % C.length :=
      Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have h1j : 1 ≤ arcLen C X j := (arcLen_spec hXsub hX2 j).1
    have hnext_eq : ((j.val + segLen C X j) % C.length + 1) % C.length = (nextX C X j).val := by
      dsimp only [nextX]; unfold segLen; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; congr 1; omega
    have hstep' : G.Adj bj v := by simpa [v, bj, segR, hmod0, hnext_eq] using hstep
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
    simpa [aj, segL, cycNext, mj, h1, h2] using hstep
  have hmj_bj : G.Adj mj bj := by
    have hstep := isSimpleCycle_adj_mod hC ((j.val + 2) % C.length)
    have h1 : (j.val + 2) % C.length % C.length = (j.val + 2) % C.length := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
    have h2 : ((j.val + 2) % C.length + 1) % C.length = (j.val + segLen C X j) % C.length := by
      rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    simpa [mj, bj, segR, h1, h2] using hstep
  let s0 := cycNext C.length i0.val
  have hs0 : s0 < C.length := cycNext_lt (by omega)
  let L0 := cycleArc C s0
  have hL0path := cycleArc_isSimplePath hC hs0
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  let p := (cycNext C.length j.val + C.length - s0) % C.length
  have hplt : p < C.length := Nat.mod_lt _ (by omega)
  have hsp : (s0 + p) % C.length = cycNext C.length j.val := cycSub_add hs0 (cycNext_lt (by omega))
  have harc3 : arcLen C X i0 = 3 := by unfold segLen at hi0_len; omega
  have harc4 : arcLen C X j = 4 := by unfold segLen at hj_len; omega
  have hL0_0 : L0[0]'(by omega) = a0 := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1; simp [s0, Nat.mod_eq_of_lt hs0]
  have hL0_1 : L0[1]'(by omega) = b0 := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    unfold s0 cycNext; rw [hi0_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_2 : L0[2]'(by omega) = x2 := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    dsimp only [s0, cycNext, nextX]; rw [harc3, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_last : L0[C.length - 1]'(by omega) = x1 := by
    have h1 := cycleArc_getLast hs0 hL0path.1
    rw [List.getLast_eq_getElem] at h1
    have h2 : L0[L0.length - 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
    rw [← h2, h1]; congr 1; exact cycPrev_cycNext (by omega) i0.isLt
  have hL0_p : L0[p]'(by omega) = aj := by
    rw [cycleArc_getElem hs0 hplt]; congr 1
  have hp_ge3 : 3 ≤ p := by
    by_contra! hlt
    have hdisj_ij := openArc_disjoint_openArc hC.2.1 hXsub hX2 hi0X hjX hij
    have haj_open : aj ∈ openArc C X j := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
    have hcase : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hcase with h0 | h1 | h2
    · have hp0 : L0[p]'(by omega) = L0[0]'(by omega) := by congr 1
      have heq : aj = a0 := hL0_p.symm.trans (hp0.trans hL0_0)
      have ha0_open : a0 ∈ openArc C X i0 := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hdisj_ij ha0_open (heq ▸ haj_open)
    · have hp1 : L0[p]'(by omega) = L0[1]'(by omega) := by congr 1
      have heq : aj = b0 := hL0_p.symm.trans (hp1.trans hL0_1)
      have hb0_open : b0 ∈ openArc C X i0 :=
        mem_image.mpr ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [b0, segR, hi0_len]⟩
      exact Finset.disjoint_left.mp hdisj_ij hb0_open (heq ▸ haj_open)
    · have hp2 : L0[p]'(by omega) = L0[2]'(by omega) := by congr 1
      have heq : aj = x2 := hL0_p.symm.trans (hp2.trans hL0_2)
      exact Finset.disjoint_left.mp (openArc_disjoint_X hXsub hX2 j) haj_open (heq ▸ hx2X)
  have hp_lt3 : p + 3 < C.length := by
    by_contra! hge
    have hopen_disj := openArc_disjoint_X hXsub hX2 j
    have hcase : p = C.length - 1 ∨ p = C.length - 2 ∨ p = C.length - 3 := by omega
    rcases hcase with h1 | h2 | h3
    · have hp1 : L0[p]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1
      have heq : aj = x1 := hL0_p.symm.trans (hp1.trans hL0_last)
      have haj_open : aj ∈ openArc C X j := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hopen_disj haj_open (heq ▸ hi0X)
    · have hmj_eq : L0[p + 1]'(by omega) = mj := by
        rw [cycleArc_getElem hs0 (by omega)]; congr 1
        have h' := cycAdd_succ (cycNext_lt (by omega)) hsp
        unfold cycNext at h'; rw [Nat.add_mod ((j.val + 1) % C.length), Nat.mod_mod, ← Nat.add_mod] at h'; exact h'
      have hp1 : L0[p + 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
      have heq : mj = x1 := hmj_eq.symm.trans (hp1.trans hL0_last)
      have hmj_open : mj ∈ openArc C X j := mem_image.mpr ⟨2, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
      exact Finset.disjoint_left.mp hopen_disj hmj_open (heq ▸ hi0X)
    · have hbj_eq : L0[p + 2]'(by omega) = bj := by
        rw [cycleArc_getElem hs0 (by omega)]; congr 1
        have h' : (s0 + (p + 2)) % C.length = ((s0 + p) % C.length + 2) % C.length := by
          rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        rw [h', hsp]; unfold cycNext; rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hp2 : L0[p + 2]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
      have heq : bj = x1 := hbj_eq.symm.trans (hp2.trans hL0_last)
      have hbj_open : bj ∈ openArc C X j :=
        mem_image.mpr ⟨3, mem_Icc.mpr ⟨by omega, by omega⟩, by simp [bj, segR, hj_len]⟩
      exact Finset.disjoint_left.mp hopen_disj hbj_open (heq ▸ hi0X)
  have hL0_pm1 : L0[p - 1]'(by omega) = u := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    have h1 := cycAdd_pred (by omega) (by omega) (cycNext_lt (by omega)) hsp
    rwa [cycPrev_cycNext (by omega) j.isLt] at h1
  have hL0_p1 : L0[p + 1]'(by omega) = mj := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    have h1 := cycAdd_succ (cycNext_lt (by omega)) hsp
    unfold cycNext at h1; rw [Nat.add_mod ((j.val + 1) % C.length), Nat.mod_mod, ← Nat.add_mod] at h1; exact h1
  have hL0_p2 : L0[p + 2]'(by omega) = bj := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    have h' : (s0 + (p + 2)) % C.length = ((s0 + p) % C.length + 2) % C.length := by
      rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h', hsp]; unfold cycNext; rw [hj_len, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hL0_p3 : L0[p + 3]'(by omega) = v := by
    rw [cycleArc_getElem hs0 (by omega)]; congr 1
    have h' : (s0 + (p + 3)) % C.length = ((s0 + p) % C.length + 3) % C.length := by
      rw [Nat.add_mod ((s0 + p) % C.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    rw [h', hsp]; dsimp only [cycNext, nextX]; rw [harc4, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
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
    have hw_notL0 : w ∉ L0 := fun h => hw (mem_cycleArc.mp h)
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
  have hDcyc : IsSimpleCycle G D :=
    ⟨by omega, hDnodup, hDchain, hDne, by rw [hDlast, hDhead]; exact hw_x1.symm⟩
  have := hCmax D hDcyc
  omega


/- ### Reusable Double-Star, `X`-degree balance, `(W2c)` endpoint bound, and `r_2 = 0` at `3κ + 1` -/

/- ### `r_2 = 0` impossibility for ALL `|V| ≤ 3 * κ + 4` and ALL `κ ≥ 5` -/


private lemma pigeonhole_finset_min {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.Nonempty) (f : α → ℕ) :
    ∃ x ∈ U, U.card * f x ≤ ∑ y ∈ U, f y := by
  obtain ⟨x, hxU, hxmin⟩ := Finset.exists_min_image U f hU
  refine ⟨x, hxU, ?_⟩
  calc U.card * f x = ∑ _y ∈ U, f x := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ U, f y := sum_le_sum hxmin

/- ### Generalized `R_3` count bound on any `i0 ∈ good_R2` -/

private lemma size2_good_seg3_count [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset)
    (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (i0 : Fin C.length) (hi0X : C[i0.val]'i0.isLt ∈ X) (hi0_len : segLen C X i0 = 2)
    (hw_x1 : G.Adj w (C[i0.val]'i0.isLt))
    (hw_x2 : G.Adj w (C[(nextX C X i0).val]'(nextX C X i0).isLt))
    (hbal_seg : ∀ j ∈ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter (fun i => 2 ≤ segLen C X i) |>.erase i0,
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) ≤
        segLen C X j + segLen C X j % 2 ∧
      (2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card) =
          segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
        (G.Adj (segL C i0) (segL C j) ∨ G.Adj (segR C X i0) (segL C j)) ∧
        (G.Adj (segL C i0) (segR C X j) ∨ G.Adj (segR C X i0) (segR C X j))))
    (hdisj_ab : Disjoint (G.neighborFinset (segL C i0)) (G.neighborFinset (segR C X i0))) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let R3 := IX_S.filter (fun i => segLen C X i = 3)
    let a0 := segL C i0
    let b0 := segR C X i0
    let mX := X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card)
    let r3Loss := ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card))
    2 * R3.card ≤ 4 * mX + r3Loss := by
  classical
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R3 := IX_S.filter (fun i => segLen C X i = 3)
  let a0 := segL C i0
  let b0 := segR C X i0
  let M := X \ ((G.neighborFinset a0 ∩ X) ∪ (G.neighborFinset b0 ∩ X))
  have hM_card : M.card = X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card) := by
    have hsub : (G.neighborFinset a0 ∩ X) ∪ (G.neighborFinset b0 ∩ X) ⊆ X :=
      union_subset inter_subset_right inter_subset_right
    have hd : Disjoint (G.neighborFinset a0 ∩ X) (G.neighborFinset b0 ∩ X) :=
      hdisj_ab.mono inter_subset_left inter_subset_left
    rw [card_sdiff_of_subset hsub, card_union_of_disjoint hd]
  let R3_bad := R3.filter (fun j => C[j.val]'j.isLt ∈ M ∨ C[(nextX C X j).val]'(nextX C X j).isLt ∈ M)
  let R3_good := R3.filter (fun j => ¬ (C[j.val]'j.isLt ∈ M ∨ C[(nextX C X j).val]'(nextX C X j).isLt ∈ M))
  have hR3_split : R3_bad.card + R3_good.card = R3.card :=
    Finset.card_filter_add_card_filter_not (s := R3)
      (p := fun j => C[j.val]'j.isLt ∈ M ∨ C[(nextX C X j).val]'(nextX C X j).isLt ∈ M)
  have hbad_le : R3_bad.card ≤ 2 * M.card := by
    let BL := R3.filter (fun j => C[j.val]'j.isLt ∈ M)
    let BR := R3.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ M)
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
      have hinj : Set.InjOn (fun j : Fin C.length => C[(nextX C X j).val]'(nextX C X j).isLt) (BR : Set (Fin C.length)) :=
        fun a ha b hb heq => nextX_injOn hXsub hX2
          (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
          (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
          (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq))
      have himg : BR.image (fun j : Fin C.length => C[(nextX C X j).val]'(nextX C X j).isLt) ⊆ M := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hj).2
      rw [← card_image_of_injOn hinj]; exact card_le_card himg
    exact (card_le_card hsub).trans ((card_union_le BL BR).trans (by omega))
  have hgood_loss : 2 * R3_good.card ≤ ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card)) := by
    calc 2 * R3_good.card = ∑ _j ∈ R3_good, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R3_good, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card)) := by
          refine sum_le_sum fun j hj => ?_
          have hjR3 : j ∈ R3 := (mem_filter.mp hj).1
          have hjS : j ∈ IX_S := (mem_filter.mp hjR3).1
          have hj3 : segLen C X j = 3 := (mem_filter.mp hjR3).2
          have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
          have hjne : j ≠ i0 := fun e => by subst e; omega
          have hbal := hbal_seg j (mem_erase.mpr ⟨hjne, hjS⟩)
          have hnotM := (mem_filter.mp hj).2
          have hu_notM : C[j.val]'j.isLt ∉ M := fun h => hnotM (Or.inl h)
          have hv_notM : C[(nextX C X j).val]'(nextX C X j).isLt ∉ M := fun h => hnotM (Or.inr h)
          have hu_hit : G.Adj a0 (C[j.val]'j.isLt) ∨ G.Adj b0 (C[j.val]'j.isLt) := by
            by_contra hnone
            exact hu_notM (mem_sdiff.mpr ⟨hjX, by simp [G.mem_neighborFinset, not_or.mp hnone]⟩)
          have hv_hit : G.Adj a0 (C[(nextX C X j).val]'(nextX C X j).isLt) ∨
              G.Adj b0 (C[(nextX C X j).val]'(nextX C X j).isLt) := by
            by_contra hnone
            exact hv_notM (mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 j).2.2.1,
              by simp [G.mem_neighborFinset, not_or.mp hnone]⟩)
          have hne_eq : 2 * ((G.neighborFinset a0 ∩ openArc C X j).card +
              (G.neighborFinset b0 ∩ openArc C X j).card) ≠ segLen C X j + segLen C X j % 2 := fun heq =>
            size2_kill_seg3_gen htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i0 j hi0X hjX hi0_len hj3
              hw_x1 hw_x2 hu_hit hv_hit (hbal.2 heq hj3)
          have hle : 2 * ((G.neighborFinset a0 ∩ openArc C X j).card +
              (G.neighborFinset b0 ∩ openArc C X j).card) ≤ segLen C X j + segLen C X j % 2 := hbal.1
          rw [hj3] at hle hne_eq ⊢
          omega
      _ ≤ ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card)) :=
          sum_le_sum_of_subset (filter_subset _ _)
  dsimp only
  change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset a0 ∩ X).card + (G.neighborFinset b0 ∩ X).card)) +
    ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset a0 ∩ openArc C X j).card + (G.neighborFinset b0 ∩ openArc C X j).card))
  omega


private def IsCycleEdge (D : List V) (u v : V) : Prop :=
  ∃ idx : Fin D.length, D[idx.val]'idx.isLt = u ∧
    D[(idx.val + 1) % D.length]'(Nat.mod_lt _ (by have := idx.isLt; omega)) = v

omit [Fintype V] [DecidableEq V] in
private lemma isCycleEdge_adj {D : List V} (hD : IsSimpleCycle G D) {u v : V} (he : IsCycleEdge D u v) :
    G.Adj u v := by
  obtain ⟨idx, h1, h2⟩ := he
  simpa [Nat.mod_eq_of_lt idx.isLt, h1, h2] using isSimpleCycle_adj_mod hD idx.val

omit [Fintype V] [DecidableEq V] in
private lemma isCycleEdge_mem_left {D : List V} {u v : V} (he : IsCycleEdge D u v) : u ∈ D := by
  obtain ⟨idx, h1, _⟩ := he; rw [← h1]; exact List.getElem_mem _

omit [Fintype V] [DecidableEq V] in
private lemma isCycleEdge_mem_right {D : List V} {u v : V} (he : IsCycleEdge D u v) : v ∈ D := by
  obtain ⟨idx, _, h2⟩ := he; rw [← h2]; exact List.getElem_mem _

omit [Fintype V] [DecidableEq V] in
private lemma cycle_cut_path_fwd
    (D : List V) (hD : IsSimpleCycle G D) {u v : V} (he : IsCycleEdge D u v) :
    ∃ (P : List V) (hP : IsSimplePath G P), P.length = D.length ∧
      P.head hP.1 = v ∧ P.getLast hP.1 = u ∧ ∀ z, z ∈ P ↔ z ∈ D := by
  obtain ⟨idx, hdu, hdv⟩ := he
  have hD3 : 3 ≤ D.length := hD.1
  let j := (idx.val + 1) % D.length
  have hj : j < D.length := Nat.mod_lt _ (by omega)
  let P := cycleArc D j
  have hP : IsSimplePath G P := cycleArc_isSimplePath hD hj
  have hPlen : P.length = D.length := cycleArc_length (by omega)
  refine ⟨P, hP, hPlen, ?_, ?_, fun z => mem_cycleArc⟩
  · rw [List.head_eq_getElem_zero, cycleArc_getElem hj (by omega)]
    simpa [j, Nat.add_zero, Nat.mod_eq_of_lt hj] using hdv
  · rw [List.getLast_eq_getElem]
    have hget : P[P.length - 1]'(by omega) = P[D.length - 1]'(by omega) := by congr 1; omega
    rw [hget, cycleArc_getElem hj (by omega)]
    have hmod : (j + (D.length - 1)) % D.length = idx.val := by
      dsimp only [j]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show idx.val + 1 + (D.length - 1) = idx.val + D.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt idx.isLt]
    simpa [hmod] using hdu

omit [Fintype V] [DecidableEq V] in
private lemma cycle_cut_path_rev
    (D : List V) (hD : IsSimpleCycle G D) {u v : V} (he : IsCycleEdge D u v) :
    ∃ (P : List V) (hP : IsSimplePath G P), P.length = D.length ∧
      P.head hP.1 = u ∧ P.getLast hP.1 = v ∧ ∀ z, z ∈ P ↔ z ∈ D := by
  obtain ⟨Q, hQ, hQlen, hQhead, hQlast, hQmem⟩ := cycle_cut_path_fwd D hD he
  have hRne : Q.reverse ≠ [] := by simp [hQ.1]
  have hR : IsSimplePath G Q.reverse := ⟨hRne, List.nodup_reverse.mpr hQ.2.1, isChain_reverse hQ.2.2⟩
  refine ⟨Q.reverse, hR, by simp [hQlen], ?_, ?_, fun z => by simp [hQmem]⟩
  · rw [List.head_reverse]; exact hQlast
  · rw [List.getLast_reverse]; exact hQhead

private structure SegReplace (V : Type) where
  x1 : V
  a : V
  b : V
  x2 : V
  w : V

omit [Fintype V] [DecidableEq V] in
private lemma cycle_replace_pair
    (D : List V) (hD : IsSimpleCycle G D) (hD4 : 4 ≤ D.length)
    (k : ℕ) (hk : k < D.length) (w : V) (hw : w ∉ D)
    (hadj_prev : G.Adj (D[(k + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega))) w)
    (hadj_next : G.Adj w (D[(k + 2) % D.length]'(Nat.mod_lt _ (by omega)))) :
    let a := D[k]'hk
    let b := D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega))
    ∃ D' : List V,
      IsSimpleCycle G D' ∧
      D'.length = D.length - 1 ∧
      (∀ z : V, z ∈ D' ↔ z = w ∨ (z ∈ D ∧ z ≠ a ∧ z ≠ b)) ∧
      (∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → IsCycleEdge D u v → IsCycleEdge D' u v) := by
  classical
  let a := D[k]'hk
  let b := D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega))
  let A := cycleArc D k
  have hApath : IsSimplePath G A := cycleArc_isSimplePath hD hk
  have hAlen : A.length = D.length := cycleArc_length (by omega)
  have hA0 : A[0]'(by omega) = a := by rw [cycleArc_getElem hk (by omega)]; simp [a, Nat.mod_eq_of_lt hk]
  have hA1 : A[1]'(by omega) = b := by rw [cycleArc_getElem hk (by omega)]
  let R := A.drop 2
  have hRlen : R.length = D.length - 2 := by simp [R, hAlen]
  have hRne : R ≠ [] := by intro h; rw [h] at hRlen; simp at hRlen; omega
  have hRnd : R.Nodup := hApath.2.1.drop
  have hRchain : R.IsChain G.Adj := hApath.2.2.drop 2
  have hw_notR : w ∉ R := fun h => hw (mem_cycleArc.mp (List.mem_of_mem_drop h))
  let D' := w :: R
  have hD'len : D'.length = D.length - 1 := by simp [D', hRlen]; omega
  have hD'nd : D'.Nodup := List.nodup_cons.mpr ⟨hw_notR, hRnd⟩
  have hR0 : R[0]'(by omega) = D[(k + 2) % D.length]'(Nat.mod_lt _ (by omega)) := by
    simp only [R, List.getElem_drop, Nat.add_zero]; rw [cycleArc_getElem hk (by omega)]
  have hRlast : R.getLast hRne = D[(k + D.length - 1) % D.length]'(Nat.mod_lt _ (by omega)) := by
    rw [List.getLast_eq_getElem]; simp only [R, List.getElem_drop, hRlen]
    have h1 : A[2 + (D.length - 2 - 1)]'(by omega) = A[D.length - 1]'(by omega) := by congr 1; omega
    rw [h1, cycleArc_getElem hk (by omega)]; congr 1; rw [show k + (D.length - 1) = k + D.length - 1 by omega]
  have hD'chain : D'.IsChain G.Adj := by
    refine List.isChain_cons.mpr ⟨fun x hx => ?_, hRchain⟩
    have hx0 : x = R[0]'(by omega) := by
      rw [← List.head_eq_getElem_zero hRne]; rw [List.head?_eq_some_head hRne] at hx
      exact (Option.some.inj hx).symm
    rw [hx0, hR0]; exact hadj_next
  have hD'cyc : IsSimpleCycle G D' :=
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
      · refine Or.inr ⟨mem_cycleArc.mp (List.mem_of_mem_drop hzR), ?_, ?_⟩
        · intro hza; subst hza
          have hnd2 : ([a, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp hnd2).1 (List.mem_cons_of_mem b hzR)
        · intro hzb; subst hzb
          have hnd2 : ([a, b] ++ R).Nodup := hA_split ▸ hApath.2.1
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd2).2).1 hzR
    · rintro (rfl | ⟨hzD, hza, hzb⟩)
      · exact Or.inl rfl
      · right; have hzA : z ∈ A := mem_cycleArc.mpr hzD; rw [hA_split] at hzA
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hzA
        rcases hzA with rfl | rfl | hzR
        · exact (hza rfl).elim
        · exact (hzb rfl).elim
        · exact hzR
  have hedge : ∀ u v : V, u ≠ a → u ≠ b → v ≠ a → v ≠ b → IsCycleEdge D u v → IsCycleEdge D' u v := by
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
    have hAu : A[m]'(by omega) = u := by rw [cycleArc_getElem hk hm_lt]; simpa [hkm] using hdu
    have hAv : A[(m + 1) % D.length]'(by rw [hAlen]; exact Nat.mod_lt _ (by omega)) = v := by
      rw [cycleArc_getElem hk (Nat.mod_lt _ (by omega))]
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
private lemma cycle_replace_pair_by_edges
    (D : List V) (hD : IsSimpleCycle G D) (hD4 : 4 ≤ D.length)
    (r : SegReplace V) (hw : r.w ∉ D)
    (he1 : IsCycleEdge D r.x1 r.a) (he2 : IsCycleEdge D r.a r.b) (he3 : IsCycleEdge D r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2) :
    ∃ D' : List V,
      IsSimpleCycle G D' ∧
      D'.length = D.length - 1 ∧
      (∀ z : V, z ∈ D' ↔ z = r.w ∨ (z ∈ D ∧ z ≠ r.a ∧ z ≠ r.b)) ∧
      (∀ u v : V, u ≠ r.a → u ≠ r.b → v ≠ r.a → v ≠ r.b → IsCycleEdge D u v → IsCycleEdge D' u v) := by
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
  simpa [hka, hkb] using cycle_replace_pair D hD hD4 k.val k.isLt r.w hw hadj_prev hadj_next


/- ### 3. `c_plus_two_forbids_cross_edge`: Universal `|C| + 2` Cycle Lemma -/

omit [Fintype V] [DecidableEq V] in
private lemma c_plus_two_forbids_cross_edge
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hC4 : 4 ≤ C.length)
    (r : SegReplace V) (u : V)
    (hw : r.w ∉ C) (hu : u ∉ C) (hu_ne : u ≠ r.w)
    (he1 : IsCycleEdge C r.x1 r.a) (he2 : IsCycleEdge C r.a r.b) (he3 : IsCycleEdge C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (x y : V) (he : IsCycleEdge C x y)
    (hx_a : x ≠ r.a) (hx_b : x ≠ r.b) (hy_a : y ≠ r.a) (hy_b : y ≠ r.b)
    (hcases : (G.Adj u r.a ∧ ((G.Adj u x ∧ G.Adj r.b y) ∨ (G.Adj u y ∧ G.Adj r.b x))) ∨
              (G.Adj u r.b ∧ ((G.Adj u x ∧ G.Adj r.a y) ∨ (G.Adj u y ∧ G.Adj r.a x)))) :
    False := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_pair_by_edges C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : IsCycleEdge D x y := hDedge x y hx_a hx_b hy_a hy_b he
  have hab : G.Adj r.a r.b := isCycleEdge_adj hC he2
  have haC : r.a ∈ C := isCycleEdge_mem_left he2
  have hbC : r.b ∈ C := isCycleEdge_mem_right he2
  have hkill : ∀ (P : List V) (hP : IsSimplePath G P) (v1 v2 v3 : V),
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
    have hD2cyc : IsSimpleCycle G D2 := ⟨hD2len3, hD2nd, hD2ch, hD2ne, by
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
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
    exact hkill P hP u r.a r.b hPlen hPmem (by simp [hua_ne, hub_ne, hab.ne])
      (by simp [List.isChain_cons_cons, hua, hab])
      (fun h => hu_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hux.symm) (by rw [hPhead]; exact hby)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
    exact hkill P hP u r.a r.b hPlen hPmem (by simp [hua_ne, hub_ne, hab.ne])
      (by simp [List.isChain_cons_cons, hua, hab])
      (fun h => hu_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact huy.symm) (by rw [hPhead]; exact hbx)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
    exact hkill P hP u r.b r.a hPlen hPmem (by simp [hub_ne, hua_ne, hab.ne.symm])
      (by simp [List.isChain_cons_cons, hub, hab.symm])
      (fun h => hu_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hux.symm) (by rw [hPhead]; exact hay)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
    exact hkill P hP u r.b r.a hPlen hPmem (by simp [hub_ne, hua_ne, hab.ne.symm])
      (by simp [List.isChain_cons_cons, hub, hab.symm])
      (fun h => hu_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact huy.symm) (by rw [hPhead]; exact hax)

/- ### 4. `t3_w1_hit_forbids_w2_neighbor_ends`: `t = 3` `[w1, a_p, b_p]` Hamiltonian path -/

private lemma t3_w1_hit_forbids_w2_neighbor_ends
    (C : List V) (hC : IsSimpleCycle G C)
    (r : SegReplace V) (w1 w2 : V)
    (hcard : C.length + 3 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (hw : r.w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ r.w) (hw2_ne : w2 ≠ r.w) (hw12_ne : w1 ≠ w2)
    (he1 : IsCycleEdge C r.x1 r.a) (he2 : IsCycleEdge C r.a r.b) (he3 : IsCycleEdge C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (u v : V) (he : IsCycleEdge C u v)
    (hu_a : u ≠ r.a) (hu_b : u ≠ r.b) (hv_a : v ≠ r.a) (hv_b : v ≠ r.b)
    (hcases : (G.Adj w1 r.a ∧ ((G.Adj w2 u ∧ (G.Adj w1 v ∨ G.Adj r.b v)) ∨
                               (G.Adj w2 v ∧ (G.Adj w1 u ∨ G.Adj r.b u)))) ∨
              (G.Adj w1 r.b ∧ ((G.Adj w2 u ∧ (G.Adj w1 v ∨ G.Adj r.a v)) ∨
                               (G.Adj w2 v ∧ (G.Adj w1 u ∨ G.Adj r.a u))))) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_pair_by_edges C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : IsCycleEdge D u v := hDedge u v hu_a hu_b hv_a hv_b he
  have hab : G.Adj r.a r.b := isCycleEdge_adj hC he2
  have haC : r.a ∈ C := isCycleEdge_mem_left he2
  have hbC : r.b ∈ C := isCycleEdge_mem_right he2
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
  have hbuild : ∀ (P : List V) (hP : IsSimplePath G P) (v1 v2 v3 : V),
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
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
    rcases h_v with h1v | hbv
    · exact hbuild P hP w1 r.a r.b hPlen hPmem (by simp [hw1a_ne, hw1b_ne, hab.ne])
        (by simp [List.isChain_cons_cons, hw1a, hab])
        (fun h => hw1_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h))
        hw12_ne.symm hw2a_ne hw2b_ne (by rw [hPhead]; exact hw2u) (by rw [hPlast]; exact h1v.symm)
    · exact hbuild P hP r.b r.a w1 hPlen hPmem (by simp [hab.ne.symm, hw1b_ne.symm, hw1a_ne.symm])
        (by simp [List.isChain_cons_cons, hab.symm, hw1a.symm])
        (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
        hw2b_ne hw2a_ne hw12_ne.symm (by rw [hPhead]; exact hw2u) (by rw [hPlast]; exact hbv.symm)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
    rcases h_u with h1u | hbu
    · exact hbuild P hP w1 r.a r.b hPlen hPmem (by simp [hw1a_ne, hw1b_ne, hab.ne])
        (by simp [List.isChain_cons_cons, hw1a, hab])
        (fun h => hw1_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h))
        hw12_ne.symm hw2a_ne hw2b_ne (by rw [hPhead]; exact hw2v) (by rw [hPlast]; exact h1u.symm)
    · exact hbuild P hP r.b r.a w1 hPlen hPmem (by simp [hab.ne.symm, hw1b_ne.symm, hw1a_ne.symm])
        (by simp [List.isChain_cons_cons, hab.symm, hw1a.symm])
        (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
        hw2b_ne hw2a_ne hw12_ne.symm (by rw [hPhead]; exact hw2v) (by rw [hPlast]; exact hbu.symm)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
    rcases h_v with h1v | hav
    · exact hbuild P hP w1 r.b r.a hPlen hPmem (by simp [hw1b_ne, hw1a_ne, hab.ne.symm])
        (by simp [List.isChain_cons_cons, hw1b, hab.symm])
        (fun h => hw1_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h))
        hw12_ne.symm hw2b_ne hw2a_ne (by rw [hPhead]; exact hw2u) (by rw [hPlast]; exact h1v.symm)
    · exact hbuild P hP r.a r.b w1 hPlen hPmem (by simp [hab.ne, hw1a_ne.symm, hw1b_ne.symm])
        (by simp [List.isChain_cons_cons, hab, hw1b.symm])
        (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
        hw2a_ne hw2b_ne hw12_ne.symm (by rw [hPhead]; exact hw2u) (by rw [hPlast]; exact hav.symm)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
    rcases h_u with h1u | hau
    · exact hbuild P hP w1 r.b r.a hPlen hPmem (by simp [hw1b_ne, hw1a_ne, hab.ne.symm])
        (by simp [List.isChain_cons_cons, hw1b, hab.symm])
        (fun h => hw1_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h))
        hw12_ne.symm hw2b_ne hw2a_ne (by rw [hPhead]; exact hw2v) (by rw [hPlast]; exact h1u.symm)
    · exact hbuild P hP r.a r.b w1 hPlen hPmem (by simp [hab.ne, hw1a_ne.symm, hw1b_ne.symm])
        (by simp [List.isChain_cons_cons, hab, hw1b.symm])
        (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
        hw2a_ne hw2b_ne hw12_ne.symm (by rw [hPhead]; exact hw2v) (by rw [hPlast]; exact hau.symm)


/- ### 6. `clockwise_c_plus_one_no_2path`: Universal `|C| + 1` Clockwise Forbidden 2-Path -/

omit [Fintype V] [DecidableEq V] in
private lemma clockwise_c_plus_one_no_2path
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w : V) (hw : w ∉ C)
    (j : ℕ) (hj : j < C.length)
    (pi pk : ℕ) (hpi3 : 3 ≤ pi) (hpik : pi + 2 ≤ pk) (hpk : pk < C.length)
    (hw_i : G.Adj w ((cycleArc C j)[pi]'(by rw [cycleArc_length (by omega)]; omega)))
    (hw_k : G.Adj w ((cycleArc C j)[(pk + 1) % C.length]'(by rw [cycleArc_length (by omega)]; exact Nat.mod_lt _ (by omega))))
    (hij : G.Adj ((cycleArc C j)[pi + 1]'(by rw [cycleArc_length (by omega)]; omega))
                 ((cycleArc C j)[2]'(by rw [cycleArc_length (by omega)]; omega)))
    (hjk : G.Adj ((cycleArc C j)[1]'(by rw [cycleArc_length (by omega)]; omega))
                 ((cycleArc C j)[pk]'(by rw [cycleArc_length (by omega)]; omega))) :
    False := by
  classical
  let L0 := cycleArc C j
  have hL0path : IsSimplePath G L0 := cycleArc_isSimplePath hC hj
  have hL0len : L0.length = C.length := cycleArc_length (by omega)
  have hw_notL0 : w ∉ L0 := fun h => hw (mem_cycleArc.mp h)
  let A0 := L0.take 2
  let P1 := (L0.drop 2).take (pi - 1)
  let P2r := (L0.drop (pi + 1)).take (pk - pi)
  let P2 := P2r.reverse
  let A3 := L0.drop (pk + 1)
  let P3 := A3 ++ A0
  have hsplit : L0 = A0 ++ P1 ++ P2r ++ A3 := by
    have h1 : L0 = A0 ++ L0.drop 2 := (List.take_append_drop 2 L0).symm
    have h2 : L0.drop 2 = P1 ++ L0.drop (pi + 1) := by
      have := (List.take_append_drop (pi - 1) (L0.drop 2)).symm
      rw [List.drop_drop, show 2 + (pi - 1) = pi + 1 by omega] at this; exact this
    have h3 : L0.drop (pi + 1) = P2r ++ A3 := by
      have := (List.take_append_drop (pk - pi) (L0.drop (pi + 1))).symm
      rw [List.drop_drop, show pi + 1 + (pk - pi) = pk + 1 by omega] at this; exact this
    rw [h1, h2, h3]; simp [List.append_assoc]
  have hperm : (P3 ++ P2 ++ P1).Perm L0 := by
    have h1 : (A3 ++ A0 ++ P2r.reverse ++ P1).Perm (A3 ++ A0 ++ P2r ++ P1) :=
      List.Perm.append_right P1 (List.Perm.append_left (A3 ++ A0) (List.reverse_perm P2r))
    have h2 : (A3 ++ A0 ++ P2r ++ P1).Perm (A0 ++ A3 ++ P2r ++ P1) :=
      List.Perm.append_right P1 (List.Perm.append_right P2r List.perm_append_comm)
    have h3 : (A3 ++ P2r ++ P1).Perm (P1 ++ P2r ++ A3) := by
      have ha : (A3 ++ P2r ++ P1).Perm (P1 ++ (A3 ++ P2r)) := List.perm_append_comm
      have hb : (P1 ++ (A3 ++ P2r)).Perm (P1 ++ (P2r ++ A3)) :=
        List.Perm.append_left P1 List.perm_append_comm
      have hc : P1 ++ (P2r ++ A3) = P1 ++ P2r ++ A3 := by simp [List.append_assoc]
      exact ha.trans (hb.trans (hc ▸ List.Perm.refl _))
    have h4 : (A0 ++ A3 ++ P2r ++ P1).Perm (A0 ++ P1 ++ P2r ++ A3) := by
      have ha : A0 ++ A3 ++ P2r ++ P1 = A0 ++ (A3 ++ P2r ++ P1) := by simp [List.append_assoc]
      have hb : A0 ++ (P1 ++ P2r ++ A3) = A0 ++ P1 ++ P2r ++ A3 := by simp [List.append_assoc]
      rw [ha, ← hb]; exact List.Perm.append_left A0 h3
    exact (h1.trans (h2.trans h4)).trans (hsplit ▸ List.Perm.refl L0)
  have hA0len : A0.length = 2 := by simp [A0, hL0len]; omega
  have hP1len : P1.length = pi - 1 := by simp [P1, hL0len]; omega
  have hP2rlen : P2r.length = pk - pi := by simp [P2r, hL0len]; omega
  have hP2len : P2.length = pk - pi := by simp [P2, hP2rlen]
  have hA3len : A3.length = C.length - (pk + 1) := by simp [A3, hL0len]
  have hA0ne : A0 ≠ [] := by intro h; rw [h] at hA0len; simp at hA0len
  have hP1ne : P1 ≠ [] := by intro h; rw [h] at hP1len; simp at hP1len; omega
  have hP2rne : P2r ≠ [] := by intro h; rw [h] at hP2rlen; simp at hP2rlen; omega
  have hP2ne : P2 ≠ [] := by simp [P2, hP2rne]
  have hP3ne : P3 ≠ [] := by simp [P3, hA0ne]
  have hA0_0 : A0[0]'(by omega) = L0[0]'(by omega) := by simp [A0]
  have hA0_1 : A0[1]'(by omega) = L0[1]'(by omega) := by simp [A0]
  have hA0head : A0.head hA0ne = L0[0]'(by omega) := by rw [List.head_eq_getElem_zero]; exact hA0_0
  have hA0last : A0.getLast hA0ne = L0[1]'(by omega) := by
    rw [List.getLast_eq_getElem]; simpa [hA0len] using hA0_1
  have hP1head : P1.head hP1ne = L0[2]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [P1]
  have hP1last : P1.getLast hP1ne = L0[pi]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp only [P1, hP1len, List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hP2rhead : P2r.head hP2rne = L0[pi + 1]'(by omega) := by
    rw [List.head_eq_getElem_zero]; simp [P2r]
  have hP2rlast : P2r.getLast hP2rne = L0[pk]'(by omega) := by
    rw [List.getLast_eq_getElem]; simp only [P2r, hP2rlen, List.getElem_take, List.getElem_drop]
    congr 1; omega
  have hP2head : P2.head hP2ne = L0[pk]'(by omega) := by rw [List.head_reverse]; exact hP2rlast
  have hP2last : P2.getLast hP2ne = L0[pi + 1]'(by omega) := by rw [List.getLast_reverse]; exact hP2rhead
  have hP3last : P3.getLast hP3ne = L0[1]'(by omega) := by
    dsimp only [P3]; rw [List.getLast_append_of_ne_nil _ hA0ne]; exact hA0last
  have hP3ch : P3.IsChain G.Adj := by
    by_cases hA3e : A3 = []
    · simp only [P3, hA3e, List.nil_append]; exact hL0path.2.2.take 2
    · refine isChain_append_of_adj (hL0path.2.2.drop (pk + 1)) (hL0path.2.2.take 2) hA3e hA0ne ?_
      rw [hA0head]; dsimp only [A3]; rw [List.getLast_drop]
      rw [List.getLast_eq_getElem]
      have h1 : L0[L0.length - 1]'(by omega) = L0[C.length - 1]'(by omega) := by congr 1; omega
      rw [h1, cycleArc_getElem hj (by omega), cycleArc_getElem hj (by omega)]
      have hstep := isSimpleCycle_adj_mod hC (j + (C.length - 1))
      have hm1 : (j + (C.length - 1) + 1) % C.length = (j + 0) % C.length := by
        rw [show j + (C.length - 1) + 1 = j + C.length by omega, Nat.add_mod_right, Nat.add_zero]
      simpa [hm1] using hstep
  have hP3head_adj : G.Adj w (P3.head hP3ne) := by
    by_cases hA3e : A3 = []
    · have hlen0 : C.length - (pk + 1) = 0 := by rw [← hA3len, hA3e]; rfl
      have hmod0 : (pk + 1) % C.length = 0 := by rw [show pk + 1 = C.length by omega, Nat.mod_self]
      have hhe : P3.head hP3ne = L0[0]'(by omega) := by simp only [P3, hA3e, List.nil_append]; exact hA0head
      rw [hhe]; simpa [L0, hmod0] using hw_k
    · have hlt : pk + 1 < C.length := by
        by_contra! hge; exact hA3e (List.eq_nil_of_length_eq_zero (by omega))
      have hmod : (pk + 1) % C.length = pk + 1 := Nat.mod_eq_of_lt hlt
      have hhe : P3.head hP3ne = L0[pk + 1]'(by omega) := by
        dsimp only [P3]; rw [List.head_append_of_ne_nil hA3e, List.head_eq_getElem_zero]; simp [A3]
      rw [hhe]; simpa [L0, hmod] using hw_k
  let D := w :: (P3 ++ P2 ++ P1)
  have hDnd : D.Nodup := List.nodup_cons.mpr ⟨fun h => hw_notL0 (hperm.subset h), hperm.nodup_iff.mpr hL0path.2.1⟩
  have hP32ch : (P3 ++ P2).IsChain G.Adj :=
    isChain_append_of_adj hP3ch (isChain_reverse ((hL0path.2.2.drop (pi + 1)).take (pk - pi))) hP3ne hP2ne
      (by rw [hP3last, hP2head]; exact hjk)
  have hP321ch : (P3 ++ P2 ++ P1).IsChain G.Adj :=
    isChain_append_of_adj hP32ch ((hL0path.2.2.drop 2).take (pi - 1)) (by simp [hP3ne]) hP1ne
      (by rw [List.getLast_append_of_ne_nil _ hP2ne, hP2last, hP1head]; exact hij)
  have hDch : D.IsChain G.Adj := by
    refine List.isChain_cons.mpr ⟨fun x hx => ?_, hP321ch⟩
    have hne : P3 ++ P2 ++ P1 ≠ [] := by simp [hP3ne]
    rw [List.head?_eq_some_head hne] at hx
    have hxeq : x = (P3 ++ P2 ++ P1).head hne := (Option.some.inj hx).symm
    rw [hxeq, List.head_append_of_ne_nil (by simp [hP3ne]), List.head_append_of_ne_nil hP3ne]
    exact hP3head_adj
  have hDlen : D.length = C.length + 1 := by
    simp only [D, List.length_cons, hperm.length_eq, hL0len]
  have hDcyc : IsSimpleCycle G D := ⟨by omega, hDnd, hDch, List.cons_ne_nil w _, by
    rw [List.getLast_cons (by simp [hP3ne]), List.getLast_append_of_ne_nil _ hP1ne, hP1last, List.head_cons]
    exact hw_i.symm⟩
  have := hCmax D hDcyc
  omega


omit [Fintype V] [DecidableEq V] in
private lemma cycle_replace_many :
    ∀ (rs : List (SegReplace V)) (C : List V),
      IsSimpleCycle G C →
      rs.length + 3 ≤ C.length →
      (rs.map (·.w)).Nodup →
      (∀ r ∈ rs, r.w ∉ C) →
      (∀ r ∈ rs, IsCycleEdge C r.x1 r.a ∧ IsCycleEdge C r.a r.b ∧ IsCycleEdge C r.b r.x2 ∧
        G.Adj r.x1 r.w ∧ G.Adj r.w r.x2) →
      (∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 ≠ r2 →
        r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
        r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b) →
      rs.Nodup →
      ∃ D : List V,
        IsSimpleCycle G D ∧
        D.length = C.length - rs.length ∧
        (∀ z : V, z ∈ D ↔ (∃ r ∈ rs, z = r.w) ∨ (z ∈ C ∧ ∀ r ∈ rs, z ≠ r.a ∧ z ≠ r.b)) ∧
        (∀ u v : V, (∀ r ∈ rs, u ≠ r.a ∧ u ≠ r.b ∧ v ≠ r.a ∧ v ≠ r.b) →
          IsCycleEdge C u v → IsCycleEdge D u v) := by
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
      cycle_replace_pair_by_edges C hC hC4 r0 (hWout r0 (List.mem_cons_self ..))
        hE0.1 hE0.2.1 hE0.2.2.1 hE0.2.2.2.1 hE0.2.2.2.2
    have htl_ndW : (tl.map (·.w)).Nodup := (List.nodup_cons.mp hndW).2
    have hr0w_not_tlW : r0.w ∉ tl.map (·.w) := (List.nodup_cons.mp hndW).1
    have htl_Wout : ∀ r ∈ tl, r.w ∉ C1 := by
      intro r hr hw1
      rcases (hC1mem r.w).mp hw1 with hEq | ⟨hInC, _, _⟩
      · exact hr0w_not_tlW (List.mem_map.mpr ⟨r, hr, hEq⟩)
      · exact hWout r (List.mem_cons_of_mem r0 hr) hInC
    have htl_Edges : ∀ r ∈ tl, IsCycleEdge C1 r.x1 r.a ∧ IsCycleEdge C1 r.a r.b ∧
        IsCycleEdge C1 r.b r.x2 ∧ G.Adj r.x1 r.w ∧ G.Adj r.w r.x2 := by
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

/- ### 4. General `t`-Insertion Surgery: No Directed Path of `t` Size-2 Segments -/

omit [Fintype V] [DecidableEq V] in
/-- Build the alternating chain `[b_1, a_1, b_2, a_2, ..., b_m, a_m]` from a list of pairs `(a_k, b_k)`
with `G.Adj a_k b_k` and cross-edges `G.Adj a_k b_{k+1}`. -/
private lemma seg_chain_build :
    ∀ (ps : List (V × V)) (hne : ps ≠ []),
      (∀ p ∈ ps, G.Adj p.1 p.2) →
      ps.IsChain (fun p q => G.Adj p.1 q.2) →
      (ps.map Prod.fst).Nodup →
      (ps.map Prod.snd).Nodup →
      (∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2) →
      ∃ (L : List V) (hL : IsSimplePath G L),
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

/-- Universal `t`-Insertion Hamiltonian Path Theorem:
Suppose `C` is a simple cycle with `C.length + rs.length + 1 = Fintype.card V`,
`rs` is a non-empty list of disjoint size-2 segment replacements (with distinct external vertices `r.w ∉ C`),
`wLast ∉ C` is an external vertex distinct from all `r.w`, and `(uLast, vLast)` is a cycle edge of `C`
disjoint from all replaced pairs `{r.a, r.b}` with `G.Adj vLast wLast`, and the cross-edges
`a_1 ~ b_2 ~ ... ~ a_m ~ uLast` hold. Then `G` has a Hamiltonian path!
(This covers BOTH `t = 2` Double-Insertion for arbitrary segment `j ≠ i`, AND general `t`-Insertion
for `t - 1` size-2 segments in `R_2`!) -/
private lemma general_t_insertion_hamiltonian
    (C : List V) (hC : IsSimpleCycle G C)
    (rs : List (SegReplace V)) (hrs_ne : rs ≠ [])
    (wLast : V) (hwLast_notC : wLast ∉ C) (hwLast_notW : ∀ r ∈ rs, wLast ≠ r.w)
    (hcard : C.length + rs.length + 1 = Fintype.card V)
    (hClen : rs.length + 3 ≤ C.length)
    (hndW : (rs.map (·.w)).Nodup)
    (hWout : ∀ r ∈ rs, r.w ∉ C)
    (hEdges : ∀ r ∈ rs, IsCycleEdge C r.x1 r.a ∧ IsCycleEdge C r.a r.b ∧ IsCycleEdge C r.b r.x2 ∧
      G.Adj r.x1 r.w ∧ G.Adj r.w r.x2)
    (hDisj : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 ≠ r2 →
      r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
      r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b)
    (hndRs : rs.Nodup)
    (uLast vLast : V) (heLast : IsCycleEdge C uLast vLast)
    (hLast_disj : ∀ r ∈ rs, uLast ≠ r.a ∧ uLast ≠ r.b ∧ vLast ≠ r.a ∧ vLast ≠ r.b)
    (hLast_w : G.Adj vLast wLast)
    (hChain : rs.IsChain (fun r1 r2 => G.Adj r1.a r2.b))
    (hCrossLast : G.Adj (rs.getLast hrs_ne).a uLast) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_many rs C hC hClen hndW hWout hEdges hDisj hndRs
  have heD : IsCycleEdge D uLast vLast := hDedge uLast vLast hLast_disj heLast
  obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
  let ps : List (V × V) := rs.map (fun r => (r.a, r.b))
  have hps_ne : ps ≠ [] := by simp [ps, hrs_ne]
  have hps_adj : ∀ p ∈ ps, G.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    obtain ⟨idx, h1, h2⟩ := (hEdges r hr).2.1
    have := isSimpleCycle_adj_mod hC idx.val
    simpa [Nat.mod_eq_of_lt idx.isLt, h1, h2] using this
  have hps_chain : ps.IsChain (fun p q => G.Adj p.1 q.2) := by
    dsimp only [ps]
    rw [List.isChain_map]
    exact hChain
  have hps_nd1 : (ps.map Prod.fst).Nodup := by
    have hmap : ps.map Prod.fst = rs.map (·.a) := by simp [ps, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_map_iff_inj_on hndRs]
    intro r1 h1 r2 h2 heq
    by_contra hne
    exact (hDisj r1 h1 r2 h2 hne).1 heq
  have hps_nd2 : (ps.map Prod.snd).Nodup := by
    have hmap : ps.map Prod.snd = rs.map (·.b) := by simp [ps, List.map_map, Function.comp_def]
    rw [hmap, List.nodup_map_iff_inj_on hndRs]
    intro r1 h1 r2 h2 heq
    by_contra hne
    exact (hDisj r1 h1 r2 h2 hne).2.2.2.1 heq
  have hps_disj12 : ∀ p ∈ ps, ∀ q ∈ ps, p.1 ≠ q.2 := by
    intro p hp q hq
    obtain ⟨r1, hr1, rfl⟩ := List.mem_map.mp hp
    obtain ⟨r2, hr2, rfl⟩ := List.mem_map.mp hq
    by_cases h12 : r1 = r2
    · subst h12
      exact (hps_adj (r1.a, r1.b) (List.mem_map.mpr ⟨r1, hr1, rfl⟩)).ne
    · exact (hDisj r1 hr1 r2 hr2 h12).2.1
  obtain ⟨L, hL, hLlen, _, hLlast, hLmem⟩ :=
    seg_chain_build ps hps_ne hps_adj hps_chain hps_nd1 hps_nd2 hps_disj12
  have hLlast_eq : L.getLast hL.1 = (rs.getLast hrs_ne).a := by
    rw [hLlast]
    dsimp only [ps]
    rw [List.getLast_map]
  have hL_disj_P : ∀ z, z ∈ L → z ∉ P := by
    intro z hzL hzP
    obtain ⟨p, hp, hzp⟩ := (hLmem z).mp hzL
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    have hzD : z ∈ D := (hPmem z).mp hzP
    rcases (hDmem z).mp hzD with ⟨r', hr', rfl⟩ | ⟨_, hnot_ab⟩
    · have hzC : r'.w ∈ C := by
        rcases hzp with h1 | h2
        · obtain ⟨idx, ha, _⟩ := (hEdges r hr).2.1; rw [h1, ← ha]; exact List.getElem_mem _
        · obtain ⟨idx, _, hb⟩ := (hEdges r hr).2.1; rw [h2, ← hb]; exact List.getElem_mem _
      exact hWout r' hr' hzC
    · exact hzp.elim (hnot_ab r hr).1 (hnot_ab r hr).2
  have hwLast_notP : wLast ∉ P := by
    intro hmem
    rcases (hDmem wLast).mp ((hPmem wLast).mp hmem) with ⟨r, hr, hEq⟩ | ⟨hInC, _⟩
    · exact hwLast_notW r hr hEq
    · exact hwLast_notC hInC
  have hwLast_notL : wLast ∉ L := by
    intro hmem
    obtain ⟨p, hp, hzp⟩ := (hLmem wLast).mp hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    rcases hzp with h1 | h2
    · obtain ⟨idx, ha, _⟩ := (hEdges r hr).2.1; exact hwLast_notC (h1 ▸ ha ▸ List.getElem_mem _)
    · obtain ⟨idx, _, hb⟩ := (hEdges r hr).2.1; exact hwLast_notC (h2 ▸ hb ▸ List.getElem_mem _)
  let H := L ++ P ++ [wLast]
  have hLP_nd : (L ++ P).Nodup :=
    List.nodup_append.mpr ⟨hL.2.1, hP.2.1, fun z hzL y hyP heq => hL_disj_P z hzL (heq ▸ hyP)⟩
  have hH_nd : H.Nodup :=
    List.nodup_append.mpr ⟨hLP_nd, List.nodup_singleton wLast, fun z hzLP y hyw heq => by
      simp only [List.mem_singleton] at hyw; subst hyw; subst heq
      exact (List.mem_append.mp hzLP).elim hwLast_notL hwLast_notP⟩
  have hLP_ch : (L ++ P).IsChain G.Adj :=
    isChain_append_of_adj hL.2.2 hP.2.2 hL.1 hP.1 (by rw [hLlast_eq, hPhead]; exact hCrossLast)
  have hH_ch : H.IsChain G.Adj :=
    isChain_append_of_adj hLP_ch (List.isChain_singleton wLast) (by simp [hL.1]) (by simp)
      (by rw [List.getLast_append_of_ne_nil _ hP.1, hPlast, List.head_singleton]; exact hLast_w)
  have hH_len : H.length = Fintype.card V := by
    simp only [H, List.length_append, List.length_singleton, hLlen, hPlen, hDlen, ps, List.length_map]
    omega
  exact hamiltonian_of_list_chain H ⟨by simp [H], hH_nd, hH_ch⟩ hH_len

/-- Reverse-orientation `t = 2` Double-Insertion: if `r` replaces `seg_i = [a_i, b_i]` by `w`,
`uLast -> vLast` is a cycle edge disjoint from `{a_i, b_i}` (e.g. `C[j] -> a_j`),
`G.Adj b_i vLast` and `G.Adj uLast w2`, then `G` has a Hamiltonian path! -/
private lemma t2_double_insertion_rev_hamiltonian
    (C : List V) (hC : IsSimpleCycle G C)
    (r : SegReplace V) (w2 : V)
    (hcard : C.length + 2 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (hw : r.w ∉ C) (hw2 : w2 ∉ C) (hw2_ne : w2 ≠ r.w)
    (he1 : IsCycleEdge C r.x1 r.a) (he2 : IsCycleEdge C r.a r.b) (he3 : IsCycleEdge C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (uLast vLast : V) (heLast : IsCycleEdge C uLast vLast)
    (hu_a : uLast ≠ r.a) (hu_b : uLast ≠ r.b) (hv_a : vLast ≠ r.a) (hv_b : vLast ≠ r.b)
    (hcross : G.Adj r.b vLast) (hw2_u : G.Adj uLast w2) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_pair_by_edges C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : IsCycleEdge D uLast vLast := hDedge uLast vLast hu_a hu_b hv_a hv_b heLast
  obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
  have hab : G.Adj r.a r.b := by
    obtain ⟨idx, h1, h2⟩ := he2
    have := isSimpleCycle_adj_mod hC idx.val
    simpa [Nat.mod_eq_of_lt idx.isLt, h1, h2] using this
  have ha_inC : r.a ∈ C := by obtain ⟨idx, h1, _⟩ := he2; rw [← h1]; exact List.getElem_mem _
  have hb_inC : r.b ∈ C := by obtain ⟨idx, _, h2⟩ := he2; rw [← h2]; exact List.getElem_mem _
  have ha_notP : r.a ∉ P := fun h => by
    rcases (hDmem r.a).mp ((hPmem r.a).mp h) with hEq | ⟨_, hne, _⟩
    · exact hw (hEq ▸ ha_inC)
    · exact hne rfl
  have hb_notP : r.b ∉ P := fun h => by
    rcases (hDmem r.b).mp ((hPmem r.b).mp h) with hEq | ⟨_, _, hne⟩
    · exact hw (hEq ▸ hb_inC)
    · exact hne rfl
  have hw2_notP : w2 ∉ P := fun h => by
    rcases (hDmem w2).mp ((hPmem w2).mp h) with hEq | ⟨hInC, _, _⟩
    · exact hw2_ne hEq
    · exact hw2 hInC
  have hH_nd : ([r.a, r.b] ++ P ++ [w2]).Nodup := by
    have h1 : ([r.a, r.b] ++ P).Nodup := by
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hab.ne, ha_notP⟩, hb_notP, hP.2.1⟩
    refine List.nodup_append.mpr ⟨h1, List.nodup_singleton w2, fun z hz1 y hyw heq => ?_⟩
    simp only [List.mem_singleton] at hyw; subst hyw; subst heq
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hz1
    rcases hz1 with h1 | h2 | h3
    · exact hw2 (h1 ▸ ha_inC)
    · exact hw2 (h2 ▸ hb_inC)
    · exact hw2_notP h3
  have h1ch : ([r.a, r.b] ++ P).IsChain G.Adj :=
    isChain_append_of_adj (by simp [List.isChain_cons_cons, hab]) hP.2.2 (by simp) hP.1
      (by rw [List.getLast_cons (by simp), List.getLast_singleton, hPhead]; exact hcross)
  have hH_ch : ([r.a, r.b] ++ P ++ [w2]).IsChain G.Adj :=
    isChain_append_of_adj h1ch (List.isChain_singleton w2) (by simp) (by simp)
      (by rw [List.getLast_append_of_ne_nil _ hP.1, hPlast, List.head_singleton]; exact hw2_u)
  have hH_len : ([r.a, r.b] ++ P ++ [w2]).length = Fintype.card V := by
    simp only [List.length_append, List.length_cons, List.length_nil, hPlen, hDlen]; omega
  exact hamiltonian_of_list_chain ([r.a, r.b] ++ P ++ [w2]) ⟨by simp, hH_nd, hH_ch⟩ hH_len


omit [Fintype V] in
private lemma seg_isCycleEdges
    (C : List V) (hC : IsSimpleCycle G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (i : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) :
    IsCycleEdge C (C[i.val]'i.isLt) (segL C i) ∧
    IsCycleEdge C (segR C X i) (C[(nextX C X i).val]'(nextX C X i).isLt) ∧
    (segLen C X i = 2 → IsCycleEdge C (segL C i) (segR C X i)) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  have h2a : 2 ≤ arcLen C X i := two_le_arcLen hXsub hX2 hW1b i hiX
  refine ⟨⟨i, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨⟨(i.val + segLen C X i) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [nextX]
    congr 1
    rw [Nat.mod_add_mod]
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    rw [Nat.add_assoc, hadd]
  · intro hlen2
    refine ⟨⟨(i.val + 1) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [segR]
    congr 1
    rw [Nat.mod_add_mod, hlen2]

omit [Fintype V] in
private lemma seg_disjoint_of_ne
    (C : List V) (hC : IsSimpleCycle G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (i1 i2 : Fin C.length) (hi1X : C[i1.val]'i1.isLt ∈ X) (hi2X : C[i2.val]'i2.isLt ∈ X)
    (h1 : 2 ≤ segLen C X i1) (h2 : 2 ≤ segLen C X i2) (hne : i1 ≠ i2) :
    segL C i1 ≠ segL C i2 ∧ segL C i1 ≠ segR C X i2 ∧
    segR C X i1 ≠ segL C i2 ∧ segR C X i1 ≠ segR C X i2 ∧
    C[i1.val]'i1.isLt ≠ segL C i2 ∧ C[i1.val]'i1.isLt ≠ segR C X i2 ∧
    C[(nextX C X i1).val]'(nextX C X i1).isLt ≠ segL C i2 ∧
    C[(nextX C X i1).val]'(nextX C X i1).isLt ≠ segR C X i2 := by
  have hd_arc := openArc_disjoint_openArc hC.2.1 hXsub hX2 hi1X hi2X hne
  have hd_X := openArc_disjoint_X hXsub hX2 i2
  have hL1 : segL C i1 ∈ openArc C X i1 :=
    mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hR1 : segR C X i1 ∈ openArc C X i1 :=
    mem_image.mpr ⟨segLen C X i1, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hL2 : segL C i2 ∈ openArc C X i2 :=
    mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hR2 : segR C X i2 ∈ openArc C X i2 :=
    mem_image.mpr ⟨segLen C X i2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hnx1X : C[(nextX C X i1).val]'(nextX C X i1).isLt ∈ X := (arcLen_spec hXsub hX2 i1).2.2.1
  exact ⟨
    fun e => Finset.disjoint_left.mp hd_arc hL1 (e ▸ hL2),
    fun e => Finset.disjoint_left.mp hd_arc hL1 (e ▸ hR2),
    fun e => Finset.disjoint_left.mp hd_arc hR1 (e ▸ hL2),
    fun e => Finset.disjoint_left.mp hd_arc hR1 (e ▸ hR2),
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hL2) hi1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hR2) hi1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hL2) hnx1X,
    fun e => Finset.disjoint_left.mp hd_X (e ▸ hR2) hnx1X⟩


/- ### Piece 1 Graph & Combinatorics Weapons -/

omit [Fintype V] in
private def segMid (C : List V) (i : Fin C.length) : V :=
  C[(i.val + 2) % C.length]'(Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt))

omit [Fintype V] in
private noncomputable def segIX (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (univ : Finset (Fin C.length)).filter (fun t => C[t.val]'t.isLt ∈ X)

omit [Fintype V] in
private noncomputable def segIXS (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (segIX C X).filter (fun t => 2 ≤ segLen C X t)

omit [Fintype V] in
private noncomputable def segR2 (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (segIXS C X).filter (fun t => segLen C X t = 2)

omit [Fintype V] in
private noncomputable def segR3 (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (segIXS C X).filter (fun t => segLen C X t = 3)

omit [Fintype V] in
private noncomputable def segR4 (C : List V) (X : Finset V) : Finset (Fin C.length) :=
  (segIXS C X).filter (fun t => 4 ≤ segLen C X t)

omit [Fintype V] in
private lemma openArc_R2_eq
    (C : List V) (hC : IsSimpleCycle G C)
    (X : Finset V) (_hXsub : X ⊆ C.toFinset) (_hX2 : 2 ≤ X.card)
    (i : Fin C.length) (hi2 : segLen C X i = 2) :
    openArc C X i = {segL C i, segR C X i} ∧ G.Adj (segL C i) (segR C X i) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  refine ⟨?_, ?_⟩
  · ext z
    simp only [openArc, hi2, mem_image, Finset.mem_Icc, mem_insert, mem_singleton, segL, segR, cycNext]
    constructor
    · rintro ⟨m, ⟨hm1, hm2⟩, rfl⟩
      have hmc : m = 1 ∨ m = 2 := by omega
      rcases hmc with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨1, ⟨le_rfl, by omega⟩, rfl⟩
      · exact ⟨2, ⟨by omega, le_rfl⟩, rfl⟩
  · have hstep := isSimpleCycle_adj_mod hC (cycNext C.length i.val)
    have h1 : cycNext C.length i.val % C.length = cycNext C.length i.val :=
      Nat.mod_eq_of_lt (cycNext_lt hc0)
    have h2 : (cycNext C.length i.val + 1) % C.length = (i.val + segLen C X i) % C.length := by
      rw [hi2]; unfold cycNext; rw [Nat.mod_add_mod]
    simpa [segL, segR, h1, h2] using hstep

omit [Fintype V] in
private lemma openArc_R3_eq
    (C : List V) (hC : IsSimpleCycle G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (j : Fin C.length) (hj3 : segLen C X j = 3) :
    openArc C X j = {segL C j, segMid C j, segR C X j} ∧
    segL C j ≠ segMid C j ∧ segMid C j ≠ segR C X j ∧ segL C j ≠ segR C X j ∧
    IsCycleEdge C (segL C j) (segMid C j) ∧ IsCycleEdge C (segMid C j) (segR C X j) ∧
    G.Adj (segL C j) (segMid C j) ∧ G.Adj (segMid C j) (segR C X j) := by
  have hc3 : 3 ≤ C.length := hC.1
  have hc0 : 0 < C.length := by omega
  have hlt : arcLen C X j < C.length := (arcLen_spec hXsub hX2 j).2.1
  have h4lt : 4 ≤ C.length := by unfold segLen at hj3; omega
  have he1 : IsCycleEdge C (segL C j) (segMid C j) := by
    refine ⟨⟨(j.val + 1) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [segMid]; congr 1; rw [Nat.mod_add_mod]
  have he2 : IsCycleEdge C (segMid C j) (segR C X j) := by
    refine ⟨⟨(j.val + 2) % C.length, Nat.mod_lt _ hc0⟩, rfl, ?_⟩
    dsimp only [segR]; congr 1; rw [hj3, Nat.mod_add_mod]
  have ha1 : G.Adj (segL C j) (segMid C j) := isCycleEdge_adj hC he1
  have ha2 : G.Adj (segMid C j) (segR C X j) := isCycleEdge_adj hC he2
  have hneLR : segL C j ≠ segR C X j := by
    intro e
    have hinj := (List.Nodup.getElem_inj_iff hC.2.1).mp e
    dsimp only [segL, segR, cycNext] at hinj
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
  have hopen : openArc C X j = {segL C j, segMid C j, segR C X j} := by
    ext z
    simp only [openArc, hj3, mem_image, Finset.mem_Icc, mem_insert, mem_singleton, segL, segMid, segR, cycNext]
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

/-- Reverse-orientation general `t`-Insertion: if `rs` is a nonempty list of pairwise-disjoint
replaced size-2 segments forming a cross-edge chain `r_1.a ~ r_2.b ~ ... ~ r_m.a`, `uLast -> vLast`
is a cycle edge disjoint from all `{r.a, r.b}` with `G.Adj uLast wLast` and
`G.Adj vLast (rs.head hrs_ne).b`, then `G` has a Hamiltonian path! -/
private lemma general_t_insertion_rev_hamiltonian
    (C : List V) (hC : IsSimpleCycle G C)
    (rs : List (SegReplace V)) (hrs_ne : rs ≠ [])
    (wLast : V) (hwLast_notC : wLast ∉ C) (hwLast_notW : ∀ r ∈ rs, wLast ≠ r.w)
    (hcard : C.length + rs.length + 1 = Fintype.card V)
    (hClen : rs.length + 3 ≤ C.length)
    (hndW : (rs.map (·.w)).Nodup)
    (hWout : ∀ r ∈ rs, r.w ∉ C)
    (hEdges : ∀ r ∈ rs, IsCycleEdge C r.x1 r.a ∧ IsCycleEdge C r.a r.b ∧ IsCycleEdge C r.b r.x2 ∧
      G.Adj r.x1 r.w ∧ G.Adj r.w r.x2)
    (hDisj : ∀ r1 ∈ rs, ∀ r2 ∈ rs, r1 ≠ r2 →
      r1.a ≠ r2.a ∧ r1.a ≠ r2.b ∧ r1.b ≠ r2.a ∧ r1.b ≠ r2.b ∧
      r1.x1 ≠ r2.a ∧ r1.x1 ≠ r2.b ∧ r1.x2 ≠ r2.a ∧ r1.x2 ≠ r2.b)
    (hndRs : rs.Nodup)
    (uLast vLast : V) (heLast : IsCycleEdge C uLast vLast)
    (hLast_disj : ∀ r ∈ rs, uLast ≠ r.a ∧ uLast ≠ r.b ∧ vLast ≠ r.a ∧ vLast ≠ r.b)
    (hLast_w : G.Adj uLast wLast)
    (hChain : rs.IsChain (fun r1 r2 => G.Adj r1.a r2.b))
    (hCrossFirst : G.Adj vLast (rs.head hrs_ne).b) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_many rs C hC hClen hndW hWout hEdges hDisj hndRs
  have heD : IsCycleEdge D uLast vLast := hDedge uLast vLast hLast_disj heLast
  obtain ⟨P0, hP0, hP0len, hP0head, hP0last, hP0mem⟩ := cycle_cut_path_fwd D hD heD
  let P := P0.reverse
  have hPne : P ≠ [] := by simp [P, hP0.1]
  have hP : IsSimplePath G P := ⟨hPne, List.nodup_reverse.mpr hP0.2.1, isChain_reverse hP0.2.2⟩
  have hPlen : P.length = D.length := by simp [P, hP0len]
  have hPhead : P.head hPne = uLast := by rw [List.head_reverse]; exact hP0last
  have hPlast : P.getLast hPne = vLast := by rw [List.getLast_reverse]; exact hP0head
  have hPmem : ∀ z, z ∈ P ↔ z ∈ D := fun z => by simp [P, hP0mem]
  let ps : List (V × V) := rs.map (fun r => (r.a, r.b))
  have hps_ne : ps ≠ [] := by simp [ps, hrs_ne]
  have hps_adj : ∀ p ∈ ps, G.Adj p.1 p.2 := by
    intro p hp; obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact isCycleEdge_adj hC (hEdges r hr).2.1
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
    seg_chain_build ps hps_ne hps_adj hps_chain hps_nd1 hps_nd2 hps_disj12
  have hLhead_eq : L.head hL.1 = (rs.head hrs_ne).b := by
    rw [hLhead]; dsimp only [ps]; rw [List.head_map]
  have hL_disj_P : ∀ z, z ∈ L → z ∉ P := by
    intro z hzL hzP
    obtain ⟨p, hp, hzp⟩ := (hLmem z).mp hzL
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    rcases (hDmem z).mp ((hPmem z).mp hzP) with ⟨r', hr', rfl⟩ | ⟨_, hnot_ab⟩
    · exact hWout r' hr' (hzp.elim (fun e => e ▸ isCycleEdge_mem_left (hEdges r hr).2.1)
        (fun e => e ▸ isCycleEdge_mem_right (hEdges r hr).2.1))
    · exact hzp.elim (hnot_ab r hr).1 (hnot_ab r hr).2
  have hwLast_notP : wLast ∉ P := fun hmem => by
    rcases (hDmem wLast).mp ((hPmem wLast).mp hmem) with ⟨r, hr, hEq⟩ | ⟨hInC, _⟩
    · exact hwLast_notW r hr hEq
    · exact hwLast_notC hInC
  have hwLast_notL : wLast ∉ L := fun hmem => by
    obtain ⟨p, hp, hzp⟩ := (hLmem wLast).mp hmem
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    exact hwLast_notC (hzp.elim (fun e => e ▸ isCycleEdge_mem_left (hEdges r hr).2.1)
      (fun e => e ▸ isCycleEdge_mem_right (hEdges r hr).2.1))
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
/-- Segment decomposition statistics for `R2, R3, R4, r4_sum, r4_odd, al`. -/
private lemma seg_decomp_stats
    (C : List V) (hC : IsSimpleCycle G C)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)) :
    let IX_S := segIXS C X
    let R2 := segR2 C X
    let R3 := segR3 C X
    let R4 := segR4 C X
    let S := C.toFinset \ (X ∪ Y)
    let r4_sum := ∑ j ∈ R4, segLen C X j
    let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
    let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
    R2.card + R3.card + R4.card = IX_S.card ∧
    2 * R2.card + 3 * R3.card + r4_sum = S.card ∧
    (R4.card = 0 → r4_sum = 0) ∧
    4 * R4.card + r4_odd ≤ r4_sum ∧
    r4_odd ≤ R4.card ∧
    r4_sum - 2 * R4.card - r4_odd = al ∧
    (r4_sum + r4_odd) % 2 = 0 := by
  classical
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  let R3 := IX_S.filter (fun i => segLen C X i = 3)
  let R4 := IX_S.filter (fun i => 4 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  obtain ⟨_, _, _, _, hS_card, _⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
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
      by_cases e2 : segLen C X j = 2
      · exact Or.inl (Or.inl ⟨hj, e2⟩)
      · by_cases e3 : segLen C X j = 3
        · exact Or.inl (Or.inr ⟨hj, e3⟩)
        · exact Or.inr ⟨hj, by omega⟩
  have hcard_split : R2.card + R3.card + R4.card = IX_S.card := by
    rw [← card_union_of_disjoint hd23, ← card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd24, hd34⟩), hunion]
  have hs_split : 2 * R2.card + 3 * R3.card + ∑ j ∈ R4, segLen C X j = S.card := by
    rw [hS_card, ← hunion, sum_union (Finset.disjoint_union_left.mpr ⟨hd24, hd34⟩), sum_union hd23]
    have h2 : ∑ j ∈ R2, segLen C X j = 2 * R2.card := by
      rw [sum_congr rfl fun j hj => (mem_filter.mp hj).2, sum_const, smul_eq_mul, mul_comm]
    have h3 : ∑ j ∈ R3, segLen C X j = 3 * R3.card := by
      rw [sum_congr rfl fun j hj => (mem_filter.mp hj).2, sum_const, smul_eq_mul, mul_comm]
    rw [h2, h3]
  have hr4_zero : R4.card = 0 → ∑ j ∈ R4, segLen C X j = 0 := fun h => by
    rw [card_eq_zero.mp h]; simp
  have hodd_sum : (R4.filter (fun j => segLen C X j % 2 = 1)).card = ∑ j ∈ R4, segLen C X j % 2 := by
    rw [card_filter]
    exact sum_congr rfl fun j _ => by
      by_cases h : segLen C X j % 2 = 1
      · rw [if_pos h, h]
      · rw [if_neg h]; omega
  have hr4_lb : 4 * R4.card + (R4.filter (fun j => segLen C X j % 2 = 1)).card ≤ ∑ j ∈ R4, segLen C X j := by
    rw [hodd_sum, show 4 * R4.card = ∑ _j ∈ R4, 4 by rw [sum_const, smul_eq_mul, mul_comm], ← sum_add_distrib]
    exact sum_le_sum fun j hj => by have h4 := (mem_filter.mp hj).2; omega
  have hr4_odd_le : (R4.filter (fun j => segLen C X j % 2 = 1)).card ≤ R4.card :=
    card_le_card (filter_subset _ _)
  have hal_eq : (∑ j ∈ R4, segLen C X j) - 2 * R4.card - (R4.filter (fun j => segLen C X j % 2 = 1)).card =
      ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) := by
    rw [← hunion, sum_union (Finset.disjoint_union_left.mpr ⟨hd24, hd34⟩), sum_union hd23]
    have h2 : ∑ j ∈ R2, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) = 0 :=
      sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2]; rfl
    have h3 : ∑ j ∈ R3, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) = 0 :=
      sum_eq_zero fun j hj => by rw [(mem_filter.mp hj).2]; rfl
    rw [h2, h3, zero_add, zero_add, hodd_sum]
    have hadd : (∑ j ∈ R4, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))) +
        2 * R4.card + ∑ j ∈ R4, segLen C X j % 2 = ∑ j ∈ R4, segLen C X j := by
      rw [show 2 * R4.card = ∑ _j ∈ R4, 2 by rw [sum_const, smul_eq_mul, mul_comm],
        ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j hj => by have h4 := (mem_filter.mp hj).2; omega
    omega
  have heven : ((∑ j ∈ R4, segLen C X j) + (R4.filter (fun j => segLen C X j % 2 = 1)).card) % 2 = 0 := by
    rw [hodd_sum, ← sum_add_distrib]
    have h : Even (∑ j ∈ R4, (segLen C X j + segLen C X j % 2)) :=
      Finset.even_sum _ fun j _ => ⟨(segLen C X j + segLen C X j % 2) / 2, by omega⟩
    obtain ⟨m, hm⟩ := h; omega
  exact ⟨hcard_split, hs_split, hr4_zero, hr4_lb, hr4_odd_le, hal_eq, heven⟩

/-- Generalized Double-Star endpoint bound on ANY subset `T ⊆ IX_S`. -/
private lemma subset_double_star_ends_bound [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (C : List V) (hC : IsSimpleCycle G C) (w : V) (hw : w ∉ C)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hX2 : 2 ≤ X.card)
    (T : Finset (Fin C.length))
    (hT : T ⊆ ((univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)).filter
      (fun i => 2 ≤ segLen C X i)) :
    let K := vertexConnectivity G
    2 * (Y.card + 1) * T.card ≤
      (∑ i ∈ T, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      2 * (Y.card + 1) * (X.card - K) := by
  classical
  let K := vertexConnectivity G
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  change T ⊆ IX_S at hT
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (openArc C X) at hS_eq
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
    rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun y hy => (h2 y hy).symm]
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
  let TR : Finset V := T.image (fun i => C[(nextX C X i).val]'(nextX C X i).isLt)
  have hTL_sub : TL ⊆ X := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp (mem_filter.mp (hT hi)).1).2
  have hTR_sub : TR ⊆ X := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (arcLen_spec hXsub hX2 i).2.2.1
  have hTL_inj : Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (T : Set (Fin C.length)) :=
    fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hTR_inj : Set.InjOn (fun i : Fin C.length => C[(nextX C X i).val]'(nextX C X i).isLt) (T : Set (Fin C.length)) :=
    fun a ha b hb h => nextX_injOn hXsub hX2 (mem_filter.mp (hT ha)).1 (mem_filter.mp (hT hb)).1
      (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hL_sum := hsub_lb TL hTL_sub (card_image_of_injOn hTL_inj)
  have hR_sum := hsub_lb TR hTR_sub (card_image_of_injOn hTR_inj)
  have hL_le : ∑ x ∈ TL, (G.neighborFinset x ∩ insert w Y).card ≤ ∑ i ∈ T, (G.neighborFinset (segL C i) ∩ X).card := by
    rw [sum_image hTL_inj]
    refine sum_le_sum fun i hi => ?_
    have hiS := hT hi
    exact double_star_cross_XS htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
      (C[i.val]'i.isLt) (segL C i) (mem_filter.mp (mem_filter.mp hiS).1).2
      (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hiS, (hends i hiS).1⟩) (hends i hiS).2.2.2.1
  have hR_le : ∑ x ∈ TR, (G.neighborFinset x ∩ insert w Y).card ≤ ∑ i ∈ T, (G.neighborFinset (segR C X i) ∩ X).card := by
    rw [sum_image hTR_inj]
    refine sum_le_sum fun i hi => ?_
    have hiS := hT hi
    exact double_star_cross_XS htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
      (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) (arcLen_spec hXsub hX2 i).2.2.1
      (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hiS, (hends i hiS).2.1⟩) (hends i hiS).2.2.2.2
  rw [sum_add_distrib]; linarith only [hL_sum, hR_sum, hL_le, hR_le]

/-- Triangle-free bound on any contiguous sub-interval of `openArc C X j`:
for `a ≤ b` with `1 ≤ a` and `b ≤ segLen C X j`, any vertex `v` hits at most `(b - a + 2) / 2`
vertices of `{C[(j + m) % |C|] | m ∈ [a, b]}` (so `2 * deg ≤ (b - a + 1) + (b - a + 1) % 2`). -/
private lemma tri_free_subarc_deg_le [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (j : Fin C.length) (a b : ℕ) (_ha : 1 ≤ a) (_hb : b ≤ segLen C X j) (hab : a ≤ b)
    (v : V) :
    let subArc := (Finset.Icc a b).image (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)))
    2 * (G.neighborFinset v ∩ subArc).card ≤ (b - a + 1) + (b - a + 1) % 2 := by
  classical
  have hc0 : 0 < C.length := by have := hC.1; omega
  have hlen_lt : segLen C X j < C.length := by
    have := (arcLen_spec hXsub hX2 j).2.1; unfold segLen; omega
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
      (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, ha1, ha2, hadj,
        ha1.symm, ha2.symm, hadj.symm, ha1.ne, ha2.ne, hadj.ne, ha1.ne.symm, ha2.ne.symm, hadj.ne.symm])
  have hA_le : 2 * A.card ≤ L + L % 2 := by
    have h := no_consec_card_le_sharp L A hno_consec; omega
  have hsub : G.neighborFinset v ∩ (Finset.Icc a b).image
      (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ hc0)) ⊆ A.image f := by
    intro z hz
    obtain ⟨hzv, hza⟩ := mem_inter.mp hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hza
    have hm' := Finset.mem_Icc.mp hm
    refine mem_image.mpr ⟨⟨m - a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa [f, Nat.add_sub_of_le hm'.1] using (G.mem_neighborFinset v _).mp hzv
    · simp [f, Nat.add_sub_of_le hm'.1]
  have hc_le : (G.neighborFinset v ∩ (Finset.Icc a b).image
      (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ hc0))).card ≤ A.card :=
    (card_le_card hsub).trans card_image_le
  dsimp only; omega

/-- Sharp per-`w'` bounds on `N(w') ∩ S` for any `w' ∈ W'`, covering BOTH `t = 2` and `t ≥ 3`. -/
private lemma eWS_sharp_per_w' [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C) (w w' : V) (hw' : w' ∉ C) (hw'_ne : w' ≠ w)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega)))))) :
    let IX_S := segIXS C X
    let R2 := segR2 C X
    let R3 := segR3 C X
    let R4 := segR4 C X
    let S := C.toFinset \ (X ∪ Y)
    let r4_sum := ∑ j ∈ R4, segLen C X j
    let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
    let H := R2.filter (fun i => G.Adj w' (segL C i) ∨ G.Adj w' (segR C X i))
    let m_r3 := (R3.filter (fun j => G.Adj w' (segMid C j))).card
    let eR3 := ∑ j ∈ R3, (G.neighborFinset w' ∩ openArc C X j).card
    let EL_nonR2 := (R3 ∪ R4).filter (fun j => G.Adj w' (segL C j))
    let ER_nonR2 := (R3 ∪ R4).filter (fun j => G.Adj w' (segR C X j))
    H.card = ∑ i ∈ R2, ((if G.Adj w' (segL C i) then 1 else 0) + (if G.Adj w' (segR C X i) then 1 else 0)) ∧
    H.card + EL_nonR2.card + ER_nonR2.card ≤ 2 ∧
    H.card ≤ R2.card ∧
    2 * (G.neighborFinset w' ∩ S).card ≤
      2 * (H.card + EL_nonR2.card + ER_nonR2.card) + 2 * m_r3 + r4_sum - 2 * R4.card + r4_odd ∧
    eR3 ≤ R3.card + (2 - H.card) ∧
    eR3 + 2 * m_r3 ≤ 3 * R3.card ∧
    (R4.card = 0 → m_r3 = R3.card → (G.neighborFinset w' ∩ S).card ≤ R3.card + H.card) ∧
    ((∀ i ∈ IX_S, ¬ G.Adj w' (segL C i) ∧ ¬ G.Adj w' (segR C X i)) →
      2 * (G.neighborFinset w' ∩ S).card ≤ 2 * m_r3 + r4_sum - 2 * R4.card + r4_odd) := by
  classical
  have hc0 : 0 < C.length := by have := hC.1; omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  let R3 := IX_S.filter (fun i => segLen C X i = 3)
  let R4 := IX_S.filter (fun i => 4 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let r4_sum := ∑ j ∈ R4, segLen C X j
  let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
  let H := R2.filter (fun i => G.Adj w' (segL C i) ∨ G.Adj w' (segR C X i))
  let m_r3 := (R3.filter (fun j => G.Adj w' (segMid C j))).card
  let eR3 := ∑ j ∈ R3, (G.neighborFinset w' ∩ openArc C X j).card
  let EL_nonR2 := (R3 ∪ R4).filter (fun j => G.Adj w' (segL C j))
  let ER_nonR2 := (R3 ∪ R4).filter (fun j => G.Adj w' (segR C X j))
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, _ at hends
  have hprev_eq : ∀ i ∈ IX_S, segR C X i =
      C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt hc0) := by
    intro i hi
    have h2a := two_le_arcLen hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [segR, nextX]; congr 1
    have hp := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length)
      (by omega) (Nat.mod_lt _ hc0)
    unfold cycNext at hp
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hp; exact hp.symm
  let AL := IX_S.filter (fun i => G.Adj w' (segL C i))
  let AR := IX_S.filter (fun i => G.Adj w' (segR C X i))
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
    exact (hW2' w' hw' hw'_ne).2 (nextX C X a) (nextX C X b)
      (fun e => hne (nextX_injOn hXsub hX2 (mem_filter.mp (mem_filter.mp ha).1).1
        (mem_filter.mp (mem_filter.mp hb).1).1 e))
      (arcLen_spec hXsub hX2 a).2.2.1 (arcLen_spec hXsub hX2 b).2.2.1 ⟨h1, h2⟩
  have hH_not_both : ∀ i ∈ R2, ¬ (G.Adj w' (segL C i) ∧ G.Adj w' (segR C X i)) := by
    rintro i hi ⟨h1, h2⟩
    have hab := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).2
    exact htri {w', segL C i, segR C X i}
      (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, h1, h2, hab,
        h1.symm, h2.symm, hab.symm, h1.ne, h2.ne, hab.ne, h1.ne.symm, h2.ne.symm, hab.ne.symm])
  have hH_eq : H.card = ∑ i ∈ R2, ((if G.Adj w' (segL C i) then 1 else 0) + (if G.Adj w' (segR C X i) then 1 else 0)) := by
    rw [card_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases h1 : G.Adj w' (segL C i)
    · have h2 : ¬ G.Adj w' (segR C X i) := fun h => hH_not_both i hi ⟨h1, h⟩
      simp [h1, h2]
    · by_cases h2 : G.Adj w' (segR C X i)
      · simp [h1, h2]
      · simp [h1, h2]
  have hH_split : H.card = (R2.filter (fun i => G.Adj w' (segL C i))).card +
      (R2.filter (fun i => G.Adj w' (segR C X i))).card := by
    rw [hH_eq, sum_add_distrib, ← card_filter, ← card_filter]
  have hdisj2_34 : Disjoint R2 (R3 ∪ R4) := Finset.disjoint_left.mpr fun j h2 h34 => by
    have a := (mem_filter.mp h2).2
    rcases mem_union.mp h34 with h3 | h4
    · have b := (mem_filter.mp h3).2; omega
    · have b := (mem_filter.mp h4).2; omega
  have hL_tot : (R2.filter (fun i => G.Adj w' (segL C i))).card + EL_nonR2.card ≤ AL.card := by
    rw [← card_union_of_disjoint (hdisj2_34.mono (filter_subset _ _) (filter_subset _ _))]
    refine card_le_card fun i hi => ?_
    rcases mem_union.mp hi with h | h
    · exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩
    · rcases mem_union.mp (mem_filter.mp h).1 with h3 | h4
      · exact mem_filter.mpr ⟨(mem_filter.mp h3).1, (mem_filter.mp h).2⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp h4).1, (mem_filter.mp h).2⟩
  have hR_tot : (R2.filter (fun i => G.Adj w' (segR C X i))).card + ER_nonR2.card ≤ AR.card := by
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
      (∑ i ∈ R2, (G.neighborFinset w' ∩ openArc C X i).card) +
      (∑ j ∈ R3, (G.neighborFinset w' ∩ openArc C X j).card) +
      (∑ j ∈ R4, (G.neighborFinset w' ∩ openArc C X j).card) := by
    have hdisj_oa : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun i => G.neighborFinset w' ∩ openArc C X i) :=
      fun a ha b hb hne => (openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hne).mono
        inter_subset_right inter_subset_right
    have heq : G.neighborFinset w' ∩ S = IX_S.biUnion (fun i => G.neighborFinset w' ∩ openArc C X i) := by
      rw [hS_eq, Finset.inter_biUnion]
    rw [heq, card_biUnion hdisj_oa]
    have hunion : R2 ∪ R3 ∪ R4 = IX_S := by
      ext j; simp only [mem_union, mem_filter, R2, R3, R4]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hj; have h2 := (mem_filter.mp hj).2
        by_cases e2 : segLen C X j = 2
        · exact Or.inl (Or.inl ⟨hj, e2⟩)
        · by_cases e3 : segLen C X j = 3
          · exact Or.inl (Or.inr ⟨hj, e3⟩)
          · exact Or.inr ⟨hj, by omega⟩
    rw [← hunion, sum_union (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun j h2 h4 => by
      have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h4).2; omega, hdisj34⟩), sum_union hdisj23]
  have hR2_sum : ∑ i ∈ R2, (G.neighborFinset w' ∩ openArc C X i).card = H.card := by
    rw [hH_eq]
    refine sum_congr rfl fun i hi => ?_
    have ho := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).1
    have hne := (hends i (mem_filter.mp hi).1).2.2.1
    rw [ho]; by_cases h1 : G.Adj w' (segL C i) <;> by_cases h2 : G.Adj w' (segR C X i)
    · exact (hH_not_both i hi ⟨h1, h2⟩).elim
    · have : G.neighborFinset w' ∩ {segL C i, segR C X i} = {segL C i} := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl⟩; exact rfl; exact (h2 h).elim
        · rintro rfl; exact ⟨h1, Or.inl rfl⟩
      rw [this]; simp [h1, h2]
    · have : G.neighborFinset w' ∩ {segL C i, segR C X i} = {segR C X i} := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h, rfl | rfl⟩; exact (h1 h).elim; exact rfl
        · rintro rfl; exact ⟨h2, Or.inr rfl⟩
      rw [this]; simp [h1, h2]
    · have : G.neighborFinset w' ∩ {segL C i, segR C X i} = ∅ := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl | rfl⟩; exact h1 h; exact h2 h
      rw [this]; simp [h1, h2]
  have hR3_each : ∀ j ∈ R3,
      (G.neighborFinset w' ∩ openArc C X j).card =
        (if G.Adj w' (segL C j) then 1 else 0) + (if G.Adj w' (segMid C j) then 1 else 0) +
        (if G.Adj w' (segR C X j) then 1 else 0) ∧
      (G.Adj w' (segMid C j) → ¬ G.Adj w' (segL C j) ∧ ¬ G.Adj w' (segR C X j)) := by
    intro j hj
    obtain ⟨ho, hLM, hMR, hLR, _, _, ha1, ha2⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hj).2
    have hmid_no : G.Adj w' (segMid C j) → ¬ G.Adj w' (segL C j) ∧ ¬ G.Adj w' (segR C X j) := fun hm =>
      ⟨fun h1 => htri {w', segL C j, segMid C j} (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
        Set.Pairwise, h1, hm, ha1, h1.symm, hm.symm, ha1.symm, h1.ne, hm.ne, ha1.ne, h1.ne.symm, hm.ne.symm, ha1.ne.symm]),
       fun h2 => htri {w', segMid C j, segR C X j} (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
        Set.Pairwise, hm, h2, ha2, hm.symm, h2.symm, ha2.symm, hm.ne, h2.ne, ha2.ne, hm.ne.symm, h2.ne.symm, ha2.ne.symm])⟩
    refine ⟨?_, hmid_no⟩
    rw [ho, show G.neighborFinset w' ∩ {segL C j, segMid C j, segR C X j} =
        ({segL C j, segMid C j, segR C X j} : Finset V).filter (fun z => G.Adj w' z) by
      ext z; simp [mem_inter, G.mem_neighborFinset, and_comm]]
    rw [card_filter, sum_insert (by simp [hLM, hLR]), sum_insert (by simp [hMR]), sum_singleton]; omega
  have hR3_sum : eR3 = (R3.filter (fun j => G.Adj w' (segL C j))).card +
      (R3.filter (fun j => G.Adj w' (segR C X j))).card + m_r3 := by
    dsimp only [eR3, m_r3]
    rw [sum_congr rfl fun j hj => (hR3_each j hj).1, sum_add_distrib, sum_add_distrib,
      ← card_filter, ← card_filter, ← card_filter]; omega
  have hR3_1b : eR3 + 2 * m_r3 ≤ 3 * R3.card := by
    dsimp only [eR3, m_r3]
    rw [card_filter, show 2 * ∑ j ∈ R3, (if G.Adj w' (segMid C j) then 1 else 0) =
        ∑ j ∈ R3, 2 * (if G.Adj w' (segMid C j) then 1 else 0) by rw [mul_sum],
      ← sum_add_distrib, show 3 * R3.card = ∑ _j ∈ R3, 3 by rw [sum_const, smul_eq_mul, mul_comm]]
    refine sum_le_sum fun j hj => ?_
    obtain ⟨heq, hno⟩ := hR3_each j hj
    rw [heq]
    by_cases hm : G.Adj w' (segMid C j)
    · obtain ⟨h1, h2⟩ := hno hm; simp [hm, h1, h2]
    · simp only [hm, ite_false]; split_ifs <;> omega
  have hR4_each : ∀ j ∈ R4,
      2 * (G.neighborFinset w' ∩ openArc C X j).card ≤
        2 * ((if G.Adj w' (segL C j) then 1 else 0) + (if G.Adj w' (segR C X j) then 1 else 0)) +
        (segLen C X j - 2) + segLen C X j % 2 := by
    intro j hj
    have h4 : 4 ≤ segLen C X j := (mem_filter.mp hj).2
    let midArc := (Finset.Icc 2 (segLen C X j - 1)).image
      (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ hc0))
    have hsub : G.neighborFinset w' ∩ openArc C X j ⊆
        (G.neighborFinset w' ∩ {segL C j}) ∪ (G.neighborFinset w' ∩ {segR C X j}) ∪
        (G.neighborFinset w' ∩ midArc) := by
      intro z hz
      obtain ⟨hzw, hzo⟩ := mem_inter.mp hz
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
      have hm' := Finset.mem_Icc.mp hm
      by_cases hm1 : m = 1
      · subst hm1; exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hzw, mem_singleton.mpr rfl⟩))
      · by_cases hml : m = segLen C X j
        · subst hml; exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hzw, mem_singleton.mpr rfl⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hzw, mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩)
    have h1 := card_le_card hsub
    have h2 := card_union_le ((G.neighborFinset w' ∩ {segL C j}) ∪ (G.neighborFinset w' ∩ {segR C X j}))
      (G.neighborFinset w' ∩ midArc)
    have h3 := card_union_le (G.neighborFinset w' ∩ {segL C j}) (G.neighborFinset w' ∩ {segR C X j})
    have hL : (G.neighborFinset w' ∩ {segL C j}).card = if G.Adj w' (segL C j) then 1 else 0 := by
      by_cases h : G.Adj w' (segL C j)
      · rw [if_pos h, show G.neighborFinset w' ∩ {segL C j} = {segL C j} by
          ext z; simp [G.mem_neighborFinset, h]]; simp
      · rw [if_neg h, show G.neighborFinset w' ∩ {segL C j} = ∅ by
          ext z; simp [G.mem_neighborFinset]; rintro hz rfl; exact h hz]; simp
    have hR : (G.neighborFinset w' ∩ {segR C X j}).card = if G.Adj w' (segR C X j) then 1 else 0 := by
      by_cases h : G.Adj w' (segR C X j)
      · rw [if_pos h, show G.neighborFinset w' ∩ {segR C X j} = {segR C X j} by
          ext z; simp [G.mem_neighborFinset, h]]; simp
      · rw [if_neg h, show G.neighborFinset w' ∩ {segR C X j} = ∅ by
          ext z; simp [G.mem_neighborFinset]; rintro hz rfl; exact h hz]; simp
    have hmid := tri_free_subarc_deg_le htri C hC X hXsub hX2 j 2 (segLen C X j - 1) (by omega) (by omega) (by omega) w'
    have hlen : segLen C X j - 1 - 2 + 1 = segLen C X j - 2 := by omega
    have hmod : (segLen C X j - 2) % 2 = segLen C X j % 2 := by omega
    change 2 * (G.neighborFinset w' ∩ midArc).card ≤ _ at hmid
    rw [hlen, hmod] at hmid
    omega
  have hodd_sum : r4_odd = ∑ j ∈ R4, segLen C X j % 2 := by
    dsimp only [r4_odd]; rw [card_filter]
    exact sum_congr rfl fun j _ => by by_cases h : segLen C X j % 2 = 1 <;> [rw [if_pos h, h]; (rw [if_neg h]; omega)]
  have hR4_sum : 2 * (∑ j ∈ R4, (G.neighborFinset w' ∩ openArc C X j).card) ≤
      2 * ((R4.filter (fun j => G.Adj w' (segL C j))).card + (R4.filter (fun j => G.Adj w' (segR C X j))).card) +
      (r4_sum - 2 * R4.card) + r4_odd := by
    rw [mul_sum]
    calc ∑ j ∈ R4, 2 * (G.neighborFinset w' ∩ openArc C X j).card
        ≤ ∑ j ∈ R4, (2 * ((if G.Adj w' (segL C j) then 1 else 0) + (if G.Adj w' (segR C X j) then 1 else 0)) +
            (segLen C X j - 2) + segLen C X j % 2) := sum_le_sum hR4_each
      _ = 2 * ((R4.filter (fun j => G.Adj w' (segL C j))).card + (R4.filter (fun j => G.Adj w' (segR C X j))).card) +
          (∑ j ∈ R4, (segLen C X j - 2)) + r4_odd := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib, ← card_filter, ← card_filter, hodd_sum]
      _ = _ := by
          have hsub : (∑ j ∈ R4, (segLen C X j - 2)) + 2 * R4.card = r4_sum := by
            dsimp only [r4_sum]
            rw [show 2 * R4.card = ∑ _j ∈ R4, 2 by rw [sum_const, smul_eq_mul, mul_comm], ← sum_add_distrib]
            exact sum_congr rfl fun j hj => Nat.sub_add_cancel (by have := (mem_filter.mp hj).2; omega)
          omega
  have hEL_eq : EL_nonR2.card = (R3.filter (fun j => G.Adj w' (segL C j))).card +
      (R4.filter (fun j => G.Adj w' (segL C j))).card := by
    dsimp only [EL_nonR2]; rw [filter_union, card_union_of_disjoint (hdisj34.mono (filter_subset _ _) (filter_subset _ _))]
  have hER_eq : ER_nonR2.card = (R3.filter (fun j => G.Adj w' (segR C X j))).card +
      (R4.filter (fun j => G.Adj w' (segR C X j))).card := by
    dsimp only [ER_nonR2]; rw [filter_union, card_union_of_disjoint (hdisj34.mono (filter_subset _ _) (filter_subset _ _))]
  have h2R4_le : 2 * R4.card ≤ r4_sum := by
    dsimp only [r4_sum]
    calc 2 * R4.card = ∑ _j ∈ R4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R4, segLen C X j := sum_le_sum fun j hj => by have := (mem_filter.mp hj).2; omega
  have hmain_cap : 2 * (G.neighborFinset w' ∩ S).card ≤
      2 * (H.card + EL_nonR2.card + ER_nonR2.card) + 2 * m_r3 + r4_sum - 2 * R4.card + r4_odd := by
    omega
  have hm_le : m_r3 ≤ R3.card := card_le_card (filter_subset _ _)
  have heR3_1a : eR3 ≤ R3.card + (2 - H.card) := by
    rw [hR3_sum]; omega
  have hr40_imp : R4.card = 0 → m_r3 = R3.card → (G.neighborFinset w' ∩ S).card ≤ R3.card + H.card := by
    intro hr40 hm_eq
    have hR4_e : R4 = ∅ := card_eq_zero.mp hr40
    have hsum4 : ∑ j ∈ R4, (G.neighborFinset w' ∩ openArc C X j).card = 0 := by rw [hR4_e]; simp
    have hall_m : ∀ j ∈ R3, G.Adj w' (segMid C j) := by
      have hsub := Finset.eq_of_subset_of_card_le (filter_subset (fun j => G.Adj w' (segMid C j)) R3) (by omega)
      intro j hj; rw [← hsub] at hj; exact (mem_filter.mp hj).2
    have hR3_le : eR3 ≤ R3.card := by
      dsimp only [eR3]
      calc ∑ j ∈ R3, (G.neighborFinset w' ∩ openArc C X j).card
          ≤ ∑ _j ∈ R3, 1 := sum_le_sum fun j hj => by
              obtain ⟨heq, hno⟩ := hR3_each j hj
              have hm := hall_m j hj; obtain ⟨h1, h2⟩ := hno hm
              rw [heq]; simp [hm, h1, h2]
        _ = R3.card := by rw [sum_const, smul_eq_mul, mul_one]
    omega
  have hno_ends : (∀ i ∈ IX_S, ¬ G.Adj w' (segL C i) ∧ ¬ G.Adj w' (segR C X i)) →
      2 * (G.neighborFinset w' ∩ S).card ≤ 2 * m_r3 + r4_sum - 2 * R4.card + r4_odd := by
    intro hno
    have hH0 : H.card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun i hi h =>
      h.elim (hno i (mem_filter.mp hi).1).1 (hno i (mem_filter.mp hi).1).2)
    have hEL0 : EL_nonR2.card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj =>
      (hno j (by rcases mem_union.mp hj with h3 | h4 <;> exact (mem_filter.mp ‹_›).1)).1)
    have hER0 : ER_nonR2.card = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun j hj =>
      (hno j (by rcases mem_union.mp hj with h3 | h4 <;> exact (mem_filter.mp ‹_›).1)).2)
    omega
  exact ⟨hH_eq, hends_le2, hH_le_R2, hmain_cap, heR3_1a, hR3_1b, hr40_imp, hno_ends⟩

/-- Key `R2`-vs-`R3` midpoint-exclusion lemma: if `m_j` (`j ∈ R3`) hits `{a_i, b_i}` (`i ∈ R2`),
then neither `a_j` nor `b_j` has any edge to `{a_i, b_i}`, and `m_j` hits exactly one of `{a_i, b_i}`. -/
private lemma r2_r3_mid_exclusion [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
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
    (hi2 : segLen C X i = 2) (hj3 : segLen C X j = 3) :
    ((G.Adj (segMid C j) (segL C i) ∨ G.Adj (segMid C j) (segR C X i)) →
      (G.neighborFinset (segL C j) ∩ openArc C X i).card +
      (G.neighborFinset (segR C X j) ∩ openArc C X i).card = 0 ∧
      (G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 1) ∧
    (G.neighborFinset (segMid C j) ∩ openArc C X i).card ≤ 1 ∧
    2 * (G.neighborFinset (segMid C j) ∩ openArc C X i).card ≤
      4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i) ∩ openArc C X j).card) := by
  classical
  have hc0 : 0 < C.length := by have := hC.1; omega
  obtain ⟨hopen_i, hab_i⟩ := openArc_R2_eq C hC X hXsub hX2 i hi2
  obtain ⟨hopen_j, hLM, hMR, hLR, _, _, hajmj, hmjbj⟩ := openArc_R3_eq C hC X hXsub hX2 j hj3
  obtain ⟨_, _, _, hS_eq, _, _⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  have hnot_both_m : ¬ (G.Adj (segMid C j) (segL C i) ∧ G.Adj (segMid C j) (segR C X i)) := by
    rintro ⟨h1, h2⟩
    exact htri {segMid C j, segL C i, segR C X i}
      (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, h1, h2, hab_i,
        h1.symm, h2.symm, hab_i.symm, h1.ne, h2.ne, hab_i.ne, h1.ne.symm, h2.ne.symm, hab_i.ne.symm])
  have hm_le1 : (G.neighborFinset (segMid C j) ∩ openArc C X i).card ≤ 1 := by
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
    dsimp only [d]; have := cycSub_add i.isLt j.isLt; exact this
  have hspec_i := arcLen_spec hXsub hX2 i
  have harc_i : arcLen C X i = 3 := by unfold segLen at hi2; omega
  have hd_ge3 : 3 ≤ d := by
    by_contra! hlt
    have hne0 : d ≠ 0 := fun h0 => hij (Fin.ext (by rw [← hd_add, h0, Nat.add_zero, Nat.mod_eq_of_lt i.isLt]))
    have := hspec_i.2.2.2 d (by omega) (by omega)
    exact this (by simpa [hd_add] using hjX)
  have hd_le : d + 4 ≤ C.length := by
    by_contra! hgt
    have hpos : 1 ≤ C.length - d := by omega
    have hle3 : C.length - d ≤ 3 := by omega
    have hspec_j := arcLen_spec hXsub hX2 j
    have harc_j : arcLen C X j = 4 := by unfold segLen at hj3; omega
    have hmod : (j.val + (C.length - d)) % C.length = i.val := by
      rw [← hd_add, Nat.mod_add_mod, show i.val + d + (C.length - d) = i.val + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    exact hspec_j.2.2.2 (C.length - d) hpos (by omega) (by simpa [hmod] using hiX)
  have hjS : j ∈ ((univ : Finset (Fin C.length)).filter (fun t => C[t.val]'t.isLt ∈ X)).filter
      (fun t => 2 ≤ segLen C X t) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hjX⟩, by omega⟩
  have hmemS : ∀ z ∈ openArc C X j, z ∉ X ∪ Y := fun z hz =>
    (mem_sdiff.mp (hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, hz⟩)).2
  have hnotX_i : ∀ s, 1 ≤ s → s ≤ 2 → C[(i.val + s) % C.length]'(Nat.mod_lt _ hc0) ∉ X :=
    fun s hs1 hs2 => hspec_i.2.2.2 s hs1 (by omega)
  have hi_nextX : C[(i.val + 2 + 1) % C.length]'(Nat.mod_lt _ hc0) ∈ X := by
    simpa [harc_i, Nat.add_assoc] using hspec_i.2.2.1
  have hpos_aj : C[(i.val + (d + 1)) % C.length]'(Nat.mod_lt _ hc0) = segL C j := by
    dsimp only [segL, cycNext]; congr 1
    rw [show i.val + (d + 1) = (i.val + d) + 1 by omega, ← Nat.mod_add_mod, hd_add]
  have hpos_mj : C[(i.val + (d + 2)) % C.length]'(Nat.mod_lt _ hc0) = segMid C j := by
    dsimp only [segMid]; congr 1
    rw [show i.val + (d + 2) = (i.val + d) + 2 by omega, ← Nat.mod_add_mod, hd_add]
  have hpos_bj : C[(i.val + (d + 3)) % C.length]'(Nat.mod_lt _ hc0) = segR C X j := by
    dsimp only [segR]; congr 1
    rw [hj3, show i.val + (d + 3) = (i.val + d) + 3 by omega, ← Nat.mod_add_mod, hd_add]
  have hW3_1 := hW3 i 2 (d + 1) le_rfl (by omega) (by omega) hiX hi_nextX hnotX_i
    (hpos_aj ▸ hmemS _ (hopen_j ▸ by simp)) (by
      have : i.val + (d + 1) + 1 = i.val + (d + 2) := by omega
      simpa [this, hpos_mj] using hmemS _ (hopen_j ▸ by simp))
  have hW3_2 := hW3 i 2 (d + 2) le_rfl (by omega) (by omega) hiX hi_nextX hnotX_i
    (hpos_mj ▸ hmemS _ (hopen_j ▸ by simp)) (by
      have : i.val + (d + 2) + 1 = i.val + (d + 3) := by omega
      simpa [this, hpos_bj] using hmemS _ (hopen_j ▸ by simp))
  have hsegL_i : C[(i.val + 1) % C.length]'(Nat.mod_lt _ hc0) = segL C i := rfl
  have hsegR_i : C[(i.val + 2) % C.length]'(Nat.mod_lt _ hc0) = segR C X i := by
    dsimp only [segR]; congr 1; rw [hi2]
  have hW3_1' : ¬ (G.Adj (segL C i) (segL C j) ∧ G.Adj (segR C X i) (segMid C j)) ∧
      ¬ (G.Adj (segR C X i) (segL C j) ∧ G.Adj (segL C i) (segMid C j)) := by
    simpa [hsegL_i, hsegR_i, hpos_aj, show i.val + (d + 1) + 1 = i.val + (d + 2) by omega, hpos_mj] using hW3_1
  have hW3_2' : ¬ (G.Adj (segL C i) (segMid C j) ∧ G.Adj (segR C X i) (segR C X j)) ∧
      ¬ (G.Adj (segR C X i) (segMid C j) ∧ G.Adj (segL C i) (segR C X j)) := by
    simpa [hsegL_i, hsegR_i, hpos_mj, show i.val + (d + 2) + 1 = i.val + (d + 3) by omega, hpos_bj] using hW3_2
  have hexcl : (G.Adj (segMid C j) (segL C i) ∨ G.Adj (segMid C j) (segR C X i)) →
      (G.neighborFinset (segL C j) ∩ openArc C X i).card +
      (G.neighborFinset (segR C X j) ∩ openArc C X i).card = 0 ∧
      (G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 1 := by
    intro hm
    have hno_ends : ¬ G.Adj (segL C j) (segL C i) ∧ ¬ G.Adj (segL C j) (segR C X i) ∧
        ¬ G.Adj (segR C X j) (segL C i) ∧ ¬ G.Adj (segR C X j) (segR C X i) := by
      rcases hm with hma | hmb
      · refine ⟨fun h => htri {segL C i, segL C j, segMid C j} (by simp [SimpleGraph.isNClique_iff,
            SimpleGraph.isClique_iff, Set.Pairwise, h, h.symm, hma, hma.symm, hajmj, hajmj.symm,
            h.ne, h.ne.symm, hma.ne, hma.ne.symm, hajmj.ne, hajmj.ne.symm]),
          fun h => hW3_1'.2 ⟨h.symm, hma.symm⟩,
          fun h => htri {segL C i, segMid C j, segR C X j} (by simp [SimpleGraph.isNClique_iff,
            SimpleGraph.isClique_iff, Set.Pairwise, h, h.symm, hma, hma.symm, hmjbj, hmjbj.symm,
            h.ne, h.ne.symm, hma.ne, hma.ne.symm, hmjbj.ne, hmjbj.ne.symm]),
          fun h => hW3_2'.1 ⟨hma.symm, h.symm⟩⟩
      · refine ⟨fun h => hW3_1'.1 ⟨h.symm, hmb.symm⟩,
          fun h => htri {segR C X i, segL C j, segMid C j} (by simp [SimpleGraph.isNClique_iff,
            SimpleGraph.isClique_iff, Set.Pairwise, h, h.symm, hmb, hmb.symm, hajmj, hajmj.symm,
            h.ne, h.ne.symm, hmb.ne, hmb.ne.symm, hajmj.ne, hajmj.ne.symm]),
          fun h => hW3_2'.2 ⟨hmb.symm, h.symm⟩,
          fun h => htri {segR C X i, segMid C j, segR C X j} (by simp [SimpleGraph.isNClique_iff,
            SimpleGraph.isClique_iff, Set.Pairwise, h, h.symm, hmb, hmb.symm, hmjbj, hmjbj.symm,
            h.ne, h.ne.symm, hmb.ne, hmb.ne.symm, hmjbj.ne, hmjbj.ne.symm])⟩
    have h0L : G.neighborFinset (segL C j) ∩ openArc C X i = ∅ := by
      rw [hopen_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hno_ends.1 h; exact hno_ends.2.1 h
    have h0R : G.neighborFinset (segR C X j) ∩ openArc C X i = ∅ := by
      rw [hopen_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hno_ends.2.2.1 h; exact hno_ends.2.2.2 h
    have h1 : (G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 1 := by
      rcases hm with hma | hmb
      · have hmb' : ¬ G.Adj (segMid C j) (segR C X i) := fun h => hnot_both_m ⟨hma, h⟩
        have hA : G.neighborFinset (segL C i) ∩ openArc C X j = {segMid C j} := by
          rw [hopen_j]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton]
          constructor
          · rintro ⟨h, rfl | rfl | rfl⟩
            · exact (hno_ends.1 h.symm).elim
            · rfl
            · exact (hno_ends.2.2.1 h.symm).elim
          · rintro rfl; exact ⟨hma.symm, Or.inr (Or.inl rfl)⟩
        have hB : G.neighborFinset (segR C X i) ∩ openArc C X j = ∅ := by
          rw [hopen_j]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨h, rfl | rfl | rfl⟩
          · exact hno_ends.2.1 h.symm
          · exact hmb' h.symm
          · exact hno_ends.2.2.2 h.symm
        rw [hA, hB]; simp
      · have hma' : ¬ G.Adj (segMid C j) (segL C i) := fun h => hnot_both_m ⟨h, hmb⟩
        have hA : G.neighborFinset (segL C i) ∩ openArc C X j = ∅ := by
          rw [hopen_j]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨h, rfl | rfl | rfl⟩
          · exact hno_ends.1 h.symm
          · exact hma' h.symm
          · exact hno_ends.2.2.1 h.symm
        have hB : G.neighborFinset (segR C X i) ∩ openArc C X j = {segMid C j} := by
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
  by_cases hm : G.Adj (segMid C j) (segL C i) ∨ G.Adj (segMid C j) (segR C X i)
  · have h1 := (hexcl hm).2; omega
  · have h0 : G.neighborFinset (segMid C j) ∩ openArc C X i = ∅ := by
      rw [hopen_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hm (Or.inl h); exact hm (Or.inr h)
    rw [h0]; simp

/-- Disjoint `eXS` decomposition, `hM3`, `hM3_nonmid`, and `heXS_R3_bal`. -/
private lemma eXS_decomp_and_M3 [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C) (w : V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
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
    let R2 := segR2 C X
    let R3 := segR3 C X
    let R4 := segR4 C X
    let S := C.toFinset \ (X ∪ Y)
    let r4_sum := ∑ j ∈ R4, segLen C X j
    let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
    let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
    let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)
    let eXS_mid := ∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ X).card
    let eXS_R3_ends := ∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)
    let eXS_R4_ends := ∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)
    let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
    let eWS_R3 := ∑ u ∈ W', ∑ j ∈ R3, (G.neighborFinset u ∩ openArc C X j).card
    eXS2 + eXS_mid + eXS_R3_ends + eXS_R4_ends ≤ eXS ∧
    2 * (R3.card + R4.card) ≤ eXS_R3_ends + eXS_R4_ends ∧
    (∀ R3_sub : Finset (Fin C.length), R3_sub ⊆ R3 →
      2 * R3_sub.card * K ≤ 2 * (∑ j ∈ R3_sub, (G.neighborFinset (segMid C j) ∩ X).card) +
        2 * (∑ j ∈ R3_sub, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
        2 * (∑ j ∈ R3_sub, (G.neighborFinset (segMid C j) ∩ W').card) +
        4 * R3_sub.card * R3.card + R3_sub.card * (r4_sum + r4_odd)) ∧
    2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) ≤ R3L ∧
    6 * R3.card * K + R3L ≤ 2 * (eXS_mid + eXS_R3_ends) + 2 * eWS_R3 +
      4 * R2.card * R3.card + 8 * R3.card * R3.card + R3.card * (3 * r4_sum - r4_odd) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  let K := vertexConnectivity G
  let W' := (univ \ C.toFinset).erase w
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let R2 := IX_S.filter (fun i => segLen C X i = 2)
  let R3 := IX_S.filter (fun i => segLen C X i = 3)
  let R4 := IX_S.filter (fun i => 4 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let r4_sum := ∑ j ∈ R4, segLen C X j
  let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (openArc C X) at hS_eq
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
      by_cases e2 : segLen C X j = 2
      · exact Or.inl (Or.inl ⟨hj, e2⟩)
      · by_cases e3 : segLen C X j = 3
        · exact Or.inl (Or.inr ⟨hj, e3⟩)
        · exact Or.inr ⟨hj, by omega⟩
  have hdisj_oa : (IX_S : Set (Fin C.length)).PairwiseDisjoint (openArc C X) :=
    fun a ha b hb hne => openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hne
  have hsum_S : ∀ f : V → ℕ, ∑ u ∈ S, f u =
      (∑ i ∈ R2, ∑ u ∈ openArc C X i, f u) + (∑ j ∈ R3, ∑ u ∈ openArc C X j, f u) +
      (∑ j ∈ R4, ∑ u ∈ openArc C X j, f u) := by
    intro f
    rw [hS_eq, sum_biUnion hdisj_oa, ← hunion,
      sum_union (Finset.disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩), sum_union hdisj23]
  have heXS_split : (∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      (∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ X).card) +
      (∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
      (∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) ≤
      ∑ u ∈ S, (G.neighborFinset u ∩ X).card := by
    rw [hsum_S]
    have h2 : ∑ i ∈ R2, ∑ u ∈ openArc C X i, (G.neighborFinset u ∩ X).card =
        ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) :=
      sum_congr rfl fun i hi => by
        rw [(openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).1,
          sum_pair (hends i (mem_filter.mp hi).1).2.2.1]
    have h3 : ∑ j ∈ R3, ∑ u ∈ openArc C X j, (G.neighborFinset u ∩ X).card =
        (∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ X).card) +
        (∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨ho, hLM, hMR, hLR, _, _, _, _⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hj).2
      rw [ho, sum_insert (by simp [hLM, hLR]), sum_insert (by simp [hMR]), sum_singleton]; omega
    have h4 : ∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) ≤
        ∑ j ∈ R4, ∑ u ∈ openArc C X j, (G.neighborFinset u ∩ X).card :=
      sum_le_sum fun j hj => by
        have hsub : ({segL C j, segR C X j} : Finset V) ⊆ openArc C X j :=
          insert_subset (hends j (mem_filter.mp hj).1).1 (singleton_subset_iff.mpr (hends j (mem_filter.mp hj).1).2.1)
        have hp := sum_pair (f := fun u => (G.neighborFinset u ∩ X).card) (hends j (mem_filter.mp hj).1).2.2.1
        rw [← hp]
        exact sum_le_sum_of_subset hsub
    rw [h2, h3]; omega
  have hend_lb : ∀ j ∈ IX_S, 2 ≤ (G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card := by
    intro j hj
    have hL : 1 ≤ (G.neighborFinset (segL C j) ∩ X).card :=
      Finset.card_pos.mpr ⟨C[j.val]'j.isLt, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends j hj).2.2.2.1.symm,
        (mem_filter.mp (mem_filter.mp hj).1).2⟩⟩
    have hR : 1 ≤ (G.neighborFinset (segR C X j) ∩ X).card :=
      Finset.card_pos.mpr ⟨C[(nextX C X j).val]'(nextX C X j).isLt,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends j hj).2.2.2.2.symm, (arcLen_spec hXsub hX2 j).2.2.1⟩⟩
    omega
  have hnonR2_lb : 2 * (R3.card + R4.card) ≤
      (∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
      (∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) := by
    have h3 : 2 * R3.card ≤ ∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) := by
      calc 2 * R3.card = ∑ _j ∈ R3, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun j hj => hend_lb j (mem_filter.mp hj).1
    have h4 : 2 * R4.card ≤ ∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) := by
      calc 2 * R4.card = ∑ _j ∈ R4, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun j hj => hend_lb j (mem_filter.mp hj).1
    omega
  have hdeg_split : ∀ u ∈ S,
      K ≤ (G.neighborFinset u ∩ X).card +
        (∑ i ∈ R2, (G.neighborFinset u ∩ openArc C X i).card) +
        (∑ j ∈ R3, (G.neighborFinset u ∩ openArc C X j).card) +
        (∑ j ∈ R4, (G.neighborFinset u ∩ openArc C X j).card) +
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
        (∑ i ∈ R2, (G.neighborFinset u ∩ openArc C X i).card) +
        (∑ j ∈ R3, (G.neighborFinset u ∩ openArc C X j).card) +
        (∑ j ∈ R4, (G.neighborFinset u ∩ openArc C X j).card) := by
      have hd : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun i => G.neighborFinset u ∩ openArc C X i) :=
        fun a ha b hb hne => (hdisj_oa ha hb hne).mono inter_subset_right inter_subset_right
      rw [hS_eq, Finset.inter_biUnion, card_biUnion hd, ← hunion,
        sum_union (Finset.disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩), sum_union hdisj23]
    omega
  have hodd_sum : r4_odd = ∑ j ∈ R4, segLen C X j % 2 := by
    dsimp only [r4_odd]; rw [card_filter]
    exact sum_congr rfl fun j _ => by by_cases h : segLen C X j % 2 = 1 <;> [rw [if_pos h, h]; (rw [if_neg h]; omega)]
  have htri_arc : ∀ v : V, ∀ j ∈ IX_S,
      2 * (G.neighborFinset v ∩ openArc C X j).card ≤ segLen C X j + segLen C X j % 2 := fun v j hj => by
    have h := tri_free_subarc_deg_le htri C hC X hXsub hX2 j 1 (segLen C X j) le_rfl le_rfl
      (by have := (mem_filter.mp hj).2; omega) v
    have hlen : segLen C X j - 1 + 1 = segLen C X j := by have := (mem_filter.mp hj).2; omega
    dsimp only at h; rw [hlen] at h; exact h
  have hM3_any : ∀ R3_sub : Finset (Fin C.length), R3_sub ⊆ R3 →
      2 * R3_sub.card * K ≤ 2 * (∑ j ∈ R3_sub, (G.neighborFinset (segMid C j) ∩ X).card) +
        2 * (∑ j ∈ R3_sub, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
        2 * (∑ j ∈ R3_sub, (G.neighborFinset (segMid C j) ∩ W').card) +
        4 * R3_sub.card * R3.card + R3_sub.card * (r4_sum + r4_odd) := by
    intro R3_sub hsub
    have hper : ∀ j ∈ R3_sub,
        2 * K ≤ 2 * (G.neighborFinset (segMid C j) ∩ X).card +
          2 * (∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
          2 * (G.neighborFinset (segMid C j) ∩ W').card + 4 * R3.card + (r4_sum + r4_odd) := by
      intro j hj
      have hj3 := hsub hj
      have hmS : segMid C j ∈ S := by
        obtain ⟨ho, _, _, _, _, _, _, _⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hj3).2
        exact hS_eq.symm ▸ mem_biUnion.mpr ⟨j, (mem_filter.mp hj3).1, ho ▸ by simp⟩
      have hd := hdeg_split (segMid C j) hmS
      have h3 : 2 * (∑ j' ∈ R3, (G.neighborFinset (segMid C j) ∩ openArc C X j').card) ≤ 4 * R3.card := by
        rw [mul_sum]
        calc ∑ j' ∈ R3, 2 * (G.neighborFinset (segMid C j) ∩ openArc C X j').card
            ≤ ∑ _j' ∈ R3, 4 := sum_le_sum fun j' hj' => by
                have h := htri_arc (segMid C j) j' (mem_filter.mp hj').1
                rw [(mem_filter.mp hj').2] at h; exact h
          _ = 4 * R3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h4 : 2 * (∑ j' ∈ R4, (G.neighborFinset (segMid C j) ∩ openArc C X j').card) ≤ r4_sum + r4_odd := by
        rw [mul_sum, hodd_sum, show r4_sum = ∑ j' ∈ R4, segLen C X j' from rfl, ← sum_add_distrib]
        exact sum_le_sum fun j' hj' => htri_arc (segMid C j) j' (mem_filter.mp hj').1
      omega
    calc 2 * R3_sub.card * K = ∑ _j ∈ R3_sub, 2 * K := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ ∑ j ∈ R3_sub, (2 * (G.neighborFinset (segMid C j) ∩ X).card +
            2 * (∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
            2 * (G.neighborFinset (segMid C j) ∩ W').card + 4 * R3.card + (r4_sum + r4_odd)) := sum_le_sum hper
      _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
            ← mul_sum, ← mul_sum, ← mul_sum, sum_const, sum_const, smul_eq_mul, smul_eq_mul]; ring
  have hmid_le_R3L : 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) ≤
      ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
    rw [Finset.sum_comm, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj =>
      (r2_r3_mid_exclusion htri C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW3 i j
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hj).1).1).2
        (mem_filter.mp hi).2 (mem_filter.mp hj).2).2.2
  have hprev_eq : ∀ i ∈ IX_S, segR C X i =
      C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt hc0) := by
    intro i hi
    have h2a := two_le_arcLen hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [segR, nextX]; congr 1
    have hp := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length)
      (by omega) (Nat.mod_lt _ hc0)
    unfold cycNext at hp
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hp; exact hp.symm
  have hend_arc_le : ∀ j ∈ IX_S, ∀ j' ∈ IX_S,
      (G.neighborFinset (segL C j) ∩ openArc C X j').card ≤ segLen C X j' / 2 ∧
      (G.neighborFinset (segR C X j) ∩ openArc C X j').card ≤ segLen C X j' / 2 := by
    intro j hj j' hj'
    have hL_not : ¬ G.Adj (segL C j) (segL C j') := by
      by_cases hjj : j = j'
      · subst hjj; exact G.loopless.irrefl _
      · exact hW2a j j' hjj (mem_filter.mp (mem_filter.mp hj).1).2 (mem_filter.mp (mem_filter.mp hj').1).2
    have hR_not : ¬ G.Adj (segR C X j) (segR C X j') := by
      by_cases hjj : j = j'
      · subst hjj; exact G.loopless.irrefl _
      · rw [hprev_eq j hj, hprev_eq j' hj']
        exact hW2b (nextX C X j) (nextX C X j')
          (fun e => hjj (nextX_injOn hXsub hX2 (mem_filter.mp hj).1 (mem_filter.mp hj').1 e))
          (arcLen_spec hXsub hX2 j).2.2.1 (arcLen_spec hXsub hX2 j').2.2.1
    have h2' : 2 ≤ segLen C X j' := (mem_filter.mp hj').2
    refine ⟨?_, ?_⟩
    · let subL := (Finset.Icc 2 (segLen C X j')).image
        (fun m => C[(j'.val + m) % C.length]'(Nat.mod_lt _ hc0))
      have hsub : G.neighborFinset (segL C j) ∩ openArc C X j' ⊆ G.neighborFinset (segL C j) ∩ subL := by
        intro z hz; obtain ⟨hza, hzo⟩ := mem_inter.mp hz; obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
        have hm' := Finset.mem_Icc.mp hm
        by_cases hm1 : m = 1
        · subst hm1; exact (hL_not ((G.mem_neighborFinset _ _).mp hza)).elim
        · exact mem_inter.mpr ⟨hza, mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨by omega, hm'.2⟩, rfl⟩⟩
      have h1 := tri_free_subarc_deg_le htri C hC X hXsub hX2 j' 2 (segLen C X j') (by omega) le_rfl (by omega) (segL C j)
      have h2 := card_le_card hsub; change 2 * (G.neighborFinset (segL C j) ∩ subL).card ≤ _ at h1; omega
    · let subR := (Finset.Icc 1 (segLen C X j' - 1)).image
        (fun m => C[(j'.val + m) % C.length]'(Nat.mod_lt _ hc0))
      have hsub : G.neighborFinset (segR C X j) ∩ openArc C X j' ⊆ G.neighborFinset (segR C X j) ∩ subR := by
        intro z hz; obtain ⟨hza, hzo⟩ := mem_inter.mp hz; obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
        have hm' := Finset.mem_Icc.mp hm
        by_cases hml : m = segLen C X j'
        · subst hml; exact (hR_not ((G.mem_neighborFinset _ _).mp hza)).elim
        · exact mem_inter.mpr ⟨hza, mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm'.1, by omega⟩, rfl⟩⟩
      have h1 := tri_free_subarc_deg_le htri C hC X hXsub hX2 j' 1 (segLen C X j' - 1) le_rfl (by omega) (by omega) (segR C X j)
      have h2 := card_le_card hsub; change 2 * (G.neighborFinset (segR C X j) ∩ subR).card ≤ _ at h1; omega
  have heXS_R3_bal : 6 * R3.card * K +
      (∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤
      2 * ((∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ X).card) +
        (∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card))) +
      2 * (∑ u ∈ W', ∑ j ∈ R3, (G.neighborFinset u ∩ openArc C X j).card) +
      4 * R2.card * R3.card + 8 * R3.card * R3.card + R3.card * (3 * r4_sum - r4_odd) := by
    have hW_swap : ∑ u ∈ W', ∑ j ∈ R3, (G.neighborFinset u ∩ openArc C X j).card =
        ∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ W').card + (G.neighborFinset (segMid C j) ∩ W').card +
          (G.neighborFinset (segR C X j) ∩ W').card) := by
      rw [Finset.sum_comm]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨ho, hLM, hMR, hLR, _, _, _, _⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hj).2
      have h1 : ∀ u ∈ W', (G.neighborFinset u ∩ openArc C X j).card =
          ∑ z ∈ openArc C X j, if G.Adj u z then 1 else 0 := fun u _ => by
        rw [← card_filter]; congr 1; ext z; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ z ∈ openArc C X j, (G.neighborFinset z ∩ W').card =
          ∑ u ∈ W', if G.Adj u z then 1 else 0 := fun z _ => by
        rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, Finset.sum_comm, sum_congr rfl fun z hz => (h2 z hz).symm,
        ho, sum_insert (by simp [hLM, hLR]), sum_insert (by simp [hMR]), sum_singleton]; omega
    have hR2_swap : ∀ j ∈ R3, ∀ i ∈ R2,
        (G.neighborFinset (segL C j) ∩ openArc C X i).card +
        (G.neighborFinset (segMid C j) ∩ openArc C X i).card +
        (G.neighborFinset (segR C X j) ∩ openArc C X i).card =
        (G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card := by
      intro j hj i hi
      obtain ⟨ho_i, _⟩ := openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2
      obtain ⟨ho_j, hLM, hMR, hLR, _, _, _, _⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hj).2
      have hne_i := (hends i (mem_filter.mp hi).1).2.2.1
      have hLHS : (G.neighborFinset (segL C j) ∩ openArc C X i).card +
          (G.neighborFinset (segMid C j) ∩ openArc C X i).card +
          (G.neighborFinset (segR C X j) ∩ openArc C X i).card =
          ∑ z ∈ openArc C X j, ∑ y ∈ openArc C X i, if G.Adj z y then 1 else 0 := by
        rw [ho_j, sum_insert (by simp [hLM, hLR]), sum_insert (by simp [hMR]), sum_singleton]
        have hf : ∀ z : V, (G.neighborFinset z ∩ openArc C X i).card = ∑ y ∈ openArc C X i, if G.Adj z y then 1 else 0 :=
          fun z => by rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
        rw [hf, hf, hf]; omega
      have hRHS : (G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card =
          ∑ y ∈ openArc C X i, ∑ z ∈ openArc C X j, if G.Adj z y then 1 else 0 := by
        rw [ho_i, sum_pair hne_i]
        have hf : ∀ y : V, (G.neighborFinset y ∩ openArc C X j).card = ∑ z ∈ openArc C X j, if G.Adj z y then 1 else 0 :=
          fun y => by rw [← card_filter]; congr 1; ext z; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
        rw [hf, hf]
      rw [hLHS, Finset.sum_comm, ← hRHS]
    have hR4_sub : r4_odd ≤ 3 * r4_sum := by
      have : r4_odd ≤ R4.card := card_le_card (filter_subset _ _)
      have : 4 * R4.card ≤ r4_sum := by
        dsimp only [r4_sum]
        calc 4 * R4.card = ∑ _j ∈ R4, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ R4, segLen C X j := sum_le_sum fun j hj => (mem_filter.mp hj).2
      omega
    have hper : ∀ j ∈ R3,
        6 * K + (∑ i ∈ R2, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤
        2 * ((G.neighborFinset (segMid C j) ∩ X).card +
            ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
        2 * ((G.neighborFinset (segL C j) ∩ W').card + (G.neighborFinset (segMid C j) ∩ W').card +
            (G.neighborFinset (segR C X j) ∩ W').card) +
        4 * R2.card + 8 * R3.card + (3 * r4_sum - r4_odd) := by
      intro j hj
      obtain ⟨ho, _, _, _, _, _, _, _⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hj).2
      have hjS := (mem_filter.mp hj).1
      have hLS : segL C j ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, ho ▸ by simp⟩
      have hMS : segMid C j ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, ho ▸ by simp⟩
      have hRS : segR C X j ∈ S := hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hjS, ho ▸ by simp⟩
      have dL := hdeg_split (segL C j) hLS
      have dM := hdeg_split (segMid C j) hMS
      have dR := hdeg_split (segR C X j) hRS
      have hR2_id : 2 * ((∑ i ∈ R2, (G.neighborFinset (segL C j) ∩ openArc C X i).card) +
            (∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
            (∑ i ∈ R2, (G.neighborFinset (segR C X j) ∩ openArc C X i).card)) +
          (∑ i ∈ R2, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤ 4 * R2.card := by
        rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, ← sum_add_distrib,
          show 4 * R2.card = ∑ _i ∈ R2, 4 by rw [sum_const, smul_eq_mul, mul_comm]]
        refine sum_le_sum fun i hi => ?_
        rw [hR2_swap j hj i hi]
        have hle4 : 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤ 4 := by
          have ha := htri_arc (segL C i) j hjS; have hb := htri_arc (segR C X i) j hjS
          have hne_both : ∀ z ∈ openArc C X j, ¬ (G.Adj (segL C i) z ∧ G.Adj (segR C X i) z) := by
            rintro z _ ⟨h1, h2⟩
            have hab := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).2
            exact htri {z, segL C i, segR C X i} (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
              Set.Pairwise, h1, h2, hab, h1.symm, h2.symm, hab.symm, h1.ne, h2.ne, hab.ne, h1.ne.symm, h2.ne.symm, hab.ne.symm])
          by_cases hm : G.Adj (segMid C j) (segL C i) ∨ G.Adj (segMid C j) (segR C X i)
          · have h1 := (r2_r3_mid_exclusion htri C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW3 i j
              (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
              (mem_filter.mp (mem_filter.mp hjS).1).2 (mem_filter.mp hi).2 (mem_filter.mp hj).2).1 hm
            omega
          · have hd : Disjoint (G.neighborFinset (segL C i) ∩ openArc C X j)
                (G.neighborFinset (segR C X i) ∩ openArc C X j) :=
              Finset.disjoint_left.mpr fun z h1 h2 => hne_both z (mem_inter.mp h1).2
                ⟨(G.mem_neighborFinset _ _).mp (mem_inter.mp h1).1, (G.mem_neighborFinset _ _).mp (mem_inter.mp h2).1⟩
            have hsub : (G.neighborFinset (segL C i) ∩ openArc C X j) ∪
                (G.neighborFinset (segR C X i) ∩ openArc C X j) ⊆ {segL C j, segR C X j} := by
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
            have hc2 := card_insert_le (segL C j) {segR C X j}
            simp only [card_singleton] at hc2
            rw [card_union_of_disjoint hd] at hc1; omega
        omega
      have hR3_bd : 2 * ((∑ j' ∈ R3, (G.neighborFinset (segL C j) ∩ openArc C X j').card) +
            (∑ j' ∈ R3, (G.neighborFinset (segMid C j) ∩ openArc C X j').card) +
            (∑ j' ∈ R3, (G.neighborFinset (segR C X j) ∩ openArc C X j').card)) ≤ 8 * R3.card := by
        rw [← sum_add_distrib, ← sum_add_distrib, mul_sum,
          show 8 * R3.card = ∑ _j' ∈ R3, 8 by rw [sum_const, smul_eq_mul, mul_comm]]
        refine sum_le_sum fun j' hj' => ?_
        have h1 := hend_arc_le j hjS j' (mem_filter.mp hj').1
        have h2 := htri_arc (segMid C j) j' (mem_filter.mp hj').1
        rw [(mem_filter.mp hj').2] at h1 h2; omega
      have hR4_bd : 2 * ((∑ j' ∈ R4, (G.neighborFinset (segL C j) ∩ openArc C X j').card) +
            (∑ j' ∈ R4, (G.neighborFinset (segMid C j) ∩ openArc C X j').card) +
            (∑ j' ∈ R4, (G.neighborFinset (segR C X j) ∩ openArc C X j').card)) ≤ 3 * r4_sum - r4_odd := by
        have hle : 2 * ((∑ j' ∈ R4, (G.neighborFinset (segL C j) ∩ openArc C X j').card) +
              (∑ j' ∈ R4, (G.neighborFinset (segMid C j) ∩ openArc C X j').card) +
              (∑ j' ∈ R4, (G.neighborFinset (segR C X j) ∩ openArc C X j').card)) + r4_odd ≤ 3 * r4_sum := by
          rw [← sum_add_distrib, ← sum_add_distrib, mul_sum, hodd_sum, ← sum_add_distrib,
            show 3 * r4_sum = ∑ j' ∈ R4, 3 * segLen C X j' by dsimp only [r4_sum]; rw [mul_sum]]
          refine sum_le_sum fun j' hj' => ?_
          have h1 := hend_arc_le j hjS j' (mem_filter.mp hj').1
          have h2 := htri_arc (segMid C j) j' (mem_filter.mp hj').1
          omega
        omega
      omega
    rw [hW_swap]
    calc 6 * R3.card * K + (∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)))
        = ∑ j ∈ R3, (6 * K + ∑ i ∈ R2, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) := by
          rw [Finset.sum_comm, sum_add_distrib, sum_const, smul_eq_mul]; ring
      _ ≤ ∑ j ∈ R3, (2 * ((G.neighborFinset (segMid C j) ∩ X).card +
              ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
            2 * ((G.neighborFinset (segL C j) ∩ W').card + (G.neighborFinset (segMid C j) ∩ W').card +
              (G.neighborFinset (segR C X j) ∩ W').card) +
            4 * R2.card + 8 * R3.card + (3 * r4_sum - r4_odd)) := sum_le_sum hper
      _ = _ := by
          have hsp : ∑ j ∈ R3, ((G.neighborFinset (segMid C j) ∩ X).card +
                ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) =
              (∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ X).card) +
              (∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) :=
            sum_add_distrib
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
            ← mul_sum, ← mul_sum, hsp, sum_const, sum_const, sum_const,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
  exact ⟨heXS_split, hnonR2_lb, hM3_any, hmid_le_R3L, heXS_R3_bal⟩


omit [Fintype V] [DecidableEq V] in
/-- `|C| + 2` cycle contradiction when `w1` hits `a_i` (or `b_i`), `S_i` is replaced by `w`,
and `[b_i, a_i, w1]` (or `[a_i, b_i, w1]`) bridges a cycle edge `u -> v` disjoint from `{a_i, b_i}`. -/
private lemma t3_c_plus_two_w1_bridge
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length) (hC4 : 4 ≤ C.length)
    (r : SegReplace V) (w1 : V) (hw : r.w ∉ C) (hw1 : w1 ∉ C) (hw1_ne : w1 ≠ r.w)
    (he1 : IsCycleEdge C r.x1 r.a) (he2 : IsCycleEdge C r.a r.b) (he3 : IsCycleEdge C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (u v : V) (he : IsCycleEdge C u v)
    (hu_a : u ≠ r.a) (hu_b : u ≠ r.b) (hv_a : v ≠ r.a) (hv_b : v ≠ r.b)
    (hcases : (G.Adj w1 r.a ∧ ((G.Adj r.b u ∧ G.Adj w1 v) ∨ (G.Adj r.b v ∧ G.Adj w1 u))) ∨
              (G.Adj w1 r.b ∧ ((G.Adj r.a u ∧ G.Adj w1 v) ∨ (G.Adj r.a v ∧ G.Adj w1 u)))) :
    False := by
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_pair_by_edges C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : IsCycleEdge D u v := hDedge u v hu_a hu_b hv_a hv_b he
  have hab : G.Adj r.a r.b := isCycleEdge_adj hC he2
  have haC : r.a ∈ C := isCycleEdge_mem_left he2
  have hbC : r.b ∈ C := isCycleEdge_mem_right he2
  have ha_notD : r.a ∉ D := fun h => by
    rcases (hDmem r.a).mp h with hEq | ⟨_, hne, _⟩; exact hw (hEq ▸ haC); exact hne rfl
  have hb_notD : r.b ∉ D := fun h => by
    rcases (hDmem r.b).mp h with hEq | ⟨_, _, hne⟩; exact hw (hEq ▸ hbC); exact hne rfl
  have hw1_notD : w1 ∉ D := fun h => by
    rcases (hDmem w1).mp h with hEq | ⟨hInC, _, _⟩; exact hw1_ne hEq; exact hw1 hInC
  have hw1a_ne : w1 ≠ r.a := fun e => hw1 (e ▸ haC)
  have hw1b_ne : w1 ≠ r.b := fun e => hw1 (e ▸ hbC)
  have hkill : ∀ (P : List V) (hP : IsSimplePath G P) (v1 v2 v3 : V),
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
    have hEcyc : IsSimpleCycle G E := ⟨by simp [E, hPlen, hDlen], hEnd, hEch, by simp [E], by
      rw [List.getLast_append_of_ne_nil _ (by simp), List.head_append_of_ne_nil hP.1]
      simpa using hhead⟩
    have := hCmax E hEcyc; simp [E, hPlen, hDlen] at this; omega
  rcases hcases with ⟨hw1a, ⟨hbu, hw1v⟩ | ⟨hbv, hw1u⟩⟩ | ⟨hw1b, ⟨hau, hw1v⟩ | ⟨hav, hw1u⟩⟩
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
    exact hkill P hP r.b r.a w1 hPlen hPmem (by simp [hab.ne.symm, hw1b_ne.symm, hw1a_ne.symm])
      (by simp [List.isChain_cons_cons, hab.symm, hw1a.symm])
      (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hbu.symm) (by rw [hPhead]; exact hw1v)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
    exact hkill P hP r.b r.a w1 hPlen hPmem (by simp [hab.ne.symm, hw1b_ne.symm, hw1a_ne.symm])
      (by simp [List.isChain_cons_cons, hab.symm, hw1a.symm])
      (fun h => hb_notD ((hPmem _).mp h)) (fun h => ha_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hbv.symm) (by rw [hPhead]; exact hw1u)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
    exact hkill P hP r.a r.b w1 hPlen hPmem (by simp [hab.ne, hw1a_ne.symm, hw1b_ne.symm])
      (by simp [List.isChain_cons_cons, hab, hw1b.symm])
      (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hau.symm) (by rw [hPhead]; exact hw1v)
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
    exact hkill P hP r.a r.b w1 hPlen hPmem (by simp [hab.ne, hw1a_ne.symm, hw1b_ne.symm])
      (by simp [List.isChain_cons_cons, hab, hw1b.symm])
      (fun h => ha_notD ((hPmem _).mp h)) (fun h => hb_notD ((hPmem _).mp h)) (fun h => hw1_notD ((hPmem _).mp h))
      (by rw [hPlast]; exact hav.symm) (by rw [hPhead]; exact hw1u)

/-- `t = 3, d = 0` (`W' = {w1, w2}`, `X.card = K`) `B*` GRT bound and `H1/H2/ov` weapons. -/
private lemma t3_d0_bstar_and_H_weapons [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w w1 w2 : V) (hw : w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ w) (hw2_ne : w2 ≠ w) (hw12_ne : w1 ≠ w2)
    (hcard_t3 : C.length + 3 = Fintype.card V) (hC5 : 5 ≤ C.length)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G) (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))))
    (hW'_eq : (univ \ C.toFinset).erase w = {w1, w2})
    (c : ℕ)
    (hbal_R2 : ∀ i ∈ segR2 C X,
      2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      2 * (2 - ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)) +
      (∑ j ∈ segIXS C X, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))) +
      (∑ j ∈ (segIXS C X).erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤ 2 * c ∧
      (G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card ≤ 2 ∧
      Disjoint (G.neighborFinset (segL C i)) (G.neighborFinset (segR C X i)) ∧
      (∀ j ∈ (segIXS C X).erase i,
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
          segLen C X j + segLen C X j % 2 ∧
        (2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
            segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
          (G.Adj (segL C i) (segL C j) ∨ G.Adj (segR C X i) (segL C j)) ∧
          (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segR C X j))))) :
    let IX_S := segIXS C X
    let R2 := segR2 C X
    let R3 := segR3 C X
    let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
    let H1 := R2.filter (fun i => G.Adj w1 (segL C i) ∨ G.Adj w1 (segR C X i))
    let H2 := R2.filter (fun i => G.Adj w2 (segL C i) ∨ G.Adj w2 (segR C X i))
    let ov := (H1 ∩ H2).card
    let m1_r3 := (R3.filter (fun j => G.Adj w1 (segMid C j))).card
    let m2_r3 := (R3.filter (fun j => G.Adj w2 (segMid C j))).card
    let Bstar := R2.filter (fun i => (G.Adj w1 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[i.val]'i.isLt)) ∧
      (G.Adj w1 (C[(nextX C X i).val]'(nextX C X i).isLt) ∨ G.Adj w2 (C[(nextX C X i).val]'(nextX C X i).isLt)))
    let eXW := (G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card
    let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
    let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
    R2.card ≤ Bstar.card + (2 * X.card - eXW) ∧
    (1 ≤ Bstar.card → 2 * Bstar.card * (4 + al + (R3.card + R3.card % 2)) + 2 * Bstar.card * Bstar.card ≤
      8 + 2 * Bstar.card * (2 * c + 2)) ∧
    (∀ i1 ∈ H1, ∀ i2 ∈ H1, i1 ≠ i2 →
      (G.neighborFinset (segL C i1) ∩ openArc C X i2).card + (G.neighborFinset (segR C X i1) ∩ openArc C X i2).card = 0) ∧
    (∀ i1 ∈ H2, ∀ i2 ∈ H2, i1 ≠ i2 →
      (G.neighborFinset (segL C i1) ∩ openArc C X i2).card + (G.neighborFinset (segR C X i1) ∩ openArc C X i2).card = 0) ∧
    (H1.card = 2 → 4 ≤ S_R2) ∧ (H2.card = 2 → 4 ≤ S_R2) ∧
    (H1.card = 2 → H2.card = 2 → ov < 2 → 8 ≤ S_R2) ∧
    (ov < H1.card → 2 + al + 2 * max m1_r3 m2_r3 + (if H1.card = 2 then 2 else 0) ≤ 2 * c) ∧
    (ov < H2.card → 2 + al + 2 * max m1_r3 m2_r3 + (if H2.card = 2 then 2 else 0) ≤ 2 * c) ∧
    (1 ≤ ov → al + 2 * max m1_r3 m2_r3 + (if H1.card = 2 ∨ H2.card = 2 then 2 else 0) ≤ 2 * c) ∧
    (H1.card + H2.card - ov) * (2 * max m1_r3 m2_r3) ≤ R3L := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  let IX := segIX C X
  let IX_S := segIXS C X
  let R2 := segR2 C X
  let R3 := segR3 C X
  let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  let H1 := R2.filter (fun i => G.Adj w1 (segL C i) ∨ G.Adj w1 (segR C X i))
  let H2 := R2.filter (fun i => G.Adj w2 (segL C i) ∨ G.Adj w2 (segR C X i))
  let ov := (H1 ∩ H2).card
  let m1_r3 := (R3.filter (fun j => G.Adj w1 (segMid C j))).card
  let m2_r3 := (R3.filter (fun j => G.Adj w2 (segMid C j))).card
  let Bstar := R2.filter (fun i => (G.Adj w1 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[i.val]'i.isLt)) ∧
    (G.Adj w1 (C[(nextX C X i).val]'(nextX C X i).isLt) ∨ G.Adj w2 (C[(nextX C X i).val]'(nextX C X i).isLt)))
  obtain ⟨_, _, _, _, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change ∀ i ∈ IX_S, _ at hends
  have hw_all : ∀ x ∈ X, G.Adj w x := by
    have hsub : G.neighborFinset w ⊆ X := hNsub w (mem_insert_self w Y)
    have heq : G.neighborFinset w = X := Finset.eq_of_subset_of_card_le hsub
      (hX_eq_K.symm ▸ connectivity_le_neighbor_card w)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hprev_eq : ∀ i ∈ IX_S, segR C X i =
      C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt hc0) := by
    intro i hi
    have h2a := two_le_arcLen hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [segR, nextX]; congr 1
    have hp := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length)
      (by omega) (Nat.mod_lt _ hc0)
    unfold cycNext at hp
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hp; exact hp.symm
  have hL_inj : ∀ T : Finset (Fin C.length), Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (T : Set (Fin C.length)) :=
    fun _ a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hR_inj : ∀ T : Finset (Fin C.length), T ⊆ IX_S →
      Set.InjOn (fun i : Fin C.length => C[(nextX C X i).val]'(nextX C X i).isLt) (T : Set (Fin C.length)) :=
    fun T hT a ha b hb h => nextX_injOn hXsub hX2 (mem_filter.mp (hT ha)).1 (mem_filter.mp (hT hb)).1
      (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hmBs_lb : R2.card ≤ Bstar.card + (2 * X.card - ((G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card)) := by
    let U1 := X \ (G.neighborFinset w1 ∩ X)
    let U2 := X \ (G.neighborFinset w2 ∩ X)
    have hU1 : U1.card = X.card - (G.neighborFinset w1 ∩ X).card := card_sdiff_of_subset inter_subset_right
    have hU2 : U2.card = X.card - (G.neighborFinset w2 ∩ X).card := card_sdiff_of_subset inter_subset_right
    have hsub : R2 \ Bstar ⊆ (R2.filter (fun i => C[i.val]'i.isLt ∈ U1 ∪ U2)) ∪
        (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ U1 ∩ U2)) := by
      intro i hi; have hiR2 := (mem_sdiff.mp hi).1
      have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2
      have hnxX : C[(nextX C X i).val]'(nextX C X i).isLt ∈ X := (arcLen_spec hXsub hX2 i).2.2.1
      by_cases h1 : G.Adj w1 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[i.val]'i.isLt)
      · have h2 : ¬ G.Adj w1 (C[(nextX C X i).val]'(nextX C X i).isLt) ∧
            ¬ G.Adj w2 (C[(nextX C X i).val]'(nextX C X i).isLt) := by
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
    have hR : (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ U1 ∩ U2)).card ≤ (U1 ∩ U2).card := by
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
    let D : Fin C.length → Fin C.length → Prop := fun i j => i ≠ j ∧ G.Adj (segL C i) (segR C X j)
    have hnoP3 : ∀ L : List (Fin C.length), L.Nodup → (∀ i ∈ L, i ∈ Bstar) → L.IsChain D → L.length ≤ 2 := by
      intro L hLnd hLB hLch
      by_contra! hgt
      match L, hgt with
      | i1 :: i2 :: i3 :: rest, _ =>
        have hnd123 : i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
          simp only [List.nodup_cons, List.mem_cons, not_or] at hLnd
          exact ⟨hLnd.1.1, hLnd.1.2.1, hLnd.2.1.1⟩
        have h12 : G.Adj (segL C i1) (segR C X i2) := (List.isChain_cons_cons.mp hLch).1.2
        have h23 : G.Adj (segL C i2) (segR C X i3) := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hLch).2).1.2
        have hi1B : i1 ∈ Bstar := hLB i1 (by simp)
        have hi2B : i2 ∈ Bstar := hLB i2 (by simp)
        have hi3B : i3 ∈ Bstar := hLB i3 (by simp)
        have hi1R2 := (mem_filter.mp hi1B).1; have hi2R2 := (mem_filter.mp hi2B).1; have hi3R2 := (mem_filter.mp hi3B).1
        have hi1X : C[i1.val]'i1.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi1R2).1).1).2
        have hi2X : C[i2.val]'i2.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi2R2).1).1).2
        have hi3X : C[i3.val]'i3.isLt ∈ X := (mem_filter.mp (mem_filter.mp (mem_filter.mp hi3R2).1).1).2
        have hkill_wa : ∀ (wa wb : V), wa ∉ C → wb ∉ C → wa ≠ w → wb ≠ w → wa ≠ wb →
            G.Adj wb (C[i1.val]'i1.isLt) → G.Adj wa (C[i2.val]'i2.isLt) →
            G.Adj wa (C[(nextX C X i2).val]'(nextX C X i2).isLt) → False := by
          intro wa wb hwa hwb hwa_ne hwb_ne hwab hwb1 hwa2 hwa2'
          let r2 : SegReplace V := { x1 := C[i2.val]'i2.isLt, a := segL C i2, b := segR C X i2, x2 := C[(nextX C X i2).val]'(nextX C X i2).isLt, w := wa }
          let r3 : SegReplace V := { x1 := C[i3.val]'i3.isLt, a := segL C i3, b := segR C X i3, x2 := C[(nextX C X i3).val]'(nextX C X i3).isLt, w := w }
          obtain ⟨he1_1, _, _⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i1 hi1X
          obtain ⟨he2_1, he2_3, he2_2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i2 hi2X
          obtain ⟨he3_1, he3_3, he3_2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i3 hi3X
          have hd23 := seg_disjoint_of_ne C hC X hXsub hX2 i2 i3 hi2X hi3X (by rw [(mem_filter.mp hi2R2).2]) (by rw [(mem_filter.mp hi3R2).2]) hnd123.2.2
          have hd32 := seg_disjoint_of_ne C hC X hXsub hX2 i3 i2 hi3X hi2X (by rw [(mem_filter.mp hi3R2).2]) (by rw [(mem_filter.mp hi2R2).2]) hnd123.2.2.symm
          have hd12 := seg_disjoint_of_ne C hC X hXsub hX2 i1 i2 hi1X hi2X (by rw [(mem_filter.mp hi1R2).2]) (by rw [(mem_filter.mp hi2R2).2]) hnd123.1
          have hd13 := seg_disjoint_of_ne C hC X hXsub hX2 i1 i3 hi1X hi3X (by rw [(mem_filter.mp hi1R2).2]) (by rw [(mem_filter.mp hi3R2).2]) hnd123.2.1
          have hr23_ne : r2 ≠ r3 := fun e => hwa_ne (congrArg SegReplace.w e)
          exact hnoHam (general_t_insertion_rev_hamiltonian C hC [r2, r3] (by simp) wb hwb
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; exact hwab.symm; exact hwb_ne)
            (by simp; omega) (by simp; omega) (by simp [r2, r3, hwa_ne])
            (fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl; exact hwa; exact hw)
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨he2_1, he2_2 (mem_filter.mp hi2R2).2, he2_3, hwa2.symm, hwa2'⟩
              · exact ⟨he3_1, he3_2 (mem_filter.mp hi3R2).2, he3_3, (hw_all _ hi3X).symm, hw_all _ (arcLen_spec hXsub hX2 i3).2.2.1⟩)
            (fun a ha b hb hne => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
              rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
              · exact (hne rfl).elim
              · exact hd23
              · exact hd32
              · exact (hne rfl).elim)
            (by simp [hr23_ne]) (C[i1.val]'i1.isLt) (segL C i1) he1_1
            (fun r hr => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
              rcases hr with rfl | rfl
              · exact ⟨hd12.2.2.2.2.1, hd12.2.2.2.2.2.1, hd12.1, hd12.2.1⟩
              · exact ⟨hd13.2.2.2.2.1, hd13.2.2.2.2.2.1, hd13.1, hd13.2.1⟩)
            hwb1.symm (by simp [List.isChain_cons_cons, r2, r3, h23]) (by simpa [r2] using h12))
        rcases (mem_filter.mp hi2B).2.2 with h1' | h2'
        · exact hkill_wa w1 w2 hw1 hw2 hw1_ne hw2_ne hw12_ne (mem_filter.mp hi1B).2.1.2 (mem_filter.mp hi2B).2.1.1 h1'
        · exact hkill_wa w2 w1 hw2 hw1 hw2_ne hw1_ne hw12_ne.symm (mem_filter.mp hi1B).2.1.1 (mem_filter.mp hi2B).2.1.2 h2'
    obtain ⟨f, hf⟩ := OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.gallai_roy_coloring
      Bstar D (fun _ _ h => h.1 rfl) 2 (by omega) hnoP3
    have hturan := OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.turan_nonedge_count
      Bstar D 2 f hf
    let NonEdges := (Bstar ×ˢ Bstar).filter (fun p => p.1 ≠ p.2 ∧ ¬ D p.1 p.2 ∧ ¬ D p.2 p.1)
    change Bstar.card * Bstar.card ≤ 2 * NonEdges.card + 2 * Bstar.card at hturan
    have hNE_le_loss : 2 * NonEdges.card ≤ ∑ i ∈ Bstar, ∑ j ∈ Bstar.erase i, (2 - 2 *
        ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
      have hne_sum : NonEdges.card = ∑ i ∈ Bstar, (Bstar.erase i |>.filter (fun j => ¬ D i j ∧ ¬ D j i)).card := by
        dsimp only [NonEdges]
        rw [card_filter, Finset.sum_product]
        refine sum_congr rfl fun i _ => ?_
        conv_rhs => rw [card_filter, ← Finset.filter_ne' Bstar i, Finset.sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [hne_sum, mul_sum]
      refine sum_le_sum fun i hi => ?_
      have hiR2 := (mem_filter.mp hi).1; have hiS := (mem_filter.mp hiR2).1
      calc 2 * (Bstar.erase i |>.filter (fun j => ¬ D i j ∧ ¬ D j i)).card
          = ∑ _j ∈ (Bstar.erase i).filter (fun j => ¬ D i j ∧ ¬ D j i), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ j ∈ (Bstar.erase i).filter (fun j => ¬ D i j ∧ ¬ D j i), (2 - 2 *
              ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
            sum_congr rfl fun j hj => by
              have hjE := (mem_filter.mp hj).1; have hne := (mem_erase.mp hjE).1
              have hjR2 := (mem_filter.mp (mem_erase.mp hjE).2).1; have hjS := (mem_filter.mp hjR2).1
              have h1 : ¬ G.Adj (segL C i) (segR C X j) := fun h => (mem_filter.mp hj).2.1 ⟨hne.symm, h⟩
              have h2 : ¬ G.Adj (segR C X i) (segL C j) := fun h => (mem_filter.mp hj).2.2 ⟨hne, h.symm⟩
              have hLL : ¬ G.Adj (segL C i) (segL C j) := hW2a i j hne.symm (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2
              have hRR : ¬ G.Adj (segR C X i) (segR C X j) := by
                rw [hprev_eq i hiS, hprev_eq j hjS]
                exact hW2b (nextX C X i) (nextX C X j) (fun e => hne.symm (nextX_injOn hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
                  (arcLen_spec hXsub hX2 i).2.2.1 (arcLen_spec hXsub hX2 j).2.2.1
              have ho := (openArc_R2_eq C hC X hXsub hX2 j (mem_filter.mp hjR2).2).1
              have hA : G.neighborFinset (segL C i) ∩ openArc C X j = ∅ := by
                rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
                rintro ⟨h, rfl | rfl⟩; exact hLL h; exact h1 h
              have hB : G.neighborFinset (segR C X i) ∩ openArc C X j = ∅ := by
                rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
                rintro ⟨h, rfl | rfl⟩; exact h2 h; exact hRR h
              rw [hA, hB]; simp
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have heWS2_Bs : ∑ i ∈ Bstar, ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) ≤ 2 := by
      have hL0 : ∀ i ∈ Bstar, (G.neighborFinset (segL C i) ∩ {w1, w2}).card = 0 := by
        intro i hi
        have hiS := (mem_filter.mp (mem_filter.mp hi).1).1
        have hca := (hends i hiS).2.2.2.1
        have h1 : ¬ G.Adj (segL C i) w1 := fun h => htri {w1, C[i.val]'i.isLt, segL C i}
          (by have hw1c := (mem_filter.mp hi).2.1.1
              simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, hw1c, hca, h,
                hw1c.symm, hca.symm, h.symm, hw1c.ne, hca.ne, h.ne, hw1c.ne.symm, hca.ne.symm, h.ne.symm])
        have h2 : ¬ G.Adj (segL C i) w2 := fun h => htri {w2, C[i.val]'i.isLt, segL C i}
          (by have hw2c := (mem_filter.mp hi).2.1.2
              simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, hw2c, hca, h,
                hw2c.symm, hca.symm, h.symm, hw2c.ne, hca.ne, h.ne, hw2c.ne.symm, hca.ne.symm, h.ne.symm])
        rw [card_eq_zero]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl | rfl⟩; exact h1 h; exact h2 h
      have hR_split : ∑ i ∈ Bstar, (G.neighborFinset (segR C X i) ∩ {w1, w2}).card =
          (Bstar.filter (fun i => G.Adj w1 (segR C X i))).card + (Bstar.filter (fun i => G.Adj w2 (segR C X i))).card := by
        rw [card_filter, card_filter, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [show G.neighborFinset (segR C X i) ∩ {w1, w2} = ({w1, w2} : Finset V).filter (fun z => G.Adj z (segR C X i)) by
          ext z; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]]
        rw [card_filter, sum_pair hw12_ne]
      have hR1 : ∀ (wu : V), wu ∉ C → wu ≠ w → (Bstar.filter (fun i => G.Adj wu (segR C X i))).card ≤ 1 := by
        intro wu hwu hwu_ne
        refine card_le_one.mpr fun a ha b hb => ?_
        by_contra hne
        have haS := (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
        have hbS := (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
        have h1 := (mem_filter.mp ha).2; rw [hprev_eq a haS] at h1
        have h2 := (mem_filter.mp hb).2; rw [hprev_eq b hbS] at h2
        exact (hW2' wu hwu hwu_ne).2 (nextX C X a) (nextX C X b)
          (fun e => hne (nextX_injOn hXsub hX2 (mem_filter.mp haS).1 (mem_filter.mp hbS).1 e))
          (arcLen_spec hXsub hX2 a).2.2.1 (arcLen_spec hXsub hX2 b).2.2.1 ⟨h1, h2⟩
      rw [sum_congr rfl fun i hi => by rw [hL0 i hi, zero_add], hR_split]
      have := hR1 w1 hw1 hw1_ne; have := hR1 w2 hw2 hw2_ne; omega
    have hper_Bs : ∀ i ∈ Bstar,
        4 + al + (R3.card + R3.card % 2) +
        (∑ j ∈ Bstar.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤
        2 * ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) + 2 * c := by
      intro i hi
      have hiR2 := (mem_filter.mp hi).1; have hiS := (mem_filter.mp hiR2).1
      have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
      have hb := hbal_R2 i hiR2
      have hr3_cnt := size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i hiX (mem_filter.mp hiR2).2
        (hw_all _ hiX) (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1) hb.2.2.2 hb.2.2.1
      change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
        ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) at hr3_cnt
      have hdisj_BR : Disjoint (Bstar.erase i) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (mem_filter.mp (mem_filter.mp (mem_erase.mp h1).2).1).2
        have b := (mem_filter.mp h2).2; omega
      have hsub_B : Bstar.erase i ⊆ IX_S.erase i := erase_subset_erase i ((filter_subset _ _).trans (filter_subset _ _))
      have hsub_R : R3 ⊆ IX_S.erase i := fun j hj => mem_erase.mpr ⟨fun e => by
        subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
      have hsum_split : (∑ j ∈ Bstar.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
          (∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤
          ∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
        have hBeq : ∑ j ∈ Bstar.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
              (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) =
            ∑ j ∈ Bstar.erase i, ((segLen C X j + segLen C X j % 2) - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
              (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
          sum_congr rfl fun j hj => by rw [(mem_filter.mp (mem_filter.mp (mem_erase.mp hj).2).1).2]
        rw [hBeq, ← sum_union hdisj_BR]; exact sum_le_sum_of_subset (union_subset hsub_B hsub_R)
      have heven_r3L : Even (∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) :=
        Finset.even_sum _ fun j hj => by
          have hj3 := (mem_filter.mp hj).2
          rw [hj3]; refine ⟨2 - ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card), ?_⟩; omega
      obtain ⟨mr, hmr⟩ := heven_r3L
      have := hb.1; have := hb.2.1; dsimp only [al, IX_S] at this hsum_split ⊢; omega
    have hsum_Bs := sum_le_sum hper_Bs
    rw [sum_add_distrib, sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hsum_Bs
    nlinarith only [hsum_Bs, heWS2_Bs, hNE_le_loss, hturan]
  have hH_pair : ∀ (wu : V), wu ∉ C → wu ≠ w →
      ∀ i1 ∈ R2, ∀ i2 ∈ R2, i1 ≠ i2 →
      (G.Adj wu (segL C i1) ∨ G.Adj wu (segR C X i1)) →
      (G.Adj wu (segL C i2) ∨ G.Adj wu (segR C X i2)) →
      (G.neighborFinset (segL C i1) ∩ openArc C X i2).card + (G.neighborFinset (segR C X i1) ∩ openArc C X i2).card = 0 := by
    intro wu hwu hwu_ne i1 hi1 i2 hi2 hne h1 h2
    have hi1S := (mem_filter.mp hi1).1; have hi2S := (mem_filter.mp hi2).1
    have hi1X : C[i1.val]'i1.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi1S).1).2
    have hi2X : C[i2.val]'i2.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi2S).1).2
    have hLL : ¬ G.Adj (segL C i1) (segL C i2) := hW2a i1 i2 hne hi1X hi2X
    have hRR : ¬ G.Adj (segR C X i1) (segR C X i2) := by
      rw [hprev_eq i1 hi1S, hprev_eq i2 hi2S]
      exact hW2b (nextX C X i1) (nextX C X i2) (fun e => hne (nextX_injOn hXsub hX2 (mem_filter.mp hi1S).1 (mem_filter.mp hi2S).1 e))
        (arcLen_spec hXsub hX2 i1).2.2.1 (arcLen_spec hXsub hX2 i2).2.2.1
    have hnot_bothL : ¬ (G.Adj wu (segL C i1) ∧ G.Adj wu (segL C i2)) := (hW2' wu hwu hwu_ne).1 i1 i2 hne hi1X hi2X
    have hnot_bothR : ¬ (G.Adj wu (segR C X i1) ∧ G.Adj wu (segR C X i2)) := by
      rw [hprev_eq i1 hi1S, hprev_eq i2 hi2S]
      exact (hW2' wu hwu hwu_ne).2 (nextX C X i1) (nextX C X i2)
        (fun e => hne (nextX_injOn hXsub hX2 (mem_filter.mp hi1S).1 (mem_filter.mp hi2S).1 e))
        (arcLen_spec hXsub hX2 i1).2.2.1 (arcLen_spec hXsub hX2 i2).2.2.1
    obtain ⟨he1_1, he1_3, he1_2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i1 hi1X
    obtain ⟨_, _, he2_2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i2 hi2X
    have hd := seg_disjoint_of_ne C hC X hXsub hX2 i2 i1 hi2X hi1X (by rw [(mem_filter.mp hi2).2]) (by rw [(mem_filter.mp hi1).2]) hne.symm
    let r1 : SegReplace V := { x1 := C[i1.val]'i1.isLt, a := segL C i1, b := segR C X i1, x2 := C[(nextX C X i1).val]'(nextX C X i1).isLt, w := w }
    have hno_cross : ¬ G.Adj (segL C i1) (segR C X i2) ∧ ¬ G.Adj (segR C X i1) (segL C i2) := by
      rcases h1 with h1L | h1R <;> rcases h2 with h2L | h2R
      · exact (hnot_bothL ⟨h1L, h2L⟩).elim
      · refine ⟨fun h => htri {wu, segL C i1, segR C X i2} (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
            Set.Pairwise, h1L, h2R, h, h1L.symm, h2R.symm, h.symm, h1L.ne, h2R.ne, h.ne, h1L.ne.symm, h2R.ne.symm, h.ne.symm]),
          fun h => t3_c_plus_two_w1_bridge C hC hCmax (by omega) r1 wu hw hwu hwu_ne he1_1 (he1_2 (mem_filter.mp hi1).2) he1_3
            (hw_all _ hi1X).symm (hw_all _ (arcLen_spec hXsub hX2 i1).2.2.1)
            (segL C i2) (segR C X i2) (he2_2 (mem_filter.mp hi2).2) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
            (Or.inl ⟨h1L, Or.inl ⟨h, h2R⟩⟩)⟩
      · refine ⟨fun h => t3_c_plus_two_w1_bridge C hC hCmax (by omega) r1 wu hw hwu hwu_ne he1_1 (he1_2 (mem_filter.mp hi1).2) he1_3
            (hw_all _ hi1X).symm (hw_all _ (arcLen_spec hXsub hX2 i1).2.2.1)
            (segL C i2) (segR C X i2) (he2_2 (mem_filter.mp hi2).2) hd.1 hd.2.1 hd.2.2.1 hd.2.2.2.1
            (Or.inr ⟨h1R, Or.inr ⟨h, h2L⟩⟩),
          fun h => htri {wu, segR C X i1, segL C i2} (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
            Set.Pairwise, h1R, h2L, h, h1R.symm, h2L.symm, h.symm, h1R.ne, h2L.ne, h.ne, h1R.ne.symm, h2L.ne.symm, h.ne.symm])⟩
      · exact (hnot_bothR ⟨h1R, h2R⟩).elim
    have ho := (openArc_R2_eq C hC X hXsub hX2 i2 (mem_filter.mp hi2).2).1
    have hA : G.neighborFinset (segL C i1) ∩ openArc C X i2 = ∅ := by
      rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hLL h; exact hno_cross.1 h
    have hB : G.neighborFinset (segR C X i1) ∩ openArc C X i2 = ∅ := by
      rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hno_cross.2 h; exact hRR h
    rw [hA, hB]; simp
  have hH1_zero : ∀ i1 ∈ H1, ∀ i2 ∈ H1, i1 ≠ i2 →
      (G.neighborFinset (segL C i1) ∩ openArc C X i2).card + (G.neighborFinset (segR C X i1) ∩ openArc C X i2).card = 0 :=
    fun i1 h1 i2 h2 hne => hH_pair w1 hw1 hw1_ne i1 (mem_filter.mp h1).1 i2 (mem_filter.mp h2).1 hne (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hH2_zero : ∀ i1 ∈ H2, ∀ i2 ∈ H2, i1 ≠ i2 →
      (G.neighborFinset (segL C i1) ∩ openArc C X i2).card + (G.neighborFinset (segR C X i1) ∩ openArc C X i2).card = 0 :=
    fun i1 h1 i2 h2 hne => hH_pair w2 hw2 hw2_ne i1 (mem_filter.mp h1).1 i2 (mem_filter.mp h2).1 hne (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hpair_S_R2 : ∀ P : Finset (Fin C.length × Fin C.length),
      (∀ p ∈ P, p.1 ∈ R2 ∧ p.2 ∈ R2 ∧ p.1 ≠ p.2 ∧
        (G.neighborFinset (segL C p.1) ∩ openArc C X p.2).card + (G.neighborFinset (segR C X p.1) ∩ openArc C X p.2).card = 0) →
      2 * P.card ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
    intro P hP
    let All := R2.biUnion (fun i => (R2.erase i).image (fun j => (i, j)))
    have hP_sub : P ⊆ All := fun p hp => mem_biUnion.mpr ⟨p.1, (hP p hp).1,
      mem_image.mpr ⟨p.2, mem_erase.mpr ⟨(hP p hp).2.2.1.symm, (hP p hp).2.1⟩, rfl⟩⟩
    have hdisj : (R2 : Set (Fin C.length)).PairwiseDisjoint (fun i => (R2.erase i).image (fun j => (i, j))) :=
      fun a _ b _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
        obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
        exact hne (congrArg Prod.fst heq).symm
    have hAll_sum : ∑ p ∈ All, (2 - 2 * ((G.neighborFinset (segL C p.1) ∩ openArc C X p.2).card +
        (G.neighborFinset (segR C X p.1) ∩ openArc C X p.2).card)) =
        ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
      rw [sum_biUnion hdisj]
      refine sum_congr rfl fun i _ => sum_image (fun a _ b _ h => congrArg Prod.snd h)
    calc 2 * P.card = ∑ _p ∈ P, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ p ∈ P, (2 - 2 * ((G.neighborFinset (segL C p.1) ∩ openArc C X p.2).card +
            (G.neighborFinset (segR C X p.1) ∩ openArc C X p.2).card)) :=
          sum_congr rfl fun p hp => by rw [(hP p hp).2.2.2]
      _ ≤ ∑ p ∈ All, _ := sum_le_sum_of_subset hP_sub
      _ = _ := hAll_sum
  have hS_H1 : H1.card = 2 → 4 ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 *
      ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
    intro h2; obtain ⟨a, b, hab, hH1_eq⟩ := card_eq_two.mp h2
    have ha : a ∈ H1 := hH1_eq.symm ▸ by simp
    have hb : b ∈ H1 := hH1_eq.symm ▸ by simp
    have hP := hpair_S_R2 {(a, b), (b, a)} fun p hp => by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
      · exact ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1, hab, hH1_zero a ha b hb hab⟩
      · exact ⟨(mem_filter.mp hb).1, (mem_filter.mp ha).1, hab.symm, hH1_zero b hb a ha hab.symm⟩
    rw [card_pair (by intro e; exact hab (congrArg Prod.fst e))] at hP; exact hP
  have hS_H2 : H2.card = 2 → 4 ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 *
      ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
    intro h2; obtain ⟨a, b, hab, hH2_eq⟩ := card_eq_two.mp h2
    have ha : a ∈ H2 := hH2_eq.symm ▸ by simp
    have hb : b ∈ H2 := hH2_eq.symm ▸ by simp
    have hP := hpair_S_R2 {(a, b), (b, a)} fun p hp => by
      simp only [mem_insert, mem_singleton] at hp; rcases hp with rfl | rfl
      · exact ⟨(mem_filter.mp ha).1, (mem_filter.mp hb).1, hab, hH2_zero a ha b hb hab⟩
      · exact ⟨(mem_filter.mp hb).1, (mem_filter.mp ha).1, hab.symm, hH2_zero b hb a ha hab.symm⟩
    rw [card_pair (by intro e; exact hab (congrArg Prod.fst e))] at hP; exact hP
  have hS_H12 : H1.card = 2 → H2.card = 2 → ov < 2 → 8 ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 *
      ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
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
      (G.Adj w1 (segMid C j) ∨ G.Adj w2 (segMid C j)) →
      2 ≤ 4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) := by
    intro i hi j hj hmj
    have hiR2 : i ∈ R2 := by rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp h).1
    have hiS := (mem_filter.mp hiR2).1; have hjS := (mem_filter.mp hj).1
    have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    have hij : i ≠ j := fun e => by subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hj).2; omega
    have hbal := (hbal_R2 i hiR2).2.2.2 j (mem_erase.mpr ⟨hij.symm, hjS⟩)
    have hne4 : 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≠ 4 := by
      intro heq
      obtain ⟨hL_hit, hR_hit⟩ := hbal.2 (by rw [(mem_filter.mp hj).2]; exact heq) (mem_filter.mp hj).2
      have hLL : ¬ G.Adj (segL C i) (segL C j) := hW2a i j hij hiX hjX
      have hRR : ¬ G.Adj (segR C X i) (segR C X j) := by
        rw [hprev_eq i hiS, hprev_eq j hjS]
        exact hW2b (nextX C X i) (nextX C X j) (fun e => hij (nextX_injOn hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
          (arcLen_spec hXsub hX2 i).2.2.1 (arcLen_spec hXsub hX2 j).2.2.1
      have hba : G.Adj (segR C X i) (segL C j) := hL_hit.resolve_left hLL
      have hab : G.Adj (segL C i) (segR C X j) := hR_hit.resolve_right hRR
      obtain ⟨he1, he3, he2_imp⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i hiX
      have he2 := he2_imp (mem_filter.mp hiR2).2
      obtain ⟨ho_j, _, _, _, hej1, hej2, _, _⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hj).2
      have hd_arc := openArc_disjoint_openArc hC.2.1 hXsub hX2 hiX hjX hij
      have hdisj_i : ∀ z ∈ openArc C X j, z ≠ segL C i ∧ z ≠ segR C X i := fun z hz =>
        ⟨fun e => Finset.disjoint_left.mp hd_arc (hends i hiS).1 (e ▸ hz),
         fun e => Finset.disjoint_left.mp hd_arc (hends i hiS).2.1 (e ▸ hz)⟩
      have ha_d := hdisj_i (segL C j) (ho_j ▸ by simp)
      have hm_d := hdisj_i (segMid C j) (ho_j ▸ by simp)
      have hb_d := hdisj_i (segR C X j) (ho_j ▸ by simp)
      let ri : SegReplace V := { x1 := C[i.val]'i.isLt, a := segL C i, b := segR C X i, x2 := C[(nextX C X i).val]'(nextX C X i).isLt, w := w }
      have hsame : ∀ (wu : V), wu ∉ C → wu ≠ w → (G.Adj wu (segL C i) ∨ G.Adj wu (segR C X i)) → G.Adj wu (segMid C j) → False := by
        intro wu hwu hwu_ne hwi hwm
        rcases hwi with hwa | hwb
        · exact t3_c_plus_two_w1_bridge C hC hCmax (by omega) ri wu hw hwu hwu_ne he1 he2 he3
            (hw_all _ hiX).symm (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1)
            (segL C j) (segMid C j) hej1 ha_d.1 ha_d.2 hm_d.1 hm_d.2 (Or.inl ⟨hwa, Or.inl ⟨hba, hwm⟩⟩)
        · exact t3_c_plus_two_w1_bridge C hC hCmax (by omega) ri wu hw hwu hwu_ne he1 he2 he3
            (hw_all _ hiX).symm (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1)
            (segMid C j) (segR C X j) hej2 hm_d.1 hm_d.2 hb_d.1 hb_d.2 (Or.inr ⟨hwb, Or.inr ⟨hab, hwm⟩⟩)
      have hdiff : ∀ (wa wb : V), wa ∉ C → wb ∉ C → wa ≠ w → wb ≠ w → wa ≠ wb →
          (G.Adj wa (segL C i) ∨ G.Adj wa (segR C X i)) → G.Adj wb (segMid C j) → False := by
        intro wa wb hwa hwb hwa_ne hwb_ne hwab hwi hwm
        rcases hwi with hwa' | hwb'
        · exact hnoHam (t3_w1_hit_forbids_w2_neighbor_ends C hC ri wa wb hcard_t3 (by omega) hw hwa hwb
            hwa_ne hwb_ne hwab he1 he2 he3 (hw_all _ hiX).symm (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1)
            (segL C j) (segMid C j) hej1 ha_d.1 ha_d.2 hm_d.1 hm_d.2 (Or.inl ⟨hwa', Or.inr ⟨hwm, Or.inr hba⟩⟩))
        · exact hnoHam (t3_w1_hit_forbids_w2_neighbor_ends C hC ri wa wb hcard_t3 (by omega) hw hwa hwb
            hwa_ne hwb_ne hwab he1 he2 he3 (hw_all _ hiX).symm (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1)
            (segMid C j) (segR C X j) hej2 hm_d.1 hm_d.2 hb_d.1 hb_d.2 (Or.inr ⟨hwb', Or.inl ⟨hwm, Or.inr hab⟩⟩))
      rcases mem_union.mp hi with hi1 | hi2 <;> rcases hmj with hm1 | hm2
      · exact hsame w1 hw1 hw1_ne (mem_filter.mp hi1).2 hm1
      · exact hdiff w1 w2 hw1 hw2 hw1_ne hw2_ne hw12_ne (mem_filter.mp hi1).2 hm2
      · exact hdiff w2 w1 hw2 hw1 hw2_ne hw1_ne hw12_ne.symm (mem_filter.mp hi2).2 hm1
      · exact hsame w2 hw2 hw2_ne (mem_filter.mp hi2).2 hm2
    have hle := hbal.1; rw [(mem_filter.mp hj).2] at hle; omega
  let R3_M := R3.filter (fun j => G.Adj w1 (segMid C j) ∨ G.Adj w2 (segMid C j))
  have hmax_le_M : max m1_r3 m2_r3 ≤ R3_M.card := max_le
    (card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inl (mem_filter.mp hj).2⟩)
    (card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inr (mem_filter.mp hj).2⟩)
  have hR3L_per_H : ∀ i ∈ H1 ∪ H2,
      2 * max m1_r3 m2_r3 ≤ ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
    intro i hi
    calc 2 * max m1_r3 m2_r3 ≤ 2 * R3_M.card := Nat.mul_le_mul_left 2 hmax_le_M
      _ = ∑ _j ∈ R3_M, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R3_M, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
          sum_le_sum fun j hj => hH_r3_loss i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hR3L_H : (H1.card + H2.card - ov) * (2 * max m1_r3 m2_r3) ≤
      ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
    have hu_card : (H1 ∪ H2).card = H1.card + H2.card - ov := by
      have := card_union_add_card_inter H1 H2; dsimp only [ov]; omega
    calc (H1.card + H2.card - ov) * (2 * max m1_r3 m2_r3)
        = ∑ _i ∈ H1 ∪ H2, (2 * max m1_r3 m2_r3) := by rw [sum_const, smul_eq_mul, hu_card]
      _ ≤ ∑ i ∈ H1 ∪ H2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := sum_le_sum hR3L_per_H
      _ ≤ _ := sum_le_sum_of_subset (union_subset (filter_subset _ _) (filter_subset _ _))
  have hdw_eq : ∀ i ∈ R2,
      (G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card =
        (if i ∈ H1 then 1 else 0) + (if i ∈ H2 then 1 else 0) := by
    intro i hi
    have hnot_both : ∀ wu : V, ¬ (G.Adj wu (segL C i) ∧ G.Adj wu (segR C X i)) := by
      rintro wu ⟨h1, h2⟩
      have hab := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).2
      exact htri {wu, segL C i, segR C X i} (by simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff,
        Set.Pairwise, h1, h2, hab, h1.symm, h2.symm, hab.symm, h1.ne, h2.ne, hab.ne, h1.ne.symm, h2.ne.symm, hab.ne.symm])
    have h1 : ∀ z : V, (G.neighborFinset z ∩ {w1, w2}).card = (if G.Adj w1 z then 1 else 0) + (if G.Adj w2 z then 1 else 0) := by
      intro z
      rw [show G.neighborFinset z ∩ {w1, w2} = ({w1, w2} : Finset V).filter (fun u => G.Adj u z) by
        ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm], card_filter, sum_pair hw12_ne]
    rw [h1, h1]
    have hm1 : (if i ∈ H1 then 1 else 0) = (if G.Adj w1 (segL C i) then 1 else 0) + (if G.Adj w1 (segR C X i) then 1 else 0) := by
      by_cases ha : G.Adj w1 (segL C i)
      · have hb : ¬ G.Adj w1 (segR C X i) := fun h => hnot_both w1 ⟨ha, h⟩
        simp [H1, hi, ha, hb]
      · by_cases hb : G.Adj w1 (segR C X i) <;> simp [H1, hi, ha, hb]
    have hm2 : (if i ∈ H2 then 1 else 0) = (if G.Adj w2 (segL C i) then 1 else 0) + (if G.Adj w2 (segR C X i) then 1 else 0) := by
      by_cases ha : G.Adj w2 (segL C i)
      · have hb : ¬ G.Adj w2 (segR C X i) := fun h => hnot_both w2 ⟨ha, h⟩
        simp [H2, hi, ha, hb]
      · by_cases hb : G.Adj w2 (segR C X i) <;> simp [H2, hi, ha, hb]
    omega
  have hH_eval : ∀ i ∈ H1 ∪ H2,
      2 * (2 - ((if i ∈ H1 then 1 else 0) + (if i ∈ H2 then 1 else 0))) + al + 2 * max m1_r3 m2_r3 +
      (if (i ∈ H1 ∧ H1.card = 2) ∨ (i ∈ H2 ∧ H2.card = 2) then 2 else 0) ≤ 2 * c := by
    intro i hi
    have hiR2 : i ∈ R2 := by rcases mem_union.mp hi with h | h <;> exact (mem_filter.mp h).1
    have hb := (hbal_R2 i hiR2).1
    rw [hdw_eq i hiR2] at hb
    have hsub_R3 : R3 ⊆ IX_S.erase i := fun j hj => mem_erase.mpr ⟨fun e => by
      subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
    have hR3_term : 2 * max m1_r3 m2_r3 ≤ ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
      have heq : ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) =
          ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [← heq]; exact hR3L_per_H i hi
    by_cases h2 : (i ∈ H1 ∧ H1.card = 2) ∨ (i ∈ H2 ∧ H2.card = 2)
    · rw [if_pos h2]
      have hex_j : ∃ j ∈ R2.erase i,
          (G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 0 := by
        rcases h2 with ⟨hi1, hc2⟩ | ⟨hi2, hc2⟩
        · obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (H1.erase i).card by rw [card_erase_of_mem hi1, hc2]; omega)
          exact ⟨j, mem_erase.mpr ⟨(mem_erase.mp hj).1, (mem_filter.mp (mem_erase.mp hj).2).1⟩,
            hH1_zero i hi1 j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm⟩
        · obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < (H2.erase i).card by rw [card_erase_of_mem hi2, hc2]; omega)
          exact ⟨j, mem_erase.mpr ⟨(mem_erase.mp hj).1, (mem_filter.mp (mem_erase.mp hj).2).1⟩,
            hH2_zero i hi2 j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm⟩
      obtain ⟨j0, hj0, hj0_z⟩ := hex_j
      have hj0_notR3 : j0 ∉ R3 := fun h => by
        have := (mem_filter.mp (mem_erase.mp hj0).2).2; have := (mem_filter.mp h).2; omega
      have hsub_ins : insert j0 R3 ⊆ IX_S.erase i := insert_subset
        (mem_erase.mpr ⟨(mem_erase.mp hj0).1, (mem_filter.mp (mem_erase.mp hj0).2).1⟩) hsub_R3
      have hsum_ins := sum_le_sum_of_subset (f := fun j => (segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) hsub_ins
      rw [sum_insert hj0_notR3, (mem_filter.mp (mem_erase.mp hj0).2).2, hj0_z] at hsum_ins
      dsimp only [al, IX_S] at hb hsum_ins ⊢; omega
    · rw [if_neg h2]
      have hsum := sum_le_sum_of_subset (f := fun j => (segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) hsub_R3
      dsimp only [al, IX_S] at hb hsum ⊢; omega
  have hH1_only : ov < H1.card → 2 + al + 2 * max m1_r3 m2_r3 + (if H1.card = 2 then 2 else 0) ≤ 2 * c := by
    intro hlt
    have hpos : 0 < (H1 \ H2).card := by
      have : (H1 \ H2).card + ov = H1.card := by dsimp only [ov]; rw [card_sdiff_add_card_inter]
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hi1 := (mem_sdiff.mp hi).1; have hi2 := (mem_sdiff.mp hi).2
    have h := hH_eval i (mem_union_left _ hi1)
    simp only [hi1, hi2, ite_true, ite_false, true_and, false_and, or_false] at h; omega
  have hH2_only : ov < H2.card → 2 + al + 2 * max m1_r3 m2_r3 + (if H2.card = 2 then 2 else 0) ≤ 2 * c := by
    intro hlt
    have hpos : 0 < (H2 \ H1).card := by
      have : (H2 \ H1).card + ov = H2.card := by dsimp only [ov]; rw [inter_comm, card_sdiff_add_card_inter]
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hi2 := (mem_sdiff.mp hi).1; have hi1 := (mem_sdiff.mp hi).2
    have h := hH_eval i (mem_union_right _ hi2)
    simp only [hi1, hi2, ite_true, ite_false, true_and, false_and, false_or] at h; omega
  have hH_ov : 1 ≤ ov → al + 2 * max m1_r3 m2_r3 + (if H1.card = 2 ∨ H2.card = 2 then 2 else 0) ≤ 2 * c := by
    intro hpos
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hi1 := (mem_inter.mp hi).1; have hi2 := (mem_inter.mp hi).2
    have h := hH_eval i (mem_union_left _ hi1)
    simp only [hi1, hi2, ite_true, true_and] at h; omega
  exact ⟨hmBs_lb, hBs_grt, hH1_zero, hH2_zero, hS_H1, hS_H2, hS_H12, hH1_only, hH2_only, hH_ov, hR3L_H⟩


private lemma r2_four_zero_pairs_ge8 {α : Type*} [DecidableEq α]
    (R2 : Finset α) (f : α → α → ℕ)
    (i1 i2 p q : α) (hi1 : i1 ∈ R2) (hi2 : i2 ∈ R2) (hp : p ∈ R2) (hq : q ∈ R2)
    (h12 : i1 ≠ i2) (hpq : p ≠ q)
    (hnot12 : ¬ ((p = i1 ∧ q = i2) ∨ (p = i2 ∧ q = i1)))
    (hf12 : f i1 i2 = 0) (hf21 : f i2 i1 = 0) (hfpq : f p q = 0) (hfqp : f q p = 0) :
    8 ≤ ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * f i j) := by
  let P : Finset (α × α) := {(i1, i2), (i2, i1)} ∪ {(p, q), (q, p)}
  have hdisjP : Disjoint ({(i1, i2), (i2, i1)} : Finset (α × α)) {(p, q), (q, p)} := by
    rw [Finset.disjoint_left]; intro z h1 h2
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with heq | heq <;>
      (have e1 := congrArg Prod.fst heq; have e2 := congrArg Prod.snd heq; exact hnot12 (by tauto))
  have hPc : P.card = 4 := by
    rw [card_union_of_disjoint hdisjP, card_pair (by intro e; exact h12 (congrArg Prod.fst e)),
      card_pair (by intro e; exact hpq (congrArg Prod.fst e))]
  let All := R2.biUnion (fun i => (R2.erase i).image (fun j => (i, j)))
  have hdisjA : (R2 : Set α).PairwiseDisjoint (fun i => (R2.erase i).image (fun j => (i, j))) :=
    fun a _ b _ hne => Finset.disjoint_left.mpr fun z h1 h2 => by
      obtain ⟨_, _, rfl⟩ := mem_image.mp h1; obtain ⟨_, _, heq⟩ := mem_image.mp h2
      exact hne (congrArg Prod.fst heq).symm
  have hAll_sum : ∑ z ∈ All, (2 - 2 * f z.1 z.2) = ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * f i j) := by
    rw [sum_biUnion hdisjA]; exact sum_congr rfl fun i _ => sum_image (fun a _ b _ h => congrArg Prod.snd h)
  have hP_sub : P ⊆ All := fun z hz => by
    simp only [P, mem_union, mem_insert, mem_singleton] at hz
    rcases hz with (rfl | rfl) | (rfl | rfl)
    · exact mem_biUnion.mpr ⟨i1, hi1, mem_image.mpr ⟨i2, mem_erase.mpr ⟨h12.symm, hi2⟩, rfl⟩⟩
    · exact mem_biUnion.mpr ⟨i2, hi2, mem_image.mpr ⟨i1, mem_erase.mpr ⟨h12, hi1⟩, rfl⟩⟩
    · exact mem_biUnion.mpr ⟨p, hp, mem_image.mpr ⟨q, mem_erase.mpr ⟨hpq.symm, hq⟩, rfl⟩⟩
    · exact mem_biUnion.mpr ⟨q, hq, mem_image.mpr ⟨p, mem_erase.mpr ⟨hpq, hp⟩, rfl⟩⟩
  have h8 : 8 = ∑ z ∈ P, (2 - 2 * f z.1 z.2) := by
    calc 8 = ∑ _z ∈ P, 2 := by rw [sum_const, smul_eq_mul, hPc]
      _ = ∑ z ∈ P, (2 - 2 * f z.1 z.2) := sum_congr rfl fun z hz => by
          simp only [P, mem_union, mem_insert, mem_singleton] at hz
          rcases hz with (rfl | rfl) | (rfl | rfl)
          · rw [hf12]
          · rw [hf21]
          · rw [hfpq]
          · rw [hfqp]
  have hle := sum_le_sum_of_subset (f := fun z : α × α => 2 - 2 * f z.1 z.2) hP_sub
  rw [hAll_sum] at hle; exact h8.le.trans hle

private lemma c3_t3_r2_eq_K_subB [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w w1 w2 : V) (hw : w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ w) (hw2_ne : w2 ≠ w) (hw12_ne : w1 ≠ w2)
    (hcard_t3 : C.length + 3 = Fintype.card V)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hK5 : 5 ≤ vertexConnectivity G) (hClen_eq : C.length = 3 * vertexConnectivity G)
    (hr2_eq_K : (segR2 C X).card = vertexConnectivity G)
    (hw_all : ∀ x ∈ X, G.Adj w x)
    (i1 i2 : Fin C.length) (h12_ne : i1 ≠ i2)
    (hi1R2 : i1 ∈ segR2 C X) (hi2R2 : i2 ∈ segR2 C X)
    (hw2_a1 : G.Adj w2 (segL C i1)) (hw2_b2 : G.Adj w2 (segR C X i2))
    (hU1_le2 : (X \ (G.neighborFinset w1 ∩ X)).card ≤ 2)
    (hU2_le2 : (X \ (G.neighborFinset w2 ∩ X)).card ≤ 2)
    (hi1_U1 : C[i1.val]'i1.isLt ∈ X \ (G.neighborFinset w1 ∩ X))
    (hi1_U2 : C[i1.val]'i1.isLt ∈ X \ (G.neighborFinset w2 ∩ X))
    (hnx2_U1 : C[(nextX C X i2).val]'(nextX C X i2).isLt ∈ X \ (G.neighborFinset w1 ∩ X))
    (hnx2_U2 : C[(nextX C X i2).val]'(nextX C X i2).isLt ∈ X \ (G.neighborFinset w2 ∩ X))
    (hedge_any : ∀ p ∈ segR2 C X, ∀ q ∈ segR2 C X, p ≠ q →
      ¬ ((p = i1 ∧ q = i2) ∨ (p = i2 ∧ q = i1)) →
      G.Adj (segL C p) (segR C X q) ∨ G.Adj (segL C q) (segR C X p))
    (hforbid_L : ∀ (wa wb : V), wa ∉ C → wb ∉ C → wa ≠ w → wb ≠ w → wa ≠ wb →
      ∀ i ∈ segR2 C X, ∀ j ∈ segR2 C X, i ≠ j → G.Adj wa (segL C i) → G.Adj wb (C[j.val]'j.isLt) →
      ¬ G.Adj (segR C X i) (segL C j))
    (hforbid_R : ∀ (wa wb : V), wa ∉ C → wb ∉ C → wa ≠ w → wb ≠ w → wa ≠ wb →
      ∀ i ∈ segR2 C X, ∀ j ∈ segR2 C X, i ≠ j → G.Adj wa (segR C X i) →
      G.Adj wb (C[(nextX C X j).val]'(nextX C X j).isLt) →
      ¬ G.Adj (segL C i) (segR C X j)) :
    False := by
  let K := vertexConnectivity G
  have hc0 : 0 < C.length := by omega
  let R2 := segR2 C X
  let U1 := X \ (G.neighborFinset w1 ∩ X)
  let U2 := X \ (G.neighborFinset w2 ∩ X)
  change R2.card = K at hr2_eq_K
  change U1.card ≤ 2 at hU1_le2
  change U2.card ≤ 2 at hU2_le2
  change C[i1.val]'i1.isLt ∈ U1 at hi1_U1
  change C[i1.val]'i1.isLt ∈ U2 at hi1_U2
  change C[(nextX C X i2).val]'(nextX C X i2).isLt ∈ U1 at hnx2_U1
  change C[(nextX C X i2).val]'(nextX C X i2).isLt ∈ U2 at hnx2_U2
  have hR2_mem : ∀ {i : Fin C.length}, i ∈ R2 →
      i ∈ (univ : Finset (Fin C.length)).filter (fun t => C[t.val]'t.isLt ∈ X) :=
    fun hi => (mem_filter.mp (mem_filter.mp hi).1).1
  have hR2_X : ∀ (i : Fin C.length), i ∈ R2 → C[i.val]'i.isLt ∈ X :=
    fun _ hi => (mem_filter.mp (hR2_mem hi)).2
  have hL_inj : ∀ T : Finset (Fin C.length), Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (T : Set (Fin C.length)) :=
    fun _ a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hR_inj : ∀ T : Finset (Fin C.length), T ⊆ R2 →
      Set.InjOn (fun i : Fin C.length => C[(nextX C X i).val]'(nextX C X i).isLt) (T : Set (Fin C.length)) :=
    fun T hT a ha b hb h => nextX_injOn hXsub hX2 (hR2_mem (hT ha)) (hR2_mem (hT hb))
      (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  let R2' := (R2.erase i1).erase i2
  have hR2'_c : R2'.card = K - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h12_ne.symm, hi2R2⟩), card_erase_of_mem hi1R2, hr2_eq_K]; omega
  have harc3 : ∀ i ∈ R2, arcLen C X i = 3 := fun i hi => by have := (mem_filter.mp hi).2; unfold segLen at this; omega
  have hcdist_ge3 : ∀ a ∈ R2, ∀ b ∈ R2, a ≠ b → 3 ≤ (b.val + C.length - a.val) % C.length := by
    intro a ha b hb hab
    set d := (b.val + C.length - a.val) % C.length
    have hadd : (a.val + d) % C.length = b.val := cycSub_add a.isLt b.isLt
    have hspec := arcLen_spec hXsub hX2 a; have h3 := harc3 a ha
    by_contra! hlt
    have hd0 : d ≠ 0 := fun h0 => hab (Fin.ext (by rw [← hadd, h0, Nat.add_zero, Nat.mod_eq_of_lt a.isLt]))
    exact hspec.2.2.2 d (by omega) (by omega) (by simpa [hadd] using hR2_X _ (hb))
  have hclk : ∀ j ∈ R2, ∀ p ∈ R2, ∀ q ∈ R2, j ≠ p → j ≠ q → p ≠ q →
      (p.val + C.length - j.val) % C.length < (q.val + C.length - j.val) % C.length →
      G.Adj (segL C p) (segR C X j) → G.Adj (segL C j) (segR C X q) → False := by
    intro j hj p hp q hq hjp hjq hpq hlt hpj hjq_e
    set dp := (p.val + C.length - j.val) % C.length
    set dq := (q.val + C.length - j.val) % C.length
    have hdp3 : 3 ≤ dp := hcdist_ge3 j hj p hp hjp
    have hdp_add : (j.val + dp) % C.length = p.val := cycSub_add j.isLt p.isLt
    have hdq_add : (j.val + dq) % C.length = q.val := cycSub_add j.isLt q.isLt
    have hdp_lt : dp < C.length := Nat.mod_lt _ hc0
    have hdq_lt : dq < C.length := Nat.mod_lt _ hc0
    have hdq_ge : dp + 3 ≤ dq := by
      have hspec := arcLen_spec hXsub hX2 p; have h3 := harc3 p hp
      by_contra! hlt3
      have hmod : (p.val + (dq - dp)) % C.length = q.val := by
        rw [← hdp_add, Nat.mod_add_mod, show j.val + dp + (dq - dp) = j.val + dq by omega, hdq_add]
      exact hspec.2.2.2 (dq - dp) (by omega) (by omega) (by simpa [hmod] using hR2_X _ (hq))
    have hdq_ub : dq + 2 < C.length := by
      have hspec := arcLen_spec hXsub hX2 q; have h3 := harc3 q hq
      by_contra! hge
      have hmod : (q.val + (C.length - dq)) % C.length = j.val := by
        rw [← hdq_add, Nat.mod_add_mod, show j.val + dq + (C.length - dq) = j.val + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
      exact hspec.2.2.2 (C.length - dq) (by omega) (by omega) (by simpa [hmod] using hR2_X _ (hj))
    have hL_1 : (cycleArc C j.val)[1]'(by rw [cycleArc_length (le_of_lt j.isLt)]; omega) = segL C j := by
      rw [cycleArc_getElem j.isLt (by omega)]; rfl
    have hL_2 : (cycleArc C j.val)[2]'(by rw [cycleArc_length (le_of_lt j.isLt)]; omega) = segR C X j := by
      rw [cycleArc_getElem j.isLt (by omega)]; dsimp only [segR]; congr 1; rw [(mem_filter.mp hj).2]
    have hL_pi : (cycleArc C j.val)[dp]'(by rw [cycleArc_length (le_of_lt j.isLt)]; omega) = C[p.val]'p.isLt := by
      rw [cycleArc_getElem j.isLt (by omega)]; congr 1
    have hL_pi1 : (cycleArc C j.val)[dp + 1]'(by rw [cycleArc_length (le_of_lt j.isLt)]; omega) = segL C p := by
      rw [cycleArc_getElem j.isLt (by omega)]; dsimp only [segL, cycNext]; congr 1
      rw [show j.val + (dp + 1) = (j.val + dp) + 1 by omega, ← Nat.mod_add_mod, hdp_add]
    have hL_pk : (cycleArc C j.val)[dq + 2]'(by rw [cycleArc_length (le_of_lt j.isLt)]; omega) = segR C X q := by
      rw [cycleArc_getElem j.isLt (by omega)]; dsimp only [segR]; congr 1; rw [(mem_filter.mp hq).2]
      rw [show j.val + (dq + 2) = (j.val + dq) + 2 by omega, ← Nat.mod_add_mod, hdq_add]
    have hL_pk1 : (cycleArc C j.val)[(dq + 2 + 1) % C.length]'(by rw [cycleArc_length (le_of_lt j.isLt)]; exact Nat.mod_lt _ hc0) =
        C[(nextX C X q).val]'(nextX C X q).isLt := by
      rw [cycleArc_getElem j.isLt (Nat.mod_lt _ hc0)]; congr 1
      change (j.val + (dq + 2 + 1) % C.length) % C.length = (q.val + arcLen C X q) % C.length
      rw [harc3 q hq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show j.val + (dq + 2 + 1) = (j.val + dq) + 3 by omega, ← Nat.mod_add_mod, hdq_add]
    exact clockwise_c_plus_one_no_2path C hC hCmax w hw j.val j.isLt dp (dq + 2) hdp3 (by omega) hdq_ub
      (hL_pi.symm ▸ hw_all _ (hR2_X _ hp))
      (hL_pk1.symm ▸ hw_all _ (arcLen_spec hXsub hX2 q).2.2.1)
      (hL_pi1.symm ▸ hL_2.symm ▸ hpj) (hL_1.symm ▸ hL_pk.symm ▸ hjq_e)
  let S1' := R2'.filter (fun j => G.Adj w1 (C[j.val]'j.isLt) ∧ G.Adj w1 (C[(nextX C X j).val]'(nextX C X j).isLt))
  have hS1'_ne : S1'.Nonempty := by
    have hsub : R2' \ S1' ⊆ (R2'.filter (fun j => C[j.val]'j.isLt ∈ U1)) ∪
        (R2'.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ U1)) := by
      intro j hj; have hj' := (mem_sdiff.mp hj).1
      have hjR2 := (mem_erase.mp (mem_erase.mp hj').2).2
      by_cases ha : G.Adj w1 (C[j.val]'j.isLt)
      · have hb : ¬ G.Adj w1 (C[(nextX C X j).val]'(nextX C X j).isLt) := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hj', ha, h⟩)
        exact mem_union_right _ (mem_filter.mpr ⟨hj', mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 j).2.2.1, by simp [G.mem_neighborFinset, hb]⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hj', mem_sdiff.mpr ⟨hR2_X _ (hjR2), by simp [G.mem_neighborFinset, ha]⟩⟩)
    have hL1 : (R2'.filter (fun j => C[j.val]'j.isLt ∈ U1)).card ≤ 1 := by
      have himg : (R2'.filter (fun j => C[j.val]'j.isLt ∈ U1)).image (fun j => C[j.val]'j.isLt) ⊆ U1.erase (C[i1.val]'i1.isLt) := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        exact mem_erase.mpr ⟨fun e => (mem_erase.mp (mem_erase.mp (mem_filter.mp hj).1).2).1
          (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e)), (mem_filter.mp hj).2⟩
      have hc := card_le_card himg; rw [card_image_of_injOn (hL_inj _), card_erase_of_mem hi1_U1] at hc; omega
    have hR1 : (R2'.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ U1)).card ≤ 1 := by
      have hsubR2 : R2'.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ U1) ⊆ R2 :=
        (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
      have himg : (R2'.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ U1)).image
          (fun j => C[(nextX C X j).val]'(nextX C X j).isLt) ⊆ U1.erase (C[(nextX C X i2).val]'(nextX C X i2).isLt) := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        exact mem_erase.mpr ⟨fun e => (mem_erase.mp (mem_filter.mp hj).1).1
          (nextX_injOn hXsub hX2 (hR2_mem (hsubR2 hj)) (hR2_mem hi2R2) (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e))),
          (mem_filter.mp hj).2⟩
      have hc := card_le_card himg; rw [card_image_of_injOn (hR_inj _ hsubR2), card_erase_of_mem hnx2_U1] at hc; omega
    have hd := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (show S1' ⊆ R2' from filter_subset _ _)] at hd
    exact Finset.card_pos.mp (by omega)
  obtain ⟨j, hjS1⟩ := hS1'_ne
  have hj' := (mem_filter.mp hjS1).1
  have hj_ne2 : j ≠ i2 := (mem_erase.mp hj').1
  have hj_ne1 : j ≠ i1 := (mem_erase.mp (mem_erase.mp hj').2).1
  have hjR2 : j ∈ R2 := (mem_erase.mp (mem_erase.mp hj').2).2
  have hw1_jL : G.Adj w1 (C[j.val]'j.isLt) := (mem_filter.mp hjS1).2.1
  have hw1_jR : G.Adj w1 (C[(nextX C X j).val]'(nextX C X j).isLt) := (mem_filter.mp hjS1).2.2
  have hi1_to_j : G.Adj (segL C i1) (segR C X j) :=
    (hedge_any i1 hi1R2 j hjR2 hj_ne1.symm (by rintro (⟨_, rfl⟩ | ⟨h, _⟩); exact hj_ne2 rfl; exact h12_ne h)).resolve_right fun h =>
      hforbid_L w2 w1 hw2 hw1 hw2_ne hw1_ne hw12_ne.symm i1 hi1R2 j hjR2 hj_ne1.symm hw2_a1 hw1_jL h.symm
  have hj_to_i2 : G.Adj (segL C j) (segR C X i2) :=
    (hedge_any i2 hi2R2 j hjR2 hj_ne2.symm (by rintro (⟨h, _⟩ | ⟨_, rfl⟩); exact h12_ne h.symm; exact hj_ne1 rfl)).resolve_left
      (hforbid_R w2 w1 hw2 hw1 hw2_ne hw1_ne hw12_ne.symm i2 hi2R2 j hjR2 hj_ne2.symm hw2_b2 hw1_jR)
  have h2path_fwd : ∀ p ∈ R2, ∀ q ∈ R2, ∀ r ∈ R2, p ≠ q → p ≠ r → q ≠ r →
      (p = j ∨ q = j) → G.Adj (segL C p) (segR C X q) → G.Adj (segL C q) (segR C X r) →
      ¬ G.Adj w2 (C[(nextX C X r).val]'(nextX C X r).isLt) := by
    intro p hp q hq r hr hpq hpr hqr hpqj h1 h2 hw2r
    have hpX := hR2_X _ (hp); have hqX := hR2_X _ (hq)
    have hrX := hR2_X _ (hr)
    obtain ⟨hep1, hep3, hep2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b p hpX
    obtain ⟨heq1, heq3, heq2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b q hqX
    obtain ⟨_, her3, _⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b r hrX
    have hdpq := seg_disjoint_of_ne C hC X hXsub hX2 p q hpX hqX (by rw [(mem_filter.mp hp).2]) (by rw [(mem_filter.mp hq).2]) hpq
    have hdqp := seg_disjoint_of_ne C hC X hXsub hX2 q p hqX hpX (by rw [(mem_filter.mp hq).2]) (by rw [(mem_filter.mp hp).2]) hpq.symm
    have hdrp := seg_disjoint_of_ne C hC X hXsub hX2 r p hrX hpX (by rw [(mem_filter.mp hr).2]) (by rw [(mem_filter.mp hp).2]) hpr.symm
    have hdrq := seg_disjoint_of_ne C hC X hXsub hX2 r q hrX hqX (by rw [(mem_filter.mp hr).2]) (by rw [(mem_filter.mp hq).2]) hqr.symm
    have hrun : ∀ (wp wq : V), wp ∉ C → wq ∉ C → wp ≠ wq → w2 ≠ wp → w2 ≠ wq →
        G.Adj wp (C[p.val]'p.isLt) → G.Adj wp (C[(nextX C X p).val]'(nextX C X p).isLt) →
        G.Adj wq (C[q.val]'q.isLt) → G.Adj wq (C[(nextX C X q).val]'(nextX C X q).isLt) → False := by
      intro wp wq hwp hwq hwpq hw2p hw2q hp1 hp2 hq1 hq2
      let rp : SegReplace V := { x1 := C[p.val]'p.isLt, a := segL C p, b := segR C X p, x2 := C[(nextX C X p).val]'(nextX C X p).isLt, w := wp }
      let rq : SegReplace V := { x1 := C[q.val]'q.isLt, a := segL C q, b := segR C X q, x2 := C[(nextX C X q).val]'(nextX C X q).isLt, w := wq }
      have hrpq : rp ≠ rq := fun e => hwpq (congrArg SegReplace.w e)
      exact hnoHam (general_t_insertion_hamiltonian C hC [rp, rq] (by simp) w2 hw2
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hw2p; exact hw2q)
        (by simp; omega) (by simp; omega) (by simp [rp, rq, hwpq])
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hwp; exact hwq)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hep1, hep2 (mem_filter.mp hp).2, hep3, hp1.symm, hp2⟩
          · exact ⟨heq1, heq2 (mem_filter.mp hq).2, heq3, hq1.symm, hq2⟩)
        (fun a ha b hb hne => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · exact hdpq
          · exact hdqp
          · exact (hne rfl).elim)
        (by simp [hrpq])
        (segR C X r) (C[(nextX C X r).val]'(nextX C X r).isLt) her3
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hdrp.2.2.1, hdrp.2.2.2.1, hdrp.2.2.2.2.2.2.1, hdrp.2.2.2.2.2.2.2⟩
          · exact ⟨hdrq.2.2.1, hdrq.2.2.2.1, hdrq.2.2.2.2.2.2.1, hdrq.2.2.2.2.2.2.2⟩)
        hw2r.symm (by simp [List.isChain_cons_cons, rp, rq, h1]) (by simpa [rq] using h2))
    rcases hpqj with rfl | rfl
    · exact hrun w1 w hw1 hw hw1_ne hw12_ne.symm hw2_ne hw1_jL hw1_jR (hw_all _ hqX) (hw_all _ (arcLen_spec hXsub hX2 q).2.2.1)
    · exact hrun w w1 hw hw1 hw1_ne.symm hw2_ne hw12_ne.symm (hw_all _ hpX) (hw_all _ (arcLen_spec hXsub hX2 p).2.2.1) hw1_jL hw1_jR
  have h2path_rev : ∀ p ∈ R2, ∀ q ∈ R2, ∀ r ∈ R2, p ≠ q → p ≠ r → q ≠ r →
      (q = j ∨ r = j) → G.Adj (segL C p) (segR C X q) → G.Adj (segL C q) (segR C X r) →
      ¬ G.Adj w2 (C[p.val]'p.isLt) := by
    intro p hp q hq r hr hpq hpr hqr hqrj h1 h2 hw2p
    have hpX := hR2_X _ (hp); have hqX := hR2_X _ (hq)
    have hrX := hR2_X _ (hr)
    obtain ⟨hep1, _, _⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b p hpX
    obtain ⟨heq1, heq3, heq2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b q hqX
    obtain ⟨her1, her3, her2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b r hrX
    have hdqr := seg_disjoint_of_ne C hC X hXsub hX2 q r hqX hrX (by rw [(mem_filter.mp hq).2]) (by rw [(mem_filter.mp hr).2]) hqr
    have hdrq := seg_disjoint_of_ne C hC X hXsub hX2 r q hrX hqX (by rw [(mem_filter.mp hr).2]) (by rw [(mem_filter.mp hq).2]) hqr.symm
    have hdpq := seg_disjoint_of_ne C hC X hXsub hX2 p q hpX hqX (by rw [(mem_filter.mp hp).2]) (by rw [(mem_filter.mp hq).2]) hpq
    have hdpr := seg_disjoint_of_ne C hC X hXsub hX2 p r hpX hrX (by rw [(mem_filter.mp hp).2]) (by rw [(mem_filter.mp hr).2]) hpr
    have hrun : ∀ (wq wr : V), wq ∉ C → wr ∉ C → wq ≠ wr → w2 ≠ wq → w2 ≠ wr →
        G.Adj wq (C[q.val]'q.isLt) → G.Adj wq (C[(nextX C X q).val]'(nextX C X q).isLt) →
        G.Adj wr (C[r.val]'r.isLt) → G.Adj wr (C[(nextX C X r).val]'(nextX C X r).isLt) → False := by
      intro wq wr hwq hwr hwqr hw2q hw2r hq1 hq2 hr1 hr2
      let rq : SegReplace V := { x1 := C[q.val]'q.isLt, a := segL C q, b := segR C X q, x2 := C[(nextX C X q).val]'(nextX C X q).isLt, w := wq }
      let rr : SegReplace V := { x1 := C[r.val]'r.isLt, a := segL C r, b := segR C X r, x2 := C[(nextX C X r).val]'(nextX C X r).isLt, w := wr }
      have hrqr : rq ≠ rr := fun e => hwqr (congrArg SegReplace.w e)
      exact hnoHam (general_t_insertion_rev_hamiltonian C hC [rq, rr] (by simp) w2 hw2
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hw2q; exact hw2r)
        (by simp; omega) (by simp; omega) (by simp [rq, rr, hwqr])
        (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl; exact hwq; exact hwr)
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨heq1, heq2 (mem_filter.mp hq).2, heq3, hq1.symm, hq2⟩
          · exact ⟨her1, her2 (mem_filter.mp hr).2, her3, hr1.symm, hr2⟩)
        (fun a ha b hb hne => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact (hne rfl).elim
          · exact hdqr
          · exact hdrq
          · exact (hne rfl).elim)
        (by simp [hrqr])
        (C[p.val]'p.isLt) (segL C p) hep1
        (fun x hx => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact ⟨hdpq.2.2.2.2.1, hdpq.2.2.2.2.2.1, hdpq.1, hdpq.2.1⟩
          · exact ⟨hdpr.2.2.2.2.1, hdpr.2.2.2.2.2.1, hdpr.1, hdpr.2.1⟩)
        hw2p.symm (by simp [List.isChain_cons_cons, rq, rr, h2]) (by simpa [rq] using h1))
    rcases hqrj with rfl | rfl
    · exact hrun w1 w hw1 hw hw1_ne hw12_ne.symm hw2_ne hw1_jL hw1_jR (hw_all _ hrX) (hw_all _ (arcLen_spec hXsub hX2 r).2.2.1)
    · exact hrun w w1 hw hw1 hw1_ne.symm hw2_ne hw12_ne.symm (hw_all _ hqX) (hw_all _ (arcLen_spec hXsub hX2 q).2.2.1) hw1_jL hw1_jR
  let R2'' := R2'.erase j
  have hR2''_c : R2''.card = K - 3 := by rw [card_erase_of_mem hj', hR2'_c]; omega
  let K_L := R2''.filter (fun k => C[k.val]'k.isLt ∈ U2)
  let K_R := R2''.filter (fun k => C[(nextX C X k).val]'(nextX C X k).isLt ∈ U2)
  have hK_cov : R2'' ⊆ K_L ∪ K_R := by
    intro k hk
    have hkj := (mem_erase.mp hk).1; have hk' := (mem_erase.mp hk).2
    have hk2 := (mem_erase.mp hk').1; have hk1 := (mem_erase.mp (mem_erase.mp hk').2).1
    have hkR2 := (mem_erase.mp (mem_erase.mp hk').2).2
    rcases hedge_any j hjR2 k hkR2 hkj.symm (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact hj_ne1 rfl; exact hj_ne2 rfl) with hjk | hkj_e
    · have hno := h2path_fwd i1 hi1R2 j hjR2 k hkR2 hj_ne1.symm hk1.symm hkj.symm (Or.inr rfl) hi1_to_j hjk
      exact mem_union_right _ (mem_filter.mpr ⟨hk, mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 k).2.2.1, by simp [G.mem_neighborFinset, hno]⟩⟩)
    · have hno := h2path_rev k hkR2 j hjR2 i2 hi2R2 hkj hk2 hj_ne2 (Or.inl rfl) hkj_e hj_to_i2
      exact mem_union_left _ (mem_filter.mpr ⟨hk, mem_sdiff.mpr ⟨hR2_X _ (hkR2), by simp [G.mem_neighborFinset, hno]⟩⟩)
  have hKL1 : K_L.card ≤ 1 := by
    have himg : K_L.image (fun k => C[k.val]'k.isLt) ⊆ U2.erase (C[i1.val]'i1.isLt) := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨fun e => (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp hk).1).2).2).1
        (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e)), (mem_filter.mp hk).2⟩
    have hc := card_le_card himg; rw [card_image_of_injOn (hL_inj _), card_erase_of_mem hi1_U2] at hc; omega
  have hKR1 : K_R.card ≤ 1 := by
    have hsubR2 : K_R ⊆ R2 := (filter_subset _ _).trans ((erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _)))
    have himg : K_R.image (fun k => C[(nextX C X k).val]'(nextX C X k).isLt) ⊆ U2.erase (C[(nextX C X i2).val]'(nextX C X i2).isLt) := fun x hx => by
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨fun e => (mem_erase.mp (mem_erase.mp (mem_filter.mp hk).1).2).1
        (nextX_injOn hXsub hX2 (hR2_mem (hsubR2 hk)) (hR2_mem hi2R2) (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e))),
        (mem_filter.mp hk).2⟩
    have hc := card_le_card himg; rw [card_image_of_injOn (hR_inj _ hsubR2), card_erase_of_mem hnx2_U2] at hc; omega
  have hK_eq5 : K = 5 := by have := (card_le_card hK_cov).trans (card_union_le _ _); omega
  have hKL_eq1 : K_L.card = 1 := by have := (card_le_card hK_cov).trans (card_union_le _ _); omega
  have hKR_eq1 : K_R.card = 1 := by have := (card_le_card hK_cov).trans (card_union_le _ _); omega
  have hU2_eq2 : U2.card = 2 := by
    obtain ⟨k1, hk1L⟩ := Finset.card_pos.mp (by omega : 0 < K_L.card)
    have hk1_ne1 : k1 ≠ i1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp (mem_filter.mp hk1L).1).2).2).1
    have hne_x : C[k1.val]'k1.isLt ≠ C[i1.val]'i1.isLt := fun e => hk1_ne1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e))
    have hsub : ({C[k1.val]'k1.isLt, C[i1.val]'i1.isLt} : Finset V) ⊆ U2 :=
      insert_subset (mem_filter.mp hk1L).2 (singleton_subset_iff.mpr hi1_U2)
    have := card_le_card hsub; rw [card_pair hne_x] at this; omega
  obtain ⟨k1, hk1_eq⟩ := card_eq_one.mp hKL_eq1
  obtain ⟨k2, hk2_eq⟩ := card_eq_one.mp hKR_eq1
  have hk1_mem : k1 ∈ K_L := hk1_eq.symm ▸ mem_singleton_self k1
  have hk2_mem : k2 ∈ K_R := hk2_eq.symm ▸ mem_singleton_self k2
  have hk12_ne : k1 ≠ k2 := by
    intro e; subst e
    have hcard := card_le_card hK_cov
    rw [hk1_eq, hk2_eq, union_idempotent, card_singleton] at hcard; omega
  have hk1'' := (mem_filter.mp hk1_mem).1; have hk2'' := (mem_filter.mp hk2_mem).1
  have hk1_j := (mem_erase.mp hk1'').1; have hk2_j := (mem_erase.mp hk2'').1
  have hk1_2 := (mem_erase.mp (mem_erase.mp hk1'').2).1; have hk2_2 := (mem_erase.mp (mem_erase.mp hk2'').2).1
  have hk1_1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk1'').2).2).1
  have hk2_1 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk2'').2).2).1
  have hk1R2 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk1'').2).2).2
  have hk2R2 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hk2'').2).2).2
  have hk1_notKR : k1 ∉ K_R := by rw [hk2_eq, mem_singleton]; exact hk12_ne
  have hk2_notKL : k2 ∉ K_L := by rw [hk1_eq, mem_singleton]; exact hk12_ne.symm
  have hw2_k1R : G.Adj w2 (C[(nextX C X k1).val]'(nextX C X k1).isLt) := by
    by_contra h; exact hk1_notKR (mem_filter.mpr ⟨hk1'', mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 k1).2.2.1, by simp [G.mem_neighborFinset, h]⟩⟩)
  have hw2_k2L : G.Adj w2 (C[k2.val]'k2.isLt) := by
    by_contra h; exact hk2_notKL (mem_filter.mpr ⟨hk2'', mem_sdiff.mpr ⟨hR2_X _ (hk2R2), by simp [G.mem_neighborFinset, h]⟩⟩)
  have hk1_to_j : G.Adj (segL C k1) (segR C X j) :=
    (hedge_any j hjR2 k1 hk1R2 hk1_j.symm (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact hj_ne1 rfl; exact hj_ne2 rfl)).resolve_left fun h =>
      h2path_fwd i1 hi1R2 j hjR2 k1 hk1R2 hj_ne1.symm hk1_1.symm hk1_j.symm (Or.inr rfl) hi1_to_j h hw2_k1R
  have hj_to_k2 : G.Adj (segL C j) (segR C X k2) :=
    (hedge_any j hjR2 k2 hk2R2 hk2_j.symm (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact hj_ne1 rfl; exact hj_ne2 rfl)).resolve_right fun h =>
      h2path_rev k2 hk2R2 j hjR2 i2 hi2R2 hk2_j hk2_2 hj_ne2 (Or.inl rfl) h hj_to_i2 hw2_k2L
  have hnx_step : ∀ a ∈ R2, ((nextX C X a).val + C.length - a.val) % C.length = 3 := by
    intro a ha
    have h3 := harc3 a ha
    dsimp only [nextX]; rw [h3]
    have hlt : 3 < C.length := by omega
    by_cases hsum : a.val + 3 < C.length
    · rw [Nat.mod_eq_of_lt hsum, show a.val + 3 + C.length - a.val = 3 + C.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    · rw [show a.val + 3 = (a.val + 3 - C.length) + C.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : a.val + 3 - C.length < C.length),
        show a.val + 3 - C.length + C.length - a.val = 3 by omega, Nat.mod_eq_of_lt hlt]
  have hcdist_nextX : ∀ j0 a : Fin C.length, j0 ∈ R2 → a ∈ R2 → j0 ≠ a → j0 ≠ nextX C X a →
      ((nextX C X a).val + C.length - j0.val) % C.length = (a.val + C.length - j0.val) % C.length + 3 := by
    intro j0 a hj0 ha hja hjnx
    set d := (a.val + C.length - j0.val) % C.length
    have hd_add : (j0.val + d) % C.length = a.val := cycSub_add j0.isLt a.isLt
    have h3 := harc3 a ha
    have hd_ub : d + 3 < C.length := by
      by_contra! hge
      have hspec := arcLen_spec hXsub hX2 a
      have hpos : 1 ≤ C.length - d := by have := Nat.mod_lt (a.val + C.length - j0.val) hc0; omega
      have hmod : (a.val + (C.length - d)) % C.length = j0.val := by
        rw [← hd_add, Nat.mod_add_mod, show j0.val + d + (C.length - d) = j0.val + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt j0.isLt]
      by_cases heq3 : C.length - d = 3
      · exact hjnx (Fin.ext (by dsimp only [nextX]; rw [h3, ← heq3, hmod]))
      · exact hspec.2.2.2 (C.length - d) hpos (by omega)
          (by simpa [hmod] using hR2_X _ (hj0))
    have hnx_val : (nextX C X a).val = (j0.val + (d + 3)) % C.length := by
      dsimp only [nextX]; rw [h3, ← hd_add, Nat.mod_add_mod, Nat.add_assoc]
    have hsub := cycSub_add j0.isLt (nextX C X a).isLt
    have h1 : ((nextX C X a).val + C.length - j0.val) % C.length < C.length := Nat.mod_lt _ hc0
    have h2 : (j0.val + (d + 3)) % C.length = (j0.val + ((nextX C X a).val + C.length - j0.val) % C.length) % C.length := by
      rw [← hnx_val, hsub]
    set r := ((nextX C X a).val + C.length - j0.val) % C.length
    have hr_lt : r < C.length := h1
    have hdiff_eq : r = d + 3 := by
      by_cases hle1 : j0.val + (d + 3) < C.length <;> by_cases hle2 : j0.val + r < C.length
      · rw [Nat.mod_eq_of_lt hle1, Nat.mod_eq_of_lt hle2] at h2; omega
      · rw [Nat.mod_eq_of_lt hle1, show j0.val + r = (j0.val + r - C.length) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [show j0.val + (d + 3) = (j0.val + (d + 3) - C.length) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hle2] at h2; omega
      · rw [show j0.val + (d + 3) = (j0.val + (d + 3) - C.length) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
          show j0.val + r = (j0.val + r - C.length) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
    exact hdiff_eq
  have hdi2_lt_di1 : (i2.val + C.length - j.val) % C.length < (i1.val + C.length - j.val) % C.length := by
    by_contra! hge
    have hne : (i1.val + C.length - j.val) % C.length ≠ (i2.val + C.length - j.val) % C.length := by
      intro e
      have h1 := cycSub_add j.isLt i1.isLt; have h2 := cycSub_add j.isLt i2.isLt
      rw [e] at h1; exact h12_ne (Fin.ext (h1.symm.trans h2))
    exact hclk j hjR2 i1 hi1R2 i2 hi2R2 hj_ne1 hj_ne2 h12_ne (lt_of_le_of_ne hge hne) hi1_to_j hj_to_i2
  by_cases hnx_i2 : nextX C X i2 = i1
  · -- Case 2: `nextX i2 = i1` => `C[k1] = C[nextX k2]`, so `nextX k2 = k1`!
    have hU2_eq : U2 = {C[i1.val]'i1.isLt, C[k1.val]'k1.isLt} := by
      have hne_x : C[i1.val]'i1.isLt ≠ C[k1.val]'k1.isLt := fun e => hk1_1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e.symm))
      exact (Finset.eq_of_subset_of_card_le (insert_subset hi1_U2 (singleton_subset_iff.mpr (mem_filter.mp hk1_mem).2))
        (by rw [card_pair hne_x, hU2_eq2])).symm
    have hnx_k2_eq : nextX C X k2 = k1 := by
      have hmem := (mem_filter.mp hk2_mem).2
      rw [hU2_eq, mem_insert, mem_singleton] at hmem
      rcases hmem with h_i1 | h_k1
      · have : nextX C X k2 = nextX C X i2 := by
          rw [hnx_i2]; exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h_i1)
        exact (hk2_2 (nextX_injOn hXsub hX2 (hR2_mem hk2R2) (hR2_mem hi2R2) this)).elim
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h_k1)
    by_cases hlt_i1_k2 : (i1.val + C.length - j.val) % C.length < (k2.val + C.length - j.val) % C.length
    · exact hclk j hjR2 i1 hi1R2 k2 hk2R2 hj_ne1 hk2_j.symm hk2_1.symm hlt_i1_k2 hi1_to_j hj_to_k2
    · have hne_ik : (i1.val + C.length - j.val) % C.length ≠ (k2.val + C.length - j.val) % C.length := by
        intro e; have h1 := cycSub_add j.isLt i1.isLt; have h2 := cycSub_add j.isLt k2.isLt
        rw [e] at h1; exact hk2_1 (Fin.ext (h2.symm.trans h1))
      have hdk2_lt_di1 : (k2.val + C.length - j.val) % C.length < (i1.val + C.length - j.val) % C.length := by omega
      rcases hedge_any k2 hk2R2 k1 hk1R2 hk12_ne.symm (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact hk2_1 rfl; exact hk2_2 rfl) with hk2_to_k1 | hk1_to_k2
      · exact h2path_fwd j hjR2 k2 hk2R2 k1 hk1R2 hk2_j.symm hk1_j.symm hk12_ne.symm (Or.inl rfl) hj_to_k2 hk2_to_k1 hw2_k1R
      · -- `k1 -> k2`. Check edge between `k2` and `i2`:
        rcases hedge_any k2 hk2R2 i2 hi2R2 hk2_2 (by rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact hk2_1 rfl; exact hk2_2 rfl) with hk2_to_i2 | hi2_to_k2
        · -- `k1 -> k2 -> i2`: since `nextX k2 = k1`, `dist(k2, k1) = 3` is minimal, so `dist(k2, k1) < dist(k2, i2)`!
          have h3 : (k1.val + C.length - k2.val) % C.length = 3 := hnx_k2_eq ▸ hnx_step k2 hk2R2
          have hge3 : 3 ≤ (i2.val + C.length - k2.val) % C.length := hcdist_ge3 k2 hk2R2 i2 hi2R2 hk2_2
          have hne3 : (k1.val + C.length - k2.val) % C.length ≠ (i2.val + C.length - k2.val) % C.length := by
            intro e; have h1 := cycSub_add k2.isLt k1.isLt; have h2 := cycSub_add k2.isLt i2.isLt
            rw [e] at h1; exact hk1_2 (Fin.ext (h1.symm.trans h2))
          exact hclk k2 hk2R2 k1 hk1R2 i2 hi2R2 hk12_ne.symm hk2_2 hk1_2 (by omega) hk1_to_k2 hk2_to_i2
        · -- `j -> i2 -> k2`: check `dist(i2, j) < dist(i2, k2)`!
          have hdi1_eq : (i1.val + C.length - j.val) % C.length = (i2.val + C.length - j.val) % C.length + 3 := by
            rw [← hnx_i2]; exact hcdist_nextX j i2 hjR2 hi2R2 hj_ne2 (hnx_i2.symm ▸ hj_ne1)
          have hdk2_lt_di2 : (k2.val + C.length - j.val) % C.length < (i2.val + C.length - j.val) % C.length := by
            have hne : (k2.val + C.length - j.val) % C.length ≠ (i2.val + C.length - j.val) % C.length := by
              intro e; have h1 := cycSub_add j.isLt k2.isLt; have h2 := cycSub_add j.isLt i2.isLt
              rw [e] at h1; exact hk2_2 (Fin.ext (h1.symm.trans h2))
            have hspec := arcLen_spec hXsub hX2 i2; have h3 := harc3 i2 hi2R2
            by_contra! hge
            have hgt : (i2.val + C.length - j.val) % C.length < (k2.val + C.length - j.val) % C.length := lt_of_le_of_ne hge hne.symm
            set di := (i2.val + C.length - j.val) % C.length
            set dk := (k2.val + C.length - j.val) % C.length
            have hdi_add := cycSub_add j.isLt i2.isLt; have hdk_add := cycSub_add j.isLt k2.isLt
            have hmod : (i2.val + (dk - di)) % C.length = k2.val := by
              rw [← hdi_add, Nat.mod_add_mod, show j.val + di + (dk - di) = j.val + dk by omega, hdk_add]
            exact hspec.2.2.2 (dk - di) (by omega) (by omega) (by simpa [hmod] using hR2_X _ (hk2R2))
          have hdi2j_lt : (j.val + C.length - i2.val) % C.length < (k2.val + C.length - i2.val) % C.length := by
            set di := (i2.val + C.length - j.val) % C.length
            set dk := (k2.val + C.length - j.val) % C.length
            have hdi_lt : di < C.length := Nat.mod_lt _ hc0
            have hdk_pos : 1 ≤ dk := by have := hcdist_ge3 j hjR2 k2 hk2R2 hk2_j.symm; omega
            have h1 : (j.val + C.length - i2.val) % C.length = C.length - di := by
              have hadd := cycSub_add j.isLt i2.isLt
              have hsub := cycSub_add i2.isLt j.isLt
              have hm : (i2.val + (C.length - di)) % C.length = (i2.val + (j.val + C.length - i2.val) % C.length) % C.length := by
                rw [hsub, ← hadd, Nat.mod_add_mod, show j.val + di + (C.length - di) = j.val + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
              set r := (j.val + C.length - i2.val) % C.length
              have hr_lt : r < C.length := Nat.mod_lt _ hc0
              by_cases ha : i2.val + (C.length - di) < C.length <;> by_cases hb : i2.val + r < C.length
              · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm; omega
              · rw [Nat.mod_eq_of_lt ha, show i2.val + r = (i2.val + r - C.length) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
              · rw [show i2.val + (C.length - di) = (i2.val + (C.length - di) - C.length) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hm; omega
              · rw [show i2.val + (C.length - di) = (i2.val + (C.length - di) - C.length) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                  show i2.val + r = (i2.val + r - C.length) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
            have h2 : (k2.val + C.length - i2.val) % C.length = C.length - di + dk := by
              have hadd := cycSub_add j.isLt i2.isLt; have haddk := cycSub_add j.isLt k2.isLt
              have hsub := cycSub_add i2.isLt k2.isLt
              have hm : (i2.val + (C.length - di + dk)) % C.length = (i2.val + (k2.val + C.length - i2.val) % C.length) % C.length := by
                rw [hsub, ← hadd, Nat.mod_add_mod, show j.val + di + (C.length - di + dk) = (j.val + dk) + C.length by omega,
                  Nat.add_mod_right, haddk]
              set r := (k2.val + C.length - i2.val) % C.length
              have hr_lt : r < C.length := Nat.mod_lt _ hc0
              by_cases ha : i2.val + (C.length - di + dk) < C.length <;> by_cases hb : i2.val + r < C.length
              · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm; omega
              · rw [Nat.mod_eq_of_lt ha, show i2.val + r = (i2.val + r - C.length) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
              · rw [show i2.val + (C.length - di + dk) = (i2.val + (C.length - di + dk) - C.length) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hb] at hm; omega
              · rw [show i2.val + (C.length - di + dk) = (i2.val + (C.length - di + dk) - C.length) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                  show i2.val + r = (i2.val + r - C.length) + C.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hm; omega
            omega
          exact hclk i2 hi2R2 j hjR2 k2 hk2R2 hj_ne2.symm hk2_2.symm hk2_j.symm hdi2j_lt hj_to_i2 hi2_to_k2
  · -- Case 1: `nextX i2 ≠ i1` => `U2 = {C[i1], C[nextX i2]}`, so `k1 = nextX i2` and `nextX k2 = i1`!
    have hne_x : C[i1.val]'i1.isLt ≠ C[(nextX C X i2).val]'(nextX C X i2).isLt :=
      fun e => hnx_i2 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e.symm))
    have hU2_eq : U2 = {C[i1.val]'i1.isLt, C[(nextX C X i2).val]'(nextX C X i2).isLt} :=
      (Finset.eq_of_subset_of_card_le (insert_subset hi1_U2 (singleton_subset_iff.mpr hnx2_U2))
        (by rw [card_pair hne_x, hU2_eq2])).symm
    have hk1_eq_nx2 : k1 = nextX C X i2 := by
      have hmem := (mem_filter.mp hk1_mem).2; rw [hU2_eq, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact (hk1_1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h1))).elim
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h2)
    have hnx_k2_eq_i1 : nextX C X k2 = i1 := by
      have hmem := (mem_filter.mp hk2_mem).2; rw [hU2_eq, mem_insert, mem_singleton] at hmem
      rcases hmem with h1 | h2
      · exact Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h1)
      · exact (hk2_2 (nextX_injOn hXsub hX2 (hR2_mem hk2R2) (hR2_mem hi2R2)
          (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h2)))).elim
    have hd1 : (k1.val + C.length - j.val) % C.length = (i2.val + C.length - j.val) % C.length + 3 := by
      rw [hk1_eq_nx2]; exact hcdist_nextX j i2 hjR2 hi2R2 hj_ne2 (hk1_eq_nx2 ▸ hk1_j.symm)
    have hd2 : (i1.val + C.length - j.val) % C.length = (k2.val + C.length - j.val) % C.length + 3 := by
      rw [← hnx_k2_eq_i1]; exact hcdist_nextX j k2 hjR2 hk2R2 hk2_j.symm (hnx_k2_eq_i1.symm ▸ hj_ne1)
    have hdk1_lt_dk2 : (k1.val + C.length - j.val) % C.length < (k2.val + C.length - j.val) % C.length := by
      have hne : (k1.val + C.length - j.val) % C.length ≠ (k2.val + C.length - j.val) % C.length := by
        intro e; have h1 := cycSub_add j.isLt k1.isLt; have h2 := cycSub_add j.isLt k2.isLt
        rw [e] at h1; exact hk12_ne (Fin.ext (h1.symm.trans h2))
      have hspec := arcLen_spec hXsub hX2 i2; have h3 := harc3 i2 hi2R2
      have hge3 : (i2.val + C.length - j.val) % C.length + 3 ≤ (i1.val + C.length - j.val) % C.length := by
        by_contra! hlt
        set d2 := (i2.val + C.length - j.val) % C.length; set d1 := (i1.val + C.length - j.val) % C.length
        have hadd2 := cycSub_add j.isLt i2.isLt; have hadd1 := cycSub_add j.isLt i1.isLt
        have hmod : (i2.val + (d1 - d2)) % C.length = i1.val := by
          rw [← hadd2, Nat.mod_add_mod, show j.val + d2 + (d1 - d2) = j.val + d1 by omega, hadd1]
        exact hspec.2.2.2 (d1 - d2) (by omega) (by omega) (by simpa [hmod] using hR2_X _ (hi1R2))
      have hge6 : (i2.val + C.length - j.val) % C.length + 6 ≤ (i1.val + C.length - j.val) % C.length := by
        have hne_eq : (i2.val + C.length - j.val) % C.length + 3 ≠ (i1.val + C.length - j.val) % C.length := by
          intro e
          have : (k1.val + C.length - j.val) % C.length = (i1.val + C.length - j.val) % C.length := by omega
          have h1 := cycSub_add j.isLt k1.isLt; have h2 := cycSub_add j.isLt i1.isLt
          rw [this] at h1; exact hk1_1 (Fin.ext (h1.symm.trans h2))
        have hgt3 : (k1.val + C.length - j.val) % C.length < (i1.val + C.length - j.val) % C.length := by omega
        have hspec1 := arcLen_spec hXsub hX2 k1; have h3' := harc3 k1 hk1R2
        by_contra! hlt6
        set dk1 := (k1.val + C.length - j.val) % C.length; set d1 := (i1.val + C.length - j.val) % C.length
        have haddk1 := cycSub_add j.isLt k1.isLt; have hadd1 := cycSub_add j.isLt i1.isLt
        have hmod : (k1.val + (d1 - dk1)) % C.length = i1.val := by
          rw [← haddk1, Nat.mod_add_mod, show j.val + dk1 + (d1 - dk1) = j.val + d1 by omega, hadd1]
        exact hspec1.2.2.2 (d1 - dk1) (by omega) (by omega) (by simpa [hmod] using hR2_X _ (hi1R2))
      omega
    exact hclk j hjR2 k1 hk1R2 k2 hk2R2 hk1_j.symm hk2_j.symm hk12_ne hdk1_lt_dk2 hk1_to_j hj_to_k2

/-- Kills the unique `c = 3, t = 3, d = 0, K ∈ {5, 6}, r = r2 = K` boundary case. -/
private lemma c3_t3_r2_eq_K_kill [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w w1 w2 : V) (hw : w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ w) (hw2_ne : w2 ≠ w) (hw12_ne : w1 ≠ w2)
    (hcard_t3 : C.length + 3 = Fintype.card V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hK5 : 5 ≤ vertexConnectivity G) (hX_eq_K : X.card = vertexConnectivity G)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))))
    (hr_eq_K : (segIXS C X).card = vertexConnectivity G)
    (hr2_eq_K : (segR2 C X).card = vertexConnectivity G)
    (hClen_eq : C.length = 3 * vertexConnectivity G)
    (hw1_deg : vertexConnectivity G ≤ (G.neighborFinset w1 ∩ X).card + (G.neighborFinset w1 ∩ (C.toFinset \ (X ∪ Y))).card)
    (hw2_deg : vertexConnectivity G ≤ (G.neighborFinset w2 ∩ X).card + (G.neighborFinset w2 ∩ (C.toFinset \ (X ∪ Y))).card)
    (hS_R2_le6 : ∑ i ∈ segR2 C X, ∑ j ∈ (segR2 C X).erase i,
      (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) ≤ 6)
    (hH1_c2 : ((segR2 C X).filter (fun i => G.Adj w1 (segL C i) ∨ G.Adj w1 (segR C X i))).card = 2)
    (hH2_c2 : ((segR2 C X).filter (fun i => G.Adj w2 (segL C i) ∨ G.Adj w2 (segR C X i))).card = 2)
    (hov_eq2 : (((segR2 C X).filter (fun i => G.Adj w1 (segL C i) ∨ G.Adj w1 (segR C X i))) ∩
      ((segR2 C X).filter (fun i => G.Adj w2 (segL C i) ∨ G.Adj w2 (segR C X i)))).card = 2)
    (hH1_zero : ∀ i1 ∈ (segR2 C X).filter (fun i => G.Adj w1 (segL C i) ∨ G.Adj w1 (segR C X i)),
      ∀ i2 ∈ (segR2 C X).filter (fun i => G.Adj w1 (segL C i) ∨ G.Adj w1 (segR C X i)), i1 ≠ i2 →
      (G.neighborFinset (segL C i1) ∩ openArc C X i2).card + (G.neighborFinset (segR C X i1) ∩ openArc C X i2).card = 0) :
    False := by
  let K := vertexConnectivity G
  have hc0 : 0 < C.length := by omega
  have hX2 : 2 ≤ X.card := by omega
  let IX := segIX C X
  let IX_S := segIXS C X
  let R2 := segR2 C X
  let H1 := R2.filter (fun i => G.Adj w1 (segL C i) ∨ G.Adj w1 (segR C X i))
  let H2 := R2.filter (fun i => G.Adj w2 (segL C i) ∨ G.Adj w2 (segR C X i))
  change IX_S.card = K at hr_eq_K
  change R2.card = K at hr2_eq_K
  change H1.card = 2 at hH1_c2
  change H2.card = 2 at hH2_c2
  change (H1 ∩ H2).card = 2 at hov_eq2
  obtain ⟨hIX_c, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX.card = X.card at hIX_c
  change C.toFinset \ (X ∪ Y) = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, _ at hends
  have hR2_eq_IXS : R2 = IX_S := Finset.eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have hR2_mem : ∀ {i : Fin C.length}, i ∈ R2 →
      i ∈ (univ : Finset (Fin C.length)).filter (fun t => C[t.val]'t.isLt ∈ X) :=
    fun hi => (mem_filter.mp (mem_filter.mp hi).1).1
  have hR2_X : ∀ (i : Fin C.length), i ∈ R2 → C[i.val]'i.isLt ∈ X :=
    fun _ hi => (mem_filter.mp (hR2_mem hi)).2
  have hw_all : ∀ x ∈ X, G.Adj w x := by
    have heq : G.neighborFinset w = X := Finset.eq_of_subset_of_card_le (hNsub w (mem_insert_self w Y))
      (hX_eq_K.symm ▸ connectivity_le_neighbor_card w)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hH1_eq_H2 : H1 = H2 := by
    have h1 : H1 ∩ H2 = H1 := Finset.eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : H1 ∩ H2 = H2 := Finset.eq_of_subset_of_card_le inter_subset_right (by omega)
    exact h1.symm.trans h2
  have hprev_eq : ∀ i ∈ IX_S, segR C X i = C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt hc0) := by
    intro i hi; have h2a := two_le_arcLen hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [segR, nextX]; congr 1
    have hp := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length) (by omega) (Nat.mod_lt _ hc0)
    unfold cycNext at hp
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, show segLen C X i + 1 = arcLen C X i by unfold segLen; omega]
    rw [hmod] at hp; exact hp.symm
  obtain ⟨ia, ib, hab_ne, hH1_ab⟩ := card_eq_two.mp hH1_c2
  have hiaH1 : ia ∈ H1 := hH1_ab.symm ▸ by simp
  have hibH1 : ib ∈ H1 := hH1_ab.symm ▸ by simp
  have hw1_not2L : ¬ (G.Adj w1 (segL C ia) ∧ G.Adj w1 (segL C ib)) :=
    (hW2' w1 hw1 hw1_ne).1 ia ib hab_ne
      (hR2_X _ (mem_filter.mp hiaH1).1) (hR2_X _ (mem_filter.mp hibH1).1)
  have hw1_not2R : ¬ (G.Adj w1 (segR C X ia) ∧ G.Adj w1 (segR C X ib)) := by
    have haS := (mem_filter.mp (mem_filter.mp hiaH1).1).1; have hbS := (mem_filter.mp (mem_filter.mp hibH1).1).1
    rw [hprev_eq ia haS, hprev_eq ib hbS]
    exact (hW2' w1 hw1 hw1_ne).2 (nextX C X ia) (nextX C X ib)
      (fun e => hab_ne (nextX_injOn hXsub hX2 (mem_filter.mp haS).1 (mem_filter.mp hbS).1 e))
      (arcLen_spec hXsub hX2 ia).2.2.1 (arcLen_spec hXsub hX2 ib).2.2.1
  have hex_i12 : ∃ i1 i2 : Fin C.length, i1 ≠ i2 ∧ H1 = {i1, i2} ∧ G.Adj w1 (segL C i1) ∧ G.Adj w1 (segR C X i2) := by
    rcases (mem_filter.mp hiaH1).2 with haL | haR <;> rcases (mem_filter.mp hibH1).2 with hbL | hbR
    · exact (hw1_not2L ⟨haL, hbL⟩).elim
    · exact ⟨ia, ib, hab_ne, hH1_ab, haL, hbR⟩
    · exact ⟨ib, ia, hab_ne.symm, by rw [hH1_ab]; ext z; simp [or_comm], hbL, haR⟩
    · exact (hw1_not2R ⟨haR, hbR⟩).elim
  obtain ⟨i1, i2, h12_ne, hH1_eq, hw1_a1, hw1_b2⟩ := hex_i12
  have hi1H1 : i1 ∈ H1 := hH1_eq.symm ▸ by simp
  have hi2H1 : i2 ∈ H1 := hH1_eq.symm ▸ by simp
  have hi1R2 : i1 ∈ R2 := (mem_filter.mp hi1H1).1
  have hi2R2 : i2 ∈ R2 := (mem_filter.mp hi2H1).1
  let U1 := X \ (G.neighborFinset w1 ∩ X)
  let U2 := X \ (G.neighborFinset w2 ∩ X)
  have hS_eq_R2 : ∀ wu : V, wu ∉ C → wu ≠ w → (G.neighborFinset wu ∩ (C.toFinset \ (X ∪ Y))).card ≤ 2 := by
    intro wu hwu hwu_ne
    have hsharp := eWS_sharp_per_w' htri C hC w wu hwu hwu_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
    have hR30 : (segR3 C X).card = 0 := by
      change (IX_S.filter (fun t => segLen C X t = 3)).card = 0
      rw [← hR2_eq_IXS]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t ht h3 => by have := (mem_filter.mp ht).2; omega)
    have hR40 : (segR4 C X).card = 0 := by
      change (IX_S.filter (fun t => 4 ≤ segLen C X t)).card = 0
      rw [← hR2_eq_IXS]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun t ht h4 => by have := (mem_filter.mp ht).2; omega)
    have hcap := hsharp.2.2.2.2.2.2.1 hR40 (by have := card_le_card (filter_subset (fun j => G.Adj wu (segMid C j)) (segR3 C X)); omega)
    have hH2 := hsharp.2.1
    clear * - hcap hH2 hR30; omega
  have hU1_le2 : U1.card ≤ 2 := by
    rw [card_sdiff_of_subset inter_subset_right]; have h1 := hS_eq_R2 w1 hw1 hw1_ne; clear * - h1 hw1_deg hX_eq_K; omega
  have hU2_le2 : U2.card ≤ 2 := by
    rw [card_sdiff_of_subset inter_subset_right]; have h2 := hS_eq_R2 w2 hw2 hw2_ne; clear * - h2 hw2_deg hX_eq_K; omega
  have hedge_any : ∀ p ∈ R2, ∀ q ∈ R2, p ≠ q → ¬ ((p = i1 ∧ q = i2) ∨ (p = i2 ∧ q = i1)) →
      G.Adj (segL C p) (segR C X q) ∨ G.Adj (segL C q) (segR C X p) := by
    intro p hp q hq hpq hnot12
    by_contra hnone; push Not at hnone
    have hpS := (mem_filter.mp hp).1; have hqS := (mem_filter.mp hq).1
    have hLL : ¬ G.Adj (segL C p) (segL C q) := hW2a p q hpq (hR2_X _ hp) (hR2_X _ hq)
    have hRR : ¬ G.Adj (segR C X p) (segR C X q) := by
      rw [hprev_eq p hpS, hprev_eq q hqS]
      exact hW2b (nextX C X p) (nextX C X q) (fun e => hpq (nextX_injOn hXsub hX2 (hR2_mem hp) (hR2_mem hq) e))
        (arcLen_spec hXsub hX2 p).2.2.1 (arcLen_spec hXsub hX2 q).2.2.1
    have hzero : ∀ a b : Fin C.length, a ∈ R2 → b ∈ R2 → a ≠ b →
        ¬ G.Adj (segL C a) (segL C b) → ¬ G.Adj (segR C X a) (segR C X b) →
        ¬ G.Adj (segL C a) (segR C X b) → ¬ G.Adj (segR C X a) (segL C b) →
        (G.neighborFinset (segL C a) ∩ openArc C X b).card + (G.neighborFinset (segR C X a) ∩ openArc C X b).card = 0 := by
      intro a b _ hb _ h1 h2 h3 h4
      have ho := (openArc_R2_eq C hC X hXsub hX2 b (mem_filter.mp hb).2).1
      have hA : G.neighborFinset (segL C a) ∩ openArc C X b = ∅ := by
        rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl | rfl⟩; exact h1 h; exact h3 h
      have hB : G.neighborFinset (segR C X a) ∩ openArc C X b = ∅ := by
        rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
        rintro ⟨h, rfl | rfl⟩; exact h4 h; exact h2 h
      rw [hA, hB]; simp
    have hpq0 := hzero p q hp hq hpq hLL hRR hnone.1 (fun h => hnone.2 h.symm)
    have hqp0 := hzero q p hq hp hpq.symm (fun h => hLL h.symm) (fun h => hRR h.symm) hnone.2 (fun h => hnone.1 h.symm)
    have h8 := r2_four_zero_pairs_ge8 R2
      (fun a b => (G.neighborFinset (segL C a) ∩ openArc C X b).card + (G.neighborFinset (segR C X a) ∩ openArc C X b).card)
      i1 i2 p q hi1R2 hi2R2 hp hq h12_ne hpq hnot12
      (hH1_zero i1 hi1H1 i2 hi2H1 h12_ne) (hH1_zero i2 hi2H1 i1 hi1H1 h12_ne.symm) hpq0 hqp0
    change ∑ i ∈ R2, ∑ j ∈ R2.erase i, _ ≤ 6 at hS_R2_le6
    clear * - h8 hS_R2_le6; omega
  have hforbid_L : ∀ (wa wb : V), wa ∉ C → wb ∉ C → wa ≠ w → wb ≠ w → wa ≠ wb →
      ∀ i ∈ R2, ∀ j ∈ R2, i ≠ j → G.Adj wa (segL C i) → G.Adj wb (C[j.val]'j.isLt) →
      ¬ G.Adj (segR C X i) (segL C j) := by
    intro wa wb hwa hwb hwa_ne hwb_ne hwab i hi j hj hij hwa_ai hwb_cj hba
    have hiX : C[i.val]'i.isLt ∈ X := hR2_X _ (hi)
    have hjX : C[j.val]'j.isLt ∈ X := hR2_X _ (hj)
    obtain ⟨he1, he3, he2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i hiX
    obtain ⟨hej1, _, _⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b j hjX
    have hd := seg_disjoint_of_ne C hC X hXsub hX2 j i hjX hiX (by rw [(mem_filter.mp hj).2]) (by rw [(mem_filter.mp hi).2]) hij.symm
    let ri : SegReplace V := { x1 := C[i.val]'i.isLt, a := segL C i, b := segR C X i, x2 := C[(nextX C X i).val]'(nextX C X i).isLt, w := w }
    exact hnoHam (t3_w1_hit_forbids_w2_neighbor_ends C hC ri wa wb hcard_t3 (by omega) hw hwa hwb
      hwa_ne hwb_ne hwab he1 (he2 (mem_filter.mp hi).2) he3 (hw_all _ hiX).symm (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1)
      (C[j.val]'j.isLt) (segL C j) hej1 hd.2.2.2.2.1 hd.2.2.2.2.2.1 hd.1 hd.2.1
      (Or.inl ⟨hwa_ai, Or.inl ⟨hwb_cj, Or.inr hba⟩⟩))
  have hforbid_R : ∀ (wa wb : V), wa ∉ C → wb ∉ C → wa ≠ w → wb ≠ w → wa ≠ wb →
      ∀ i ∈ R2, ∀ j ∈ R2, i ≠ j → G.Adj wa (segR C X i) → G.Adj wb (C[(nextX C X j).val]'(nextX C X j).isLt) →
      ¬ G.Adj (segL C i) (segR C X j) := by
    intro wa wb hwa hwb hwa_ne hwb_ne hwab i hi j hj hij hwa_bi hwb_nxj hab
    have hiX : C[i.val]'i.isLt ∈ X := hR2_X _ (hi)
    have hjX : C[j.val]'j.isLt ∈ X := hR2_X _ (hj)
    obtain ⟨he1, he3, he2⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i hiX
    obtain ⟨_, hej3, _⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b j hjX
    have hd := seg_disjoint_of_ne C hC X hXsub hX2 j i hjX hiX (by rw [(mem_filter.mp hj).2]) (by rw [(mem_filter.mp hi).2]) hij.symm
    let ri : SegReplace V := { x1 := C[i.val]'i.isLt, a := segL C i, b := segR C X i, x2 := C[(nextX C X i).val]'(nextX C X i).isLt, w := w }
    exact hnoHam (t3_w1_hit_forbids_w2_neighbor_ends C hC ri wa wb hcard_t3 (by omega) hw hwa hwb
      hwa_ne hwb_ne hwab he1 (he2 (mem_filter.mp hi).2) he3 (hw_all _ hiX).symm (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1)
      (segR C X j) (C[(nextX C X j).val]'(nextX C X j).isLt) hej3 hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2.2.2.1 hd.2.2.2.2.2.2.2
      (Or.inr ⟨hwa_bi, Or.inr ⟨hwb_nxj, Or.inr hab⟩⟩))
  have hL_inj : ∀ T : Finset (Fin C.length), Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (T : Set (Fin C.length)) :=
    fun _ a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hR_inj : ∀ T : Finset (Fin C.length), T ⊆ R2 →
      Set.InjOn (fun i : Fin C.length => C[(nextX C X i).val]'(nextX C X i).isLt) (T : Set (Fin C.length)) :=
    fun T hT a ha b hb h => nextX_injOn hXsub hX2 (hR2_mem (hT ha)) (hR2_mem (hT hb))
      (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hi1H2 : i1 ∈ H2 := hH1_eq_H2 ▸ hi1H1
  have hi2H2 : i2 ∈ H2 := hH1_eq_H2 ▸ hi2H1
  have hw2_not2L : ¬ (G.Adj w2 (segL C i1) ∧ G.Adj w2 (segL C i2)) :=
    (hW2' w2 hw2 hw2_ne).1 i1 i2 h12_ne (hR2_X _ hi1R2) (hR2_X _ hi2R2)
  have hw2_not2R : ¬ (G.Adj w2 (segR C X i1) ∧ G.Adj w2 (segR C X i2)) := by
    rw [hprev_eq i1 (mem_filter.mp hi1R2).1, hprev_eq i2 (mem_filter.mp hi2R2).1]
    exact (hW2' w2 hw2 hw2_ne).2 (nextX C X i1) (nextX C X i2)
      (fun e => h12_ne (nextX_injOn hXsub hX2 (hR2_mem hi1R2) (hR2_mem hi2R2) e))
      (arcLen_spec hXsub hX2 i1).2.2.1 (arcLen_spec hXsub hX2 i2).2.2.1
  have hsubcases : (G.Adj w2 (segR C X i1) ∧ G.Adj w2 (segL C i2)) ∨ (G.Adj w2 (segL C i1) ∧ G.Adj w2 (segR C X i2)) := by
    rcases (mem_filter.mp hi1H2).2 with h1L | h1R <;> rcases (mem_filter.mp hi2H2).2 with h2L | h2R
    · exact (hw2_not2L ⟨h1L, h2L⟩).elim
    · exact Or.inr ⟨h1L, h2R⟩
    · exact Or.inl ⟨h1R, h2L⟩
    · exact (hw2_not2R ⟨h1R, h2R⟩).elim
  have htri_missL : ∀ (wu : V), ∀ i ∈ R2, G.Adj wu (segL C i) → C[i.val]'i.isLt ∈ X \ (G.neighborFinset wu ∩ X) := by
    intro wu i hi hwu
    have hiX : C[i.val]'i.isLt ∈ X := hR2_X _ (hi)
    have hca := (hends i (mem_filter.mp hi).1).2.2.2.1
    refine mem_sdiff.mpr ⟨hiX, fun h => htri {wu, C[i.val]'i.isLt, segL C i} ?_⟩
    have ha := (G.mem_neighborFinset wu _).mp (mem_inter.mp h).1
    simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, ha, hca, hwu,
      ha.symm, hca.symm, hwu.symm, ha.ne, hca.ne, hwu.ne, ha.ne.symm, hca.ne.symm, hwu.ne.symm]
  have htri_missR : ∀ (wu : V), ∀ i ∈ R2, G.Adj wu (segR C X i) →
      C[(nextX C X i).val]'(nextX C X i).isLt ∈ X \ (G.neighborFinset wu ∩ X) := by
    intro wu i hi hwu
    have hnxX : C[(nextX C X i).val]'(nextX C X i).isLt ∈ X := (arcLen_spec hXsub hX2 i).2.2.1
    have hcb := (hends i (mem_filter.mp hi).1).2.2.2.2
    refine mem_sdiff.mpr ⟨hnxX, fun h => htri {wu, C[(nextX C X i).val]'(nextX C X i).isLt, segR C X i} ?_⟩
    have ha := (G.mem_neighborFinset wu _).mp (mem_inter.mp h).1
    simp [SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff, Set.Pairwise, ha, hcb, hwu,
      ha.symm, hcb.symm, hwu.symm, ha.ne, hcb.ne, hwu.ne, ha.ne.symm, hcb.ne.symm, hwu.ne.symm]
  let R2' := (R2.erase i1).erase i2
  have hR2'_c : R2'.card = K - 2 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨h12_ne.symm, hi2R2⟩), card_erase_of_mem hi1R2, hr2_eq_K]; omega
  rcases hsubcases with ⟨hw2_b1, hw2_a2⟩ | ⟨hw2_a1, hw2_b2⟩
  · -- Subcase A: `w2 ~ b_{i1}` and `w2 ~ a_{i2}`
    have hi2_U2 : C[i2.val]'i2.isLt ∈ U2 := htri_missL w2 i2 hi2R2 hw2_a2
    have hnx2_U1 : C[(nextX C X i2).val]'(nextX C X i2).isLt ∈ U1 := htri_missR w1 i2 hi2R2 hw1_b2
    have hcov : R2' ⊆ (R2'.filter (fun j => C[j.val]'j.isLt ∈ U2)) ∪
        (R2'.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ U1)) := by
      intro j hj
      have hj2 := (mem_erase.mp hj).1; have hj1 := (mem_erase.mp (mem_erase.mp hj).2).1
      have hjR2 := (mem_erase.mp (mem_erase.mp hj).2).2
      by_cases h1 : G.Adj w2 (C[j.val]'j.isLt)
      · by_cases h2 : G.Adj w1 (C[(nextX C X j).val]'(nextX C X j).isLt)
        · have hno1 := hforbid_L w1 w2 hw1 hw2 hw1_ne hw2_ne hw12_ne i1 hi1R2 j hjR2 hj1.symm hw1_a1 h1
          have hno2 := hforbid_R w2 w1 hw2 hw1 hw2_ne hw1_ne hw12_ne.symm i1 hi1R2 j hjR2 hj1.symm hw2_b1 h2
          have he := hedge_any i1 hi1R2 j hjR2 hj1.symm (by rintro (⟨_, rfl⟩ | ⟨h, _⟩); exact hj2 rfl; exact h12_ne h)
          exact (he.elim hno2 (fun h => hno1 h.symm)).elim
        · exact mem_union_right _ (mem_filter.mpr ⟨hj, mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 j).2.2.1, by simp [G.mem_neighborFinset, h2]⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hj, mem_sdiff.mpr ⟨hR2_X _ (hjR2), by simp [G.mem_neighborFinset, h1]⟩⟩)
    have hL1 : (R2'.filter (fun j => C[j.val]'j.isLt ∈ U2)).card ≤ 1 := by
      have himg : (R2'.filter (fun j => C[j.val]'j.isLt ∈ U2)).image (fun j => C[j.val]'j.isLt) ⊆ U2.erase (C[i2.val]'i2.isLt) := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        refine mem_erase.mpr ⟨fun e => (mem_erase.mp (mem_filter.mp hj).1).1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e)),
          (mem_filter.mp hj).2⟩
      have hc := card_le_card himg
      rw [card_image_of_injOn (hL_inj _), card_erase_of_mem hi2_U2] at hc; omega
    have hR1 : (R2'.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ U1)).card ≤ 1 := by
      have hsubR2 : R2'.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ U1) ⊆ R2 :=
        (filter_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
      have himg : (R2'.filter (fun j => C[(nextX C X j).val]'(nextX C X j).isLt ∈ U1)).image
          (fun j => C[(nextX C X j).val]'(nextX C X j).isLt) ⊆ U1.erase (C[(nextX C X i2).val]'(nextX C X i2).isLt) := fun x hx => by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
        refine mem_erase.mpr ⟨fun e => (mem_erase.mp (mem_filter.mp hj).1).1
          (nextX_injOn hXsub hX2 (hR2_mem (hsubR2 hj)) (hR2_mem hi2R2) (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e))),
          (mem_filter.mp hj).2⟩
      have hc := card_le_card himg
      rw [card_image_of_injOn (hR_inj _ hsubR2), card_erase_of_mem hnx2_U1] at hc; omega
    have := (card_le_card hcov).trans (card_union_le _ _); omega
  · -- Subcase B: `w2 ~ a_{i1}` and `w2 ~ b_{i2}`
    have hi1_U1 : C[i1.val]'i1.isLt ∈ U1 := htri_missL w1 i1 hi1R2 hw1_a1
    have hi1_U2 : C[i1.val]'i1.isLt ∈ U2 := htri_missL w2 i1 hi1R2 hw2_a1
    have hnx2_U1 : C[(nextX C X i2).val]'(nextX C X i2).isLt ∈ U1 := htri_missR w1 i2 hi2R2 hw1_b2
    have hnx2_U2 : C[(nextX C X i2).val]'(nextX C X i2).isLt ∈ U2 := htri_missR w2 i2 hi2R2 hw2_b2
    exact c3_t3_r2_eq_K_subB C hC hCmax hnoHam w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne hcard_t3
      X hXsub hX2 hW1b hK5 hClen_eq hr2_eq_K hw_all i1 i2 h12_ne hi1R2 hi2R2 hw2_a1 hw2_b2
      hU1_le2 hU2_le2 hi1_U1 hi1_U2 hnx2_U1 hnx2_U2 hedge_any hforbid_L hforbid_R

/- ### Graph-level `t = 3, d = 0` killer for `c = 3, 5 ≤ κ ≤ 8` -/

private lemma t3_d0_hbal_R2 [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G) (htri : G.CliqueFree 3)
    (c : ℕ) (hcard : Fintype.card V = 3 * vertexConnectivity G + c)
    (C : List V) (hC : IsSimpleCycle G C)
    (w w1 w2 : V) (hw : w ∉ C) (hw12_ne : w1 ≠ w2)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y) (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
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
    ∀ i ∈ segR2 C X,
      2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      2 * (2 - ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)) +
      (∑ j ∈ segIXS C X, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))) +
      (∑ j ∈ (segIXS C X).erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤ 2 * c ∧
      (G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card ≤ 2 ∧
      Disjoint (G.neighborFinset (segL C i)) (G.neighborFinset (segR C X i)) ∧
      (∀ j ∈ (segIXS C X).erase i,
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
          segLen C X j + segLen C X j % 2 ∧
        (2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
            segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
          (G.Adj (segL C i) (segL C j) ∨ G.Adj (segR C X i) (segL C j)) ∧
          (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segR C X j)))) := by
  let K := vertexConnectivity G
  let W' := (univ \ C.toFinset).erase w
  let IX_S := segIXS C X
  let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  have hW'2 : W'.card = 2 := by dsimp only [W']; rw [hW'_eq, card_pair hw12_ne]
  intro i hiR2
  have hiS := (mem_filter.mp hiR2).1
  have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hiS).1).2
  have hi2 : segLen C X i = 2 := (mem_filter.mp hiR2).2
  obtain ⟨hdisj_ab, hXub, hWub, hseg_ub, h4K, htot⟩ :=
    size2_seg_balance hK5 htri C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW3 i hiX hi2
  change 4 * K ≤ 2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
    2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) + 4 +
    ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card) at h4K
  change 2 * X.card + 2 * W'.card + 4 + ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
    2 * (Fintype.card V - X.card) at htot
  change ∀ j ∈ IX_S.erase i, _ at hseg_ub
  change (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card ≤ W'.card at hWub
  rw [hW'2] at htot hWub; dsimp only [W'] at hWub h4K; rw [hW'_eq] at hWub h4K
  have hauto_erase : ∑ j ∈ IX_S.erase i, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) = al := by
    have h := add_sum_erase IX_S (fun j => (2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2)) hiS
    have h0 : (2 * segLen C X i - 2) - (segLen C X i + segLen C X i % 2) = 0 := by rw [hi2]
    rw [h0, zero_add] at h; exact h
  have hsplit1 : ∑ j ∈ IX_S.erase i, (2 * segLen C X j - 2) =
      al + ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
    rw [← hauto_erase, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by have := (mem_filter.mp (mem_erase.mp hj).2).2; omega
  have hsplit2 : (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
      ∑ j ∈ IX_S.erase i, 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
      ∑ j ∈ IX_S.erase i, (segLen C X j + segLen C X j % 2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj => Nat.sub_add_cancel (hseg_ub j hj).1
  dsimp only [K, IX_S] at h4K htot hsplit2; dsimp only [al, IX_S] at hsplit1
  exact ⟨by clear * - h4K htot hsplit1 hsplit2 hXub hWub hX_eq_K hcard; omega, hWub, hdisj_ab, hseg_ub⟩

private lemma t3_d0_R2_sums [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w w1 w2 : V) (hw : w ∉ C)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G) (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (c : ℕ)
    (hbal_R2 : ∀ i ∈ segR2 C X,
      2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      2 * (2 - ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)) +
      (∑ j ∈ segIXS C X, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))) +
      (∑ j ∈ (segIXS C X).erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤ 2 * c ∧
      (G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card ≤ 2 ∧
      Disjoint (G.neighborFinset (segL C i)) (G.neighborFinset (segR C X i)) ∧
      (∀ j ∈ (segIXS C X).erase i,
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
          segLen C X j + segLen C X j % 2 ∧
        (2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
            segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
          (G.Adj (segL C i) (segL C j) ∨ G.Adj (segR C X i) (segL C j)) ∧
          (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segR C X j)))))
    (hR2_ne : (segR2 C X).Nonempty)
    (h2R4 : 2 * (segR4 C X).card ≤ ∑ j ∈ segIXS C X, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))) :
    let K := vertexConnectivity G
    let R2 := segR2 C X
    let R3 := segR3 C X
    let R4 := segR4 C X
    let al := ∑ j ∈ segIXS C X, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
    let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)
    let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)
    let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
    let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
    (2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L ≤ 2 * eXS2 + 2 * eWS2 + 2 * c * R2.card) ∧
    (R3L + 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8) ≤ 4 * c * R2.card + 4 * eWS2) ∧
    (∃ minDwG : ℕ, minDwG ≤ 2 ∧ R2.card * minDwG ≤ eWS2 ∧ al + 2 * (2 - minDwG) ≤ 2 * c ∧
      2 * (R3.card + R4.card) + al + 4 * (2 - minDwG) ≤ 4 * c) := by
  let K := vertexConnectivity G
  let IX_S := segIXS C X
  let R2 := segR2 C X
  let R3 := segR3 C X
  let R4 := segR4 C X
  let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)
  let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)
  let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
    (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
  let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
    (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
  have hw_all : ∀ x ∈ X, G.Adj w x := by
    have heq : G.neighborFinset w = X := Finset.eq_of_subset_of_card_le (hNsub w (mem_insert_self w Y))
      (hX_eq_K.symm ▸ connectivity_le_neighbor_card w)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have heXS2_bal : 2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L ≤
      2 * eXS2 + 2 * eWS2 + 2 * c * R2.card := by
    have hper : ∀ i ∈ R2,
        2 * K + 4 + al +
        (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
        (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤
        2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
        2 * ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) + 2 * c := by
      intro i hi; obtain ⟨hb, hWub, _, _⟩ := hbal_R2 i hi
      have hsub : R2.erase i ∪ R3 ⊆ IX_S.erase i := union_subset (erase_subset_erase i (filter_subset _ _))
        (fun j hj => mem_erase.mpr ⟨fun e => by subst e; have a := (mem_filter.mp hi).2; have b := (mem_filter.mp hj).2; clear * - a b; omega,
          (mem_filter.mp hj).1⟩)
      have hd : Disjoint (R2.erase i) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (mem_filter.mp (mem_erase.mp h1).2).2; have b := (mem_filter.mp h2).2; clear * - a b; omega
      have hle : (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
          (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤
          ∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
        have h1 : ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) =
            ∑ j ∈ R2.erase i, ((segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                   (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
          sum_congr rfl fun j hj => by rw [(mem_filter.mp (mem_erase.mp hj).2).2]
        have h2 : ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) =
            ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                   (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
          sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
        rw [h1, h2, ← sum_union hd]; exact sum_le_sum_of_subset hsub
      dsimp only [IX_S] at hle; dsimp only [al, IX_S, K]; clear * - hb hWub hle hX_eq_K; omega
    calc 2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L
        = ∑ i ∈ R2, (2 * K + 4 + al +
            (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
              (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
            (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
              (G.neighborFinset (segR C X i) ∩ openArc C X j).card)))) := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
            sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      _ ≤ ∑ i ∈ R2, (2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
            2 * ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) + 2 * c) :=
          sum_le_sum hper
      _ = 2 * eXS2 + 2 * eWS2 + 2 * c * R2.card := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, smul_eq_mul]; ring
  have hsloss : R3L + 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8) ≤ 4 * c * R2.card + 4 * eWS2 := by
    have hper : ∀ i ∈ R2,
        (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
        2 * (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
        (2 * R3.card + 2 * al + 8) ≤
        4 * c + 4 * ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) := by
      intro i hi; obtain ⟨hb, hWub, hdisj_i, hseg_i⟩ := hbal_R2 i hi
      have h3 := size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2 (mem_filter.mp hi).2
        (hw_all _ (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2)
        (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1) hseg_i hdisj_i
      change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
        ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) at h3
      have hsub : R2.erase i ∪ R3 ⊆ IX_S.erase i := union_subset (erase_subset_erase i (filter_subset _ _))
        (fun j hj => mem_erase.mpr ⟨fun e => by subst e; have a := (mem_filter.mp hi).2; have b := (mem_filter.mp hj).2; clear * - a b; omega,
          (mem_filter.mp hj).1⟩)
      have hd : Disjoint (R2.erase i) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
        have a := (mem_filter.mp (mem_erase.mp h1).2).2; have b := (mem_filter.mp h2).2; clear * - a b; omega
      have hsum_le : (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
          (∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤
          ∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
        have h1 : ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) =
            ∑ j ∈ R2.erase i, ((segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
          sum_congr rfl fun j hj => by rw [(mem_filter.mp (mem_erase.mp hj).2).2]
        rw [h1, ← sum_union hd]; exact sum_le_sum_of_subset hsub
      have hR3_eq : ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) =
          ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) :=
        sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
      rw [hR3_eq]; dsimp only [IX_S] at hsum_le; dsimp only [al, IX_S]; clear * - hb hWub h3 hsum_le; omega
    calc R3L + 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8)
        = ∑ i ∈ R2, ((∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
          2 * (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) + (2 * R3.card + 2 * al + 8)) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ R2, (4 * c + 4 * ((G.neighborFinset (segL C i) ∩ {w1, w2}).card +
            (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)) := sum_le_sum hper
      _ = 4 * c * R2.card + 4 * eWS2 := by rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]; ring
  obtain ⟨ig, higR2, hig_pig⟩ := pigeonhole_finset_min R2 hR2_ne
    (fun i => (G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)
  let minDwG := (G.neighborFinset (segL C ig) ∩ {w1, w2}).card + (G.neighborFinset (segR C X ig) ∩ {w1, w2}).card
  have hminDwG_le : minDwG ≤ 2 := (hbal_R2 ig higR2).2.1
  have hminDwG_bal : al + 2 * (2 - minDwG) ≤ 2 * c := by have h1 := (hbal_R2 ig higR2).1; dsimp only [al, IX_S]; clear * - h1; omega
  have hminDwG_r3 : 2 * (R3.card + R4.card) + al + 4 * (2 - minDwG) ≤ 4 * c := by
    obtain ⟨hb, _, hdisj_g, hseg_g⟩ := hbal_R2 ig higR2
    have h3 := size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b ig
      (mem_filter.mp (mem_filter.mp (mem_filter.mp higR2).1).1).2 (mem_filter.mp higR2).2
      (hw_all _ (mem_filter.mp (mem_filter.mp (mem_filter.mp higR2).1).1).2)
      (hw_all _ (arcLen_spec hXsub hX2 ig).2.2.1) hseg_g hdisj_g
    change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C ig) ∩ X).card + (G.neighborFinset (segR C X ig) ∩ X).card)) +
      ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card + (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) at h3
    have hR3_sub : R3 ⊆ IX_S.erase ig := fun j hj => mem_erase.mpr
      ⟨fun e => by subst e; have a := (mem_filter.mp higR2).2; have b := (mem_filter.mp hj).2; clear * - a b; omega, (mem_filter.mp hj).1⟩
    have hloss_le : ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card + (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) ≤
        ∑ j ∈ IX_S.erase ig, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card + (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) :=
      sum_le_sum_of_subset hR3_sub
    dsimp only [IX_S] at hloss_le; dsimp only [al, IX_S, R4]; clear * - hb h3 hloss_le h2R4; omega
  exact ⟨heXS2_bal, hsloss, ⟨minDwG, hminDwG_le, hig_pig, hminDwG_bal, hminDwG_r3⟩⟩

private lemma c3_t3_d0_kill_ordered [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G) (_hK8 : vertexConnectivity G ≤ 8)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = 3 * vertexConnectivity G + 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w w1 w2 : V) (hw : w ∉ C) (hw1 : w1 ∉ C) (hw2 : w2 ∉ C)
    (hw1_ne : w1 ≠ w) (hw2_ne : w2 ≠ w) (hw12_ne : w1 ≠ w2)
    (hcard_t3 : C.length + 3 = Fintype.card V) (hC5 : 5 ≤ C.length)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y) (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G) (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))))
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
    (hn : X.card + Y.card + (C.toFinset \ (X ∪ Y)).card + 3 = 3 * vertexConnectivity G + 3)
    (hu_ord : X.card - (G.neighborFinset w1 ∩ X).card ≤ X.card - (G.neighborFinset w2 ∩ X).card) :
    False := by
  let K := vertexConnectivity G
  let W' := (univ \ C.toFinset).erase w
  let IX := segIX C X
  let IX_S := segIXS C X
  let R2 := segR2 C X
  let R3 := segR3 C X
  let R4 := segR4 C X
  let S := C.toFinset \ (X ∪ Y)
  obtain ⟨_, _, hIX_sum, _, _, _⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  have hIX_eq : IX_S.card = X.card - Y.card := by clear * - hIX_sum; omega
  obtain ⟨hr_split, hs_split, hr4_zero, hr4_lb, hr4_odd_le, hal_eq, heven⟩ :=
    seg_decomp_stats C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  let r4_sum := ∑ j ∈ R4, segLen C X j
  let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
  let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  change R2.card + R3.card + R4.card = IX_S.card at hr_split
  change 2 * R2.card + 3 * R3.card + r4_sum = S.card at hs_split
  change R4.card = 0 → r4_sum = 0 at hr4_zero
  change 4 * R4.card + r4_odd ≤ r4_sum at hr4_lb
  change r4_odd ≤ R4.card at hr4_odd_le
  change r4_sum - 2 * R4.card - r4_odd = al at hal_eq
  change (r4_sum + r4_odd) % 2 = 0 at heven
  have hr2_pos : 1 ≤ R2.card := by
    by_contra! h0
    have hR2_0 : R2.card = 0 := by omega
    have h3r : 3 * IX_S.card ≤ S.card := by clear * - hr_split hs_split hr4_lb hR2_0; omega
    have h2Y_K : 2 * (Y.card + 1) ≤ vertexConnectivity G := by
      have hmul : 2 * (Y.card + 1) * (X.card - Y.card) ≤ (X.card - Y.card) * vertexConnectivity G := by
        clear * - hDS heX_ub; omega
      have hpos : 0 < X.card - Y.card := by clear * - hr2; omega
      exact Nat.le_of_mul_le_mul_right (by rw [mul_comm (X.card - Y.card)] at hmul; exact hmul) hpos
    change X.card + Y.card + S.card + 3 = 3 * vertexConnectivity G + 3 at hn
    clear * - hX_eq_K hIX_sum hn h3r hr2 hIX_eq h2Y_K; omega
  have hR2_ne : R2.Nonempty := Finset.card_pos.mp hr2_pos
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
  have hw1_deg := hw_deg w1 (mem_insert_self w1 {w2})
  have hw2_deg := hw_deg w2 (mem_insert_of_mem (mem_singleton_self w2))
  have hW'2 : W'.card = 2 := by dsimp only [W']; rw [hW'_eq, card_pair hw12_ne]
  have hbal_R2 := t3_d0_hbal_R2 hK5 htri 3 hcard C hC w w1 w2 hw hw12_ne X Y hXsub hYsub hdisjXY
    hwX hwY hNsub hX_eq_K hYiff hW1b hW3 hW'_eq
  have h2R4_al : 2 * R4.card ≤ al := by clear * - hr4_lb hr4_odd_le hal_eq; omega
  obtain ⟨heXS2_bal, hsloss, ⟨minDwG, hminDwG_le, hig_pig, hminDwG_bal, hminDwG_r3⟩⟩ :=
    t3_d0_R2_sums htri C hC hCmax w w1 w2 hw X Y hXsub hNsub hX_eq_K hX2 hW2a hW2b 3 hbal_R2 hR2_ne h2R4_al
  let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
  let eXW := (G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card
  let eWS := (G.neighborFinset w1 ∩ S).card + (G.neighborFinset w2 ∩ S).card
  let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)
  let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)
  let eXS_mid := ∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ X).card
  let eXS_R3_ends := ∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)
  let eXS_R4_ends := ∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)
  let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
    (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
  let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
    (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
  let H1 := R2.filter (fun i => G.Adj w1 (segL C i) ∨ G.Adj w1 (segR C X i))
  let H2 := R2.filter (fun i => G.Adj w2 (segL C i) ∨ G.Adj w2 (segR C X i))
  let ov := (H1 ∩ H2).card
  let m1_r3 := (R3.filter (fun j => G.Adj w1 (segMid C j))).card
  let m2_r3 := (R3.filter (fun j => G.Adj w2 (segMid C j))).card
  let u1 := X.card - (G.neighborFinset w1 ∩ X).card
  let u2 := X.card - (G.neighborFinset w2 ∩ X).card
  let eWS_R3_1 := ∑ j ∈ R3, (G.neighborFinset w1 ∩ openArc C X j).card
  let eWS_R3_2 := ∑ j ∈ R3, (G.neighborFinset w2 ∩ openArc C X j).card
  obtain ⟨hH1_eq, h1_le2, hH1_leR2, h1_cap, h1_r3a, h1_r3b, h1_r40, _⟩ :=
    eWS_sharp_per_w' htri C hC w w1 hw1 hw1_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
  obtain ⟨hH2_eq, h2_le2, hH2_leR2, h2_cap, h2_r3a, h2_r3b, h2_r40, _⟩ :=
    eWS_sharp_per_w' htri C hC w w2 hw2 hw2_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
  obtain ⟨heXS_split, _, hM3_any, hmid_le_R3L, heXS_R3_bal⟩ :=
    eXS_decomp_and_M3 htri C hC w X Y hXsub hYsub hdisjXY hNsub hX2 hYiff hW1b hW2a hW2b hW3
  obtain ⟨hmBs_lb, hBs_grt, hH1_zero, _, hS_H1, hS_H2, hS_H12, hH1_only, hH2_only, hH_ov, hR3L_H⟩ :=
    t3_d0_bstar_and_H_weapons htri C hC hCmax hnoHam w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne
      hcard_t3 hC5 X Y hXsub hYsub hdisjXY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW'_eq 3 hbal_R2
  have heWS2_eq : eWS2 = H1.card + H2.card := by
    have hswap : ∀ u : V, ∑ i ∈ R2, (G.neighborFinset u ∩ openArc C X i).card =
        ∑ i ∈ R2, ((if G.Adj u (segL C i) then 1 else 0) + (if G.Adj u (segR C X i) then 1 else 0)) := by
      intro u; refine sum_congr rfl fun i hi => ?_
      have ho := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).1
      have hne : segL C i ≠ segR C X i := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).2.ne
      rw [ho, show G.neighborFinset u ∩ {segL C i, segR C X i} =
          ({segL C i, segR C X i} : Finset V).filter (fun z => G.Adj u z) by
        ext z; simp [G.mem_neighborFinset, and_comm]]
      rw [card_filter, sum_pair hne]
    have hsum_w : eWS2 = (∑ i ∈ R2, (G.neighborFinset w1 ∩ openArc C X i).card) +
        (∑ i ∈ R2, (G.neighborFinset w2 ∩ openArc C X i).card) := by
      rw [hswap w1, hswap w2, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      have hL : (G.neighborFinset (segL C i) ∩ {w1, w2}).card =
          (if G.Adj w1 (segL C i) then 1 else 0) + (if G.Adj w2 (segL C i) then 1 else 0) := by
        rw [show G.neighborFinset (segL C i) ∩ {w1, w2} = ({w1, w2} : Finset V).filter (fun z => G.Adj z (segL C i)) by
          ext z; simp [G.mem_neighborFinset, adj_comm, and_comm], card_filter, sum_pair hw12_ne]
      have hR : (G.neighborFinset (segR C X i) ∩ {w1, w2}).card =
          (if G.Adj w1 (segR C X i) then 1 else 0) + (if G.Adj w2 (segR C X i) then 1 else 0) := by
        rw [show G.neighborFinset (segR C X i) ∩ {w1, w2} = ({w1, w2} : Finset V).filter (fun z => G.Adj z (segR C X i)) by
          ext z; simp [G.mem_neighborFinset, adj_comm, and_comm], card_filter, sum_pair hw12_ne]
      rw [hL, hR]; omega
    rw [hsum_w, hswap w1, hswap w2]; change H1.card = _ at hH1_eq; change H2.card = _ at hH2_eq; rw [← hH1_eq, ← hH2_eq]
  change 2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L ≤ 2 * eXS2 + 2 * eWS2 + 6 * R2.card at heXS2_bal
  change R3L + 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8) ≤ 12 * R2.card + 4 * eWS2 at hsloss
  change R2.card * minDwG ≤ eWS2 at hig_pig
  change al + 2 * (2 - minDwG) ≤ 6 at hminDwG_bal
  change 2 * (R3.card + R4.card) + al + 4 * (2 - minDwG) ≤ 12 at hminDwG_r3
  by_cases hspec56 : (K = 5 ∨ K = 6) ∧ IX_S.card = K ∧ R2.card = K
  · obtain ⟨h56, hrK, hr2K⟩ := hspec56
    have hR3_0 : R3.card = 0 := by clear * - hr_split hrK hr2K; omega
    have hR4_0 : R4.card = 0 := by clear * - hr_split hrK hr2K; omega
    have hR3_e : R3 = ∅ := card_eq_zero.mp hR3_0
    have hal0 : al = 0 := by have := hr4_zero hR4_0; clear * - hal_eq this; omega
    have h1_S : (G.neighborFinset w1 ∩ S).card ≤ H1.card := by
      have h := h1_r40 hR4_0 (by change (R3.filter _).card = R3.card; rw [hR3_e]; simp)
      change (G.neighborFinset w1 ∩ S).card ≤ R3.card + H1.card at h; rw [hR3_0, zero_add] at h; exact h
    have h2_S : (G.neighborFinset w2 ∩ S).card ≤ H2.card := by
      have h := h2_r40 hR4_0 (by change (R3.filter _).card = R3.card; rw [hR3_e]; simp)
      change (G.neighborFinset w2 ∩ S).card ≤ R3.card + H2.card at h; rw [hR3_0, zero_add] at h; exact h
    have h2K_SR2 : 2 * K + S_R2 ≤ 4 * eWS2 := by
      have hxs : eXS2 ≤ eXS := by change eXS2 + eXS_mid + eXS_R3_ends + eXS_R4_ends ≤ eXS at heXS_split; clear * - heXS_split; omega
      have hxb : eXS + eXW ≤ K * K := by rw [← hIX_eq, hrK] at heX_ub; exact heX_ub
      have hwb : 2 * K ≤ eXW + eWS2 := by
        change 2 * K ≤ eXW + ((G.neighborFinset w1 ∩ S).card + (G.neighborFinset w2 ∩ S).card) at heW_lb
        clear * - heW_lb h1_S h2_S heWS2_eq; omega
      rw [hr2K, hal0, mul_zero, add_zero] at heXS2_bal
      linarith only [heXS2_bal, hxs, hxb, hwb, Nat.zero_le R3L]
    have hH1_le2 : H1.card ≤ 2 := by change H1.card + _ + _ ≤ 2 at h1_le2; clear * - h1_le2; omega
    have hH2_le2 : H2.card ≤ 2 := by change H2.card + _ + _ ≤ 2 at h2_le2; clear * - h2_le2; omega
    change H1.card = 2 → 4 ≤ S_R2 at hS_H1
    change H2.card = 2 → 4 ≤ S_R2 at hS_H2
    change H1.card = 2 → H2.card = 2 → ov < 2 → 8 ≤ S_R2 at hS_H12
    have hH1_c2 : H1.card = 2 := by
      by_contra hne
      by_cases h2 : H2.card = 2
      · have h4 := hS_H2 h2; clear * - h2K_SR2 heWS2_eq hH1_le2 hne h2 h4 hK5; omega
      · clear * - h2K_SR2 heWS2_eq hH1_le2 hH2_le2 hne h2 hK5; omega
    have hH2_c2 : H2.card = 2 := by
      by_contra hne
      have h4 := hS_H1 hH1_c2; clear * - h2K_SR2 heWS2_eq hH1_c2 hH2_le2 hne h4 hK5; omega
    have hSR2_6 : S_R2 ≤ 6 := by clear * - h2K_SR2 heWS2_eq hH1_c2 hH2_c2 hK5; omega
    have hov_2 : ov = 2 := by
      have hle : ov ≤ 2 := by
        have : (H1 ∩ H2).card ≤ H1.card := card_le_card inter_subset_left
        clear * - this hH1_c2; omega
      by_contra hne
      have h8 := hS_H12 hH1_c2 hH2_c2 (by clear * - hle hne; omega)
      clear * - hSR2_6 h8; omega
    exact c3_t3_r2_eq_K_kill htri C hC hCmax hnoHam w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne hcard_t3
      X Y hXsub hYsub hdisjXY hNsub hK5 hX_eq_K hYiff hW1b hW2a hW2b hW2' hrK hr2K
      (by clear * - hcard hcard_t3; omega) hw1_deg hw2_deg hSR2_6 hH1_c2 hH2_c2 hov_2 hH1_zero
  have hdisj34 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun j h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; clear * - a b; omega
  have hnonR2_ds : 2 * (Y.card + 1) * (R3.card + R4.card) ≤ eXS_R3_ends + eXS_R4_ends := by
    have h := subset_double_star_ends_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY
      hNsub hYiff hW1b hX2 (R3 ∪ R4) (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hdisj34, sum_union hdisj34] at h
    have h0 : X.card - vertexConnectivity G = 0 := by clear * - hX_eq_K; omega
    dsimp only at h; rw [h0, mul_zero, add_zero] at h; exact h
  have hM3_all : 2 * R3.card * K ≤ 2 * eXS_mid + R3L + 4 * R3.card + 4 * R3.card * R3.card + R3.card * (r4_sum + r4_odd) := by
    have hm := hM3_any R3 Subset.rfl
    have hW_le : ∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card ≤ 2 * R3.card := by
      calc ∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card
          ≤ ∑ _j ∈ R3, W'.card := sum_le_sum fun j _ => card_le_card inter_subset_right
        _ = 2 * R3.card := by rw [sum_const, smul_eq_mul, hW'2]; ring
    change 2 * R3.card * K ≤ 2 * eXS_mid + 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
      2 * (∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card) +
      4 * R3.card * R3.card + R3.card * (r4_sum + r4_odd) at hm
    change 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) ≤ R3L at hmid_le_R3L
    clear * - hm hmid_le_R3L hW_le; omega
  have heXS_R3_bal' : 6 * R3.card * K + R3L ≤ 2 * (eXS_mid + eXS_R3_ends) + 2 * (eWS_R3_1 + eWS_R3_2) +
      4 * R2.card * R3.card + 8 * R3.card * R3.card + R3.card * (3 * r4_sum - r4_odd) := by
    change 6 * R3.card * K + R3L ≤ 2 * (eXS_mid + eXS_R3_ends) +
      2 * (∑ u ∈ W', ∑ j ∈ R3, (G.neighborFinset u ∩ openArc C X j).card) +
      4 * R2.card * R3.card + 8 * R3.card * R3.card + R3.card * (3 * r4_sum - r4_odd) at heXS_R3_bal
    dsimp only [W'] at heXS_R3_bal; rwa [hW'_eq, sum_pair hw12_ne] at heXS_R3_bal
  have heXW_ub : eXW ≤ 2 * K := by
    have h1 : (G.neighborFinset w1 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    have h2 : (G.neighborFinset w2 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    clear * - h1 h2 hX_eq_K; omega
  have h2R4 : 2 * R4.card ≤ r4_sum := by clear * - hr4_lb; omega
  have hm1_le : m1_r3 ≤ R3.card := card_le_card (filter_subset _ _)
  have hm2_le : m2_r3 ≤ R3.card := card_le_card (filter_subset _ _)
  have h1_cap' : 2 * (G.neighborFinset w1 ∩ S).card ≤ 4 + 2 * m1_r3 + r4_sum - 2 * R4.card + r4_odd := by
    change _ + _ + _ ≤ 2 at h1_le2
    change 2 * (G.neighborFinset w1 ∩ S).card ≤ 2 * (_ + _ + _) + 2 * m1_r3 + r4_sum - 2 * R4.card + r4_odd at h1_cap
    clear * - h1_le2 h1_cap h2R4; omega
  have h2_cap' : 2 * (G.neighborFinset w2 ∩ S).card ≤ 4 + 2 * m2_r3 + r4_sum - 2 * R4.card + r4_odd := by
    change _ + _ + _ ≤ 2 at h2_le2
    change 2 * (G.neighborFinset w2 ∩ S).card ≤ 2 * (_ + _ + _) + 2 * m2_r3 + r4_sum - 2 * R4.card + r4_odd at h2_cap
    clear * - h2_le2 h2_cap h2R4; omega
  have heWS_cap : eWS ≤ 4 + 2 * R3.card + r4_sum - 2 * R4.card + r4_odd := by
    clear * - h1_cap' h2_cap' hm1_le hm2_le h2R4; omega
  have hu12 : u1 + u2 = 2 * K - eXW := by
    have h1 : (G.neighborFinset w1 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    have h2 : (G.neighborFinset w2 ∩ X).card ≤ X.card := card_le_card inter_subset_right
    clear * - h1 h2 hX_eq_K; omega
  have hm1_lb : 2 * u1 ≤ 4 + 2 * m1_r3 + r4_sum - 2 * R4.card + r4_odd := by
    clear * - hw1_deg h1_cap' hX_eq_K; omega
  have hm2_lb : 2 * u2 ≤ 4 + 2 * m2_r3 + r4_sum - 2 * R4.card + r4_odd := by
    clear * - hw2_deg h2_cap' hX_eq_K; omega
  have hu2_cap : 2 * u2 ≤ 4 + 2 * R3.card + r4_sum - 2 * R4.card + r4_odd := by
    clear * - hm2_lb hm2_le h2R4; omega
  have he21_r40 : R4.card = 0 → m1_r3 = R3.card → u1 ≤ R3.card + H1.card := fun hr40 hm => by
    have h := h1_r40 hr40 hm; change (G.neighborFinset w1 ∩ S).card ≤ R3.card + H1.card at h; clear * - h hw1_deg hX_eq_K; omega
  have he22_r40 : R4.card = 0 → m2_r3 = R3.card → u2 ≤ R3.card + H2.card := fun hr40 hm => by
    have h := h2_r40 hr40 hm; change (G.neighborFinset w2 ∩ S).card ≤ R3.card + H2.card at h; clear * - h hw2_deg hX_eq_K; omega
  have hov_lb : H1.card + H2.card ≤ R2.card + ov := by
    have h1 := card_union_add_card_inter H1 H2
    have h2 : (H1 ∪ H2).card ≤ R2.card := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    clear * - h1 h2; omega
  exact p1_t3_d0_kill_c3 K Y.card IX_S.card S.card R2.card R3.card R4.card r4_sum r4_odd
    eXS eXW eWS al eWS2 minDwG eXS2 eXS_mid eXS_R3_ends eXS_R4_ends R3L S_R2 _
    H1.card H2.card ov u1 u2 m1_r3 m2_r3 eWS_R3_1 eWS_R3_2
    hK5 hspec56 hr2_pos (by clear * - hr2 hIX_eq; omega) (by clear * - hIX_sum hX_eq_K; omega)
    hr_split hs_split hr4_zero hr4_lb hr4_odd_le hal_eq heven (by change X.card + Y.card + S.card + 3 = 3 * K + 3 at hn; clear * - hn hX_eq_K; omega)
    (by rwa [hIX_eq]) (by rwa [hIX_eq]) heXS_split hnonR2_ds heW_lb heXW_ub heWS_cap
    heWS2_eq (by change H1.card + _ + _ ≤ 2 at h1_le2; clear * - h1_le2; omega) hH1_leR2 (by change H2.card + _ + _ ≤ 2 at h2_le2; clear * - h2_le2; omega) hH2_leR2
    (card_le_card inter_subset_left) (card_le_card inter_subset_right) hov_lb
    hminDwG_le hig_pig hminDwG_bal hminDwG_r3 hsloss heXS2_bal hM3_all heXS_R3_bal'
    (by dsimp only [K]; rw [← hX_eq_K]; exact hmBs_lb) hBs_grt hu12 hu_ord hu2_cap hm1_le hm1_lb hm2_le hm2_lb
    he21_r40 he22_r40 h1_r3a h1_r3b h2_r3a h2_r3b hH1_only hH2_only hH_ov hR3L_H hS_H1 hS_H2 hS_H12

/-- Every connected, 1-tough, triangle-free graph `G` with `5 ≤ κ(G) ≤ 8`, `tree(G) - 2 ≤ κ(G)`,
`|V| = 3 * κ(G) + 3`, and a dominating longest simple cycle of length `≥ 2 * κ(G)`
has a Hamiltonian path. -/
private theorem hamiltonian_path_of_card_eq_three_mul_add_three_small [DecidableRel G.Adj]
    (hG : G.Connected) (hK5 : 5 ≤ vertexConnectivity G) (hK8 : vertexConnectivity G ≤ 8)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (hcard : Fintype.card V = 3 * vertexConnectivity G + 3)
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length)
    (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  have hK25 : vertexConnectivity G ≤ 25 := by omega
  exact OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.dom_sparse_3k_plus_c_of_killers
    hG hK5 ht htough htri 3 (Or.inl ⟨rfl, hK5, hK25⟩) hcard C hC hCge hCmax
    (fun k q r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al u r2_w2 r3_mid r3_hit mBstar
        eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm =>
      OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.p1_t2_kill_c3
        (vertexConnectivity G) k q r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al
        u r2_w2 r3_mid r3_hit mBstar eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm hK5 hK25)
    (fun k q r s t r2 r3 r4 r4_sum r4_odd eXS eXW eWS al eWS2 minDwG eXS2 eXS_mid eXS_nonR2_ends R3L =>
      OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.p1_t3dpos_t4plus_kill_c3
        (vertexConnectivity G) k q r s t r2 r3 r4 r4_sum r4_odd
        eXS eXW eWS al eWS2 minDwG eXS2 eXS_mid eXS_nonR2_ends R3L hK5 hK25)
    (fun _ hnoHam w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne hcard_t3 hC5
        X Y hXsub hYsub hdisjXY hwX hwY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW3 hW'_eq
        heX_ub hDS heW_lb hr2 hn => by
      by_cases hord : X.card - (G.neighborFinset w1 ∩ X).card ≤ X.card - (G.neighborFinset w2 ∩ X).card
      · exact c3_t3_d0_kill_ordered hK5 hK8 ht htri hcard C hC hCmax hdom hnoHam
          w w1 w2 hw hw1 hw2 hw1_ne hw2_ne hw12_ne hcard_t3 hC5
          X Y hXsub hYsub hdisjXY hwX hwY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW3 hW'_eq
          heX_ub hDS heW_lb hr2 hn hord
      · exact c3_t3_d0_kill_ordered hK5 hK8 ht htri hcard C hC hCmax hdom hnoHam
          w w2 w1 hw hw2 hw1 hw2_ne hw1_ne hw12_ne.symm hcard_t3 hC5
          X Y hXsub hYsub hdisjXY hwX hwY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW3
          (by rw [hW'_eq, Finset.pair_comm])
          (by linarith only [heX_ub]) hDS (by linarith only [heW_lb]) hr2 hn (by omega))

end

end OMA.C199H1SmallProof

theorem OMA.solution :
    OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  classical
  intro V _ _ G hG _ hk5 _ ht htough _ htri _ _ h3k3 hk8 _ hCex
  obtain ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩ := hCex
  have hCmax' : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length := fun D hD => hCmax D hD.1 hD.2.1 hD.2.2.1 hD.2.2.2
  exact OMA.C199H1SmallProof.hamiltonian_path_of_card_eq_three_mul_add_three_small
    hG hk5 hk8 ht htough htri h3k3 C ⟨hC1, hC2, hC3, hC4⟩ hCge hCmax' hdom
