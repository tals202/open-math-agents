-- Credit: @tals202
/-
Copyright 2026 The Formal Conjectures Authors.
Reduction of `|V| = 3 * κ + 3` (`κ ≥ 9`) in the dominating sparse 1-tough regime of Conjecture 199.
-/
import OMAReductions.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

open scoped Classical
open Finset SimpleGraph WrittenOnTheWallII.GraphConjecture199
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1
open OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

namespace OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
private lemma t3_small_r_kill (c d r B t' K s : ℤ)
    (hB0 : 0 ≤ B) (hBub : B ≤ 2 * c - 1) (ht'2 : 2 ≤ t') (hKlb : (if c = 3 then 5 else 15) ≤ K)
    (hKZ : K = 2 * r + B + t' + 1 - c)
    (hs_eq : s = K + r + c - 2 * d - (t' + 1))
    (hDS : (r - 2 * d) * (B + t' + 1 - c) - 2 * d * d + 2 * r - 3 * d +
        t' * (r + 2 * d + t' - 1 - c) ≤ 0)
    (hM : 2 * K * s - s * s + 2 * t' * K ≤ 2 * r * K + 2 * d + 4 * t' * (s - 2 * r + 2))
    (hc : (c = 3 ∧ ((d = 1 ∧ r = 2) ∨ (d = 2 ∧ (r = 2 ∨ r = 3)) ∨ (d = 3 ∧ (r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5)))) ∨
          (c = 4 ∧ ((d = 1 ∧ r = 2) ∨ (d = 2 ∧ (r = 2 ∨ r = 3 ∨ r = 4)) ∨
                    (d = 3 ∧ (r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6)) ∨
                    (d = 4 ∧ (r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8))))) :
    False := by
  have hs_sub : s = 3 * r + B - 2 * d := by linarith only [hKZ, hs_eq]
  have hM' : 2 * (2 * r + B + t' + 1 - c) * (3 * r + B - 2 * d) - (3 * r + B - 2 * d) * (3 * r + B - 2 * d) +
      2 * t' * (2 * r + B + t' + 1 - c) ≤
      2 * r * (2 * r + B + t' + 1 - c) + 2 * d + 4 * t' * (r + B - 2 * d + 2) := by
    rw [hKZ, hs_sub] at hM; linarith only [hM]
  rcases hc with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · simp only [ite_true] at hKlb
    have hK' : 5 ≤ 2 * r + B + t' - 2 := by linarith only [hKlb, hKZ]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl⟩ <;>
      nlinarith only [hDS, hM', hB0, hBub, ht'2, hK']
  · simp only [show (4 : ℤ) ≠ 3 by decide, ite_false] at hKlb
    have hK' : 15 ≤ 2 * r + B + t' - 3 := by linarith only [hKlb, hKZ]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl | rfl | rfl⟩ |
        ⟨rfl, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      nlinarith only [hDS, hM', hB0, hBub, ht'2, hK']
lemma p1_r2_le_2d_kill_t3
    (K c k q r s t r2 eXS eXW eWS al : ℕ)
    (hcK : (c = 3 ∧ 5 ≤ K ∧ K ≤ 25) ∨ (c = 4 ∧ 15 ≤ K ∧ K ≤ 40))
    (hKk : K ≤ k) (hr2 : 2 ≤ r) (hrq : r + q = k) (ht3 : 3 ≤ t)
    (hr2_pos : 1 ≤ r2) (hr2_le_2d : r2 ≤ 2 * (k - K)) (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + t = 3 * K + c)
    (hs_lb : 3 * r ≤ s + r2)
    (hal_lb : s + r2 ≤ 3 * r + al)
    (hslack : al + 2 * (k - K) ≤ 2 * c)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + 2))
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS) :
    False := by
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set t' : ℤ := (t : ℤ) - 1
  have hd1 : 1 ≤ d := by omega
  have ht'2 : 2 ≤ t' := by omega
  have hs_eq : (s : ℤ) = (K : ℤ) + (r : ℤ) + (c : ℤ) - 2 * d - (t' + 1) := by omega
  have hq_eq : (q : ℤ) = (K : ℤ) + d - (r : ℤ) := by omega
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    have h1 : ((eXS + eXW : ℕ) : ℤ) ≤ ((r * K + (k - K) : ℕ) : ℤ) := by exact_mod_cast heX_ub
    push_cast at h1; rw [show ((k - K : ℕ) : ℤ) = d by omega] at h1; exact h1
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
    have h1 : ((2 * (q + 1) * r : ℕ) : ℤ) ≤ ((eXS + 2 * (q + 1) * (k - K) : ℕ) : ℤ) := by exact_mod_cast hDS
    push_cast at h1; rw [show ((k - K : ℕ) : ℤ) = d by omega] at h1; exact h1
  have heW_lbZ : t' * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by
    have h1 : (((t - 1) * K : ℕ) : ℤ) ≤ ((eXW + eWS : ℕ) : ℤ) := by exact_mod_cast heW_lb
    push_cast at h1; rw [show ((t - 1 : ℕ) : ℤ) = t' by omega] at h1; exact h1
  have heWS_ubZ : (eWS : ℤ) ≤ t' * ((s : ℤ) - 2 * (r : ℤ) + 2) := by
    have h1 : ((eWS : ℕ) : ℤ) ≤ (((t - 1) * (s - 2 * r + 2) : ℕ) : ℤ) := by exact_mod_cast heWS_ub
    push_cast at h1
    rw [show ((t - 1 : ℕ) : ℤ) = t' by omega, show ((s - 2 * r : ℕ) : ℤ) = (s : ℤ) - 2 * (r : ℤ) by omega] at h1
    exact h1
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by
    exact_mod_cast hMantel
  have heXW_lb : t' * ((r : ℤ) + 2 * d + t' - 1 - (c : ℤ)) ≤ (eXW : ℤ) := by
    have h1 : t' * ((K : ℤ) - ((s : ℤ) - 2 * (r : ℤ) + 2)) ≤ (eXW : ℤ) := by
      linarith only [heW_lbZ, heWS_ubZ]
    have h2 : (K : ℤ) - ((s : ℤ) - 2 * (r : ℤ) + 2) = (r : ℤ) + 2 * d + t' - 1 - (c : ℤ) := by
      rw [hs_eq]; ring
    rw [h2] at h1; exact h1
  set B : ℤ := (s : ℤ) - (3 * (r : ℤ) - 2 * d)
  have hB0 : 0 ≤ B := by omega
  have hBub : B ≤ 2 * (c : ℤ) - 1 := by omega
  have hKZ : (K : ℤ) = 2 * (r : ℤ) + B + t' + 1 - (c : ℤ) := by omega
  have hqZ : (q : ℤ) = (r : ℤ) + d + B + t' + 1 - (c : ℤ) := by omega
  have hDS_comb : ((r : ℤ) - 2 * d) * (B + t' + 1 - (c : ℤ)) - 2 * d * d + 2 * (r : ℤ) - 3 * d +
      t' * ((r : ℤ) + 2 * d + t' - 1 - (c : ℤ)) ≤ 0 := by
    have h1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
      linarith only [heX_ubZ, hDSZ]
    have hid : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) - ((r : ℤ) * (K : ℤ) + d) =
        ((r : ℤ) - 2 * d) * (B + t' + 1 - (c : ℤ)) - 2 * d * d + 2 * (r : ℤ) - 3 * d := by
      rw [hqZ, hKZ]; ring
    linarith only [h1, hid, heXW_lb]
  have hM_comb : 2 * (K : ℤ) * (s : ℤ) - (s : ℤ) * (s : ℤ) + 2 * t' * (K : ℤ) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d + 4 * t' * ((s : ℤ) - 2 * (r : ℤ) + 2) := by
    linarith only [hMantelZ, heX_ubZ, heW_lbZ, heWS_ubZ]
  rcases hcK with ⟨rfl, hK5, _⟩ | ⟨rfl, hK15, _⟩
  · push_cast at hDS_comb hKZ hs_eq hM_comb hBub
    have hK5Z : (5 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK5
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_cases with hd' | hd' | hd'
    · by_cases hr3 : (3 : ℤ) ≤ (r : ℤ)
      · rw [hd'] at hDS_comb; nlinarith only [hDS_comb, hB0, ht'2, hr3]
      · exact t3_small_r_kill 3 d (r : ℤ) B t' (K : ℤ) (s : ℤ) hB0 hBub ht'2 (by simpa using hK5Z)
          hKZ hs_eq hDS_comb hM_comb (Or.inl ⟨rfl, Or.inl ⟨hd', by omega⟩⟩)
    · by_cases hr4 : (4 : ℤ) ≤ (r : ℤ)
      · rw [hd'] at hDS_comb; nlinarith only [hDS_comb, hB0, ht'2, hr4]
      · exact t3_small_r_kill 3 d (r : ℤ) B t' (K : ℤ) (s : ℤ) hB0 hBub ht'2 (by simpa using hK5Z)
          hKZ hs_eq hDS_comb hM_comb (Or.inl ⟨rfl, Or.inr (Or.inl ⟨hd', by omega⟩)⟩)
    · by_cases hr6 : (6 : ℤ) ≤ (r : ℤ)
      · rw [hd'] at hDS_comb; nlinarith only [hDS_comb, hB0, ht'2, hr6]
      · exact t3_small_r_kill 3 d (r : ℤ) B t' (K : ℤ) (s : ℤ) hB0 hBub ht'2 (by simpa using hK5Z)
          hKZ hs_eq hDS_comb hM_comb (Or.inl ⟨rfl, Or.inr (Or.inr ⟨hd', by omega⟩)⟩)
  · push_cast at hDS_comb hKZ hs_eq hM_comb hBub
    have hK15Z : (15 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK15
    have hd_cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by omega
    rcases hd_cases with hd' | hd' | hd' | hd'
    · by_cases hr3 : (3 : ℤ) ≤ (r : ℤ)
      · rw [hd'] at hDS_comb; nlinarith only [hDS_comb, hB0, ht'2, hr3]
      · exact t3_small_r_kill 4 d (r : ℤ) B t' (K : ℤ) (s : ℤ) hB0 hBub ht'2 (by simpa using hK15Z)
          hKZ hs_eq hDS_comb hM_comb (Or.inr ⟨rfl, Or.inl ⟨hd', by omega⟩⟩)
    · by_cases hr5 : (5 : ℤ) ≤ (r : ℤ)
      · rw [hd'] at hDS_comb; nlinarith only [hDS_comb, hB0, ht'2, hr5]
      · exact t3_small_r_kill 4 d (r : ℤ) B t' (K : ℤ) (s : ℤ) hB0 hBub ht'2 (by simpa using hK15Z)
          hKZ hs_eq hDS_comb hM_comb (Or.inr ⟨rfl, Or.inr (Or.inl ⟨hd', by omega⟩)⟩)
    · by_cases hr7 : (7 : ℤ) ≤ (r : ℤ)
      · rw [hd'] at hDS_comb; nlinarith only [hDS_comb, hB0, ht'2, hr7]
      · exact t3_small_r_kill 4 d (r : ℤ) B t' (K : ℤ) (s : ℤ) hB0 hBub ht'2 (by simpa using hK15Z)
          hKZ hs_eq hDS_comb hM_comb (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inl ⟨hd', by omega⟩))⟩)
    · by_cases hr9 : (9 : ℤ) ≤ (r : ℤ)
      · rw [hd'] at hDS_comb; nlinarith only [hDS_comb, hB0, ht'2, hr9]
      · exact t3_small_r_kill 4 d (r : ℤ) B t' (K : ℤ) (s : ℤ) hB0 hBub ht'2 (by simpa using hK15Z)
          hKZ hs_eq hDS_comb hM_comb (Or.inr ⟨rfl, Or.inr (Or.inr (Or.inr ⟨hd', by omega⟩))⟩)
private lemma t2_r2_le_2d_core (c d K r r2 al r4 : ℤ)
    (hK : (if c = 3 then 5 else 15) ≤ K)
    (hr2_pos : 1 ≤ r2) (hr2_le_2d : r2 ≤ 2 * d) (_hr_ge_r2 : r2 ≤ r) (hr_ge2 : 2 ≤ r)
    (hB0 : 0 ≤ K - 2 * r + c - 2 * d - 2 + r2)
    (hBhi : K - 2 * r + c - 2 * d - 2 + r2 ≤ al)
    (hr4_le : 2 * r4 ≤ al) (hr4_nn : 0 ≤ r4)
    (hDS : 2 * (K + d - r + 1) * (r - d) + (r + 2 * d + 2 - c) ≤ r * K + d)
    (hDeg : 2 * r2 * (K + d) + r2 * al - r2 * (2 * c - 2 * d - 2) +
        2 * (r - r2) * (K - r2 - c + 2 * d + 2 - r4) +
        2 * (r + 2 * d + 2 - c) ≤ 2 * r * K + 2 * d)
    (hM : 2 * K * (K + r + c - 2 * d - 2) - (K + r + c - 2 * d - 2) ^ 2 + 2 * K ≤
        2 * r * K + 2 * d + 4 * (K - r + c - 2 * d - 2))
    (hcd : (c = 3 ∧ ((d = 1 ∧ al ≤ 2) ∨ (d = 2 ∧ al = 0))) ∨
           (c = 4 ∧ ((d = 1 ∧ al ≤ 4) ∨ (d = 2 ∧ al ≤ 2) ∨ (d = 3 ∧ al = 0)))) :
    False := by
  set B : ℤ := K - 2 * r + c - 2 * d - 2 + r2
  have hK_eq : K = 2 * r + B - r2 - c + 2 * d + 2 := by omega
  have hDS' : 2 * (r + B - r2 - c + 3 * d + 3) * (r - d) + (r + 2 * d + 2 - c) ≤
      r * (2 * r + B - r2 - c + 2 * d + 2) + d := by rw [hK_eq] at hDS; linarith only [hDS]
  have hDeg' : 2 * r2 * (2 * r + B - r2 - c + 3 * d + 2) + r2 * al - r2 * (2 * c - 2 * d - 2) +
      2 * (r - r2) * (2 * r + B - 2 * r2 - 2 * c + 4 * d + 4 - r4) +
      2 * (r + 2 * d + 2 - c) ≤ 2 * r * (2 * r + B - r2 - c + 2 * d + 2) + 2 * d := by
    rw [hK_eq] at hDeg; linarith only [hDeg]
  have hM' : 2 * (2 * r + B - r2 - c + 2 * d + 2) * (3 * r + B - r2) - (3 * r + B - r2) ^ 2 +
      2 * (2 * r + B - r2 - c + 2 * d + 2) ≤
      2 * r * (2 * r + B - r2 - c + 2 * d + 2) + 2 * d + 4 * (r + B - r2) := by
    rw [hK_eq] at hM; linarith only [hM]
  rcases hcd with ⟨rfl, ⟨rfl, hal⟩ | ⟨rfl, rfl⟩⟩ | ⟨rfl, ⟨rfl, hal⟩ | ⟨rfl, hal⟩ | ⟨rfl, rfl⟩⟩
  · simp only [ite_true] at hK
    have hK' : 5 ≤ 2 * r + B - r2 + 1 := by omega
    by_cases hr3 : 3 ≤ r
    · nlinarith only [hDS', hB0, hBhi, hal, hr2_pos, hr2_le_2d, hr3]
    · have hr2' : r = 2 := by omega
      rw [hr2'] at hM' hK'
      nlinarith only [hM', hK', hB0, hBhi, hal, hr2_pos, hr2_le_2d]
  · simp only [ite_true] at hK
    have hK' : 5 ≤ 2 * r + B - r2 + 3 := by omega
    have hB0' : B = 0 := by omega
    have hr40 : r4 = 0 := by omega
    rw [hB0'] at hDS' hDeg' hM' hK'; rw [hr40] at hDeg'
    by_cases hr6 : 6 ≤ r
    · nlinarith only [hDS', hr2_pos, hr2_le_2d, hr6]
    · nlinarith only [hDS', hDeg', hM', hK', hr2_pos, hr2_le_2d, hr_ge2]
  · simp only [show (4 : ℤ) ≠ 3 by decide, ite_false] at hK
    have hK' : 15 ≤ 2 * r + B - r2 := by omega
    nlinarith only [hDS', hK', hB0, hBhi, hal, hr2_pos, hr2_le_2d]
  · simp only [show (4 : ℤ) ≠ 3 by decide, ite_false] at hK
    have hK' : 15 ≤ 2 * r + B - r2 + 2 := by omega
    by_cases hr10 : 10 ≤ r
    · nlinarith only [hDS', hB0, hBhi, hal, hr2_pos, hr2_le_2d, hr10]
    · nlinarith only [hDS', hDeg', hK', hB0, hBhi, hal, hr4_le, hr4_nn, hr2_pos, hr2_le_2d]
  · simp only [show (4 : ℤ) ≠ 3 by decide, ite_false] at hK
    have hK' : 15 ≤ 2 * r + B - r2 + 4 := by omega
    have hB0' : B = 0 := by omega
    have hr40 : r4 = 0 := by omega
    rw [hB0'] at hDS' hDeg' hK'; rw [hr40] at hDeg'
    by_cases hr12 : 12 ≤ r
    · nlinarith only [hDS', hr2_pos, hr2_le_2d, hr12]
    · nlinarith only [hDS', hDeg', hK', hr2_pos, hr2_le_2d]
lemma p1_r2_le_2d_kill_t2
    (K c k q r s r2 r4 eXS eXW eWS al eXS2 eXS_nonR2 : ℕ)
    (hcK : (c = 3 ∧ 5 ≤ K ∧ K ≤ 25) ∨ (c = 4 ∧ 15 ≤ K ∧ K ≤ 40))
    (hKk : K ≤ k) (hr2 : 2 ≤ r) (hrq : r + q = k)
    (hr2_pos : 1 ≤ r2) (hr2_le_2d : r2 ≤ 2 * (k - K)) (hr2_le_r : r2 ≤ r)
    (hn : k + q + s + 2 = 3 * K + c)
    (hs_lb : 3 * r ≤ s + r2)
    (hal_lb : s + r2 ≤ 3 * r + al)
    (hr4_le : 2 * r4 ≤ al) (_hr4_le_rem : r4 ≤ r - r2)
    (hslack : al + 2 * (k - K) + 2 ≤ 2 * c)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ s - 2 * r)
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS)
    (heXS_split : eXS2 + eXS_nonR2 ≤ eXS)
    (heXS2_t2 : 2 * r2 * k + r2 * al ≤ 2 * eXS2 + r2 * (2 * c - 2 * (k - K) - 2))
    (hnonR2_deg_t2 : 2 * (r - r2) * (2 * K - (s - (r - r2) + r4)) ≤ 2 * eXS_nonR2) :
    False := by
  set d : ℤ := (k : ℤ) - (K : ℤ)
  have hd1 : 1 ≤ d := by omega
  have hs_eq : (s : ℤ) = (K : ℤ) + (r : ℤ) + (c : ℤ) - 2 * d - 2 := by omega
  have hq_eq : (q : ℤ) = (K : ℤ) + d - (r : ℤ) := by omega
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    have h1 : ((eXS + eXW : ℕ) : ℤ) ≤ ((r * K + (k - K) : ℕ) : ℤ) := by exact_mod_cast heX_ub
    push_cast at h1; rw [show ((k - K : ℕ) : ℤ) = d by omega] at h1; exact h1
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
    have h1 : ((2 * (q + 1) * r : ℕ) : ℤ) ≤ ((eXS + 2 * (q + 1) * (k - K) : ℕ) : ℤ) := by exact_mod_cast hDS
    push_cast at h1; rw [show ((k - K : ℕ) : ℤ) = d by omega] at h1; exact h1
  have heW_lbZ : (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by exact_mod_cast heW_lb
  have heWS_ubZ : (eWS : ℤ) ≤ (s : ℤ) - 2 * (r : ℤ) := by
    have h1 : ((eWS : ℕ) : ℤ) ≤ ((s - 2 * r : ℕ) : ℤ) := by exact_mod_cast heWS_ub
    rw [show ((s - 2 * r : ℕ) : ℤ) = (s : ℤ) - 2 * (r : ℤ) by omega] at h1; exact h1
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by
    exact_mod_cast hMantel
  have heXW_lb : (r : ℤ) + 2 * d + 2 - (c : ℤ) ≤ (eXW : ℤ) := by
    linarith only [heW_lbZ, heWS_ubZ, hs_eq]
  have heXS_sZ : (eXS2 : ℤ) + (eXS_nonR2 : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
  have h1Z : 2 * (r2 : ℤ) * ((K : ℤ) + d) + (r2 : ℤ) * (al : ℤ) ≤
      2 * (eXS2 : ℤ) + (r2 : ℤ) * (2 * (c : ℤ) - 2 * d - 2) := by
    have h1 : ((2 * r2 * k + r2 * al : ℕ) : ℤ) ≤ ((2 * eXS2 + r2 * (2 * c - 2 * (k - K) - 2) : ℕ) : ℤ) := by
      exact_mod_cast heXS2_t2
    push_cast at h1
    rw [show ((2 * c - 2 * (k - K) - 2 : ℕ) : ℤ) = 2 * (c : ℤ) - 2 * d - 2 by omega,
        show (k : ℤ) = (K : ℤ) + d by omega] at h1; exact h1
  have h2Z : 2 * ((r : ℤ) - (r2 : ℤ)) * ((K : ℤ) - (r2 : ℤ) - (c : ℤ) + 2 * d + 2 - (r4 : ℤ)) ≤
      2 * (eXS_nonR2 : ℤ) := by
    have heq_in : 2 * (K : ℤ) - ((s : ℤ) - ((r : ℤ) - (r2 : ℤ)) + (r4 : ℤ)) =
        (K : ℤ) - (r2 : ℤ) - (c : ℤ) + 2 * d + 2 - (r4 : ℤ) := by rw [hs_eq]; ring
    by_cases hpos : s - (r - r2) + r4 ≤ 2 * K
    · have h2 := Int.ofNat_le.mpr hnonR2_deg_t2; push_cast at h2
      rw [show ((r - r2 : ℕ) : ℤ) = (r : ℤ) - (r2 : ℤ) by omega,
          show ((2 * K - (s - (r - r2) + r4) : ℕ) : ℤ) =
            2 * (K : ℤ) - ((s : ℤ) - ((r : ℤ) - (r2 : ℤ)) + (r4 : ℤ)) by omega, heq_in] at h2
      exact h2
    · have hneg : (K : ℤ) - (r2 : ℤ) - (c : ℤ) + 2 * d + 2 - (r4 : ℤ) ≤ 0 := by omega
      have hrr2 : (0 : ℤ) ≤ (r : ℤ) - (r2 : ℤ) := by omega
      have he0 : (0 : ℤ) ≤ (eXS_nonR2 : ℤ) := by omega
      nlinarith only [hneg, hrr2, he0]
  have hDS_c : 2 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r : ℤ) - d) + ((r : ℤ) + 2 * d + 2 - (c : ℤ)) ≤
      (r : ℤ) * (K : ℤ) + d := by
    rw [hq_eq] at hDSZ; linarith only [hDSZ, heX_ubZ, heXW_lb]
  have hDeg_c : 2 * (r2 : ℤ) * ((K : ℤ) + d) + (r2 : ℤ) * (al : ℤ) -
      (r2 : ℤ) * (2 * (c : ℤ) - 2 * d - 2) +
      2 * ((r : ℤ) - (r2 : ℤ)) * ((K : ℤ) - (r2 : ℤ) - (c : ℤ) + 2 * d + 2 - (r4 : ℤ)) +
      2 * ((r : ℤ) + 2 * d + 2 - (c : ℤ)) ≤ 2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    linarith only [h1Z, h2Z, heXS_sZ, heX_ubZ, heXW_lb]
  have hM_c : 2 * (K : ℤ) * ((K : ℤ) + (r : ℤ) + (c : ℤ) - 2 * d - 2) -
      ((K : ℤ) + (r : ℤ) + (c : ℤ) - 2 * d - 2) ^ 2 + 2 * (K : ℤ) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d + 4 * ((K : ℤ) - (r : ℤ) + (c : ℤ) - 2 * d - 2) := by
    have h1 : 2 * (K : ℤ) * (s : ℤ) - (s : ℤ) * (s : ℤ) + 2 * (K : ℤ) ≤
        2 * (r : ℤ) * (K : ℤ) + 2 * d + 4 * ((s : ℤ) - 2 * (r : ℤ)) := by
      linarith only [hMantelZ, heX_ubZ, heW_lbZ, heWS_ubZ]
    rw [hs_eq] at h1
    nlinarith only [h1]
  refine t2_r2_le_2d_core (c : ℤ) d (K : ℤ) (r : ℤ) (r2 : ℤ) (al : ℤ) (r4 : ℤ) ?_
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hDS_c hDeg_c hM_c ?_
  · rcases hcK with ⟨rfl, hK5, _⟩ | ⟨rfl, hK15, _⟩ <;> simp <;> omega
  · rcases hcK with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩
    · left; refine ⟨rfl, ?_⟩; omega
    · right; refine ⟨rfl, ?_⟩; omega
private lemma t_le_five_c3 (K r s d t' g rr B2 al md : ℤ)
    (_hK5 : 5 ≤ K) (hd0 : 0 ≤ d) (ht'2 : 2 ≤ t') (hg1 : 1 ≤ g) (hrr0 : 0 ≤ rr)
    (hB20 : 0 ≤ B2) (hB2al : B2 ≤ al) (hmd0 : 0 ≤ md) (hmd_le : md ≤ t')
    (hmd_mul : g * md ≤ 2 * t')
    (hmd_bal : al + 2 * (t' - md) ≤ 6 - 2 * d)
    (hmd_r3 : 2 * rr + al + 4 * (t' - md) ≤ 12 - 4 * d)
    (hK_eq : K = 2 * rr + g + B2 + 4 * d + t' - 2)
    (hs_eq : s = 3 * rr + 2 * g + B2 + 4 * d)
    (hr_eq : r = rr + g + 2 * d)
    (hDS_rg : (rr + g) * (B2 - g + t') - 2 * d * d + d + t' * (rr + g + 4 * d + t' - 4) ≤ 0)
    (hM_comb : 2 * K * s - s * s + 2 * t' * K ≤ 2 * r * K + 2 * d + 4 * t' * (s - 2 * r + 2))
    (hbad : 5 ≤ t' ∨ (t' = 4 ∧ 1 ≤ d) ∨ (t' = 3 ∧ 1 ≤ d) ∨ (t' = 2 ∧ 2 ≤ d)) :
    False := by
  have hal_ub : 0 ≤ al := by omega
  rcases hbad with ht'5 | ⟨rfl, hd1⟩ | ⟨rfl, hd1⟩ | ⟨rfl, hd2⟩
  · by_cases hg3 : 3 ≤ g
    · have h1 : 3 * md ≤ 2 * t' := by nlinarith only [hmd_mul, hg3, hmd0]
      have h2 : t' ≤ 9 - 3 * d := by linarith only [h1, hmd_bal, hal_ub]
      by_cases hg5 : 5 ≤ g
      · have h3 : 5 * md ≤ 2 * t' := by nlinarith only [hmd_mul, hg5, hmd0]
        have h4 : 3 * t' ≤ 15 - 5 * d := by linarith only [h3, hmd_bal, hal_ub]
        have ht'e : t' = 5 := by omega
        have hd0' : d = 0 := by omega
        have hmd2 : md = 2 := by omega
        have hrr0' : rr = 0 := by omega
        have hB20' : B2 = 0 := by omega
        have hg5' : g = 5 := by nlinarith only [hmd_mul, ht'e, hmd2, hg5]
        rw [ht'e, hd0', hrr0', hB20', hg5'] at hDS_rg; linarith only [hDS_rg]
      · have hg4 : g ≤ 4 := by omega
        have hd1' : d ≤ 1 := by omega
        nlinarith only [hDS_rg, hB20, hrr0, hg3, hg4, hd0, hd1', ht'5]
    · have hg2 : g ≤ 2 := by omega
      have hd_c : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases hd_c with rfl | rfl | rfl | rfl
      · nlinarith only [hDS_rg, hB20, hrr0, hg1, hg2, ht'5]
      · nlinarith only [hDS_rg, hB20, hrr0, hg1, hg2, ht'5]
      · nlinarith only [hDS_rg, hB20, hrr0, hg1, hg2, ht'5]
      · have hrr0' : rr = 0 := by omega
        have hB20' : B2 = 0 := by omega
        rw [hrr0', hB20'] at hDS_rg; nlinarith only [hDS_rg, hg1, hg2, ht'5]
  · have hmd_lo : 1 + d ≤ md := by omega
    have hg_ub : g * (1 + d) ≤ 8 := by nlinarith only [hmd_mul, hmd_lo, hg1]
    have hd_c : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_c with rfl | rfl | rfl
    · nlinarith only [hDS_rg, hg_ub, hB20, hrr0, hg1]
    · nlinarith only [hDS_rg, hg_ub, hB20, hrr0, hg1]
    · have hrr0' : rr = 0 := by omega
      have hB20' : B2 = 0 := by omega
      rw [hrr0', hB20'] at hDS_rg; nlinarith only [hDS_rg, hg_ub, hg1]
  · have hd_c : d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases hd_c with rfl | rfl | rfl
    · have hmd_c : md = 1 ∨ md = 2 ∨ md = 3 := by omega
      rcases hmd_c with rfl | rfl | rfl
      · have hrr0' : rr = 0 := by omega
        have hB20' : B2 = 0 := by omega
        rw [hrr0', hB20'] at hDS_rg; nlinarith only [hDS_rg, hmd_mul, hg1]
      · nlinarith only [hDS_rg, hmd_mul, hB20, hrr0, hg1]
      · nlinarith only [hDS_rg, hmd_mul, hB20, hrr0, hg1]
    · have hmd_lo : 2 ≤ md := by omega
      have hg3 : g ≤ 3 := by nlinarith only [hmd_mul, hmd_lo, hg1]
      nlinarith only [hDS_rg, hg3, hB20, hrr0, hg1]
    · have hrr0' : rr = 0 := by omega
      have hB20' : B2 = 0 := by omega
      have hmd3 : md = 3 := by omega
      have hg2 : g ≤ 2 := by nlinarith only [hmd_mul, hmd3, hg1]
      rw [hrr0', hB20'] at hDS_rg; nlinarith only [hDS_rg, hg2, hg1]
  · have hd_c : d = 2 ∨ d = 3 := by omega
    rcases hd_c with rfl | rfl
    · have hmd_lo : 1 ≤ md := by omega
      have hg4 : g ≤ 4 := by nlinarith only [hmd_mul, hmd_lo, hg1]
      have hrr_ub : 2 * rr + B2 ≤ 4 := by omega
      rw [hK_eq, hs_eq, hr_eq] at hM_comb
      nlinarith only [hDS_rg, hM_comb, hg1, hg4, hrr0, hB20, hrr_ub]
    · have hmd2 : md = 2 := by omega
      have hg2 : g ≤ 2 := by nlinarith only [hmd_mul, hmd2, hg1]
      have hrr0' : rr = 0 := by omega
      have hB20' : B2 = 0 := by omega
      rw [hK_eq, hs_eq, hr_eq, hrr0', hB20'] at hM_comb
      nlinarith only [hM_comb, hg1, hg2]
private lemma t3dpos_t4plus_c3 (d t' g r3 r4 r4s r4o md : ℤ)
    (hK5 : 5 ≤ g + 2 * r3 + r4s - r4 + 4 * d + t' - 2)
    (hg1 : 1 ≤ g) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4)
    (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4) (hr4_lb : 4 * r4 + r4o ≤ r4s)
    (hr4_z : r4 = 0 → r4s = 0)
    (hmd0 : 0 ≤ md) (hmd_le : md ≤ t')
    (hmd_mul : g * md ≤ 2 * t')
    (hmd_bal : (r4s - 2 * r4 - r4o) + 2 * (t' - md) ≤ 6 - 2 * d)
    (hmd_r3 : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) + 4 * (t' - md) ≤ 12 - 4 * d)
    (hDS2 : 4 * (r3 + r4s - 2 * r4 + 3 * d + t' - 1) * (g + r3 + r4 + d) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) + 2 * d)
    (hM2 : 2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) * (2 * g + 3 * r3 + r4s + 4 * d) -
        (2 * g + 3 * r3 + r4s + 4 * d) ^ 2 + 2 * t' * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) + 2 * d +
        2 * t' * (4 + 2 * r3 + r4s - 2 * r4 + r4o))
    (hBM : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + t' - 2) + 2 * (g + 2 * d) * t' +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * t' - (g + 2 * d) * (6 - 2 * d) +
        2 * r3 * (g + r4s - r4 + 4 * d - 2) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4 + 3 * d + t' - 1) * (r3 + r4 - d) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) + 2 * d)
    (hBM_noM3 : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + t' - 2) + 2 * (g + 2 * d) * t' +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * t' - (g + 2 * d) * (6 - 2 * d) +
        4 * (r3 + r4s - 2 * r4 + 3 * d + t' - 1) * (r3 + r4 - d) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) + 2 * d)
    (hBM_lo : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + t' - 2) + 2 * (g + 2 * d) * t' +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * t' - (g + 2 * d) * (6 - 2 * d) +
        2 * r3 * (g + r4s - r4 + 4 * d - 2) - r3 * (r4s + r4o) +
        4 * (r3 + r4) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) + 2 * d)
    (hBM_lo0 : 2 * (g + 2 * d) * (g + 2 * r3 + r4s - r4 + 5 * d + t' - 2) + 2 * (g + 2 * d) * t' +
        (g + 2 * d) * (r4s - 2 * r4 - r4o) - 4 * t' - (g + 2 * d) * (6 - 2 * d) +
        4 * (r3 + r4) +
        t' * (2 * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤
        2 * (g + r3 + r4 + 2 * d) * (g + 2 * r3 + r4s - r4 + 4 * d + t' - 2) + 2 * d)
    (htd : (t' = 2 ∧ d = 1) ∨ (t' = 3 ∧ d = 0) ∨ (t' = 4 ∧ d = 0)) :
    False := by
  rcases htd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hmd_c : md = 0 ∨ md = 1 ∨ md = 2 := by omega
    rcases hmd_c with rfl | rfl | rfl
    · obtain rfl : r3 = 0 := by omega
      obtain rfl : r4 = 0 := by omega
      obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      nlinarith only [hBM_lo0, hK5, hg1]
    · have hg4 : g ≤ 4 := by nlinarith only [hmd_mul]
      have hr4_c : r4 = 0 ∨ r4 = 1 := by omega
      rcases hr4_c with rfl | rfl
      · obtain rfl : r4s = 0 := hr4_z rfl
        obtain rfl : r4o = 0 := by omega
        have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
        rcases hr3_c with rfl | rfl | rfl <;> nlinarith only [hBM, hBM_noM3, hBM_lo, hBM_lo0, hM2, hDS2, hK5, hg1, hg4]
      · obtain rfl : r3 = 0 := by omega
        have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
        rcases hr4o_c with rfl | rfl
        · obtain rfl : r4s = 4 := by omega
          nlinarith only [hBM_lo0, hM2, hDS2, hg1, hg4]
        · obtain rfl : r4s = 5 := by omega
          nlinarith only [hBM_lo0, hM2, hDS2, hg1, hg4]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      by_cases hr30' : r3 = 0
      · subst hr30'
        nlinarith only [hBM_lo0, hDS2, hM2, hg1, hg2, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3]
      · nlinarith only [hBM_lo, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK5]
  · have hmd_c : md = 0 ∨ md = 1 ∨ md = 2 ∨ md = 3 := by omega
    rcases hmd_c with rfl | rfl | rfl | rfl
    · obtain rfl : r3 = 0 := by omega
      obtain rfl : r4 = 0 := by omega
      obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      nlinarith only [hBM_noM3, hK5, hg1]
    · have hg6 : g ≤ 6 := by nlinarith only [hmd_mul]
      have hr4_c : r4 = 0 ∨ r4 = 1 := by omega
      rcases hr4_c with rfl | rfl
      · obtain rfl : r4s = 0 := hr4_z rfl
        obtain rfl : r4o = 0 := by omega
        have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
        rcases hr3_c with rfl | rfl | rfl <;> nlinarith only [hBM, hBM_noM3, hM2, hDS2, hK5, hg1, hg6]
      · obtain rfl : r3 = 0 := by omega
        have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
        rcases hr4o_c with rfl | rfl
        · obtain rfl : r4s = 4 := by omega
          nlinarith only [hBM_noM3, hM2, hDS2, hg1, hg6]
        · obtain rfl : r4s = 5 := by omega
          nlinarith only [hBM_noM3, hM2, hDS2, hg1, hg6]
    · have hg3 : g ≤ 3 := by nlinarith only [hmd_mul]
      nlinarith only [hBM, hBM_noM3, hDS2, hM2, hg1, hg3, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK5]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM, hBM_noM3, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK5]
  · have hmd_c : md = 1 ∨ md = 2 ∨ md = 3 ∨ md = 4 := by omega
    rcases hmd_c with rfl | rfl | rfl | rfl
    · obtain rfl : r3 = 0 := by omega
      obtain rfl : r4 = 0 := by omega
      obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      nlinarith only [hBM_noM3, hK5, hmd_mul, hg1]
    · have hg4 : g ≤ 4 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg4, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK5]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK5]
    · have hg2 : g ≤ 2 := by nlinarith only [hmd_mul]
      nlinarith only [hBM_noM3, hDS2, hM2, hg1, hg2, hr30, hr40, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hK5]
private lemma p1_t3dpos_t4plus_c3_wrap
    (K r s d t' g rr B2 r3 r4 r4s r4o al md : ℤ)
    (hK5 : 5 ≤ K) (hd0 : 0 ≤ d) (ht'2 : 2 ≤ t')
    (ht_case : (t' = 2 ∧ 1 ≤ d) ∨ 3 ≤ t')
    (hg1 : 1 ≤ g) (hrr0 : 0 ≤ rr) (hB20 : 0 ≤ B2) (hB2al : B2 ≤ al)
    (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4) (hr4o0 : 0 ≤ r4o) (hr4_oddZ : r4o ≤ r4)
    (hr4_lbZ : 4 * r4 + r4o ≤ r4s) (hr4_zero : r4 = 0 → r4s = 0)
    (hal_eqZ : al = r4s - 2 * r4 - r4o) (hmd0 : 0 ≤ md) (hmd_leZ : md ≤ t')
    (hmd_mul : g * md ≤ 2 * t') (hmd_bal : al + 2 * (t' - md) ≤ 6 - 2 * d)
    (hmd_r3 : 2 * rr + al + 4 * (t' - md) ≤ 12 - 4 * d)
    (hK_eq : K = 2 * rr + g + B2 + 4 * d + t' - 2)
    (hK_full : K = g + 2 * r3 + r4s - r4 + 4 * d + t' - 2)
    (hs_rg : s = 3 * rr + 2 * g + B2 + 4 * d) (hs_full : s = 2 * g + 3 * r3 + r4s + 4 * d)
    (hr_rg : r = rr + g + 2 * d) (hr_sub : r = g + r3 + r4 + 2 * d)
    (hDS_rg : (rr + g) * (B2 - g + t') - 2 * d * d + d + t' * (rr + g + 4 * d + t' - 4) ≤ 0)
    (hM_comb : 2 * K * s - s * s + 2 * t' * K ≤ 2 * r * K + 2 * d + 4 * t' * (s - 2 * r + 2))
    (hDS2 : 4 * (K + d - r + 1) * (r - d) + t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d)
    (hM2 : 2 * K * s - s ^ 2 + 2 * t' * K ≤ 2 * r * K + 2 * d + 2 * t' * (4 + 2 * r3 + r4s - 2 * r4 + r4o))
    (hBM : 2 * (g + 2 * d) * (K + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * al - 4 * t' -
        (g + 2 * d) * (6 - 2 * d) + 2 * r3 * (K - t' - 2 * r3) - r3 * (r4s + r4o) +
        4 * (K + d - r + 1) * (r3 + r4 - d) +
        t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d)
    (hBM_noM3 : 2 * (g + 2 * d) * (K + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * al - 4 * t' -
        (g + 2 * d) * (6 - 2 * d) + 4 * (K + d - r + 1) * (r3 + r4 - d) +
        t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d)
    (hBM_lo : 2 * (g + 2 * d) * (K + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * al - 4 * t' -
        (g + 2 * d) * (6 - 2 * d) + 2 * r3 * (K - t' - 2 * r3) - r3 * (r4s + r4o) + 4 * (r3 + r4) +
        t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d)
    (hBM_lo0 : 2 * (g + 2 * d) * (K + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * al - 4 * t' -
        (g + 2 * d) * (6 - 2 * d) + 4 * (r3 + r4) +
        t' * (2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * r * K + 2 * d) :
    False := by
  have htd : (t' = 2 ∧ d = 1) ∨ (t' = 3 ∧ d = 0) ∨ (t' = 4 ∧ d = 0) := by
    by_contra hnot
    have hbad : 5 ≤ t' ∨ (t' = 4 ∧ 1 ≤ d) ∨ (t' = 3 ∧ 1 ≤ d) ∨ (t' = 2 ∧ 2 ≤ d) := by omega
    exact t_le_five_c3 K r s d t' g rr B2 al md hK5 hd0 ht'2 hg1 hrr0 hB20 hB2al hmd0 hmd_leZ hmd_mul
      hmd_bal hmd_r3 hK_eq hs_rg hr_rg hDS_rg hM_comb hbad
  have hK5' : 5 ≤ g + 2 * r3 + r4s - r4 + 4 * d + t' - 2 := by omega
  have hq_c3 : K + d - r + 1 = r3 + r4s - 2 * r4 + 3 * d + t' - 1 := by omega
  have hK_m_c3 : K - t' - 2 * r3 = g + r4s - r4 + 4 * d - 2 := by omega
  have hK_d_c3 : K + d = g + 2 * r3 + r4s - r4 + 5 * d + t' - 2 := by omega
  have hrmd_c3 : r - d = g + r3 + r4 + d := by omega
  rw [hq_c3, hrmd_c3, hK_full, hr_sub] at hDS2
  rw [hK_full, hs_full, hr_sub] at hM2
  rw [hq_c3] at hBM hBM_noM3
  rw [hK_d_c3, hK_m_c3, hK_full, hr_sub, hal_eqZ] at hBM hBM_lo
  rw [hK_d_c3, hK_full, hr_sub, hal_eqZ] at hBM_noM3 hBM_lo0
  exact t3dpos_t4plus_c3 d t' g r3 r4 r4s r4o md hK5' hg1 hr30 hr40 hr4o0 hr4_oddZ hr4_lbZ hr4_zero
    hmd0 hmd_leZ hmd_mul (by omega) (by omega) hDS2 hM2 hBM hBM_noM3 hBM_lo hBM_lo0 htd
lemma t2_easy_dpos_kill (c K d g r3 r4 r4s r4o al : ℤ)
    (hK_lb : (if c = 3 then 5 else 15) ≤ K)
    (hg1 : 1 ≤ g) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4) (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4)
    (hr4_lb : 4 * r4 + r4o ≤ r4s) (hr4_z : r4 = 0 → r4s = 0)
    (hal_eq : al = r4s - 2 * r4 - r4o)
    (hK_eq : K = g + 2 * r3 + r4s - r4 + 4 * d + 2 - c)
    (hslack : al ≤ 2 * c - 2 * d - 2)
    (hr34_ub : 2 * (r3 + r4) + al ≤ 4 * c - 4 * d - 4)
    (hDS2 : 4 * (K + d - (g + r3 + r4 + 2 * d) + 1) * (g + r3 + r4 + d) +
        (2 * K - (2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * (g + r3 + r4 + 2 * d) * K + 2 * d)
    (hM2 : 2 * K * (2 * g + 3 * r3 + r4s + 4 * d) - (2 * g + 3 * r3 + r4s + 4 * d) ^ 2 + 2 * K ≤
        2 * (g + r3 + r4 + 2 * d) * K + 2 * d + 2 * (2 * r3 + r4s - 2 * r4 + r4o))
    (hBM : 2 * (g + 2 * d) * (K + d) + (g + 2 * d) * al - (g + 2 * d) * (2 * c - 2 * d - 2) +
        2 * r3 * (K - 1 - 2 * r3) - r3 * (r4s + r4o) +
        2 * (r3 + r4) * (2 * K - (2 * (g + 2 * d) + 2 * r3 + r4s - r4o)) +
        (2 * K - (2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * (g + r3 + r4 + 2 * d) * K + 2 * d)
    (hBM_lo0 : 2 * (g + 2 * d) * (K + d) + (g + 2 * d) * al - (g + 2 * d) * (2 * c - 2 * d - 2) +
        4 * (r3 + r4) +
        (2 * K - (2 * r3 + r4s - 2 * r4 + r4o)) ≤ 2 * (g + r3 + r4 + 2 * d) * K + 2 * d)
    (hcd : (c = 3 ∧ (d = 1 ∨ d = 2)) ∨ (c = 4 ∧ (d = 2 ∨ d = 3))) :
    False := by
  rw [hK_eq] at hDS2 hM2
  rw [hK_eq, hal_eq] at hBM hBM_lo0
  rcases hcd with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · simp only [ite_true] at hK_lb
    have hK' : 5 ≤ g + 2 * r3 + r4s - r4 + 3 := by omega
    have hr4_c : r4 = 0 ∨ r4 = 1 := by omega
    rcases hr4_c with rfl | rfl
    · obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
      rcases hr3_c with rfl | rfl | rfl <;> nlinarith only [hDS2, hM2, hBM, hBM_lo0, hK', hg1]
    · obtain rfl : r3 = 0 := by omega
      have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
      rcases hr4o_c with rfl | rfl
      · obtain rfl : r4s = 4 := by omega
        nlinarith only [hDS2, hM2, hBM_lo0, hg1]
      · obtain rfl : r4s = 5 := by omega
        nlinarith only [hDS2, hM2, hBM_lo0, hg1]
  · obtain rfl : r3 = 0 := by omega
    obtain rfl : r4 = 0 := by omega
    obtain rfl : r4s = 0 := hr4_z rfl
    obtain rfl : r4o = 0 := by omega
    nlinarith only [hBM_lo0, hg1]
  · simp only [show (4 : ℤ) ≠ 3 by decide, ite_false] at hK_lb
    have hK' : 15 ≤ g + 2 * r3 + r4s - r4 + 6 := by omega
    have hr4_c : r4 = 0 ∨ r4 = 1 := by omega
    rcases hr4_c with rfl | rfl
    · obtain rfl : r4s = 0 := hr4_z rfl
      obtain rfl : r4o = 0 := by omega
      have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
      rcases hr3_c with rfl | rfl | rfl <;> nlinarith only [hDS2, hM2, hBM, hBM_lo0, hK', hg1]
    · obtain rfl : r3 = 0 := by omega
      have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
      rcases hr4o_c with rfl | rfl
      · obtain rfl : r4s = 4 := by omega
        nlinarith only [hDS2, hM2, hBM_lo0, hK', hg1]
      · obtain rfl : r4s = 5 := by omega
        nlinarith only [hDS2, hM2, hBM_lo0, hK', hg1]
  · obtain rfl : r3 = 0 := by omega
    obtain rfl : r4 = 0 := by omega
    obtain rfl : r4s = 0 := hr4_z rfl
    obtain rfl : r4o = 0 := by omega
    nlinarith only [hBM_lo0, hg1]
private lemma t2_c3_d0_kill (g r3 r4 r4s r4o u r2_w2 r3_mid r3_hit mBstar S_R2 E_mnm : ℤ)
    (hK5 : 5 ≤ g + 2 * r3 + r4s - r4 - 1)
    (hg1 : 1 ≤ g) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4) (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4)
    (hr4_lb : 4 * r4 + r4o ≤ r4s) (hr4_z : r4 = 0 → r4s = 0)
    (heven : (r4s + r4o) % 2 = 0)
    (hslack : r4s - 2 * r4 - r4o ≤ 4) (hr34_ub : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) ≤ 8)
    (hu0 : 0 ≤ u) (h2u_ub : 2 * u ≤ 2 * r3_mid + r4s - 2 * r4 + r4o)
    (hr3_mid_0 : 0 ≤ r3_mid) (hr3_mid_le : r3_mid ≤ r3) (hr3_mid_hit : r3_mid ≤ r3_hit) (hr3_hit_le : r3_hit ≤ r3)
    (hr3_hit_u : r3 ≤ r3_hit + u) (hr3_hit_u1 : u ≤ 1 → r3_hit = r3)
    (hr2_w2_0 : 0 ≤ r2_w2) (hr2_w2_le : r2_w2 ≤ g) (hr2_w2_u : g ≤ r2_w2 + 2 * u)
    (hmBstar_0 : 0 ≤ mBstar) (hmBstar_u : g ≤ mBstar + u)
    (hBstar_ub : 1 ≤ mBstar → (r4s - 2 * r4 - r4o) + 2 * mBstar ≤ 6)
    (hw2_indiv1 : 1 ≤ r2_w2 → (r4s - 2 * r4 - r4o) + 2 * (r2_w2 - 1) + 2 * r3_hit ≤ 4)
    (hw2_indiv0 : (r4s - 2 * r4 - r4o) + 2 * r3_hit ≤ 4)
    (hw2_r3_1 : 1 ≤ r2_w2 → 2 * r3 + 2 * (r4s - 2 * r4 - r4o) + 4 * (r2_w2 - 1) + 2 * r3_hit ≤ 8)
    (hw2_r3_0 : 2 * r3 + 2 * (r4s - 2 * r4 - r4o) + 2 * r3_hit ≤ 8)
    (hS_R2_w2 : 2 * (g * r2_w2 - r2_w2) ≤ S_R2)
    (hS_R2_bs : 2 * mBstar * (mBstar - 1) ≤ S_R2) (hS_R2_0 : 0 ≤ S_R2) (_hEm0 : 0 ≤ E_mnm)
    (hDS_full : 2 * (r3 + r4s - 2 * r4) * (g + r3 + r4) + (g + 2 * r3 + r4s - r4 - 1 - u) ≤
        (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 1))
    (hDS_mid : 4 * (r3 + r4s - 2 * r4) * (g + r3 + r4) + 2 * (g + 2 * r3 + r4s - r4 - 1 - u) +
        2 * (r3 - r3_mid) * (g + r4s - r4 - 1) - (r3 - r3_mid) * (r4s + r4o) ≤
        2 * (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 1) + 2 * E_mnm)
    (hM_full : 2 * (g + 2 * r3 + r4s - r4 - 1) * (2 * g + 3 * r3 + r4s) - (2 * g + 3 * r3 + r4s) ^ 2 +
        2 * (g + 2 * r3 + r4s - r4 - 1 - u) ≤
        2 * (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 1) + (2 * r3_mid + r4s - 2 * r4 + r4o))
    (hcomb_M3_ds : 2 * g * (g + 2 * r3 + r4s - r4 - 1) + g * (r4s - 2 * r4 - r4o) + S_R2 - 4 * g +
        2 * r3 * (g + r4s - r4 - 2) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4) * (r3 + r4) + 2 * (g + 2 * r3 + r4s - r4 - 1 - u) ≤
        2 * (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 1))
    (hcomb_M3_deg : 2 * g * (g + 2 * r3 + r4s - r4 - 1) + g * (r4s - 2 * r4 - r4o) + S_R2 - 4 * g +
        2 * r3 * (g + r4s - r4 - 2) - r3 * (r4s + r4o) +
        2 * r3_mid * (2 * (g + 2 * r3 + r4s - r4 - 1) - (2 * r3 + r4s - r4o)) +
        2 * (r3 - r3_mid) * (2 * (g + 2 * r3 + r4s - r4 - 1) - (2 * g + 2 * r3 + r4s - r4o)) +
        2 * r4 * (2 * (g + 2 * r3 + r4s - r4 - 1) - (2 * g + 2 * r3 + r4s - r4o)) +
        2 * (g + 2 * r3 + r4s - r4 - 1 - u) ≤
        2 * (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 1))
    (hcomb_M3_deg_sharp : 2 * g * (g + 2 * r3 + r4s - r4 - 1) + g * (r4s - 2 * r4 - r4o) + S_R2 - 4 * g +
        2 * r3 * (g + r4s - r4 - 2) + 2 * (r3 - r3_mid) - r3 * (r4s + r4o) +
        2 * r3_mid * (2 * (g + 2 * r3 + r4s - r4 - 1) - (2 * r3 + r4s - r4o)) +
        2 * (r3 - r3_mid) * (2 * (g + 2 * r3 + r4s - r4 - 1) - (2 * g + 2 * r3 + r4s - r4o)) +
        2 * r4 * (2 * (g + 2 * r3 + r4s - r4 - 1) - (2 * g + 2 * r3 + r4s - r4o)) + 4 * E_mnm +
        2 * (g + 2 * r3 + r4s - r4 - 1 - u) ≤
        2 * (g + r3 + r4) * (g + 2 * r3 + r4s - r4 - 1)) :
    False := by
  have hg_bs : 2 * g ≤ 2 * u + 6 - (r4s - 2 * r4 - r4o) := by
    by_cases hm : 1 ≤ mBstar
    · have := hBstar_ub hm; omega
    · omega
  have hr4_c : r4 = 0 ∨ r4 = 1 ∨ r4 = 2 := by omega
  rcases hr4_c with rfl | rfl | rfl
  ·
    obtain rfl : r4s = 0 := hr4_z rfl
    obtain rfl : r4o = 0 := by omega
    have hu_le : u ≤ r3_mid := by omega
    have hr3h_le : r3_hit ≤ 2 := by omega
    have hr3_le : r3 ≤ 2 := by
      have : r3 ≤ 4 := by omega
      by_cases hu1 : u ≤ 1
      · have := hr3_hit_u1 hu1; omega
      · omega
    have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
    rcases hr3_c with rfl | rfl | rfl
    · omega
    · have hu_c : u = 0 ∨ u = 1 := by omega
      rcases hu_c with rfl | rfl
      · obtain rfl : r3_hit = 1 := hr3_hit_u1 (by omega)
        have h1 := hw2_indiv1 (by omega)
        omega
      · obtain rfl : r3_hit = 1 := hr3_hit_u1 (by omega)
        obtain rfl : g = 4 := by omega
        have hm3 : 3 ≤ mBstar := by omega
        have hS12 : 12 ≤ S_R2 := by nlinarith only [hS_R2_bs, hm3]
        linarith only [hcomb_M3_ds, hS12]
    ·
      have hu_c : u = 0 ∨ u = 1 ∨ u = 2 := by omega
      rcases hu_c with rfl | rfl | rfl
      · obtain rfl : r3_hit = 2 := hr3_hit_u1 (by omega)
        have h1 := hw2_r3_1 (by omega)
        omega
      · obtain rfl : r3_hit = 2 := hr3_hit_u1 (by omega)
        have hrm : r3_mid = 1 ∨ r3_mid = 2 := by omega
        have hg_c : g = 2 ∨ g = 3 := by
          by_cases hw1 : 1 ≤ r2_w2
          · have h1 := hw2_r3_1 hw1
            omega
          · omega
        rcases hg_c with rfl | rfl
        · rcases hrm with rfl | rfl
          · nlinarith only [hDS_mid, hcomb_M3_deg_sharp, hS_R2_0]
          · nlinarith only [hcomb_M3_deg, hS_R2_0]
        · have hm2 : 2 ≤ mBstar := by omega
          have hS4 : 4 ≤ S_R2 := by nlinarith only [hS_R2_bs, hm2]
          rcases hrm with rfl | rfl <;> nlinarith only [hcomb_M3_deg, hS4]
      · obtain rfl : r3_mid = 2 := by omega
        obtain rfl : r3_hit = 2 := by omega
        have hg_c : g = 2 ∨ g = 3 ∨ g = 4 ∨ g = 5 := by
          by_cases hw1 : 1 ≤ r2_w2
          · have h1 := hw2_r3_1 hw1
            omega
          · omega
        rcases hg_c with rfl | rfl | rfl | rfl
        · nlinarith only [hcomb_M3_deg, hS_R2_0]
        · nlinarith only [hcomb_M3_deg, hS_R2_0]
        · have hm2 : 2 ≤ mBstar := by omega
          have hS4 : 4 ≤ S_R2 := by nlinarith only [hS_R2_bs, hm2]
          nlinarith only [hcomb_M3_deg, hS4]
        · have hm3 : 3 ≤ mBstar := by omega
          have hS12 : 12 ≤ S_R2 := by nlinarith only [hS_R2_bs, hm3]
          nlinarith only [hcomb_M3_deg, hS12]
  ·
    have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
    rcases hr4o_c with rfl | rfl
    · have hr4s_c : r4s = 4 ∨ r4s = 6 := by omega
      rcases hr4s_c with rfl | rfl
      ·
        have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
        rcases hr3_c with rfl | rfl | rfl
        · obtain rfl : r3_mid = 0 := by omega
          have hu_c : u = 0 ∨ u = 1 := by omega
          rcases hu_c with rfl | rfl <;>
            nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hS_R2_0, hS_R2_bs, hmBstar_u, hmBstar_0]
        · have hu_c : u = 0 ∨ u = 1 ∨ u = 2 := by omega
          rcases hu_c with rfl | rfl | rfl
          · have : r3_hit = 1 := hr3_hit_u1 (by omega)
            have := hw2_r3_1 (by omega)
            obtain rfl : g = 1 := by omega
            have hr3m : r3_mid = 0 ∨ r3_mid = 1 := by omega
            rcases hr3m with rfl | rfl <;>
              nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hcomb_M3_deg, hS_R2_0]
          · have : r3_hit = 1 := hr3_hit_u1 (by omega)
            have hr3m : r3_mid = 0 ∨ r3_mid = 1 := by omega
            have hg3 : g ≤ 3 := by omega
            rcases hr3m with rfl | rfl <;>
              nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hcomb_M3_deg, hK5, hg1, hg3, hS_R2_0]
          · obtain rfl : r3_mid = 1 := by omega
            have hg4 : g ≤ 4 := by omega
            nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hcomb_M3_deg, hK5, hg1, hg4, hS_R2_0, hS_R2_bs, hmBstar_u, hmBstar_0]
        · have hr3h : r3_hit ≤ 1 := by omega
          have hu_lo : 1 ≤ u := by omega
          have hu_c : u = 1 ∨ u = 2 := by omega
          rcases hu_c with rfl | rfl
          · have := hr3_hit_u1 (by omega); omega
          · obtain rfl : r3_mid = 1 := by omega
            obtain rfl : r3_hit = 1 := by omega
            have := hw2_r3_0; omega
      ·
        obtain rfl : r3 = 0 := by omega
        obtain rfl : r3_mid = 0 := by omega
        have hu_c : u = 0 ∨ u = 1 ∨ u = 2 := by omega
        rcases hu_c with rfl | rfl | rfl <;>
          nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hS_R2_0]
    · have hr4s_c : r4s = 5 ∨ r4s = 7 := by omega
      rcases hr4s_c with rfl | rfl
      ·
        have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
        rcases hr3_c with rfl | rfl | rfl
        · obtain rfl : r3_mid = 0 := by omega
          have hu_c : u = 0 ∨ u = 1 ∨ u = 2 := by omega
          rcases hu_c with rfl | rfl | rfl
          · nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hS_R2_0]
          · nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hS_R2_0]
          · nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hS_R2_0, hS_R2_bs, hmBstar_u, hmBstar_0]
        · have hr3m_c : r3_mid = 0 ∨ r3_mid = 1 := by omega
          rcases hr3m_c with rfl | rfl
          · have hu_c : u = 0 ∨ u = 1 ∨ u = 2 := by omega
            rcases hu_c with rfl | rfl | rfl <;>
              nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hcomb_M3_deg, hK5, hg1, hg_bs, hS_R2_0]
          · have hu_c : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
            rcases hu_c with rfl | rfl | rfl | rfl <;>
              nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hcomb_M3_deg, hK5, hg1, hg_bs, hS_R2_0, hS_R2_bs, hmBstar_u, hmBstar_0]
        · have hr3h : r3_hit ≤ 1 := by omega
          have : r3_mid ≤ 1 := by omega
          have hu_c : u = 1 ∨ u = 2 ∨ u = 3 := by omega
          rcases hu_c with rfl | rfl | rfl
          · have := hr3_hit_u1 (by omega); omega
          · have hr3m : r3_mid = 0 ∨ r3_mid = 1 := by omega
            rcases hr3m with rfl | rfl
            · nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hcomb_M3_deg, hK5, hg1, hg_bs, hS_R2_0]
            · have := hw2_r3_0; omega
          · obtain rfl : r3_mid = 1 := by omega
            have := hw2_r3_0; omega
      ·
        obtain rfl : r3 = 0 := by omega
        obtain rfl : r3_mid = 0 := by omega
        have hu_c : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by omega
        rcases hu_c with rfl | rfl | rfl | rfl <;>
          nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hS_R2_0]
  ·
    obtain rfl : r3 = 0 := by omega
    obtain rfl : r3_mid = 0 := by omega
    have hr4o_c : r4o = 0 ∨ r4o = 1 ∨ r4o = 2 := by omega
    rcases hr4o_c with rfl | rfl | rfl
    · obtain rfl : r4s = 8 := by omega
      nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hu0, h2u_ub, hS_R2_0]
    · obtain rfl : r4s = 9 := by omega
      nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hu0, h2u_ub, hS_R2_0]
    · obtain rfl : r4s = 10 := by omega
      nlinarith only [hDS_full, hM_full, hcomb_M3_ds, hK5, hg1, hg_bs, hu0, h2u_ub, hS_R2_0]
lemma p1_t2_easy_dpos_wrap
    (c K d g q r s r2 r3 r4 r4s r4o al r3_mid eXS eXW eWS eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm : ℤ)
    (hc_d : (c = 3 ∧ 5 ≤ K ∧ (d = 1 ∨ d = 2)) ∨ (c = 4 ∧ 15 ≤ K ∧ (d = 2 ∨ d = 3)))
    (hg1 : 1 ≤ g) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4) (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4)
    (hr4_lb : 4 * r4 + r4o ≤ r4s) (hr4_z : r4 = 0 → r4s = 0) (hal_eq : al = r4s - 2 * r4 - r4o)
    (hr2_sub : r2 = g + 2 * d) (hr_split : r = r2 + r3 + r4) (hs_split : s = 2 * r2 + 3 * r3 + r4s)
    (hq_eq : q = K + d - r) (hK_eq : K = g + 2 * r3 + r4s - r4 + 4 * d + 2 - c)
    (hslack : al ≤ 2 * c - 2 * d - 2) (hr34 : 2 * (r3 + r4) + al ≤ 4 * c - 4 * d - 4)
    (heX_ub : eXS + eXW ≤ r * K + d) (hDSZ : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * d)
    (heXS_s : eXS2 + eXS_mid + eXS_ends ≤ eXS) (hnonR2_lb : 2 * (r3 + r4) ≤ eXS_ends)
    (heW_lb : K ≤ eXW + eWS) (heWS_mid : 2 * eWS ≤ 2 * r3_mid + r4s - 2 * r4 + r4o)
    (hr3m0 : 0 ≤ r3_mid) (hr3m_le : r3_mid ≤ r3) (hS0 : 0 ≤ S_R2) (hR0 : 0 ≤ R3L)
    (hm0 : 0 ≤ eXS_mid) (hEm0 : 0 ≤ E_mnm)
    (hMantel : 2 * K * s ≤ 2 * eXS + s ^ 2 + 2 * eWS)
    (heXS2_Z : 2 * r2 * (K + d) + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + r2 * (2 * c - 2 * d - 2))
    (hM3Z : 2 * r3 * (K - 1 - 2 * r3) - r3 * (r4s + r4o) ≤ 2 * eXS_mid + R3L)
    (hends_degZ : 2 * r3_mid * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o - 2 * g)) +
        2 * (r3 - r3_mid) * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o)) +
        2 * r4 * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o)) + 4 * E_mnm ≤ 2 * eXS_ends) :
    False := by
  have heXW_lb2 : 2 * K - (2 * r3 + r4s - 2 * r4 + r4o) ≤ 2 * eXW := by linarith only [heW_lb, heWS_mid, hr3m_le]
  have hstd_tot : 2 * (r3 + r4) * (2 * K - (2 * r2 + 2 * r3 + r4s - r4o)) ≤ 2 * eXS_ends := by
    have hge : 0 ≤ 2 * r3_mid * (2 * g) := by nlinarith only [hg1, hr3m0]
    linarith only [hends_degZ, hge, hEm0]
  have hr_sub : r = g + r3 + r4 + 2 * d := by linarith only [hr_split, hr2_sub]
  have hs_sub : s = 2 * g + 3 * r3 + r4s + 4 * d := by linarith only [hs_split, hr2_sub]
  refine t2_easy_dpos_kill c K d g r3 r4 r4s r4o al
    ?_ hg1 hr30 hr40 hr4o0 hr4ole hr4_lb hr4_z hal_eq hK_eq hslack hr34 ?_ ?_ ?_ ?_ ?_
  · rcases hc_d with ⟨rfl, hK5, _⟩ | ⟨rfl, hK15, _⟩
    · simp only [ite_true]; exact hK5
    · simp only [show (4 : ℤ) ≠ 3 by decide, ite_false]; exact hK15
  · rw [hq_eq, hr_sub] at hDSZ; rw [hr_sub] at heX_ub
    ring_nf at hDSZ ⊢; linarith only [hDSZ, heX_ub, heXW_lb2]
  · rw [hs_sub] at hMantel; rw [hr_sub] at heX_ub
    linarith only [hMantel, heX_ub, heW_lb, heWS_mid, hr3m_le]
  · rw [hr2_sub] at heXS2_Z hstd_tot; rw [hr_sub] at heX_ub
    linarith only [heXS2_Z, hM3Z, hstd_tot, heXS_s, heX_ub, heXW_lb2, hS0]
  · rw [hr2_sub] at heXS2_Z; rw [hr_sub] at heX_ub
    linarith only [heXS2_Z, hS0, hR0, hm0, hnonR2_lb, heXS_s, heX_ub, heXW_lb2]
  · rcases hc_d with ⟨rfl, _, hd⟩ | ⟨rfl, _, hd⟩
    · exact Or.inl ⟨rfl, hd⟩
    · exact Or.inr ⟨rfl, hd⟩
lemma p1_t2_hends_cast
    (K k r2 r3 r4 r4_sum r4_odd r3_mid eXS_ends E_mnm : ℕ)
    (hKk : K ≤ k) (hr2_gt_2d : 2 * (k - K) < r2)
    (_hr4_lb : 4 * r4 + r4_odd ≤ r4_sum) (_hr3_mid_le : r3_mid ≤ r3)
    (hends_deg : (r3 + r4) * (2 * K + r4_odd) + 2 * r3_mid * (r2 - 2 * (k - K)) + 2 * E_mnm ≤
        eXS_ends + (r3 + r4) * (2 * r2 + 2 * r3 + r4_sum)) :
    2 * (r3_mid : ℤ) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ) - 2 * ((r2 : ℤ) - 2 * ((k : ℤ) - (K : ℤ))))) +
      2 * ((r3 : ℤ) - (r3_mid : ℤ)) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
      2 * (r4 : ℤ) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) + 4 * (E_mnm : ℤ) ≤ 2 * (eXS_ends : ℤ) := by
  have hd_cast : ((k - K : ℕ) : ℤ) = (k : ℤ) - (K : ℤ) := Int.ofNat_sub hKk
  have h := Int.ofNat_le.mpr hends_deg
  push_cast at h
  rw [Int.ofNat_sub (le_of_lt hr2_gt_2d)] at h; push_cast at h; rw [hd_cast] at h
  have hid : 2 * ((r3 : ℤ) + (r4 : ℤ)) * (2 * (K : ℤ) + (r4_odd : ℤ)) +
      4 * (r3_mid : ℤ) * ((r2 : ℤ) - 2 * ((k : ℤ) - (K : ℤ))) -
      2 * ((r3 : ℤ) + (r4 : ℤ)) * (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ)) =
      2 * (r3_mid : ℤ) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ) - 2 * ((r2 : ℤ) - 2 * ((k : ℤ) - (K : ℤ))))) +
      2 * ((r3 : ℤ) - (r3_mid : ℤ)) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
      2 * (r4 : ℤ) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) := by ring
  linarith only [h, hid]
lemma p1_t3dpos_t4plus_kill_c3
    (K k q r s t r2 r3 r4 r4_sum r4_odd eXS eXW eWS al eWS2 minDwG
      eXS2 eXS_mid eXS_nonR2_ends R3L : ℕ)
    (hK5 : 5 ≤ K) (_hK25 : K ≤ 25)
    (hKk : K ≤ k) (hd_le_c : k - K ≤ 3) (_hr2 : 2 ≤ r) (hrq : r + q = k)
    (ht_case : (t = 3 ∧ 1 ≤ k - K) ∨ 4 ≤ t)
    (hr2_gt_2d : 2 * (k - K) < r2)
    (hr_split : r2 + r3 + r4 = r)
    (hs_split : 2 * r2 + 3 * r3 + r4_sum = s)
    (hr4_zero : r4 = 0 → r4_sum = 0)
    (hr4_lb : 4 * r4 + r4_odd ≤ r4_sum)
    (hr4_odd_le : r4_odd ≤ r4)
    (hal_eq : r4_sum - 2 * r4 - r4_odd = al)
    (hn : k + q + s + t = 3 * K + 3)
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (heXS_split : eXS2 + eXS_mid + eXS_nonR2_ends ≤ eXS)
    (hnonR2_ds : 2 * (q + 1) * (r - r2) ≤ eXS_nonR2_ends + 2 * (q + 1) * (k - K))
    (hnonR2_lb : 2 * (r - r2) ≤ eXS_nonR2_ends)
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_cap : 2 * eWS ≤ (t - 1) * (4 + 2 * r3 + r4_sum - 2 * r4 + r4_odd))
    (heWS2_ub : eWS2 ≤ 2 * (t - 1))
    (hminDwG_le : minDwG ≤ t - 1)
    (hminDwG_mul : (r2 - 2 * (k - K)) * minDwG ≤ eWS2)
    (hminDwG_bal : al + 2 * (t - 1 - minDwG) ≤ 6 - 2 * (k - K))
    (hminDwG_r3 : 2 * (r - r2) + al + 4 * (t - 1 - minDwG) ≤ 2 * (6 - 2 * (k - K)))
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS)
    (heXS2_bal : 2 * r2 * k + 2 * r2 * (t - 1) + r2 * al + R3L ≤
        2 * eXS2 + 2 * eWS2 + r2 * (6 - 2 * (k - K)))
    (hM3 : 2 * r3 * K ≤ 2 * eXS_mid + R3L + 2 * r3 * (t - 1) + 4 * r3 * r3 + r3 * (r4_sum + r4_odd)) :
    False := by
  have ht3 : 3 ≤ t := ht_case.elim (fun h => by linarith only [h.1]) (fun h => by linarith only [h])
  have ht1 : 1 ≤ t := by linarith only [ht3]
  have hd_cast : ((k - K : ℕ) : ℤ) = (k : ℤ) - (K : ℤ) := Int.ofNat_sub hKk
  have ht_cast : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := Int.ofNat_sub ht1
  have hslack_cast : ((6 - 2 * (k - K) : ℕ) : ℤ) = 6 - 2 * ((k : ℤ) - (K : ℤ)) := by
    rw [Int.ofNat_sub (by linarith only [hd_le_c])]; push_cast; rw [hd_cast]
  have hr_sub_cast : ((r - r2 : ℕ) : ℤ) = (r3 : ℤ) + (r4 : ℤ) := by
    have : r - r2 = r3 + r4 := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
    exact_mod_cast this
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set t' : ℤ := (t : ℤ) - 1
  set g : ℤ := (r2 : ℤ) - 2 * d
  set rr : ℤ := (r3 : ℤ) + (r4 : ℤ)
  set B2 : ℤ := (r4_sum : ℤ) - 3 * (r4 : ℤ)
  have hd0 : 0 ≤ d := by have h : (K : ℤ) ≤ (k : ℤ) := Int.ofNat_le.mpr hKk; linarith only [h]
  have ht'2 : 2 ≤ t' := by have h : (3 : ℤ) ≤ (t : ℤ) := (by exact_mod_cast ht3); linarith only [h]
  have hg1 : 1 ≤ g := by
    have h1 := Int.ofNat_lt.mpr hr2_gt_2d; push_cast at h1; rw [hd_cast] at h1; linarith only [h1]
  have hrr0 : 0 ≤ rr := by positivity
  have hr4_lbZ : 4 * (r4 : ℤ) + (r4_odd : ℤ) ≤ (r4_sum : ℤ) := by exact_mod_cast hr4_lb
  have hr4_oddZ : (r4_odd : ℤ) ≤ (r4 : ℤ) := by exact_mod_cast hr4_odd_le
  have hB20 : 0 ≤ B2 := by linarith only [hr4_lbZ, show (0 : ℤ) ≤ (r4 : ℤ) by positivity, show (0 : ℤ) ≤ (r4_odd : ℤ) by positivity]
  have hal_eqZ : (al : ℤ) = (r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ) := by
    have hle : 2 * r4 + r4_odd ≤ r4_sum := by linarith only [hr4_lb]
    have h1 : r4_sum - 2 * r4 - r4_odd + (2 * r4 + r4_odd) = r4_sum := by
      rw [Nat.sub_sub]; exact Nat.sub_add_cancel hle
    have h2 : (al : ℤ) + (2 * (r4 : ℤ) + (r4_odd : ℤ)) = (r4_sum : ℤ) := by
      rw [← hal_eq]; exact_mod_cast h1
    linarith only [h2]
  have hB2al : B2 ≤ (al : ℤ) := by linarith only [hal_eqZ, hr4_oddZ]
  have hr_splitZ : (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) = (r : ℤ) := by exact_mod_cast hr_split
  have hs_splitZ : 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4_sum : ℤ) = (s : ℤ) := by exact_mod_cast hs_split
  have hrqZ : (r : ℤ) + (q : ℤ) = (k : ℤ) := by exact_mod_cast hrq
  have hnZ : (k : ℤ) + (q : ℤ) + (s : ℤ) + (t : ℤ) = 3 * (K : ℤ) + 3 := by exact_mod_cast hn
  have hq_eq : (q : ℤ) = (K : ℤ) + d - (r : ℤ) := by linarith only [hrqZ]
  have hr_rg : (r : ℤ) = rr + g + 2 * d := by linarith only [hr_splitZ]
  have hs_rg : (s : ℤ) = 3 * rr + 2 * g + B2 + 4 * d := by linarith only [hs_splitZ]
  have hK_eq : (K : ℤ) = 2 * rr + g + B2 + 4 * d + t' - 2 := by linarith only [hnZ, hrqZ, hs_rg, hr_rg]
  have hK_full : (K : ℤ) = g + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4 : ℤ) + 4 * d + t' - 2 := by linarith only [hK_eq]
  have hs_full : (s : ℤ) = 2 * g + 3 * (r3 : ℤ) + (r4_sum : ℤ) + 4 * d := by linarith only [hs_rg]
  have hr_sub : (r : ℤ) = g + (r3 : ℤ) + (r4 : ℤ) + 2 * d := by linarith only [hr_rg]
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    have h := Int.ofNat_le.mpr heX_ub; push_cast at h; rwa [hd_cast] at h
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
    have h := Int.ofNat_le.mpr hDS; push_cast at h; rwa [hd_cast] at h
  have heW_lbZ : t' * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by
    have h := Int.ofNat_le.mpr heW_lb; push_cast at h; rwa [ht_cast] at h
  have heWS_capZ : 2 * (eWS : ℤ) ≤ t' * (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ)) := by
    have h := Int.ofNat_le.mpr heWS_cap; push_cast at h; rw [ht_cast] at h
    have hle : 2 * r4 ≤ 4 + 2 * r3 + r4_sum := by linarith only [hr4_lb]
    rw [Int.ofNat_sub hle] at h; push_cast at h; exact h
  have heWS_std : (eWS : ℤ) ≤ t' * ((s : ℤ) - 2 * (r : ℤ) + 2) := by
    have hle : 4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ) ≤ 2 * ((s : ℤ) - 2 * (r : ℤ) + 2) := by
      linarith only [hs_splitZ, hr_splitZ, hr4_lbZ, hr4_oddZ]
    have hmul := mul_le_mul_of_nonneg_left hle (show 0 ≤ t' by linarith only [ht'2])
    linarith only [heWS_capZ, hmul]
  have heXW_lb1 : t' * (rr + g + 4 * d + t' - 4) ≤ (eXW : ℤ) := by
    have h1 : t' * ((K : ℤ) - ((s : ℤ) - 2 * (r : ℤ) + 2)) ≤ (eXW : ℤ) := by linarith only [heW_lbZ, heWS_std]
    have hid : (K : ℤ) - ((s : ℤ) - 2 * (r : ℤ) + 2) = rr + g + 4 * d + t' - 4 := by
      rw [hK_eq, hs_rg, hr_rg]; ring
    rwa [hid] at h1
  have hDS_rg : (rr + g) * (B2 - g + t') - 2 * d * d + d + t' * (rr + g + 4 * d + t' - 4) ≤ 0 := by
    have h1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
      linarith only [heX_ubZ, hDSZ]
    have hid : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) - ((r : ℤ) * (K : ℤ) + d) =
        (rr + g) * (B2 - g + t') - 2 * d * d + d := by
      rw [hq_eq, hK_eq, hr_rg]; ring
    linarith only [h1, hid, heXW_lb1]
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by exact_mod_cast hMantel
  have hM_comb : 2 * (K : ℤ) * (s : ℤ) - (s : ℤ) * (s : ℤ) + 2 * t' * (K : ℤ) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d + 4 * t' * ((s : ℤ) - 2 * (r : ℤ) + 2) := by
    linarith only [hMantelZ, heX_ubZ, heW_lbZ, heWS_std]
  have heXW_lb2 : t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ))) ≤ 2 * (eXW : ℤ) := by
    linarith only [heW_lbZ, heWS_capZ]
  have hDS2 : 4 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r : ℤ) - d) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ))) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    rw [hq_eq] at hDSZ; linarith only [heX_ubZ, hDSZ, heXW_lb2]
  have hM2 : 2 * (K : ℤ) * (s : ℤ) - (s : ℤ) ^ 2 + 2 * t' * (K : ℤ) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d + 2 * t' * (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ)) := by
    have hsq : (s : ℤ) ^ 2 = (s : ℤ) * (s : ℤ) := sq (s : ℤ)
    rw [hsq]; linarith only [hMantelZ, heX_ubZ, heW_lbZ, heWS_capZ]
  have hmd_leZ : (minDwG : ℤ) ≤ t' := by
    have h := Int.ofNat_le.mpr hminDwG_le; rwa [ht_cast] at h
  have hmd_mul : g * (minDwG : ℤ) ≤ 2 * t' := by
    have h1 := Int.ofNat_le.mpr hminDwG_mul; push_cast at h1
    rw [Int.ofNat_sub (le_of_lt hr2_gt_2d)] at h1; push_cast at h1; rw [hd_cast] at h1
    have h2 := Int.ofNat_le.mpr heWS2_ub; push_cast at h2; rw [ht_cast] at h2
    linarith only [h1, h2]
  have hmd_bal : (al : ℤ) + 2 * (t' - (minDwG : ℤ)) ≤ 6 - 2 * d := by
    have h := Int.ofNat_le.mpr hminDwG_bal; push_cast at h
    rw [Int.ofNat_sub hminDwG_le, ht_cast, hslack_cast] at h; exact h
  have hmd_r3 : 2 * rr + (al : ℤ) + 4 * (t' - (minDwG : ℤ)) ≤ 12 - 4 * d := by
    have h := Int.ofNat_le.mpr hminDwG_r3; push_cast at h
    rw [Int.ofNat_sub hminDwG_le, ht_cast, hslack_cast, hr_sub_cast] at h; linarith only [h]
  have heXS_sZ : (eXS2 : ℤ) + (eXS_mid : ℤ) + (eXS_nonR2_ends : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
  have hnonR2_dsZ : 2 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ) - d) ≤ (eXS_nonR2_ends : ℤ) := by
    have h := Int.ofNat_le.mpr hnonR2_ds; push_cast at h; rw [hr_sub_cast, hd_cast, hq_eq] at h; linarith only [h]
  have hnonR2_lbZ : 2 * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eXS_nonR2_ends : ℤ) := by
    have h := Int.ofNat_le.mpr hnonR2_lb; push_cast at h; rwa [hr_sub_cast] at h
  have heXS2_Z : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) + (R3L : ℤ) ≤
      2 * (eXS2 : ℤ) + 4 * t' + (g + 2 * d) * (6 - 2 * d) := by
    have h := Int.ofNat_le.mpr heXS2_bal; push_cast at h; rw [ht_cast, hslack_cast] at h
    have h2 := Int.ofNat_le.mpr heWS2_ub; push_cast at h2; rw [ht_cast] at h2
    have hr2g : (r2 : ℤ) = g + 2 * d := by ring
    have hkd : (k : ℤ) = (K : ℤ) + d := by ring
    rw [hr2g, hkd] at h; linarith only [h, h2]
  have hM3_Z : 2 * (r3 : ℤ) * ((K : ℤ) - t' - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
      2 * (eXS_mid : ℤ) + (R3L : ℤ) := by
    have h := Int.ofNat_le.mpr hM3; push_cast at h; rw [ht_cast] at h; linarith only [h]
  have hBM : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) - 4 * t' -
      (g + 2 * d) * (6 - 2 * d) + 2 * (r3 : ℤ) * ((K : ℤ) - t' - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) +
      4 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ) - d) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ))) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    linarith only [heXS2_Z, hM3_Z, hnonR2_dsZ, heXS_sZ, heX_ubZ, heXW_lb2]
  have hBM_noM3 : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) - 4 * t' -
      (g + 2 * d) * (6 - 2 * d) + 4 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ) - d) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ))) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    have hR30 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
    have hmid0 : (0 : ℤ) ≤ (eXS_mid : ℤ) := by positivity
    linarith only [heXS2_Z, hR30, hmid0, hnonR2_dsZ, heXS_sZ, heX_ubZ, heXW_lb2]
  have hBM_lo : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) - 4 * t' -
      (g + 2 * d) * (6 - 2 * d) + 2 * (r3 : ℤ) * ((K : ℤ) - t' - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) +
      4 * ((r3 : ℤ) + (r4 : ℤ)) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ))) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    linarith only [heXS2_Z, hM3_Z, hnonR2_lbZ, heXS_sZ, heX_ubZ, heXW_lb2]
  have hBM_lo0 : 2 * (g + 2 * d) * ((K : ℤ) + d) + 2 * (g + 2 * d) * t' + (g + 2 * d) * (al : ℤ) - 4 * t' -
      (g + 2 * d) * (6 - 2 * d) + 4 * ((r3 : ℤ) + (r4 : ℤ)) +
      t' * (2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ))) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * d := by
    have hR30 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
    have hmid0 : (0 : ℤ) ≤ (eXS_mid : ℤ) := by positivity
    linarith only [heXS2_Z, hR30, hmid0, hnonR2_lbZ, heXS_sZ, heX_ubZ, heXW_lb2]
  have ht_caseZ : (t' = 2 ∧ 1 ≤ d) ∨ 3 ≤ t' := by
    rcases ht_case with ⟨rfl, hd1⟩ | ht4
    · left; refine ⟨by norm_num [t'], ?_⟩
      have h1 := Int.ofNat_le.mpr hd1; push_cast at h1; rw [hd_cast] at h1; exact h1
    · right; have h4 : (4 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht4
      have ht'e : t' = (t : ℤ) - 1 := rfl; linarith only [h4, ht'e]
  exact p1_t3dpos_t4plus_c3_wrap (K : ℤ) (r : ℤ) (s : ℤ) d t' g rr B2 (r3 : ℤ) (r4 : ℤ)
    (r4_sum : ℤ) (r4_odd : ℤ) (al : ℤ) (minDwG : ℤ)
    (by exact_mod_cast hK5) hd0 ht'2 ht_caseZ hg1 hrr0 hB20 hB2al (by positivity) (by positivity)
    (by positivity) hr4_oddZ hr4_lbZ (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h))
    hal_eqZ (by positivity) hmd_leZ hmd_mul hmd_bal hmd_r3 hK_eq hK_full hs_rg hs_full hr_rg hr_sub
    hDS_rg hM_comb hDS2 hM2 hBM hBM_noM3 hBM_lo hBM_lo0
private lemma p1_t2_d0_wrap_c3
    (K r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al
      u r2_w2 r3_mid r3_hit mBstar eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm : ℕ)
    (hK5 : 5 ≤ K)
    (hr2_pos : 1 ≤ r2) (hr_split : r2 + r3 + r4 = r) (hs_split : 2 * r2 + 3 * r3 + r4_sum = s)
    (hr4_zero : r4 = 0 → r4_sum = 0) (hr4_lb : 4 * r4 + r4_odd ≤ r4_sum) (hr4_odd_le : r4_odd ≤ r4)
    (hal_eq : r4_sum - 2 * r4 - r4_odd = al) (heven : (r4_sum + r4_odd) % 2 = 0)
    (hK_eq : (K : ℤ) = (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4 : ℤ) - 1)
    (hslackZ : (al : ℤ) ≤ 4)
    (hr34Z : 2 * ((r3 : ℤ) + (r4 : ℤ)) + (al : ℤ) ≤ 8)
    (heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ))
    (hDSZ : 2 * ((K : ℤ) - (r : ℤ) + 1) * (r : ℤ) ≤ (eXS2 : ℤ) + (eXS_ends : ℤ))
    (heXS_sZ : (eXS2 : ℤ) + (eXS_mid : ℤ) + (eXS_ends : ℤ) ≤ (eXS : ℤ))
    (hnonR2_dsZ : 2 * ((K : ℤ) - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eXS_ends : ℤ))
    (heW_lb : K ≤ eXW + eWS) (heXW_u : eXW + u = K)
    (heWS_midZ : 2 * (eWS : ℤ) ≤ 2 * (r3_mid : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ))
    (hr3_mid_le : r3_mid ≤ r3) (hr3_mid_hit : r3_mid ≤ r3_hit) (hr3_hit_le : r3_hit ≤ r3)
    (hr3_hit_u : r3 ≤ r3_hit + u) (hr3_hit_u1 : u ≤ 1 → r3_hit = r3)
    (hr2_w2_le : r2_w2 ≤ r2) (hr2_w2_u : r2 ≤ r2_w2 + 2 * u)
    (hmBu : (r2 : ℤ) ≤ (mBstar : ℤ) + (u : ℤ))
    (hBstar_ub : 1 ≤ mBstar → al + 2 * mBstar ≤ 6)
    (hw2_indiv1 : 1 ≤ r2_w2 → al + 2 * (r2_w2 - 1) + 2 * r3_hit ≤ 4)
    (hw2_indiv0 : al + 2 * r3_hit ≤ 4)
    (hw2_r3_1 : 1 ≤ r2_w2 → 2 * r3 + 2 * al + 4 * (r2_w2 - 1) + 2 * r3_hit ≤ 8)
    (hw2_r3_0 : 2 * r3 + 2 * al + 2 * r3_hit ≤ 8)
    (hS_R2_w2 : 2 * (r2 * r2_w2 - r2_w2) ≤ S_R2)
    (hS_R2_bs : 2 * mBstar * (mBstar - 1) ≤ S_R2)
    (hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) ^ 2 + 2 * (eWS : ℤ))
    (heXS2_Z : 2 * (r2 : ℤ) * (K : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) ≤
        2 * (eXS2 : ℤ) + 4 * (r2 : ℤ))
    (hM3Z : 2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) + 2 * ((r3 : ℤ) - (r3_mid : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
        2 * (eXS_mid : ℤ) + (R3L : ℤ))
    (hM3_nmZ : 2 * ((r3 : ℤ) - (r3_mid : ℤ)) * ((K : ℤ) - 2 * (r3 : ℤ)) - ((r3 : ℤ) - (r3_mid : ℤ)) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
        2 * (eXS_mid : ℤ) + 2 * (E_mnm : ℤ))
    (hends_degZ : 2 * (r3_mid : ℤ) * (2 * (K : ℤ) - (2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
        2 * ((r3 : ℤ) - (r3_mid : ℤ)) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
        2 * (r4 : ℤ) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) + 4 * (E_mnm : ℤ) ≤
        2 * (eXS_ends : ℤ)) :
    False := by
  have hr4_lbZ : 4 * (r4 : ℤ) + (r4_odd : ℤ) ≤ (r4_sum : ℤ) := by exact_mod_cast hr4_lb
  have hr4_oddZ : (r4_odd : ℤ) ≤ (r4 : ℤ) := by exact_mod_cast hr4_odd_le
  have hal_eqZ : (al : ℤ) = (r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ) := by
    have hle : 2 * r4 + r4_odd ≤ r4_sum := by linarith only [hr4_lb]
    have h1 : r4_sum - 2 * r4 - r4_odd + (2 * r4 + r4_odd) = r4_sum := by
      rw [Nat.sub_sub]; exact Nat.sub_add_cancel hle
    have h2 : (al : ℤ) + (2 * (r4 : ℤ) + (r4_odd : ℤ)) = (r4_sum : ℤ) := by
      rw [← hal_eq]; exact_mod_cast h1
    linarith only [h2]
  have hr_g : (r : ℤ) = (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) := by exact_mod_cast hr_split.symm
  have hs_g : (s : ℤ) = 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4_sum : ℤ) := by exact_mod_cast hs_split.symm
  have hW : (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by exact_mod_cast heW_lb
  have heu : (eXW : ℤ) = (K : ℤ) - (u : ℤ) := by
    have huZ : (eXW : ℤ) + (u : ℤ) = (K : ℤ) := by exact_mod_cast heXW_u
    linarith only [huZ]
  have h2u : 2 * (u : ℤ) ≤ 2 * (r3_mid : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ) := by
    linarith only [hW, heu, heWS_midZ]
  have hS_bs : 2 * (mBstar : ℤ) * ((mBstar : ℤ) - 1) ≤ (S_R2 : ℤ) := by
    by_cases hm : 1 ≤ mBstar
    · have h := Int.ofNat_le.mpr hS_R2_bs; push_cast [hm] at h; exact h
    · have h0 : mBstar = 0 := Nat.eq_zero_of_not_pos hm; rw [h0]; simp
  have hS_w2 : 2 * ((r2 : ℤ) * (r2_w2 : ℤ) - (r2_w2 : ℤ)) ≤ (S_R2 : ℤ) := by
    by_cases hw : 1 ≤ r2_w2
    · have hle : r2_w2 ≤ r2 * r2_w2 := Nat.le_mul_of_pos_left r2_w2 hr2_pos
      have h := Int.ofNat_le.mpr hS_R2_w2; push_cast [hle] at h; exact h
    · have h0 : r2_w2 = 0 := Nat.eq_zero_of_not_pos hw; rw [h0]; simp
  have hDS_c : 2 * ((K : ℤ) - (r : ℤ) + 1) * (r : ℤ) + ((K : ℤ) - (u : ℤ)) ≤ (r : ℤ) * (K : ℤ) := by
    have hm0 : (0 : ℤ) ≤ (eXS_mid : ℤ) := by positivity
    rw [heu] at heX_ubZ; linarith only [hDSZ, heXS_sZ, hm0, heX_ubZ]
  have hDS_mid_c : 4 * ((K : ℤ) - (r : ℤ) + 1) * (r : ℤ) + 2 * ((K : ℤ) - (u : ℤ)) +
      2 * ((r3 : ℤ) - (r3_mid : ℤ)) * ((K : ℤ) - 2 * (r3 : ℤ)) - ((r3 : ℤ) - (r3_mid : ℤ)) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
      2 * (r : ℤ) * (K : ℤ) + 2 * (E_mnm : ℤ) := by
    rw [heu] at heX_ubZ; linarith only [hDSZ, hM3_nmZ, heXS_sZ, heX_ubZ]
  have hM_c : 2 * (K : ℤ) * (s : ℤ) - (s : ℤ) ^ 2 + 2 * ((K : ℤ) - (u : ℤ)) ≤
      2 * (r : ℤ) * (K : ℤ) + (2 * (r3_mid : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ)) := by
    rw [heu] at heX_ubZ; linarith only [hMantelZ, heX_ubZ, heWS_midZ]
  have hM3_ds_c : 2 * (r2 : ℤ) * (K : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 4 * (r2 : ℤ) +
      2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) +
      4 * ((K : ℤ) - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) + 2 * ((K : ℤ) - (u : ℤ)) ≤
      2 * (r : ℤ) * (K : ℤ) := by
    have hrm : (r3_mid : ℤ) ≤ (r3 : ℤ) := by exact_mod_cast hr3_mid_le
    rw [heu] at heX_ubZ; linarith only [heXS2_Z, hM3Z, hrm, hnonR2_dsZ, heXS_sZ, heX_ubZ]
  have hM3_deg_sharp : 2 * (r2 : ℤ) * (K : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 4 * (r2 : ℤ) +
      2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) + 2 * ((r3 : ℤ) - (r3_mid : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) +
      2 * (r3_mid : ℤ) * (2 * (K : ℤ) - (2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
      2 * ((r3 : ℤ) - (r3_mid : ℤ)) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
      2 * (r4 : ℤ) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) + 4 * (E_mnm : ℤ) +
      2 * ((K : ℤ) - (u : ℤ)) ≤ 2 * (r : ℤ) * (K : ℤ) := by
    rw [heu] at heX_ubZ; linarith only [heXS2_Z, hM3Z, hends_degZ, heXS_sZ, heX_ubZ]
  have hM3_deg_c : 2 * (r2 : ℤ) * (K : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) - 4 * (r2 : ℤ) +
      2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) +
      2 * (r3_mid : ℤ) * (2 * (K : ℤ) - (2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
      2 * ((r3 : ℤ) - (r3_mid : ℤ)) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
      2 * (r4 : ℤ) * (2 * (K : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
      2 * ((K : ℤ) - (u : ℤ)) ≤ 2 * (r : ℤ) * (K : ℤ) := by
    have hrm : (r3_mid : ℤ) ≤ (r3 : ℤ) := by exact_mod_cast hr3_mid_le
    have hEm0 : (0 : ℤ) ≤ (E_mnm : ℤ) := by positivity
    linarith only [hM3_deg_sharp, hrm, hEm0]
  have hevenZ : ((r4_sum : ℤ) + (r4_odd : ℤ)) % 2 = 0 := by exact_mod_cast heven
  have hBstar_d0 : 1 ≤ (mBstar : ℤ) → (r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ) + 2 * (mBstar : ℤ) ≤ 6 := by
    intro h
    have hm1 : 1 ≤ mBstar := by exact_mod_cast h
    have h1 : (al : ℤ) + 2 * (mBstar : ℤ) ≤ 6 := by exact_mod_cast hBstar_ub hm1
    linarith only [h1, hal_eqZ]
  have hw2_i1_d0 : 1 ≤ (r2_w2 : ℤ) → (r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ) + 2 * ((r2_w2 : ℤ) - 1) + 2 * (r3_hit : ℤ) ≤ 4 := by
    intro h
    have hw1 : 1 ≤ r2_w2 := by exact_mod_cast h
    have h1 := Int.ofNat_le.mpr (hw2_indiv1 hw1); push_cast [hw1] at h1; linarith only [h1, hal_eqZ]
  have hw2_i0_d0 : (r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ) + 2 * (r3_hit : ℤ) ≤ 4 := by
    have h1 := Int.ofNat_le.mpr hw2_indiv0; push_cast at h1; linarith only [h1, hal_eqZ]
  have hw2_r1_d0 : 1 ≤ (r2_w2 : ℤ) → 2 * (r3 : ℤ) + 2 * ((r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ)) + 4 * ((r2_w2 : ℤ) - 1) + 2 * (r3_hit : ℤ) ≤ 8 := by
    intro h
    have hw1 : 1 ≤ r2_w2 := by exact_mod_cast h
    have h1 := Int.ofNat_le.mpr (hw2_r3_1 hw1); push_cast [hw1] at h1; linarith only [h1, hal_eqZ]
  have hw2_r0_d0 : 2 * (r3 : ℤ) + 2 * ((r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ)) + 2 * (r3_hit : ℤ) ≤ 8 := by
    have h1 := Int.ofNat_le.mpr hw2_r3_0; push_cast at h1; linarith only [h1, hal_eqZ]
  have hK5Z : (5 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK5
  have hq_c3 : (K : ℤ) - (r : ℤ) + 1 = (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) := by linarith only [hK_eq, hr_g]
  have hKm_c3 : (K : ℤ) - 1 - 2 * (r3 : ℤ) = (r2 : ℤ) + (r4_sum : ℤ) - (r4 : ℤ) - 2 := by linarith only [hK_eq]
  have hKm2_c3 : (K : ℤ) - 2 * (r3 : ℤ) = (r2 : ℤ) + (r4_sum : ℤ) - (r4 : ℤ) - 1 := by linarith only [hK_eq]
  rw [hq_c3, hK_eq, hr_g] at hDS_c
  rw [hq_c3, hKm2_c3, hK_eq, hr_g] at hDS_mid_c
  rw [hK_eq, hs_g, hr_g] at hM_c
  rw [hq_c3, hKm_c3, hK_eq, hr_g, hal_eqZ] at hM3_ds_c
  rw [hKm_c3, hK_eq, hr_g, hal_eqZ] at hM3_deg_c hM3_deg_sharp
  exact t2_c3_d0_kill (r2 : ℤ) (r3 : ℤ) (r4 : ℤ) (r4_sum : ℤ) (r4_odd : ℤ) (u : ℤ) (r2_w2 : ℤ)
    (r3_mid : ℤ) (r3_hit : ℤ) (mBstar : ℤ) (S_R2 : ℤ) (E_mnm : ℤ)
    (by linarith only [hK5Z, hK_eq]) (by exact_mod_cast hr2_pos) (by positivity) (by positivity) (by positivity)
    hr4_oddZ hr4_lbZ (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h)) hevenZ
    (by linarith only [hslackZ, hal_eqZ]) (by linarith only [hr34Z, hal_eqZ])
    (by positivity) h2u (by positivity) (by exact_mod_cast hr3_mid_le) (by exact_mod_cast hr3_mid_hit)
    (by exact_mod_cast hr3_hit_le) (by exact_mod_cast hr3_hit_u)
    (fun h => by exact_mod_cast hr3_hit_u1 (by exact_mod_cast h))
    (by positivity) (by exact_mod_cast hr2_w2_le) (by exact_mod_cast hr2_w2_u) (by positivity) hmBu
    hBstar_d0 hw2_i1_d0 hw2_i0_d0 hw2_r1_d0 hw2_r0_d0
    hS_w2 hS_bs (by positivity) (by positivity) hDS_c hDS_mid_c hM_c
    (by linarith only [hM3_ds_c]) (by linarith only [hM3_deg_c]) (by linarith only [hM3_deg_sharp])
lemma p1_t2_kill_c3
    (K k q r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al
      u r2_w2 r3_mid r3_hit mBstar eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm : ℕ)
    (hK5 : 5 ≤ K) (_hK25 : K ≤ 25)
    (hKk : K ≤ k) (_hr2 : 2 ≤ r) (hrq : r + q = k)
    (hr2_gt_2d : 2 * (k - K) < r2)
    (hr_split : r2 + r3 + r4 = r)
    (hs_split : 2 * r2 + 3 * r3 + r4_sum = s)
    (hr4_zero : r4 = 0 → r4_sum = 0)
    (hr4_lb : 4 * r4 + r4_odd ≤ r4_sum)
    (hr4_odd_le : r4_odd ≤ r4)
    (hal_eq : r4_sum - 2 * r4 - r4_odd = al)
    (heven : (r4_sum + r4_odd) % 2 = 0)
    (hn : k + q + s + 2 = 3 * K + 3)
    (hslack : al + 2 * (k - K) + 2 ≤ 6)
    (hr34_ub : 2 * (r - r2) + al ≤ 2 * (6 - 2 * (k - K) - 2))
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS2 + eXS_ends + 2 * (q + 1) * (k - K))
    (heXS_split : eXS2 + eXS_mid + eXS_ends ≤ eXS)
    (hnonR2_ds : 2 * (q + 1) * (r - r2) ≤ eXS_ends + 2 * (q + 1) * (k - K))
    (hnonR2_lb : 2 * (r - r2) ≤ eXS_ends)
    (heW_lb : K ≤ eXW + eWS)
    (heXW_u : eXW + u = k)
    (heWS_mid : 2 * eWS ≤ 2 * r3_mid + r4_sum - 2 * r4 + r4_odd)
    (hr3_mid_le : r3_mid ≤ r3) (hr3_mid_hit : r3_mid ≤ r3_hit) (hr3_hit_le : r3_hit ≤ r3)
    (hr3_hit_u : r3 ≤ r3_hit + u) (hr3_hit_u1 : u ≤ 1 → r3_hit = r3)
    (hr2_w2_le : r2_w2 ≤ r2) (hr2_w2_u : r2 ≤ r2_w2 + 2 * u)
    (hmBstar_u : r2 - 2 * (k - K) ≤ mBstar + u)
    (hBstar_ub : 1 ≤ mBstar → al + 2 * mBstar ≤ 6 - 2 * (k - K))
    (hw2_indiv1 : 1 ≤ r2_w2 → al + 2 * (r2_w2 - 1) + 2 * r3_hit ≤ 6 - 2 * (k - K) - 2)
    (hw2_indiv0 : al + 2 * r3_hit ≤ 6 - 2 * (k - K) - 2)
    (hw2_r3_1 : 1 ≤ r2_w2 → 2 * r3 + 2 * al + 4 * (r2_w2 - 1) + 2 * r3_hit ≤ 2 * (6 - 2 * (k - K) - 2))
    (hw2_r3_0 : 2 * r3 + 2 * al + 2 * r3_hit ≤ 2 * (6 - 2 * (k - K) - 2))
    (hS_R2_w2 : 2 * ((r2 - 2 * (k - K)) * r2_w2 - r2_w2) ≤ S_R2)
    (hS_R2_bs : 2 * mBstar * (mBstar - 1) ≤ S_R2)
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS)
    (heXS2_bal : 2 * r2 * k + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + r2 * (6 - 2 * (k - K) - 2))
    (hM3 : 2 * r3 * K ≤ 2 * eXS_mid + R3L + 2 * r3_mid + 4 * r3 * r3 + r3 * (r4_sum + r4_odd))
    (hM3_nonmid : 2 * (r3 - r3_mid) * K ≤ 2 * eXS_mid + 2 * E_mnm + 4 * (r3 - r3_mid) * r3 + (r3 - r3_mid) * (r4_sum + r4_odd))
    (hends_deg : (r3 + r4) * (2 * K + r4_odd) + 2 * r3_mid * (r2 - 2 * (k - K)) + 2 * E_mnm ≤
        eXS_ends + (r3 + r4) * (2 * r2 + 2 * r3 + r4_sum)) :
    False := by
  by_cases hd0 : k = K
  · subst hd0
    have hr2_pos : 1 ≤ r2 := by clear * - hr2_gt_2d; omega
    have hr_sub_cast : ((r - r2 : ℕ) : ℤ) = (r3 : ℤ) + (r4 : ℤ) := by
      have : r - r2 = r3 + r4 := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
      exact_mod_cast this
    have hr_splitZ : (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) = (r : ℤ) := by exact_mod_cast hr_split
    have hs_splitZ : 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4_sum : ℤ) = (s : ℤ) := by exact_mod_cast hs_split
    have hrqZ : (r : ℤ) + (q : ℤ) = (k : ℤ) := by exact_mod_cast hrq
    have hnZ : (k : ℤ) + (q : ℤ) + (s : ℤ) + 2 = 3 * (k : ℤ) + 3 := by exact_mod_cast hn
    have hK_eq : (k : ℤ) = (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4 : ℤ) - 1 := by
      linarith only [hnZ, hrqZ, hs_splitZ, hr_splitZ]
    have hq_eq : (q : ℤ) = (k : ℤ) - (r : ℤ) := by linarith only [hrqZ]
    have hslackZ : (al : ℤ) ≤ 4 := by
      have h := Int.ofNat_le.mpr (by simpa [Nat.sub_self] using hslack : al + 2 ≤ 6); push_cast at h; linarith only [h]
    have hr34Z : 2 * ((r3 : ℤ) + (r4 : ℤ)) + (al : ℤ) ≤ 8 := by
      have h := Int.ofNat_le.mpr (by simpa [Nat.sub_self] using hr34_ub : 2 * (r - r2) + al ≤ 8)
      push_cast at h; rwa [hr_sub_cast] at h
    have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (k : ℤ) := by
      have h := Int.ofNat_le.mpr (by simpa [Nat.sub_self] using heX_ub : eXS + eXW ≤ r * k); exact_mod_cast h
    have hDSZ : 2 * ((k : ℤ) - (r : ℤ) + 1) * (r : ℤ) ≤ (eXS2 : ℤ) + (eXS_ends : ℤ) := by
      have h := Int.ofNat_le.mpr (by simpa [Nat.sub_self] using hDS : 2 * (q + 1) * r ≤ eXS2 + eXS_ends)
      push_cast at h; rwa [hq_eq] at h
    have heXS_sZ : (eXS2 : ℤ) + (eXS_mid : ℤ) + (eXS_ends : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
    have hnonR2_dsZ : 2 * ((k : ℤ) - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eXS_ends : ℤ) := by
      have h := Int.ofNat_le.mpr (by simpa [Nat.sub_self] using hnonR2_ds : 2 * (q + 1) * (r - r2) ≤ eXS_ends)
      push_cast at h; rwa [hr_sub_cast, hq_eq] at h
    have heWS_midZ : 2 * (eWS : ℤ) ≤ 2 * (r3_mid : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ) := by
      have h := Int.ofNat_le.mpr heWS_mid; push_cast at h
      have hle : 2 * r4 ≤ 2 * r3_mid + r4_sum := by linarith only [hr4_lb]
      rw [Int.ofNat_sub hle] at h; push_cast at h; exact h
    have hmBu : (r2 : ℤ) ≤ (mBstar : ℤ) + (u : ℤ) := by
      exact_mod_cast (by simpa [Nat.sub_self] using hmBstar_u : r2 ≤ mBstar + u)
    have hMantelZ : 2 * (k : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) ^ 2 + 2 * (eWS : ℤ) := by
      have h : 2 * (k : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by exact_mod_cast hMantel
      rw [sq]; exact h
    have heXS2_Z : 2 * (r2 : ℤ) * (k : ℤ) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) ≤
        2 * (eXS2 : ℤ) + 4 * (r2 : ℤ) := by
      have h := Int.ofNat_le.mpr (by simpa [Nat.sub_self] using heXS2_bal : 2 * r2 * k + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + r2 * 4)
      push_cast at h; linarith only [h]
    have hM3Z : 2 * (r3 : ℤ) * ((k : ℤ) - 1 - 2 * (r3 : ℤ)) + 2 * ((r3 : ℤ) - (r3_mid : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
        2 * (eXS_mid : ℤ) + (R3L : ℤ) := by
      have h := Int.ofNat_le.mpr hM3; push_cast at h; linarith only [h]
    have hM3_nmZ : 2 * ((r3 : ℤ) - (r3_mid : ℤ)) * ((k : ℤ) - 2 * (r3 : ℤ)) - ((r3 : ℤ) - (r3_mid : ℤ)) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
        2 * (eXS_mid : ℤ) + 2 * (E_mnm : ℤ) := by
      have h := Int.ofNat_le.mpr hM3_nonmid; push_cast [hr3_mid_le] at h; linarith only [h]
    have hends_degZ : 2 * (r3_mid : ℤ) * (2 * (k : ℤ) - (2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
        2 * ((r3 : ℤ) - (r3_mid : ℤ)) * (2 * (k : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) +
        2 * (r4 : ℤ) * (2 * (k : ℤ) - (2 * (r2 : ℤ) + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4_odd : ℤ))) + 4 * (E_mnm : ℤ) ≤
        2 * (eXS_ends : ℤ) := by
      have h := p1_t2_hends_cast k k r2 r3 r4 r4_sum r4_odd r3_mid eXS_ends E_mnm le_rfl hr2_gt_2d hr4_lb hr3_mid_le hends_deg
      linarith only [h]
    exact p1_t2_d0_wrap_c3 k r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al
      u r2_w2 r3_mid r3_hit mBstar eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm
      hK5 hr2_pos hr_split hs_split hr4_zero hr4_lb hr4_odd_le hal_eq heven hK_eq hslackZ hr34Z
      heX_ubZ hDSZ heXS_sZ hnonR2_dsZ heW_lb heXW_u heWS_midZ hr3_mid_le hr3_mid_hit hr3_hit_le
      hr3_hit_u hr3_hit_u1 hr2_w2_le hr2_w2_u hmBu
      (fun hm => by simpa [Nat.sub_self] using hBstar_ub hm)
      (fun hw => by simpa [Nat.sub_self] using hw2_indiv1 hw)
      (by simpa [Nat.sub_self] using hw2_indiv0)
      (fun hw => by simpa [Nat.sub_self] using hw2_r3_1 hw)
      (by simpa [Nat.sub_self] using hw2_r3_0)
      (by simpa [Nat.sub_self] using hS_R2_w2) hS_R2_bs hMantelZ heXS2_Z hM3Z hM3_nmZ hends_degZ
  · have hlt : K < k := lt_of_le_of_ne hKk (Ne.symm hd0)
    have hd_cast : ((k - K : ℕ) : ℤ) = (k : ℤ) - (K : ℤ) := Int.ofNat_sub hKk
    have hr_sub_cast : ((r - r2 : ℕ) : ℤ) = (r3 : ℤ) + (r4 : ℤ) := by
      have : r - r2 = r3 + r4 := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
      exact_mod_cast this
    have hslack_le : 2 * (k - K) + 2 ≤ 6 := by linarith only [hslack]
    have hslack_cast : ((6 - 2 * (k - K) - 2 : ℕ) : ℤ) = 4 - 2 * ((k : ℤ) - (K : ℤ)) := by
      have hsub1 : 2 * (k - K) ≤ 6 := by linarith only [hslack_le]
      have hsub2 : 2 ≤ 6 - 2 * (k - K) := by omega
      rw [Int.ofNat_sub hsub2, Int.ofNat_sub hsub1]; push_cast; rw [hd_cast]; ring
    set d : ℤ := (k : ℤ) - (K : ℤ)
    set g : ℤ := (r2 : ℤ) - 2 * d
    have hg1 : 1 ≤ g := by
      have h := Int.ofNat_lt.mpr hr2_gt_2d; push_cast at h; rw [hd_cast] at h; linarith only [h]
    have hr_splitZ : (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) = (r : ℤ) := by exact_mod_cast hr_split
    have hs_splitZ : 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4_sum : ℤ) = (s : ℤ) := by exact_mod_cast hs_split
    have hrqZ : (r : ℤ) + (q : ℤ) = (k : ℤ) := by exact_mod_cast hrq
    have hnZ : (k : ℤ) + (q : ℤ) + (s : ℤ) + 2 = 3 * (K : ℤ) + 3 := by exact_mod_cast hn
    have hr4_lbZ : 4 * (r4 : ℤ) + (r4_odd : ℤ) ≤ (r4_sum : ℤ) := by exact_mod_cast hr4_lb
    have hr4_oddZ : (r4_odd : ℤ) ≤ (r4 : ℤ) := by exact_mod_cast hr4_odd_le
    have hal_eqZ : (al : ℤ) = (r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ) := by
      have hle : 2 * r4 + r4_odd ≤ r4_sum := by linarith only [hr4_lb]
      have h1 : r4_sum - 2 * r4 - r4_odd + (2 * r4 + r4_odd) = r4_sum := by
        rw [Nat.sub_sub]; exact Nat.sub_add_cancel hle
      have h2 : (al : ℤ) + (2 * (r4 : ℤ) + (r4_odd : ℤ)) = (r4_sum : ℤ) := by
        rw [← hal_eq]; exact_mod_cast h1
      linarith only [h2]
    have hK_eq : (K : ℤ) = g + 2 * (r3 : ℤ) + (r4_sum : ℤ) - (r4 : ℤ) + 4 * d - 1 := by
      linarith only [hnZ, hrqZ, hs_splitZ, hr_splitZ]
    have hq_eq : (q : ℤ) = (K : ℤ) + d - (r : ℤ) := by linarith only [hrqZ]
    have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
      have h := Int.ofNat_le.mpr heX_ub; push_cast at h; rwa [hd_cast] at h
    have heXS_sZ : (eXS2 : ℤ) + (eXS_mid : ℤ) + (eXS_ends : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
    have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
      have h := Int.ofNat_le.mpr hDS; push_cast at h; rw [hd_cast] at h
      have hm0 : (0 : ℤ) ≤ (eXS_mid : ℤ) := by positivity
      linarith only [h, heXS_sZ, hm0]
    have hnonR2_dsZ : 2 * ((K : ℤ) + d - (r : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ) - d) ≤ (eXS_ends : ℤ) := by
      have h := Int.ofNat_le.mpr hnonR2_ds; push_cast at h; rw [hr_sub_cast, hd_cast, hq_eq] at h; linarith only [h]
    have hnonR2_lbZ : 2 * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eXS_ends : ℤ) := by
      have h := Int.ofNat_le.mpr hnonR2_lb; push_cast at h; rwa [hr_sub_cast] at h
    have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) ^ 2 + 2 * (eWS : ℤ) := by
      have h : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by exact_mod_cast hMantel
      rw [sq]; exact h
    have heWS_midZ : 2 * (eWS : ℤ) ≤ 2 * (r3_mid : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ) := by
      have h := Int.ofNat_le.mpr heWS_mid; push_cast at h
      have hle : 2 * r4 ≤ 2 * r3_mid + r4_sum := by linarith only [hr4_lb]
      rw [Int.ofNat_sub hle] at h; push_cast at h; exact h
    have heXS2_Z : 2 * (r2 : ℤ) * ((K : ℤ) + d) + (r2 : ℤ) * (al : ℤ) + (S_R2 : ℤ) + (R3L : ℤ) ≤
        2 * (eXS2 : ℤ) + (r2 : ℤ) * (4 - 2 * d) := by
      have h := Int.ofNat_le.mpr heXS2_bal; push_cast at h
      rw [hslack_cast, show (k : ℤ) = (K : ℤ) + d by linarith] at h; exact h
    have hM3Z : 2 * (r3 : ℤ) * ((K : ℤ) - 1 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
        2 * (eXS_mid : ℤ) + (R3L : ℤ) := by
      have h := Int.ofNat_le.mpr hM3; push_cast at h
      have hrm : (r3_mid : ℤ) ≤ (r3 : ℤ) := by exact_mod_cast hr3_mid_le
      linarith only [h, hrm]
    have hends_degZ := p1_t2_hends_cast K k r2 r3 r4 r4_sum r4_odd r3_mid eXS_ends E_mnm hKk hr2_gt_2d hr4_lb hr3_mid_le hends_deg
    have hslackZ : (al : ℤ) ≤ 4 - 2 * d := by
      have h := Int.ofNat_le.mpr hslack; push_cast at h; rw [hd_cast] at h; linarith only [h]
    have hr34Z : 2 * ((r3 : ℤ) + (r4 : ℤ)) + (al : ℤ) ≤ 8 - 4 * d := by
      have h := Int.ofNat_le.mpr hr34_ub; push_cast at h; rw [hr_sub_cast, hslack_cast] at h; linarith only [h]
    have h1 : 1 ≤ k - K := Nat.sub_pos_of_lt hlt
    have h2 : k - K ≤ 2 := by linarith only [hslack]
    have hd_nat : k - K = 1 ∨ k - K = 2 :=
      (Nat.le_iff_lt_or_eq.mp h2).imp (fun h => Nat.le_antisymm (Nat.lt_succ_iff.mp h) h1) id
    have hd_cases : d = 1 ∨ d = 2 :=
      hd_nat.imp (fun h => by rw [← hd_cast, h]; rfl) (fun h => by rw [← hd_cast, h]; rfl)
    exact p1_t2_easy_dpos_wrap 3 (K : ℤ) d g (q : ℤ) (r : ℤ) (s : ℤ) (r2 : ℤ) (r3 : ℤ) (r4 : ℤ)
      (r4_sum : ℤ) (r4_odd : ℤ) (al : ℤ) (r3_mid : ℤ)
      (eXS : ℤ) (eXW : ℤ) (eWS : ℤ) (eXS2 : ℤ) (eXS_mid : ℤ) (eXS_ends : ℤ) (R3L : ℤ) (S_R2 : ℤ) (E_mnm : ℤ)
      (Or.inl ⟨rfl, by exact_mod_cast hK5, hd_cases⟩) hg1 (by positivity) (by positivity) (by positivity)
      hr4_oddZ hr4_lbZ (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h)) hal_eqZ
      (by linarith) hr_splitZ.symm hs_splitZ.symm hq_eq (by linarith only [hK_eq]) (by linarith only [hslackZ])
      (by linarith only [hr34Z]) heX_ubZ hDSZ heXS_sZ hnonR2_lbZ
      (by exact_mod_cast heW_lb) heWS_midZ (by positivity) (by exact_mod_cast hr3_mid_le)
      (by positivity) (by positivity) (by positivity) (by positivity)
      hMantelZ (by linarith only [heXS2_Z]) hM3Z hends_degZ
private lemma t3_d0_filter_c3_le8
    (K r2 r3 r4 r4s r4o eXW eWS2 md S_R2 : ℤ)
    (hK5 : 5 ≤ K) (hr21 : 1 ≤ r2) (hr30 : 0 ≤ r3) (hr40 : 0 ≤ r4)
    (hr4o0 : 0 ≤ r4o) (hr4ole : r4o ≤ r4) (hr4_lb : 4 * r4 + r4o ≤ r4s)
    (hr4_z : r4 = 0 → r4s = 0) (heven : (r4s + r4o) % 2 = 0)
    (hK_eq : K = r2 + 2 * r3 + r4s - r4)
    (heXW_ub : eXW ≤ 2 * K)
    (heXW_lb : 2 * K - (4 + 2 * r3 + r4s - 2 * r4 + r4o) ≤ eXW)
    (heWS2_4 : eWS2 ≤ 4)
    (hmd0 : 0 ≤ md) (hmd2 : md ≤ 2)
    (hmd_bal : (r4s - 2 * r4 - r4o) + 2 * (2 - md) ≤ 6)
    (hmd_r3 : 2 * (r3 + r4) + (r4s - 2 * r4 - r4o) + 4 * (2 - md) ≤ 12)
    (hS0 : 0 ≤ S_R2)
    (hsloss : 2 * S_R2 + r2 * (2 * r3 + 2 * (r4s - 2 * r4 - r4o) + 8) ≤ 12 * r2 + 4 * eWS2)
    (hDS : 2 * (r3 + r4s - 2 * r4 + 1) * (r2 + r3 + r4) + eXW ≤ (r2 + r3 + r4) * K)
    (hBM : 2 * r2 * K + 4 * r2 + r2 * (r4s - 2 * r4 - r4o) + S_R2 - 2 * eWS2 - 6 * r2 +
        2 * r3 * (K - 2 - 2 * r3) - r3 * (r4s + r4o) +
        4 * (r3 + r4s - 2 * r4 + 1) * (r3 + r4) + 2 * eXW ≤ 2 * (r2 + r3 + r4) * K)
    (hBM0 : 2 * r2 * K + 4 * r2 + r2 * (r4s - 2 * r4 - r4o) + S_R2 - 2 * eWS2 - 6 * r2 +
        4 * (r3 + r4s - 2 * r4 + 1) * (r3 + r4) + 2 * eXW ≤ 2 * (r2 + r3 + r4) * K) :
    K ≤ 8 := by
  subst hK_eq
  have hS_cap : r2 * (2 * r3 + 2 * (r4s - 2 * r4 - r4o) - 4) ≤ 4 * eWS2 := by linarith only [hsloss, hS0]
  have hr4_eq0 : r4 = 0 := by
    by_contra hne
    have hr4_c : r4 = 1 ∨ r4 = 2 ∨ r4 = 3 := by omega
    rcases hr4_c with rfl | rfl | rfl
    · have hr4o_c : r4o = 0 ∨ r4o = 1 := by omega
      rcases hr4o_c with rfl | rfl
      · have hr4s_c : r4s = 4 ∨ r4s = 6 ∨ r4s = 8 := by omega
        rcases hr4s_c with rfl | rfl | rfl
        · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl | rfl
          · nlinarith only [hBM0, hr21, hK5, heXW_lb, heWS2_4, hS0]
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
      · have hr4s_c : r4s = 5 ∨ r4s = 7 ∨ r4s = 9 := by omega
        rcases hr4s_c with rfl | rfl | rfl
        · have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 ∨ r3 = 3 ∨ r3 = 4 := by omega
          rcases hr3_c with rfl | rfl | rfl | rfl | rfl
          · nlinarith only [hBM0, hr21, heXW_lb, heWS2_4, hS0]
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
    · have hr2_ub : r2 ≤ 4 := by nlinarith only [hS_cap, heWS2_4, hr30, hr4_lb, hr4ole]
      nlinarith only [hDS, hBM0, hr21, hr2_ub, hr30, hr4o0, hr4ole, hr4_lb, hmd_bal, hmd_r3, hmd2, heXW_lb, heXW_ub, heWS2_4, hS0]
    · have hr2_ub : r2 ≤ 2 := by nlinarith only [hS_cap, heWS2_4, hr30, hr4_lb, hr4ole]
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
  have hr3_c : r3 = 0 ∨ r3 = 1 ∨ r3 = 2 := by omega
  rcases hr3_c with rfl | rfl | rfl
  · by_contra! hK9; linarith only [hBM0, heXW_lb, heWS2_4, hS0, hK9]
  · by_contra! hK9; have hr2_ge7 : 7 ≤ r2 := by omega
    ring_nf at hBM heXW_lb; linarith only [hBM, heXW_lb, heWS2_4, hS0, hr2_ge7]
  · by_contra! hK9; have hr2_ge5 : 5 ≤ r2 := by omega
    ring_nf at hBM heXW_lb; linarith only [hBM, heXW_lb, heWS2_4, hS0, hr2_ge5]
private lemma t3_d0_ge9_nat_kill
    (K q r s r2 r3 r4 r4_sum r4_odd al eXS eXW eWS eWS2 eXS2 eXS_mid eXS_ends R3L S_R2 md : ℕ)
    (hK5 : 5 ≤ K) (hK9 : 9 ≤ K) (hr2_pos : 1 ≤ r2) (hrq : r + q = K)
    (hr_split : r2 + r3 + r4 = r) (hs_split : 2 * r2 + 3 * r3 + r4_sum = s)
    (hr4_zero : r4 = 0 → r4_sum = 0) (hr4_lb : 4 * r4 + r4_odd ≤ r4_sum) (hr4_odd_le : r4_odd ≤ r4)
    (hal_eq : r4_sum - 2 * r4 - r4_odd = al) (heven : (r4_sum + r4_odd) % 2 = 0)
    (hn : K + q + s + 3 = 3 * K + 3) (heXW_ub : eXW ≤ 2 * K)
    (heX_ub : eXS + eXW ≤ r * K) (hDS : 2 * (q + 1) * r ≤ eXS)
    (heXS_split : eXS2 + eXS_mid + eXS_ends ≤ eXS)
    (hnonR2_ds : 2 * (q + 1) * (r3 + r4) ≤ eXS_ends)
    (heW_lb : 2 * K ≤ eXW + eWS)
    (heWS_cap : 2 * eWS ≤ 2 * (4 + 2 * r3 + r4_sum - 2 * r4 + r4_odd))
    (heWS2_ub : eWS2 ≤ 4) (hmd2 : md ≤ 2)
    (hmd_bal : al + 2 * (2 - md) ≤ 6) (hmd_r3 : 2 * (r3 + r4) + al + 4 * (2 - md) ≤ 12)
    (hsloss : 2 * S_R2 + r2 * (2 * r3 + 2 * al + 8) ≤ 12 * r2 + 4 * eWS2)
    (heXS2_bal : 2 * r2 * K + 4 * r2 + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + 2 * eWS2 + 6 * r2)
    (hM3_all : 2 * r3 * K ≤ 2 * eXS_mid + R3L + 4 * r3 + 4 * r3 * r3 + r3 * (r4_sum + r4_odd)) :
    False := by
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
    have h2 : (r : ℤ) + (q : ℤ) = (K : ℤ) := by exact_mod_cast hrq
    have h3 : (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) = (r : ℤ) := by exact_mod_cast hr_split
    have h4 : 2 * (r2 : ℤ) + 3 * (r3 : ℤ) + (r4_sum : ℤ) = (s : ℤ) := by exact_mod_cast hs_split
    have h5 : (K : ℤ) + (q : ℤ) + (s : ℤ) + 3 = 3 * (K : ℤ) + 3 := by exact_mod_cast hn
    linarith only [h2, h3, h4, h5]
  have hq_eq : (q : ℤ) + 1 = (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + 1 := by
    have h2 : (r : ℤ) + (q : ℤ) = (K : ℤ) := by exact_mod_cast hrq
    have h3 : (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) = (r : ℤ) := by exact_mod_cast hr_split
    linarith only [h2, h3, hK_eq]
  have hr_eq : (r : ℤ) = (r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ) := by exact_mod_cast hr_split.symm
  have heXW_lb : 2 * (K : ℤ) - (4 + 2 * (r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + (r4_odd : ℤ)) ≤ (eXW : ℤ) := by
    have h1 : 2 * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by exact_mod_cast heW_lb
    have h2 := Int.ofNat_le.mpr heWS_cap; push_cast at h2
    have hle : 2 * r4 ≤ 4 + 2 * r3 + r4_sum := by linarith only [hr4_lb]
    rw [Int.ofNat_sub hle] at h2; push_cast at h2; linarith only [h1, h2]
  have hmd_balZ : ((r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ)) + 2 * (2 - (md : ℤ)) ≤ 6 := by
    have h := Int.ofNat_le.mpr hmd_bal; push_cast [hmd2] at h; linarith only [h, hal_eqZ]
  have hmd_r3Z : 2 * ((r3 : ℤ) + (r4 : ℤ)) + ((r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ)) + 4 * (2 - (md : ℤ)) ≤ 12 := by
    have h := Int.ofNat_le.mpr hmd_r3; push_cast [hmd2] at h; linarith only [h, hal_eqZ]
  have hslossZ : 2 * (S_R2 : ℤ) + (r2 : ℤ) * (2 * (r3 : ℤ) + 2 * ((r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ)) + 8) ≤
      12 * (r2 : ℤ) + 4 * (eWS2 : ℤ) := by
    have h := Int.ofNat_le.mpr hsloss; push_cast at h; rw [hal_eqZ] at h; linarith only [h]
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) := by exact_mod_cast heX_ub
  have hDSZ : 2 * ((r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + 1) * ((r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ)) + (eXW : ℤ) ≤
      ((r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ)) * (K : ℤ) := by
    have h := Int.ofNat_le.mpr hDS; push_cast at h; rw [hq_eq, hr_eq] at h; rw [hr_eq] at heX_ubZ
    linarith only [h, heX_ubZ]
  have heXS_sZ : (eXS2 : ℤ) + (eXS_mid : ℤ) + (eXS_ends : ℤ) ≤ (eXS : ℤ) := by exact_mod_cast heXS_split
  have hnonR2Z : 2 * ((r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) ≤ (eXS_ends : ℤ) := by
    have h := Int.ofNat_le.mpr hnonR2_ds; push_cast at h; rwa [hq_eq] at h
  have heXS2_Z : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * ((r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ)) +
      (S_R2 : ℤ) + (R3L : ℤ) ≤ 2 * (eXS2 : ℤ) + 2 * (eWS2 : ℤ) + 6 * (r2 : ℤ) := by
    have h := Int.ofNat_le.mpr heXS2_bal; push_cast at h; rw [hal_eqZ] at h; linarith only [h]
  have hM3_Z : 2 * (r3 : ℤ) * ((K : ℤ) - 2 - 2 * (r3 : ℤ)) - (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) ≤
      2 * (eXS_mid : ℤ) + (R3L : ℤ) := by
    have h := Int.ofNat_le.mpr hM3_all; push_cast at h; linarith only [h]
  have hBM : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * ((r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ)) +
      (S_R2 : ℤ) - 2 * (eWS2 : ℤ) - 6 * (r2 : ℤ) + 2 * (r3 : ℤ) * ((K : ℤ) - 2 - 2 * (r3 : ℤ)) -
      (r3 : ℤ) * ((r4_sum : ℤ) + (r4_odd : ℤ)) + 4 * ((r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) +
      2 * (eXW : ℤ) ≤ 2 * ((r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ)) * (K : ℤ) := by
    rw [hr_eq] at heX_ubZ; linarith only [heXS2_Z, hM3_Z, hnonR2Z, heXS_sZ, heX_ubZ]
  have hBM0 : 2 * (r2 : ℤ) * (K : ℤ) + 4 * (r2 : ℤ) + (r2 : ℤ) * ((r4_sum : ℤ) - 2 * (r4 : ℤ) - (r4_odd : ℤ)) +
      (S_R2 : ℤ) - 2 * (eWS2 : ℤ) - 6 * (r2 : ℤ) +
      4 * ((r3 : ℤ) + (r4_sum : ℤ) - 2 * (r4 : ℤ) + 1) * ((r3 : ℤ) + (r4 : ℤ)) +
      2 * (eXW : ℤ) ≤ 2 * ((r2 : ℤ) + (r3 : ℤ) + (r4 : ℤ)) * (K : ℤ) := by
    have hR30 : (0 : ℤ) ≤ (R3L : ℤ) := by positivity
    have hm0 : (0 : ℤ) ≤ (eXS_mid : ℤ) := by positivity
    rw [hr_eq] at heX_ubZ; linarith only [heXS2_Z, hR30, hm0, hnonR2Z, heXS_sZ, heX_ubZ]
  have hK_le8 := t3_d0_filter_c3_le8 (K : ℤ) (r2 : ℤ) (r3 : ℤ) (r4 : ℤ) (r4_sum : ℤ) (r4_odd : ℤ)
    (eXW : ℤ) (eWS2 : ℤ) (md : ℤ) (S_R2 : ℤ)
    (by exact_mod_cast hK5) (by exact_mod_cast hr2_pos) (by positivity) (by positivity)
    (by positivity) hr4_oddZ hr4_lbZ (fun h => by exact_mod_cast hr4_zero (by exact_mod_cast h))
    (by exact_mod_cast heven) hK_eq (by exact_mod_cast heXW_ub) heXW_lb (by exact_mod_cast heWS2_ub)
    (by positivity) (by exact_mod_cast hmd2) hmd_balZ hmd_r3Z (by positivity) hslossZ hDSZ hBM hBM0
  have hK9Z : (9 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK9
  omega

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
private lemma cycNext_inj {c i j : ℕ} (hc : 1 ≤ c) (hi : i < c) (hj : j < c)
    (h : cycNext c i = cycNext c j) : i = j := by
  have h1 := cycPrev_cycNext hc hi
  have h2 := cycPrev_cycNext hc hj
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
private theorem mantel_triangleFree [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (S : Finset V) :
    2 * ∑ u ∈ S, (G.neighborFinset u ∩ S).card ≤ S.card * S.card := by
  let d : V → ℕ := fun u => (G.neighborFinset u ∩ S).card
  have hpair : ∀ u ∈ S, ∀ v ∈ G.neighborFinset u ∩ S, d u + d v ≤ S.card := by
    intro u _ v hv
    have huv : G.Adj u v := (G.mem_neighborFinset u v).mp (mem_inter.mp hv).1
    have hdisj : Disjoint (G.neighborFinset u ∩ S) (G.neighborFinset v ∩ S) := by
      rw [Finset.disjoint_left]
      intro z hzu hzv
      have huz := (G.mem_neighborFinset u z).mp (mem_inter.mp hzu).1
      have hvz := (G.mem_neighborFinset v z).mp (mem_inter.mp hzv).1
      exact isIndepSet_neighborSet_of_triangleFree G htri u huv huz hvz.ne hvz
    have hsub : (G.neighborFinset u ∩ S) ∪ (G.neighborFinset v ∩ S) ⊆ S :=
      union_subset inter_subset_right inter_subset_right
    have hc := card_le_card hsub
    rwa [card_union_of_disjoint hdisj] at hc
  have hsum_le : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (d u + d v) ≤
      S.card * ∑ u ∈ S, d u := by
    calc ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (d u + d v)
        ≤ ∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, S.card :=
          sum_le_sum fun u hu => sum_le_sum fun v hv => hpair u hu v hv
      _ = ∑ u ∈ S, d u * S.card := by
          refine sum_congr rfl fun u _ => ?_
          rw [sum_const, smul_eq_mul]
      _ = S.card * ∑ u ∈ S, d u := by
          rw [mul_sum]; refine sum_congr rfl fun u _ => mul_comm _ _
  have hleft1 : ∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, d u = ∑ u ∈ S, d u * d u := by
    refine sum_congr rfl fun u _ => ?_
    rw [sum_const, smul_eq_mul]
  have hleft2 : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, d v = ∑ u ∈ S, d u * d u := by
    have h1 : ∀ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, d v =
        ∑ v ∈ S, if G.Adj u v then d v else 0 := by
      intro u _
      rw [← sum_filter]
      congr 1; ext v
      simp [mem_inter, G.mem_neighborFinset, and_comm]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun v _ => ?_
    have h2 : (∑ u ∈ S, if G.Adj u v then d v else 0) =
        ∑ _u ∈ G.neighborFinset v ∩ S, d v := by
      rw [← sum_filter]
      congr 1; ext u
      simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [h2, sum_const, smul_eq_mul]
  have hsq_le : 2 * ∑ u ∈ S, d u * d u ≤ S.card * ∑ u ∈ S, d u := by
    have hsplit : ∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, (d u + d v) =
        (∑ u ∈ S, ∑ _v ∈ G.neighborFinset u ∩ S, d u) +
        (∑ u ∈ S, ∑ v ∈ G.neighborFinset u ∩ S, d v) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun u _ => sum_add_distrib
    omega
  have hcsZ : (∑ u ∈ S, (d u : ℤ)) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (d u : ℤ) ^ 2 := by
    have hnn : (0 : ℤ) ≤ ∑ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
        2 * ((S.card : ℤ) * ∑ u ∈ S, (d u : ℤ) ^ 2 - (∑ u ∈ S, (d u : ℤ)) ^ 2) := by
      have h1 : ∀ u ∈ S, ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2 =
          (S.card : ℤ) * (d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (∑ v ∈ S, (d v : ℤ)) +
          ∑ v ∈ S, (d v : ℤ) ^ 2 := by
        intro u _
        calc ∑ v ∈ S, ((d u : ℤ) - (d v : ℤ)) ^ 2
            = ∑ v ∈ S, ((d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (d v : ℤ) + (d v : ℤ) ^ 2) :=
              sum_congr rfl fun v _ => by ring
          _ = (∑ _v ∈ S, (d u : ℤ) ^ 2) - (∑ v ∈ S, 2 * (d u : ℤ) * (d v : ℤ)) +
              (∑ v ∈ S, (d v : ℤ) ^ 2) := by rw [sum_add_distrib, sum_sub_distrib]
          _ = (S.card : ℤ) * (d u : ℤ) ^ 2 - 2 * (d u : ℤ) * (∑ v ∈ S, (d v : ℤ)) +
              ∑ v ∈ S, (d v : ℤ) ^ 2 := by rw [sum_const, nsmul_eq_mul, ← mul_sum]
      rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, ← mul_sum,
        sum_const, nsmul_eq_mul]; ring
    linarith
  have hsqZ : 2 * ∑ u ∈ S, (d u : ℤ) ^ 2 ≤ (S.card : ℤ) * ∑ u ∈ S, (d u : ℤ) := by
    have h1 : ∑ u ∈ S, (d u : ℤ) ^ 2 = ((∑ u ∈ S, d u * d u : ℕ) : ℤ) := by
      push_cast; exact sum_congr rfl fun u _ => sq _
    have h2 : ∑ u ∈ S, (d u : ℤ) = ((∑ u ∈ S, d u : ℕ) : ℤ) := by push_cast; rfl
    rw [h1, h2]; exact_mod_cast hsq_le
  have hsumZ : (0 : ℤ) ≤ ∑ u ∈ S, (d u : ℤ) := sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hcardZ : (0 : ℤ) ≤ (S.card : ℤ) := Int.natCast_nonneg _
  have hgoalZ : 2 * ∑ u ∈ S, (d u : ℤ) ≤ (S.card : ℤ) * (S.card : ℤ) := by
    by_cases hz : ∑ u ∈ S, (d u : ℤ) = 0
    · rw [hz]; nlinarith
    · have hpos : 0 < ∑ u ∈ S, (d u : ℤ) := lt_of_le_of_ne hsumZ (Ne.symm hz)
      have hmul : 2 * (∑ u ∈ S, (d u : ℤ)) ^ 2 ≤
          ((S.card : ℤ) * (S.card : ℤ)) * ∑ u ∈ S, (d u : ℤ) := by nlinarith
      nlinarith
  have hcast : ∑ u ∈ S, (d u : ℤ) = ((∑ u ∈ S, d u : ℕ) : ℤ) := by push_cast; rfl
  rw [hcast] at hgoalZ
  exact_mod_cast hgoalZ
private lemma two_le_seg_count_of_one_tough [DecidableRel G.Adj]
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (X Y S : Finset V) (w : V)
    (hXne : X.Nonempty) (hdisjXY : Disjoint X Y) (hdisjXS : Disjoint X S)
    (hdisjYS : Disjoint Y S) (hwX : w ∉ X) (hwY : w ∉ Y) (hwS : w ∉ S)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hScard_pos : Y.card < X.card → S.Nonempty)
    (hqle : Y.card ≤ X.card) :
    Y.card + 2 ≤ X.card := by
  by_contra! hgt
  let H := G.induce ((X : Set V)ᶜ)
  let _ : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hisol : ∀ y ∈ insert w Y, ∀ (hy : y ∈ ((X : Set V)ᶜ)) (z : ↥((X : Set V)ᶜ)),
      H.Reachable ⟨y, hy⟩ z → z.val = y := by
    intro y hyY hyX z hreach
    have hrt := (H.reachable_iff_reflTransGen ⟨y, hyX⟩ z).mp hreach
    clear hreach
    induction hrt with
    | refl => rfl
    | @tail a b _ hab ih =>
      have hadj : G.Adj y b.val := ih ▸ hab
      have hbX : b.val ∈ X := hNsub y hyY ((G.mem_neighborFinset y b.val).mpr hadj)
      exact (b.property hbX).elim
  have hcomp_le : Fintype.card H.ConnectedComponent ≤ X.card := by
    have := htough X hXne
    rwa [Nat.card_eq_fintype_card] at this
  by_cases hqk : Y.card = X.card
  · let T := insert w Y
    have hTsub : ∀ z ∈ T, z ∈ ((X : Set V)ᶜ) := fun z hz => by
      simp only [Set.mem_compl_iff, mem_coe]
      rcases mem_insert.mp hz with rfl | hzY
      · exact hwX
      · exact fun h => Finset.disjoint_left.mp hdisjXY h hzY
    let f : T → H.ConnectedComponent := fun z => H.connectedComponentMk ⟨z.val, hTsub z.val z.property⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      exact Subtype.ext (hisol a.val a.property (hTsub a.val a.property)
        ⟨b.val, hTsub b.val b.property⟩ (ConnectedComponent.eq.mp hab)).symm
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, card_insert_of_notMem hwY] at hle
    omega
  · have hq1 : Y.card + 1 = X.card := by omega
    obtain ⟨s0, hs0⟩ := hScard_pos (by omega)
    let T := insert s0 (insert w Y)
    have hs0_not : s0 ∉ insert w Y := by
      simp only [mem_insert, not_or]
      exact ⟨fun e => hwS (e ▸ hs0), fun h => Finset.disjoint_left.mp hdisjYS h hs0⟩
    have hTsub : ∀ z ∈ T, z ∈ ((X : Set V)ᶜ) := fun z hz => by
      simp only [Set.mem_compl_iff, mem_coe]
      rcases mem_insert.mp hz with rfl | hz2
      · exact fun h => Finset.disjoint_left.mp hdisjXS h hs0
      · rcases mem_insert.mp hz2 with rfl | hzY
        · exact hwX
        · exact fun h => Finset.disjoint_left.mp hdisjXY h hzY
    let f : T → H.ConnectedComponent := fun z => H.connectedComponentMk ⟨z.val, hTsub z.val z.property⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      have hreach := ConnectedComponent.eq.mp hab
      rcases mem_insert.mp a.property with ha0 | haY
      · rcases mem_insert.mp b.property with hb0 | hbY
        · exact Subtype.ext (ha0.trans hb0.symm)
        · exact Subtype.ext (hisol b.val hbY (hTsub b.val b.property)
            ⟨a.val, hTsub a.val a.property⟩ hreach.symm)
      · exact Subtype.ext (hisol a.val haY (hTsub a.val a.property)
          ⟨b.val, hTsub b.val b.property⟩ hreach).symm
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_coe, card_insert_of_notMem hs0_not, card_insert_of_notMem hwY] at hle
    omega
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
      obtain ⟨x, hxX⟩ := card_pos.mp h1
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
private lemma eXS_add_eXW_le [DecidableRel G.Adj]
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
    (hX2 : 2 ≤ X.card) :
    let K := vertexConnectivity G
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    let W' := (univ \ C.toFinset).erase w
    (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (∑ w' ∈ W', (G.neighborFinset w' ∩ X).card) ≤
      IX_S.card * K + (X.card - K) := by
  classical
  let K := vertexConnectivity G
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W' := (univ \ C.toFinset).erase w
  obtain ⟨_, _, hIX_sum, _, _, _⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hswap (A : Finset V) : ∑ u ∈ A, (G.neighborFinset u ∩ X).card =
      ∑ x ∈ X, (G.neighborFinset x ∩ A).card := by
    have h1 : ∀ u ∈ A, (G.neighborFinset u ∩ X).card = ∑ x ∈ X, if G.Adj u x then 1 else 0 := by
      intro u _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ x ∈ X, (G.neighborFinset x ∩ A).card = ∑ u ∈ A, if G.Adj u x then 1 else 0 := by
      intro x _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun x hx => (h2 x hx).symm]
  have hXY_sum : (Y.card + 1) * K ≤ ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card := by
    rw [← hswap (insert w Y)]
    calc (Y.card + 1) * K = ∑ _y ∈ insert w Y, K := by
          rw [sum_const, smul_eq_mul, card_insert_of_notMem hwY]
      _ ≤ ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := sum_le_sum fun y hy => by
          rw [inter_eq_left.mpr (hNsub y hy)]; exact connectivity_le_neighbor_card y
  have hX_total : (∑ x ∈ X, (G.neighborFinset x ∩ S).card) +
      (∑ x ∈ X, (G.neighborFinset x ∩ W').card) +
      (∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card) ≤ X.card * (K + 1) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    calc ∑ x ∈ X, ((G.neighborFinset x ∩ S).card + (G.neighborFinset x ∩ W').card +
            (G.neighborFinset x ∩ insert w Y).card)
        ≤ ∑ x ∈ X, (G.neighborFinset x).card := sum_le_sum fun x _ => by
          have hd1 : Disjoint (G.neighborFinset x ∩ S) (G.neighborFinset x ∩ W') :=
            (Finset.disjoint_left.mpr fun z hzS hzW =>
              (mem_sdiff.mp (mem_erase.mp hzW).2).2 (mem_sdiff.mp hzS).1).mono
              inter_subset_right inter_subset_right
          have hd2 : Disjoint ((G.neighborFinset x ∩ S) ∪ (G.neighborFinset x ∩ W'))
              (G.neighborFinset x ∩ insert w Y) := by
            rw [Finset.disjoint_union_left]
            refine ⟨(Finset.disjoint_left.mpr fun z hzS hzY => ?_).mono inter_subset_right inter_subset_right,
              (Finset.disjoint_left.mpr fun z hzW hzY => ?_).mono inter_subset_right inter_subset_right⟩
            · rcases mem_insert.mp hzY with rfl | hzY'
              · exact hw (List.mem_toFinset.mp (mem_sdiff.mp hzS).1)
              · exact (mem_sdiff.mp hzS).2 (mem_union_right X hzY')
            · rcases mem_insert.mp hzY with rfl | hzY'
              · exact (mem_erase.mp hzW).1 rfl
              · exact (mem_sdiff.mp (mem_erase.mp hzW).2).2 (hYsub hzY')
          have hsub : (G.neighborFinset x ∩ S) ∪ (G.neighborFinset x ∩ W') ∪
              (G.neighborFinset x ∩ insert w Y) ⊆ G.neighborFinset x :=
            union_subset (union_subset inter_subset_left inter_subset_left) inter_subset_left
          have hc := card_le_card hsub
          rwa [card_union_of_disjoint hd2, card_union_of_disjoint hd1] at hc
      _ ≤ ∑ _x ∈ X, (K + 1) := sum_le_sum fun x _ => neighbor_card_le_connectivity_add_one htri ht x
      _ = X.card * (K + 1) := by rw [sum_const, smul_eq_mul]
  dsimp only
  change (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (∑ w' ∈ W', (G.neighborFinset w' ∩ X).card) ≤
    IX_S.card * K + (X.card - K)
  rw [hswap S, hswap W']
  have hmul : X.card * (K + 1) = IX_S.card * K + (Y.card + 1) * K + (X.card - K) := by
    zify [hK_le_X]; rw [← hIX_sum]; push_cast; ring
  omega
private lemma double_star_eXS_bound [DecidableRel G.Adj]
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
    (hX2 : 2 ≤ X.card) :
    let K := vertexConnectivity G
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    2 * (Y.card + 1) * IX_S.card ≤
      (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K) := by
  classical
  let K := vertexConnectivity G
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  obtain ⟨_, _, hIX_sum, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS =>
    (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS =>
    (mem_sdiff.mp hS).2 (mem_union_right X hy)
  have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  have hswapY : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
      ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := by
    have h1 : ∀ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
        ∑ y ∈ insert w Y, if G.Adj x y then 1 else 0 := by
      intro x _; rw [← card_filter]; congr 1; ext y; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ y ∈ insert w Y, (G.neighborFinset y ∩ X).card =
        ∑ x ∈ X, if G.Adj x y then 1 else 0 := by
      intro y _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun y hy => (h2 y hy).symm]
  have hXY_sum : (Y.card + 1) * K ≤ ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card := by
    rw [hswapY]
    calc (Y.card + 1) * K = ∑ _y ∈ insert w Y, K := by
          rw [sum_const, smul_eq_mul, card_insert_of_notMem hwY]
      _ ≤ ∑ y ∈ insert w Y, (G.neighborFinset y ∩ X).card := sum_le_sum fun y hy => by
          rw [inter_eq_left.mpr (hNsub y hy)]; exact connectivity_le_neighbor_card y
  have hsub_lb : ∀ T : Finset V, T ⊆ X → T.card = IX_S.card →
      (Y.card + 1) * IX_S.card ≤
        (∑ x ∈ T, (G.neighborFinset x ∩ insert w Y).card) + (Y.card + 1) * (X.card - K) := by
    intro T hTX hTc
    have hsplit : ∑ x ∈ X, (G.neighborFinset x ∩ insert w Y).card =
        (∑ x ∈ T, (G.neighborFinset x ∩ insert w Y).card) +
        (∑ x ∈ X \ T, (G.neighborFinset x ∩ insert w Y).card) := by
      rw [← sum_union disjoint_sdiff, union_sdiff_of_subset hTX]
    have hrest : ∑ x ∈ X \ T, (G.neighborFinset x ∩ insert w Y).card ≤ Y.card * (Y.card + 1) := by
      calc ∑ x ∈ X \ T, (G.neighborFinset x ∩ insert w Y).card
          ≤ ∑ _x ∈ X \ T, (Y.card + 1) := sum_le_sum fun x _ => by
            have := card_le_card (inter_subset_right (s₁ := G.neighborFinset x) (s₂ := insert w Y))
            rwa [card_insert_of_notMem hwY] at this
        _ = (X \ T).card * (Y.card + 1) := by rw [sum_const, smul_eq_mul]
        _ = Y.card * (Y.card + 1) := by rw [card_sdiff_of_subset hTX, hTc]; congr 1; omega
    have hmul : (Y.card + 1) * IX_S.card + Y.card * (Y.card + 1) =
        (Y.card + 1) * K + (Y.card + 1) * (X.card - K) := by
      zify [hK_le_X]; rw [← hIX_sum]; push_cast; ring
    omega
  let TL : Finset V := IX_S.image (fun i => C[i.val]'i.isLt)
  let TR : Finset V := IX_S.image (fun i => C[(nextX C X i).val]'(nextX C X i).isLt)
  have hTL_sub : TL ⊆ X := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp (mem_filter.mp hi).1).2
  have hTR_sub : TR ⊆ X := fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx; exact (arcLen_spec hXsub hX2 i).2.2.1
  have hTL_card : TL.card = IX_S.card :=
    card_image_of_injOn fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hTR_card : TR.card = IX_S.card :=
    card_image_of_injOn fun a ha b hb heq =>
      nextX_injOn hXsub hX2 (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq))
  have hTL_le : ∑ x ∈ TL, (G.neighborFinset x ∩ insert w Y).card ≤
      ∑ i ∈ IX_S, (G.neighborFinset (segL C i) ∩ X).card := by
    rw [sum_image (fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))]
    exact sum_le_sum fun i hi => double_star_cross_XS htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
      _ _ (mem_filter.mp (mem_filter.mp hi).1).2 (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩) (hends i hi).2.2.2.1
  have hTR_le : ∑ x ∈ TR, (G.neighborFinset x ∩ insert w Y).card ≤
      ∑ i ∈ IX_S, (G.neighborFinset (segR C X i) ∩ X).card := by
    rw [sum_image (fun a ha b hb heq => nextX_injOn hXsub hX2
      (mem_filter.mp ha).1 (mem_filter.mp hb).1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp heq)))]
    exact sum_le_sum fun i hi => double_star_cross_XS htri ht X Y S w hdisjXY hdisjXS hdisjYS hwX hwS hNsub
      _ _ (arcLen_spec hXsub hX2 i).2.2.1 (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).2.1⟩) (hends i hi).2.2.2.2
  have hends_sum_le : ∑ i ∈ IX_S, (G.neighborFinset (segL C i) ∩ X).card +
      ∑ i ∈ IX_S, (G.neighborFinset (segR C X i) ∩ X).card ≤
      ∑ u ∈ S, (G.neighborFinset u ∩ X).card := by
    let LS := IX_S.image (segL C)
    let RS := IX_S.image (segR C X)
    have hL_inj : Set.InjOn (segL C) (IX_S : Set (Fin C.length)) := fun a _ b _ h =>
      Fin.ext (cycNext_inj (by have := hC.1; omega) a.isLt b.isLt ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
    have hR_inj : Set.InjOn (segR C X) (IX_S : Set (Fin C.length)) := by
      intro a ha b hb heq
      by_contra hne
      have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
        (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hne
      exact Finset.disjoint_left.mp hd (hends a ha).2.1 (heq ▸ (hends b hb).2.1)
    have hLR_disj : Disjoint LS RS := by
      rw [Finset.disjoint_left]
      intro z hL hR
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
      obtain ⟨b, hb, heq⟩ := mem_image.mp hR
      by_cases hab : a = b
      · subst hab; exact (hends a ha).2.2.1 heq.symm
      · have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
          (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hab
        exact Finset.disjoint_left.mp hd (hends a ha).1 (heq ▸ (hends b hb).2.1)
    have hLR_sub : LS ∪ RS ⊆ S := union_subset
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩)
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).2.1⟩)
    have hsumL : ∑ u ∈ LS, (G.neighborFinset u ∩ X).card =
        ∑ i ∈ IX_S, (G.neighborFinset (segL C i) ∩ X).card := sum_image hL_inj
    have hsumR : ∑ u ∈ RS, (G.neighborFinset u ∩ X).card =
        ∑ i ∈ IX_S, (G.neighborFinset (segR C X i) ∩ X).card := sum_image hR_inj
    rw [← hsumL, ← hsumR, ← sum_union hLR_disj]
    exact sum_le_sum_of_subset hLR_sub
  dsimp only
  change 2 * (Y.card + 1) * IX_S.card ≤
    (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + 2 * (Y.card + 1) * (X.card - K)
  have h1 := hsub_lb TL hTL_sub hTL_card
  have h2 := hsub_lb TR hTR_sub hTR_card
  have hm1 : 2 * ((Y.card + 1) * IX_S.card) = 2 * (Y.card + 1) * IX_S.card := by ring
  have hm2 : 2 * ((Y.card + 1) * (X.card - K)) = 2 * (Y.card + 1) * (X.card - K) := by ring
  linarith
private lemma w'_hits_at_most_two_ends [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C) (w : V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2c : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega)))))) :
    let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
    let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
    let S := C.toFinset \ (X ∪ Y)
    let W' := (univ \ C.toFinset).erase w
    (∀ w' ∈ W', (IX_S.filter (fun i => G.Adj w' (segL C i))).card ≤ 1 ∧
      (IX_S.filter (fun i => G.Adj w' (segR C X i))).card ≤ 1) ∧
    (∀ w' ∈ W', (G.neighborFinset w' ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card)) := by
  classical
  have hc3 : 3 ≤ C.length := hC.1
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W' := (univ \ C.toFinset).erase w
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hsegR_prev : ∀ i ∈ IX_S,
      segR C X i = C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt (by omega)) := by
    intro i hi
    have harc := (arcLen_spec hXsub hX2 i).1
    dsimp only [segR, segLen, nextX]
    congr 1
    exact cycAdd_pred (c := C.length) (i := i.val) (by omega) harc (Nat.mod_lt _ (by omega)) rfl
  have hper : ∀ w' ∈ W', (IX_S.filter (fun i => G.Adj w' (segL C i))).card ≤ 1 ∧
      (IX_S.filter (fun i => G.Adj w' (segR C X i))).card ≤ 1 := by
    intro w' hw'
    have hw'ne : w' ≠ w := (mem_erase.mp hw').1
    have hw'C : w' ∉ C := by
      have h := (mem_sdiff.mp (mem_erase.mp hw').2).2; simpa using h
    obtain ⟨hnext, hprev⟩ := hW2c w' hw'C hw'ne
    constructor
    · rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have haS := (mem_filter.mp ha).1
      have hbS := (mem_filter.mp hb).1
      exact hnext a b hab (mem_filter.mp (mem_filter.mp haS).1).2
        (mem_filter.mp (mem_filter.mp hbS).1).2 ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩
    · rw [Finset.card_le_one]
      intro a ha b hb
      by_contra hab
      have haS := (mem_filter.mp ha).1
      have hbS := (mem_filter.mp hb).1
      have hne_nx : nextX C X a ≠ nextX C X b := fun e =>
        hab (nextX_injOn hXsub hX2 (mem_filter.mp haS).1 (mem_filter.mp hbS).1 e)
      have haR : G.Adj w' (C[cycPrev C.length (nextX C X a).val]'(cycPrev_lt (by omega))) := by
        rw [← hsegR_prev a haS]; exact (mem_filter.mp ha).2
      have hbR : G.Adj w' (C[cycPrev C.length (nextX C X b).val]'(cycPrev_lt (by omega))) := by
        rw [← hsegR_prev b hbS]; exact (mem_filter.mp hb).2
      exact hprev (nextX C X a) (nextX C X b) hne_nx
        (arcLen_spec hXsub hX2 a).2.2.1 (arcLen_spec hXsub hX2 b).2.2.1 ⟨haR, hbR⟩
  refine ⟨hper, fun w' hw' => ?_⟩
  let LS := IX_S.image (segL C)
  let RS := IX_S.image (segR C X)
  have hL_inj : Set.InjOn (segL C) (IX_S : Set (Fin C.length)) := fun a _ b _ h =>
    Fin.ext (cycNext_inj (by omega) a.isLt b.isLt ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
  have hR_inj : Set.InjOn (segR C X) (IX_S : Set (Fin C.length)) := by
    intro a ha b hb heq
    by_contra hne
    have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
      (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hne
    exact Finset.disjoint_left.mp hd (hends a ha).2.1 (heq ▸ (hends b hb).2.1)
  have hLR_disj : Disjoint LS RS := by
    rw [Finset.disjoint_left]
    intro z hL hR
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hL
    obtain ⟨b, hb, heq⟩ := mem_image.mp hR
    by_cases hab : a = b
    · subst hab; exact (hends a ha).2.2.1 heq.symm
    · have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
        (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hab
      exact Finset.disjoint_left.mp hd (hends a ha).1 (heq ▸ (hends b hb).2.1)
  have hLR_sub : LS ∪ RS ⊆ S := union_subset
    (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩)
    (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).2.1⟩)
  have hLR_card : (LS ∪ RS).card = 2 * IX_S.card := by
    rw [card_union_of_disjoint hLR_disj, card_image_of_injOn hL_inj, card_image_of_injOn hR_inj]; omega
  have hsub_nb : G.neighborFinset w' ∩ S ⊆
      (G.neighborFinset w' ∩ LS) ∪ (G.neighborFinset w' ∩ RS) ∪ (S \ (LS ∪ RS)) := by
    intro z hz
    have h1 := (mem_inter.mp hz).1
    have h2 := (mem_inter.mp hz).2
    by_cases hzL : z ∈ LS
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨h1, hzL⟩))
    · by_cases hzR : z ∈ RS
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨h1, hzR⟩))
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h2, by simp [hzL, hzR]⟩)
  have hL_le : (G.neighborFinset w' ∩ LS).card ≤ 1 := by
    have hsub : G.neighborFinset w' ∩ LS ⊆ (IX_S.filter (fun i => G.Adj w' (segL C i))).image (segL C) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_inter.mp hz).2
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, (G.mem_neighborFinset w' _).mp (mem_inter.mp hz).1⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hper w' hw').1)
  have hR_le : (G.neighborFinset w' ∩ RS).card ≤ 1 := by
    have hsub : G.neighborFinset w' ∩ RS ⊆ (IX_S.filter (fun i => G.Adj w' (segR C X i))).image (segR C X) := by
      intro z hz
      obtain ⟨i, hi, rfl⟩ := mem_image.mp (mem_inter.mp hz).2
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, (G.mem_neighborFinset w' _).mp (mem_inter.mp hz).1⟩, rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (hper w' hw').2)
  have hc := card_le_card hsub_nb
  have hu1 := card_union_le ((G.neighborFinset w' ∩ LS) ∪ (G.neighborFinset w' ∩ RS)) (S \ (LS ∪ RS))
  have hu2 := card_union_le (G.neighborFinset w' ∩ LS) (G.neighborFinset w' ∩ RS)
  rw [card_sdiff_of_subset hLR_sub, hLR_card] at hu1
  change (G.neighborFinset w' ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card)
  omega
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
    have hpos : 1 ≤ W.card := card_pos.mpr ⟨w, hwW⟩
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
  have hIX_S_pos : 1 ≤ IX_S.card := card_pos.mpr ⟨i0, hi0S⟩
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
private lemma r2_zero_arith_3k4 (K k q r s t eXS eXW eWS b : ℕ)
    (hK5 : 5 ≤ K) (hKk : K ≤ k) (hr : 2 ≤ r) (hrq : r + q = k)
    (ht : 2 ≤ t) (hs : 3 * r ≤ s) (hn : k + q + s + t ≤ 3 * K + 4)
    (hb : (t = 2 ∧ b = 0) ∨ (3 ≤ t ∧ b = 2))
    (heX_ub : eXS + eXW ≤ r * K + (k - K))
    (hDS : 2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - K))
    (heW_lb : (t - 1) * K ≤ eXW + eWS)
    (heWS_ub : eWS ≤ (t - 1) * (s - 2 * r + b))
    (hMantel : 2 * K * s ≤ 2 * eXS + s * s + 2 * eWS) :
    False := by
  set d : ℤ := (k : ℤ) - (K : ℤ)
  set B : ℤ := (s : ℤ) - 3 * (r : ℤ)
  set t' : ℤ := (t : ℤ) - 1
  set c : ℤ := (k : ℤ) + (q : ℤ) + (s : ℤ) + (t : ℤ) - 3 * (K : ℤ)
  have hd0 : 0 ≤ d := by omega
  have hB0 : 0 ≤ B := by omega
  have ht'1 : 1 ≤ t' := by omega
  have hc4 : c ≤ 4 := by omega
  have hr2 : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  have hKZ : (K : ℤ) = 2 * (r : ℤ) + 2 * d + B + t' + 1 - c := by omega
  have hqZ : (q : ℤ) = (r : ℤ) + 3 * d + B + t' + 1 - c := by omega
  have hsZ : (s : ℤ) = 3 * (r : ℤ) + B := by omega
  have heX_ubZ : (eXS : ℤ) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by
    have h1 : ((eXS + eXW : ℕ) : ℤ) ≤ ((r * K + (k - K) : ℕ) : ℤ) := by exact_mod_cast heX_ub
    push_cast at h1; have hsub : ((k - K : ℕ) : ℤ) = d := by omega
    rw [hsub] at h1; exact h1
  have hDSZ : 2 * ((q : ℤ) + 1) * (r : ℤ) ≤ (eXS : ℤ) + 2 * ((q : ℤ) + 1) * d := by
    have h1 : ((2 * (q + 1) * r : ℕ) : ℤ) ≤ ((eXS + 2 * (q + 1) * (k - K) : ℕ) : ℤ) := by exact_mod_cast hDS
    push_cast at h1; have hsub : ((k - K : ℕ) : ℤ) = d := by omega
    rw [hsub] at h1; exact h1
  have heW_lbZ : t' * (K : ℤ) ≤ (eXW : ℤ) + (eWS : ℤ) := by
    have h1 : (((t - 1) * K : ℕ) : ℤ) ≤ ((eXW + eWS : ℕ) : ℤ) := by exact_mod_cast heW_lb
    push_cast at h1; have hsub : ((t - 1 : ℕ) : ℤ) = t' := by omega
    rw [hsub] at h1; exact h1
  have heWS_ubZ : (eWS : ℤ) ≤ t' * ((r : ℤ) + B + (b : ℤ)) := by
    have h1 : ((eWS : ℕ) : ℤ) ≤ (((t - 1) * (s - 2 * r + b) : ℕ) : ℤ) := by exact_mod_cast heWS_ub
    push_cast at h1
    have hsub1 : ((t - 1 : ℕ) : ℤ) = t' := by omega
    have hsub2 : ((s - 2 * r : ℕ) : ℤ) = (r : ℤ) + B := by omega
    rw [hsub1, hsub2] at h1; exact h1
  have hMantelZ : 2 * (K : ℤ) * (s : ℤ) ≤ 2 * (eXS : ℤ) + (s : ℤ) * (s : ℤ) + 2 * (eWS : ℤ) := by
    have h1 : ((2 * K * s : ℕ) : ℤ) ≤ ((2 * eXS + s * s + 2 * eWS : ℕ) : ℤ) := by exact_mod_cast hMantel
    push_cast at h1; exact h1
  have heXW_lb1 : t' * ((r : ℤ) + 2 * d + t' + 1 - c - (b : ℤ)) ≤ (eXW : ℤ) := by
    have : t' * ((r : ℤ) + 2 * d + t' + 1 - c - (b : ℤ)) = t' * (K : ℤ) - t' * ((r : ℤ) + B + (b : ℤ)) := by
      rw [hKZ]; ring
    linarith
  have hH1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) + (eXW : ℤ) ≤ (r : ℤ) * (K : ℤ) + d := by linarith
  have hid1 : 2 * ((q : ℤ) + 1) * ((r : ℤ) - d) - ((r : ℤ) * (K : ℤ) + d) =
      ((r : ℤ) - 2 * d) * (B + t' + 1 - c) + 2 * d * (r : ℤ) - 6 * d * d + 2 * (r : ℤ) - 3 * d := by
    rw [hqZ, hKZ]; ring
  have hH1' : ((r : ℤ) - 2 * d) * (B + t' + 1 - c) + 2 * d * (r : ℤ) - 6 * d * d +
      2 * (r : ℤ) - 3 * d + (eXW : ℤ) ≤ 0 := by linarith
  have hd2 : 2 ≤ d := by
    by_contra! hdlt
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with hd0' | hd1'
    · rw [hd0'] at hH1' heXW_lb1 hKZ
      have heXW0 : (0 : ℤ) ≤ (eXW : ℤ) := Nat.cast_nonneg eXW
      rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [ht'1'] at hH1' heXW_lb1 hKZ
        rw [hb0Z] at heXW_lb1
        have h1 : (r : ℤ) * (B + 4 - c) + (eXW : ℤ) ≤ 0 := by linarith
        have hB4 : 0 ≤ B + 4 - c := by omega
        have hB40 : B + 4 - c = 0 := by
          by_contra hne
          have hge1 : 1 ≤ B + 4 - c := by omega
          have hmul : (r : ℤ) * 1 ≤ (r : ℤ) * (B + 4 - c) :=
            mul_le_mul_of_nonneg_left hge1 (by linarith)
          linarith
        have hB0' : B = 0 := by omega
        have hc4' : c = 4 := by omega
        rw [hB40, mul_zero, zero_add] at h1
        rw [hB0'] at hKZ
        rw [hc4'] at heXW_lb1 hKZ
        have hrle2 : (r : ℤ) ≤ 2 := by linarith only [h1, heXW_lb1]
        have hKle2 : (K : ℤ) ≤ 2 := by linarith
        have hK5Z : (5 : ℤ) ≤ (K : ℤ) := by exact_mod_cast hK5
        linarith
      · have ht'2 : 2 ≤ t' := by omega
        have hpos : 1 ≤ B + t' + 3 - c := by omega
        have hmul : (r : ℤ) * 1 ≤ (r : ℤ) * (B + t' + 3 - c) :=
          mul_le_mul_of_nonneg_left hpos (by linarith)
        have hring : (r : ℤ) * (B + t' + 1 - c) + 2 * (r : ℤ) = (r : ℤ) * (B + t' + 3 - c) := by ring
        linarith
    · rw [hd1'] at hH1' heXW_lb1
      rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
      · have ht'1' : t' = 1 := by omega
        have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
        rw [ht'1'] at hH1' heXW_lb1
        rw [hb0Z] at heXW_lb1
        have h1 : ((r : ℤ) - 2) * (-2) ≤ ((r : ℤ) - 2) * (B + 2 - c) :=
          mul_le_mul_of_nonneg_left (by omega) (by linarith)
        linarith
      · have ht'2 : 2 ≤ t' := by omega
        have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
        rw [hb2Z] at heXW_lb1
        have h1 : ((r : ℤ) - 2) * (-1) ≤ ((r : ℤ) - 2) * (B + t' + 1 - c) :=
          mul_le_mul_of_nonneg_left (by omega) (by linarith)
        have h2 : 2 * ((r : ℤ) - 1) ≤ t' * ((r : ℤ) + 2 + t' + 1 - c - 2) :=
          mul_le_mul ht'2 (by omega) (by linarith) (by linarith)
        linarith
  have hr_lt : (r : ℤ) < 3 * d := by
    by_contra! hrge
    rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
    · have ht'1' : t' = 1 := by omega
      have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
      rw [ht'1'] at hH1' heXW_lb1
      rw [hb0Z] at heXW_lb1
      have h1 : ((r : ℤ) - 2 * d) * (-2) ≤ ((r : ℤ) - 2 * d) * (B + 2 - c) :=
        mul_le_mul_of_nonneg_left (by omega) (by linarith)
      have h2 : (2 * d) * (3 * d) ≤ (2 * d) * (r : ℤ) :=
        mul_le_mul_of_nonneg_left hrge (by linarith)
      linarith
    · have ht'2 : 2 ≤ t' := by omega
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      rw [hb2Z] at heXW_lb1
      have h1 : ((r : ℤ) - 2 * d) * (-1) ≤ ((r : ℤ) - 2 * d) * (B + t' + 1 - c) :=
        mul_le_mul_of_nonneg_left (by omega) (by linarith)
      have h2 : (2 * d) * (3 * d) ≤ (2 * d) * (r : ℤ) :=
        mul_le_mul_of_nonneg_left hrge (by linarith)
      have h3 : 2 * ((r : ℤ) + 2 * d - 3) ≤ t' * ((r : ℤ) + 2 * d + t' + 1 - c - 2) :=
        mul_le_mul ht'2 (by omega) (by linarith) (by linarith)
      linarith
  have hM1 : 2 * (K : ℤ) * (s : ℤ) - 2 * (r : ℤ) * (K : ℤ) - 2 * d - (s : ℤ) * (s : ℤ) +
      2 * (eXW : ℤ) - 2 * (eWS : ℤ) ≤ 0 := by linarith
  have hM2 : 2 * t' * (K : ℤ) - 4 * t' * ((r : ℤ) + B + (b : ℤ)) ≤ 2 * (eXW : ℤ) - 2 * (eWS : ℤ) := by
    linarith
  have hid2 : 2 * (K : ℤ) * (s : ℤ) - 2 * (r : ℤ) * (K : ℤ) - 2 * d - (s : ℤ) * (s : ℤ) +
      (2 * t' * (K : ℤ) - 4 * t' * ((r : ℤ) + B + (b : ℤ))) =
      (-(r : ℤ) * (r : ℤ) + 8 * (r : ℤ) * d + 4 * (1 - c) * (r : ℤ) - 2 * d) +
      B * (B + 2 * (r : ℤ) + 4 * d + 2 * (1 - c)) +
      2 * t' * (t' + 2 * (r : ℤ) + 2 * d + 1 - c - 2 * (b : ℤ)) := by
    rw [hKZ, hsZ]; ring
  have hBterm : 0 ≤ B * (B + 2 * (r : ℤ) + 4 * d + 2 * (1 - c)) :=
    mul_nonneg hB0 (by linarith)
  have htterm : 4 * (r : ℤ) + 4 * d - 4 ≤
      2 * t' * (t' + 2 * (r : ℤ) + 2 * d + 1 - c - 2 * (b : ℤ)) := by
    rcases hb with ⟨ht2, hb0⟩ | ⟨ht3, hb2⟩
    · have ht'1' : t' = 1 := by omega
      have hb0Z : (b : ℤ) = 0 := by exact_mod_cast hb0
      rw [ht'1', hb0Z]; linarith
    · have ht'2 : 2 ≤ t' := by omega
      have hb2Z : (b : ℤ) = 2 := by exact_mod_cast hb2
      rw [hb2Z]
      have h1 : 4 * (2 * (r : ℤ) + 2 * d - 5) ≤ 2 * t' * (t' + 2 * (r : ℤ) + 2 * d + 1 - c - 2 * 2) :=
        mul_le_mul (by linarith only [ht'2]) (by linarith only [ht'2, hc4]) (by linarith only [hr2, hd2]) (by linarith only [ht'2])
      linarith only [h1, hr2, hd2]
  have hsq : (r : ℤ) * (r : ℤ) ≤ (r : ℤ) * (3 * d - 1) :=
    mul_le_mul_of_nonneg_left (by omega) (by linarith only [hr2])
  have hc_r : (-12 : ℤ) * (r : ℤ) ≤ 4 * (1 - c) * (r : ℤ) :=
    mul_le_mul_of_nonneg_right (by linarith only [hc4]) (by linarith only [hr2])
  have hrd_lb : 10 * (r : ℤ) ≤ 5 * (r : ℤ) * d := by
    have : (5 * (r : ℤ)) * 2 ≤ (5 * (r : ℤ)) * d :=
      mul_le_mul_of_nonneg_left hd2 (by linarith only [hr2])
    linarith only [this]
  linarith only [hM1, hM2, hid2, hBterm, htterm, hsq, hc_r, hrd_lb, hr2, hd2]
private theorem exists_size2_segment_of_dom_le_three_mul_add_four [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G)
    (htri : G.CliqueFree 3)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (hn : Fintype.card V ≤ 3 * vertexConnectivity G + 4)
    (C : List V) (hC : IsSimpleCycle G C)
    (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v)
    (w : V) (hw : w ∉ C)
    (ht2 : 2 ≤ (univ \ C.toFinset).card)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (X Y : Finset V)
    (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hwX : w ∉ X) (hwY : w ∉ Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hW2c : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))))
    (hOpen : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ X →
      (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : IsSimplePath G P),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C) ∧
      (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : IsSimplePath G P),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C)) :
    ∃ i : Fin C.length, C[i.val]'i.isLt ∈ X ∧ segLen C X i = 2 := by
  classical
  let K := vertexConnectivity G
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by omega
  let IX := (univ : Finset (Fin C.length)).filter (fun i => C[i.val]'i.isLt ∈ X)
  let IX_S := IX.filter (fun i => 2 ≤ segLen C X i)
  let S := C.toFinset \ (X ∪ Y)
  let W := univ \ C.toFinset
  let W' := W.erase w
  obtain ⟨_, _, hIX_sum, hS_eq, hS_card, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_card
  change ∀ i ∈ IX_S, segL C i ∈ openArc C X i ∧ segR C X i ∈ openArc C X i ∧
    segL C i ≠ segR C X i ∧ G.Adj (C[i.val]'i.isLt) (segL C i) ∧
    G.Adj (C[(nextX C X i).val]'(nextX C X i).isLt) (segR C X i) at hends
  have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS =>
    (mem_sdiff.mp hS).2 (mem_union_left Y hx)
  have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS =>
    (mem_sdiff.mp hS).2 (mem_union_right X hy)
  have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
  have hr2 : 2 ≤ IX_S.card := by
    have hq2 := two_le_seg_count_of_one_tough htough X Y S w (card_pos.mp (by omega))
      hdisjXY hdisjXS hdisjYS hwX hwY hwS hNsub (fun hlt => by
        obtain ⟨j, hj⟩ := card_pos.mp (by omega : 0 < IX_S.card)
        exact ⟨segL C j, hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hj, (hends j hj).1⟩⟩) (by omega)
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
  change 2 ≤ W.card at ht2
  have hW'_card : W'.card = W.card - 1 := card_erase_of_mem hwW
  let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
  let eXW := ∑ w' ∈ W', (G.neighborFinset w' ∩ X).card
  let eWS := ∑ w' ∈ W', (G.neighborFinset w' ∩ S).card
  have heX_ub : eXS + eXW ≤ IX_S.card * K + (X.card - K) := by
    have h := eXS_add_eXW_le htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
    simpa [K, IX, IX_S, S, W, W', eXS, eXW] using h
  have hDS : 2 * (Y.card + 1) * IX_S.card ≤ eXS + 2 * (Y.card + 1) * (X.card - K) := by
    have h := double_star_eXS_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
    simpa [K, IX, IX_S, S, eXS] using h
  have heW_lb : (W.card - 1) * K ≤ eXW + eWS := by
    rw [← hW'_card]
    dsimp only [eXW, eWS]
    rw [← sum_add_distrib]
    calc W'.card * K = ∑ _w' ∈ W', K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ w' ∈ W', (G.neighborFinset w').card := sum_le_sum fun w' _ => connectivity_le_neighbor_card w'
      _ ≤ ∑ w' ∈ W', ((G.neighborFinset w' ∩ X).card + (G.neighborFinset w' ∩ S).card) := sum_le_sum fun w' hw' => by
          have hw'notC : w' ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw').2).2 (List.mem_toFinset.mpr h)
          have hsub : G.neighborFinset w' ⊆ (G.neighborFinset w' ∩ X) ∪ (G.neighborFinset w' ∩ S) := by
            intro z hz
            have hadj : G.Adj w' z := (G.mem_neighborFinset w' z).mp hz
            have hzC : z ∈ C.toFinset := by
              by_contra hznotC
              exact hdom w' z hw'notC (fun h => hznotC (List.mem_toFinset.mpr h)) hadj
            by_cases hzX : z ∈ X
            · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
            · have hznotY : z ∉ Y := fun hzY =>
                hw'notC (List.mem_toFinset.mp (hXsub (hNsub z (mem_insert_of_mem hzY) ((G.mem_neighborFinset z w').mpr hadj.symm))))
              exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩)
          exact (card_le_card hsub).trans (card_union_le _ _)
  have hMantel : 2 * K * S.card ≤ 2 * eXS + S.card * S.card + 2 * eWS := by
    have hswapW : eWS = ∑ u ∈ S, (G.neighborFinset u ∩ W').card := by
      dsimp only [eWS]
      have h1 : ∀ w' ∈ W', (G.neighborFinset w' ∩ S).card = ∑ u ∈ S, if G.Adj w' u then 1 else 0 := by
        intro w' _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ u ∈ S, (G.neighborFinset u ∩ W').card = ∑ w' ∈ W', if G.Adj w' u then 1 else 0 := by
        intro u _; rw [← card_filter]; congr 1; ext w'; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun u hu => (h2 u hu).symm]
    have hS_deg_split : K * S.card ≤ eXS + ∑ u ∈ S, (G.neighborFinset u ∩ S).card + eWS := by
      rw [hswapW]
      dsimp only [eXS]
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc K * S.card = ∑ _u ∈ S, K := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := sum_le_sum fun u _ => connectivity_le_neighbor_card u
        _ ≤ ∑ u ∈ S, ((G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ S).card +
              (G.neighborFinset u ∩ W').card) := sum_le_sum fun u hu => by
            have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) ∪
                (G.neighborFinset u ∩ W') := by
              intro z hz
              have huz : G.Adj u z := (G.mem_neighborFinset u z).mp hz
              by_cases hzC : z ∈ C.toFinset
              · by_cases hzX : z ∈ X
                · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩))
                · by_cases hzY : z ∈ Y
                  · exact (Finset.disjoint_left.mp hdisjXS
                      (hNsub z (mem_insert_of_mem hzY) ((G.mem_neighborFinset z u).mpr huz.symm)) hu).elim
                  · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz,
                      mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩⟩))
              · have hzw : z ≠ w := fun e => Finset.disjoint_left.mp hdisjXS
                  (hNsub w (mem_insert_self w Y) ((G.mem_neighborFinset w u).mpr (e ▸ huz.symm))) hu
                exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_erase.mpr ⟨hzw, mem_sdiff.mpr ⟨mem_univ z, hzC⟩⟩⟩)
            have h1 := card_le_card hsub
            have h2 := card_union_le ((G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S)) (G.neighborFinset u ∩ W')
            have h3 := card_union_le (G.neighborFinset u ∩ X) (G.neighborFinset u ∩ S)
            omega
    have hM := mantel_triangleFree htri S
    have hm1 : 2 * (K * S.card) = 2 * K * S.card := by ring
    linarith
  by_contra! hall
  have h3r : 3 * IX_S.card ≤ S.card := by
    rw [hS_card]
    calc 3 * IX_S.card = ∑ _i ∈ IX_S, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ IX_S, segLen C X i := sum_le_sum fun i hi => by
          have h2 : 2 ≤ segLen C X i := (mem_filter.mp hi).2
          have hne2 : segLen C X i ≠ 2 := hall i (mem_filter.mp (mem_filter.mp hi).1).2
          omega
  by_cases ht_eq2 : W.card = 2
  · have hW'_one : W'.card = 1 := by omega
    obtain ⟨w2, hW'_eq⟩ := card_eq_one.mp hW'_one
    have hw2W' : w2 ∈ W' := hW'_eq.symm ▸ mem_singleton_self w2
    have hw2_notC : w2 ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw2W').2).2 (List.mem_toFinset.mpr h)
    have hw2_ne_w : w2 ≠ w := (mem_erase.mp hw2W').1
    have hWcard : W.card + C.length = Fintype.card V := by
      have h1 := card_sdiff_add_card_eq_card (subset_univ C.toFinset)
      rw [List.toFinset_card_of_nodup hC.2.1, card_univ] at h1
      exact h1
    let Ends := IX_S.image (segL C) ∪ IX_S.image (segR C X)
    have hEnds_sub : Ends ⊆ S := union_subset
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩)
      (fun z hz => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hz; exact hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).2.1⟩)
    have hEnds_card : Ends.card = 2 * IX_S.card := by
      have hL_inj : Set.InjOn (segL C) (IX_S : Set (Fin C.length)) := fun a _ b _ h =>
        Fin.ext (cycNext_inj (by have := hC.1; omega) a.isLt b.isLt ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
      have hR_inj : Set.InjOn (segR C X) (IX_S : Set (Fin C.length)) := by
        intro a ha b hb heq; by_contra hne
        have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
          (mem_filter.mp (mem_filter.mp (mem_coe.mp ha)).1).2
          (mem_filter.mp (mem_filter.mp (mem_coe.mp hb)).1).2 hne
        exact Finset.disjoint_left.mp hd (hends a ha).2.1 (heq ▸ (hends b hb).2.1)
      have hLR_disj : Disjoint (IX_S.image (segL C)) (IX_S.image (segR C X)) := by
        rw [Finset.disjoint_left]; intro z hL hR
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hL; obtain ⟨b, hb, heq⟩ := mem_image.mp hR
        by_cases hab : a = b
        · subst hab; exact (hends a ha).2.2.1 heq.symm
        · have hd := openArc_disjoint_openArc hC.2.1 hXsub hX2
            (mem_filter.mp (mem_filter.mp ha).1).2 (mem_filter.mp (mem_filter.mp hb).1).2 hab
          exact Finset.disjoint_left.mp hd (hends a ha).1 (heq ▸ (hends b hb).2.1)
      rw [card_union_of_disjoint hLR_disj, card_image_of_injOn hL_inj, card_image_of_injOn hR_inj]; omega
    have hw2_no_ends : Disjoint (G.neighborFinset w2) Ends := by
      rw [Finset.disjoint_left]; intro z hz hE
      have hadj : G.Adj w2 z := (G.mem_neighborFinset w2 z).mp hz
      rcases mem_union.mp hE with hL | hR
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hL
        have hiX : C[i.val]'i.isLt ∈ X := (mem_filter.mp (mem_filter.mp hi).1).2
        have hnotY : segL C i ∉ Y := fun hY =>
          Finset.disjoint_left.mp hdisjYS hY (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, (hends i hi).1⟩)
        obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := (hOpen i hiX).1 hnotY
        have hw2_notP : w2 ∉ P := fun h => (hPmem w2 h).elim hw2_ne_w hw2_notC
        have hQnd : (w2 :: P).Nodup := List.nodup_cons.mpr ⟨hw2_notP, hP.2.1⟩
        have hQchain : (w2 :: P).IsChain G.Adj :=
          List.isChain_cons.mpr ⟨fun a ha => by
            have : a = P.head hP.1 := by cases P with | nil => exact (hP.1 rfl).elim | cons hd tl => simp at ha; exact ha.symm
            rw [this, hPhead]; exact hadj, hP.2.2⟩
        exact hnoHam (hamiltonian_of_list_chain (w2 :: P) ⟨List.cons_ne_nil _ _, hQnd, hQchain⟩ (by simp [hPlen]; omega))
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hR
        let ni := nextX C X i
        have hniX : C[ni.val]'ni.isLt ∈ X := (arcLen_spec hXsub hX2 i).2.2.1
        have hprev : cycPrev C.length ni.val = (i.val + segLen C X i) % C.length := by
          have h1 := cycAdd_pred (by have := hC.1; omega) (arcLen_spec hXsub hX2 i).1 ni.isLt rfl
          simpa [segLen] using h1.symm
        have hsegR_eq : segR C X i = C[cycPrev C.length ni.val]'(cycPrev_lt (by have := hC.1; omega)) := by
          dsimp only [segR]; congr 1; exact hprev.symm
        have hnotY : C[cycPrev C.length ni.val]'(cycPrev_lt (by have := hC.1; omega)) ∉ Y := fun hY =>
          Finset.disjoint_left.mp hdisjYS hY (hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hi, hsegR_eq ▸ (hends i hi).2.1⟩)
        obtain ⟨P, hP, hPlen, hPhead, hPmem⟩ := (hOpen ni hniX).2 hnotY
        have hw2_notP : w2 ∉ P := fun h => (hPmem w2 h).elim hw2_ne_w hw2_notC
        have hQnd : (w2 :: P).Nodup := List.nodup_cons.mpr ⟨hw2_notP, hP.2.1⟩
        have hQchain : (w2 :: P).IsChain G.Adj :=
          List.isChain_cons.mpr ⟨fun a ha => by
            have : a = P.head hP.1 := by cases P with | nil => exact (hP.1 rfl).elim | cons hd tl => simp at ha; exact ha.symm
            rw [this, hPhead, ← hsegR_eq]; exact hadj, hP.2.2⟩
        exact hnoHam (hamiltonian_of_list_chain (w2 :: P) ⟨List.cons_ne_nil _ _, hQnd, hQchain⟩ (by simp [hPlen]; omega))
    have heWS_ub : eWS ≤ (W.card - 1) * (S.card - 2 * IX_S.card + 0) := by
      have hsub : G.neighborFinset w2 ∩ S ⊆ S \ Ends := by
        intro z hz; exact mem_sdiff.mpr ⟨(mem_inter.mp hz).2, Finset.disjoint_left.mp hw2_no_ends (mem_inter.mp hz).1⟩
      have hc := (card_le_card hsub).trans_eq (card_sdiff_of_subset hEnds_sub)
      rw [hEnds_card] at hc
      dsimp only [eWS]; rw [hW'_eq, sum_singleton, ht_eq2]; omega
    exact r2_zero_arith_3k4 K X.card Y.card IX_S.card S.card W.card eXS eXW eWS 0
      hK5 hK_le_X hr2 hIX_sum ht2 h3r (by omega) (Or.inl ⟨ht_eq2, rfl⟩) heX_ub hDS heW_lb heWS_ub hMantel
  · have ht3 : 3 ≤ W.card := by omega
    have heWS_ub : eWS ≤ (W.card - 1) * (S.card - 2 * IX_S.card + 2) := by
      rw [← hW'_card]
      calc eWS = ∑ w' ∈ W', (G.neighborFinset w' ∩ S).card := rfl
        _ ≤ ∑ _w' ∈ W', (S.card - 2 * IX_S.card + 2) := sum_le_sum fun w' hw' => by
            have h1 := (w'_hits_at_most_two_ends C hC w X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2c).2 w' hw'
            change (G.neighborFinset w' ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card) at h1
            omega
        _ = W'.card * (S.card - 2 * IX_S.card + 2) := by rw [sum_const, smul_eq_mul]
    exact r2_zero_arith_3k4 K X.card Y.card IX_S.card S.card W.card eXS eXW eWS 2
      hK5 hK_le_X hr2 hIX_sum ht2 h3r (by omega) (Or.inr ⟨ht3, rfl⟩) heX_ub hDS heW_lb heWS_ub hMantel
private lemma pigeonhole_finset_min {α : Type*} [DecidableEq α] (U : Finset α) (hU : U.Nonempty) (f : α → ℕ) :
    ∃ x ∈ U, U.card * f x ≤ ∑ y ∈ U, f y := by
  obtain ⟨x, hxU, hxmin⟩ := Finset.exists_min_image U f hU
  refine ⟨x, hxU, ?_⟩
  calc U.card * f x = ∑ _y ∈ U, f x := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ y ∈ U, f y := sum_le_sum hxmin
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
private lemma t2_w2_neighbor_forbids_adj_ends
    (C : List V) (hC : IsSimpleCycle G C)
    (r : SegReplace V) (w2 : V)
    (hcard : C.length + 2 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (hw : r.w ∉ C) (hw2 : w2 ∉ C) (hw2_ne : w2 ≠ r.w)
    (he1 : IsCycleEdge C r.x1 r.a) (he2 : IsCycleEdge C r.a r.b) (he3 : IsCycleEdge C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (u v : V) (he : IsCycleEdge C u v)
    (hu_a : u ≠ r.a) (hu_b : u ≠ r.b) (hv_a : v ≠ r.a) (hv_b : v ≠ r.b)
    (hcases : (G.Adj w2 u ∧ (G.Adj r.a v ∨ G.Adj r.b v)) ∨
              (G.Adj w2 v ∧ (G.Adj r.a u ∨ G.Adj r.b u))) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  classical
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_pair_by_edges C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : IsCycleEdge D u v := hDedge u v hu_a hu_b hv_a hv_b he
  have hab : G.Adj r.a r.b := isCycleEdge_adj hC he2
  have haC : r.a ∈ C := isCycleEdge_mem_left he2
  have hbC : r.b ∈ C := isCycleEdge_mem_right he2
  have hbuild : ∀ (P : List V) (hP : IsSimplePath G P), P.length = D.length →
      (∀ z, z ∈ P ↔ z ∈ D) → G.Adj w2 (P.head hP.1) →
      (G.Adj (P.getLast hP.1) r.a ∨ G.Adj (P.getLast hP.1) r.b) →
      ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
    intro P hP hPlen hPmem hw2_h hlast_ab
    have ha_notP : r.a ∉ P := fun h => by
      rcases (hDmem r.a).mp ((hPmem r.a).mp h) with hEq | ⟨_, hne, _⟩
      · exact hw (hEq ▸ haC)
      · exact hne rfl
    have hb_notP : r.b ∉ P := fun h => by
      rcases (hDmem r.b).mp ((hPmem r.b).mp h) with hEq | ⟨_, _, hne⟩
      · exact hw (hEq ▸ hbC)
      · exact hne rfl
    have hw2_notP : w2 ∉ P := fun h => by
      rcases (hDmem w2).mp ((hPmem w2).mp h) with hEq | ⟨hInC, _, _⟩
      · exact hw2_ne hEq
      · exact hw2 hInC
    rcases hlast_ab with hA | hB
    · let H := [w2] ++ P ++ [r.a, r.b]
      have h1_nd : ([w2] ++ P).Nodup := List.nodup_cons.mpr ⟨hw2_notP, hP.2.1⟩
      have hH_nd : H.Nodup := List.nodup_append.mpr ⟨h1_nd, by simp [hab.ne], fun z hz y hy heq => by
        subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases List.mem_cons.mp hz with rfl | hzP
        · rcases hy with rfl | rfl <;> exact hw2 (by assumption)
        · rcases hy with rfl | rfl; exact ha_notP hzP; exact hb_notP hzP⟩
      have h1_ch : ([w2] ++ P).IsChain G.Adj :=
        isChain_append_of_adj (List.isChain_singleton w2) hP.2.2 (by simp) hP.1 (by simpa using hw2_h)
      have hH_ch : H.IsChain G.Adj :=
        isChain_append_of_adj h1_ch (by simp [List.isChain_cons_cons, hab]) (by simp) (by simp)
          (by rw [List.getLast_append_of_ne_nil _ hP.1, List.head_cons]; exact hA)
      exact hamiltonian_of_list_chain H ⟨by simp [H], hH_nd, hH_ch⟩ (by simp [H, hPlen, hDlen]; omega)
    · let H := [w2] ++ P ++ [r.b, r.a]
      have h1_nd : ([w2] ++ P).Nodup := List.nodup_cons.mpr ⟨hw2_notP, hP.2.1⟩
      have hH_nd : H.Nodup := List.nodup_append.mpr ⟨h1_nd, by simp [hab.ne.symm], fun z hz y hy heq => by
        subst heq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases List.mem_cons.mp hz with rfl | hzP
        · rcases hy with rfl | rfl <;> exact hw2 (by assumption)
        · rcases hy with rfl | rfl; exact hb_notP hzP; exact ha_notP hzP⟩
      have h1_ch : ([w2] ++ P).IsChain G.Adj :=
        isChain_append_of_adj (List.isChain_singleton w2) hP.2.2 (by simp) hP.1 (by simpa using hw2_h)
      have hH_ch : H.IsChain G.Adj :=
        isChain_append_of_adj h1_ch (by simp [List.isChain_cons_cons, hab.symm]) (by simp) (by simp)
          (by rw [List.getLast_append_of_ne_nil _ hP.1, List.head_cons]; exact hB)
      exact hamiltonian_of_list_chain H ⟨by simp [H], hH_nd, hH_ch⟩ (by simp [H, hPlen, hDlen]; omega)
  rcases hcases with ⟨hwu, h_ab_v⟩ | ⟨hwv, h_ab_u⟩
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
    exact hbuild P hP hPlen hPmem (by rw [hPhead]; exact hwu)
      (by rw [hPlast]; exact h_ab_v.imp (fun h => h.symm) (fun h => h.symm))
  · obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_fwd D hD heD
    exact hbuild P hP hPlen hPmem (by rw [hPhead]; exact hwv)
      (by rw [hPlast]; exact h_ab_u.imp (fun h => h.symm) (fun h => h.symm))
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
    mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hR1 : segR C X i1 ∈ openArc C X i1 :=
    mem_image.mpr ⟨segLen C X i1, mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  have hL2 : segL C i2 ∈ openArc C X i2 :=
    mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, by omega⟩, rfl⟩
  have hR2 : segR C X i2 ∈ openArc C X i2 :=
    mem_image.mpr ⟨segLen C X i2, mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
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
private lemma t2_double_insertion_fwd_hamiltonian
    (C : List V) (hC : IsSimpleCycle G C)
    (r : SegReplace V) (w2 : V)
    (hcard : C.length + 2 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (hw : r.w ∉ C) (hw2 : w2 ∉ C) (hw2_ne : w2 ≠ r.w)
    (he1 : IsCycleEdge C r.x1 r.a) (he2 : IsCycleEdge C r.a r.b) (he3 : IsCycleEdge C r.b r.x2)
    (hadj1 : G.Adj r.x1 r.w) (hadj2 : G.Adj r.w r.x2)
    (uLast vLast : V) (heLast : IsCycleEdge C uLast vLast)
    (hu_a : uLast ≠ r.a) (hu_b : uLast ≠ r.b) (hv_a : vLast ≠ r.a) (hv_b : vLast ≠ r.b)
    (hcross : G.Adj r.a uLast) (hw2_v : G.Adj vLast w2) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  obtain ⟨D, hD, hDlen, hDmem, hDedge⟩ :=
    cycle_replace_pair_by_edges C hC hC4 r hw he1 he2 he3 hadj1 hadj2
  have heD : IsCycleEdge D uLast vLast := hDedge uLast vLast hu_a hu_b hv_a hv_b heLast
  obtain ⟨P, hP, hPlen, hPhead, hPlast, hPmem⟩ := cycle_cut_path_rev D hD heD
  have hab : G.Adj r.a r.b := isCycleEdge_adj hC he2
  have ha_inC : r.a ∈ C := isCycleEdge_mem_left he2
  have hb_inC : r.b ∈ C := isCycleEdge_mem_right he2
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
  have hH_nd : ([r.b, r.a] ++ P ++ [w2]).Nodup := by
    have h1 : ([r.b, r.a] ++ P).Nodup := by
      simp only [List.cons_append, List.nil_append, List.nodup_cons, List.mem_cons, not_or]
      exact ⟨⟨hab.ne.symm, hb_notP⟩, ha_notP, hP.2.1⟩
    refine List.nodup_append.mpr ⟨h1, List.nodup_singleton w2, fun z hz1 y hyw heq => ?_⟩
    simp only [List.mem_singleton] at hyw; subst hyw; subst heq
    simp only [List.cons_append, List.nil_append, List.mem_cons] at hz1
    rcases hz1 with h1 | h2 | h3
    · exact hw2 (h1 ▸ hb_inC)
    · exact hw2 (h2 ▸ ha_inC)
    · exact hw2_notP h3
  have h1ch : ([r.b, r.a] ++ P).IsChain G.Adj :=
    isChain_append_of_adj (by simp [List.isChain_cons_cons, hab.symm]) hP.2.2 (by simp) hP.1
      (by rw [List.getLast_cons (by simp), List.getLast_singleton, hPhead]; exact hcross)
  have hH_ch : ([r.b, r.a] ++ P ++ [w2]).IsChain G.Adj :=
    isChain_append_of_adj h1ch (List.isChain_singleton w2) (by simp) (by simp)
      (by rw [List.getLast_append_of_ne_nil _ hP.1, hPlast, List.head_singleton]; exact hw2_v)
  have hH_len : ([r.b, r.a] ++ P ++ [w2]).length = Fintype.card V := by
    simp only [List.length_append, List.length_cons, List.length_nil, hPlen, hDlen]; omega
  exact hamiltonian_of_list_chain ([r.b, r.a] ++ P ++ [w2]) ⟨by simp, hH_nd, hH_ch⟩ hH_len
private lemma t2_double_insertion_no_cross
    (C : List V) (hC : IsSimpleCycle G C)
    (w w2 : V) (hw : w ∉ C) (hw2 : w2 ∉ C) (hw_ne : w2 ≠ w)
    (hcard : C.length + 2 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (X : Finset V) (hXsub : X ⊆ C.toFinset) (hX2 : 2 ≤ X.card)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (i j : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) (hjX : C[j.val]'j.isLt ∈ X)
    (hi_len : segLen C X i = 2) (hj_len : 2 ≤ segLen C X j) (hij : i ≠ j)
    (hw_i1 : G.Adj w (C[i.val]'i.isLt))
    (hw_i2 : G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt)) :
    (G.Adj w2 (C[(nextX C X j).val]'(nextX C X j).isLt) → ¬ G.Adj (segL C i) (segR C X j)) ∧
    (G.Adj w2 (C[j.val]'j.isLt) → ¬ G.Adj (segR C X i) (segL C j)) := by
  let r : SegReplace V :=
    { x1 := C[i.val]'i.isLt, a := segL C i, b := segR C X i,
      x2 := C[(nextX C X i).val]'(nextX C X i).isLt, w := w }
  obtain ⟨he1, he3, he2_imp⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i hiX
  have he2 := he2_imp hi_len
  obtain ⟨hej1, hej3, _⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b j hjX
  have hdisj := seg_disjoint_of_ne C hC X hXsub hX2 j i hjX hiX hj_len (by omega) hij.symm
  refine ⟨fun hw2_j hcross => hnoHam ?_, fun hw2_j hcross => hnoHam ?_⟩
  · exact t2_double_insertion_fwd_hamiltonian C hC r w2 hcard hC4 hw hw2 hw_ne
      he1 he2 he3 hw_i1.symm hw_i2
      (segR C X j) (C[(nextX C X j).val]'(nextX C X j).isLt) hej3
      hdisj.2.2.1 hdisj.2.2.2.1 hdisj.2.2.2.2.2.2.1 hdisj.2.2.2.2.2.2.2 hcross hw2_j.symm
  · exact t2_double_insertion_rev_hamiltonian C hC r w2 hcard hC4 hw hw2 hw_ne
      he1 he2 he3 hw_i1.symm hw_i2
      (C[j.val]'j.isLt) (segL C j) hej1
      hdisj.2.2.2.2.1 hdisj.2.2.2.2.2.1 hdisj.1 hdisj.2.1 hcross hw2_j.symm
private lemma t2_no_w2_seg_ends [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C)
    (w w2 : V) (hw2 : w2 ∉ C) (hw_ne : w2 ≠ w)
    (hcard : C.length + 2 = Fintype.card V)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)) ∈ X))
    (hHop : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ X →
      (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C) ∧
      (C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∉ Y →
        ∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
          P.length = C.length + 1 ∧
          P.head hP.1 = C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := i.isLt; omega)) ∧
          ∀ z ∈ P, z = w ∨ z ∈ C))
    (i : Fin C.length) (hiX : C[i.val]'i.isLt ∈ X) (hi2 : 2 ≤ segLen C X i) :
    ¬ G.Adj w2 (segL C i) ∧ ¬ G.Adj w2 (segR C X i) := by
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  have hiS : i ∈ ((univ : Finset (Fin C.length)).filter (fun j => C[j.val]'j.isLt ∈ X)).filter
      (fun j => 2 ≤ segLen C X j) := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i, hiX⟩, hi2⟩
  have hL_inS : segL C i ∈ C.toFinset \ (X ∪ Y) := hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hiS, (hends i hiS).1⟩
  have hR_inS : segR C X i ∈ C.toFinset \ (X ∪ Y) := hS_eq.symm ▸ mem_biUnion.mpr ⟨i, hiS, (hends i hiS).2.1⟩
  have hL_notY : segL C i ∉ Y := fun h => (mem_sdiff.mp hL_inS).2 (mem_union_right X h)
  have hR_notY : segR C X i ∉ Y := fun h => (mem_sdiff.mp hR_inS).2 (mem_union_right X h)
  have hkill : ∀ u : V, G.Adj w2 u →
      (∃ (P : List V) (hP : P ≠ [] ∧ P.Nodup ∧ P.IsChain G.Adj),
        P.length = C.length + 1 ∧ P.head hP.1 = u ∧ ∀ z ∈ P, z = w ∨ z ∈ C) → False := by
    intro u hadj ⟨P, hP, hPlen, hPhd, hPmem⟩
    have hw2_notP : w2 ∉ P := fun h => (hPmem w2 h).elim hw_ne hw2
    have hch : (w2 :: P).IsChain G.Adj := List.isChain_cons.mpr ⟨fun x hx => by
      have hx' : x = P.head hP.1 := by
        rw [List.head?_eq_some_head hP.1] at hx; exact (Option.some.inj hx).symm
      rw [hx', hPhd]; exact hadj, hP.2.2⟩
    exact hnoHam (hamiltonian_of_list_chain (w2 :: P)
      ⟨List.cons_ne_nil w2 P, List.nodup_cons.mpr ⟨hw2_notP, hP.2.1⟩, hch⟩ (by simp [hPlen, hcard]))
  refine ⟨fun hadj => hkill (segL C i) hadj ((hHop i hiX).1 hL_notY), fun hadj => ?_⟩
  have hnxX : C[(nextX C X i).val]'(nextX C X i).isLt ∈ X := (arcLen_spec hXsub hX2 i).2.2.1
  have hR_eq : segR C X i =
      C[((nextX C X i).val + C.length - 1) % C.length]'(Nat.mod_lt _ (by have := hC.1; omega)) := by
    dsimp only [segR, nextX]
    congr 1
    have h2a : 2 ≤ arcLen C X i := two_le_arcLen hXsub hX2 hW1b i hiX
    have hlt : arcLen C X i < C.length := (arcLen_spec hXsub hX2 i).2.1
    have hprev := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length)
      (by have := hC.1; omega) (Nat.mod_lt _ (by have := hC.1; omega))
    unfold cycPrev cycNext at hprev
    have hadd : segLen C X i + 1 = arcLen C X i := by unfold segLen; omega
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, hadd]
    rw [hmod] at hprev
    exact hprev.symm
  rw [hR_eq] at hR_notY hadj
  exact hkill _ hadj ((hHop (nextX C X i) hnxX).2 hR_notY)
private lemma mantel_S_bound [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (w : V)
    (X Y : Finset V) (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) :
    let K := vertexConnectivity G
    let S := C.toFinset \ (X ∪ Y)
    let W' := (univ \ C.toFinset).erase w
    2 * K * S.card ≤ 2 * (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + S.card * S.card +
      2 * (∑ u ∈ W', (G.neighborFinset u ∩ S).card) := by
  classical
  let K := vertexConnectivity G
  let S := C.toFinset \ (X ∪ Y)
  let W' := (univ \ C.toFinset).erase w
  have hm := mantel_triangleFree htri S
  have hswap : ∑ u ∈ S, (G.neighborFinset u ∩ W').card = ∑ x ∈ W', (G.neighborFinset x ∩ S).card := by
    have h1 : ∀ u ∈ S, (G.neighborFinset u ∩ W').card = ∑ x ∈ W', if G.Adj u x then 1 else 0 := by
      intro u _; rw [← card_filter]; congr 1; ext x; simp [mem_inter, G.mem_neighborFinset, and_comm]
    have h2 : ∀ x ∈ W', (G.neighborFinset x ∩ S).card = ∑ u ∈ S, if G.Adj u x then 1 else 0 := by
      intro x _; rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
    rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun x hx => (h2 x hx).symm]
  have hsum_deg : ∑ u ∈ S, (G.neighborFinset u).card ≤
      (∑ u ∈ S, (G.neighborFinset u ∩ X).card) + (∑ u ∈ S, (G.neighborFinset u ∩ S).card) +
      (∑ x ∈ W', (G.neighborFinset x ∩ S).card) := by
    rw [← hswap, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun u huS => ?_
    have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) ∪ (G.neighborFinset u ∩ W') := by
      intro z hz
      by_cases hzC : z ∈ C.toFinset
      · by_cases hzX : z ∈ X
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩))
        · have hznotY : z ∉ Y := fun hy =>
            (mem_sdiff.mp huS).2 (mem_union_left Y (hNsub z (mem_insert_of_mem hy)
              ((G.mem_neighborFinset z u).mpr ((G.mem_neighborFinset u z).mp hz).symm)))
          exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩))
      · have hz_ne_w : z ≠ w := fun e => by
          rw [e] at hz
          exact (mem_sdiff.mp huS).2 (mem_union_left Y (hNsub w (mem_insert_self w Y)
            ((G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp hz).symm)))
        exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_erase.mpr ⟨hz_ne_w, mem_sdiff.mpr ⟨mem_univ z, hzC⟩⟩⟩)
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hKS : S.card * K ≤ ∑ u ∈ S, (G.neighborFinset u).card := by
    calc S.card * K = ∑ _u ∈ S, K := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ u ∈ S, (G.neighborFinset u).card := sum_le_sum fun u _ => connectivity_le_neighbor_card (G := G) u
  linarith only [hm, hsum_deg, hKS]
omit [Fintype V] in
private def segMid (C : List V) (i : Fin C.length) : V :=
  C[(i.val + 2) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt))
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
    simp only [openArc, hi2, mem_image, mem_Icc, mem_insert, mem_singleton, segL, segR, cycNext]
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
    simp only [openArc, hj3, mem_image, mem_Icc, mem_insert, mem_singleton, segL, segMid, segR, cycNext]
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
omit [Fintype V] in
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
      (by simp [isNClique_iff, isClique_iff, Set.Pairwise, ha1, ha2, hadj,
        ha1.symm, ha2.symm, hadj.symm, ha1.ne, ha2.ne, hadj.ne, ha1.ne.symm, ha2.ne.symm, hadj.ne.symm])
  have hA_le : 2 * A.card ≤ L + L % 2 := by
    have h := no_consec_card_le_sharp L A hno_consec; omega
  have hsub : G.neighborFinset v ∩ (Finset.Icc a b).image
      (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ hc0)) ⊆ A.image f := by
    intro z hz
    obtain ⟨hzv, hza⟩ := mem_inter.mp hz
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hza
    have hm' := mem_Icc.mp hm
    refine mem_image.mpr ⟨⟨m - a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa [f, Nat.add_sub_of_le hm'.1] using (G.mem_neighborFinset v _).mp hzv
    · simp [f, Nat.add_sub_of_le hm'.1]
  have hc_le : (G.neighborFinset v ∩ (Finset.Icc a b).image
      (fun m => C[(j.val + m) % C.length]'(Nat.mod_lt _ hc0))).card ≤ A.card :=
    (card_le_card hsub).trans card_image_le
  dsimp only; omega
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
      (by simp [isNClique_iff, isClique_iff, Set.Pairwise, h1, h2, hab,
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
      ⟨fun h1 => htri {w', segL C j, segMid C j} (by simp [isNClique_iff, isClique_iff,
        Set.Pairwise, h1, hm, ha1, h1.symm, hm.symm, ha1.symm, h1.ne, hm.ne, ha1.ne, h1.ne.symm, hm.ne.symm, ha1.ne.symm]),
       fun h2 => htri {w', segMid C j, segR C X j} (by simp [isNClique_iff, isClique_iff,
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
      have hm' := mem_Icc.mp hm
      by_cases hm1 : m = 1
      · subst hm1; exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hzw, mem_singleton.mpr rfl⟩))
      · by_cases hml : m = segLen C X j
        · subst hml; exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hzw, mem_singleton.mpr rfl⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hzw, mem_image.mpr ⟨m, mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩⟩)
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
      (by simp [isNClique_iff, isClique_iff, Set.Pairwise, h1, h2, hab_i,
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
      · refine ⟨fun h => htri {segL C i, segL C j, segMid C j} (by simp [isNClique_iff,
            isClique_iff, Set.Pairwise, h, h.symm, hma, hma.symm, hajmj, hajmj.symm,
            h.ne, h.ne.symm, hma.ne, hma.ne.symm, hajmj.ne, hajmj.ne.symm]),
          fun h => hW3_1'.2 ⟨h.symm, hma.symm⟩,
          fun h => htri {segL C i, segMid C j, segR C X j} (by simp [isNClique_iff,
            isClique_iff, Set.Pairwise, h, h.symm, hma, hma.symm, hmjbj, hmjbj.symm,
            h.ne, h.ne.symm, hma.ne, hma.ne.symm, hmjbj.ne, hmjbj.ne.symm]),
          fun h => hW3_2'.1 ⟨hma.symm, h.symm⟩⟩
      · refine ⟨fun h => hW3_1'.1 ⟨h.symm, hmb.symm⟩,
          fun h => htri {segR C X i, segL C j, segMid C j} (by simp [isNClique_iff,
            isClique_iff, Set.Pairwise, h, h.symm, hmb, hmb.symm, hajmj, hajmj.symm,
            h.ne, h.ne.symm, hmb.ne, hmb.ne.symm, hajmj.ne, hajmj.ne.symm]),
          fun h => hW3_2'.2 ⟨hmb.symm, h.symm⟩,
          fun h => htri {segR C X i, segMid C j, segR C X j} (by simp [isNClique_iff,
            isClique_iff, Set.Pairwise, h, h.symm, hmb, hmb.symm, hmjbj, hmjbj.symm,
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
      card_pos.mpr ⟨C[j.val]'j.isLt, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hends j hj).2.2.2.1.symm,
        (mem_filter.mp (mem_filter.mp hj).1).2⟩⟩
    have hR : 1 ≤ (G.neighborFinset (segR C X j) ∩ X).card :=
      card_pos.mpr ⟨C[(nextX C X j).val]'(nextX C X j).isLt,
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
    rw [sum_comm, mul_sum]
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
        have hm' := mem_Icc.mp hm
        by_cases hm1 : m = 1
        · subst hm1; exact (hL_not ((G.mem_neighborFinset _ _).mp hza)).elim
        · exact mem_inter.mpr ⟨hza, mem_image.mpr ⟨m, mem_Icc.mpr ⟨by omega, hm'.2⟩, rfl⟩⟩
      have h1 := tri_free_subarc_deg_le htri C hC X hXsub hX2 j' 2 (segLen C X j') (by omega) le_rfl (by omega) (segL C j)
      have h2 := card_le_card hsub; change 2 * (G.neighborFinset (segL C j) ∩ subL).card ≤ _ at h1; omega
    · let subR := (Finset.Icc 1 (segLen C X j' - 1)).image
        (fun m => C[(j'.val + m) % C.length]'(Nat.mod_lt _ hc0))
      have hsub : G.neighborFinset (segR C X j) ∩ openArc C X j' ⊆ G.neighborFinset (segR C X j) ∩ subR := by
        intro z hz; obtain ⟨hza, hzo⟩ := mem_inter.mp hz; obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
        have hm' := mem_Icc.mp hm
        by_cases hml : m = segLen C X j'
        · subst hml; exact (hR_not ((G.mem_neighborFinset _ _).mp hza)).elim
        · exact mem_inter.mpr ⟨hza, mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm'.1, by omega⟩, rfl⟩⟩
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
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      obtain ⟨ho, hLM, hMR, hLR, _, _, _, _⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hj).2
      have h1 : ∀ u ∈ W', (G.neighborFinset u ∩ openArc C X j).card =
          ∑ z ∈ openArc C X j, if G.Adj u z then 1 else 0 := fun u _ => by
        rw [← card_filter]; congr 1; ext z; simp [mem_inter, G.mem_neighborFinset, and_comm]
      have h2 : ∀ z ∈ openArc C X j, (G.neighborFinset z ∩ W').card =
          ∑ u ∈ W', if G.Adj u z then 1 else 0 := fun z _ => by
        rw [← card_filter]; congr 1; ext u; simp [mem_inter, G.mem_neighborFinset, adj_comm, and_comm]
      rw [sum_congr rfl h1, sum_comm, sum_congr rfl fun z hz => (h2 z hz).symm,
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
      rw [hLHS, sum_comm, ← hRHS]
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
            exact htri {z, segL C i, segR C X i} (by simp [isNClique_iff, isClique_iff,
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
          rw [sum_comm, sum_add_distrib, sum_const, smul_eq_mul]; ring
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
private lemma t2_weapons_hends [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (w w2 : V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) (hX2 : 2 ≤ X.card)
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
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (hW'_eq : (univ \ C.toFinset).erase w = {w2})
    (hw2_no_ends : ∀ i ∈ segIXS C X, ¬ G.Adj w2 (segL C i) ∧ ¬ G.Adj w2 (segR C X i))
    (hgoodR2_lb :
      (segR2 C X).card - 2 * (X.card - vertexConnectivity G) ≤
      ((segR2 C X).filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt))).card)
    (hgood_r3mid_ends0 : ∀ i ∈ (segR2 C X).filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt)),
      ∀ j ∈ (segR3 C X).filter (fun j => G.Adj w2 (segMid C j)),
      (G.neighborFinset (segL C j) ∩ openArc C X i).card + (G.neighborFinset (segR C X j) ∩ openArc C X i).card = 0) :
    let K := vertexConnectivity G
    let R2 := segR2 C X
    let R3 := segR3 C X
    let R4 := segR4 C X
    let r4_sum := ∑ j ∈ R4, segLen C X j
    let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
    let R3_mid := R3.filter (fun j => G.Adj w2 (segMid C j))
    let eXS_ends := (∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
      (∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card))
    let E_mnm := ∑ j ∈ R3 \ R3_mid, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card
    (R3.card + R4.card) * (2 * K + r4_odd) + 2 * R3_mid.card * (R2.card - 2 * (X.card - K)) + 2 * E_mnm ≤
      eXS_ends + (R3.card + R4.card) * (2 * R2.card + 2 * R3.card + r4_sum) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  let K := vertexConnectivity G
  let IX := segIX C X
  let IX_S := segIXS C X
  let R2 := segR2 C X
  let R3 := segR3 C X
  let R4 := segR4 C X
  let S := C.toFinset \ (X ∪ Y)
  let W' := (univ \ C.toFinset).erase w
  let r4_sum := ∑ j ∈ R4, segLen C X j
  let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
  let goodR2 := R2.filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt))
  let R3_mid := R3.filter (fun j => G.Adj w2 (segMid C j))
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, _ at hends
  have hprev_eq : ∀ i ∈ IX_S, segR C X i = C[cycPrev C.length (nextX C X i).val]'(cycPrev_lt hc0) := by
    intro i hi
    have h2a := two_le_arcLen hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hi).1).2
    dsimp only [segR, nextX]; congr 1
    have hp := cycPrev_cycNext (c := C.length) (i := (i.val + segLen C X i) % C.length) (by omega) (Nat.mod_lt _ hc0)
    unfold cycNext at hp
    have hmod : ((i.val + segLen C X i) % C.length + 1) % C.length = (i.val + arcLen C X i) % C.length := by
      rw [Nat.mod_add_mod, Nat.add_assoc, show segLen C X i + 1 = arcLen C X i by unfold segLen; omega]
    rw [← hmod]; exact hp.symm
  have hdisj23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun j h2 h3 => by
    have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h3).2; clear * - a b; omega
  have hdisj24 : Disjoint R2 R4 := Finset.disjoint_left.mpr fun j h2 h4 => by
    have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h4).2; clear * - a b; omega
  have hdisj34 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun j h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; clear * - a b; omega
  have hunion : R2 ∪ R3 ∪ R4 = IX_S := by
    ext j; simp only [mem_union, mem_filter, R2, R3, R4, segR2, segR3, segR4]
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
  have hodd_sum : r4_odd = ∑ j ∈ R4, segLen C X j % 2 := by
    dsimp only [r4_odd]; rw [card_filter]
    exact sum_congr rfl fun j _ => by by_cases h : segLen C X j % 2 = 1 <;> [rw [if_pos h, h]; (rw [if_neg h]; omega)]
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
    · let subL := (Finset.Icc 2 (segLen C X j')).image (fun m => C[(j'.val + m) % C.length]'(Nat.mod_lt _ hc0))
      have hsub : G.neighborFinset (segL C j) ∩ openArc C X j' ⊆ G.neighborFinset (segL C j) ∩ subL := by
        intro z hz; obtain ⟨hza, hzo⟩ := mem_inter.mp hz; obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
        have hm' := mem_Icc.mp hm
        by_cases hm1 : m = 1
        · subst hm1; exact (hL_not ((G.mem_neighborFinset _ _).mp hza)).elim
        · exact mem_inter.mpr ⟨hza, mem_image.mpr ⟨m, mem_Icc.mpr ⟨by omega, hm'.2⟩, rfl⟩⟩
      have h1 := tri_free_subarc_deg_le htri C hC X hXsub hX2 j' 2 (segLen C X j') (by omega) le_rfl (by omega) (segL C j)
      have h2 := card_le_card hsub; dsimp only [subL] at h2; dsimp only at h1; clear * - h1 h2 h2'; omega
    · let subR := (Finset.Icc 1 (segLen C X j' - 1)).image (fun m => C[(j'.val + m) % C.length]'(Nat.mod_lt _ hc0))
      have hsub : G.neighborFinset (segR C X j) ∩ openArc C X j' ⊆ G.neighborFinset (segR C X j) ∩ subR := by
        intro z hz; obtain ⟨hza, hzo⟩ := mem_inter.mp hz; obtain ⟨m, hm, rfl⟩ := mem_image.mp hzo
        have hm' := mem_Icc.mp hm
        by_cases hml : m = segLen C X j'
        · subst hml; exact (hR_not ((G.mem_neighborFinset _ _).mp hza)).elim
        · exact mem_inter.mpr ⟨hza, mem_image.mpr ⟨m, mem_Icc.mpr ⟨hm'.1, by omega⟩, rfl⟩⟩
      have h1 := tri_free_subarc_deg_le htri C hC X hXsub hX2 j' 1 (segLen C X j' - 1) le_rfl (by omega) (by omega) (segR C X j)
      have h2 := card_le_card hsub; dsimp only [subR] at h2; dsimp only at h1; clear * - h1 h2 h2'; omega
  have hdeg_base : ∀ j ∈ IX_S,
      2 * K ≤ ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) +
        (∑ i ∈ R2, ((G.neighborFinset (segL C j) ∩ openArc C X i).card + (G.neighborFinset (segR C X j) ∩ openArc C X i).card)) +
        (2 * R3.card + r4_sum - r4_odd) := by
    intro j hj
    have hno := hw2_no_ends j hj
    have hdeg_end : ∀ u : V, u ∈ S → ¬ G.Adj w2 u →
        K ≤ (G.neighborFinset u ∩ X).card + (∑ i ∈ R2, (G.neighborFinset u ∩ openArc C X i).card) +
          (∑ j' ∈ R3, (G.neighborFinset u ∩ openArc C X j').card) +
          (∑ j' ∈ R4, (G.neighborFinset u ∩ openArc C X j').card) := by
      intro u huS hnu
      have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) := by
        intro z hz
        by_cases hzC : z ∈ C.toFinset
        · by_cases hzX : z ∈ X
          · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
          · have hzY : z ∉ Y := fun hy => (mem_sdiff.mp huS).2 (mem_union_left Y
              (hNsub z (mem_insert_of_mem hy) ((G.mem_neighborFinset z u).mpr ((G.mem_neighborFinset u z).mp hz).symm)))
            exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩⟩)
        · have hzw : z ≠ w := fun e => (mem_sdiff.mp huS).2 (mem_union_left Y
            (hNsub w (mem_insert_self w Y) ((G.mem_neighborFinset w u).mpr (e ▸ ((G.mem_neighborFinset u z).mp hz).symm))))
          have hzW' : z ∈ (univ \ C.toFinset).erase w := mem_erase.mpr ⟨hzw, mem_sdiff.mpr ⟨mem_univ z, hzC⟩⟩
          rw [hW'_eq, mem_singleton] at hzW'
          exact (hnu (hzW' ▸ ((G.mem_neighborFinset u z).mp hz).symm)).elim
      have hc := (connectivity_le_neighbor_card u).trans ((card_le_card hsub).trans (card_union_le _ _))
      have hSp : (G.neighborFinset u ∩ S).card =
          (∑ i ∈ R2, (G.neighborFinset u ∩ openArc C X i).card) +
          (∑ j' ∈ R3, (G.neighborFinset u ∩ openArc C X j').card) +
          (∑ j' ∈ R4, (G.neighborFinset u ∩ openArc C X j').card) := by
        have hd : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun i => G.neighborFinset u ∩ openArc C X i) :=
          fun a ha b hb hne => (hdisj_oa ha hb hne).mono inter_subset_right inter_subset_right
        rw [hS_eq, Finset.inter_biUnion, card_biUnion hd, ← hunion,
          sum_union (Finset.disjoint_union_left.mpr ⟨hdisj24, hdisj34⟩), sum_union hdisj23]
      clear * - hc hSp; omega
    have dL := hdeg_end (segL C j) (hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hj, (hends j hj).1⟩) hno.1
    have dR := hdeg_end (segR C X j) (hS_eq.symm ▸ mem_biUnion.mpr ⟨j, hj, (hends j hj).2.1⟩) hno.2
    have h3 : (∑ j' ∈ R3, (G.neighborFinset (segL C j) ∩ openArc C X j').card) +
        (∑ j' ∈ R3, (G.neighborFinset (segR C X j) ∩ openArc C X j').card) ≤ 2 * R3.card := by
      rw [← sum_add_distrib, show 2 * R3.card = ∑ _j' ∈ R3, 2 by rw [sum_const, smul_eq_mul, mul_comm]]
      refine sum_le_sum fun j' hj' => ?_
      have h1 := hend_arc_le j hj j' (mem_filter.mp hj').1
      rw [(mem_filter.mp hj').2] at h1; clear * - h1; omega
    have h4 : (∑ j' ∈ R4, (G.neighborFinset (segL C j) ∩ openArc C X j').card) +
        (∑ j' ∈ R4, (G.neighborFinset (segR C X j) ∩ openArc C X j').card) + r4_odd ≤ r4_sum := by
      rw [← sum_add_distrib, hodd_sum, ← sum_add_distrib]
      exact sum_le_sum fun j' hj' => by
        have h1 := hend_arc_le j hj j' (mem_filter.mp hj').1; clear * - h1; omega
    rw [sum_add_distrib]; clear * - dL dR h3 h4; omega
  have hr2_le2 : ∀ j ∈ IX_S, ∀ i ∈ R2,
      (G.neighborFinset (segL C j) ∩ openArc C X i).card + (G.neighborFinset (segR C X j) ∩ openArc C X i).card ≤ 2 := by
    intro j hj i hi
    have h1 := hend_arc_le j hj i (mem_filter.mp hi).1
    rw [(mem_filter.mp hi).2] at h1; clear * - h1; omega
  have hodd_le_sum : r4_odd ≤ r4_sum := by
    have h1 : r4_odd ≤ R4.card := card_le_card (filter_subset _ _)
    have h2 : 4 * R4.card ≤ r4_sum := by
      dsimp only [r4_sum]; calc 4 * R4.card = ∑ _j' ∈ R4, 4 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun j' hj' => (mem_filter.mp hj').2
    clear * - h1 h2; omega
  have hR3_mid_sum : R3_mid.card * (2 * K + r4_odd) + 2 * R3_mid.card * (R2.card - 2 * (X.card - K)) ≤
      (∑ j ∈ R3_mid, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
      R3_mid.card * (2 * R2.card + 2 * R3.card + r4_sum) := by
    rw [show R3_mid.card * (2 * K + r4_odd) + 2 * R3_mid.card * (R2.card - 2 * (X.card - K)) =
        ∑ _j ∈ R3_mid, (2 * K + r4_odd + 2 * (R2.card - 2 * (X.card - K))) by
      rw [sum_const, smul_eq_mul]; ring]
    rw [show (∑ j ∈ R3_mid, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
        R3_mid.card * (2 * R2.card + 2 * R3.card + r4_sum) =
        ∑ j ∈ R3_mid, (((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) +
          (2 * R2.card + 2 * R3.card + r4_sum)) by
      rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]]
    refine sum_le_sum fun j hj => ?_
    have hjS := (mem_filter.mp (mem_filter.mp hj).1).1
    have hd := hdeg_base j hjS
    have hR2_bd : ∑ i ∈ R2, ((G.neighborFinset (segL C j) ∩ openArc C X i).card +
          (G.neighborFinset (segR C X j) ∩ openArc C X i).card) ≤ 2 * (R2.card - goodR2.card) := by
      have hsplit : R2 = goodR2 ∪ (R2 \ goodR2) := (union_sdiff_of_subset (show goodR2 ⊆ R2 from filter_subset _ _)).symm
      conv_lhs => rw [hsplit]
      rw [sum_union disjoint_sdiff]
      have h0 : ∑ i ∈ goodR2, ((G.neighborFinset (segL C j) ∩ openArc C X i).card +
          (G.neighborFinset (segR C X j) ∩ openArc C X i).card) = 0 :=
        sum_eq_zero fun i hi => hgood_r3mid_ends0 i hi j hj
      rw [h0, zero_add]
      calc ∑ i ∈ R2 \ goodR2, ((G.neighborFinset (segL C j) ∩ openArc C X i).card +
            (G.neighborFinset (segR C X j) ∩ openArc C X i).card)
          ≤ ∑ _i ∈ R2 \ goodR2, 2 := sum_le_sum fun i hi => hr2_le2 j hjS i (mem_sdiff.mp hi).1
        _ = 2 * (R2.card - goodR2.card) := by rw [sum_const, smul_eq_mul, card_sdiff_of_subset (show goodR2 ⊆ R2 from filter_subset _ _), mul_comm]
    have hgood_le : goodR2.card ≤ R2.card := card_le_card (filter_subset _ _)
    change R2.card - 2 * (X.card - K) ≤ goodR2.card at hgoodR2_lb
    clear * - hd hR2_bd hodd_le_sum hgoodR2_lb hgood_le; omega
  have hR3_nm_sum : (R3.card - R3_mid.card) * (2 * K + r4_odd) +
      2 * (∑ j ∈ R3 \ R3_mid, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) ≤
      (∑ j ∈ R3 \ R3_mid, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
      (R3.card - R3_mid.card) * (2 * R2.card + 2 * R3.card + r4_sum) := by
    have hcs : (R3 \ R3_mid).card = R3.card - R3_mid.card := card_sdiff_of_subset (show R3_mid ⊆ R3 from filter_subset _ _)
    rw [← hcs, mul_sum, ← smul_eq_mul, ← sum_const, ← sum_add_distrib,
      show (∑ j ∈ R3 \ R3_mid, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
          (R3 \ R3_mid).card * (2 * R2.card + 2 * R3.card + r4_sum) =
          ∑ j ∈ R3 \ R3_mid, (((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) +
            (2 * R2.card + 2 * R3.card + r4_sum)) by
        rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]]
    refine sum_le_sum fun j hj => ?_
    have hjR3 := (mem_sdiff.mp hj).1; have hjS := (mem_filter.mp hjR3).1
    have hd := hdeg_base j hjS
    have hR2_bd : (∑ i ∈ R2, ((G.neighborFinset (segL C j) ∩ openArc C X i).card +
          (G.neighborFinset (segR C X j) ∩ openArc C X i).card)) +
        2 * (∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) ≤ 2 * R2.card := by
      rw [mul_sum, ← sum_add_distrib, show 2 * R2.card = ∑ _i ∈ R2, 2 by rw [sum_const, smul_eq_mul, mul_comm]]
      refine sum_le_sum fun i hi => ?_
      have hex := r2_r3_mid_exclusion htri C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW3 i j
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2
        (mem_filter.mp (mem_filter.mp hjS).1).2 (mem_filter.mp hi).2 (mem_filter.mp hjR3).2
      by_cases hm : G.Adj (segMid C j) (segL C i) ∨ G.Adj (segMid C j) (segR C X i)
      · have h0 := (hex.1 hm).1; have h1 := hex.2.1; clear * - h0 h1; omega
      · have ho_i := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).1
        have hm0 : G.neighborFinset (segMid C j) ∩ openArc C X i = ∅ := by
          rw [ho_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
          rintro ⟨h, rfl | rfl⟩; exact hm (Or.inl h); exact hm (Or.inr h)
        have h2 := hr2_le2 j hjS i hi
        rw [hm0]; simp; clear * - h2; omega
    clear * - hd hR2_bd hodd_le_sum; omega
  have hR4_sum : R4.card * (2 * K + r4_odd) ≤
      (∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
      R4.card * (2 * R2.card + 2 * R3.card + r4_sum) := by
    rw [← smul_eq_mul, ← sum_const,
      show (∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
          R4.card * (2 * R2.card + 2 * R3.card + r4_sum) =
          ∑ j ∈ R4, (((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) +
            (2 * R2.card + 2 * R3.card + r4_sum)) by
        rw [← smul_eq_mul, ← sum_const, ← sum_add_distrib]]
    refine sum_le_sum fun j hj => ?_
    have hjS := (mem_filter.mp hj).1
    have hd := hdeg_base j hjS
    have hR2_bd : ∑ i ∈ R2, ((G.neighborFinset (segL C j) ∩ openArc C X i).card +
          (G.neighborFinset (segR C X j) ∩ openArc C X i).card) ≤ 2 * R2.card := by
      calc _ ≤ ∑ _i ∈ R2, 2 := sum_le_sum fun i hi => hr2_le2 j hjS i hi
        _ = 2 * R2.card := by rw [sum_const, smul_eq_mul, mul_comm]
    clear * - hd hR2_bd hodd_le_sum; omega
  have hR3_split : ∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) =
      (∑ j ∈ R3_mid, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
      (∑ j ∈ R3 \ R3_mid, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) := by
    rw [← sum_union disjoint_sdiff, union_sdiff_of_subset (filter_subset _ _)]
  have hrm_le : R3_mid.card ≤ R3.card := card_le_card (filter_subset _ _)
  have hsum_card : R3_mid.card + (R3.card - R3_mid.card) + R4.card = R3.card + R4.card := by omega
  have hadd1 : (R3.card + R4.card) * (2 * K + r4_odd) =
      R3_mid.card * (2 * K + r4_odd) + (R3.card - R3_mid.card) * (2 * K + r4_odd) + R4.card * (2 * K + r4_odd) := by
    rw [← hsum_card]; ring
  have hadd2 : (R3.card + R4.card) * (2 * R2.card + 2 * R3.card + r4_sum) =
      R3_mid.card * (2 * R2.card + 2 * R3.card + r4_sum) + (R3.card - R3_mid.card) * (2 * R2.card + 2 * R3.card + r4_sum) +
      R4.card * (2 * R2.card + 2 * R3.card + r4_sum) := by
    rw [← hsum_card]; ring
  dsimp only [K, R2, R3, R4, r4_sum, r4_odd, R3_mid] at hR3_mid_sum hR3_nm_sum hR4_sum hR3_split hadd1 hadd2
  clear * - hR3_mid_sum hR3_nm_sum hR4_sum hR3_split hadd1 hadd2; omega
private lemma t2_weapons_bundle [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian)
    (w w2 : V) (hw : w ∉ C) (hw2 : w2 ∉ C) (hw_ne : w2 ≠ w)
    (hcard_t2 : C.length + 2 = Fintype.card V) (hC4 : 4 ≤ C.length)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX2 : 2 ≤ X.card) (hK_le_X : vertexConnectivity G ≤ X.card)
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
               (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ (by have := i1.isLt; omega)))))
    (hW'_eq : (univ \ C.toFinset).erase w = {w2})
    (hw2_no_ends : ∀ i ∈ segIXS C X, ¬ G.Adj w2 (segL C i) ∧ ¬ G.Adj w2 (segR C X i))
    (c : ℕ)
    (hbal_R2 : ∀ i ∈ segR2 C X,
      2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      (∑ j ∈ segIXS C X, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))) +
      (∑ j ∈ (segIXS C X).erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
      2 * (X.card - vertexConnectivity G) + 2 ≤ 2 * c ∧
      Disjoint (G.neighborFinset (segL C i)) (G.neighborFinset (segR C X i)) ∧
      (∀ j ∈ (segIXS C X).erase i,
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
          segLen C X j + segLen C X j % 2 ∧
        (2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
            segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
          (G.Adj (segL C i) (segL C j) ∨ G.Adj (segR C X i) (segL C j)) ∧
          (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segR C X j)))))
    (hr2_gt_2d : 2 * (X.card - vertexConnectivity G) < (segR2 C X).card) :
    let K := vertexConnectivity G
    let IX_S := segIXS C X
    let R2 := segR2 C X
    let R3 := segR3 C X
    let R4 := segR4 C X
    let r4_sum := ∑ j ∈ R4, segLen C X j
    let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
    let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
    let u := X.card - (G.neighborFinset w2 ∩ X).card
    let goodR2 := R2.filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt))
    let R2_w2 := R2.filter (fun i => G.Adj w2 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[(nextX C X i).val]'(nextX C X i).isLt))
    let R3_mid := R3.filter (fun j => G.Adj w2 (segMid C j))
    let R3_hit := R3.filter (fun j => G.Adj w2 (C[j.val]'j.isLt) ∨ G.Adj w2 (C[(nextX C X j).val]'(nextX C X j).isLt) ∨ G.Adj w2 (segMid C j))
    let Bstar := goodR2.filter (fun i => G.Adj w2 (C[i.val]'i.isLt))
    let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
    let eXS_ends := (∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
      (∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card))
    let E_mnm := ∑ j ∈ R3 \ R3_mid, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card
    (G.neighborFinset w2 ∩ X).card + u = X.card ∧
    R3_mid.card ≤ R3.card ∧ R3_mid.card ≤ R3_hit.card ∧ R3_hit.card ≤ R3.card ∧
    R3.card ≤ R3_hit.card + u ∧ (u ≤ 1 → R3_hit.card = R3.card) ∧
    R2_w2.card ≤ R2.card ∧ R2.card ≤ R2_w2.card + 2 * u ∧
    R2.card - 2 * (X.card - K) ≤ Bstar.card + u ∧
    (1 ≤ Bstar.card → al + 2 * Bstar.card ≤ 2 * c - 2 * (X.card - K)) ∧
    (1 ≤ R2_w2.card → al + 2 * (R2_w2.card - 1) + 2 * R3_hit.card ≤ 2 * c - 2 * (X.card - K) - 2) ∧
    al + 2 * R3_hit.card ≤ 2 * c - 2 * (X.card - K) - 2 ∧
    (1 ≤ R2_w2.card → 2 * R3.card + 2 * al + 4 * (R2_w2.card - 1) + 2 * R3_hit.card ≤ 2 * (2 * c - 2 * (X.card - K) - 2)) ∧
    2 * R3.card + 2 * al + 2 * R3_hit.card ≤ 2 * (2 * c - 2 * (X.card - K) - 2) ∧
    2 * ((R2.card - 2 * (X.card - K)) * R2_w2.card - R2_w2.card) ≤ S_R2 ∧
    2 * Bstar.card * (Bstar.card - 1) ≤ S_R2 ∧
    (R3.card + R4.card) * (2 * K + r4_odd) + 2 * R3_mid.card * (R2.card - 2 * (X.card - K)) + 2 * E_mnm ≤
      eXS_ends + (R3.card + R4.card) * (2 * R2.card + 2 * R3.card + r4_sum) := by
  have hc0 : 0 < C.length := by have := hC.1; omega
  let K := vertexConnectivity G
  let IX := segIX C X
  let IX_S := segIXS C X
  let R2 := segR2 C X
  let R3 := segR3 C X
  let R4 := segR4 C X
  let S := C.toFinset \ (X ∪ Y)
  let W' := (univ \ C.toFinset).erase w
  let r4_sum := ∑ j ∈ R4, segLen C X j
  let r4_odd := (R4.filter (fun j => segLen C X j % 2 = 1)).card
  let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  let U := X \ (G.neighborFinset w2 ∩ X)
  let u := X.card - (G.neighborFinset w2 ∩ X).card
  have hU_card : U.card = u := card_sdiff_of_subset inter_subset_right
  have heXW_u : (G.neighborFinset w2 ∩ X).card + u = X.card := Nat.add_sub_of_le (card_le_card inter_subset_right)
  let goodR2 := R2.filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt))
  let R2_w2 := R2.filter (fun i => G.Adj w2 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[(nextX C X i).val]'(nextX C X i).isLt))
  let R3_mid := R3.filter (fun j => G.Adj w2 (segMid C j))
  let R3_hit := R3.filter (fun j => G.Adj w2 (C[j.val]'j.isLt) ∨ G.Adj w2 (C[(nextX C X j).val]'(nextX C X j).isLt) ∨ G.Adj w2 (segMid C j))
  let Bstar := goodR2.filter (fun i => G.Adj w2 (C[i.val]'i.isLt))
  obtain ⟨_, _, _, hS_eq, _, hends⟩ := seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change ∀ i ∈ IX_S, _ at hends
  have hL_inj : ∀ T : Finset (Fin C.length), Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt) (T : Set (Fin C.length)) :=
    fun _ a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
  have hR_inj : ∀ T : Finset (Fin C.length), T ⊆ IX_S →
      Set.InjOn (fun i : Fin C.length => C[(nextX C X i).val]'(nextX C X i).isLt) (T : Set (Fin C.length)) :=
    fun T hT a ha b hb h => nextX_injOn hXsub hX2 (mem_filter.mp (hT ha)).1 (mem_filter.mp (hT hb)).1
      (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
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
  have hgoodR2_lb : R2.card - 2 * (X.card - K) ≤ goodR2.card := by
    let Uw := X \ (G.neighborFinset w ∩ X)
    have hUw_card : Uw.card ≤ X.card - K := by
      rw [card_sdiff_of_subset inter_subset_right, inter_eq_left.mpr (hNsub w (mem_insert_self w Y))]
      have := connectivity_le_neighbor_card (G := G) w; omega
    have hsub : R2 \ goodR2 ⊆ (R2.filter (fun i => C[i.val]'i.isLt ∈ Uw)) ∪
        (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ Uw)) := by
      intro i hi
      have hiR2 := (mem_sdiff.mp hi).1
      have hnot := (mem_sdiff.mp hi).2
      have h1 : ¬ (G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt)) :=
        fun h => hnot (mem_filter.mpr ⟨hiR2, h⟩)
      by_cases ha : G.Adj w (C[i.val]'i.isLt)
      · have hb : ¬ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt) := fun h => h1 ⟨ha, h⟩
        exact mem_union_right _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 i).2.2.1,
          by simp [G.mem_neighborFinset, hb]⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr
          ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2, by simp [G.mem_neighborFinset, ha]⟩⟩)
    have hL : (R2.filter (fun i => C[i.val]'i.isLt ∈ Uw)).card ≤ Uw.card := by
      rw [← card_image_of_injOn (hL_inj _)]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hR : (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ Uw)).card ≤ Uw.card := by
      rw [← card_image_of_injOn (hR_inj _ ((filter_subset _ _).trans (show R2 ⊆ IX_S from filter_subset _ _)))]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hdiff := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (show goodR2 ⊆ R2 from filter_subset _ _)] at hdiff; omega
  have hgoodR2_ne : goodR2.Nonempty := card_pos.mp (by change 2 * (X.card - K) < R2.card at hr2_gt_2d; omega)
  have hr3_mid_le : R3_mid.card ≤ R3.card := card_le_card (filter_subset _ _)
  have hr3_mid_hit : R3_mid.card ≤ R3_hit.card :=
    card_le_card fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, Or.inr (Or.inr (mem_filter.mp hj).2)⟩
  have hr3_hit_le : R3_hit.card ≤ R3.card := card_le_card (filter_subset _ _)
  have hr3_hit_u : R3.card ≤ R3_hit.card + u := by
    have himg : (R3 \ R3_hit).image (fun j => C[j.val]'j.isLt) ⊆ U := fun x hx => by
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hjR3 := (mem_sdiff.mp hj).1
      have hnot : ¬ G.Adj w2 (C[j.val]'j.isLt) := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hjR3, Or.inl h⟩)
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hjR3).1).1).2, by simp [G.mem_neighborFinset, hnot]⟩
    have hc := card_le_card himg
    rw [card_image_of_injOn (hL_inj _), card_sdiff_of_subset (show R3_hit ⊆ R3 from filter_subset _ _), hU_card] at hc; omega
  have hr3_hit_u1 : u ≤ 1 → R3_hit.card = R3.card := by
    intro hu1
    by_contra hne
    have hlt : R3_hit.card < R3.card := lt_of_le_of_ne hr3_hit_le hne
    obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (R3 \ R3_hit).card by rw [card_sdiff_of_subset (show R3_hit ⊆ R3 from filter_subset _ _)]; omega)
    have hjR3 := (mem_sdiff.mp hj).1
    have h1 : ¬ G.Adj w2 (C[j.val]'j.isLt) := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hjR3, Or.inl h⟩)
    have h2 : ¬ G.Adj w2 (C[(nextX C X j).val]'(nextX C X j).isLt) := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨hjR3, Or.inr (Or.inl h)⟩)
    have hne_x : C[j.val]'j.isLt ≠ C[(nextX C X j).val]'(nextX C X j).isLt := by
      intro e
      have hne_idx : j ≠ nextX C X j := by
        intro eq; have hlt := (arcLen_spec hXsub hX2 j).2.1; have hpos := (arcLen_spec hXsub hX2 j).1
        have hval := congrArg Fin.val eq
        dsimp only [nextX] at hval
        by_cases hsum : j.val + arcLen C X j < C.length
        · rw [Nat.mod_eq_of_lt hsum] at hval; omega
        · rw [show j.val + arcLen C X j = (j.val + arcLen C X j - C.length) + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval; omega
      exact hne_idx (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp e))
    have hsub2 : ({C[j.val]'j.isLt, C[(nextX C X j).val]'(nextX C X j).isLt} : Finset V) ⊆ U :=
      insert_subset (mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hjR3).1).1).2, by simp [G.mem_neighborFinset, h1]⟩)
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 j).2.2.1, by simp [G.mem_neighborFinset, h2]⟩))
    have hc := card_le_card hsub2
    rw [card_pair hne_x, hU_card] at hc; omega
  have hr2_w2_le : R2_w2.card ≤ R2.card := card_le_card (filter_subset _ _)
  have hr2_w2_u : R2.card ≤ R2_w2.card + 2 * u := by
    have hsub : R2 \ R2_w2 ⊆ (R2.filter (fun i => C[i.val]'i.isLt ∈ U)) ∪
        (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ U)) := by
      intro i hi; have hiR2 := (mem_sdiff.mp hi).1
      have h1 : ¬ (G.Adj w2 (C[i.val]'i.isLt) ∧ G.Adj w2 (C[(nextX C X i).val]'(nextX C X i).isLt)) :=
        fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiR2, h⟩)
      by_cases ha : G.Adj w2 (C[i.val]'i.isLt)
      · exact mem_union_right _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 i).2.2.1,
          by simp [G.mem_neighborFinset, show ¬ G.Adj w2 _ from fun hb => h1 ⟨ha, hb⟩]⟩⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr
          ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2, by simp [G.mem_neighborFinset, ha]⟩⟩)
    have hL : (R2.filter (fun i => C[i.val]'i.isLt ∈ U)).card ≤ U.card := by
      rw [← card_image_of_injOn (hL_inj _)]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hR : (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ U)).card ≤ U.card := by
      rw [← card_image_of_injOn (hR_inj _ ((filter_subset _ _).trans (show R2 ⊆ IX_S from filter_subset _ _)))]
      exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
    have hdiff := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset (show R2_w2 ⊆ R2 from filter_subset _ _)] at hdiff; omega
  have hmBstar_u : R2.card - 2 * (X.card - K) ≤ Bstar.card + u := by
    have himg : (goodR2 \ Bstar).image (fun i => C[i.val]'i.isLt) ⊆ U := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      have hiG := (mem_sdiff.mp hi).1; have hiR2 := (mem_filter.mp hiG).1
      have hnot : ¬ G.Adj w2 (C[i.val]'i.isLt) := fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiG, h⟩)
      exact mem_sdiff.mpr ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2, by simp [G.mem_neighborFinset, hnot]⟩
    have hc := card_le_card himg
    rw [card_image_of_injOn (hL_inj _), card_sdiff_of_subset (show Bstar ⊆ goodR2 from filter_subset _ _), hU_card] at hc; omega
  have hr2_zero_of_no_cross : ∀ i ∈ R2, ∀ j ∈ R2, i ≠ j →
      ¬ G.Adj (segL C i) (segR C X j) → ¬ G.Adj (segR C X i) (segL C j) →
      (G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 0 := by
    intro i hi j hj hij h1 h2
    have hiS := (mem_filter.mp hi).1; have hjS := (mem_filter.mp hj).1
    have hLL : ¬ G.Adj (segL C i) (segL C j) := hW2a i j hij (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2
    have hRR : ¬ G.Adj (segR C X i) (segR C X j) := by
      rw [hprev_eq i hiS, hprev_eq j hjS]
      exact hW2b (nextX C X i) (nextX C X j) (fun e => hij (nextX_injOn hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
        (arcLen_spec hXsub hX2 i).2.2.1 (arcLen_spec hXsub hX2 j).2.2.1
    have ho := (openArc_R2_eq C hC X hXsub hX2 j (mem_filter.mp hj).2).1
    have hA : G.neighborFinset (segL C i) ∩ openArc C X j = ∅ := by
      rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hLL h; exact h1 h
    have hB : G.neighborFinset (segR C X i) ∩ openArc C X j = ∅ := by
      rw [ho]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact h2 h; exact hRR h
    rw [hA, hB]; simp
  have hBstar_zero : ∀ i ∈ Bstar, ∀ j ∈ Bstar, i ≠ j →
      (G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 0 := by
    intro i hi j hj hij
    have hiG := (mem_filter.mp hi).1; have hjG := (mem_filter.mp hj).1
    have hiR2 := (mem_filter.mp hiG).1; have hjR2 := (mem_filter.mp hjG).1
    have hnc1 := t2_double_insertion_no_cross C hC w w2 hw hw2 hw_ne hcard_t2 hC4 hnoHam X hXsub hX2 hW1b
      i j (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hjR2).1).1).2 (mem_filter.mp hiR2).2
      (by rw [(mem_filter.mp hjR2).2]) hij (mem_filter.mp hiG).2.1 (mem_filter.mp hiG).2.2
    have hnc2 := t2_double_insertion_no_cross C hC w w2 hw hw2 hw_ne hcard_t2 hC4 hnoHam X hXsub hX2 hW1b
      j i (mem_filter.mp (mem_filter.mp (mem_filter.mp hjR2).1).1).2
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2 (mem_filter.mp hjR2).2
      (by rw [(mem_filter.mp hiR2).2]) hij.symm (mem_filter.mp hjG).2.1 (mem_filter.mp hjG).2.2
    exact hr2_zero_of_no_cross i hiR2 j hjR2 hij
      (fun h => hnc2.2 (mem_filter.mp hi).2 h.symm)
      (hnc1.2 (mem_filter.mp hj).2)
  have hBstar_sub : Bstar ⊆ R2 := (filter_subset _ _).trans (filter_subset _ _)
  have hS_R2_bs : 2 * Bstar.card * (Bstar.card - 1) ≤
      ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
    calc 2 * Bstar.card * (Bstar.card - 1) = ∑ i ∈ Bstar, ∑ _j ∈ Bstar.erase i, 2 := by
          rw [sum_congr rfl fun i hi => by rw [sum_const, smul_eq_mul, card_erase_of_mem hi],
            sum_const, smul_eq_mul]; ring
      _ ≤ ∑ i ∈ Bstar, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := sum_le_sum fun i hi => by
          calc ∑ _j ∈ Bstar.erase i, 2 = ∑ j ∈ Bstar.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := sum_congr rfl fun j hj => by
                rw [hBstar_zero i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm]
            _ ≤ _ := sum_le_sum_of_subset (erase_subset_erase i hBstar_sub)
      _ ≤ _ := sum_le_sum_of_subset hBstar_sub
  have hBstar_ub : 1 ≤ Bstar.card → al + 2 * Bstar.card ≤ 2 * c - 2 * (X.card - K) := by
    intro hpos
    obtain ⟨i0, hi0⟩ := card_pos.mp hpos
    have hb := (hbal_R2 i0 (hBstar_sub hi0)).1
    have hloss : 2 * (Bstar.card - 1) ≤ ∑ j ∈ IX_S.erase i0, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) := by
      have hsub : Bstar.erase i0 ⊆ IX_S.erase i0 := erase_subset_erase i0 (hBstar_sub.trans (filter_subset _ _))
      calc 2 * (Bstar.card - 1) = ∑ _j ∈ Bstar.erase i0, 2 := by
            rw [sum_const, smul_eq_mul, card_erase_of_mem hi0, mul_comm]
        _ = ∑ j ∈ Bstar.erase i0, ((segLen C X j + segLen C X j % 2) -
              2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) :=
            sum_congr rfl fun j hj => by
              rw [hBstar_zero i0 hi0 j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm,
                (mem_filter.mp (hBstar_sub (mem_erase.mp hj).2)).2]
        _ ≤ _ := sum_le_sum_of_subset hsub
    dsimp only [al, IX_S, K] at hb hloss ⊢; omega
  have hgood_r2w2_zero : ∀ i ∈ goodR2, ∀ j ∈ R2_w2, i ≠ j →
      (G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card = 0 := by
    intro i hi j hj hij
    have hiR2 := (mem_filter.mp hi).1; have hjR2 := (mem_filter.mp hj).1
    have hnc := t2_double_insertion_no_cross C hC w w2 hw hw2 hw_ne hcard_t2 hC4 hnoHam X hXsub hX2 hW1b
      i j (mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hjR2).1).1).2 (mem_filter.mp hiR2).2
      (by rw [(mem_filter.mp hjR2).2]) hij (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
    exact hr2_zero_of_no_cross i hiR2 j hjR2 hij (hnc.1 (mem_filter.mp hj).2.2) (hnc.2 (mem_filter.mp hj).2.1)
  have hgood_r3mid_ends0 : ∀ i ∈ goodR2, ∀ j ∈ R3_mid,
      (G.neighborFinset (segL C j) ∩ openArc C X i).card + (G.neighborFinset (segR C X j) ∩ openArc C X i).card = 0 := by
    intro i hi j hj
    have hiR2 := (mem_filter.mp hi).1; have hjR3 := (mem_filter.mp hj).1
    have hiS := (mem_filter.mp hiR2).1; have hjS := (mem_filter.mp hjR3).1
    have hij : i ≠ j := fun e => by subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hjR3).2; omega
    obtain ⟨he1, he3, he2_imp⟩ := seg_isCycleEdges C hC X hXsub hX2 hW1b i (mem_filter.mp (mem_filter.mp hiS).1).2
    have he2 := he2_imp (mem_filter.mp hiR2).2
    obtain ⟨ho_j, hLM, hMR, hLR, hej1, hej2, _, _⟩ := openArc_R3_eq C hC X hXsub hX2 j (mem_filter.mp hjR3).2
    have hd_arc := openArc_disjoint_openArc hC.2.1 hXsub hX2 (mem_filter.mp (mem_filter.mp hiS).1).2
      (mem_filter.mp (mem_filter.mp hjS).1).2 hij
    have hdisj_i : ∀ z ∈ openArc C X j, z ≠ segL C i ∧ z ≠ segR C X i := fun z hz =>
      ⟨fun e => Finset.disjoint_left.mp hd_arc (hends i hiS).1 (e ▸ hz),
       fun e => Finset.disjoint_left.mp hd_arc (hends i hiS).2.1 (e ▸ hz)⟩
    have ha_d := hdisj_i (segL C j) (ho_j ▸ by simp)
    have hm_d := hdisj_i (segMid C j) (ho_j ▸ by simp)
    have hb_d := hdisj_i (segR C X j) (ho_j ▸ by simp)
    let r : SegReplace V := { x1 := C[i.val]'i.isLt, a := segL C i, b := segR C X i, x2 := C[(nextX C X i).val]'(nextX C X i).isLt, w := w }
    have hw2m : G.Adj w2 (segMid C j) := (mem_filter.mp hj).2
    have hba_no : ¬ G.Adj (segR C X i) (segL C j) := fun hadj => hnoHam
      (t2_w2_neighbor_forbids_adj_ends C hC r w2 hcard_t2 hC4 hw hw2 hw_ne he1 he2 he3
        (mem_filter.mp hi).2.1.symm (mem_filter.mp hi).2.2 (segL C j) (segMid C j) hej1
        ha_d.1 ha_d.2 hm_d.1 hm_d.2 (Or.inr ⟨hw2m, Or.inr hadj⟩))
    have hab_no : ¬ G.Adj (segL C i) (segR C X j) := fun hadj => hnoHam
      (t2_w2_neighbor_forbids_adj_ends C hC r w2 hcard_t2 hC4 hw hw2 hw_ne he1 he2 he3
        (mem_filter.mp hi).2.1.symm (mem_filter.mp hi).2.2 (segMid C j) (segR C X j) hej2
        hm_d.1 hm_d.2 hb_d.1 hb_d.2 (Or.inl ⟨hw2m, Or.inl hadj⟩))
    have hLL : ¬ G.Adj (segL C i) (segL C j) := hW2a i j hij (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2
    have hRR : ¬ G.Adj (segR C X i) (segR C X j) := by
      rw [hprev_eq i hiS, hprev_eq j hjS]
      exact hW2b (nextX C X i) (nextX C X j) (fun e => hij (nextX_injOn hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
        (arcLen_spec hXsub hX2 i).2.2.1 (arcLen_spec hXsub hX2 j).2.2.1
    have ho_i := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hiR2).2).1
    have hA : G.neighborFinset (segL C j) ∩ openArc C X i = ∅ := by
      rw [ho_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hLL h.symm; exact hba_no h.symm
    have hB : G.neighborFinset (segR C X j) ∩ openArc C X i = ∅ := by
      rw [ho_i]; ext z; simp only [mem_inter, G.mem_neighborFinset, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨h, rfl | rfl⟩; exact hab_no h.symm; exact hRR h.symm
    rw [hA, hB]; simp
  have hgood_r3hit_loss : ∀ i ∈ goodR2, ∀ j ∈ R3_hit,
      2 ≤ (segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) := by
    intro i hi j hj
    have hiR2 := (mem_filter.mp hi).1; have hjR3 := (mem_filter.mp hj).1
    have hiS := (mem_filter.mp hiR2).1; have hjS := (mem_filter.mp hjR3).1
    have hij : i ≠ j := fun e => by subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hjR3).2; omega
    have hbal := (hbal_R2 i hiR2).2.2 j (mem_erase.mpr ⟨hij.symm, hjS⟩)
    have hne_eq : 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≠
        segLen C X j + segLen C X j % 2 := by
      intro heq
      obtain ⟨hL_hit, hR_hit⟩ := hbal.2 heq (mem_filter.mp hjR3).2
      have hLL : ¬ G.Adj (segL C i) (segL C j) := hW2a i j hij (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2
      have hRR : ¬ G.Adj (segR C X i) (segR C X j) := by
        rw [hprev_eq i hiS, hprev_eq j hjS]
        exact hW2b (nextX C X i) (nextX C X j) (fun e => hij (nextX_injOn hXsub hX2 (mem_filter.mp hiS).1 (mem_filter.mp hjS).1 e))
          (arcLen_spec hXsub hX2 i).2.2.1 (arcLen_spec hXsub hX2 j).2.2.1
      have hba : G.Adj (segR C X i) (segL C j) := hL_hit.resolve_left hLL
      have hab : G.Adj (segL C i) (segR C X j) := hR_hit.resolve_right hRR
      have hnc := t2_double_insertion_no_cross C hC w w2 hw hw2 hw_ne hcard_t2 hC4 hnoHam X hXsub hX2 hW1b
        i j (mem_filter.mp (mem_filter.mp hiS).1).2 (mem_filter.mp (mem_filter.mp hjS).1).2
        (mem_filter.mp hiR2).2 (by rw [(mem_filter.mp hjR3).2]; omega) hij (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2
      rcases (mem_filter.mp hj).2 with h1 | h2 | h3
      · exact hnc.2 h1 hba
      · exact hnc.1 h2 hab
      · have h0 := hgood_r3mid_ends0 i hi j (mem_filter.mpr ⟨hjR3, h3⟩)
        have hpos : 1 ≤ (G.neighborFinset (segL C j) ∩ openArc C X i).card :=
          card_pos.mpr ⟨segR C X i, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hba.symm, (hends i hiS).2.1⟩⟩
        omega
    have hle := hbal.1; rw [(mem_filter.mp hjR3).2] at hle hne_eq ⊢; omega
  obtain ⟨i0, hi0G⟩ := hgoodR2_ne
  have hi0R2 := (mem_filter.mp hi0G).1; have hi0S := (mem_filter.mp hi0R2).1
  have hbal0 := hbal_R2 i0 hi0R2
  have hdisj_w2_r3 : Disjoint (R2_w2.erase i0) R3_hit := Finset.disjoint_left.mpr fun j h1 h2 => by
    have a := (mem_filter.mp (mem_filter.mp (mem_erase.mp h1).2).1).2
    have b := (mem_filter.mp (mem_filter.mp h2).1).2; omega
  have hsub_w2 : R2_w2.erase i0 ⊆ IX_S.erase i0 := erase_subset_erase i0 ((filter_subset _ _).trans (filter_subset _ _))
  have hsub_r3 : R3 ⊆ IX_S.erase i0 := fun j hj => mem_erase.mpr ⟨fun e => by
    subst e; have := (mem_filter.mp hi0R2).2; have := (mem_filter.mp hj).2; omega, (mem_filter.mp hj).1⟩
  have hsub_r3h : R3_hit ⊆ IX_S.erase i0 := (filter_subset _ _).trans hsub_r3
  have hloss_r2w2 : 2 * (R2_w2.card - 1) ≤ ∑ j ∈ R2_w2.erase i0, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) := by
    have hc : R2_w2.card - 1 ≤ (R2_w2.erase i0).card := by
      by_cases hmem : i0 ∈ R2_w2
      · rw [card_erase_of_mem hmem]
      · rw [erase_eq_of_notMem hmem]; omega
    calc 2 * (R2_w2.card - 1) ≤ 2 * (R2_w2.erase i0).card := Nat.mul_le_mul_left 2 hc
      _ = ∑ _j ∈ R2_w2.erase i0, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = _ := sum_congr rfl fun j hj => by
          rw [hgood_r2w2_zero i0 hi0G j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm,
            (mem_filter.mp (mem_filter.mp (mem_erase.mp hj).2).1).2]
  have hloss_r3h : 2 * R3_hit.card ≤ ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) := by
    calc 2 * R3_hit.card = ∑ _j ∈ R3_hit, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ j ∈ R3_hit, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) :=
          sum_le_sum fun j hj => hgood_r3hit_loss i0 hi0G j hj
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hloss_sum : (∑ j ∈ R2_w2.erase i0, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card))) +
      (∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card))) ≤
      ∑ j ∈ IX_S.erase i0, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) := by
    have hdisj : Disjoint (R2_w2.erase i0) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
      have a := (mem_filter.mp (mem_filter.mp (mem_erase.mp h1).2).1).2
      have b := (mem_filter.mp h2).2; omega
    rw [← sum_union hdisj]; exact sum_le_sum_of_subset (union_subset hsub_w2 hsub_r3)
  have hr3_good_cnt := size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i0
    (mem_filter.mp (mem_filter.mp hi0S).1).2 (mem_filter.mp hi0R2).2 (mem_filter.mp hi0G).2.1 (mem_filter.mp hi0G).2.2
    hbal0.2.2 hbal0.2.1
  change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C i0) ∩ X).card + (G.neighborFinset (segR C X i0) ∩ X).card)) +
    ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
      2 * ((G.neighborFinset (segL C i0) ∩ openArc C X j).card + (G.neighborFinset (segR C X i0) ∩ openArc C X j).card)) at hr3_good_cnt
  have hbal01 := hbal0.1
  dsimp only [IX_S] at hloss_sum
  have hw2_indiv1 : 1 ≤ R2_w2.card → al + 2 * (R2_w2.card - 1) + 2 * R3_hit.card ≤ 2 * c - 2 * (X.card - K) - 2 := by
    intro _; dsimp only [al, IX_S, K] at hbal01 ⊢; omega
  have hw2_indiv0 : al + 2 * R3_hit.card ≤ 2 * c - 2 * (X.card - K) - 2 := by
    dsimp only [al, IX_S, K] at hbal01 ⊢; omega
  have hw2_r3_1 : 1 ≤ R2_w2.card → 2 * R3.card + 2 * al + 4 * (R2_w2.card - 1) + 2 * R3_hit.card ≤ 2 * (2 * c - 2 * (X.card - K) - 2) := by
    intro _; dsimp only [al, IX_S, K] at hbal01 ⊢; omega
  have hw2_r3_0 : 2 * R3.card + 2 * al + 2 * R3_hit.card ≤ 2 * (2 * c - 2 * (X.card - K) - 2) := by
    dsimp only [al, IX_S, K] at hbal01 ⊢; omega
  have hS_R2_w2 : 2 * ((R2.card - 2 * (X.card - K)) * R2_w2.card - R2_w2.card) ≤
      ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := by
    have hmul : (R2.card - 2 * (X.card - K)) * R2_w2.card - R2_w2.card ≤ goodR2.card * R2_w2.card - R2_w2.card :=
      Nat.sub_le_sub_right (Nat.mul_le_mul_right R2_w2.card hgoodR2_lb) R2_w2.card
    have h1 : 2 * (goodR2.card * R2_w2.card - R2_w2.card) ≤
        ∑ i ∈ goodR2, ∑ _j ∈ R2_w2.erase i, 2 := by
      have hper : ∀ i ∈ goodR2, 2 * (R2_w2.card - (if i ∈ R2_w2 then 1 else 0)) ≤ ∑ _j ∈ R2_w2.erase i, 2 := by
        intro i _; rw [sum_const, smul_eq_mul, mul_comm]
        by_cases hm : i ∈ R2_w2
        · rw [if_pos hm, card_erase_of_mem hm]
        · rw [if_neg hm, erase_eq_of_notMem hm, Nat.sub_zero]
      have hcnt : (goodR2.filter (fun i => i ∈ R2_w2)).card ≤ R2_w2.card :=
        card_le_card fun i hi => (mem_filter.mp hi).2
      have hsum : ∑ i ∈ goodR2, (R2_w2.card - if i ∈ R2_w2 then 1 else 0) +
          (goodR2.filter (fun i => i ∈ R2_w2)).card = goodR2.card * R2_w2.card := by
        have hcf : (goodR2.filter (fun i => i ∈ R2_w2)).card = ∑ i ∈ goodR2, (if i ∈ R2_w2 then 1 else 0) :=
          card_filter _ _
        rw [hcf, ← sum_add_distrib,
          show goodR2.card * R2_w2.card = ∑ _i ∈ goodR2, R2_w2.card by rw [sum_const, smul_eq_mul]]
        refine sum_congr rfl fun i _ => ?_
        by_cases hm : i ∈ R2_w2
        · simp only [if_pos hm]; exact Nat.sub_add_cancel (card_pos.mpr ⟨i, hm⟩)
        · simp only [if_neg hm, Nat.sub_zero, Nat.add_zero]
      have h2 := sum_le_sum hper
      rw [← mul_sum] at h2; omega
    calc 2 * ((R2.card - 2 * (X.card - K)) * R2_w2.card - R2_w2.card)
        ≤ 2 * (goodR2.card * R2_w2.card - R2_w2.card) := Nat.mul_le_mul_left 2 hmul
      _ ≤ ∑ i ∈ goodR2, ∑ _j ∈ R2_w2.erase i, 2 := h1
      _ ≤ ∑ i ∈ goodR2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
            (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := sum_le_sum fun i hi => by
          calc ∑ _j ∈ R2_w2.erase i, 2 = ∑ j ∈ R2_w2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
                (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) := sum_congr rfl fun j hj => by
                rw [hgood_r2w2_zero i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm]
            _ ≤ _ := sum_le_sum_of_subset (erase_subset_erase i (filter_subset _ _))
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  have hends_deg := t2_weapons_hends htri C hC w w2 X Y hXsub hYsub hdisjXY hNsub hX2
    hYiff hW1b hW2a hW2b hW3 hW'_eq hw2_no_ends hgoodR2_lb hgood_r3mid_ends0
  exact ⟨heXW_u, hr3_mid_le, hr3_mid_hit, hr3_hit_le, hr3_hit_u, hr3_hit_u1, hr2_w2_le, hr2_w2_u,
    hmBstar_u, hBstar_ub, hw2_indiv1, hw2_indiv0, hw2_r3_1, hw2_r3_0, hS_R2_w2, hS_R2_bs, hends_deg⟩
private lemma t2_nonR2_ends_deg_lb [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (C : List V) (hC : IsSimpleCycle G C)
    (w w2 : V) (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset)
    (hdisjXY : Disjoint X Y) (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) (hX2 : 2 ≤ X.card)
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
    (hw2_eq : (univ \ C.toFinset).erase w = {w2})
    (hw2_no : ∀ i ∈ segIXS C X, ¬ G.Adj w2 (segL C i) ∧ ¬ G.Adj w2 (segR C X i)) :
    let IX_S := segIXS C X
    let R2 := segR2 C X
    let R3 := segR3 C X
    let R4 := segR4 C X
    let S := C.toFinset \ (X ∪ Y)
    2 * (IX_S.card - R2.card) * (2 * vertexConnectivity G - (S.card - (IX_S.card - R2.card) + R4.card)) ≤
      2 * ((∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
           (∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card))) := by
  let K := vertexConnectivity G
  let W := univ \ C.toFinset
  let W' := W.erase w
  let IX := (univ : Finset (Fin C.length)).filter (fun t => C[t.val]'t.isLt ∈ X)
  let IX_S := IX.filter (fun t => 2 ≤ segLen C X t)
  let R2 := IX_S.filter (fun t => segLen C X t = 2)
  let R3 := IX_S.filter (fun t => segLen C X t = 3)
  let R4 := IX_S.filter (fun t => 4 ≤ segLen C X t)
  let S := C.toFinset \ (X ∪ Y)
  let r4_sum := ∑ j ∈ R4, segLen C X j
  obtain ⟨hr_split, hs_split, _, hr4_lb, _, _, _⟩ :=
    seg_decomp_stats C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change R2.card + R3.card + R4.card = IX_S.card at hr_split
  change 2 * R2.card + 3 * R3.card + r4_sum = S.card at hs_split
  change 4 * R4.card + _ ≤ r4_sum at hr4_lb
  have hdisj34 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun j h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; clear * - a b; omega
  have hper : ∀ j ∈ R3 ∪ R4,
      2 * K - (2 * R2.card + 2 * R3.card + r4_sum) ≤
        (G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card := by
    intro j hj
    have hjS : j ∈ IX_S := (union_subset (filter_subset _ _) (filter_subset _ _)) hj
    have hjX : C[j.val]'j.isLt ∈ X := (mem_filter.mp (mem_filter.mp hjS).1).2
    have hj2 : 2 ≤ segLen C X j := (mem_filter.mp hjS).2
    have hno := hw2_no j hjS
    have hsub_nbr : ∀ u : V, ¬ G.Adj w2 u → (∀ y ∈ insert w Y, ¬ G.Adj y u) →
        G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) := by
      intro u hu2 huY z hz
      have hzu : G.Adj u z := (G.mem_neighborFinset u z).mp hz
      by_cases hzC : z ∈ C.toFinset
      · by_cases hzX : z ∈ X
        · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
        · have hzY : z ∉ Y := fun hy => huY z (mem_insert_of_mem hy) hzu.symm
          exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hzY]⟩⟩)
      · have hzW : z ∈ W := mem_sdiff.mpr ⟨mem_univ z, hzC⟩
        by_cases hzw : z = w
        · exact (huY w (mem_insert_self w Y) (hzw ▸ hzu.symm)).elim
        · have hzW' : z ∈ (univ \ C.toFinset).erase w := mem_erase.mpr ⟨hzw, hzW⟩
          rw [hw2_eq] at hzW'; exact (hu2 (mem_singleton.mp hzW' ▸ hzu.symm)).elim
    have ha_pos := (arcLen_spec hXsub hX2 j).1
    have hL_notY : ∀ y ∈ insert w Y, ¬ G.Adj y (segL C j) := fun y hy hadj => by
      have hmem : segL C j ∈ X := hNsub y hy ((G.mem_neighborFinset y _).mpr hadj)
      exact (arcLen_spec hXsub hX2 j).2.2.2 1 (by omega) (by unfold segLen at hj2; omega) hmem
    have hR_notY : ∀ y ∈ insert w Y, ¬ G.Adj y (segR C X j) := fun y hy hadj => by
      have hmem : segR C X j ∈ X := hNsub y hy ((G.mem_neighborFinset y _).mpr hadj)
      exact (arcLen_spec hXsub hX2 j).2.2.2 (segLen C X j) (by omega) (by unfold segLen at hj2 ⊢; omega) hmem
    have hL_deg : K ≤ (G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segL C j) ∩ S).card :=
      (connectivity_le_neighbor_card _).trans ((card_le_card (hsub_nbr _ hno.1 hL_notY)).trans (card_union_le _ _))
    have hR_deg : K ≤ (G.neighborFinset (segR C X j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ S).card :=
      (connectivity_le_neighbor_card _).trans ((card_le_card (hsub_nbr _ hno.2 hR_notY)).trans (card_union_le _ _))
    have hc0 : 0 < C.length := by have := hC.1; omega
    have hper_m : ∀ m ∈ IX_S, (G.neighborFinset (segL C j) ∩ openArc C X m).card +
        (G.neighborFinset (segR C X j) ∩ openArc C X m).card ≤ (segLen C X m - 1) + (segLen C X m - 1) % 2 := by
      intro m hmS
      have hmX : C[m.val]'m.isLt ∈ X := (mem_filter.mp (mem_filter.mp hmS).1).2
      have hm2 : 2 ≤ segLen C X m := (mem_filter.mp hmS).2
      have hL_not : ¬ G.Adj (segL C j) (segL C m) := by
        by_cases hjm : j = m
        · subst hjm; exact G.loopless.irrefl _
        · exact hW2a j m hjm hjX hmX
      have hR_not : ¬ G.Adj (segR C X j) (segR C X m) := by
        by_cases hjm : j = m
        · subst hjm; exact G.loopless.irrefl _
        · have hprev_eq : ∀ q ∈ IX_S, segR C X q = C[cycPrev C.length (nextX C X q).val]'(cycPrev_lt hc0) := by
            intro q hq
            have h2a := two_le_arcLen hXsub hX2 hW1b q (mem_filter.mp (mem_filter.mp hq).1).2
            dsimp only [segR, nextX]; congr 1
            have hp := cycPrev_cycNext (c := C.length) (i := (q.val + segLen C X q) % C.length)
              (by omega) (Nat.mod_lt _ hc0)
            unfold cycNext at hp
            have hmod : ((q.val + segLen C X q) % C.length + 1) % C.length = (q.val + arcLen C X q) % C.length := by
              rw [Nat.mod_add_mod, Nat.add_assoc, show segLen C X q + 1 = arcLen C X q by unfold segLen; omega]
            rw [← hmod]; exact hp.symm
          rw [hprev_eq j hjS, hprev_eq m hmS]
          exact hW2b (nextX C X j) (nextX C X m)
            (fun h => hjm (nextX_injOn hXsub hX2 (mem_filter.mp hmS).1 (mem_filter.mp hjS).1 h.symm).symm)
            (arcLen_spec hXsub hX2 j).2.2.1 (arcLen_spec hXsub hX2 m).2.2.1
      have hL_sub : G.neighborFinset (segL C j) ∩ openArc C X m ⊆
          G.neighborFinset (segL C j) ∩ (Finset.Icc 2 (segLen C X m)).image
            (fun k => C[(m.val + k) % C.length]'(Nat.mod_lt _ hc0)) := by
        intro z hz; obtain ⟨hzN, hzA⟩ := mem_inter.mp hz
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hzA
        rw [mem_Icc] at hk
        have hk2 : 2 ≤ k := by
          by_contra! hlt
          have hk1 : k = 1 := by omega
          subst hk1; exact hL_not ((G.mem_neighborFinset _ _).mp hzN)
        exact mem_inter.mpr ⟨hzN, mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk2, hk.2⟩, rfl⟩⟩
      have hR_sub : G.neighborFinset (segR C X j) ∩ openArc C X m ⊆
          G.neighborFinset (segR C X j) ∩ (Finset.Icc 1 (segLen C X m - 1)).image
            (fun k => C[(m.val + k) % C.length]'(Nat.mod_lt _ hc0)) := by
        intro z hz; obtain ⟨hzN, hzA⟩ := mem_inter.mp hz
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hzA
        rw [mem_Icc] at hk
        have hk_lt : k ≤ segLen C X m - 1 := by
          by_contra! hgt
          have hke : k = segLen C X m := by omega
          subst hke; exact hR_not ((G.mem_neighborFinset _ _).mp hzN)
        exact mem_inter.mpr ⟨hzN, mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk.1, hk_lt⟩, rfl⟩⟩
      have hL_bd := (Nat.mul_le_mul_left 2 (card_le_card hL_sub)).trans
        (tri_free_subarc_deg_le htri C hC X hXsub hX2 m 2 (segLen C X m) (by omega) le_rfl hm2 (segL C j))
      have hR_bd := (Nat.mul_le_mul_left 2 (card_le_card hR_sub)).trans
        (tri_free_subarc_deg_le htri C hC X hXsub hX2 m 1 (segLen C X m - 1) le_rfl (by omega) (by omega) (segR C X j))
      have heq1 : segLen C X m - 2 + 1 = segLen C X m - 1 := by omega
      have heq2 : segLen C X m - 1 - 1 + 1 = segLen C X m - 1 := by omega
      rw [heq1] at hL_bd; rw [heq2] at hR_bd; clear * - hL_bd hR_bd; omega
    have hS_ub : (G.neighborFinset (segL C j) ∩ S).card + (G.neighborFinset (segR C X j) ∩ S).card ≤
        2 * R2.card + 2 * R3.card + r4_sum := by
      have hdisj_arcs : (IX_S : Set (Fin C.length)).PairwiseDisjoint (fun m => openArc C X m) := by
        intro m1 hm1 m2 hm2 hne
        exact openArc_disjoint_openArc hC.2.1 hXsub hX2 (mem_filter.mp (mem_filter.mp hm1).1).2
          (mem_filter.mp (mem_filter.mp hm2).1).2 hne
      have hS_eq : S = IX_S.biUnion (fun m => openArc C X m) :=
        (seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b).2.2.2.1
      have hcap_sum : ∀ u : V, (G.neighborFinset u ∩ S).card =
          ∑ m ∈ IX_S, (G.neighborFinset u ∩ openArc C X m).card := fun u => by
        rw [hS_eq, inter_biUnion, card_biUnion (fun a ha b hb hab => (hdisj_arcs ha hb hab).mono inter_subset_right inter_subset_right)]
      have hdisj23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun m h2 h3 => by
        have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h3).2; clear * - a b; omega
      have hdisj24 : Disjoint R2 R4 := Finset.disjoint_left.mpr fun m h2 h4 => by
        have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h4).2; clear * - a b; omega
      have hunion : R2 ∪ (R3 ∪ R4) = IX_S := by
        ext m; simp only [mem_union, mem_filter, R2, R3, R4]
        constructor
        · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        · intro hm; have h2 := (mem_filter.mp hm).2
          by_cases e2 : segLen C X m = 2
          · exact Or.inl ⟨hm, e2⟩
          · by_cases e3 : segLen C X m = 3
            · exact Or.inr (Or.inl ⟨hm, e3⟩)
            · exact Or.inr (Or.inr ⟨hm, by omega⟩)
      rw [hcap_sum, hcap_sum, ← sum_add_distrib]
      calc ∑ m ∈ IX_S, ((G.neighborFinset (segL C j) ∩ openArc C X m).card +
            (G.neighborFinset (segR C X j) ∩ openArc C X m).card)
          ≤ ∑ m ∈ IX_S, ((segLen C X m - 1) + (segLen C X m - 1) % 2) := sum_le_sum hper_m
        _ = (∑ m ∈ R2, ((segLen C X m - 1) + (segLen C X m - 1) % 2)) +
            ((∑ m ∈ R3, ((segLen C X m - 1) + (segLen C X m - 1) % 2)) +
             (∑ m ∈ R4, ((segLen C X m - 1) + (segLen C X m - 1) % 2))) := by
            rw [← hunion, sum_union (Finset.disjoint_union_right.mpr ⟨hdisj23, hdisj24⟩), sum_union hdisj34]
        _ ≤ 2 * R2.card + 2 * R3.card + r4_sum := by
            have h2 : ∑ m ∈ R2, ((segLen C X m - 1) + (segLen C X m - 1) % 2) = 2 * R2.card := by
              rw [sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2], sum_const, smul_eq_mul]; ring
            have h3 : ∑ m ∈ R3, ((segLen C X m - 1) + (segLen C X m - 1) % 2) = 2 * R3.card := by
              rw [sum_congr rfl fun m hm => by rw [(mem_filter.mp hm).2], sum_const, smul_eq_mul]; ring
            have h4 : ∑ m ∈ R4, ((segLen C X m - 1) + (segLen C X m - 1) % 2) ≤ r4_sum :=
              sum_le_sum fun m hm => by have := (mem_filter.mp hm).2; omega
            clear * - h2 h3 h4; omega
    clear * - hL_deg hR_deg hS_ub; omega
  have hsum := sum_le_sum hper
  rw [sum_const, smul_eq_mul, card_union_of_disjoint hdisj34, sum_union hdisj34] at hsum
  have heq1 : IX_S.card - R2.card = R3.card + R4.card := by clear * - hr_split; omega
  have heq2 : S.card - (IX_S.card - R2.card) + R4.card = 2 * R2.card + 2 * R3.card + r4_sum := by
    clear * - hr_split hs_split hr4_lb; omega
  dsimp only
  change 2 * (IX_S.card - R2.card) * (2 * K - (S.card - (IX_S.card - R2.card) + R4.card)) ≤
    2 * ((∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)) +
         (∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)))
  rw [heq2, heq1, mul_assoc]; exact Nat.mul_le_mul_left 2 hsum
private lemma t3_d0_hsloss [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (C : List V) (hC : IsSimpleCycle G C)
    (hCmax : ∀ D : List V, IsSimpleCycle G D → D.length ≤ C.length)
    (w w1 w2 : V) (hw : w ∉ C) (X Y : Finset V) (hXsub : X ⊆ C.toFinset)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X)
    (hX_eq_K : X.card = vertexConnectivity G) (hX2 : 2 ≤ X.card)
    (hW2a : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycNext C.length i.val]'(cycNext_lt (by have := i.isLt; omega)))
              (C[cycNext C.length j.val]'(cycNext_lt (by have := j.isLt; omega))))
    (hW2b : ∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
      ¬ G.Adj (C[cycPrev C.length i.val]'(cycPrev_lt (by have := i.isLt; omega)))
              (C[cycPrev C.length j.val]'(cycPrev_lt (by have := j.isLt; omega))))
    (c : ℕ)
    (hbal_t3 : ∀ i ∈ segR2 C X,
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
    let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
      (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
    2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8) ≤
      4 * c * R2.card + 4 * ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ {w1, w2}).card +
        (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) := by
  let IX_S := ((univ : Finset (Fin C.length)).filter (fun t => C[t.val]'t.isLt ∈ X)).filter (fun t => 2 ≤ segLen C X t)
  let R2 := IX_S.filter (fun t => segLen C X t = 2)
  let R3 := IX_S.filter (fun t => segLen C X t = 3)
  let al := ∑ j ∈ IX_S, ((2 * segLen C X j - 2) - (segLen C X j + segLen C X j % 2))
  let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
    (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
  have hw_all : ∀ x ∈ X, G.Adj w x := by
    have heq : G.neighborFinset w = X := Finset.eq_of_subset_of_card_le
      (hNsub w (mem_insert_self w Y)) (hX_eq_K.symm ▸ connectivity_le_neighbor_card w)
    intro x hx; rw [← heq] at hx; exact (G.mem_neighborFinset w x).mp hx
  have hper : ∀ i ∈ R2,
      2 * (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
        (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
      (2 * R3.card + 2 * al + 8) ≤
      4 * c + 4 * ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) := by
    intro i hi
    obtain ⟨hb, hWub, hdisj_i, hseg_i⟩ := hbal_t3 i hi
    have h3 := size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b i
      (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2 (mem_filter.mp hi).2
      (hw_all _ (mem_filter.mp (mem_filter.mp (mem_filter.mp hi).1).1).2)
      (hw_all _ (arcLen_spec hXsub hX2 i).2.2.1) hseg_i hdisj_i
    change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card)) at h3
    have hsub : R2.erase i ∪ R3 ⊆ IX_S.erase i := union_subset
      (erase_subset_erase i (filter_subset _ _))
      (fun j hj => mem_erase.mpr ⟨fun e => by subst e; have a := (mem_filter.mp hi).2; have b := (mem_filter.mp hj).2; clear * - a b; omega,
        (mem_filter.mp hj).1⟩)
    have hdisj_i' : Disjoint (R2.erase i) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
      have a := (mem_filter.mp (mem_erase.mp h1).2).2; have b := (mem_filter.mp h2).2; clear * - a b; omega
    have hsum_le : (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
        (∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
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
      rw [h1, ← sum_union hdisj_i']; exact sum_le_sum_of_subset hsub
    change 2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      2 * (2 - ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)) +
      al + (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤ 2 * c at hb
    clear * - hb hWub h3 hsum_le; omega
  calc 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8)
      = ∑ i ∈ R2, (2 * (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) + (2 * R3.card + 2 * al + 8)) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul]
    _ ≤ ∑ i ∈ R2, (4 * c + 4 * ((G.neighborFinset (segL C i) ∩ {w1, w2}).card +
          (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)) := sum_le_sum hper
    _ = 4 * c * R2.card + 4 * ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ {w1, w2}).card +
          (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum]; ring
private lemma dom_sparse_heWS2_ub [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (C : List V) (hC : IsSimpleCycle G C) (w : V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset) (hYsub : Y ⊆ C.toFinset) (hdisjXY : Disjoint X Y)
    (hX2 : 2 ≤ X.card)
    (hYiff : ∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
      C[cycPrev C.length i.val]'(cycPrev_lt ((Nat.zero_le _).trans_lt i.isLt)) ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt ((Nat.zero_le _).trans_lt i.isLt)) ∈ X)
    (hW1b : ∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
      C[cycNext C.length i.val]'(cycNext_lt ((Nat.zero_le _).trans_lt i.isLt)) ∈ X))
    (hW2' : ∀ w' : V, w' ∉ C → w' ≠ w →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycNext C.length i.val]'(cycNext_lt ((Nat.zero_le _).trans_lt i.isLt))) ∧
           G.Adj w' (C[cycNext C.length j.val]'(cycNext_lt ((Nat.zero_le _).trans_lt j.isLt))))) ∧
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ (G.Adj w' (C[cycPrev C.length i.val]'(cycPrev_lt ((Nat.zero_le _).trans_lt i.isLt))) ∧
           G.Adj w' (C[cycPrev C.length j.val]'(cycPrev_lt ((Nat.zero_le _).trans_lt j.isLt)))))) :
    let W' := (univ \ C.toFinset).erase w
    let R2 := segR2 C X
    ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) ≤
      2 * W'.card := by
  let W' := (univ \ C.toFinset).erase w
  let R2 := segR2 C X
  have hswap : ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) =
      ∑ u ∈ W', ∑ i ∈ R2, (G.neighborFinset u ∩ openArc C X i).card := by
    rw [sum_comm]; refine sum_congr rfl fun i hi => ?_
    have ho := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).1
    have hne : segL C i ≠ segR C X i := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).2.ne
    have h1 : (G.neighborFinset (segL C i) ∩ W').card = ∑ u ∈ W', if G.Adj u (segL C i) then 1 else 0 := by
      rw [show G.neighborFinset (segL C i) ∩ W' = W'.filter (fun u => G.Adj u (segL C i)) by
        ext u; simp [G.mem_neighborFinset, adj_comm, and_comm], card_filter]
    have h2 : (G.neighborFinset (segR C X i) ∩ W').card = ∑ u ∈ W', if G.Adj u (segR C X i) then 1 else 0 := by
      rw [show G.neighborFinset (segR C X i) ∩ W' = W'.filter (fun u => G.Adj u (segR C X i)) by
        ext u; simp [G.mem_neighborFinset, adj_comm, and_comm], card_filter]
    rw [h1, h2, ← sum_add_distrib]; refine sum_congr rfl fun u _ => ?_
    rw [ho, show G.neighborFinset u ∩ {segL C i, segR C X i} =
        ({segL C i, segR C X i} : Finset V).filter (fun z => G.Adj u z) by
      ext z; simp [G.mem_neighborFinset, and_comm], card_filter, sum_pair hne]
  dsimp only
  rw [hswap]
  calc ∑ u ∈ W', ∑ i ∈ R2, (G.neighborFinset u ∩ openArc C X i).card
      ≤ ∑ _u ∈ W', 2 := sum_le_sum fun u hu => by
        have hu_notC : u ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hu).2).2 (List.mem_toFinset.mpr h)
        obtain ⟨heq, hle2, _, _, _, _, _, _⟩ :=
          eWS_sharp_per_w' htri C hC w u hu_notC (mem_erase.mp hu).1 X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
        have hsum_eq : ∑ i ∈ R2, (G.neighborFinset u ∩ openArc C X i).card =
            ∑ i ∈ R2, ((if G.Adj u (segL C i) then 1 else 0) + (if G.Adj u (segR C X i) then 1 else 0)) := by
          refine sum_congr rfl fun i hi => ?_
          have ho := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).1
          have hne : segL C i ≠ segR C X i := (openArc_R2_eq C hC X hXsub hX2 i (mem_filter.mp hi).2).2.ne
          rw [ho, show G.neighborFinset u ∩ {segL C i, segR C X i} =
              ({segL C i, segR C X i} : Finset V).filter (fun z => G.Adj u z) by
            ext z; simp [G.mem_neighborFinset, and_comm], card_filter, sum_pair hne]
        change (R2.filter (fun i => G.Adj u (segL C i) ∨ G.Adj u (segR C X i))).card =
          ∑ i ∈ R2, ((if G.Adj u (segL C i) then 1 else 0) + (if G.Adj u (segR C X i) then 1 else 0)) at heq
        change (R2.filter (fun i => G.Adj u (segL C i) ∨ G.Adj u (segR C X i))).card + _ + _ ≤ 2 at hle2
        rw [hsum_eq, ← heq]; clear * - hle2; omega
    _ = 2 * W'.card := by rw [sum_const, smul_eq_mul]; ring
private lemma dom_sparse_goodR2_lb [DecidableRel G.Adj]
    (C : List V) (hC : IsSimpleCycle G C) (w : V)
    (X Y : Finset V) (hXsub : X ⊆ C.toFinset)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) (hX2 : 2 ≤ X.card) :
    let R2 := segR2 C X
    R2.card - 2 * (X.card - vertexConnectivity G) ≤
      (R2.filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt))).card := by
  let R2 := segR2 C X
  let goodR2 := R2.filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt))
  let Uw := X \ (G.neighborFinset w ∩ X)
  have hUw_card : Uw.card ≤ X.card - vertexConnectivity G := by
    rw [card_sdiff_of_subset inter_subset_right, inter_eq_left.mpr (hNsub w (mem_insert_self w Y))]
    have := connectivity_le_neighbor_card (G := G) w; omega
  have hsub : R2 \ goodR2 ⊆ (R2.filter (fun i => C[i.val]'i.isLt ∈ Uw)) ∪
      (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ Uw)) := by
    intro i hi; have hiR2 := (mem_sdiff.mp hi).1
    have h1 : ¬ (G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt)) :=
      fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨hiR2, h⟩)
    by_cases ha : G.Adj w (C[i.val]'i.isLt)
    · exact mem_union_right _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr ⟨(arcLen_spec hXsub hX2 i).2.2.1,
        by simp [G.mem_neighborFinset, show ¬ G.Adj w _ from fun hb => h1 ⟨ha, hb⟩]⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hiR2, mem_sdiff.mpr
        ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hiR2).1).1).2, by simp [G.mem_neighborFinset, ha]⟩⟩)
  have hL : (R2.filter (fun i => C[i.val]'i.isLt ∈ Uw)).card ≤ Uw.card := by
    have hinj : Set.InjOn (fun i : Fin C.length => C[i.val]'i.isLt)
        (↑(R2.filter (fun i => C[i.val]'i.isLt ∈ Uw)) : Set (Fin C.length)) :=
      fun a _ b _ h => Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h)
    rw [← card_image_of_injOn hinj]
    exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
  have hR : (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ Uw)).card ≤ Uw.card := by
    have hinj : Set.InjOn (fun i : Fin C.length => C[(nextX C X i).val]'(nextX C X i).isLt)
        (↑(R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ Uw)) : Set (Fin C.length)) :=
      fun a ha b hb h => nextX_injOn hXsub hX2 (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hb).1).1).1 (Fin.ext ((List.Nodup.getElem_inj_iff hC.2.1).mp h))
    rw [← card_image_of_injOn hinj]
    exact card_le_card fun x hx => by obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hi).2
  have hdiff' : R2.card - goodR2.card ≤ (R2.filter (fun i => C[i.val]'i.isLt ∈ Uw)).card +
      (R2.filter (fun i => C[(nextX C X i).val]'(nextX C X i).isLt ∈ Uw)).card := by
    rw [← card_sdiff_of_subset (show goodR2 ⊆ R2 from filter_subset _ _)]
    exact (card_le_card hsub).trans (card_union_le _ _)
  dsimp only
  change R2.card - 2 * (X.card - vertexConnectivity G) ≤ goodR2.card
  clear * - hdiff' hL hR hUw_card; omega
private lemma dom_sparse_W_ge2 [DecidableRel G.Adj]
    (hK5 : 5 ≤ vertexConnectivity G) (C : List V) (hC : IsSimpleCycle G C)
    (hCW_card : C.length + (univ \ C.toFinset).card = Fintype.card V)
    (hnoHam : ¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) :
    2 ≤ (univ \ C.toFinset).card := by
  let W := univ \ C.toFinset
  change 2 ≤ W.card; change C.length + W.card = Fintype.card V at hCW_card
  by_contra! hlt
  by_cases hW0 : W.card = 0
  · exact hnoHam (hamiltonian_of_list_chain C ⟨by intro h; rw [h] at hC; exact absurd hC.1 (by simp), hC.2.1, hC.2.2.1⟩ (by omega))
  · have hW1 : W.card = 1 := by omega
    obtain ⟨w0, hw0_eq⟩ := card_eq_one.mp hW1
    have hw0_notC : w0 ∉ C := fun h => by
      have hm : w0 ∈ W := hw0_eq.symm ▸ mem_singleton_self w0
      exact (mem_sdiff.mp hm).2 (List.mem_toFinset.mpr h)
    have hdeg : 0 < (G.neighborFinset w0).card :=
      lt_of_lt_of_le (by omega) (connectivity_le_neighbor_card (G := G) w0)
    obtain ⟨x, hxN⟩ := card_pos.mp hdeg
    have hxC : x ∈ C := by
      by_contra hxnotC
      have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_univ x, by simpa [List.mem_toFinset] using hxnotC⟩
      rw [hw0_eq, mem_singleton] at hxW
      exact G.loopless.irrefl w0 (hxW ▸ (G.mem_neighborFinset w0 x).mp hxN)
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hxC
    let A := cycleArc C idx
    have hAp := cycleArc_isSimplePath hC hidx
    have hAlen : A.length = C.length := cycleArc_length (by omega)
    have hw0_notA : w0 ∉ A := fun h => hw0_notC (mem_cycleArc.mp h)
    have hch : (w0 :: A).IsChain G.Adj := List.isChain_cons.mpr ⟨fun y hy => by
      have hy' : y = A.head hAp.1 := by rw [List.head?_eq_some_head hAp.1] at hy; exact (Option.some.inj hy).symm
      rw [hy', cycleArc_head hidx hAp.1]; exact (G.mem_neighborFinset w0 _).mp hxN, hAp.2.2⟩
    exact hnoHam (hamiltonian_of_list_chain (w0 :: A)
      ⟨List.cons_ne_nil w0 A, List.nodup_cons.mpr ⟨hw0_notA, hAp.2.1⟩, hch⟩ (by simp [hAlen]; omega))
private lemma dom_sparse_heW_lb [DecidableRel G.Adj]
    (C : List V) (hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v)
    (w : V) (X Y : Finset V) (hXsub : X ⊆ C.toFinset)
    (hNsub : ∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) :
    let W' := (univ \ C.toFinset).erase w
    let S := C.toFinset \ (X ∪ Y)
    W'.card * vertexConnectivity G ≤
      (∑ u ∈ W', (G.neighborFinset u ∩ X).card) + (∑ u ∈ W', (G.neighborFinset u ∩ S).card) := by
  let W' := (univ \ C.toFinset).erase w
  let S := C.toFinset \ (X ∪ Y)
  dsimp only
  calc W'.card * vertexConnectivity G = ∑ _u ∈ W', vertexConnectivity G := by rw [sum_const, smul_eq_mul]
    _ ≤ ∑ u ∈ W', ((G.neighborFinset u ∩ X).card + (G.neighborFinset u ∩ S).card) := sum_le_sum fun u hu => by
        have hu_notC : u ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hu).2).2 (List.mem_toFinset.mpr h)
        have hsub : G.neighborFinset u ⊆ (G.neighborFinset u ∩ X) ∪ (G.neighborFinset u ∩ S) := by
          intro z hz
          by_cases hzC : z ∈ C.toFinset
          · by_cases hzX : z ∈ X
            · exact mem_union_left _ (mem_inter.mpr ⟨hz, hzX⟩)
            · have hznotY : z ∉ Y := fun hy =>
                hu_notC (List.mem_toFinset.mp (hXsub (hNsub z (mem_insert_of_mem hy)
                  ((G.mem_neighborFinset z u).mpr ((G.mem_neighborFinset u z).mp hz).symm))))
              exact mem_union_right _ (mem_inter.mpr ⟨hz, mem_sdiff.mpr ⟨hzC, by simp [hzX, hznotY]⟩⟩)
          · exact (hdom u z hu_notC (fun h => hzC (List.mem_toFinset.mpr h)) ((G.mem_neighborFinset u z).mp hz)).elim
        exact (connectivity_le_neighbor_card (G := G) u).trans ((card_le_card hsub).trans (card_union_le _ _))
    _ = (∑ u ∈ W', (G.neighborFinset u ∩ X).card) + (∑ u ∈ W', (G.neighborFinset u ∩ S).card) := sum_add_distrib
theorem dom_sparse_3k_plus_c_of_killers [DecidableRel G.Adj]
    (hG : G.Connected) (hK5 : 5 ≤ vertexConnectivity G)
    (ht : largestInducedTreeSize G - 2 ≤ vertexConnectivity G)
    (htough : ∀ U : Finset V, U.Nonempty →
      Nat.card (G.induce ((U : Set V)ᶜ)).ConnectedComponent ≤ U.card)
    (htri : G.CliqueFree 3)
    (c : ℕ)
    (hcK : (c = 3 ∧ 5 ≤ vertexConnectivity G ∧ vertexConnectivity G ≤ 25) ∨
           (c = 4 ∧ 15 ≤ vertexConnectivity G ∧ vertexConnectivity G ≤ 40))
    (hcard : Fintype.card V = 3 * vertexConnectivity G + c)
    (C : List V)
    (hC : 3 ≤ C.length ∧ C.Nodup ∧ C.IsChain G.Adj ∧ ∃ h : C ≠ [], G.Adj (C.getLast h) (C.head h))
    (hCge : 2 * vertexConnectivity G ≤ C.length)
    (hCmax : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length)
    (hkill_t2 : ∀ (k q r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al
      u r2_w2 r3_mid r3_hit mBstar eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm : ℕ),
      vertexConnectivity G ≤ k → 2 ≤ r → r + q = k →
      2 * (k - vertexConnectivity G) < r2 →
      r2 + r3 + r4 = r → 2 * r2 + 3 * r3 + r4_sum = s →
      (r4 = 0 → r4_sum = 0) → 4 * r4 + r4_odd ≤ r4_sum → r4_odd ≤ r4 →
      r4_sum - 2 * r4 - r4_odd = al → (r4_sum + r4_odd) % 2 = 0 →
      k + q + s + 2 = 3 * vertexConnectivity G + c →
      al + 2 * (k - vertexConnectivity G) + 2 ≤ 2 * c →
      2 * (r - r2) + al ≤ 2 * (2 * c - 2 * (k - vertexConnectivity G) - 2) →
      eXS + eXW ≤ r * vertexConnectivity G + (k - vertexConnectivity G) →
      2 * (q + 1) * r ≤ eXS2 + eXS_ends + 2 * (q + 1) * (k - vertexConnectivity G) →
      eXS2 + eXS_mid + eXS_ends ≤ eXS →
      2 * (q + 1) * (r - r2) ≤ eXS_ends + 2 * (q + 1) * (k - vertexConnectivity G) →
      2 * (r - r2) ≤ eXS_ends →
      vertexConnectivity G ≤ eXW + eWS → eXW + u = k →
      2 * eWS ≤ 2 * r3_mid + r4_sum - 2 * r4 + r4_odd →
      r3_mid ≤ r3 → r3_mid ≤ r3_hit → r3_hit ≤ r3 →
      r3 ≤ r3_hit + u → (u ≤ 1 → r3_hit = r3) →
      r2_w2 ≤ r2 → r2 ≤ r2_w2 + 2 * u →
      r2 - 2 * (k - vertexConnectivity G) ≤ mBstar + u →
      (1 ≤ mBstar → al + 2 * mBstar ≤ 2 * c - 2 * (k - vertexConnectivity G)) →
      (1 ≤ r2_w2 → al + 2 * (r2_w2 - 1) + 2 * r3_hit ≤ 2 * c - 2 * (k - vertexConnectivity G) - 2) →
      al + 2 * r3_hit ≤ 2 * c - 2 * (k - vertexConnectivity G) - 2 →
      (1 ≤ r2_w2 → 2 * r3 + 2 * al + 4 * (r2_w2 - 1) + 2 * r3_hit ≤ 2 * (2 * c - 2 * (k - vertexConnectivity G) - 2)) →
      2 * r3 + 2 * al + 2 * r3_hit ≤ 2 * (2 * c - 2 * (k - vertexConnectivity G) - 2) →
      2 * ((r2 - 2 * (k - vertexConnectivity G)) * r2_w2 - r2_w2) ≤ S_R2 →
      2 * mBstar * (mBstar - 1) ≤ S_R2 →
      2 * vertexConnectivity G * s ≤ 2 * eXS + s * s + 2 * eWS →
      2 * r2 * k + r2 * al + S_R2 + R3L ≤ 2 * eXS2 + r2 * (2 * c - 2 * (k - vertexConnectivity G) - 2) →
      2 * r3 * vertexConnectivity G ≤ 2 * eXS_mid + R3L + 2 * r3_mid + 4 * r3 * r3 + r3 * (r4_sum + r4_odd) →
      2 * (r3 - r3_mid) * vertexConnectivity G ≤ 2 * eXS_mid + 2 * E_mnm + 4 * (r3 - r3_mid) * r3 + (r3 - r3_mid) * (r4_sum + r4_odd) →
      (r3 + r4) * (2 * vertexConnectivity G + r4_odd) + 2 * r3_mid * (r2 - 2 * (k - vertexConnectivity G)) + 2 * E_mnm ≤
        eXS_ends + (r3 + r4) * (2 * r2 + 2 * r3 + r4_sum) →
      False)
    (hkill_t3dpos_t4plus : ∀ (k q r s t r2 r3 r4 r4_sum r4_odd eXS eXW eWS al eWS2 minDwG
      eXS2 eXS_mid eXS_nonR2_ends R3L : ℕ),
      vertexConnectivity G ≤ k → k - vertexConnectivity G ≤ c → 2 ≤ r → r + q = k →
      ((t = 3 ∧ 1 ≤ k - vertexConnectivity G) ∨ 4 ≤ t) →
      2 * (k - vertexConnectivity G) < r2 →
      r2 + r3 + r4 = r → 2 * r2 + 3 * r3 + r4_sum = s →
      (r4 = 0 → r4_sum = 0) → 4 * r4 + r4_odd ≤ r4_sum → r4_odd ≤ r4 →
      r4_sum - 2 * r4 - r4_odd = al →
      k + q + s + t = 3 * vertexConnectivity G + c →
      eXS + eXW ≤ r * vertexConnectivity G + (k - vertexConnectivity G) →
      2 * (q + 1) * r ≤ eXS + 2 * (q + 1) * (k - vertexConnectivity G) →
      eXS2 + eXS_mid + eXS_nonR2_ends ≤ eXS →
      2 * (q + 1) * (r - r2) ≤ eXS_nonR2_ends + 2 * (q + 1) * (k - vertexConnectivity G) →
      2 * (r - r2) ≤ eXS_nonR2_ends →
      (t - 1) * vertexConnectivity G ≤ eXW + eWS →
      2 * eWS ≤ (t - 1) * (4 + 2 * r3 + r4_sum - 2 * r4 + r4_odd) →
      eWS2 ≤ 2 * (t - 1) → minDwG ≤ t - 1 →
      (r2 - 2 * (k - vertexConnectivity G)) * minDwG ≤ eWS2 →
      al + 2 * (t - 1 - minDwG) ≤ 2 * c - 2 * (k - vertexConnectivity G) →
      2 * (r - r2) + al + 4 * (t - 1 - minDwG) ≤ 2 * (2 * c - 2 * (k - vertexConnectivity G)) →
      2 * vertexConnectivity G * s ≤ 2 * eXS + s * s + 2 * eWS →
      2 * r2 * k + 2 * r2 * (t - 1) + r2 * al + R3L ≤
        2 * eXS2 + 2 * eWS2 + r2 * (2 * c - 2 * (k - vertexConnectivity G)) →
      2 * r3 * vertexConnectivity G ≤ 2 * eXS_mid + R3L + 2 * r3 * (t - 1) + 4 * r3 * r3 + r3 * (r4_sum + r4_odd) →
      False)
    (hkill_t3_d0 :
      ¬ (c = 3 ∧ 9 ≤ vertexConnectivity G) →
      (¬ ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) →
      ∀ (w w1 w2 : V), w ∉ C → w1 ∉ C → w2 ∉ C → w1 ≠ w → w2 ≠ w → w1 ≠ w2 →
      C.length + 3 = Fintype.card V → 5 ≤ C.length →
      ∀ (X Y : Finset V), X ⊆ C.toFinset → Y ⊆ C.toFinset → Disjoint X Y →
      w ∉ X → w ∉ Y → (∀ y ∈ insert w Y, G.neighborFinset y ⊆ X) →
      X.card = vertexConnectivity G → 2 ≤ X.card →
      (∀ i : Fin C.length, C[i.val]'i.isLt ∈ Y ↔
        C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt)) ∈ X ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt)) ∈ X) →
      (∀ i : Fin C.length, ¬ (C[i.val]'i.isLt ∈ X ∧
        C[(i.val + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt)) ∈ X)) →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ G.Adj (C[(i.val + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt)))
                (C[(j.val + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt j.isLt)))) →
      (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
        ¬ G.Adj (C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt)))
                (C[(j.val + C.length - 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt j.isLt)))) →
      (∀ w' : V, w' ∉ C → w' ≠ w →
        (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
          ¬ (G.Adj w' (C[(i.val + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt))) ∧
             G.Adj w' (C[(j.val + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt j.isLt))))) ∧
        (∀ i j : Fin C.length, i ≠ j → C[i.val]'i.isLt ∈ X → C[j.val]'j.isLt ∈ X →
          ¬ (G.Adj w' (C[(i.val + C.length - 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i.isLt))) ∧
             G.Adj w' (C[(j.val + C.length - 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt j.isLt)))))) →
      (∀ (i1 : Fin C.length) (len m : ℕ), 2 ≤ len → len + 1 < m → m + 1 < C.length →
        C[i1.val]'i1.isLt ∈ X →
        C[(i1.val + len + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)) ∈ X →
        (∀ s, 1 ≤ s → s ≤ len →
          C[(i1.val + s) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)) ∉ X) →
        C[(i1.val + m) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)) ∉ X ∪ Y →
        C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)) ∉ X ∪ Y →
        ¬ (G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)))
                 (C[(i1.val + m) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt))) ∧
           G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)))
                 (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)))) ∧
        ¬ (G.Adj (C[(i1.val + len) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)))
                 (C[(i1.val + m) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt))) ∧
           G.Adj (C[(i1.val + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt)))
                 (C[(i1.val + m + 1) % C.length]'(Nat.mod_lt _ ((Nat.zero_le _).trans_lt i1.isLt))))) →
      (univ \ C.toFinset).erase w = {w1, w2} →
      (∑ u ∈ C.toFinset \ (X ∪ Y), (G.neighborFinset u ∩ X).card) +
        ((G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card) ≤
        (X.card - Y.card) * vertexConnectivity G →
      2 * (Y.card + 1) * (X.card - Y.card) ≤ ∑ u ∈ C.toFinset \ (X ∪ Y), (G.neighborFinset u ∩ X).card →
      2 * vertexConnectivity G ≤
        ((G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card) +
        ((G.neighborFinset w1 ∩ (C.toFinset \ (X ∪ Y))).card + (G.neighborFinset w2 ∩ (C.toFinset \ (X ∪ Y))).card) →
      2 ≤ X.card - Y.card →
      X.card + Y.card + (C.toFinset \ (X ∪ Y)).card + 3 = 3 * vertexConnectivity G + c →
      False) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  by_contra hnoHam
  let K := vertexConnectivity G
  have h4k_sub1 : Fintype.card V ≤ 4 * K - 1 := by
    rcases hcK with ⟨rfl, h5, _⟩ | ⟨rfl, h15, _⟩ <;> omega
  have hdom_all : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length = C.length → ∀ u v : V, u ∉ D → v ∉ D → ¬ G.Adj u v := by
    intro D hD hDlen
    exact dominating_longest_cycle_of_card_le_four_mul_sub_one
      hG htri hK5 h4k_sub1 D hD (by omega) (fun E hE => (hCmax E hE).trans (by omega))
  let W := univ \ C.toFinset
  have hCW_card : C.length + W.card = Fintype.card V := by
    have h1 : C.toFinset.card + W.card = Fintype.card V := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      have := card_le_univ C.toFinset; omega
    rwa [List.toFinset_card_of_nodup hC.2.1] at h1
  have hW_ge2 : 2 ≤ W.card := dom_sparse_W_ge2 hK5 C hC hCW_card hnoHam
  obtain ⟨w, hwW⟩ := card_pos.mp (by omega : 0 < W.card)
  have hw : w ∉ C := fun h => (mem_sdiff.mp hwW).2 (List.mem_toFinset.mpr h)
  have hdom : ∀ u v : V, u ∉ C → v ∉ C → ¬ G.Adj u v := hdom_all C hC rfl
  obtain ⟨X, Y, hXsub, hYsub, hdisjXY, hwX, hwY, hNsub, hYiff, hW1b, hW2a, hW2b, hW2', hW3, hHop⟩ :=
    woodall_fixed_point_properties_of_dom
      C hC hCmax hdom_all w hw
  have hR2_ex := exists_size2_segment_of_dom_le_three_mul_add_four hK5 htri ht htough
    (by rcases hcK with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega) C hC hdom w hw hW_ge2 hnoHam
    X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hW2' hHop
  let W' := W.erase w
  let IX := segIX C X
  let IX_S := segIXS C X
  let R2 := segR2 C X
  let R3 := segR3 C X
  let R4 := segR4 C X
  let S := C.toFinset \ (X ∪ Y)
  have hR2_ne : R2.Nonempty := by
    obtain ⟨i0, hi0X, hi02⟩ := hR2_ex
    exact ⟨i0, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ i0, hi0X⟩, by omega⟩, hi02⟩⟩
  have hr2_pos : 1 ≤ R2.card := card_pos.mpr hR2_ne
  have hK_le_X : K ≤ X.card :=
    (connectivity_le_neighbor_card w).trans (card_le_card (hNsub w (mem_insert_self w Y)))
  have hX2 : 2 ≤ X.card := by linarith only [hK5, hK_le_X]
  obtain ⟨hIX_c, _, hIX_sum, hS_eq, hS_c, hends⟩ :=
    seg_partition_summary C hC X Y hXsub hYsub hdisjXY hX2 hYiff hW1b
  change IX.card = X.card at hIX_c
  change IX_S.card + Y.card = X.card at hIX_sum
  change S = IX_S.biUnion (openArc C X) at hS_eq
  change S.card = ∑ i ∈ IX_S, segLen C X i at hS_c
  change ∀ i ∈ IX_S, _ at hends
  have hr2 : 2 ≤ IX_S.card := by
    have hdisjXS : Disjoint X S := Finset.disjoint_left.mpr fun x hx hS => (mem_sdiff.mp hS).2 (mem_union_left Y hx)
    have hdisjYS : Disjoint Y S := Finset.disjoint_left.mpr fun y hy hS => (mem_sdiff.mp hS).2 (mem_union_right X hy)
    have hwS : w ∉ S := fun h => hw (List.mem_toFinset.mp (mem_sdiff.mp h).1)
    have hSne : S.Nonempty := by
      obtain ⟨i0, hi0R2⟩ := hR2_ne
      exact ⟨segL C i0, hS_eq.symm ▸ mem_biUnion.mpr ⟨i0, (mem_filter.mp hi0R2).1, (hends i0 (mem_filter.mp hi0R2).1).1⟩⟩
    have h2 := two_le_seg_count_of_one_tough htough X Y S w (card_pos.mp (by omega))
      hdisjXY hdisjXS hdisjYS hwX hwY hwS hNsub (fun _ => hSne) (by omega)
    omega
  have hC_part : X.card + Y.card + S.card = C.length := by
    have hXY_sub : X ∪ Y ⊆ C.toFinset := union_subset hXsub hYsub
    have h1 : (X ∪ Y).card + S.card = C.toFinset.card := by
      rw [card_sdiff_of_subset hXY_sub]; exact Nat.add_sub_of_le (card_le_card hXY_sub)
    rw [card_union_of_disjoint hdisjXY, List.toFinset_card_of_nodup hC.2.1] at h1; exact h1
  have hn : X.card + Y.card + S.card + W.card = 3 * K + c := by linarith only [hC_part, hCW_card, hcard]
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
  have h2R4_le_al : 2 * R4.card ≤ al := by omega
  have hs_lb : 3 * IX_S.card ≤ S.card + R2.card := by linarith only [hr_split, hs_split, hr4_lb, Nat.zero_le r4_odd, Nat.zero_le R4.card]
  have hal_lb : S.card + R2.card ≤ 3 * IX_S.card + al := by omega
  let eXS := ∑ u ∈ S, (G.neighborFinset u ∩ X).card
  let eXW := ∑ u ∈ W', (G.neighborFinset u ∩ X).card
  let eWS := ∑ u ∈ W', (G.neighborFinset u ∩ S).card
  let eXS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)
  let eWS2 := ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
  let eXS_mid := ∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ X).card
  let eXS_R3_ends := ∑ j ∈ R3, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)
  let eXS_R4_ends := ∑ j ∈ R4, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card)
  let R3L := ∑ i ∈ R2, ∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
    (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
  let S_R2 := ∑ i ∈ R2, ∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
    (G.neighborFinset (segR C X i) ∩ openArc C X j).card))
  have hW'_card : W'.card = W.card - 1 := card_erase_of_mem hwW
  have heX_ub : eXS + eXW ≤ IX_S.card * K + (X.card - K) :=
    eXS_add_eXW_le htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
  have hDS : 2 * (Y.card + 1) * IX_S.card ≤ eXS + 2 * (Y.card + 1) * (X.card - K) :=
    double_star_eXS_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY hNsub hYiff hW1b hX2
  have heW_lb : (W.card - 1) * K ≤ eXW + eWS := by
    rw [← hW'_card]; exact dom_sparse_heW_lb C hdom w X Y hXsub hNsub
  have hMantel : 2 * K * S.card ≤ 2 * eXS + S.card * S.card + 2 * eWS :=
    mantel_S_bound htri C w X Y hNsub
  have heWS2_ub : eWS2 ≤ 2 * (W.card - 1) := by
    rw [← hW'_card]
    exact dom_sparse_heWS2_ub htri C hC w X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
  have hbal_every_R2 : ∀ i ∈ R2,
      2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
      2 * (W'.card - ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)) +
      al +
      (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
             (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
      2 * (X.card - K) ≤ 2 * c ∧
      (G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card ≤ X.card ∧
      (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card ≤ W'.card ∧
      Disjoint (G.neighborFinset (segL C i)) (G.neighborFinset (segR C X i)) ∧
      (∀ j ∈ IX_S.erase i,
        2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
          segLen C X j + segLen C X j % 2 ∧
        (2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
            segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
          (G.Adj (segL C i) (segL C j) ∨ G.Adj (segR C X i) (segL C j)) ∧
          (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segR C X j)))) := by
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
    have hXleV : X.card ≤ Fintype.card V := by
      calc X.card ≤ C.toFinset.card := card_le_card hXsub
        _ ≤ Fintype.card V := card_le_univ _
    exact ⟨by omega, hXub, hWub, hdisj_ab, hseg_ub⟩
  obtain ⟨i0_any, hi0_any⟩ := hR2_ne
  have hslack_basic : al + 2 * (X.card - K) ≤ 2 * c := by
    have h1 := (hbal_every_R2 i0_any hi0_any).1
    exact (Nat.add_le_add_right ((Nat.le_add_left al _).trans (Nat.le_add_right _ _)) _).trans h1
  have hd_le_c : X.card - K ≤ c := by linarith only [hslack_basic, Nat.zero_le al]
  obtain ⟨heXS_split, hnonR2_lb, hM3_any, hmid_le_R3L, _⟩ :=
    eXS_decomp_and_M3 htri C hC w X Y hXsub hYsub hdisjXY hNsub hX2 hYiff hW1b hW2a hW2b hW3
  change eXS2 + eXS_mid + eXS_R3_ends + eXS_R4_ends ≤ eXS at heXS_split
  change 2 * (R3.card + R4.card) ≤ eXS_R3_ends + eXS_R4_ends at hnonR2_lb
  change ∀ R3_sub ⊆ R3, _ at hM3_any
  change 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) ≤ R3L at hmid_le_R3L
  have hdisj34 : Disjoint R3 R4 := Finset.disjoint_left.mpr fun j h3 h4 => by
    have a := (mem_filter.mp h3).2; have b := (mem_filter.mp h4).2; omega
  have hR2_sum_bal : 2 * R2.card * X.card + 2 * R2.card * W'.card + R2.card * al + S_R2 + R3L ≤
      2 * eXS2 + 2 * eWS2 + R2.card * (2 * c - 2 * (X.card - K)) := by
    have hper : ∀ i ∈ R2,
        2 * X.card + 2 * W'.card + al +
        (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
        (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
          (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤
        2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
        2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) +
        (2 * c - 2 * (X.card - K)) := by
      intro i hiR2
      obtain ⟨hbal, hXub, hWub, _, _⟩ := hbal_every_R2 i hiR2
      have hsub : R2.erase i ∪ R3 ⊆ IX_S.erase i := union_subset
        (erase_subset_erase i (filter_subset _ _))
        (fun j hj => mem_erase.mpr ⟨fun e => by subst e; have := (mem_filter.mp hiR2).2; have := (mem_filter.mp hj).2; omega,
          (mem_filter.mp hj).1⟩)
      have hdisj_i : Disjoint (R2.erase i) R3 := Finset.disjoint_left.mpr fun j h1 h2 => by
        have := (mem_filter.mp (mem_erase.mp h1).2).2; have := (mem_filter.mp h2).2; omega
      have hsum_le : (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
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
        rw [h1, h2, ← sum_union hdisj_i]
        exact sum_le_sum_of_subset hsub
      clear * - hbal hXub hWub hsum_le; omega
    calc 2 * R2.card * X.card + 2 * R2.card * W'.card + R2.card * al + S_R2 + R3L
        = ∑ i ∈ R2, (2 * X.card + 2 * W'.card + al +
            (∑ j ∈ R2.erase i, (2 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
              (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
            (∑ j ∈ R3, (4 - 2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
              (G.neighborFinset (segR C X i) ∩ openArc C X j).card)))) := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib,
            sum_const, sum_const, sum_const, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring
      _ ≤ ∑ i ∈ R2, (2 * ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card) +
            2 * ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) +
            (2 * c - 2 * (X.card - K))) := sum_le_sum hper
      _ = 2 * eXS2 + 2 * eWS2 + R2.card * (2 * c - 2 * (X.card - K)) := by
          rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, smul_eq_mul]
  by_cases hr2_le_2d : R2.card ≤ 2 * (X.card - K)
  · by_cases hW2 : W.card = 2
    · have hW'1 : W'.card = 1 := by rw [hW'_card, hW2]
      obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp hW'1
      have hw2_mem : w2 ∈ W' := hw2_eq.symm ▸ mem_singleton_self w2
      have hw2_notC : w2 ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw2_mem).2).2 (List.mem_toFinset.mpr h)
      have hw2_ne : w2 ≠ w := (mem_erase.mp hw2_mem).1
      have hw2_no : ∀ i ∈ IX_S, ¬ G.Adj w2 (segL C i) ∧ ¬ G.Adj w2 (segR C X i) := fun i hi =>
        t2_no_w2_seg_ends C hC w w2 hw2_notC hw2_ne (by linarith only [hCW_card, hW2]) hnoHam X Y hXsub hYsub hdisjXY hX2
          hYiff hW1b hHop i (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
      have hw2_deg0 : ∀ i ∈ R2, (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card = 0 := by
        intro i hi; have hno := hw2_no i (mem_filter.mp hi).1; rw [hw2_eq]
        have h1 : G.neighborFinset (segL C i) ∩ {w2} = ∅ := by
          ext z; simp only [mem_inter, G.mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
          rintro ⟨ha, rfl⟩; exact hno.1 ha.symm
        have h2 : G.neighborFinset (segR C X i) ∩ {w2} = ∅ := by
          ext z; simp only [mem_inter, G.mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
          rintro ⟨ha, rfl⟩; exact hno.2 ha.symm
        rw [h1, h2]; simp
      have heWS2_0 : eWS2 = 0 := sum_eq_zero fun i hi => hw2_deg0 i hi
      have heWS_t2 : eWS ≤ S.card - 2 * IX_S.card := by
        have hcap := (eWS_sharp_per_w' htri C hC w w2 hw2_notC hw2_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2').2.2.2.2.2.2.2 hw2_no
        change 2 * (G.neighborFinset w2 ∩ S).card ≤
          2 * (R3.filter (fun j => G.Adj w2 (segMid C j))).card + r4_sum - 2 * R4.card + r4_odd at hcap
        have hm_le : (R3.filter (fun j => G.Adj w2 (segMid C j))).card ≤ R3.card := card_le_card (filter_subset _ _)
        have hW'sum : eWS = (G.neighborFinset w2 ∩ S).card := by dsimp only [eWS]; rw [hw2_eq, sum_singleton]
        clear * - hcap hm_le hW'sum hr_split hs_split hr4_lb hr4_odd_le; omega
      have hslack_t2 : al + 2 * (X.card - K) + 2 ≤ 2 * c := by
        have hbal := (hbal_every_R2 i0_any hi0_any).1
        have hw0 := hw2_deg0 i0_any hi0_any
        rw [hW'1, hw0, Nat.sub_zero, mul_one] at hbal
        have hle := (Nat.add_le_add_right ((Nat.add_le_add_right (Nat.le_add_left 2 _) al).trans (Nat.le_add_right _ _)) _).trans hbal
        linarith only [hle]
      have heXS2_t2 : 2 * R2.card * X.card + R2.card * al ≤ 2 * eXS2 + R2.card * (2 * c - 2 * (X.card - K) - 2) := by
        rw [hW'1, heWS2_0, mul_one, mul_zero, add_zero] at hR2_sum_bal
        have hsub : R2.card * (2 * c - 2 * (X.card - K) - 2) + 2 * R2.card = R2.card * (2 * c - 2 * (X.card - K)) := by
          have h2 : 2 ≤ 2 * c - 2 * (X.card - K) := Nat.le_sub_of_add_le (by linarith only [hslack_t2, Nat.zero_le al])
          calc R2.card * (2 * c - 2 * (X.card - K) - 2) + 2 * R2.card
              = R2.card * ((2 * c - 2 * (X.card - K) - 2) + 2) := by ring
            _ = R2.card * (2 * c - 2 * (X.card - K)) := by rw [Nat.sub_add_cancel h2]
        linarith only [hR2_sum_bal, hsub, Nat.zero_le S_R2, Nat.zero_le R3L]
      have hnonR2_deg_t2 : 2 * (IX_S.card - R2.card) * (2 * K - (S.card - (IX_S.card - R2.card) + R4.card)) ≤
          2 * (eXS_R3_ends + eXS_R4_ends) :=
        t2_nonR2_ends_deg_lb htri C hC w w2 X Y hXsub hYsub hdisjXY hNsub hX2 hYiff hW1b hW2a hW2b hw2_eq hw2_no
      exact p1_r2_le_2d_kill_t2 K c X.card Y.card IX_S.card S.card R2.card R4.card eXS eXW eWS al
        eXS2 (eXS_R3_ends + eXS_R4_ends)
        hcK hK_le_X hr2 hIX_sum hr2_pos hr2_le_2d (card_le_card (filter_subset _ _))
        (by linarith only [hn, hW2]) hs_lb hal_lb h2R4_le_al (Nat.le_sub_of_add_le (by linarith only [hr_split, Nat.zero_le R3.card])) hslack_t2
        heX_ub hDS (by simpa [hW2] using heW_lb) heWS_t2 hMantel
        (by linarith only [heXS_split, Nat.zero_le eXS_mid]) heXS2_t2 hnonR2_deg_t2
    · have ht3 : 3 ≤ W.card := Nat.lt_of_le_of_ne hW_ge2 (Ne.symm hW2)
      have heWS_t3 : eWS ≤ (W.card - 1) * (S.card - 2 * IX_S.card + 2) := by
        rw [← hW'_card]
        calc eWS = ∑ u ∈ W', (G.neighborFinset u ∩ S).card := rfl
          _ ≤ ∑ _u ∈ W', (S.card - 2 * IX_S.card + 2) := sum_le_sum fun u hu => by
              have h : (G.neighborFinset u ∩ S).card ≤ 2 + (S.card - 2 * IX_S.card) :=
                (w'_hits_at_most_two_ends C hC w X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2').2 u hu
              omega
          _ = W'.card * (S.card - 2 * IX_S.card + 2) := by rw [sum_const, smul_eq_mul]
      exact p1_r2_le_2d_kill_t3 K c X.card Y.card IX_S.card S.card W.card R2.card eXS eXW eWS al
        hcK hK_le_X hr2 hIX_sum ht3 hr2_pos hr2_le_2d (card_le_card (filter_subset _ _))
        hn hs_lb hal_lb hslack_basic heX_ub hDS heW_lb heWS_t3 hMantel
  have hr2_gt_2d : 2 * (X.card - K) < R2.card := Nat.lt_of_not_ge hr2_le_2d
  have hnonR2_ds : 2 * (Y.card + 1) * (R3.card + R4.card) ≤
      (eXS_R3_ends + eXS_R4_ends) + 2 * (Y.card + 1) * (X.card - K) := by
    have h := subset_double_star_ends_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY
      hNsub hYiff hW1b hX2 (R3 ∪ R4) (union_subset (filter_subset _ _) (filter_subset _ _))
    rw [card_union_of_disjoint hdisj34, sum_union hdisj34] at h; exact h
  have hDS_ends : 2 * (Y.card + 1) * IX_S.card ≤
      (eXS2 + (eXS_R3_ends + eXS_R4_ends)) + 2 * (Y.card + 1) * (X.card - K) := by
    have h := subset_double_star_ends_bound htri ht C hC w hw X Y hXsub hYsub hdisjXY hwX hwY
      hNsub hYiff hW1b hX2 IX_S Subset.rfl
    have hdisj23 : Disjoint R2 R3 := Finset.disjoint_left.mpr fun j h2 h3 => by
      have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h3).2; linarith only [a, b]
    have hdisj24 : Disjoint R2 R4 := Finset.disjoint_left.mpr fun j h2 h4 => by
      have a := (mem_filter.mp h2).2; have b := (mem_filter.mp h4).2; linarith only [a, b]
    have hunion : R2 ∪ (R3 ∪ R4) = IX_S := by
      ext j; simp only [mem_union, mem_filter, R2, R3, R4, segR2, segR3, segR4]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hj; have h2 := (mem_filter.mp hj).2
        by_cases e2 : segLen C X j = 2
        · exact Or.inl ⟨hj, e2⟩
        · by_cases e3 : segLen C X j = 3
          · exact Or.inr (Or.inl ⟨hj, e3⟩)
          · exact Or.inr (Or.inr ⟨hj, by omega⟩)
    have hsum_eq : ∑ j ∈ IX_S, ((G.neighborFinset (segL C j) ∩ X).card + (G.neighborFinset (segR C X j) ∩ X).card) =
        eXS2 + (eXS_R3_ends + eXS_R4_ends) := by
      rw [← hunion, sum_union (Finset.disjoint_union_right.mpr ⟨hdisj23, hdisj24⟩), sum_union hdisj34]
    rwa [hsum_eq] at h
  let goodR2 := R2.filter (fun i => G.Adj w (C[i.val]'i.isLt) ∧ G.Adj w (C[(nextX C X i).val]'(nextX C X i).isLt))
  have hgoodR2_lb : R2.card - 2 * (X.card - K) ≤ goodR2.card :=
    dom_sparse_goodR2_lb C hC w X Y hXsub hNsub hX2
  have hgood_ne : goodR2.Nonempty := card_pos.mp (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hr2_gt_2d) hgoodR2_lb)
  by_cases hW2 : W.card = 2
  · have hW'1 : W'.card = 1 := by rw [hW'_card, hW2]
    obtain ⟨w2, hw2_eq⟩ := card_eq_one.mp hW'1
    have hw2_mem : w2 ∈ W' := hw2_eq.symm ▸ mem_singleton_self w2
    have hw2_notC : w2 ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw2_mem).2).2 (List.mem_toFinset.mpr h)
    have hw2_ne : w2 ≠ w := (mem_erase.mp hw2_mem).1
    have hcard_t2 : C.length + 2 = Fintype.card V := by linarith only [hCW_card, hW2]
    have hC4 : 4 ≤ C.length := by linarith only [hCW_card, hcard, hW2, hK5, Nat.zero_le c]
    have hw2_no : ∀ i ∈ IX_S, ¬ G.Adj w2 (segL C i) ∧ ¬ G.Adj w2 (segR C X i) := fun i hi =>
      t2_no_w2_seg_ends C hC w w2 hw2_notC hw2_ne hcard_t2 hnoHam X Y hXsub hYsub hdisjXY hX2
        hYiff hW1b hHop i (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
    have hw2_deg0 : ∀ i ∈ R2, (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card = 0 := by
      intro i hi; have hno := hw2_no i (mem_filter.mp hi).1; rw [hw2_eq]
      have h1 : G.neighborFinset (segL C i) ∩ {w2} = ∅ := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
        rintro ⟨ha, rfl⟩; exact hno.1 ha.symm
      have h2 : G.neighborFinset (segR C X i) ∩ {w2} = ∅ := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_singleton, notMem_empty, iff_false]
        rintro ⟨ha, rfl⟩; exact hno.2 ha.symm
      rw [h1, h2]; simp
    have heWS2_0 : eWS2 = 0 := sum_eq_zero fun i hi => hw2_deg0 i hi
    have hbal_t2 : ∀ i ∈ R2,
        2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
        al +
        (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) +
        2 * (X.card - K) + 2 ≤ 2 * c ∧
        Disjoint (G.neighborFinset (segL C i)) (G.neighborFinset (segR C X i)) ∧
        (∀ j ∈ IX_S.erase i,
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
            segLen C X j + segLen C X j % 2 ∧
          (2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
              segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
            (G.Adj (segL C i) (segL C j) ∨ G.Adj (segR C X i) (segL C j)) ∧
            (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segR C X j)))) := by
      intro i hi; obtain ⟨hb, _, _, hd, hseg⟩ := hbal_every_R2 i hi; have h0 := hw2_deg0 i hi
      rw [hW'1, h0, Nat.sub_zero, mul_one] at hb; exact ⟨by linarith only [hb], hd, hseg⟩
    have ht2_bundle := t2_weapons_bundle htri C hC hCmax hnoHam w w2 hw hw2_notC hw2_ne hcard_t2 hC4
      X Y hXsub hYsub hdisjXY hNsub hX2 hK_le_X hYiff hW1b hW2a hW2b hW3 hw2_eq hw2_no c hbal_t2 hr2_gt_2d
    obtain ⟨heXW_u, hr3_mid_le, hr3_mid_hit, hr3_hit_le, hr3_hit_u, hr3_hit_u1, hr2_w2_le, hr2_w2_u,
      hmBstar_u, hBstar_ub, hw2_indiv1, hw2_indiv0, hw2_r3_1, hw2_r3_0, hS_R2_w2, hS_R2_bs, hends_deg⟩ := ht2_bundle
    let R3_mid := R3.filter (fun j => G.Adj w2 (segMid C j))
    have heXW_eq : eXW = (G.neighborFinset w2 ∩ X).card := by dsimp only [eXW]; rw [hw2_eq, sum_singleton]
    have heWS_eq : eWS = (G.neighborFinset w2 ∩ S).card := by dsimp only [eWS]; rw [hw2_eq, sum_singleton]
    have heWS_mid : 2 * eWS ≤ 2 * R3_mid.card + r4_sum - 2 * R4.card + r4_odd := by
      rw [heWS_eq]
      exact (eWS_sharp_per_w' htri C hC w w2 hw2_notC hw2_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2').2.2.2.2.2.2.2 hw2_no
    have hslack_t2 : al + 2 * (X.card - K) + 2 ≤ 2 * c := by
      have h1 := (hbal_t2 i0_any hi0_any).1
      exact (Nat.add_le_add_right (Nat.add_le_add_right ((Nat.le_add_left al _).trans (Nat.le_add_right _ _)) _) 2).trans h1
    have hr34_ub : 2 * (IX_S.card - R2.card) + al ≤ 2 * (2 * c - 2 * (X.card - K) - 2) := by
      obtain ⟨ig, hig_mem⟩ := hgood_ne
      have higR2 : ig ∈ R2 := (mem_filter.mp hig_mem).1
      obtain ⟨hbal_g, hdisj_g, hseg_g⟩ := hbal_t2 ig higR2
      have h3 := size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b ig
        (mem_filter.mp (mem_filter.mp (mem_filter.mp higR2).1).1).2 (mem_filter.mp higR2).2
        (mem_filter.mp hig_mem).2.1 (mem_filter.mp hig_mem).2.2 hseg_g hdisj_g
      change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C ig) ∩ X).card + (G.neighborFinset (segR C X ig) ∩ X).card)) +
        ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card + (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) at h3
      have hR3_sub : R3 ⊆ IX_S.erase ig := fun j hj => mem_erase.mpr
        ⟨fun e => by subst e; have a := (mem_filter.mp higR2).2; have b := (mem_filter.mp hj).2; linarith only [a, b], (mem_filter.mp hj).1⟩
      have hloss_le : ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) ≤
          ∑ j ∈ IX_S.erase ig, ((segLen C X j + segLen C X j % 2) -
            2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card +
                 (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) := sum_le_sum_of_subset hR3_sub
      clear * - hbal_g h3 hloss_le h2R4_le_al hr_split; omega
    have heXS2_bal : 2 * R2.card * X.card + R2.card * al + S_R2 + R3L ≤
        2 * eXS2 + R2.card * (2 * c - 2 * (X.card - K) - 2) := by
      rw [hW'1, heWS2_0, mul_one, mul_zero, add_zero] at hR2_sum_bal
      have hsub : R2.card * (2 * c - 2 * (X.card - K) - 2) + 2 * R2.card = R2.card * (2 * c - 2 * (X.card - K)) := by
        have h2 : 2 ≤ 2 * c - 2 * (X.card - K) := Nat.le_sub_of_add_le (by linarith only [hslack_t2, Nat.zero_le al])
        calc R2.card * (2 * c - 2 * (X.card - K) - 2) + 2 * R2.card
            = R2.card * ((2 * c - 2 * (X.card - K) - 2) + 2) := by ring
          _ = R2.card * (2 * c - 2 * (X.card - K)) := by rw [Nat.sub_add_cancel h2]
      linarith only [hR2_sum_bal, hsub]
    have hM3_all : 2 * R3.card * K ≤ 2 * eXS_mid + R3L + 2 * R3_mid.card + 4 * R3.card * R3.card + R3.card * (r4_sum + r4_odd) := by
      have hm := hM3_any R3 Subset.rfl
      have hW_eq : ∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card = R3_mid.card := by
        rw [hw2_eq]; dsimp only [R3_mid]; rw [card_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases h : G.Adj w2 (segMid C j)
        · rw [if_pos h, show G.neighborFinset (segMid C j) ∩ {w2} = {w2} by
            ext z; simp [G.mem_neighborFinset, h.symm]]; simp
        · rw [if_neg h, show G.neighborFinset (segMid C j) ∩ {w2} = ∅ by
            ext z; simp [G.mem_neighborFinset]; rintro ha rfl; exact h ha.symm]; simp
      change 2 * R3.card * K ≤ 2 * eXS_mid + 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
        2 * (∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card) + 4 * R3.card * R3.card + R3.card * (r4_sum + r4_odd) at hm
      rw [hW_eq] at hm; linarith only [hm, hmid_le_R3L]
    have hM3_nm : 2 * (R3.card - R3_mid.card) * K ≤
        2 * eXS_mid + 2 * (∑ j ∈ R3 \ R3_mid, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
        4 * (R3.card - R3_mid.card) * R3.card + (R3.card - R3_mid.card) * (r4_sum + r4_odd) := by
      have hm := hM3_any (R3 \ R3_mid) sdiff_subset
      have hcard_s : (R3 \ R3_mid).card = R3.card - R3_mid.card := card_sdiff_of_subset (filter_subset _ _)
      have hX_le : ∑ j ∈ R3 \ R3_mid, (G.neighborFinset (segMid C j) ∩ X).card ≤ eXS_mid :=
        sum_le_sum_of_subset sdiff_subset
      have hW0 : ∑ j ∈ R3 \ R3_mid, (G.neighborFinset (segMid C j) ∩ W').card = 0 := by
        rw [hw2_eq]
        refine sum_eq_zero fun j hj => ?_
        have hnot : ¬ G.Adj w2 (segMid C j) := fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨(mem_sdiff.mp hj).1, h⟩)
        rw [show G.neighborFinset (segMid C j) ∩ {w2} = ∅ by
          ext z; simp [G.mem_neighborFinset]; rintro ha rfl; exact hnot ha.symm]; simp
      change 2 * (R3 \ R3_mid).card * K ≤ 2 * (∑ j ∈ R3 \ R3_mid, (G.neighborFinset (segMid C j) ∩ X).card) +
        2 * (∑ j ∈ R3 \ R3_mid, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
        2 * (∑ j ∈ R3 \ R3_mid, (G.neighborFinset (segMid C j) ∩ W').card) +
        4 * (R3 \ R3_mid).card * R3.card + (R3 \ R3_mid).card * (r4_sum + r4_odd) at hm
      rw [hcard_s, hW0] at hm; linarith only [hm, hX_le]
    have hr_sub_eq : IX_S.card - R2.card = R3.card + R4.card := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
    exact hkill_t2 X.card Y.card IX_S.card S.card R2.card R3.card R4.card r4_sum r4_odd
      eXS eXW eWS al (X.card - (G.neighborFinset w2 ∩ X).card) _ R3_mid.card _ _ eXS2 eXS_mid
      (eXS_R3_ends + eXS_R4_ends) R3L S_R2 _
      hK_le_X hr2 hIX_sum hr2_gt_2d hr_split hs_split hr4_zero hr4_lb hr4_odd_le hal_eq heven
      (by linarith only [hn, hW2]) hslack_t2 hr34_ub heX_ub hDS_ends (by linarith only [heXS_split])
      (hr_sub_eq.symm ▸ hnonR2_ds) (hr_sub_eq.symm ▸ hnonR2_lb) (by simpa [hW2] using heW_lb) (by rwa [heXW_eq])
      heWS_mid hr3_mid_le hr3_mid_hit hr3_hit_le hr3_hit_u hr3_hit_u1 hr2_w2_le hr2_w2_u
      hmBstar_u hBstar_ub hw2_indiv1 hw2_indiv0 hw2_r3_1 hw2_r3_0 hS_R2_w2 hS_R2_bs
      hMantel heXS2_bal hM3_all hM3_nm hends_deg
  have ht3 : 3 ≤ W.card := Nat.lt_of_le_of_ne hW_ge2 (Ne.symm hW2)
  have heWS_cap : 2 * eWS ≤ (W.card - 1) * (4 + 2 * R3.card + r4_sum - 2 * R4.card + r4_odd) := by
    rw [← hW'_card]
    have h2R4 : 2 * R4.card ≤ r4_sum := by linarith only [hr4_lb, Nat.zero_le r4_odd, Nat.zero_le R4.card]
    calc 2 * eWS = ∑ u ∈ W', 2 * (G.neighborFinset u ∩ S).card := by dsimp only [eWS]; rw [mul_sum]
      _ ≤ ∑ _u ∈ W', (4 + 2 * R3.card + r4_sum - 2 * R4.card + r4_odd) := sum_le_sum fun u hu => by
          have hu_notC : u ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hu).2).2 (List.mem_toFinset.mpr h)
          have hu_ne : u ≠ w := (mem_erase.mp hu).1
          obtain ⟨_, h2, _, hcap, _, _, _, _⟩ :=
            eWS_sharp_per_w' htri C hC w u hu_notC hu_ne X Y hXsub hYsub hdisjXY hX2 hYiff hW1b hW2'
          have hm : (R3.filter (fun j => G.Adj u (segMid C j))).card ≤ R3.card := card_le_card (filter_subset _ _)
          change _ + _ + _ ≤ 2 at h2
          change 2 * (G.neighborFinset u ∩ S).card ≤
            2 * (_ + _ + _) + 2 * (R3.filter (fun j => G.Adj u (segMid C j))).card + r4_sum - 2 * R4.card + r4_odd at hcap
          clear * - h2 hcap hm h2R4; omega
      _ = W'.card * (4 + 2 * R3.card + r4_sum - 2 * R4.card + r4_odd) := by rw [sum_const, smul_eq_mul]
  obtain ⟨ig, hig_mem, hig_pig⟩ := pigeonhole_finset_min goodR2 hgood_ne
    (fun i => (G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card)
  let minDwG := (G.neighborFinset (segL C ig) ∩ W').card + (G.neighborFinset (segR C X ig) ∩ W').card
  have higR2 : ig ∈ R2 := (mem_filter.mp hig_mem).1
  have hminDwG_le : minDwG ≤ W.card - 1 := by
    have h1 := (hbal_every_R2 ig higR2).2.2.1; rw [hW'_card] at h1; exact h1
  have hminDwG_mul : (R2.card - 2 * (X.card - K)) * minDwG ≤ eWS2 := by
    have h1 : (R2.card - 2 * (X.card - K)) * minDwG ≤ goodR2.card * minDwG := Nat.mul_le_mul_right _ hgoodR2_lb
    have h2 : ∑ i ∈ goodR2, ((G.neighborFinset (segL C i) ∩ W').card + (G.neighborFinset (segR C X i) ∩ W').card) ≤ eWS2 :=
      sum_le_sum_of_subset (filter_subset _ _)
    exact h1.trans (hig_pig.trans h2)
  have hminDwG_bal : al + 2 * (W.card - 1 - minDwG) ≤ 2 * c - 2 * (X.card - K) := by
    have h1 := (hbal_every_R2 ig higR2).1; rw [hW'_card] at h1; dsimp only [minDwG]
    refine Nat.le_sub_of_add_le ?_; rw [add_comm al]
    exact (Nat.add_le_add_right ((Nat.add_le_add_right (Nat.le_add_left _ _) al).trans (Nat.le_add_right _ _)) _).trans h1
  have hminDwG_r3 : 2 * (IX_S.card - R2.card) + al + 4 * (W.card - 1 - minDwG) ≤ 2 * (2 * c - 2 * (X.card - K)) := by
    obtain ⟨hbal_g, _, _, hdisj_g, hseg_g⟩ := hbal_every_R2 ig higR2
    have h3 := size2_good_seg3_count htri C hC hCmax w hw X hXsub hX2 hW2a hW2b ig
      (mem_filter.mp (mem_filter.mp (mem_filter.mp higR2).1).1).2 (mem_filter.mp higR2).2
      (mem_filter.mp hig_mem).2.1 (mem_filter.mp hig_mem).2.2 hseg_g hdisj_g
    change 2 * R3.card ≤ 4 * (X.card - ((G.neighborFinset (segL C ig) ∩ X).card + (G.neighborFinset (segR C X ig) ∩ X).card)) +
      ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
        2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card + (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) at h3
    have hR3_sub : R3 ⊆ IX_S.erase ig := fun j hj => mem_erase.mpr
      ⟨fun e => by subst e; have a := (mem_filter.mp higR2).2; have b := (mem_filter.mp hj).2; linarith only [a, b], (mem_filter.mp hj).1⟩
    have hloss_le : ∑ j ∈ R3, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) ≤
        ∑ j ∈ IX_S.erase ig, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C ig) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X ig) ∩ openArc C X j).card)) := sum_le_sum_of_subset hR3_sub
    clear * - hbal_g h3 hloss_le h2R4_le_al hr_split hW'_card
    omega
  have hM3_all : 2 * R3.card * K ≤ 2 * eXS_mid + R3L + 2 * R3.card * (W.card - 1) + 4 * R3.card * R3.card + R3.card * (r4_sum + r4_odd) := by
    have hm := hM3_any R3 Subset.rfl
    have hW_le : ∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card ≤ R3.card * (W.card - 1) := by
      calc ∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card
          ≤ ∑ _j ∈ R3, W'.card := sum_le_sum fun j _ => card_le_card inter_subset_right
        _ = R3.card * (W.card - 1) := by rw [sum_const, smul_eq_mul, hW'_card]
    change 2 * R3.card * K ≤ 2 * eXS_mid + 2 * (∑ j ∈ R3, ∑ i ∈ R2, (G.neighborFinset (segMid C j) ∩ openArc C X i).card) +
      2 * (∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card) + 4 * R3.card * R3.card + R3.card * (r4_sum + r4_odd) at hm
    have hW_le2 : 2 * (∑ j ∈ R3, (G.neighborFinset (segMid C j) ∩ W').card) ≤ 2 * R3.card * (W.card - 1) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hW_le
    linarith only [hm, hmid_le_R3L, hW_le2]
  by_cases ht3_d0 : W.card = 3 ∧ X.card = K
  · obtain ⟨hW3_eq, hX_eq_K⟩ := ht3_d0
    have hW'2 : W'.card = 2 := by rw [hW'_card, hW3_eq]
    obtain ⟨w1, w2, hw12_ne, hW'_eq⟩ := card_eq_two.mp hW'2
    have hw1_mem : w1 ∈ W' := hW'_eq.symm ▸ mem_insert_self w1 {w2}
    have hw2_mem : w2 ∈ W' := hW'_eq.symm ▸ mem_insert_of_mem (mem_singleton_self w2)
    have hw1_notC : w1 ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw1_mem).2).2 (List.mem_toFinset.mpr h)
    have hw2_notC : w2 ∉ C := fun h => (mem_sdiff.mp (mem_erase.mp hw2_mem).2).2 (List.mem_toFinset.mpr h)
    have hw1_ne : w1 ≠ w := (mem_erase.mp hw1_mem).1
    have hw2_ne : w2 ≠ w := (mem_erase.mp hw2_mem).1
    have hbal_t3 : ∀ i ∈ R2,
        2 * (X.card - ((G.neighborFinset (segL C i) ∩ X).card + (G.neighborFinset (segR C X i) ∩ X).card)) +
        2 * (2 - ((G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card)) +
        al +
        (∑ j ∈ IX_S.erase i, ((segLen C X j + segLen C X j % 2) -
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card +
               (G.neighborFinset (segR C X i) ∩ openArc C X j).card))) ≤ 2 * c ∧
        (G.neighborFinset (segL C i) ∩ {w1, w2}).card + (G.neighborFinset (segR C X i) ∩ {w1, w2}).card ≤ 2 ∧
        Disjoint (G.neighborFinset (segL C i)) (G.neighborFinset (segR C X i)) ∧
        (∀ j ∈ IX_S.erase i,
          2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) ≤
            segLen C X j + segLen C X j % 2 ∧
          (2 * ((G.neighborFinset (segL C i) ∩ openArc C X j).card + (G.neighborFinset (segR C X i) ∩ openArc C X j).card) =
              segLen C X j + segLen C X j % 2 → segLen C X j = 3 →
            (G.Adj (segL C i) (segL C j) ∨ G.Adj (segR C X i) (segL C j)) ∧
            (G.Adj (segL C i) (segR C X j) ∨ G.Adj (segR C X i) (segR C X j)))) := by
      intro i hi; obtain ⟨hb, _, hWub, hd, hseg⟩ := hbal_every_R2 i hi
      rw [hW'2, hW'_eq] at hb hWub; exact ⟨(Nat.le_add_right _ _).trans hb, hWub, hd, hseg⟩
    have heXW_eq : eXW = (G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card := by
      dsimp only [eXW]; rw [hW'_eq, sum_pair hw12_ne]
    have heWS_eq : eWS = (G.neighborFinset w1 ∩ S).card + (G.neighborFinset w2 ∩ S).card := by
      dsimp only [eWS]; rw [hW'_eq, sum_pair hw12_ne]
    have heWS2_eq : eWS2 = ∑ i ∈ R2, ((G.neighborFinset (segL C i) ∩ {w1, w2}).card +
        (G.neighborFinset (segR C X i) ∩ {w1, w2}).card) := by
      dsimp only [eWS2]; rw [hW'_eq]
    have hsloss : 2 * S_R2 + R2.card * (2 * R3.card + 2 * al + 8) ≤ 4 * c * R2.card + 4 * eWS2 := by
      rw [heWS2_eq]
      exact t3_d0_hsloss htri C hC hCmax w w1 w2 hw X Y hXsub hNsub hX_eq_K hX2 hW2a hW2b c hbal_t3
    have heXS2_bal_t3 : 2 * R2.card * K + 4 * R2.card + R2.card * al + S_R2 + R3L ≤
        2 * eXS2 + 2 * eWS2 + 2 * c * R2.card := by
      rw [hX_eq_K, hW'2, Nat.sub_self, mul_zero, Nat.sub_zero] at hR2_sum_bal
      linarith only [hR2_sum_bal]
    have h0 : X.card - K = 0 := by rw [hX_eq_K, Nat.sub_self]
    have hmd_ex : ∃ md : ℕ, md ≤ 2 ∧ R2.card * md ≤ eWS2 ∧ al + 2 * (2 - md) ≤ 2 * c ∧
        2 * (R3.card + R4.card) + al + 4 * (2 - md) ≤ 4 * c := by
      refine ⟨minDwG, by rw [hW3_eq] at hminDwG_le; exact hminDwG_le, ?_, ?_, ?_⟩
      · simpa [h0] using hminDwG_mul
      · rw [hW3_eq, h0] at hminDwG_bal; simpa using hminDwG_bal
      · rw [hW3_eq, h0] at hminDwG_r3
        have hr_sub : IX_S.card - R2.card = R3.card + R4.card := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
        rw [hr_sub, mul_zero, Nat.sub_zero] at hminDwG_r3
        change 2 * (R3.card + R4.card) + al + 4 * (2 - minDwG) ≤ 2 * (2 * c) at hminDwG_r3
        linarith only [hminDwG_r3]
    have hC5 : 5 ≤ C.length := by linarith only [hCW_card, hcard, hW3_eq, hK5, Nat.zero_le c]
    by_cases hc3_ge9 : c = 3 ∧ 9 ≤ K
    · obtain ⟨rfl, hK9⟩ := hc3_ge9
      obtain ⟨md, hmd2, _, hmd_bal, hmd_r3⟩ := hmd_ex
      exact t3_d0_ge9_nat_kill K Y.card IX_S.card S.card R2.card R3.card R4.card r4_sum r4_odd al
        eXS eXW eWS eWS2 eXS2 eXS_mid (eXS_R3_ends + eXS_R4_ends) R3L S_R2 md
        hK5 hK9 hr2_pos (by linarith only [hX_eq_K, hIX_sum]) hr_split hs_split hr4_zero hr4_lb hr4_odd_le hal_eq heven
        (by linarith only [hX_eq_K, hn, hW3_eq])
        (by
          have h1 : (G.neighborFinset w1 ∩ X).card ≤ X.card := card_le_card inter_subset_right
          have h2 : (G.neighborFinset w2 ∩ X).card ≤ X.card := card_le_card inter_subset_right
          linarith only [h1, h2, hX_eq_K, heXW_eq])
        (by rw [h0, add_zero] at heX_ub; exact heX_ub)
        (by rw [h0, mul_zero, add_zero] at hDS; exact hDS)
        (by linarith only [heXS_split])
        (by rw [h0, mul_zero, add_zero] at hnonR2_ds; exact hnonR2_ds)
        (by rw [hW3_eq] at heW_lb; exact heW_lb)
        (by rw [hW3_eq] at heWS_cap; exact heWS_cap)
        (by rw [hW3_eq] at heWS2_ub; exact heWS2_ub)
        hmd2 hmd_bal hmd_r3 hsloss heXS2_bal_t3
        (by rw [hW3_eq] at hM3_all; linarith only [hM3_all])
    · have hIX_eq : IX_S.card = X.card - Y.card := (Nat.sub_eq_of_eq_add hIX_sum.symm).symm
      have hC3 : C.length + 3 = Fintype.card V := by linarith only [hCW_card, hW3_eq]
      have h1 : (∑ u ∈ C.toFinset \ (X ∪ Y), (G.neighborFinset u ∩ X).card) +
          ((G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card) ≤
          (X.card - Y.card) * vertexConnectivity G := by
        rw [h0, add_zero] at heX_ub; rw [← heXW_eq, ← hIX_eq]; exact heX_ub
      have h2 : 2 * (Y.card + 1) * (X.card - Y.card) ≤ ∑ u ∈ C.toFinset \ (X ∪ Y), (G.neighborFinset u ∩ X).card := by
        rw [h0, mul_zero, add_zero] at hDS; rw [← hIX_eq]; exact hDS
      have h3 : 2 * vertexConnectivity G ≤
          ((G.neighborFinset w1 ∩ X).card + (G.neighborFinset w2 ∩ X).card) +
          ((G.neighborFinset w1 ∩ (C.toFinset \ (X ∪ Y))).card + (G.neighborFinset w2 ∩ (C.toFinset \ (X ∪ Y))).card) := by
        rw [hW3_eq] at heW_lb; rw [← heXW_eq, ← heWS_eq]; exact heW_lb
      have h4 : 2 ≤ X.card - Y.card := by rw [← hIX_eq]; exact hr2
      have h5 : X.card + Y.card + (C.toFinset \ (X ∪ Y)).card + 3 = 3 * vertexConnectivity G + c := by
        rw [hW3_eq] at hn; exact hn
      exact hkill_t3_d0 hc3_ge9 hnoHam w w1 w2 hw hw1_notC hw2_notC hw1_ne hw2_ne hw12_ne
        hC3 hC5 X Y hXsub hYsub hdisjXY hwX hwY hNsub hX_eq_K hX2 hYiff hW1b hW2a hW2b hW2' hW3 hW'_eq
        h1 h2 h3 h4 h5
  · have ht_case : (W.card = 3 ∧ 1 ≤ X.card - K) ∨ 4 ≤ W.card := by
      by_cases h3 : W.card = 3
      · exact Or.inl ⟨h3, Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hK_le_X (fun e => ht3_d0 ⟨h3, e.symm⟩))⟩
      · exact Or.inr (Nat.lt_of_le_of_ne ht3 (Ne.symm h3))
    have hr_sub_eq : IX_S.card - R2.card = R3.card + R4.card := Nat.sub_eq_of_eq_add (by linarith only [hr_split])
    have heXS2_bal_t3 : 2 * R2.card * X.card + 2 * R2.card * (W.card - 1) + R2.card * al + R3L ≤
        2 * eXS2 + 2 * eWS2 + R2.card * (2 * c - 2 * (X.card - K)) := by
      rw [hW'_card] at hR2_sum_bal
      exact le_trans (Nat.add_le_add_right (Nat.le_add_right _ S_R2) R3L) hR2_sum_bal
    exact hkill_t3dpos_t4plus X.card Y.card IX_S.card S.card W.card R2.card R3.card R4.card r4_sum r4_odd
      eXS eXW eWS al eWS2 minDwG eXS2 eXS_mid (eXS_R3_ends + eXS_R4_ends) R3L
      hK_le_X hd_le_c hr2 hIX_sum ht_case hr2_gt_2d hr_split hs_split hr4_zero hr4_lb hr4_odd_le hal_eq
      hn heX_ub hDS (by linarith only [heXS_split]) (hr_sub_eq.symm ▸ hnonR2_ds) (hr_sub_eq.symm ▸ hnonR2_lb) heW_lb heWS_cap heWS2_ub
      hminDwG_le hminDwG_mul hminDwG_bal hminDwG_r3 hMantel heXS2_bal_t3 hM3_all
theorem hamiltonian_path_of_card_eq_three_mul_add_three_of_dom_ge_9 [DecidableRel G.Adj]
    (hG : G.Connected) (hK9 : 9 ≤ vertexConnectivity G)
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
      D.length ≤ C.length) :
    ∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian := by
  by_cases hK26 : 26 ≤ vertexConnectivity G
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.hamiltonian_path_of_card_eq_three_mul_add_three_of_dom_large
      hG hK26 ht htough htri hcard C hC hCge hCmax
  · have hK25 : vertexConnectivity G ≤ 25 := by omega
    have hK5 : 5 ≤ vertexConnectivity G := by omega
    exact dom_sparse_3k_plus_c_of_killers hG hK5 ht htough htri 3 (Or.inl ⟨rfl, hK5, hK25⟩)
      hcard C hC hCge hCmax
      (fun k q r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al u r2_w2 r3_mid r3_hit mBstar
          eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm =>
        p1_t2_kill_c3 (vertexConnectivity G) k q r s r2 r3 r4 r4_sum r4_odd eXS eXW eWS al
          u r2_w2 r3_mid r3_hit mBstar eXS2 eXS_mid eXS_ends R3L S_R2 E_mnm hK5 hK25)
      (fun k q r s t r2 r3 r4 r4_sum r4_odd eXS eXW eWS al eWS2 minDwG eXS2 eXS_mid eXS_nonR2_ends R3L =>
        p1_t3dpos_t4plus_kill_c3 (vertexConnectivity G) k q r s t r2 r3 r4 r4_sum r4_odd
          eXS eXW eWS al eWS2 minDwG eXS2 eXS_mid eXS_nonR2_ends R3L hK5 hK25)
      (fun hnot => (hnot ⟨rfl, hK9⟩).elim)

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
    Fintype.card V = 3 * vertexConnectivity G + 3 →
    vertexConnectivity G ≤ 8 →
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
    vertexConnectivity G ≤ 40 →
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
    OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  classical
  intro hc3 hc4 V _ _ G hG hGc hk5 halpha ht htough hbi htri hdiam hds hcase hc5 hCex
  obtain ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩ := hCex
  have hCmax' : ∀ D : List V,
      (3 ≤ D.length ∧ D.Nodup ∧ D.IsChain G.Adj ∧ ∃ h : D ≠ [], G.Adj (D.getLast h) (D.head h)) →
      D.length ≤ C.length := fun D hD => hCmax D hD.1 hD.2.1 hD.2.2.1 hD.2.2.2
  rcases hcase with ⟨h3k3, _⟩ | ⟨h3k4, hk40⟩
  · by_cases hk9 : 9 ≤ vertexConnectivity G
    · exact hamiltonian_path_of_card_eq_three_mul_add_three_of_dom_ge_9 hG hk9 ht htough htri h3k3
        C ⟨hC1, hC2, hC3, hC4⟩ hCge hCmax'
    · exact hc3 G hG hGc hk5 halpha ht htough hbi htri hdiam hds h3k3 (by omega) hc5
        ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩
  · exact hc4 G hG hGc hk5 halpha ht htough hbi htri hdiam hds h3k4 hk40 hc5
      ⟨C, hC1, hC2, hC3, hC4, hCge, hCmax, hdom⟩

end OMA.R_WrittenOnTheWallII_GraphConjecture199_conjecture199_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
