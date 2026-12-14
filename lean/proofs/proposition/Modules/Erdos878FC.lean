-- Adapted from Kenta Kitamura at d4a8eecf0606b3eee7342c2040a31c8c30eb5d76.
-- Apache License, Version 2.0. See the repository LICENSE.
/-
Copyright (c) 2026 Kenta Kitamura. All rights reserved.
Released under the Apache License, Version 2.0. See the repository LICENSE.
Retained declarations needed for the maximal-order proof from the pinned source.
-/
import Mathlib
import Erdos878.OmegaBound

open Classical Filter Asymptotics
open scoped Topology Real

namespace Erdos878

noncomputable def f (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, p ^ Nat.log p n

noncomputable def omega (n : ℕ) : ℕ := n.primeFactors.card

noncomputable def maxUpTo (g : ℕ → ℕ) (x : ℕ) : ℕ :=
  (Finset.range (x + 1)).sup g

noncomputable def maximalOrderScale (x : ℕ) : ℝ :=
  (x : ℝ) * Real.log x / Real.log (Real.log x)

theorem eventually_maximalOrderScale_pos : ∀ᶠ x : ℕ in atTop,
    0 < maximalOrderScale x := by
  have hlog : Tendsto (fun x : ℕ ↦ Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun x : ℕ ↦ Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  filter_upwards [hlog.eventually (eventually_gt_atTop (0 : ℝ)),
    hloglog.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_gt_atTop (0 : ℕ)] with x hlogx hloglogx hx
  unfold maximalOrderScale
  exact div_pos (mul_pos (by exact_mod_cast hx) hlogx) hloglogx

theorem f_le_mul_omega (n : ℕ) (hn : n ≠ 0) : f n ≤ n * omega n := by
  unfold f omega
  calc
    ∑ p ∈ n.primeFactors, p ^ Nat.log p n ≤ ∑ _p ∈ n.primeFactors, n := by
      gcongr with p hp
      exact Nat.pow_log_le_self p hn
    _ = n * n.primeFactors.card := by simp [Nat.mul_comm]

theorem maxUpTo_f_le_mul_maxUpTo_omega (x : ℕ) :
    maxUpTo f x ≤ x * maxUpTo omega x := by
  unfold maxUpTo
  apply Finset.sup_le
  intro n hn
  have hnx : n ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  by_cases hn0 : n = 0
  · simp [hn0, f]
  · exact (f_le_mul_omega n hn0).trans
      (Nat.mul_le_mul hnx (Finset.le_sup (f := omega) hn))

theorem eventually_maxUpTo_f_le_one_add_mul_scale (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (maxUpTo f x : ℝ) ≤ (1 + ε) * maximalOrderScale x := by
  filter_upwards [eventually_max_card_primeFactors_le_log_div_loglog ε hε] with x homega
  have hfinite := maxUpTo_f_le_mul_maxUpTo_omega x
  have homega' :
      (maxUpTo omega x : ℝ) ≤
        (1 + ε) * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ)) := by
    change (((Finset.range (x + 1)).sup fun n ↦ n.primeFactors.card : ℕ) : ℝ) ≤
      (1 + ε) * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))
    exact homega
  calc
    (maxUpTo f x : ℝ) ≤ (x * maxUpTo omega x : ℕ) := by exact_mod_cast hfinite
    _ = (x : ℝ) * (maxUpTo omega x : ℝ) := by norm_cast
    _ ≤ (x : ℝ) *
        ((1 + ε) * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))) := by
      exact mul_le_mul_of_nonneg_left homega' (by positivity)
    _ = (1 + ε) * maximalOrderScale x := by
      unfold maximalOrderScale
      ring

theorem eventually_maxUpTo_f_ratio_le_one_add (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (maxUpTo f x : ℝ) / maximalOrderScale x ≤ 1 + ε := by
  have hlogNat :
      Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_maxUpTo_f_le_one_add_mul_scale ε hε,
    hlogNat.eventually (eventually_gt_atTop (1 : ℝ))] with x hupper hlogx
  have hx : 1 < (x : ℝ) :=
    (Real.log_pos_iff (by positivity)).mp (zero_lt_one.trans hlogx)
  have hscale : 0 < maximalOrderScale x := by
    unfold maximalOrderScale
    exact div_pos (mul_pos (zero_lt_one.trans hx) (zero_lt_one.trans hlogx))
      (Real.log_pos hlogx)
  exact (div_le_iff₀ hscale).mpr (by simpa [mul_comm] using hupper)

theorem tendsto_maximalOrder_of_eventually_one_sub_le
    (hlower : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ x : ℕ in atTop,
        1 - ε ≤ (maxUpTo f x : ℝ) / maximalOrderScale x) :
    Tendsto (fun x : ℕ ↦
      (maxUpTo f x : ℝ) / maximalOrderScale x) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    let ε : ℝ := (1 - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [hlower ε hε] with x hx
    dsimp [ε] at hx
    linarith
  · intro b hb
    let ε : ℝ := (b - 1) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [eventually_maxUpTo_f_ratio_le_one_add ε hε] with x hx
    dsimp [ε] at hx
    linarith

theorem f_le_maxUpTo {n x : ℕ} (hnx : n ≤ x) : f n ≤ maxUpTo f x := by
  exact Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_of_le hnx))

theorem sum_primePower_le_maxUpTo_f_of_prime_family
    {n x : ℕ} (hn : n ≠ 0) (hnx : n ≤ x) {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ n) :
    (∑ p ∈ S, p ^ Nat.log p n) ≤ maxUpTo f x := by
  have hsubset : S ⊆ n.primeFactors := by
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime p hp, hdvd p hp, hn⟩
  have hsum : (∑ p ∈ S, p ^ Nat.log p n) ≤ f n := by
    unfold f
    exact Finset.sum_le_sum_of_subset_of_nonneg hsubset (by simp)
  exact hsum.trans (f_le_maxUpTo hnx)

noncomputable def primeProduct (S : Finset ℕ) : ℕ := ∏ p ∈ S, p

noncomputable def multipleBelow (X : ℕ) (S : Finset ℕ) : ℕ :=
  primeProduct S * (X / primeProduct S)

theorem primeProduct_pos {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime) :
    0 < primeProduct S := by
  unfold primeProduct
  exact Finset.prod_pos fun p hp ↦ (hprime p hp).pos

theorem primeProduct_le_pow_card {S : Finset ℕ} {P : ℕ}
    (hP : ∀ p ∈ S, p ≤ P) : primeProduct S ≤ P ^ S.card := by
  unfold primeProduct
  exact Finset.prod_le_pow_card S id P hP

theorem multipleBelow_le (X : ℕ) (S : Finset ℕ) : multipleBelow X S ≤ X := by
  unfold multipleBelow
  simpa [Nat.mul_comm] using Nat.div_mul_le_self X (primeProduct S)

theorem multipleBelow_add_primeProduct_gt (X : ℕ) {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime) :
    X < multipleBelow X S + primeProduct S := by
  have hprodPos : 0 < primeProduct S := primeProduct_pos hprime
  have hmod : X % primeProduct S < primeProduct S := Nat.mod_lt X hprodPos
  have hdecomp := Nat.mod_add_div X (primeProduct S)
  unfold multipleBelow
  omega

theorem sum_primePower_le_maxUpTo_f_of_selected_primes
    {X : ℕ} (S : Finset ℕ) (hprime : ∀ p ∈ S, p.Prime)
    (hprod : primeProduct S ≤ X) :
    (∑ p ∈ S, p ^ Nat.log p (multipleBelow X S)) ≤ maxUpTo f X := by
  have hprodPos : 0 < primeProduct S := primeProduct_pos hprime
  have hquotPos : 0 < X / primeProduct S := Nat.div_pos hprod hprodPos
  have hn : multipleBelow X S ≠ 0 := by
    unfold multipleBelow
    exact Nat.mul_ne_zero hprodPos.ne' hquotPos.ne'
  have hdvd : ∀ p ∈ S, p ∣ multipleBelow X S := by
    intro p hp
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem id hp) _
  exact sum_primePower_le_maxUpTo_f_of_prime_family hn
    (multipleBelow_le X S) hprime hdvd

def erdos_878.parts.ii : Prop :=
    Tendsto (fun x : ℕ ↦
      (maxUpTo f x : ℝ) / ((x : ℝ) * Real.log x / Real.log (Real.log x)))
      atTop (𝓝 1)

theorem second_question_iff :
    erdos_878.parts.ii ↔
      Tendsto (fun x : ℕ ↦
        (maxUpTo f x : ℝ) / maximalOrderScale x) atTop (𝓝 1) := by
  simp [erdos_878.parts.ii, maximalOrderScale]

end Erdos878
