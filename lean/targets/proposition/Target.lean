import Mathlib

def wishpool_target_prop : Prop := (
let f : ℕ → ℕ := fun n => Finset.sum n.primeFactors (fun p => p ^ Nat.log p n)
let m : ℕ → ℕ := fun x => (Finset.range (x + 1)).sup f
Filter.Tendsto
  (fun x : ℕ => (m x : ℝ) / ((x : ℝ) * Real.log (x : ℝ) / Real.log (Real.log (x : ℝ))))
  Filter.atTop (nhds (1 : ℝ))
)
