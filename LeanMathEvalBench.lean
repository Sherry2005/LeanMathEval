import LeanMathEvalBench.Basic
import mathlib
example : 2 + 2 = 4 := by norm_num
example (a b : ℕ) : a + b = b + a := by
  exact Nat.add_comm a b

example (a b : ℕ) : Nat.gcd a b ∣ a := by
  exact Nat.gcd_dvd_left a b

example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 2 * Real.sqrt (a * b) ≤ a + b := by
  nlinarith [sq_nonneg (Real.sqrt a - Real.sqrt b), Real.sq_sqrt ha, Real.sq_sqrt hb,
    Real.sqrt_nonneg a, Real.sqrt_nonneg b, Real.sqrt_mul ha b]
