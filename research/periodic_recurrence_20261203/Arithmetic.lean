import Mathlib

/-! Necessary conditions used by the recurrence sieve. The spectral and
enumerative premises are explicit. No enumerator output is assumed here. -/
namespace LC004.PeriodicArithmetic

/-- The rational relaxation 13/5 < λ < 3 already suffices. The other
root is at least -λ. No numerical approximation to a root is used. -/
theorem quadratic_list (s t : ℤ) (x y : ℝ)
    (lo : 13/5 < x) (hi : x < 3) (hneg : -x ≤ y) (hpos : y ≤ x)
    (hs : (s : ℝ) = x + y) (ht : (t : ℝ) = x * y) :
    (s = 0 ∧ t = -8) ∨ (s = 0 ∧ t = -7) ∨ (s = 1 ∧ t = -5) ∨
    (s = 2 ∧ t = -2) ∨ (s = 3 ∧ t = 1) := by
  have s0 : (0 : ℝ) ≤ s := by linarith
  have s6 : (s : ℝ) < 6 := by linarith
  have h0 : 0 ≤ s := by exact_mod_cast s0
  have h6 : s < 6 := by exact_mod_cast s6
  have s5 : s ≤ 5 := by omega
  have s5r : (s : ℝ) ≤ 5 := by exact_mod_cast s5
  have hlow : 0 < (9 : ℝ) - 3*s + t := by
    rw [hs, ht]
    nlinarith [mul_pos (show 0 < 3-x by linarith) (show 0 < 3-y by linarith)]
  have hhigh : (169 : ℝ) - 65*s + 25*t < 0 := by
    have hy : y < 13/5 := by linarith
    rw [hs, ht]
    nlinarith [mul_neg_of_pos_of_neg (show 0 < x-13/5 by linarith)
      (show y-13/5 < 0 by linarith)]
  have h1 : 0 < 9 - 3*s + t := by exact_mod_cast hlow
  have h2 : 169 - 65*s + 25*t < 0 := by exact_mod_cast hhigh
  omega

theorem trace_obstruction (c : ℤ) (hl : -54 < c) (hu : c < 54)
    (h : c % 343 = 82) : False := by omega

theorem order_budget (r d k : ℕ) (hr : 19 ≤ r) (hd : 2 ≤ d)
    (hb : 1 + r + d ≤ k) (hk : k ≤ 22) : r = 19 ∧ d = 2 ∧ k = 22 := by omega

theorem order_from_exclusions (r u d k : ℕ)
    (base : u ≤ r) (degree : 2 ≤ d) (budget : 1 + r + d ≤ k)
    (last : r = u → d = 2 → False) : u + 4 ≤ k := by
  by_contra h
  exact last (by omega) (by omega)

#print axioms order_from_exclusions
#print axioms quadratic_list
#print axioms trace_obstruction
#print axioms order_budget
end LC004.PeriodicArithmetic
