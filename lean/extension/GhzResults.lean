import GhzInformation
import GhzDistance
import GhzRigidity
import GhzCubes

/-! Theorem 4 in bits and the numerical scale in Section 6. -/
set_option autoImplicit false
noncomputable section
open Real
namespace AffineGHZ
variable {n : ℕ} {t : ℝ} {X : Pair n → ℝ}

theorem theorem_four (ht : Rate n t) (hl : Liao n) (hx : Prob X) :
    t * (ent X / log 2 - 3*n/2) ≤
      information X / log 2 + coefficient t * (growth X / log 2) ∧
    (∀ s : Strat n, (∀ x, 0 < X x → actual s x.1 x.2 = 0) →
      slope t * max (ent X / log 2 - 3*n/2) 0 ≤ growth X / log 2) := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  constructor
  · have h := information_growth ht hl hx
    unfold level at h
    field_simp
    linarith only [h]
  intro s hs
  have he : ent X / log 2 - 3*n/2 = (ent X - level n) / log 2 := by
    rw [sub_div, level, mul_div_cancel_right₀ _ h₂.ne']
  rw [he, show max ((ent X - level n) / log 2) 0 = max (ent X - level n) 0 / log 2 by
    rcases le_total 0 (ent X - level n) with h|h
    · rw [max_eq_left (div_nonneg h h₂.le), max_eq_left h]
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg h h₂.le), max_eq_right h, zero_div],
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (winning_growth ht hl hx s hs) h₂.le

def exampleT : ℝ := 2 * (99564 / 551569)

theorem numerical_scale :
    slope exampleT = 24891/352441 ∧ saving exampleT = 24891/729773 ∧
    7 < 100 * slope exampleT ∧ (2:ℝ) ^ (-saving exampleT * 100) < 1/10 := by
  refine ⟨by norm_num [exampleT,slope,coefficient],
    by norm_num [exampleT,saving,slope,coefficient],
    by norm_num [exampleT,slope,coefficient], ?_⟩
  have h₁ := Real.log_lt_log (by norm_num : (0:ℝ) < 10^3)
    (by norm_num : (10:ℝ)^3 < 2^10)
  rw [log_pow, log_pow] at h₁
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  rw [← Real.log_lt_log_iff (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)
    (by norm_num : (0:ℝ) < 1/10), Real.log_rpow (by norm_num : (0:ℝ) < 2),
    one_div, log_inv]
  norm_num [saving,slope,coefficient,exampleT] at h₁ ⊢
  linarith only [h₁,h₂]

end AffineGHZ

#print axioms AffineGHZ.theorem_four
#print axioms AffineGHZ.numerical_scale
#print axioms AffineGHZ.additive_energy
#print axioms AffineGHZ.weighted_energy
#print axioms AffineGHZ.lifted_cubes
#print axioms AffineGHZ.distance_from_flat
#print axioms AffineGHZ.cubic_wins_iff
#print axioms AffineGHZ.max_cubic_wins
