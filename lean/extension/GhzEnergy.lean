import GhzWeights

/-! Sharp threshold and the exponents of Section 5 and Section 6. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace AffineGHZ
variable {n : ℕ} {t p : ℝ} {f : Pair n → ℝ}

def saving (t : ℝ) := slope t / (2+slope t)
def powerIndex (t : ℝ) := 4 / (3-saving t)

theorem index_eq (ht : Rate n t) : powerIndex t = 2*(2+slope t)/(3+slope t) := by
  have ha : 0 < slope t := div_pos ht.pos (coefficient_pos ht)
  have h : 0 < 3-saving t := by
    unfold saving
    rw [sub_pos, div_lt_iff₀ (by linarith : 0 < 2 + slope t)]
    linarith
  unfold powerIndex
  rw [div_eq_iff h.ne']
  unfold saving
  field_simp
  ring

theorem index_pos (ht : Rate n t) : 0 < powerIndex t := by
  have ha : 0 < slope t := div_pos ht.pos (coefficient_pos ht)
  rw [index_eq ht]
  positivity

theorem energy_algebra (a B H U L G Z : ℝ) (ha : 0 < a)
    (h₁ : (1+a)*B - a*L ≤ H)
    (h₂ : H + (2*(2+a)/(3+a)*U - (2*(2+a)/(3+a)-1)*B) ≤ 2*G)
    (h₃ : H = Z - 2*U) :
    Z ≤ (3-a/(2+a))*G + a/(2+a)*L := by
  have h₄ : (3+a)*H + (2*(2+a)*U - (1+a)*B) ≤ (3+a)*(2*G) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₂
      (by linarith : 0 ≤ 3+a))
    field_simp
    ring
  rw [h₃] at h₁ h₄
  field_simp
  linarith only [h₁,h₄]

theorem log_energy (ht : Rate n t) (hl : Liao n)
    (hf : ∀ x, 0 ≤ f x) {u : Pair n} (hu : 0 < f u)
    {w : Strat n → ℝ} (hw : Prob w) (hp : 0 < p)
    (hs : ∀ x, 0 < f x → p ≤ success w x) :
    log (energy f) ≤ (3-saving t) * log (∑ x, f x ^ powerIndex t) +
      saving t * threshold n t p := by
  have hg := fibre_growth ht hl hf hu hw hp hs
  have hj := joint_partition hf hu (powerIndex t)
  rw [index_eq ht] at hj ⊢
  exact energy_algebra _ _ _ _ _ _ _ (div_pos ht.pos (coefficient_pos ht))
    hg hj (entropy_sumLaw hf (energy_pos hf hu))

/-- Section 6. The fourth power of the counting norm is written as a power
of the sum. Includes the identically zero weight. -/
theorem weighted_energy (ht : Rate n t) (hl : Liao n)
    (hf : ∀ x, 0 ≤ f x) {w : Strat n → ℝ} (hw : Prob w) (hp : 0 < p)
    (hs : ∀ x, 0 < f x → p ≤ success w x) :
    energy f ≤ exp (saving t * threshold n t p) *
      (∑ x, f x ^ powerIndex t) ^ (3-saving t) := by
  by_cases hex : ∃ u, 0 < f u
  · obtain ⟨u,hu⟩ := hex
    have hg : 0 < ∑ x, f x ^ powerIndex t :=
      (Real.rpow_pos_of_pos hu _).trans_le
        (single_le_sum (fun x _ => Real.rpow_nonneg (hf x) _) (mem_univ u))
    rw [Real.rpow_def_of_pos hg, ← exp_add, ← log_le_iff_le_exp (energy_pos hf hu)]
    linarith only [log_energy ht hl hf hu hw hp hs]
  · push Not at hex
    have hz : energy f = 0 := by
      have h (x : Pair n) : f x = 0 := le_antisymm (hex x) (hf x)
      simp [energy, reps, pairMass, h]
    rw [hz]
    exact mul_nonneg (exp_pos _).le
      (Real.rpow_nonneg (sum_nonneg fun x _ => Real.rpow_nonneg (hf x) _) _)

theorem energy_triples (f : Pair n → ℝ) :
    energy f = ∑ x, ∑ y, ∑ z, f x * f y * (f z * f (x+y+z)) := by
  unfold energy
  simp only [sq, reps, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  refine Fintype.sum_equiv (Equiv.addRight x) _ _ fun s => ?_
  apply sum_congr rfl
  intro z _
  rw [mul_comm (pairMass f s z)]
  change pairMass f s x * pairMass f s z = f x * f (s+x) * (f z * f (x+(s+x)+z))
  rw [show x+(s+x)+z = z+s by rw [add_left_comm, twice, add_zero, add_comm]]
  unfold pairMass
  rw [add_comm x s]

def indicator (P : Finset (Pair n)) (x : Pair n) : ℝ := if x ∈ P then 1 else 0

theorem indicator_nonneg (P : Finset (Pair n)) (x : Pair n) : 0 ≤ indicator P x := by
  unfold indicator
  split <;> norm_num

theorem indicator_sum (P : Finset (Pair n)) : ∑ x, indicator P x = (P.card : ℝ) := by
  simp [indicator]

theorem indicator_power (P : Finset (Pair n)) (ht : Rate n t) :
    ∑ x, indicator P x ^ powerIndex t = (P.card : ℝ) := by
  rw [← indicator_sum]
  apply sum_congr rfl
  intro x _
  unfold indicator
  split
  · exact Real.one_rpow _
  · exact Real.zero_rpow (index_pos ht).ne'

theorem cubic (P : Finset (Pair n)) : energy (indicator P) ≤ (P.card : ℝ)^3 := by
  have h (s : Pair n) : reps (indicator P) s ≤ (P.card : ℝ) := by
    rw [← indicator_sum]
    refine sum_le_sum fun x _ => mul_le_of_le_one_right (indicator_nonneg P x) ?_
    unfold indicator
    split <;> norm_num
  calc
    _ ≤ ∑ s, reps (indicator P) s * (P.card : ℝ) := by
      apply sum_le_sum
      intro s _
      rw [sq]
      exact mul_le_mul_of_nonneg_left (h s) (reps_nonneg (indicator_nonneg P) s)
    _ = _ := by rw [← sum_mul, reps_sum, indicator_sum]; ring

end AffineGHZ
