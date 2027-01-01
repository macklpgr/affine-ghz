import GhzBound

/-! Splitting zero-sum quadruples into two pairs with a common sum. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace AffineGHZ
variable {n : ℕ} {f : Pair n → ℝ}

def pairMass (f : Pair n → ℝ) (s x : Pair n) := f x * f (x+s)
def reps (f : Pair n → ℝ) (s : Pair n) := ∑ x, pairMass f s x
def energy (f : Pair n → ℝ) := ∑ s, reps f s ^ 2

theorem reps_sum (f : Pair n → ℝ) : ∑ s, reps f s = (∑ x, f x)^2 := by
  unfold reps pairMass
  rw [sum_comm]
  have h (x : Pair n) : ∑ s, f (x+s) = ∑ s, f s :=
    Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun _ => rfl)
  simp only [← mul_sum, h, ← sum_mul, sq]

theorem reps_nonneg (hf : ∀ x, 0 ≤ f x) (s : Pair n) : 0 ≤ reps f s :=
  sum_nonneg fun _ _ => mul_nonneg (hf _) (hf _)

theorem reps_ge (hf : ∀ x, 0 ≤ f x) (s x : Pair n) : pairMass f s x ≤ reps f s :=
  single_le_sum (fun _ _ => mul_nonneg (hf _) (hf _)) (mem_univ x)

theorem energy_pos (hf : ∀ x, 0 ≤ f x) {u : Pair n} (hu : 0 < f u) : 0 < energy f := by
  have h : 0 < reps f 0 := (show 0 < pairMass f 0 u by simpa [pairMass] using mul_pos hu hu).trans_le
    (reps_ge hf 0 u)
  exact (pow_pos h 2).trans_le (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ 0))

def sumLaw (f : Pair n → ℝ) (s : Pair n) := reps f s ^ 2 / energy f

/-- Fill null fibres with a point from the support. -/
def fibre (f : Pair n → ℝ) (u s x : Pair n) :=
  if reps f s = 0 then point u x else pairMass f s x / reps f s

theorem sumLaw_prob (hz : 0 < energy f) : Prob (sumLaw f) := by
  refine ⟨fun s => div_nonneg (sq_nonneg _) hz.le, ?_⟩
  unfold sumLaw
  rw [sumOver]
  exact div_self hz.ne'

theorem fibre_prob (hf : ∀ x, 0 ≤ f x) (u s : Pair n) : Prob (fibre f u s) := by
  by_cases h : reps f s = 0
  · rw [show fibre f u s = point u from funext fun x => by simp [fibre, h]]
    exact point_prob u
  refine ⟨fun x => ?_, ?_⟩
  · rw [fibre, ite_eq_right h]
    exact div_nonneg (mul_nonneg (hf _) (hf _)) (reps_nonneg hf _)
  · simp only [fibre, ite_eq_right h, sumOver]
    exact div_self h

theorem fibre_support (hf : ∀ x, 0 ≤ f x) {u : Pair n} (hu : 0 < f u)
    (s x : Pair n) (h : 0 < fibre f u s x) : 0 < f x := by
  by_contra! h'
  have he := le_antisymm h' (hf x)
  have hne : x ≠ u := fun e => hu.ne' (e ▸ he)
  simp [fibre, point, hne, pairMass, he] at h

theorem fibre_mul (hf : ∀ x, 0 ≤ f x) (u s x : Pair n) :
    reps f s * fibre f u s x = pairMass f s x := by
  by_cases h : reps f s = 0
  · rw [h, zero_mul]
    exact le_antisymm (mul_nonneg (hf _) (hf _)) ((reps_ge hf s x).trans_eq h)
  rw [fibre, ite_eq_right h, mul_div_cancel₀ _ h]

theorem fibre_weight (hf : ∀ x, 0 ≤ f x) (u s x z : Pair n) :
    sumLaw f s * (fibre f u s x * fibre f u s (z+x)) =
      pairMass f z x * pairMass f z (s+x) / energy f := by
  rw [sumLaw, sq, div_mul_eq_mul_div, mul_mul_mul_comm, fibre_mul hf, fibre_mul hf]
  unfold pairMass
  rw [add_comm s x, add_comm z x, show x+z+s = x+s+z by abel]
  ring

/-- Swapping the middle two entries preserves the weighted quadruple law. -/
theorem sumLaw_mix (hf : ∀ x, 0 ≤ f x) (u z : Pair n) :
    sumLaw f z = ∑ s, sumLaw f s * conv (fibre f u s) (fibre f u s) z := by
  simp only [conv, mul_sum, fibre_weight hf]
  rw [sum_comm]
  simp only [sumOver, ← mul_sum, sumShift, ← sum_mul]
  exact congrArg (fun v => v / energy f) (sq (reps f z))

def meanLog (f : Pair n → ℝ) := ∑ s, sumLaw f s * log (reps f s)
def meanEnt (f : Pair n → ℝ) (u : Pair n) := ∑ s, sumLaw f s * ent (fibre f u s)

theorem entropy_sumLaw (hf : ∀ x, 0 ≤ f x) (hz : 0 < energy f) :
    ent (sumLaw f) = log (energy f) - 2 * meanLog f := by
  calc
    _ = ∑ s, (sumLaw f s * log (energy f) - 2 * (sumLaw f s * log (reps f s))) := by
      refine sum_congr rfl fun s _ => ?_
      rcases (reps_nonneg hf s).eq_or_lt with h|h
      · simp [sumLaw, ← h]
      have he : log (sumLaw f s) = 2 * log (reps f s) - log (energy f) := by
        rw [sumLaw, log_div (pow_pos h 2).ne' hz.ne', log_pow, Nat.cast_ofNat]
      rw [he]
      ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul, (sumLaw_prob hz).mass, one_mul, ← mul_sum, meanLog]

theorem fibre_growth {t p : ℝ} (ht : Rate n t) (hl : Liao n)
    (hf : ∀ x, 0 ≤ f x) {u : Pair n} (hu : 0 < f u)
    {w : Strat n → ℝ} (hw : Prob w) (hp : 0 < p)
    (hs : ∀ x, 0 < f x → p ≤ success w x) :
    (1+slope t) * meanEnt f u - slope t * threshold n t p ≤ ent (sumLaw f) := by
  have hq := sumLaw_prob (energy_pos hf hu)
  have hmix := ent_mix (sumLaw f) hq (fun s => conv (fibre f u s) (fibre f u s))
    (fun s => prob_conv (fibre_prob hf u s) (fibre_prob hf u s)) _ hq (sumLaw_mix hf u)
  have step (s : Pair n) : sumLaw f s * ((1+slope t) * ent (fibre f u s)
      - slope t * threshold n t p) ≤ sumLaw f s * ent (conv (fibre f u s) (fibre f u s)) := by
    apply mul_le_mul_of_nonneg_left _ (hq.pos s)
    have h := expansion ht hl (fibre_prob hf u s) hw hp
      (fun x h => hs x (fibre_support hf hu s x h))
    have h' := (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (div_pos ht.pos (coefficient_pos ht)).le).trans h
    unfold growth at h'
    unfold slope
    linarith only [h']
  have h := (sum_le_sum (s := univ) fun i _ => step i).trans hmix
  simp only [mul_sub, sum_sub_distrib, mul_left_comm (sumLaw f _) (1+slope t),
    ← sum_mul, hq.mass, one_mul, ← mul_sum] at h
  exact h

end AffineGHZ
