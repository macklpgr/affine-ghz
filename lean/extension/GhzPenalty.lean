import GhzEntropy

/-! A continuous penalty obtained from upper bounds on affine averages. -/
set_option autoImplicit false
noncomputable section
open Finset Real Module
namespace AffineGHZ
variable {n : ℕ} {t d : ℝ}
local instance (H : Source n) : Fintype H := Fintype.ofFinite H

def level (n : ℕ) := 3 * (n : ℝ) / 2 * log 2

def uniformPair (H : Source n) (x : Pair n) : ℝ := by
  classical
  exact if x ∈ H then unitMass H else 0

theorem uniform_sum (H : Source n) (f : Pair n → ℝ) :
    ∑ x, uniformPair H x * f x = average (fun x : H => f x.val) := by
  classical
  simp only [uniformPair, ite_mul, zero_mul, ← sum_filter]
  exact sum_subtype _ (fun x => by simp) (fun x => unitMass H * f x)

theorem uniform_ent (H : Source n) : ent (uniformPair H) = finrank F H * log 2 := by
  classical
  unfold ent cross
  rw [uniform_sum]
  have eq (x : H) : uniformPair H x.val = unitMass H := by simp [uniformPair]
  simp only [eq, avg_const, unitMass, log_inv, neg_neg]
  rw [Module.card_eq_pow_finrank (K := F), show Fintype.card F = 2 from ZMod.card 2,
    Nat.cast_pow, Nat.cast_ofNat, log_pow]

/-- Liao's external Lemma 7, using φ = 2τ and finite mixtures for conditioning. -/
def Liao (n : ℕ) : Prop :=
  ∀ φ : (Pair n → ℝ) → ℝ, Continuous φ →
    (∀ X, Prob X → ∀ y, φ (fun x => X (x+y)) = φ X) →
    (∀ X Y, Prob X → Prob Y → φ (conv X Y) ≤ φ X + ent (conv X Y) - ent X) →
    (∀ (B : Type) [Fintype B] (p : B → ℝ), Prob p →
      ∀ (X : B → Pair n → ℝ), (∀ i, Prob (X i)) →
      ∀ Y, Prob Y → (∀ x, Y x = ∑ i, p i * X i x) →
      ∑ i, p i * φ (X i) ≤ φ Y + ent Y - ∑ i, p i * ent (X i)) →
    ∀ X, Prob X → ∃ H : Source n, φ (uniformPair H) ≤ φ X + 8 * growth X

/-- t is twice the ordinary repetition exponent. -/
structure Rate (n : ℕ) (t : ℝ) : Prop where
  pos : 0 < t
  small : t ≤ 1/2
  decay : ∀ j ≤ n, omegaGHZ j ≤ (2:ℝ) ^ (-(t/2) * (j:ℝ))

def cap (t : ℝ) (H : Source n) := exp (-(t/2) * (finrank F (common H) : ℝ) * log 2)

def BoundedOnFlats (t : ℝ) (q : Pair n → ℝ) : Prop :=
  ∀ (H : Source n) (u : Pair n), average (fun x : H => q (x.val+u)) ≤ cap t H

def covers (n : ℕ) (t d : ℝ) : Set (Pair n → ℝ) :=
  Set.Icc (fun _ => d) (fun _ => 1) ∩ {q | BoundedOnFlats t q}

theorem covers_compact : IsCompact (covers n t d) := by
  apply isCompact_Icc.inter_right
  simp only [BoundedOnFlats, Set.ofPred_forall]
  apply isClosed_iInter
  intro H
  apply isClosed_iInter
  intro u
  exact isClosed_le (continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_apply (x.val + u))) continuous_const

variable {q : Pair n → ℝ}

theorem cover_shift (hq : q ∈ covers n t d) (y : Pair n) :
    (fun z => q (z+y)) ∈ covers n t d := by
  refine ⟨⟨fun _ => hq.1.1 _, fun _ => hq.1.2 _⟩, ?_⟩
  intro H u
  simp only [add_assoc]
  exact hq.2 H (u+y)

theorem cover_conv (hq : q ∈ covers n t d) {Y : Pair n → ℝ} (hy : Prob Y) :
    conv q Y ∈ covers n t d := by
  constructor
  · constructor
    · intro z
      calc
        d = ∑ y, Y y * d := by rw [← sum_mul, hy.mass, one_mul]
        _ ≤ _ := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hq.1.1 _) (hy.pos y)
    · intro z
      exact (sum_le_sum (s := univ) fun y _ =>
        mul_le_of_le_one_right (hy.pos y) (hq.1.2 (z+y))).trans_eq hy.mass
  · intro H u
    calc
      _ = ∑ y, Y y * average (fun x : H => q (x.val + (u+y))) := by
        unfold conv average
        simp only [mul_sum, add_assoc]
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ ∑ y, Y y * cap t H :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hq.2 H _) (hy.pos y)
      _ = _ := by rw [← sum_mul, hy.mass, one_mul]

def clipped (d : ℝ) (X q : Pair n → ℝ) := cross X (fun z => max d (q z))
def cost (t d : ℝ) (X : Pair n → ℝ) := sInf (clipped d X '' covers n t d)

theorem cont_clipped (hd : 0 < d) :
    Continuous (Function.uncurry (clipped (n := n) d)) := by
  unfold Function.uncurry clipped cross
  apply continuous_finsetSum
  intro z _
  exact ((continuous_apply z).comp continuous_fst).mul
    (((continuous_const.max ((continuous_apply z).comp continuous_snd)).log
      (fun x => (lt_of_lt_of_le hd (le_max_left _ _)).ne')).neg)

theorem cont_cost (hd : 0 < d) : Continuous (cost (n := n) t d) :=
  covers_compact.continuous_sInf (cont_clipped hd)

theorem unclipped (hq : q ∈ covers n t d) (X : Pair n → ℝ) :
    clipped d X q = cross X q := by
  unfold clipped
  rw [show (fun z => max d (q z)) = q from funext fun z => max_eq_right (hq.1.1 z)]

theorem cost_le (hd : 0 < d) (hq : q ∈ covers n t d) (X : Pair n → ℝ) :
    cost t d X ≤ cross X q := by
  have hc : Continuous (clipped d X) := (cont_clipped hd).comp (continuous_const.prodMk continuous_id)
  exact csInf_le (covers_compact.image hc).bddBelow ⟨q,hq,unclipped hq X⟩

theorem cost_min (hd : 0 < d) (hne : (covers n t d).Nonempty) (X : Pair n → ℝ) :
    ∃ q ∈ covers n t d, cost t d X = cross X q := by
  have hc : Continuous (clipped d X) := (cont_clipped hd).comp (continuous_const.prodMk continuous_id)
  obtain ⟨q,hq,h⟩ := covers_compact.exists_sInf_image_eq hne hc.continuousOn
  exact ⟨q,hq,h.trans (unclipped hq X)⟩

end AffineGHZ
