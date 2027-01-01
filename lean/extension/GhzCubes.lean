import GhzVertices

/-! Ordered cubes in a section of reduction modulo two. -/
set_option autoImplicit false
noncomputable section
open Finset Real
namespace AffineGHZ
variable {n d k : ℕ} {t : ℝ}

def cubes (P : Finset (Pair n)) (l : Pair n → LiftSpace n) (d : ℕ) :
    Finset (CubeData n d) := by
  classical
  exact univ.filter (Legal P l)

theorem mem_cubes {P : Finset (Pair n)} {l : Pair n → LiftSpace n} {c : CubeData n d}
    (hc : c ∈ cubes P l d) : Legal P l c := by
  classical
  exact (mem_filter.mp hc).2

/-- Pure counting step of Corollary 6, independent of entropy and GHZ. -/
theorem cube_count (P : Finset (Pair n)) (l : Pair n → LiftSpace n)
    (hl : ∀ x, parity (l x) = x) (hd : d < 2^(k+2)) :
    (cubes P l d).card ≤ (quadruples P).card * P.card^k := by
  obtain ⟨B,cover,sep⟩ := separating hd
  let A := B none
  let D := B (some none)
  let C := cubes P l d
  let coord := fun (c : C) (S : Finset (Fin d)) =>
    (⟨parity (vertex c.val S), ((mem_cubes c.property).decode hl S).1⟩ : P)
  let four := fun c : C => ((coord c ∅).val, (coord c A).val, (coord c D).val,
    (coord c (xorSet A D)).val)
  have ok (c : C) : four c ∈ quadruples P := by
    rw [quadruples, mem_filter]
    constructor
    · simp only [four, mem_product]
      exact ⟨(coord c ∅).property, (coord c A).property, (coord c D).property,
        (coord c (xorSet A D)).property⟩
    · change parity (vertex c.val ∅) + parity (vertex c.val A) + parity (vertex c.val D) +
        parity (vertex c.val (xorSet A D)) = 0
      rw [xor_parity, show vertex c.val ∅ = c.val.1 by simp [vertex], twice]
  let code := fun c : C => ((⟨four c, ok c⟩ : quadruples P),
    fun i : Fin k => coord c (B (some (some i))))
  have inj : Function.Injective code := by
    intro c e h
    have h₁ : four c = four e := congrArg Subtype.val (congrArg Prod.fst h)
    have h₂ := congrArg Prod.snd h
    have hc := mem_cubes c.property
    have he := mem_cubes e.property
    have hb : vertex c.val ∅ = vertex e.val ∅ := hc.equal hl he ∅ (congrArg Prod.fst h₁)
    simp only [vertex, sum_empty, add_zero] at hb
    apply Subtype.ext
    apply recover hl hc he hb B cover sep
    intro a
    apply hc.equal hl he
    rcases a with _|(_|i)
    · exact congrArg (fun v : Four n => v.2.1) h₁
    · exact congrArg (fun v : Four n => v.2.2.1) h₁
    · exact congrArg Subtype.val (congrFun h₂ i)
  have h := Fintype.card_le_of_injective code inj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at h
  exact h

def liftDigit (x a : F) : ZMod 4 := (x.val : ZMod 4) + 2 * (a.val : ZMod 4)
def liftQuestions (s : Strat n) (x : Pair n) : LiftSpace n :=
  (fun i => liftDigit (x.1 i) (s.1 x.1 i), fun i => liftDigit (x.2 i) (s.2.1 x.2 i))

theorem parity_lift (s : Strat n) (x : Pair n) : parity (liftQuestions s x) = x := by
  have h : ∀ a b : F, digit (liftDigit a b) = a := by decide
  exact Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)

/-- Corollary 6, with k = ⌈log₂(d+1)⌉. The tuple is ordered, with no
distinctness restrictions on vertices or directions. -/
theorem lifted_cubes (ht : Rate n t) (hl : Liao n) (P : Finset (Pair n)) (hne : P.Nonempty)
    (s : Strat n) (hs : ∀ x ∈ P, actual s x.1 x.2 = 0) (hd : 2 ≤ d) :
    ((cubes P (liftQuestions s) d).card : ℝ) ≤
      (P.card : ℝ)^(Nat.clog 2 (d+1) + 1) *
        (2:ℝ) ^ (-saving t * max (log P.card / log 2 - 3*n/2) 0) := by
  have hk : 2 ≤ Nat.clog 2 (d+1) := by
    by_contra! h
    have h' := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp (show Nat.clog 2 (d+1) ≤ 1 by omega)
    omega
  let k := Nat.clog 2 (d+1) - 2
  have he : k+2 = Nat.clog 2 (d+1) := Nat.sub_add_cancel hk
  have hd' : d < 2^(k+2) := by
    rw [he]
    exact Nat.le_pow_clog (by decide : 1 < 2) (d+1)
  have hc := cube_count P _ (parity_lift s) hd'
  have hc' : ((cubes P (liftQuestions s) d).card : ℝ) ≤
      ((quadruples P).card : ℝ) * (P.card : ℝ)^k := by exact_mod_cast hc
  have ha := additive_energy ht hl P hne (point_prob s) zero_lt_one
    (fun x hx => by rw [success, point_sum]; simp [ordinary, hit, hs x hx])
  have hh : threshold n t 1 / log 2 = 3*n/2 := by
    simp only [threshold, log_one, zero_div, sub_zero, level]
    exact mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [hh] at ha
  refine hc'.trans ((mul_le_mul_of_nonneg_right ha (pow_nonneg (Nat.cast_nonneg _) k)).trans_eq ?_)
  rw [← he, show k+2+1 = 3+k by omega, pow_add]
  ring

end AffineGHZ

#print axioms AffineGHZ.cube_count
#print axioms AffineGHZ.lifted_cubes
