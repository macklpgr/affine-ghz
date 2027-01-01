import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel

/-! # Classical GHZ on affine question sources

The source is represented by a translation and a submodule. All finitary
probabilities use real weights. No outside value formula is assumed. -/

set_option autoImplicit false
noncomputable section

/-! ## The binary game and the quadratic change of variables -/

open Module Finset
namespace AffineGHZ
abbrev F := ZMod 2
abbrev V (n : ℕ) := Fin n → F
variable {n r : ℕ}
variable {w : ℕ}
abbrev Pair (n : ℕ) := V n × V n
abbrev Strat (n : ℕ) := (V n → V n) × (V n → V n) × (V n → V n)
abbrev Source (n : ℕ) := Submodule F (Pair n)

/-- The actual bitwise OR challenge and the three local response tables. -/
def bitOr (x y : V n) : V n := fun i => if x i = 1 ∨ y i = 1 then 1 else 0
def reply (s : Strat n) (x y : V n) : V n := s.1 x + s.2.1 y + s.2.2 (x+y)
def actual (s : Strat n) (x y : V n) : V n := reply s x y + bitOr x y
def err (s : Strat n) (x y : V n) : V n := reply s x y - x*y

theorem self_add (x : V n) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

theorem or_formula (x y : V n) : bitOr x y = x + y - x*y := by
  have b : ∀ a b : F, (if a = 1 ∨ b = 1 then (1:F) else 0) = a + b - a*b := by decide
  funext i
  exact b (x i) (y i)

def change (s : Strat n) : Strat n := (s.1, s.2.1, fun z => s.2.2 z + z)

theorem actual_err (s : Strat n) (x y : V n) : actual s x y = err (change s) x y := by
  simp only [actual, err, reply, change, or_formula]
  abel

theorem err_actual (s : Strat n) (x y : V n) : actual (change s) x y = err s x y := by
  rw [actual_err]
  simp only [err, reply, change, add_assoc, self_add, add_zero]

def shift (s : Strat n) (a b : V n) : Strat n :=
  (fun x => s.1 (x+a) - x*b, fun y => s.2.1 (y+b) - a*(y+b),
    fun z => s.2.2 (z+(a+b)))

theorem shift_err (s : Strat n) (x y a b : V n) :
    err (shift s a b) x y = err s (x+a) (y+b) := by
  simp only [err, reply, shift]
  rw [show x + a + (y+b) = x+y+(a+b) by abel]
  ring

/-- The product cocycle of any binary linear map, including rectangular
maps and zero input or output dimension, is a local coboundary. -/
theorem polar (D : V n →ₗ[F] V r) : ∃ q : V n → V r, ∀ x y,
    D x * D y - D (x*y) = q (x+y) - q x - q y := by
  let col := fun (i : Fin n) (x : V n) => D (Pi.single i (x i))
  let part := fun (s : Finset (Fin n)) (x : V n) => ∑ i ∈ s, col i x
  have hcol (i : Fin n) (x y : V n) : col i (x+y) = col i x + col i y := by
    simp [col, Pi.single_add]
  have hmul (i : Fin n) (x y : V n) : col i x * col i y = col i (x*y) := by
    have he (x : V n) : col i x = x i • D (Pi.single i 1) := by
      rw [← map_smul]
      unfold col
      congr 1
      funext j
      simp only [Pi.single_apply, Pi.smul_apply, smul_eq_mul]
      split <;> simp
    rw [he, he, he]
    funext j
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    have b : ∀ a b c : F, a*c*(b*c) = a*b*c := by decide
    exact b _ _ _
  have aux (s : Finset (Fin n)) : ∃ q : V n → V r, ∀ x y,
      part s x * part s y - part s (x*y) = q (x+y) - q x - q y := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp [part]⟩
    | insert i s hi ih =>
      obtain ⟨q, hq⟩ := ih
      refine ⟨fun x => q x + col i x * part s x, ?_⟩
      intro x y
      have hi' (z : V n) : part (insert i s) z = col i z + part s z := sum_insert hi
      have hadd : part s (x+y) = part s x + part s y := by
        simp only [part, hcol, sum_add_distrib]
      dsimp only
      rw [hi', hi', hi', hcol, hadd, ← hmul]
      calc
        _ = part s x * part s y - part s (x*y) +
            col i x * part s y + col i y * part s x := by ring
        _ = _ := by rw [hq]; ring
  have all (x : V n) : part univ x = D x := by
    unfold part col
    rw [← map_sum]
    congr 1
    funext i
    exact (Finset.sum_apply i univ (fun j : Fin n => (Pi.single j (x j) : Fin n → F))).trans (Fintype.sum_pi_single i x)
  obtain ⟨q, hq⟩ := aux univ
  exact ⟨q, fun x y => by simpa only [all] using hq x y⟩

end AffineGHZ

/-! ## Selecting the tested coordinates and splitting the residual questions -/

open Module Finset LinearMap
namespace AffineGHZ
variable {n w r : ℕ}

def common (H : Source n) : Submodule F (V n) :=
  H.comap (inl F (V n) (V n)) ⊓ H.comap (inr F (V n) (V n))

theorem mem_common {H : Source n} {v : V n} :
    v ∈ common H ↔ (v,0) ∈ H ∧ (0,v) ∈ H := Iff.rfl

def rankTest (H : Source n) (T : V n →ₗ[F] V w) : ℕ :=
  finrank F (T.comp (common H).subtype).range

@[simp] theorem rank_id (H : Source n) :
    rankTest H (LinearMap.id : V n →ₗ[F] V n) = finrank F (common H) := by
  unfold rankTest
  exact finrank_range_of_inj (fun x y h => Subtype.ext h)

structure Frame (H : Source n) (T : V n →ₗ[F] V w) (r : ℕ) where
  emb : V r →ₗ[F] V n
  back : V w →ₗ[F] V r
  into : ∀ v, emb v ∈ common H
  left : ∀ v, back (T (emb v)) = v
  complete : ∀ z ∈ common H, T (emb (back (T z))) = T z

/-- Choose a section of the image and extend its inverse off that image. -/
theorem frame_exists (H : Source n) (T : V n →ₗ[F] V w) :
    Nonempty (Frame H T (rankTest H T)) := by
  let A := T.comp (common H).subtype
  let e := LinearEquiv.ofFinrankEq (V (rankTest H T)) A.range
    (R := F) (by rw [finrank_fin_fun]; rfl)
  obtain ⟨U,hU⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
  have hi (x : A.range) : A (U x) = (x : V w) := by
    exact congrArg (fun a : A.range => (a : V w))
      (show A.rangeRestrict (U x) = x by exact DFunLike.congr_fun hU x)
  have hj (x : A.range) : L x = x := DFunLike.congr_fun hL x
  refine ⟨⟨(common H).subtype.comp (U.comp e.toLinearMap),
    e.symm.toLinearMap.comp L, fun v => (U (e v)).property, ?_, ?_⟩⟩
  · intro v
    change e.symm (L (A (U (e v)))) = v
    rw [hi, hj, e.symm_apply_apply]
  · intro z hz
    let x : common H := ⟨z,hz⟩
    change A (U (e (e.symm (L (A.rangeRestrict x))))) = T z
    rw [hj, e.apply_symm_apply, hi]
    rfl

/-- Linear generalized inverse, without a full-rank requirement. -/
theorem inverse_on_range {M W : Type} [AddCommGroup M] [Module F M]
    [AddCommGroup W] [Module F W] (A : M →ₗ[F] W) :
    ∃ J : W →ₗ[F] M, ∀ v, A (J (A v)) = A v := by
  obtain ⟨U,hU⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  obtain ⟨L,hL⟩ := A.range.subtype.exists_leftInverse_of_injective A.range.ker_subtype
  refine ⟨U.comp L, ?_⟩
  intro v
  have he : L (A v) = A.rangeRestrict v := DFunLike.congr_fun hL (A.rangeRestrict v)
  rw [comp_apply, he]
  exact congrArg (fun a : A.range => (a : W))
    (show A.rangeRestrict (U (A.rangeRestrict v)) = A.rangeRestrict v from
      DFunLike.congr_fun hU (A.rangeRestrict v))

namespace Frame
variable {H : Source n} {T : V n →ₗ[F] V w} (d : Frame H T r)

def proj := d.back.comp T

theorem proj_emb (x : V r) : d.proj (d.emb x) = x := d.left x

/-- Splitting the residual target. Write the constraints as F₁ x + F₂ y = 0.
The first player can therefore compute any function of F₂ y and the
second any function of F₁ x. A section of the joint map suffices. -/
theorem split_target :
    ∃ D C : V n →ₗ[F] V n, ∃ left right : V n → V n,
      (∀ x y, (x,y) ∈ H → left x = C y ∧ right y = D x) ∧
      (∀ v, T v = T (d.emb (d.proj v)) + T (D v) + T (C v)) := by
  let X := H.mkQ.comp (inl F (V n) (V n))
  let Y := H.mkQ.comp (inr F (V n) (V n))
  let A := X.prod Y
  obtain ⟨J,hJ⟩ := inverse_on_range A
  let U := (LinearMap.id - d.emb.comp d.proj).comp J
  let D := U.comp (X.prod (0 : V n →ₗ[F] (Pair n ⧸ H)))
  let C := U.comp ((0 : V n →ₗ[F] (Pair n ⧸ H)).prod Y)
  refine ⟨D, C, fun x => U (0,-X x), fun y => U (-Y y,0), ?_, ?_⟩
  · intro x y h
    have hxy : X x + Y y = 0 := by
      change H.mkQ (x,0) + H.mkQ (0,y) = 0
      rw [← map_add, show (x,(0:V n))+(0,y) = (x,y) by simp]
      exact (Submodule.Quotient.mk_eq_zero H).mpr h
    change U (0,-X x) = U (0,Y y) ∧ U (-Y y,0) = U (X x,0)
    rw [show -X x = Y y by exact (eq_neg_of_add_eq_zero_right hxy).symm,
        show -Y y = X x by exact (eq_neg_of_add_eq_zero_left hxy).symm]
    exact ⟨rfl,rfl⟩
  · intro v
    have ht : A (v - J (A v)) = 0 := by rw [map_sub, hJ, sub_self]
    have hv : v - J (A v) ∈ common H := by
      exact ⟨(Submodule.Quotient.mk_eq_zero H).mp (congrArg Prod.fst ht),
        (Submodule.Quotient.mk_eq_zero H).mp (congrArg Prod.snd ht)⟩
    have h := d.complete _ hv
    simp only [map_sub] at h
    have hu : D v + C v = U (A v) := by
      change U (X v,0) + U (0,Y v) = U (X v,Y v)
      rw [← map_add]
      simp
    rw [add_assoc, ← map_add, hu]
    change T v = T (d.emb (d.back (T v))) +
      T (J (A v) - d.emb (d.back (T (J (A v)))))
    rw [map_sub]
    calc
      _ = (T (d.emb (d.back (T v))) - T (d.emb (d.back (T (J (A v)))))) + T (J (A v)) :=
        by rw [h]; abel
      _ = _ := by abel

end Frame
end AffineGHZ

/-! ## Restricting and lifting response tables -/

open Module Finset LinearMap
namespace AffineGHZ
variable {n w r : ℕ} {H : Source n} {T : V n →ₗ[F] V w}

/-- Freezing all but a linearly embedded block converts each passing
large test into an ordinary simultaneous win on the smaller game. -/
theorem restrict_game (E : V r →ₗ[F] V n) (P : V n →ₗ[F] V r)
    (h : ∀ v, P (E v) = v) (s : Strat n) (a b : V n) :
    ∃ s' : Strat r, ∀ x y, err s' x y = P (err s (E x + a) (E y + b)) := by
  obtain ⟨q,hq⟩ := polar E
  let z := shift s a b
  refine ⟨(fun x => P (z.1 (E x) + q x),
    fun y => P (z.2.1 (E y) + q y), fun u => P (z.2.2 (E u) - q u)), ?_⟩
  intro x y
  rw [← shift_err]
  have hprod : E x * E y = q (x+y) - q x - q y + E (x*y) := by
    rw [← hq]; abel
  change _ = P (err z (E x) (E y))
  simp only [err, reply, map_add, map_sub, hprod, h]
  abel

namespace Frame
variable (d : Frame H T r)

theorem local_target :
    ∃ z : Strat n, ∀ x y, (x,y) ∈ H →
      T (x*y) = T (d.emb (d.proj x * d.proj y)) + T (reply z x y) := by
  obtain ⟨D,C,l,j,hdecode,hsplit⟩ := d.split_target
  obtain ⟨qD,hD⟩ := polar D
  obtain ⟨qC,hC⟩ := polar C
  obtain ⟨qP,hP⟩ := polar d.proj
  let q := fun x => d.emb (qP x) + qD x + qC x
  refine ⟨(fun x => C x * l x + q x, fun y => j y * D y + q y, fun v => -q v), ?_⟩
  intro x y h
  have h₁ : D x * D y = qD (x+y) - qD x - qD y + D (x*y) := by rw [← hD]; abel
  have h₂ : C x * C y = qC (x+y) - qC x - qC y + C (x*y) := by rw [← hC]; abel
  have h₃ : d.proj x * d.proj y = qP (x+y) - qP x - qP y + d.proj (x*y) :=
    by rw [← hP]; abel
  rw [hsplit (x*y)]
  simp only [reply, (hdecode x y h).1, (hdecode x y h).2, q, h₁, h₂, h₃,
    map_add, map_sub, map_neg]
  abel

/-- A single lifted strategy works on every coset simultaneously. -/
theorem lift_game (s : Strat r) (a b : V n) :
    ∃ s' : Strat n, ∀ x y, (x,y) ∈ H →
      T (err s' (x+a) (y+b)) = T (d.emb (err s (d.proj x) (d.proj y))) := by
  obtain ⟨z,hz⟩ := d.local_target
  let j : Strat n :=
    (fun x => d.emb (s.1 (d.proj x)) + z.1 x,
     fun y => d.emb (s.2.1 (d.proj y)) + z.2.1 y,
     fun u => d.emb (s.2.2 (d.proj u)) + z.2.2 u)
  refine ⟨shift j (-a) (-b), ?_⟩
  intro x y h
  rw [shift_err, add_neg_cancel_right, add_neg_cancel_right]
  have hresp : reply j x y = d.emb (reply s (d.proj x) (d.proj y)) + reply z x y := by
    simp only [reply, j, map_add]
    abel
  rw [err, hresp, map_sub, map_add, hz x y h, err, map_sub, map_sub]
  abel

def move (z : Pair r) : H :=
  ⟨(d.emb z.1,d.emb z.2), by
    simpa using H.add_mem (mem_common.mp (d.into z.1)).1 (mem_common.mp (d.into z.2)).2⟩

def coords (v : H) : Pair r := (d.proj v.val.1, d.proj v.val.2)

theorem coords_move (v : H) (z : Pair r) : d.coords (d.move z + v) = z + d.coords v := by
  change (d.proj (d.emb z.1+v.val.1),d.proj (d.emb z.2+v.val.2)) =
    (z.1+d.proj v.val.1,z.2+d.proj v.val.2)
  rw [map_add, map_add, d.proj_emb, d.proj_emb]

end Frame
end AffineGHZ

/-! ## Real-valued laws and exact optimization -/

open Module Finset LinearMap
namespace AffineGHZ
local instance {m : ℕ} (H : Source m) : Fintype H := Fintype.ofFinite H
variable {n w r : ℕ}

/-- Finite laws use real weights. -/
def unitMass (A : Type) [Fintype A] : ℝ := (Fintype.card A : ℝ)⁻¹

def average {A : Type} [Fintype A] (f : A → ℝ) : ℝ :=
  ∑ x, unitMass A * f x

theorem unitMass_pos (A : Type) [Fintype A] [Nonempty A] : 0 < unitMass A := by
  unfold unitMass
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

theorem unitMass_sum (A : Type) [Fintype A] [Nonempty A] : (∑ _ : A, unitMass A) = 1 := by
  rw [sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_pos.mpr Fintype.card_pos).ne'

theorem avg_shift {A : Type} [AddGroup A] [Fintype A] (f : A → ℝ) (v : A) :
    average (fun z => f (z+v)) = average f :=
  Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)

theorem avg_mono {A : Type} [Fintype A] [Nonempty A] {f g : A → ℝ}
    (h : ∀ z, f z ≤ g z) : average f ≤ average g :=
  Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (h z) (unitMass_pos A).le

theorem avg_const (A : Type) [Fintype A] [Nonempty A] (c : ℝ) :
    average (fun _ : A => c) = c := by
  rw [average, ← Finset.sum_mul, unitMass_sum, one_mul]

/-- Exact finite disintegration along arbitrary shifts preserving the law. -/
theorem mix {A B : Type} [Fintype A] [Fintype B] [Nonempty B] [AddGroup A]
    (μ f : A → ℝ) (m : B → A) (inv : ∀ z x, μ (m z + x) = μ x) :
    (∑ x, μ x * f x) = ∑ x, μ x * average (fun z => f (m z + x)) := by
  have hp (z : B) : (∑ x, μ x * f (m z + x)) = ∑ x, μ x * f x :=
    Fintype.sum_equiv (Equiv.addLeft (m z)) _ _ (fun x => by simp [inv])
  calc
    _ = average (fun z : B => ∑ x, μ x * f (m z + x)) := by
      simp_rw [hp]
      exact (avg_const B _).symm
    _ = _ := by
      unfold average
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ =>
        Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

def hit (e : V w) : ℝ := if e = 0 then 1 else 0

theorem hit_mono {x : V n} {y : V w} (h : x = 0 → y = 0) : hit x ≤ hit y := by
  unfold hit
  split
  · rename_i hx
    rw [h hx]
    simp
  · split <;> norm_num

def best (f : Strat n → ℝ) : ℝ := Finset.univ.sup' Finset.univ_nonempty f

theorem le_best (f : Strat n → ℝ) (s : Strat n) : f s ≤ best f :=
  Finset.le_sup' f (Finset.mem_univ s)

theorem attains (f : Strat n → ℝ) : ∃ s, best f = f s := by
  obtain ⟨s,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
  exact ⟨s,h⟩

def ordinary (s : Strat n) (z : Pair n) : ℝ := hit (actual s z.1 z.2)

def omegaGHZ (n : ℕ) : ℝ := best (fun s : Strat n => average (ordinary s))

/-- The shifted source is parameterized by H itself, then translated by u.
Only the shifts along the two copies of the common subspace are required. -/
structure CosetLaw (H : Source n) (μ : H → ℝ) : Prop where
  pos : ∀ x, 0 ≤ μ x
  mass : ∑ x, μ x = 1
  invariant : ∀ v x : H, v.val.1 ∈ common H → v.val.2 ∈ common H → μ (v+x) = μ x

variable {H : Source n} {T : V n →ₗ[F] V w}

def played (T : V n →ₗ[F] V w) (u : Pair n) (s : Strat n) (v : H) : ℝ :=
  hit (T (actual s (v.val.1 + u.1) (v.val.2 + u.2)))

def score (T : V n →ₗ[F] V w) (u : Pair n) (μ : H → ℝ) (s : Strat n) : ℝ :=
  ∑ v : H, μ v * played T u s v

def value (T : V n →ₗ[F] V w) (u : Pair n) (μ : H → ℝ) : ℝ :=
  best (score T u μ)

/-- Any strategy can be restricted to each frozen embedded block. -/
theorem frozen (E : V r →ₗ[F] V n) (P : V n →ₗ[F] V r)
    (h : ∀ v, P (E v) = v) (s : Strat n) (a b : V n)
    (f : Pair r → ℝ)
    (hf : ∀ z : Pair r, f z ≤ hit (P (actual s (E z.1 + a) (E z.2 + b)))) :
    average f ≤ omegaGHZ r := by
  obtain ⟨s',hs⟩ := restrict_game E P h (change s) a b
  refine le_trans ?_ (le_best (fun s : Strat r => average (ordinary s)) (change s'))
  apply avg_mono
  intro z
  rw [ordinary, err_actual, hs, ← actual_err]
  exact hf z

namespace Frame
variable (d : Frame H T r) {μ : H → ℝ}

theorem disintegrate (hμ : CosetLaw H μ) (u : Pair n) (s : Strat n) :
    score T u μ s = ∑ v : H, μ v * average (fun z => played T u s (d.move z + v)) := by
  exact mix μ (played T u s) d.move fun z x =>
    hμ.invariant (d.move z) x (d.into z.1) (d.into z.2)

include d in
theorem upper (hμ : CosetLaw H μ) (u : Pair n) (s : Strat n) :
    score T u μ s ≤ omegaGHZ r := by
  rw [d.disintegrate hμ]
  calc
    _ ≤ ∑ v : H, μ v * omegaGHZ r := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hμ.pos v)
      apply frozen d.emb d.proj d.proj_emb s (v.val.1+u.1) (v.val.2+u.2)
      intro z
      change hit (T (actual s (d.emb z.1 + v.val.1 + u.1)
        (d.emb z.2 + v.val.2 + u.2))) ≤ _
      rw [add_assoc, add_assoc]
      apply hit_mono
      intro hz
      unfold proj
      rw [comp_apply, hz, map_zero]
    _ = _ := by rw [← Finset.sum_mul, hμ.mass, one_mul]

include d in
theorem lower (hμ : CosetLaw H μ) (u : Pair n) (s : Strat r) :
    ∃ big : Strat n, average (ordinary s) ≤ score T u μ big := by
  obtain ⟨a,ha⟩ := d.lift_game (change s) u.1 u.2
  have point (v : H) : ordinary s (d.coords v) ≤ played T u (change a) v := by
    unfold ordinary played coords
    rw [err_actual, ha _ _ v.property]
    apply hit_mono
    intro hz
    change actual s (d.proj v.val.1) (d.proj v.val.2) = 0 at hz
    rw [← actual_err, hz, map_zero, map_zero]
  refine ⟨change a, ?_⟩
  rw [d.disintegrate hμ]
  calc
    _ = ∑ v : H, μ v * average (ordinary s) := by rw [← Finset.sum_mul, hμ.mass, one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hμ.pos v)
      rw [← avg_shift (ordinary s) (d.coords v)]
      apply avg_mono
      intro z
      rw [← d.coords_move]
      exact point _

end Frame

/-- Proposition 2. The test and the question source are arbitrary.
The individual players use deterministic tables on their own questions. -/
theorem rank_formula (T : V n →ₗ[F] V w) (u : Pair n) {μ : H → ℝ} (hμ : CosetLaw H μ) :
    value T u μ = omegaGHZ (rankTest H T) := by
  obtain ⟨d⟩ := frame_exists H T
  apply le_antisymm
  · obtain ⟨s,hs⟩ := attains (score T u μ)
    rw [value, hs]
    exact d.upper hμ u s
  · obtain ⟨s,hs⟩ := attains (fun s : Strat (rankTest H T) => average (ordinary s))
    obtain ⟨a,ha⟩ := d.lower hμ u s
    rw [omegaGHZ, hs]
    exact ha.trans (le_best (score T u μ) a)

def flat (H : Source n) (_ : H) : ℝ := unitMass H

theorem flat_law (H : Source n) : CosetLaw H (flat H) :=
  ⟨fun _ => (unitMass_pos H).le, unitMass_sum H, fun _ _ _ _ => rfl⟩

def affineValue (u : Pair n) (H : Source n) : ℝ :=
  value (LinearMap.id : V n →ₗ[F] V n) u (flat H)

theorem exact_value (H : Source n) (u : Pair n) :
    affineValue u H = omegaGHZ (finrank F (common H)) := by
  rw [affineValue, rank_formula _ _ (flat_law H), rank_id]

end AffineGHZ

/-! ## Rank bounds and the sharp extremal construction -/

open Module LinearMap Finset
namespace AffineGHZ
variable {n w r m : ℕ}

theorem omega_antitone : Antitone omegaGHZ := by
  intro r n h
  obtain ⟨E,hE⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F (V r) ≤ finrank F (V n) by simpa only [finrank_fin_fun] using h)
  obtain ⟨P,hP⟩ := E.exists_leftInverse_of_injective (ker_eq_bot.mpr hE)
  obtain ⟨s,hs⟩ := attains (fun s : Strat n => average (ordinary s))
  let move := fun z : Pair r => (E z.1, E z.2)
  rw [omegaGHZ, hs]
  change ∑ v : Pair n, unitMass (Pair n) * ordinary s v ≤ _
  rw [mix (fun _ => unitMass (Pair n)) (ordinary s) move (fun _ _ => rfl)]
  calc
    _ ≤ ∑ _v : Pair n, unitMass (Pair n) * omegaGHZ r := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (unitMass_pos _).le
      apply frozen E P (fun x => DFunLike.congr_fun hP x) s v.1 v.2
      intro z
      apply hit_mono
      intro hz
      exact (congrArg P hz).trans (map_zero P)
    _ = _ := avg_const _ _

/-- The two independent placements of v into the quotient by H detect K. -/
theorem common_bound (H : Source n) :
    n - 2*(2*n - finrank F H) ≤ finrank F (common H) := by
  let D := (H.mkQ.comp (inl F (V n) (V n))).prod (H.mkQ.comp (inr F (V n) (V n)))
  have he : D.ker = common H := by
    unfold D
    rw [LinearMap.ker_prod]
    ext x
    change ((H.mkQ (x,0) = 0) ∧ (H.mkQ (0,x) = 0)) ↔ (x,0) ∈ H ∧ (0,x) ∈ H
    simp only [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hdim := D.finrank_range_add_finrank_ker
  have hle := D.range.finrank_le
  have hc := H.finrank_quotient_add_finrank
  rw [he, finrank_fin_fun] at hdim
  rw [finrank_prod] at hle
  rw [finrank_prod, finrank_fin_fun] at hc
  omega

theorem rank_bound (T : V n →ₗ[F] V w) (H : Source n) :
    finrank F T.range - 2*(2*n - finrank F H) ≤ rankTest H T := by
  let B := T.comp (common H).subtype
  let A := (common H).subtype.comp B.ker.subtype
  have hj : Function.Injective A := (common H).subtype_injective.comp B.ker.subtype_injective
  have he : A.range ≤ T.ker := by
    rintro _ ⟨x,rfl⟩
    exact x.property
  have hle := Submodule.finrank_mono he
  rw [LinearMap.finrank_range_of_inj hj] at hle
  have ht := T.finrank_range_add_finrank_ker
  rw [finrank_fin_fun] at ht
  have hb := B.finrank_range_add_finrank_ker
  change _ ≤ finrank F B.range
  have hr := common_bound H
  omega

/-- A map of maximum possible rank between finite binary vector spaces.
In one direction choose an embedding, in the other its left inverse. -/
theorem minimum_kernel (M N : Type) [AddCommGroup M] [Module F M] [FiniteDimensional F M]
    [AddCommGroup N] [Module F N] [FiniteDimensional F N] :
    ∃ B : M →ₗ[F] N, finrank F B.ker = finrank F M - finrank F N := by
  rcases le_total (finrank F M) (finrank F N) with h | h
  · obtain ⟨B,hB⟩ := finrank_le_iff_exists_linearMap.mp h
    exact ⟨B, by rw [ker_eq_bot.mpr hB, finrank_bot, Nat.sub_eq_zero_of_le h]⟩
  · obtain ⟨E,hE⟩ := finrank_le_iff_exists_linearMap.mp h
    obtain ⟨B,hB⟩ := E.exists_leftInverse_of_injective (ker_eq_bot.mpr hE)
    have hs : Function.Surjective B := fun v => ⟨E v, DFunLike.congr_fun hB v⟩
    have hd := B.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hd
    exact ⟨B, by omega⟩

theorem subspace_of_size (H : Source n) (hm : m ≤ finrank F H) :
    ∃ J : Source n, J ≤ H ∧ finrank F J = m := by
  obtain ⟨B,hB⟩ := finrank_le_iff_exists_linearMap.mp
    (show finrank F (V m) ≤ finrank F H by rw [finrank_fin_fun]; exact hm)
  have hi := H.subtype_injective.comp hB
  refine ⟨(H.subtype.comp B).range, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (B x).property
  · rw [LinearMap.finrank_range_of_inj hi, finrank_fin_fun]

/-- Choose a maximum-rank map on T(V) with two c-coordinate blocks.
Impose the sum of the first block on x and second on y. If fewer than c
constraints are independent, take a subspace of the requested dimension. -/
theorem attained_rank (T : V n →ₗ[F] V w) (hm : m ≤ 2*n) :
    ∃ H : Source n, finrank F H = m ∧ rankTest H T = finrank F T.range - 2*(2*n-m) := by
  let c := 2*n-m
  obtain ⟨B,hB⟩ := minimum_kernel T.range (Pair c)
  let D := B.comp T.rangeRestrict
  let X := (LinearMap.fst F (V c) (V c)).comp D
  let Y := (LinearMap.snd F (V c) (V c)).comp D
  let C := X.coprod Y
  have hh : m ≤ finrank F C.ker := by
    have hdim := C.finrank_range_add_finrank_ker
    have hle := C.range.finrank_le
    rw [finrank_prod, finrank_fin_fun] at hdim
    rw [finrank_fin_fun] at hle
    have hc : c + m = 2*n := Nat.sub_add_cancel hm
    have he : finrank F C.range + m ≤ 2*n := (Nat.add_le_add_right hle m).trans_eq hc
    omega
  obtain ⟨H,hle,hH⟩ := subspace_of_size C.ker hh
  refine ⟨H,hH,le_antisymm ?_ (by simpa only [hH] using rank_bound T H)⟩
  have hin (v : common H) : T.rangeRestrict v.val ∈ B.ker := by
    have hx : C (v.val,0) = 0 := hle (mem_common.mp v.property).1
    have hy : C (0,v.val) = 0 := hle (mem_common.mp v.property).2
    change X v.val + Y 0 = 0 at hx
    change X 0 + Y v.val = 0 at hy
    rw [map_zero, add_zero] at hx
    rw [map_zero, zero_add] at hy
    exact Prod.ext hx hy
  have hsub : (T.comp (common H).subtype).range ≤
      (T.range.subtype.comp B.ker.subtype).range := by
    rintro _ ⟨v,rfl⟩
    exact ⟨⟨T.rangeRestrict v.val, hin v⟩,rfl⟩
  have hsize := (Submodule.finrank_mono hsub).trans (T.range.subtype.comp B.ker.subtype).finrank_range_le
  rw [hB, finrank_prod, finrank_fin_fun, ← two_mul] at hsize
  exact hsize

/-- Corollary 3, including the case of codimension exceeding the test rank. -/
theorem max_test (T : V n →ₗ[F] V w) (u : Pair n) (hm : m ≤ 2*n) :
    IsGreatest {a : ℝ | ∃ H : Source n, finrank F H = m ∧ value T u (flat H) = a}
      (omegaGHZ (finrank F T.range - 2*(2*n-m))) := by
  constructor
  · obtain ⟨H,hH,hr⟩ := attained_rank T hm
    exact ⟨H,hH, by rw [rank_formula _ _ (flat_law H), hr]⟩
  · rintro a ⟨H,hH,rfl⟩
    rw [rank_formula _ _ (flat_law H), ← hH]
    exact omega_antitone (rank_bound T H)

/-- The full extremal statement of Theorem 1. Natural subtraction implements
the positive part, also when n or m is zero. -/
theorem max_value (u : Pair n) (hm : m ≤ 2*n) :
    IsGreatest {a : ℝ | ∃ H : Source n, finrank F H = m ∧ affineValue u H = a}
      (omegaGHZ (2*m-3*n)) := by
  have h := max_test (LinearMap.id : V n →ₗ[F] V n) u hm
  rw [LinearMap.range_id, finrank_top, finrank_fin_fun,
    show n - 2*(2*n-m) = 2*m - 3*n by omega] at h
  exact h

end AffineGHZ

/-! ## The perfect-play threshold -/

open Module LinearMap Finset
namespace AffineGHZ
local instance provideFintype {m : ℕ} (H : Source m) : Fintype H := Fintype.ofFinite H
variable {n : ℕ}

theorem hit_le {w : ℕ} (x : V w) : hit x ≤ 1 := by
  unfold hit
  split <;> norm_num

theorem hit_lt {w : ℕ} {x : V w} (h : x ≠ 0) : hit x < 1 := by simp [hit,h]

theorem omega_zero : omegaGHZ 0 = 1 := by
  obtain ⟨s,hs⟩ := attains (fun s : Strat 0 => average (ordinary s))
  have h (z : Pair 0) : ordinary s z = 1 := by
    rw [ordinary, Subsingleton.elim (actual s z.1 z.2) 0]
    simp [hit]
  rw [omegaGHZ,hs, funext h, avg_const]

theorem zero_ne_one_vec : (0 : V 1) ≠ 1 := fun h =>
  zero_ne_one (congrFun h 0 : (0 : F) = 1)

theorem one_average (f : Pair 1 → ℝ) :
    average f = (f (0,0)+f (0,1)+f (1,0)+f (1,1))/4 := by
  have h : (univ : Finset (V 1)) = {0,1} := by
    ext x
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    have hb : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases hb (x 0) with hz|hz
    · left
      funext i
      rw [Subsingleton.elim i 0]
      exact hz
    · right
      funext i
      rw [Subsingleton.elim i 0]
      exact hz
  have hc : Fintype.card (V 1) = 2 := by
    rw [← card_univ, h]
    simp
  rw [average,Fintype.sum_prod_type]
  simp only [h, sum_insert (show (0:V 1) ∉ ({1} : Finset (V 1)) by simp),
    sum_singleton, unitMass, Fintype.card_prod, hc]
  norm_num
  ring

theorem four_questions (s : Strat 1) :
    ¬ (err s 0 0 = 0 ∧ err s 0 1 = 0 ∧ err s 1 0 = 0 ∧ err s 1 1 = 0) := by
  have h : err s 0 0 + err s 0 1 + err s 1 0 + err s 1 1 = -(1 : V 1) := by
    simp only [err, reply, zero_add, add_zero, mul_zero, mul_one, self_add]
    calc
      _ = (s.1 0 + s.1 0) + (s.1 1 + s.1 1) + (s.2.1 0 + s.2.1 0) +
          (s.2.1 1 + s.2.1 1) + (s.2.2 0 + s.2.2 0) + (s.2.2 1 + s.2.2 1) - 1 := by abel
      _ = _ := by simp [self_add]
  rintro ⟨a,b,c,d⟩
  rw [a,b,c,d,zero_add,zero_add,zero_add] at h
  exact zero_ne_one_vec (neg_eq_zero.mp h.symm).symm

theorem omega_one : omegaGHZ 1 = 3/4 := by
  apply le_antisymm
  · obtain ⟨s,hs⟩ := attains (fun s : Strat 1 => average (ordinary s))
    rw [omegaGHZ,hs,one_average]
    simp only [ordinary, actual_err]
    have hsum (a b c d : V 1) (h : ¬(a=0 ∧ b=0 ∧ c=0 ∧ d=0)) :
        (hit a + hit b + hit c + hit d)/4 ≤ 3/4 := by
      by_cases ha : a=0
      · by_cases hb : b=0
        · by_cases hc : c=0
          · have hd : d ≠ 0 := fun he => h ⟨ha,hb,hc,he⟩
            rw [show hit d = 0 by simp [hit,hd]]
            linarith [hit_le a,hit_le b,hit_le c]
          · rw [show hit c = 0 by simp [hit,hc]]
            linarith [hit_le a,hit_le b,hit_le d]
        · rw [show hit b = 0 by simp [hit,hb]]
          linarith [hit_le a,hit_le c,hit_le d]
      · rw [show hit a = 0 by simp [hit,ha]]
        linarith [hit_le b,hit_le c,hit_le d]
    exact hsum _ _ _ _ (four_questions _)
  · let z : Strat 1 := (fun _ => 0,fun _ => 0,fun _ => 0)
    refine le_trans ?_ (le_best (fun s : Strat 1 => average (ordinary s)) (change z))
    rw [one_average]
    simp only [ordinary,err_actual,err,reply,z,zero_add,mul_zero,mul_one,sub_zero,
      zero_sub]
    have hn : -(1 : V 1) ≠ 0 := neg_ne_zero.mpr zero_ne_one_vec.symm
    norm_num [hit,hn]

theorem omega_perfect_iff : omegaGHZ n = 1 ↔ n = 0 := by
  constructor
  · intro h
    by_contra hn
    have hu := omega_antitone (show 1 ≤ n by omega)
    rw [h,omega_one] at hu
    norm_num at hu
  · rintro rfl
    exact omega_zero

/-- Perfect play stated pointwise, with no average in the definition. -/
def Perfect (u : Pair n) (H : Source n) : Prop :=
  ∃ s : Strat n, ∀ v : H, actual s (v.val.1 + u.1) (v.val.2 + u.2) = 0

theorem perfect_value (u : Pair n) (H : Source n) :
    Perfect u H ↔ affineValue u H = 1 := by
  let T : V n →ₗ[F] V n := LinearMap.id
  have hu (s : Strat n) : score T u (flat H) s ≤ 1 := by
    refine le_trans ?_ (avg_const H 1).le
    exact Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hit_le _) (unitMass_pos H).le
  obtain ⟨s,hs⟩ := attains (score T u (flat H))
  change _ ↔ best (score T u (flat H)) = 1
  constructor
  · rintro ⟨a,ha⟩
    refine le_antisymm (hs.le.trans (hu s)) (le_trans ?_ (le_best _ a))
    have hw (v : H) : played T u a v = 1 := by
      rw [played,ha v,map_zero]
      simp [hit]
    unfold score flat
    simp_rw [hw]
    exact (avg_const H 1).symm.le
  · intro h
    refine ⟨s, ?_⟩
    intro v
    by_contra hv
    have hx : played T u s v < 1 := hit_lt hv
    have htotal : score T u (flat H) s < average (fun _ : H => (1 : ℝ)) := by
      unfold score average flat
      apply Finset.sum_lt_sum
      · intro v' _
        exact mul_le_mul_of_nonneg_left (hit_le _) (unitMass_pos H).le
      · exact ⟨v,mem_univ _,mul_lt_mul_of_pos_left hx (unitMass_pos H)⟩
    rw [avg_const, ← hs,h] at htotal
    exact (lt_irrefl _) htotal

theorem perfect_iff (u : Pair n) (H : Source n) :
    Perfect u H ↔ finrank F (common H) = 0 := by
  rw [perfect_value, exact_value, omega_perfect_iff]

theorem perfect_threshold (u : Pair n) :
    IsGreatest {m : ℕ | ∃ H : Source n, finrank F H = m ∧ Perfect u H} (3*n/2) := by
  constructor
  · obtain ⟨H,hH,hv⟩ := (max_value u (show 3*n/2 ≤ 2*n by omega)).1
    rw [show 2*(3*n/2)-3*n = 0 by omega,omega_zero] at hv
    exact ⟨H,hH,(perfect_value u H).mpr hv⟩
  · rintro m ⟨H,hH,hp⟩
    have hb := common_bound H
    have hu := H.finrank_le
    rw [finrank_prod,finrank_fin_fun] at hu
    rw [hH,(perfect_iff u H).mp hp] at hb
    omega

end AffineGHZ

/-! ## Finite mixtures and the equality case -/

open Module LinearMap Finset
namespace AffineGHZ
variable {n m c r w : ℕ}

/-- An independent random seed sampled before the questions cannot improve
the optimum. Mixtures over deterministic tables include all shared and
private random coins after pushing them forward to the finite table set. -/
theorem mixture_bound {H : Source n} (u : Pair n) (T : V n →ₗ[F] V w)
    {μ : H → ℝ} (hμ : CosetLaw H μ)
    (p : Strat n → ℝ) (hp : ∀ s, 0 ≤ p s) (hs : ∑ s, p s = 1) :
    ∑ s, p s * score T u μ s ≤ omegaGHZ (rankTest H T) := by
  rw [← rank_formula T u hμ]
  calc
    _ ≤ ∑ s, p s * value T u μ := Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (le_best (score T u μ) s) (hp s)
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- Equality in the dimension bound gives two matched coordinate blocks
and a free block, with the same basis change on both questions. -/
theorem paired_form (H : Source n) (hc : 2*n - finrank F H = c)
    (hr : finrank F (common H) = r) (h : 2*c+r = n) :
    ∃ D : V n ≃ₗ[F] (Pair c × V r), ∀ x y, (x,y) ∈ H ↔ (D x).1.1 = (D y).1.2 := by
  have hdim : finrank F (Pair n ⧸ H) = c := by
    have hd := H.finrank_quotient_add_finrank
    rw [finrank_prod,finrank_fin_fun] at hd
    omega
  let Q := LinearEquiv.ofFinrankEq (Pair n ⧸ H) (V c) (R := F)
    (by rw [hdim, finrank_fin_fun])
  let B := LinearEquiv.ofFinrankEq (common H) (V r) (R := F)
    (by rw [hr, finrank_fin_fun])
  let X := Q.toLinearMap.comp (H.mkQ.comp (inl F (V n) (V n)))
  let Y := Q.toLinearMap.comp (H.mkQ.comp (inr F (V n) (V n)))
  obtain ⟨R,hR⟩ := (common H).subtype.exists_leftInverse_of_injective (common H).ker_subtype
  let L := (X.prod Y).prod (B.toLinearMap.comp R)
  have hi : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [eq_bot_iff]
    intro v hv
    change ((Q (H.mkQ (v,0)), Q (H.mkQ (0,v))),B (R v)) = 0 at hv
    have hz := Prod.mk.inj hv
    have hz' := Prod.mk.inj hz.1
    have hx : H.mkQ (v,0) = 0 := Q.injective (hz'.1.trans (map_zero Q).symm)
    have hy : H.mkQ (0,v) = 0 := Q.injective (hz'.2.trans (map_zero Q).symm)
    have hb : R v = 0 := B.injective (hz.2.trans (map_zero B).symm)
    have hm : v ∈ common H := ⟨(Submodule.Quotient.mk_eq_zero H).mp hx,
      (Submodule.Quotient.mk_eq_zero H).mp hy⟩
    have he : R v = (⟨v,hm⟩ : common H) := DFunLike.congr_fun hR ⟨v,hm⟩
    exact congrArg (fun z : common H => (z : V n)) (he.symm.trans hb)
  have hd : finrank F (V n) = finrank F (Pair c × V r) := by
    rw [finrank_prod, finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_fin_fun]
    omega
  refine ⟨L.linearEquivOfInjective hi hd, ?_⟩
  intro x y
  change (x,y) ∈ H ↔ Q (H.mkQ (x,0)) = Q (H.mkQ (0,y))
  rw [Q.injective.eq_iff, ← sub_eq_zero, ← map_sub]
  have hn : -y = y := neg_eq_of_add_eq_zero_left (self_add y)
  have hs : (x,(0:V n)) - (0,y) = (x,y) := by simp [hn]
  rw [hs, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

end AffineGHZ

namespace AffineGHZ

/-- Theorem 1, all three assertions, including attainment of the maximum. -/
theorem affine_ghz {n : ℕ} (u : Pair n) :
    (∀ H : Source n, affineValue u H = omegaGHZ (finrank F (common H))) ∧
    (∀ m : ℕ, m ≤ 2*n →
      IsGreatest {a : ℝ | ∃ H : Source n, finrank F H = m ∧ affineValue u H = a}
        (omegaGHZ (2*m-3*n))) ∧
    IsGreatest {m : ℕ | ∃ H : Source n, finrank F H = m ∧ Perfect u H} (3*n/2) :=
  ⟨fun H => exact_value H u, fun _ hm => max_value u hm, perfect_threshold u⟩

end AffineGHZ

#print axioms AffineGHZ.affine_ghz
#print axioms AffineGHZ.rank_formula
#print axioms AffineGHZ.max_test
#print axioms AffineGHZ.paired_form
#print axioms AffineGHZ.mixture_bound
#print axioms AffineGHZ.omega_one
#print axioms AffineGHZ.perfect_iff
