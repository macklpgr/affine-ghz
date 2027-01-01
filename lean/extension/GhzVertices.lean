import GhzQuadruples
import Mathlib.Data.Nat.Log

/-! Recovering a lifted cube from a separating collection of vertices. -/
set_option autoImplicit false
noncomputable section
open Finset
namespace AffineGHZ
variable {n d k : ℕ}

abbrev LiftSpace (n : ℕ) := (Fin n → ZMod 4) × (Fin n → ZMod 4)
abbrev CubeData (n d : ℕ) := LiftSpace n × (Fin d → LiftSpace n)

def digit (a : ZMod 4) : F := (a.val : F)
def parity : LiftSpace n →+ Pair n where
  toFun z := (fun i => digit (z.1 i), fun i => digit (z.2 i))
  map_zero' := by
    have h : digit 0 = 0 := by decide
    exact Prod.ext (funext fun _ => h) (funext fun _ => h)
  map_add' x y := by
    have h : ∀ a b, digit (a+b) = digit a + digit b := by decide
    exact Prod.ext (funext fun i => h (x.1 i) (y.1 i)) (funext fun i => h (x.2 i) (y.2 i))

theorem double_parity {x y : LiftSpace n} (h : x+x = y+y) : parity x = parity y := by
  have e : ∀ a b : ZMod 4, a+a = b+b → digit a = digit b := by decide
  exact Prod.ext (funext fun i => e _ _ (congrFun (congrArg Prod.fst h) i))
    (funext fun i => e _ _ (congrFun (congrArg Prod.snd h) i))

def vertex (c : CubeData n d) (A : Finset (Fin d)) := c.1 + ∑ i ∈ A, c.2 i

def Legal (P : Finset (Pair n)) (l : Pair n → LiftSpace n) (c : CubeData n d) :=
  ∀ A, ∃ x ∈ P, l x = vertex c A

def xorSet (A B : Finset (Fin d)) := (A \ B) ∪ (B \ A)

theorem vertex_identity (c : CubeData n d) (A B : Finset (Fin d)) :
    vertex c (xorSet A B) + (vertex c (A ∩ B) + vertex c (A ∩ B)) =
      c.1 + vertex c A + vertex c B := by
  have h : Disjoint (A \ B) (B \ A) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).1
  unfold vertex xorSet
  rw [sum_union h]
  have h₁ := sum_inter_add_sum_sdiff A B c.2
  have h₂ := sum_inter_add_sum_sdiff B A c.2
  rw [inter_comm] at h₂
  rw [← h₁, ← h₂]
  abel

theorem xor_parity (c : CubeData n d) (A B : Finset (Fin d)) :
    parity (vertex c (xorSet A B)) = parity c.1 + parity (vertex c A) + parity (vertex c B) := by
  have h := congrArg parity (vertex_identity c A B)
  simp only [map_add, twice, add_zero] at h
  exact h

variable {P : Finset (Pair n)} {l : Pair n → LiftSpace n} {c e : CubeData n d}

theorem Legal.decode (hl : ∀ x, parity (l x) = x) (hc : Legal P l c) (A : Finset (Fin d)) :
    parity (vertex c A) ∈ P ∧ l (parity (vertex c A)) = vertex c A := by
  obtain ⟨x,hx,h⟩ := hc A
  rw [← h, hl]
  exact ⟨hx,rfl⟩

theorem Legal.equal (hl : ∀ x, parity (l x) = x) (hc : Legal P l c) (he : Legal P l e)
    (A : Finset (Fin d)) (h : parity (vertex c A) = parity (vertex e A)) :
    vertex c A = vertex e A := by
  rw [← (hc.decode hl A).2, h, (he.decode hl A).2]

theorem Legal.split (hl : ∀ x, parity (l x) = x) (hc : Legal P l c) (he : Legal P l e)
    (hb : c.1 = e.1) (A B : Finset (Fin d))
    (ha : vertex c A = vertex e A) (hb' : vertex c B = vertex e B) :
    vertex c (A ∩ B) = vertex e (A ∩ B) ∧ vertex c (A \ B) = vertex e (A \ B) := by
  have hxor := hc.equal hl he (xorSet A B) (by rw [xor_parity, xor_parity, hb, ha, hb'])
  have hi : vertex c (A ∩ B) = vertex e (A ∩ B) := by
    apply hc.equal hl he
    apply double_parity
    apply add_left_cancel (a := vertex c (xorSet A B))
    rw [vertex_identity, hxor, vertex_identity, hb, ha, hb']
  refine ⟨hi, ?_⟩
  unfold vertex at hi ha ⊢
  rw [hb] at hi ha ⊢
  rw [← sum_inter_add_sum_sdiff A B c.2, ← sum_inter_add_sum_sdiff A B e.2,
    add_left_cancel hi] at ha
  exact congrArg (e.1 + ·) (add_left_cancel (add_left_cancel ha))

/-- Each axis has a distinct nonzero binary label. -/
abbrev Slots (k : ℕ) := Option (Option (Fin k))

theorem separating (hd : d < 2^(k+2)) :
    ∃ B : Slots k → Finset (Fin d), (∀ i, ∃ a, i ∈ B a) ∧
      ∀ i j, (∀ a, i ∈ B a ↔ j ∈ B a) → i = j := by
  let C := (univ : Finset (Slots k → Bool)).erase (fun _ => false)
  have hcard : Fintype.card (Fin d) ≤ Fintype.card C := by
    rw [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_option, Fintype.card_option, Fintype.card_fin]
    change d ≤ 2^(k+2) - 1
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hcard
  refine ⟨fun a => univ.filter (fun i => (f i).val a = true), ?_, ?_⟩
  · intro i
    by_contra! h
    apply (mem_erase.mp (f i).property).1
    funext a
    simpa using h a
  · intro i j h
    apply f.injective
    apply Subtype.ext
    funext a
    have hh : (f i).val a = true ↔ (f j).val a = true := by simpa using h a
    exact Bool.eq_iff_iff.mpr hh

theorem recover (hl : ∀ x, parity (l x) = x) (hc : Legal P l c) (he : Legal P l e)
    (hb : c.1 = e.1) (B : Slots k → Finset (Fin d)) (cover : ∀ i, ∃ a, i ∈ B a)
    (sep : ∀ i j, (∀ a, i ∈ B a ↔ j ∈ B a) → i = j)
    (hB : ∀ a, vertex c (B a) = vertex e (B a)) : c = e := by
  refine Prod.ext hb (funext fun i => ?_)
  have aux (T : Finset (Slots k)) : ∃ A : Finset (Fin d), i ∈ A ∧ vertex c A = vertex e A ∧
      ∀ j ∈ A, ∀ a ∈ T, i ∈ B a ↔ j ∈ B a := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨a,ha⟩ := cover i
      exact ⟨B a, ha, hB a, by simp⟩
    | insert a T _ ih =>
      obtain ⟨A,hi,hA,h⟩ := ih
      obtain ⟨h₁,h₂⟩ := hc.split hl he hb A (B a) hA (hB a)
      by_cases ha : i ∈ B a
      · refine ⟨A ∩ B a, mem_inter.mpr ⟨hi,ha⟩, h₁, ?_⟩
        intro j hj b hbt
        rcases mem_insert.mp hbt with rfl|ht
        · exact iff_of_true ha (mem_inter.mp hj).2
        exact h j (mem_inter.mp hj).1 b ht
      · refine ⟨A \ B a, mem_sdiff.mpr ⟨hi,ha⟩, h₂, ?_⟩
        intro j hj b hbt
        rcases mem_insert.mp hbt with rfl|ht
        · exact iff_of_false ha (mem_sdiff.mp hj).2
        exact h j (mem_sdiff.mp hj).1 b ht
  obtain ⟨A,hi,hA,h⟩ := aux univ
  have hsingle : A = {i} := by
    ext j
    rw [mem_singleton]
    exact ⟨fun hj => (sep i j fun a => h j hj a (mem_univ a)).symm, fun he => he.symm ▸ hi⟩
  simpa only [hsingle, vertex, sum_singleton, hb, add_right_inj] using hA

end AffineGHZ
