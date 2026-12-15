module

public import Realizable.Empirical
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
The finite no-free-lunch argument. For each ordered training word, toggle
every unseen label. The learner receives the very same input, and cannot have
loss at most one tenth on both populations. This also covers partial learners.
-/
namespace Realizable
open Finset

variable {n m : ℕ}

def toggle (w : Fin m → Fin n) (y : Fin n → Bool) (i : Fin n) : Bool :=
  if i ∈ univ.image w then y i else !(y i)

def flipEquiv (w : Fin m → Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := toggle w
  invFun := toggle w
  left_inv y := by ext i; by_cases h : i ∈ univ.image w <;> simp [toggle, h]
  right_inv y := by ext i; by_cases h : i ∈ univ.image w <;> simp [toggle, h]

def draw (x : Fin n → ℕ) (y : Fin n → Bool) (w : Fin m → Fin n) : Sample :=
  List.ofFn fun j => (x (w j), y (w j))

theorem same_draw (x : Fin n → ℕ) (y : Fin n → Bool) (w : Fin m → Fin n) :
    draw x (toggle w y) w = draw x y w := by
  have hy : ∀ i, toggle w y (w i) = y (w i) := fun i =>
    ite_eq_left (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  simp [draw,hy]

def wrong (x : Fin n → ℕ) (y : Fin n → Bool) (h : Hyp) : Finset (Fin n) :=
  univ.filter fun i => h (x i) ≠ y i

theorem cover (x : Fin n → ℕ) (y : Fin n → Bool) (w : Fin m → Fin n) (h : Hyp) :
    n ≤ m + (wrong x y h).card + (wrong x (toggle w y) h).card := by
  let a := univ.image w
  let b := wrong x y h
  let c := wrong x (toggle w y) h
  have sub : (univ : Finset (Fin n)) ⊆ a ∪ b ∪ c := by
    intro i _
    by_cases hi : i ∈ a
    · exact mem_union_left _ (mem_union_left _ hi)
    by_cases he : h (x i) = y i
    · apply mem_union_right
      have hh : i ∉ univ.image w := hi
      simp [c,wrong,toggle,he]
      simpa using hh
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,he⟩))
  have ha : a.card ≤ m := by simpa [a] using (card_image_le (s := univ) (f := w))
  calc
    n = (univ : Finset (Fin n)).card := by simp
    _ ≤ (a ∪ b ∪ c).card := card_le_card sub
    _ ≤ (a ∪ b).card + c.card := card_union_le _ _
    _ ≤ m + b.card + c.card :=
      Nat.add_le_add_right ((card_union_le a b).trans (Nat.add_le_add_right ha _)) _

def tenth (A : Machine) (x : Fin n → ℕ) (y : Fin n → Bool) (w : Fin m → Fin n) : Prop :=
  ∃ c ∈ A (draw x y w), ∃ h, Represents c h ∧ 10 * (wrong x y h).card ≤ n

open Classical in
noncomputable def score (A : Machine) (x : Fin n → ℕ) (y : Fin n → Bool)
    (w : Fin m → Fin n) : ℕ := if tenth A x y w then 1 else 0

theorem opposite (A : Machine) (x : Fin n → ℕ) (y : Fin n → Bool)
    (w : Fin m → Fin n) (hn : 2*m ≤ n) (hp : 0 < n) :
    score A x y w + score A x (toggle w y) w ≤ 1 := by
  unfold score
  split_ifs with a b b
  · obtain ⟨c,hc,h,hh,h₁⟩ := a
    obtain ⟨d,hd,g,hg,h₂⟩ := b
    rw [same_draw] at hd
    have eq := Part.mem_unique hc hd
    subst d
    have eq' := unique_hyp hh hg
    subst g
    have := cover x y w h
    omega
  all_goals omega

theorem column (A : Machine) (x : Fin n → ℕ) (w : Fin m → Fin n)
    (hn : 2*m ≤ n) (hp : 0 < n) :
    (∑ y, 2 * score A x y w) ≤ ∑ _y : Fin n → Bool, 1 := by
  have he : (∑ y, score A x (toggle w y) w) = ∑ y, score A x y w :=
    Fintype.sum_equiv (flipEquiv w) _ _ (fun _ => rfl)
  have h := sum_le_sum (s := univ) (fun y _ => opposite A x y w hn hp)
  rw [sum_add_distrib, he] at h
  simp only [two_mul, sum_add_distrib]
  exact h

/-- At one fixed training length, strict majority success at accuracy 1/10
for realizable uniform laws on 2m+1 indexed points. PAC at (10,10) suffices. -/
def Majority (H : Set Hyp) (A : Machine) (m : ℕ) : Prop :=
  ∀ (x : Fin (2*m+1) → ℕ) (y : Fin (2*m+1) → Bool),
    (∃ h ∈ H, ∀ i, h (x i) = y i) →
    (∑ _w : Fin m → Fin (2*m+1), 1) <
      ∑ w : Fin m → Fin (2*m+1), 2 * score A x y w

theorem lower {H : Set Hyp} {A : Machine} (test : Majority H A m) : FiniteVC H := by
  classical
  refine ⟨2*m, fun x => ?_⟩
  by_contra! hs
  have h := sum_lt_sum_of_nonempty univ_nonempty (fun y _ => test x y (hs y))
  rw [sum_comm, sum_comm (f := fun y w => 2 * score A x y w)] at h
  exact (not_lt_of_ge (sum_le_sum (fun w _ => column A x w (by omega) (by omega)))) h

/-- Both hypotheses about success are restrictions of ordinary realizable PAC
to finite uniform laws. No VC finiteness, rate computability or enumerable
presentation of H is assumed. -/
theorem finite_reduction {H : Set Hyp} {A : Machine} {M : ℕ → ℕ}
    (ha : Partrec A) (proper : Proper H A)
    (half : HalfTest H A M) (majority : Majority H A m) :
    ExactCriterion H ∧ REPred (Trace H) ∧
      ∃ B, Exact H B ∧ ∀ s, ∀ c ∈ B s, ∃ t, t ≠ [] ∧ c ∈ A t :=
  upgrade (lower majority) ha proper half

end Realizable
