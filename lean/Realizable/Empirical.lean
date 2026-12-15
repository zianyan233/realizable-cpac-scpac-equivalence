module

public import Realizable.Search

@[expose] public section

/-!
Empirical distributions, including multiplicities. Counting the good words
gives the PAC test at confidence 1/2 with all denominators cleared.
-/
open Nat.Partrec (Code)

namespace Realizable

def extend (s : Sample) (v : List Sample) : List Sample :=
  s.flatMap fun z => v.map fun t => z :: t

def words (s : Sample) (m : ℕ) : List Sample :=
  Nat.rec (motive := fun _ => List Sample) [[]] (fun _ v => extend s v) m

open Primrec in
theorem words_prim : Primrec₂ words := by
  have he : Primrec₂ extend := by
    apply Primrec₂.mk
    exact list_flatMap fst (to₂ (list_map (snd.comp fst)
      (to₂ (list_cons.comp (snd.comp fst) snd))))
  exact nat_rec (const [[]]) (to₂ (he.comp fst (snd.comp snd)))

theorem extend_length (s : Sample) (v : List Sample) :
    (extend s v).length = s.length * v.length := by
  induction s with
  | nil => simp [extend]
  | cons z s ih =>
    change (v.map (List.cons z) ++ extend s v).length = _
    simp [ih, Nat.add_mul, Nat.add_comm]

theorem words_length (s : Sample) (m : ℕ) : (words s m).length = s.length ^ m := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    change (extend s (words s m)).length = _
    rw [extend_length, ih, pow_succ, Nat.mul_comm]

theorem word_size {s t : Sample} {m : ℕ} (h : t ∈ words s m) : t.length = m := by
  induction m generalizing t with
  | zero => simp [words] at h; simp [h]
  | succ m ih =>
    change t ∈ extend s (words s m) at h
    obtain ⟨z,_,u,hu,rfl⟩ : ∃ z ∈ s, ∃ u ∈ words s m, z :: u = t := by
      simpa only [extend, List.mem_flatMap, List.mem_map] using h
    exact congrArg Nat.succ (ih hu)

def errors (h : Hyp) (s : Sample) : ℕ :=
  (s.filter fun z => decide (h z.1 ≠ z.2)).length

theorem zero_iff (h : Hyp) (s : Sample) : errors h s = 0 ↔ Fits h s := by
  simp [errors, List.filter_eq_nil_iff, Fits]

theorem gap {h : Hyp} {s : Sample}
    (hgood : (s.length + 1) * errors h s ≤ s.length) : Fits h s := by
  apply (zero_iff _ _).mp
  by_contra hn
  have : s.length + 1 ≤ (s.length + 1) * errors h s :=
    Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hn)
  exact (Nat.not_succ_le_self _) (this.trans hgood)

def Good (A : Machine) (s : Sample) (a : ℕ) (t : Sample) : Prop :=
  ∃ c ∈ A t, ∃ h, Represents c h ∧ a * errors h s ≤ s.length

open Classical in
noncomputable def successes (A : Machine) (s : Sample) (a m : ℕ) : List Sample :=
  (words s m).filter (fun t => decide (Good A s a t))

/-- A consequence of the PAC inequalities. M(a) is the bound at (a,2).
No effectiveness or monotonicity assumption on M occurs here. -/
def HalfTest (H : Set Hyp) (A : Machine) (M : ℕ → ℕ) : Prop :=
  ∀ s, Trace H s → ∀ a, 0 < a → ∀ m, 0 < m → M a ≤ m →
    (words s m).length ≤ 2 * (successes A s a m).length

theorem hit {H : Set Hyp} {A : Machine} {M : ℕ → ℕ}
    (ha : HalfTest H A M) (s : Sample) (hs : Trace H s)
    (m : ℕ) (hm : 0 < m) (hM : M (s.length + 1) ≤ m) :
    ∃ t ∈ words s m, t ≠ [] ∧ ∃ c ∈ A t, ∃ h, Represents c h ∧ Fits h s := by
  have hpos : 0 < (words s m).length := by
    rw [words_length]
    exact Nat.pow_pos (List.length_pos_iff.mpr hs.1)
  have hcount := ha s hs (s.length + 1) (Nat.succ_pos _) m hm hM
  have hne : (successes A s (s.length + 1) m) ≠ [] := by
    intro hn
    rw [hn, List.length_nil, Nat.mul_zero] at hcount
    exact Nat.not_lt_of_le hcount hpos
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨hw,hgood⟩ : t ∈ words s m ∧ Good A s (s.length + 1) t := by
    simpa [successes] using ht
  obtain ⟨c,hc,h,hr,he⟩ := hgood
  exact ⟨t,hw,List.length_pos_iff.mp ((word_size hw).symm ▸ hm),c,hc,h,hr,gap he⟩

/-- The VC finiteness predicate from Definition 3, with tuples indexed from zero. -/
def FiniteVC (H : Set Hyp) : Prop :=
  ∃ d : ℕ, ∀ x : Fin (d+1) → ℕ, ∃ y : Fin (d+1) → Bool,
    ∀ h ∈ H, ¬ (∀ i, h (x i) = y i)

/-- The right side of the realizable ERM criterion in Corollary 15(3),
strengthened to a learner with exactly the realizable domain. -/
def ExactCriterion (H : Set Hyp) : Prop :=
  FiniteVC H ∧ ∃ B, Exact H B

theorem upgrade {H : Set Hyp} {A : Machine} {M : ℕ → ℕ}
    (finite : FiniteVC H) (ha : Partrec A) (proper : Proper H A) (test : HalfTest H A M) :
    ExactCriterion H ∧ REPred (Trace H) ∧
      ∃ B, Exact H B ∧ ∀ s, ∀ c ∈ B s, ∃ t, t ≠ [] ∧ c ∈ A t := by
  have hd : Dense H A := by
    intro s hs
    obtain ⟨t,_,ht,h⟩ := hit test s hs (M (s.length+1) + 1) (Nat.succ_pos _) (Nat.le_succ _)
    exact ⟨t,ht,h⟩
  obtain ⟨B,hb,sub⟩ := compile ha proper hd
  exact ⟨⟨finite,B,hb⟩,hb.1.dom_re.of_eq hb.2.1,B,hb,sub⟩

end Realizable
