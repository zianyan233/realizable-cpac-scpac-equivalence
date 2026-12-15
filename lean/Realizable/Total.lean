module

public import Realizable.Empirical

@[expose] public section

/-!
For a total proper learner and a computable bound we can do finite exhaustive
resampling, including on inconsistent inputs. This decides realizability.
-/
open Nat.Partrec (Code)
open Encodable

namespace Realizable

open Computable in
private theorem map_total {α β γ : Type} [Primcodable α] [Primcodable β]
    [Primcodable γ] [Inhabited β] {l : α → List β} {f : α → β → γ}
    (hl : Computable l) (hf : Computable₂ f) :
    Computable (fun a => (l a).map (f a)) := by
  let step (a : α) (p : ℕ × List γ) :=
    p.2 ++ [f a ((l a).getD p.1 default)]
  have comp : Computable₂ step :=
    list_concat.comp (snd.comp snd)
      (hf.comp fst ((Primrec.list_getD default).to_comp.comp (hl.comp fst) (fst.comp snd)))
  apply (Computable.nat_rec (list_length.comp hl) (const []) comp).of_eq
  intro a
  have aux (n : ℕ) (hn : n ≤ (l a).length) :
      Nat.rec (motive := fun _ => List γ) [] (fun i v => step a (i,v)) n =
        ((l a).take n).map (f a) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have lt : n < (l a).length := hn
      rw [List.take_succ_eq_append_getElem lt, List.map_append]
      change step a (n, Nat.rec (motive := fun _ => List γ) [] (fun i v => step a (i,v)) n) = _
      rw [ih (Nat.le_of_lt lt)]
      simp [step, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
  simpa using aux (l a).length le_rfl

def answers (g : Sample → Hyp) (s t : Sample) : Bool :=
  decide (s.map (fun z => g t z.1) = s.map Prod.snd)

theorem answers_iff (g : Sample → Hyp) (s t : Sample) :
    answers g s t = true ↔ Fits (g t) s := by
  simp only [answers, decide_eq_true_eq, Fits]
  induction s with
  | nil => simp
  | cons z s ih => simp [ih]

open Computable in
theorem answers_comp {g : Sample → Hyp} (hg : Computable₂ g) :
    Computable₂ (answers g) := by
  have h₁ : Computable fun p : Sample × Sample => p.1.map (fun z => g p.2 z.1) :=
    map_total (f := fun (p : Sample × Sample) (z : Point) => g p.2 z.1) fst
      (hg.comp (snd.comp fst) (fst.comp snd))
  have h₂ : Computable fun p : Sample × Sample => p.1.map Prod.snd :=
    map_total (f := fun (_ : Sample × Sample) (z : Point) => z.2) fst (snd.comp snd)
  exact Primrec.eq.decide.to_comp.comp h₁ h₂

open Computable in
theorem decision {H : Set Hyp} {A : Sample → Code} {M : ℕ → ℕ}
    (ha : Computable A) (proper : ∀ t, ∃ h ∈ H, Represents (A t) h)
    (hm : Computable M) (test : HalfTest H (fun t => Part.some (A t)) M) :
    ComputablePred (Trace H) := by
  choose g hg hr using proper
  have cg : Computable₂ g := by
    apply Computable₂.mk
    apply Computable.encode_iff.mp
    exact (Nat.Partrec.Code.eval_part.comp (ha.comp fst) snd).of_eq_tot
      (fun p => hr p.1 p.2)
  let n (s : Sample) := M (s.length+1) + 1
  have cn : Computable n := succ.comp (hm.comp (succ.comp list_length))
  let hits (s : Sample) := (words s (n s)).map (answers g s)
  have ch : Computable hits :=
    map_total (words_prim.to_comp.comp Computable.id cn) (answers_comp cg)
  have ph : PrimrecPred (fun v : List Bool => ∃ b ∈ v, b = true) :=
    (Primrec.eq.comp Primrec.id (Primrec.const true)).exists_mem_list
  classical
  have cp : ComputablePred fun s => ∃ b ∈ hits s, b = true :=
    (ph.decide.to_comp.comp ch).computablePred
  apply cp.of_eq
  intro s
  constructor
  · rintro ⟨_,hb,rfl⟩
    obtain ⟨t,hw,hd⟩ := List.mem_map.mp hb
    have hne : s ≠ [] := by
      intro h
      subst s
      have : 0 < (words [] (n [])).length := List.length_pos_of_mem hw
      rw [words_length] at this
      simp [n] at this
    exact ⟨hne,g t,hg t,(answers_iff _ _ _).mp hd⟩
  · intro hs
    obtain ⟨t,hw,_,c,hc,h,hrep,hfit⟩ :=
      hit test s hs (n s) (Nat.succ_pos _) (Nat.le_succ _)
    have eq : c = A t := Part.mem_some_iff.mp hc
    subst c
    have hh := unique_hyp hrep (hr t)
    subst h
    exact ⟨true,List.mem_map.mpr ⟨t,hw,(answers_iff _ _ _).mpr hfit⟩,rfl⟩

end Realizable
