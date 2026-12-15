module

public import Mathlib.Computability.Halting

@[expose] public section

/-!
A uniform search on *programs*. The input learner need not be total. A certificate
records a training word, an output code and enough time for two finite simulations.
We never assume a computable enumeration of the hypothesis class.
-/
open Encodable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln evaln_mono evaln_sound evaln_complete primrec_evaln)

namespace Realizable

abbrev Point := ℕ × Bool
abbrev Sample := List Point
abbrev Hyp := ℕ → Bool
abbrev Machine := Sample →. Code

def Fits (h : Hyp) (s : Sample) : Prop := ∀ z ∈ s, h z.1 = z.2

def Trace (H : Set Hyp) (s : Sample) : Prop :=
  s ≠ [] ∧ ∃ h ∈ H, Fits h s

def Represents (c : Code) (h : Hyp) : Prop := ∀ x, encode (h x) ∈ eval c x

def Proper (H : Set Hyp) (A : Machine) : Prop :=
  ∀ t, t ≠ [] → ∀ c ∈ A t, ∃ h ∈ H, Represents c h

def Exact (H : Set Hyp) (B : Machine) : Prop :=
  Partrec B ∧ (∀ s, (B s).Dom ↔ Trace H s) ∧
    ∀ s, ∀ c ∈ B s, ∃ h ∈ H, Represents c h ∧ Fits h s

def Dense (H : Set Hyp) (A : Machine) : Prop :=
  ∀ s, Trace H s → ∃ t, t ≠ [] ∧ ∃ c ∈ A t, ∃ h, Represents c h ∧ Fits h s

theorem unique_hyp {c : Code} {h g : Hyp}
    (hh : Represents c h) (hg : Represents c g) : h = g :=
  funext fun x => encode_injective (Part.mem_unique (hh x) (hg x))

theorem coded {A : Machine} (ha : Partrec A) :
    ∃ p : Code, ∀ t c, encode c ∈ eval p (encode t) ↔ c ∈ A t := by
  obtain ⟨p, hp⟩ := Nat.Partrec.Code.exists_code.mp ha
  refine ⟨p, fun t c => ?_⟩
  rw [hp]
  simp [encodek, Part.mem_map_iff]

/-- Uniform time bound for the finitely many required evaluations. -/
theorem common_fuel {s : Sample} {c : Code}
    (hc : ∀ z ∈ s, encode z.2 ∈ eval c z.1) :
    ∃ k, ∀ z ∈ s, evaln k c z.1 = some (encode z.2) := by
  induction s with
  | nil => exact ⟨0, by simp⟩
  | cons z s ih =>
    obtain ⟨k, hk⟩ := ih (fun y hy => hc y (List.mem_cons_of_mem _ hy))
    obtain ⟨l, hl⟩ := evaln_complete.mp (hc z (by simp))
    refine ⟨max k l, fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact evaln_mono (Nat.le_max_right _ _) hl
    · exact evaln_mono (Nat.le_max_left _ _) (hk y hy)

abbrev Ticket := Sample × Code × ℕ × ℕ

def readTicket (n : ℕ) : Ticket :=
  (decode (α := Ticket) n).getD ([], .zero, 0, 0)

def Valid (p : Code) (s : Sample) (w : Ticket) : Prop :=
  s ≠ [] ∧ w.1 ≠ [] ∧
  evaln w.2.2.1 p (encode w.1) = some (encode w.2.1) ∧
  ∀ z ∈ s, evaln w.2.2.2 w.2.1 z.1 = some (encode z.2)

private theorem checked : PrimrecRel fun (z : Point) (u : ℕ × Code) =>
    evaln u.1 u.2 z.1 = some (encode z.2) :=
  Primrec.eq.comp
    (primrec_evaln.comp (Primrec.snd.pair (Primrec.fst.comp Primrec.fst)))
    (Primrec.option_some.comp (Primrec.encode.comp (Primrec.snd.comp Primrec.fst)))

open Primrec in
theorem valid_prim : PrimrecRel (fun (a : Code × Sample) => Valid a.1 a.2) := by
  have ht : Primrec fun a : (Code × Sample) × Ticket => a.2.1 := fst.comp snd
  have hc : Primrec fun a : (Code × Sample) × Ticket => a.2.2.1 := fst.comp (snd.comp snd)
  have hk : Primrec fun a : (Code × Sample) × Ticket => a.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hl : Primrec fun a : (Code × Sample) × Ticket => a.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  exact PrimrecPred.and (Primrec.eq.comp (snd.comp fst) (const [])).not <|
    PrimrecPred.and (Primrec.eq.comp ht (const [])).not <|
    PrimrecPred.and (Primrec.eq.comp
      (primrec_evaln.comp ((hk.pair (fst.comp fst)).pair (Primrec.encode.comp ht)))
      (option_some.comp (Primrec.encode.comp hc)))
      (checked.forall_mem_list.comp (snd.comp fst) (hl.pair hc))

open Classical in
noncomputable def tryAt (p : Code) (s : Sample) (n : ℕ) : Option Code :=
  if Valid p s (readTicket n) then some (readTicket n).2.1 else none

noncomputable def select (p : Code) (s : Sample) : Part Code :=
  Nat.rfindOpt (tryAt p s)

open Primrec Classical in
theorem select_uniform : Partrec₂ select := by
  have hw : Primrec fun a : (Code × Sample) × ℕ => readTicket a.2 :=
    option_getD.comp (Primrec.decode.comp snd) (const _)
  have h : Primrec₂ (fun a : Code × Sample => tryAt a.1 a.2) :=
    Primrec.ite (valid_prim.comp fst hw)
      (option_some.comp (fst.comp (snd.comp hw))) (const none)
  exact Partrec.rfindOpt h.to_comp

theorem select_partrec (p : Code) : Partrec (select p) :=
  select_uniform.comp (Computable.const p) Computable.id

/-- The program transformation is total computable, even for indices
that do not satisfy the learning promise. -/
theorem translator : ∃ F : Code → Code, Computable F ∧
    ∀ p s c, encode c ∈ eval (F p) (encode s) ↔ c ∈ select p s := by
  obtain ⟨q,hq⟩ := Nat.Partrec.Code.exists_code.mp select_uniform
  obtain ⟨f,hf,hs⟩ := Nat.Partrec.Code.smn
  refine ⟨fun p => f q (encode p), hf.comp (Computable.const q) Computable.encode, ?_⟩
  intro p s c
  rw [hs, ← encode_prod_val, hq]
  simp [encodek, Part.mem_map_iff]

theorem search_dom (p : Code) (s : Sample) :
    (select p s).Dom ↔ ∃ w, Valid p s w := by
  rw [select, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n,c,hn⟩
    refine ⟨readTicket n, ?_⟩
    by_contra h
    simp [tryAt, h] at hn
  · rintro ⟨w,hw⟩
    refine ⟨encode w, w.2.1, ?_⟩
    have he : readTicket (encode w) = w := by simp [readTicket, encodek]
    simp [tryAt, he, hw]

theorem select_sound {A : Machine} {p : Code}
    (hp : ∀ t c, encode c ∈ eval p (encode t) ↔ c ∈ A t)
    {s : Sample} {c : Code} (h : c ∈ select p s) :
    s ≠ [] ∧ (∃ t, t ≠ [] ∧ c ∈ A t) ∧ ∀ z ∈ s, encode z.2 ∈ eval c z.1 := by
  obtain ⟨n,hn⟩ := Nat.rfindOpt_spec h
  by_cases hw : Valid p s (readTicket n)
  · simp [tryAt, hw] at hn
    subst c
    exact ⟨hw.1, ⟨_, hw.2.1, (hp _ _).mp (evaln_sound hw.2.2.1)⟩,
      fun z hz => evaln_sound (hw.2.2.2 z hz)⟩
  · simp [tryAt, hw] at hn

theorem compile_index {A : Machine} {H : Set Hyp} {p : Code}
    (hp : ∀ t c, encode c ∈ eval p (encode t) ↔ c ∈ A t)
    (proper : Proper H A) (dense : Dense H A) :
    Exact H (select p) ∧ ∀ s, ∀ c ∈ select p s, ∃ t, t ≠ [] ∧ c ∈ A t := by
  have sound : ∀ s, ∀ c ∈ select p s, s ≠ [] ∧ ∃ h ∈ H, Represents c h ∧ Fits h s := by
    intro s c hc
    obtain ⟨hs, ⟨t,ht,hct⟩, he⟩ := select_sound hp hc
    obtain ⟨h,hh,hr⟩ := proper t ht c hct
    exact ⟨hs,h,hh,hr,fun z hz => encode_injective (Part.mem_unique (hr _) (he z hz))⟩
  refine ⟨⟨select_partrec p, ?_, fun s c hc => (sound s c hc).2⟩,
    fun _ _ hc => (select_sound hp hc).2.1⟩
  intro s
  constructor
  · intro hd
    obtain ⟨hs,h,hh,_,hf⟩ := sound s _ (Part.get_mem hd)
    exact ⟨hs,h,hh,hf⟩
  · intro hs
    obtain ⟨t,ht,c,hc,h,hr,hf⟩ := dense s hs
    obtain ⟨k,hk⟩ := evaln_complete.mp ((hp _ _).mpr hc)
    obtain ⟨l,hl⟩ := common_fuel (s := s) (c := c) fun z hz => by
      rw [← hf z hz]
      exact hr _
    exact (search_dom _ _).mpr ⟨(t,c,k,l),hs.1,ht,hk,hl⟩

theorem compile {A : Machine} {H : Set Hyp}
    (ha : Partrec A) (proper : Proper H A) (dense : Dense H A) :
    ∃ B, Exact H B ∧ ∀ s, ∀ c ∈ B s, ∃ t, t ≠ [] ∧ c ∈ A t := by
  obtain ⟨p,hp⟩ := coded ha
  exact ⟨select p,compile_index hp proper dense⟩

end Realizable
