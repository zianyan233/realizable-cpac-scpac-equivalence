module

public import Realizable.Total

@[expose] public section

/-!
A block has a marker at coordinate zero, ordinary leaves at 1 through e+1,
and further leaves corresponding to positive witnesses for a predicate P.
Each concept contains the marker and one permissible leaf.
-/
open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval evaln evaln_sound evaln_complete)

namespace Realizable.Stars

def star (e j : ℕ) : Hyp := fun x =>
  decide (x.unpair.1 = e ∧ (x.unpair.2 = 0 ∨ x.unpair.2 = j))

def Family (P : ℕ → ℕ → Prop) : Set Hyp :=
  {h | ∃ e j, 0 < j ∧ (j ≤ e+1 ∨ ∃ t, j = e+2+t ∧ P e t) ∧ h = star e j}

def query (e : ℕ) : Sample :=
  (Nat.pair e 0, true) :: (List.range (e+1)).map (fun i => (Nat.pair e (i+1),false))

open Primrec in
theorem query_prim : Primrec query :=
  list_cons.comp ((Primrec₂.natPair.comp Primrec.id (const 0)).pair (const true))
    (list_map (list_range.comp succ)
      (to₂ ((Primrec₂.natPair.comp fst (succ.comp snd)).pair (const false))))

@[simp] theorem star_eval (e j d i : ℕ) :
    star e j (Nat.pair d i) = true ↔ d = e ∧ (i = 0 ∨ i = j) := by
  simp [star]

theorem test_iff (P : ℕ → ℕ → Prop) (e : ℕ) :
    Trace (Family P) (query e) ↔ ∃ t, P e t := by
  constructor
  · rintro ⟨_,h,⟨d,j,hj,hk,rfl⟩,hf⟩
    have he : e = d := ((star_eval d j e 0).mp (hf (Nat.pair e 0,true) (by simp [query]))).1
    subst d
    rcases hk with hle | ⟨t,_,ht⟩
    · have hm : (Nat.pair e j,false) ∈ query e := by
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by simp [Nat.sub_add_cancel hj]⟩
      have hz : star e j (Nat.pair e j) = false := hf _ hm
      simp [star] at hz
    · exact ⟨t,ht⟩
  · rintro ⟨t,hp⟩
    refine ⟨by simp [query],star e (e+2+t),⟨e,e+2+t,by omega,.inr ⟨t,rfl,hp⟩,rfl⟩,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · simp [star]
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
      have hi' := List.mem_range.mp hi
      simp [star, show i+1 ≠ e+2+t by omega]

theorem rigid {P : ℕ → ℕ → Prop} {h g : Hyp} {x : ℕ} (hx : x.unpair.2 ≠ 0)
    (hh : h ∈ Family P) (hg : g ∈ Family P) (h₁ : h x = true) (h₂ : g x = true) :
    h = g := by
  obtain ⟨d,j,_,_,rfl⟩ := hh
  obtain ⟨e,k,_,_,rfl⟩ := hg
  simp [star,hx] at h₁ h₂
  rw [← h₁.1, ← h₂.1, ← h₁.2, ← h₂.2]

theorem missing (P : ℕ → ℕ → Prop) (x y : ℕ) :
    ∃ u v, ∀ h ∈ Family P, h x = u → h y = v → False := by
  by_cases hex : ∃ h ∈ Family P, h x = true ∧ h y = true
  · obtain ⟨h,hh,hx,hy⟩ := hex
    by_cases i : x.unpair.2 = 0
    · by_cases j : y.unpair.2 = 0
      · have exy : x = y := by
          obtain ⟨e,k,_,_,rfl⟩ := hh
          simp [star,i,j] at hx hy
          have he : x.unpair = y.unpair := Prod.ext (hx.trans hy.symm) (i.trans j.symm)
          exact Nat.pairEquiv.symm.injective he
        exact ⟨true,false,fun g _ a b => by rw [exy,b] at a; contradiction⟩
      · exact ⟨false,true,fun g hg a b => by rw [rigid j hg hh b hy,hx] at a; contradiction⟩
    · exact ⟨true,false,fun g hg a b => by rw [rigid i hg hh a hx,hy] at b; contradiction⟩
  · exact ⟨true,true,fun g hg a b => hex ⟨g,hg,a,b⟩⟩

theorem low_vc (P : ℕ → ℕ → Prop) : FiniteVC (Family P) := by
  refine ⟨1,fun x => ?_⟩
  obtain ⟨u,v,huv⟩ := missing P (x 0) (x 1)
  refine ⟨fun i => if i.val = 0 then u else v, fun h hh he => huv h hh ?_ ?_⟩
  · exact he 0
  · exact he 1

theorem varies (P : ℕ → ℕ → Prop) :
    ∀ b : Bool, ∃ h ∈ Family P, h (Nat.pair 0 0) = b := by
  intro b
  cases b
  · exact ⟨star 1 1, ⟨1,1,by decide, .inl (by decide),rfl⟩,by simp [star]⟩
  · exact ⟨star 0 1, ⟨0,1,by decide, .inl (by decide),rfl⟩,by simp [star]⟩

/-- The first stage at which the program encoded by e halts on zero. -/
def Stops (e t : ℕ) : Prop :=
  (evaln t (ofNat Code e) 0).isSome = true ∧
  ∀ k < t, (evaln k (ofNat Code e) 0).isSome ≠ true

theorem stops_iff (c : Code) : (∃ t, Stops (encode c) t) ↔ (eval c 0).Dom := by
  simp only [Stops, ofNat_encode]
  constructor
  · rintro ⟨t,ht,_⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp ht
    exact (evaln_sound (x := x) (k := t) (c := c) (n := 0) hx).1
  · intro hd
    obtain ⟨x,hx⟩ := Part.dom_iff_mem.mp hd
    obtain ⟨k,hk⟩ := evaln_complete.mp hx
    have h : ∃ t, (evaln t c 0).isSome = true :=
      ⟨k, Option.isSome_iff_exists.mpr ⟨x,hk⟩⟩
    exact ⟨Nat.find h,Nat.find_spec h,fun _ hi => Nat.find_min h hi⟩

theorem hard_trace : ¬ ComputablePred (Trace (Family Stops)) := by
  intro h
  classical
  have hc : ComputablePred (fun c : Code => Trace (Family Stops) (query (encode c))) :=
    (h.decide.comp (query_prim.to_comp.comp Computable.encode)).computablePred
  exact ComputablePred.halting_problem 0 (hc.of_eq fun c => (test_iff _ _).trans (stops_iff c))

theorem no_total_rate (A : Sample → Code) (M : ℕ → ℕ)
    (ha : Computable A) (hp : ∀ t, ∃ h ∈ Family Stops, Represents (A t) h)
    (ht : HalfTest (Family Stops) (fun t => Part.some (A t)) M) :
    ¬ Computable M :=
  fun hm => hard_trace (decision ha hp hm ht)

end Realizable.Stars
