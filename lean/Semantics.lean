import Ancestry
import Lift

/- Independent checks on the proof-system semantics. Every recorded line, including a
   copy, can be unfolded into ordinary resolution from its declared input support.
   No size bound is asserted for this unfolding. -/
namespace Review
open StaticProjection OneMore

variable {L : Type}
inductive Derives (d : Cut L) (F : Family L) : Clause L → Prop
  | leaf {C} : F C → Derives d F C
  | cut {A B x} : Derives d F A → Derives d F B → Pivot d A B x →
      Derives d F (resolve d A B x)

variable {d : Cut L} {F G : Family L} {C : Clause L} {R : Perm d → Prop}

theorem Derives.weakenInputs (h : Derives d F C) (sub : Sub F G) : Derives d G C := by
  induction h with
  | leaf f => exact .leaf (sub _ f)
  | cut _ _ pv a b => exact .cut a b pv

theorem Derives.map (h : Derives d F C) (s : Perm d) :
    Derives d (image s F) (rename s C) := by
  induction h with
  | leaf f => exact .leaf ⟨_, f, rfl⟩
  | cut _ _ pv a b =>
    rw [renameResolve]
    exact .cut a b (renamedPivot s pv)

theorem unpack {p : List (Entry L)} (h : Valid d F R p) :
    ∀ e ∈ p, Sub e.src F ∧ Derives d e.src e.out := by
  induction h with
  | nil => simp
  | push _ r ih =>
    intro e mem
    rcases List.mem_cons.mp mem with rfl | old
    · cases r with
      | input _ _ a b => exact ⟨b, .leaf a⟩
      | cut i j _ _ a b pv si sj sub =>
        exact ⟨sub, .cut (((ih i a).2).weakenInputs si) (((ih j b).2).weakenInputs sj) pv⟩
      | copy i s _ a _ sub eq => exact ⟨eq, (((ih i a).2).map s).weakenInputs sub⟩
    · exact ih e old

def Refutes (p : List (Entry L)) := ∃ e ∈ p, e.out = empty

theorem refutation {p : List (Entry L)} (h : Valid d F R p) (e : Refutes p) :
    Derives d F empty := by
  obtain ⟨i,m,u⟩ := e
  obtain ⟨sub,a⟩ := unpack h i m
  rw [← u]
  exact a.weakenInputs sub

/-- A proof tree yields a sequence with fresh lines placed ahead of the old list.
    Lists store the latest line first. There are no copies. -/
theorem Derives.list (h : Derives d F C) (p : List (Entry L)) (hp : Valid d F R p) :
    ∃ q, Valid d F R q ∧ (∀ i ∈ p, i ∈ q) ∧ (⟨F,C⟩ : Entry L) ∈ q := by
  induction h generalizing p with
  | @leaf A hA =>
    exact ⟨⟨F,A⟩ :: p, .push hp (.input _ _ hA (fun _ x => x)),
       fun _ m => List.mem_cons_of_mem _ m, List.mem_cons_self⟩
  | @cut A B x _ _ pv a b =>
    obtain ⟨q,hq,pq,ma⟩ := a p hp
    obtain ⟨r,hr,qr,mb⟩ := b q hq
    exact ⟨⟨F,resolve d A B x⟩::r,
      .push hr (.cut ⟨F,A⟩ ⟨F,B⟩ x F (qr _ ma) mb pv
        (fun _ h => h) (fun _ h => h) (fun _ h => h)),
      fun _ m => List.mem_cons_of_mem _ (qr _ (pq _ m)), List.mem_cons_self⟩

theorem noVacuity (h : Derives d F empty) (rule : Perm d → Prop) :
    ∃ p, Valid d F rule p ∧ Refutes p := by
  obtain ⟨q,hq,_,mem⟩ := h.list [] (R := rule) .nil
  exact ⟨q,hq,_,mem,rfl⟩

/-- Every literal in a derived line occurs with that same sign in an input premise. -/
theorem provenance (h : Derives d F C) : ∀ l, C l → ∃ A, F A ∧ A l := by
  induction h with
  | leaf a => exact fun _ hl => ⟨_,a,hl⟩
  | cut _ _ _ a b =>
    rintro l (⟨h,_⟩ | ⟨h,_⟩)
    · exact a l h
    · exact b l h

def Sat (v : Var → Bool) (C : Clause Lit) := ∃ l, C l ∧ v l.1 = l.2
def Unsat (H : Family Lit) := ¬ ∃ v, ∀ C, H C → Sat v C

theorem semantic {H : Family Lit} {A : Clause Lit} (h : Derives baseCut H A)
    (v : Var → Bool) (ok : ∀ C, H C → Sat v C) : Sat v A := by
  induction h with
  | leaf f => exact ok _ f
  | @cut X Y p _ _ _ a b =>
    obtain ⟨l,hl,t⟩ := a
    obtain ⟨r,hr,u⟩ := b
    by_cases lhs : l = p
    · by_cases rhs : r = baseCut.neg p
      · subst l; subst r
        change v p.1 = !p.2 at u
        rw [t] at u
        cases e : p.2 <;> simp [e] at u
      · exact ⟨r,.inr ⟨hr,rhs⟩,u⟩
    · exact ⟨l,.inl ⟨hl,lhs⟩,t⟩

theorem sound {H : Family Lit} (h : Derives baseCut H empty) : Unsat H := by
  rintro ⟨v,hv⟩
  obtain ⟨_,f,_⟩ := semantic h v hv
  exact f

#print axioms unpack
#print axioms noVacuity
#print axioms sound
end Review
