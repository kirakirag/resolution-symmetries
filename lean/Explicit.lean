import Ancestry
import Semantics

/- Make all input availability requirements explicit. Every non-axiom line has all
   input clauses as earlier lines. Proof lists are newest first, so trim off all
   lines after the contradiction. The extra cost is at most the input count. -/
namespace Review
open StaticProjection
variable {L : Type}

def atom (A : Clause L) : Entry L := ⟨fun B => B = A,A⟩

inductive Shown (g : Bool) (d : Cut L) (F : Family L) (R : Perm d → Prop) :
    List (Entry L) → Prop
  | nil : Shown g d F R []
  | load {p A} : Shown g d F R p → F A → Shown g d F R (atom A :: p)
  | step {p e} : Shown g d F R p → (∀ A, F A → atom A ∈ p) →
      TrackedStep g d F R p e → Shown g d F R (e :: p)

variable {g : Bool} {d : Cut L} {F : Family L} {R : Perm d → Prop}
    {p q : List (Entry L)} {e : Entry L}

theorem Shown.tracked (h : Shown g d F R p) : Tracked g d F R p := by
  induction h with
  | nil => exact .nil
  | load _ a ih => exact .push ih (.input _ _ rfl (by rintro _ rfl; exact a))
  | step _ _ r ih => exact .push ih r

theorem Shown.real (h : Shown g d F R p) : Valid d F R p := h.tracked.forget

theorem extra (s : TrackedStep g d F R p e) (q : List (Entry L)) :
    TrackedStep g d F R (p ++ q) e := by
  cases s with
  | input _ _ a b => exact .input _ _ a b
  | cut i j x G a b pv u v w =>
      exact .cut i j x G (List.mem_append_left _ a) (List.mem_append_left _ b) pv u v w
  | copy i σ G a b c e f t => exact .copy i σ G (List.mem_append_left _ a) b c e f t

theorem loadAll (cs : List (Clause L)) (cover : ∀ C, F C → C ∈ cs) :
    ∃ q, Shown g d F R q ∧ (∀ C, F C → atom C ∈ q) ∧ q.length ≤ cs.length := by
  classical
  let xs := cs.filter (fun C => decide (F C))
  have ok : ∀ C ∈ xs, F C := by simp [xs]
  have init : ∀ l : List (Clause L), (∀ C ∈ l, F C) → Shown g d F R (l.map atom) := by
    intro l
    induction l with
    | nil => intro _; exact .nil
    | cons h t ih =>
      intro m
      exact .load (ih (fun C z => m C (List.mem_cons_of_mem _ z))) (m h List.mem_cons_self)
  refine ⟨_,init xs ok,?_,?_⟩
  · intro C hC
    exact List.mem_map.mpr ⟨C, by simp only [xs,List.mem_filter]; exact ⟨cover C hC,decide_eq_true hC⟩,rfl⟩
  · rw [List.length_map]
    exact List.length_filter_le _ cs

theorem appendReady (t : Tracked g d F R p) (h : Shown g d F R q)
    (ready : ∀ C, F C → atom C ∈ q) : Shown g d F R (p ++ q) := by
  induction t with
  | nil => exact h
  | push _ s ih => exact .step ih (fun C f => List.mem_append_right _ (ready C f)) (extra s q)

theorem truncate (t : Tracked g d F R p) (m : e ∈ p) :
    ∃ rest, Tracked g d F R (e :: rest) ∧ (e :: rest).length ≤ p.length := by
  induction t with
  | nil => simp at m
  | push old st ih =>
    rcases List.mem_cons.mp m with h | h
    · subst e; exact ⟨_, .push old st, Nat.le_refl _⟩
    · obtain ⟨rest,w,k⟩ := ih h
      exact ⟨rest,w,Nat.le_trans k (by simp)⟩

def Short (g : Bool) (d : Cut L) (F : Family L) (R : Perm d → Prop) (b : Nat) :=
  ∃ (e : Entry L) (p : List (Entry L)), Shown g d F R (e :: p) ∧
    e.out = empty ∧ (e :: p).length ≤ b

theorem expose {b : Nat} {cs : List (Clause L)} (t : Tracked g d F R p)
    (m : Refutes p) (cover : ∀ C, F C → C ∈ cs)
    (budget : p.length + cs.length ≤ b) : Short g d F R b := by
  obtain ⟨e,he,eq⟩ := m
  obtain ⟨rest,t',l⟩ := truncate t he
  obtain ⟨q,h,r,len⟩ := loadAll (g := g) (d := d) (R := R) cs cover
  exact ⟨e,rest ++ q,appendReady t' h r,eq,by
    simp only [List.length_cons, List.length_append] at *; omega⟩

theorem Short.ordinary {b : Nat} (h : Short g d F R b) : Derives d F empty := by
  obtain ⟨e,p,v,eq,_⟩ := h
  exact refutation v.real ⟨e,List.mem_cons_self,eq⟩

#print axioms expose
#print axioms Short.ordinary
end Review
