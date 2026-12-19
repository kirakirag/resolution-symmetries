import Std

/-!
Length preservation under projection of static symmetry proofs.
This file is self-contained with Lean 4's standard library. The main theorem
is StaticProjection.projected_length. A proof is stored newest line first.
A step records its input support. Local symmetry can use the image support
as its new support. Supersets of the actual premises are allowed.
-/

namespace StaticProjection

abbrev Clause (L : Type) := L → Prop
abbrev Family (L : Type) := Clause L → Prop
variable {L : Type}

def Sub {α : Type} (P Q : α → Prop) : Prop := ∀ x, P x → Q x
def empty : Clause L := fun _ => False

/-- Kept literals, and literals made true on the other variables. -/
structure Cut (L : Type) where
  neg : L → L
  inv : ∀ x, neg (neg x) = x
  keep : L → Prop
  yes : L → Prop
  closed : ∀ x, keep (neg x) ↔ keep x
  free : ∀ x, keep x → ¬ yes x
  total : ∀ x, ¬keep x → yes x ∨ yes (neg x)
  consistent : ∀ x, yes x → ¬yes (neg x)

variable (d : Cut L)

def project (A : Clause L) : Clause L := fun x => d.keep x ∧ A x
def active (A : Clause L) : Prop := ∀ x, A x → ¬ d.yes x
def restricted (F : Family L) : Family L :=
  fun B => ∃ A, F A ∧ active d A ∧ B = project d A

def resolve (A B : Clause L) (p : L) : Clause L :=
  fun x => (A x ∧ x ≠ p) ∨ (B x ∧ x ≠ d.neg p)

/-- The pivot is the unique complementary pair across the parents. -/
structure Pivot (A B : Clause L) (p : L) : Prop where
  left : A p
  right : B (d.neg p)
  unique : ∀ x, A x → B (d.neg x) → x = p

structure Perm where
  f : L → L
  g : L → L
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x
  sign : ∀ x, g (d.neg x) = d.neg (g x)

variable {d}
def rename (s : Perm d) (A : Clause L) : Clause L := fun x => A (s.g x)
def image (s : Perm d) (Γ : Family L) : Family L :=
  fun B => ∃ A, Γ A ∧ B = rename s A

theorem renamedPivot {A B : Clause L} {p : L} (s : Perm d) (u : Pivot d A B p) :
    Pivot d (rename s A) (rename s B) (s.f p) := by
  constructor
  · simpa only [rename, s.gf] using u.left
  · simpa only [rename, s.sign, s.gf] using u.right
  · intro x h j
    have eq := u.unique (s.g x) h (by simpa only [rename, s.sign] using j)
    exact (s.fg x).symm.trans (congrArg s.f eq)

theorem renameResolve (s : Perm d) (A B : Clause L) (p : L) :
    rename s (resolve d A B p) = resolve d (rename s A) (rename s B) (s.f p) := by
  have equiv (x y : L) : s.g x = y ↔ x = s.f y :=
    ⟨fun h => (s.fg x).symm.trans (congrArg s.f h), fun h => h ▸ s.gf y⟩
  have eq : d.neg (s.f p) = s.f (d.neg p) :=
    (equiv _ _).mp (by rw [s.sign, s.gf])
  funext x
  simp only [rename, resolve, ne_eq, equiv, eq]

theorem agree {A B : Clause L} (eq : project d A = project d B)
    {x : L} (k : d.keep x) : A x ↔ B x := by
  have h := congrFun eq x
  simpa only [project, k, true_and, eq_iff_iff] using h

/-- The nontrivial point: no assumption that a permutation preserves the
set of kept variables, or that its pivot stays in the same part. -/
theorem projectResolve {A B C D : Clause L} {p q : L}
    (u : Pivot d A B p) (v : Pivot d C D q)
    (a : project d A = project d C) (b : project d B = project d D) :
    project d (resolve d A B p) = project d (resolve d C D q) := by
  have peq (k : d.keep p) : p = q :=
    v.unique p ((agree a k).mp u.left) ((agree b ((d.closed p).mpr k)).mp u.right)
  have qeq (k : d.keep q) : q = p :=
    u.unique q ((agree a k).mpr v.left) ((agree b ((d.closed q).mpr k)).mpr v.right)
  funext x
  by_cases k : d.keep x
  · have e : x = p ↔ x = q := by
      constructor
      · rintro rfl
        exact peq k
      · rintro rfl
        exact qeq k
    have f : x = d.neg p ↔ x = d.neg q := by
      constructor
      · rintro rfl
        exact congrArg d.neg (peq ((d.closed p).mp k))
      · rintro rfl
        exact congrArg d.neg (qeq ((d.closed q).mp k))
    simp only [project, resolve, ne_eq, e, f, agree a k, agree b k]
  · simp [project, k]

/-- Every node of an ordinary unfolding projects to a member of pool. -/
inductive Tree (d : Cut L) (Γ : Family L) (pool : List (Clause L)) : Clause L → Prop
  | leaf {A} : Γ A → project d A ∈ pool → Tree d Γ pool A
  | node {A B p} : Pivot d A B p → Tree d Γ pool A → Tree d Γ pool B →
      project d (resolve d A B p) ∈ pool → Tree d Γ pool (resolve d A B p)

variable {Γ Δ : Family L} {pool : List (Clause L)} {A B : Clause L}

theorem Tree.root (h : Tree d Γ pool A) : project d A ∈ pool := by
  cases h with
  | leaf _ h => exact h
  | node _ _ _ h => exact h

theorem Tree.weaken (h : Tree d Γ pool A) {larger : List (Clause L)}
    (incl : Sub Γ Δ) (more : ∀ C ∈ pool, C ∈ larger) :
    Tree d Δ larger A := by
  induction h with
  | leaf e a => exact .leaf (incl _ e) (more _ a)
  | node u _ _ h i j => exact .node u i j (more _ h)

theorem Tree.copy (h : Tree d Γ pool A) (s : Perm d)
    (fix : ∀ C, Γ C → project d C = project d (rename s C)) :
    project d A = project d (rename s A) ∧ Tree d (image s Γ) pool (rename s A) := by
  induction h with
  | @leaf A e a =>
    exact ⟨fix _ e, .leaf ⟨A, e, rfl⟩ ((fix _ e) ▸ a)⟩
  | node u _ _ a i j =>
    rw [renameResolve]
    have v := renamedPivot s u
    have eq := projectResolve u v i.1 j.1
    exact ⟨eq, .node v i.2 j.2 (eq ▸ a)⟩

structure Entry (L : Type) where
  src : Family L
  out : Clause L

/-- The last argument of each rule permits input padding, for example
choosing the full original formula when only global moves are allowed. -/
inductive Step (d : Cut L) (F : Family L) (allow : Perm d → Prop)
    (previous : List (Entry L)) : Entry L → Prop
  | input (A : Clause L) (Γ : Family L) : Γ A → Sub Γ F → Step d F allow previous ⟨Γ,A⟩
  | cut (i j : Entry L) (p : L) (Γ : Family L) : i ∈ previous → j ∈ previous →
      Pivot d i.out j.out p → Sub i.src Γ → Sub j.src Γ → Sub Γ F →
      Step d F allow previous ⟨Γ, resolve d i.out j.out p⟩
  | copy (i : Entry L) (s : Perm d) (Γ : Family L) : i ∈ previous → allow s →
      Sub (image s i.src) Γ → Sub Γ F →
      Step d F allow previous ⟨Γ, rename s i.out⟩

inductive Valid (d : Cut L) (F : Family L) (allow : Perm d → Prop) : List (Entry L) → Prop
  | nil : Valid d F allow []
  | push {prev e} : Valid d F allow prev → Step d F allow prev e → Valid d F allow (e :: prev)

variable {F : Family L} {allow : Perm d → Prop}
def Stable (F : Family L) (allow : Perm d → Prop) :=
  ∀ s, allow s → ∀ C, F C → F (rename s C) → project d C = project d (rename s C)

def projections (d : Cut L) (p : List (Entry L)) := p.map (fun x => project d x.out)

theorem unfoldProof {p : List (Entry L)} (fix : Stable F allow) (h : Valid d F allow p) :
    ∀ e ∈ p, Sub e.src F ∧ Tree d e.src (projections d p) e.out := by
  induction h with
  | nil => simp
  | @push prev e _ rule ih =>
    have more : ∀ C ∈ projections d prev, C ∈ projections d (e :: prev) :=
      fun _ hh => List.mem_cons_of_mem _ hh
    intro j hj
    rcases List.mem_cons.mp hj with rfl | inOld
    · have head : project d j.out ∈ projections d (j :: prev) := List.mem_cons_self
      cases rule with
      | input _ _ hm sub => exact ⟨sub, .leaf hm head⟩
      | cut i k _ _ hi hk pivot subI subK sub =>
        exact ⟨sub, .node pivot ((ih i hi).2.weaken subI more)
          ((ih k hk).2.weaken subK more) head⟩
      | copy i s _ hi allowed subI sub =>
        have old := ih i hi
        have same : ∀ C, i.src C → project d C = project d (rename s C) :=
          fun C hc => fix s allowed C (old.1 C hc) (sub _ (subI _ ⟨C,hc,rfl⟩))
        exact ⟨sub, ((old.2.copy s same).2.weaken subI more)⟩
    · exact ⟨(ih j inOld).1, (ih j inOld).2.weaken (fun _ x => x) more⟩

/- Ordinary resolution with explicit references represented by membership
in the already constructed list. There is no weakening rule. -/
inductive Infer (d : Cut L) (F : Family L) (done : List (Clause L)) : Clause L → Prop
  | input {C} : F C → Infer d F done C
  | cut {C D p} : C ∈ done → D ∈ done → Pivot d C D p → Infer d F done (resolve d C D p)

inductive Ordinary (d : Cut L) (F : Family L) : List (Clause L) → Prop
  | nil : Ordinary d F []
  | add {done C} : Ordinary d F done → Infer d F done C → Ordinary d F (C :: done)

def Covered (done : List (Clause L)) (C : Clause L) :=
  ∃ D ∈ done, Sub D C

def Fresh (d : Cut L) (F : Family L) (pool done : List (Clause L)) :=
  ∃ C ∈ pool, ¬ Covered done C ∧ ∃ D, Infer d (restricted d F) done D ∧ Sub D C

theorem Covered.mono {done : List (Clause L)}
    (h : Covered done A) (s : Sub A B) : Covered done B := by
  obtain ⟨C,m,t⟩ := h
  exact ⟨C,m,fun x e => s _ (t x e)⟩

theorem Covered.cons {done : List (Clause L)}
    (h : Covered done A) (C : Clause L) : Covered (C :: done) A := by
  obtain ⟨D,m,t⟩ := h
  exact ⟨D,List.mem_cons_of_mem _ m,t⟩

/-- An active node is covered already, or there is a new line one can
legally add, which covers at least one uncovered member of the pool. -/
theorem progress (h : Tree d Γ pool A) (sub : Sub Γ F) (done : List (Clause L))
    (ok : active d A) : Covered done (project d A) ∨ Fresh d F pool done := by
  classical
  induction h with
  | @leaf A ha mem =>
    by_cases has : Covered done (project d A)
    · exact .inl has
    · exact .inr ⟨_,mem,has,_,.input ⟨A,sub _ ha,ok,rfl⟩,fun _ e => e⟩
  | @node A B p u _ _ mem left right =>
    have la (np : ¬d.yes p) : active d A := by
      intro x hx
      by_cases ep : x = p
      · exact ep.symm ▸ np
      · exact ok x (.inl ⟨hx,ep⟩)
    have ra (np : ¬d.yes (d.neg p)) : active d B := by
      intro x hx
      by_cases ep : x = d.neg p
      · exact ep.symm ▸ np
      · exact ok x (.inr ⟨hx,ep⟩)
    by_cases kp : d.keep p
    · rcases left (la (d.free p kp)) with ⟨C,cm,cs⟩ | fresh
      case inr => exact .inr fresh
      rcases right (ra (d.free _ ((d.closed _).mpr kp))) with ⟨D,dm,ds⟩ | fresh
      case inr => exact .inr fresh
      by_cases cp : C p
      case neg =>
        exact .inl ⟨C,cm,fun x hx =>
          ⟨(cs _ hx).1,.inl ⟨(cs _ hx).2,fun e => cp (e ▸ hx)⟩⟩⟩
      by_cases dp : D (d.neg p)
      case neg =>
        exact .inl ⟨D,dm,fun x hx =>
          ⟨(ds _ hx).1,.inr ⟨(ds _ hx).2,fun e => dp (e ▸ hx)⟩⟩⟩
      by_cases has : Covered done (project d (resolve d A B p))
      · exact .inl has
      have v : Pivot d C D p :=
        ⟨cp,dp,fun x hc hd => u.unique x (cs _ hc).2 (ds _ hd).2⟩
      refine .inr ⟨_,mem,has,_,.cut cm dm v,?_⟩
      intro x hx
      rcases hx with ⟨hc,neq⟩ | ⟨hd,neq⟩
      · exact ⟨(cs _ hc).1,.inl ⟨(cs _ hc).2,neq⟩⟩
      · exact ⟨(ds _ hd).1,.inr ⟨(ds _ hd).2,neq⟩⟩
    · rcases d.total p kp with yes | yes
      · rcases right (ra (d.consistent p yes)) with h | h
        · apply Or.inl
          apply h.mono
          intro x hx
          exact ⟨hx.1,.inr ⟨hx.2,fun eq => kp ((d.closed p).mp (eq ▸ hx.1))⟩⟩
        · exact .inr h
      · rcases left (la (fun y => d.consistent p y yes)) with h | h
        · apply Or.inl
          apply h.mono
          intro x hx
          exact ⟨hx.1,.inl ⟨hx.2,fun eq => kp (eq ▸ hx.1)⟩⟩
        · exact .inr h

/-- A new line is charged to a currently uncovered projection.
Removing a projection from the budget never loses coverage. -/
theorem finish (h : Tree d F pool A) (ok : active d A)
    (fuel : Nat) (remaining done : List (Clause L))
    (budget : remaining.length ≤ fuel)
    (inv : ∀ C ∈ pool, Covered done C ∨ C ∈ remaining)
    (proof : Ordinary d (restricted d F) done) :
    ∃ out, Ordinary d (restricted d F) out ∧ Covered out (project d A) ∧
      out.length ≤ done.length + fuel := by
  classical
  induction fuel generalizing remaining done with
  | zero =>
    rcases progress h (fun _ x => x) done ok with covered | ⟨C,mem,no,_⟩
    · exact ⟨done,proof,covered,by omega⟩
    · have hmem := (inv C mem).resolve_left no
      have pos := List.length_pos_of_mem hmem
      omega
  | succ n ih =>
    rcases progress h (fun _ x => x) done ok with covered | ⟨C,mem,no,D,rule,sub⟩
    · exact ⟨done,proof,covered,by omega⟩
    · have hmem := (inv C mem).resolve_left no
      have count : (remaining.erase C).length ≤ n := by
        rw [List.length_erase_of_mem hmem]
        omega
      have keep : ∀ E ∈ pool, Covered (D :: done) E ∨ E ∈ remaining.erase C := by
        intro E he
        by_cases ec : E = C
        · subst E
          exact .inl ⟨D,List.mem_cons_self,sub⟩
        rcases inv E he with old | old
        · exact .inl (old.cons D)
        · exact .inr ((List.mem_erase_of_ne ec).mpr old)
      obtain ⟨out,hout,cover,len⟩ :=
        ih _ _ count keep (.add proof rule)
      rw [List.length_cons] at len
      exact ⟨out,hout,cover,by omega⟩

/-- Static symmetry elimination with a quantitative guarantee.
No assumptions on the number, width, or names of the auxiliary variables. -/
theorem projected_length (fix : Stable F allow)
    {p : List (Entry L)} (proof : Valid d F allow p)
    (refutation : ∃ e ∈ p, e.out = empty) :
    ∃ out, Ordinary d (restricted d F) out ∧ empty ∈ out ∧ out.length ≤ p.length := by
  obtain ⟨e,he,eq⟩ := refutation
  obtain ⟨sub,tree⟩ := unfoldProof fix proof e he
  have t := tree.weaken (larger := projections d p) sub (fun _ x => x)
  rw [eq] at t
  have ok : active d empty := fun _ h => False.elim h
  have len : (projections d p).length ≤ p.length := by simp [projections]
  obtain ⟨out,pf,⟨D,mem,ss⟩,bound⟩ :=
    finish t ok p.length (projections d p) [] len (fun _ x => .inr x) .nil
  have de : D = empty := by
    funext x
    exact propext ⟨fun h => (ss x h).2, fun h => False.elim h⟩
  exact ⟨out,pf,de ▸ mem,by simpa only [List.length_nil, Nat.zero_add] using bound⟩

#print axioms projected_length
end StaticProjection

/-!
Independent part: transfer from a width obstruction under a random
restriction to a lower bound on the number of lines. A seed list may
contain repetitions. Include only the good outcomes, bounding each
line's surviving mass by its upper bound on the entire sample space.
-/
namespace StaticProjection
variable {L : Type}

def extend (A : Clause L) (x : L) : Clause L := fun y => A y ∨ y = x

/-- 'can' means falsifiable by an admissible partial assignment.
The queries need not be individual variables. The 'small' predicate
can bound the number of variable groups. -/
structure Obstruction (d : Cut L) (F : Family L) where
  small : Clause L → Prop
  can : Clause L → Prop
  root : can empty
  forget : ∀ A B, Sub A B → can B → can A
  avoid : ∀ C, F C → active d C → ¬ can (project d C)
  answer : ∀ A, small A → can A → ∀ p, d.keep p →
    can (extend A p) ∨ can (extend A (d.neg p))

/-- The order on literal signs must be the same throughout. -/
structure Trial (base : Cut L) (F : Family L) where
  cut : Cut L
  same : base.neg = cut.neg
  game : Obstruction cut F

variable {base : Cut L} {F : Family L}
def hit (t : Trial base F) (C : Clause L) :=
  active t.cut C ∧ ¬ t.game.small (project t.cut C)

theorem oneParent {done : List (Clause L)} {C : Clause L} (t : Trial base F)
    (step : Infer base F done C) (ok : active t.cut C) (bad : t.game.can (project t.cut C))
    (small : t.game.small (project t.cut C)) :
    ∃ B ∈ done, active t.cut B ∧ t.game.can (project t.cut B) := by
  cases step with
  | input hf => exact False.elim (t.game.avoid _ hf ok bad)
  | @cut A B p am bm _ =>
    let d := t.cut
    let R := resolve d A B p
    have e : resolve base A B p = R := by
      unfold R d resolve
      rw [t.same]
    rw [e] at ok bad small
    have left (h : ¬d.yes p) : active d A := by
      intro x hx
      by_cases ep : x = p
      · exact ep.symm ▸ h
      · exact ok x (.inl ⟨hx,ep⟩)
    have right (h : ¬d.yes (d.neg p)) : active d B := by
      intro x hx
      by_cases ep : x = d.neg p
      · exact ep.symm ▸ h
      · exact ok x (.inr ⟨hx,ep⟩)
    by_cases keep : d.keep p
    · rcases t.game.answer _ small bad p keep with one | two
      · refine ⟨A,am,left (d.free p keep),t.game.forget _ _ ?_ one⟩
        intro x h
        by_cases ep : x = p
        · exact .inr ep
        · exact .inl ⟨h.1,.inl ⟨h.2,ep⟩⟩
      · refine ⟨B,bm,right (d.free _ ((d.closed _).mpr keep)),t.game.forget _ _ ?_ two⟩
        intro x h
        by_cases ep : x = d.neg p
        · exact .inr ep
        · exact .inl ⟨h.1,.inr ⟨h.2,ep⟩⟩
    · rcases d.total p keep with yp | yn
      · refine ⟨B,bm,right (d.consistent p yp),t.game.forget _ _ ?_ bad⟩
        intro x h
        exact ⟨h.1,.inr ⟨h.2,fun ep => keep ((d.closed p).mp (ep ▸ h.1))⟩⟩
      · refine ⟨A,am,left (fun y => d.consistent p y yn),t.game.forget _ _ ?_ bad⟩
        intro x h
        exact ⟨h.1,.inl ⟨h.2,fun ep => keep (ep ▸ h.1)⟩⟩

theorem backwards {done : List (Clause L)} (t : Trial base F)
    (proof : Ordinary base F done)
    (existsBad : ∃ C ∈ done, active t.cut C ∧ t.game.can (project t.cut C)) :
    ∃ C ∈ done, hit t C := by
  classical
  induction proof with
  | nil => simp at existsBad
  | @add done C _ step ih =>
    have pass (h : ∃ D ∈ done, active t.cut D ∧ t.game.can (project t.cut D)) :
        ∃ D ∈ C :: done, hit t D := by
      obtain ⟨x,hx,hh⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ hx,hh⟩
    obtain ⟨D,mem,ok,bad⟩ := existsBad
    rcases List.mem_cons.mp mem with eq | old
    · subst D
      by_cases k : t.game.small (project t.cut C)
      · exact pass (oneParent t step ok bad k)
      · exact ⟨C,List.mem_cons_self,ok,k⟩
    · exact pass ⟨D,old,ok,bad⟩

theorem hitSome {done : List (Clause L)} (t : Trial base F)
    (proof : Ordinary base F done) (refutation : empty ∈ done) :
    ∃ C ∈ done, hit t C := by
  have eq : project t.cut empty = empty := by funext x; simp [project,empty]
  exact backwards t proof
    ⟨empty,refutation,fun _ e => False.elim e,eq.symm ▸ t.game.root⟩

open scoped Classical
noncomputable def mass {α : Type} (P : α → Prop) : List α → Nat
 | [] => 0
 | x :: xs => (if P x then 1 else 0) + mass P xs

theorem massSubadd {α : Type} (P A B : α → Prop)
    (le : ∀ x, P x → A x ∨ B x) (xs : List α) :
    mass P xs ≤ mass A xs + mass B xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have k := le x
    simp only [mass]
    split <;> split <;> split <;> first | omega | grind

theorem massFull {α : Type} (P : α → Prop) (xs : List α) (full : ∀ x ∈ xs, P x) :
    mass P xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [mass, ite_eq_left (full x List.mem_cons_self), ih (fun y h => full y (List.mem_cons_of_mem _ h))]
    simp [Nat.add_comm]

/-- Scaled union bound, without real arithmetic or independence assumptions. -/
theorem unionBound {α β : Type} (E : α → β → Prop) (xs : List α) (ys : List β)
    (a b : Nat) (bound : ∀ y, a * mass (fun x => E x y) xs ≤ b) :
    a * mass (fun x => ∃ y ∈ ys, E x y) xs ≤ ys.length * b := by
  induction ys with
  | nil =>
    have hz : mass (fun x => ∃ y ∈ ([] : List β), E x y) xs = 0 := by
      clear bound
      induction xs <;> simp_all [mass]
    rw [hz]
    simp
  | cons y ys ih =>
    have s := massSubadd (fun x => ∃ z ∈ y :: ys, E x z)
       (fun x => E x y) (fun x => ∃ z ∈ ys, E x z)
       (by simp) xs
    have u := Nat.mul_le_mul_left a s
    rw [Nat.mul_add] at u
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    have h := bound y
    omega

/-- Combining the two parts. Each good restriction supplies a width
obstruction. If a single line can be hit by at most b/a good seeds,
any valid proof has at least a * seeds.length / b lines. -/
theorem static_size_bound {allow : Perm base → Prop}
    (fix : Stable F allow) {p : List (Entry L)} (proof : Valid base F allow p)
    (refutation : ∃ e ∈ p, e.out = empty)
    (seeds : List (Trial base (restricted base F))) (a b : Nat)
    (bound : ∀ C, a * mass (fun t => hit t C) seeds ≤ b) :
    a * seeds.length ≤ p.length * b := by
  obtain ⟨out,pr,root,len⟩ := projected_length fix proof refutation
  have h := unionBound hit seeds out a b bound
  rw [massFull _ _ (fun t _ => hitSome t pr root)] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right b len)

#print axioms static_size_bound
end StaticProjection

/-!
Two sufficient conditions for the stability hypothesis. 'name' sends the
two literals of a variable to the same name. The proof uses only that
moved literals have their names in the supplied support list.
-/
namespace StaticProjection
variable {L V K : Type} {d : Cut L} {F : Family L} {allow : Perm d → Prop}

def SupportAtMost (name : L → V) (k : Nat) (s : Perm d) :=
  ∃ moved : List V, moved.length ≤ k ∧ ∀ x, s.f x ≠ x → name x ∈ moved

/-- A list of literals, on distinct names, whose membership changes. -/
def Far (name : L → V) (k : Nat) (A B : Clause L) :=
  ∃ witness : List L, k < witness.length ∧ (witness.map name).Nodup ∧
    ∀ x ∈ witness, ¬ (A x ↔ B x)

theorem cannot_move_far {name : L → V} {k : Nat} {s : Perm d}
    {A : Clause L} (cost : SupportAtMost name k s) :
    ¬ Far name k A (rename s A) := by
  rintro ⟨w,gt,distinct,diff⟩
  obtain ⟨m,le,cover⟩ := cost
  have sub : w.map name ⊆ m := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    apply cover
    intro fixed
    have inverse : s.g x = x := by
      have eq := s.gf x
      rw [fixed] at eq
      exact eq
    exact diff x hx (by simp [rename,inverse])
  have lower := distinct.length_le_of_subset sub
  rw [List.length_map] at lower
  omega

/-- For the adjacent hierarchy take score = width. For the signed-swap
separation use the two sign counts and the following theorem instead. -/
theorem stable_by_distance (name : L → V) (k : Nat) (score : Clause L → K)
    (inv : ∀ s, allow s → ∀ A, score A = score (rename s A))
    (cost : ∀ s, allow s → SupportAtMost name k s)
    (separate : ∀ A B, F A → F B → score A = score B →
      project d A ≠ project d B → Far name k A B) :
    Stable F allow := by
  intro s h A ha hb
  apply Classical.byContradiction
  intro neq
  exact cannot_move_far (cost s h) (separate _ _ ha hb (inv s h A) neq)

theorem stable_by_signature (score : Clause L → K)
    (inv : ∀ s, allow s → ∀ A, score A = score (rename s A))
    (distinguish : ∀ A B, F A → F B → score A = score B → project d A = project d B) :
    Stable F allow := by
  intro s h A ha hb
  exact distinguish _ _ ha hb (inv s h A)

#print axioms stable_by_distance
#print axioms stable_by_signature
end StaticProjection

