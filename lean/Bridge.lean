import Hierarchies

/-!
Independent statement check for "Two hierarchies for resolution with symmetries".

The first part gives an alternative semantics. A move acts on variable names
with a separate sign bit. The maps of clauses are forward images. Cardinality
bounds quantify over lists of distinct names. Proof lines occur in chronological
order. We use the project's variable type and input families to identify the
objects to be checked. All inference rules below are defined here.

The second part translates short proofs out of the release and arbitrary
lower-system proofs back into it, with no change in line count. The last part
derives the numerical claims from the released theorems under these definitions.
It checks the interface to the mathematics. It uses the original proofs.
-/

namespace Referee
abbrev Name := OneMore.Var
abbrev Literal := Name × Bool
abbrev Clause := Literal → Prop
abbrev Formula := Clause → Prop
def opposite (p : Literal) : Literal := (p.1, !p.2)

structure Move where
  dest : Name → Name
  injective : ∀ a b, dest a = dest b → a = b
  onto : ∀ y, ∃ x, dest x = y
  flip : Name → Bool

def act (m : Move) (l : Literal) : Literal :=
  (m.dest l.1, if m.flip l.1 then !l.2 else l.2)

def forward (m : Move) (C : Clause) : Clause :=
  fun y => ∃ x, C x ∧ act m x = y

def AtMost {α : Type} (k : Nat) (P : α → Prop) : Prop :=
  ∀ xs : List α, xs.Nodup → (∀ x ∈ xs, P x) → xs.length ≤ k

def moves (k : Nat) (m : Move) := AtMost k (fun x => m.dest x ≠ x ∨ m.flip x = true)
def flips (k : Nat) (m : Move) := AtMost k (fun x => m.flip x = true)
def positive (k : Nat) (m : Move) := moves k m ∧ ∀ x, m.flip x = false

def Seen (F : Formula) (x : Name) := ∃ b C, F C ∧ C (x,b)
def Internal (F : Formula) (m : Move) :=
  ∀ x, ¬Seen F x → m.dest x = x ∧ m.flip x = false

structure Line where
  clause : Clause
  premises : Formula

def allLoaded (F : Formula) (past : List Line) : Prop :=
  ∀ C, F C → (⟨C,fun B => B = C⟩ : Line) ∈ past

def resolvent (C D : Clause) (p : Literal) : Clause :=
  fun l => (C l ∧ l ≠ p) ∨ (D l ∧ l ≠ opposite p)

/-- The upper side requires all inputs in advance, history retention,
and a unique clash. The lower side drops these conditions, permits weakening
and can resolve tautologies. Both sides include input lines in the length. -/
inductive Step (F : Formula) (allowed : Move → Prop) (upper whole : Bool)
    (past : List Line) : Line → Prop
  | input (C : Clause) (G : Formula) :
      G C → (∀ D, G D → F D) → Step F allowed upper whole past ⟨C,G⟩
  | cut (a b : Line) (v : Literal) (G : Formula) :
      a ∈ past → b ∈ past → a.clause v → b.clause (opposite v) →
      (∀ C, a.premises C → G C) → (∀ C, b.premises C → G C) → (∀ C, G C → F C) →
      (upper = true → allLoaded F past ∧
        ∀ x, a.clause x → b.clause (opposite x) → x = v) →
      Step F allowed upper whole past ⟨resolvent a.clause b.clause v,G⟩
  | copy (a : Line) (m : Move) (G : Formula) :
      a ∈ past → allowed m → (∀ C, G C → F C) →
      (∀ C, a.premises C → G (forward m C)) →
      (upper = true → Internal F m ∧ allLoaded F past ∧ ∀ C, a.premises C → G C) →
      (whole = true → a.premises = F ∧ G = F ∧
        ∀ D, F D ↔ ∃ C, F C ∧ forward m C = D) →
      Step F allowed upper whole past ⟨forward m a.clause,G⟩
  | weaken (a : Line) (C : Clause) (G : Formula) :
      upper = false → a ∈ past → (∀ x, a.clause x → C x) →
      (∀ B, a.premises B → G B) → (∀ B, G B → F B) →
      Step F allowed upper whole past ⟨C,G⟩

inductive Proof (F : Formula) (allowed : Move → Prop) (upper whole : Bool) :
    List Line → Prop
  | start : Proof F allowed upper whole []
  | next {past l} : Proof F allowed upper whole past →
      Step F allowed upper whole past l → Proof F allowed upper whole (past ++ [l])

def Short (F : Formula) (allowed : Move → Prop) (whole : Bool) (bound : Nat) :=
  ∃ (past : List Line) (last : Line),
     Proof F allowed true whole (past ++ [last]) ∧ (∀ l, ¬last.clause l) ∧
       past.length+1 ≤ bound

def Long (F : Formula) (allowed : Move → Prop) (n : Nat) :=
  (∃ (p : List Line) (z : Line),
    Proof F allowed false false (p ++ [z]) ∧ (∀ l, ¬ z.clause l)) ∧
  ∀ (past : List Line) (last : Line),
     Proof F allowed false false (past ++ [last]) → (∀ l, ¬last.clause l) →
     4^(n/2) ≤ 3^(n/2) * (past.length+1) ∧ 2^(n/6) ≤ past.length+1

def Contradictory (F : Formula) :=
  ∀ assignment : Name → Bool, ∃ C, F C ∧ ∀ v, ¬ C (v,assignment v)
def Exactly (F : Formula) (N : Nat) :=
  ∃ l : List Name, l.length = N ∧ l.Nodup ∧ ∀ v, Seen F v ↔ v ∈ l

def Claim (F : Formula) (N M : Nat) (whole : Bool) (easy : Move → Prop)
    (bound : Nat) (difficult : Move → Prop) (n : Nat) :=
  Contradictory F ∧ AtMost N (Seen F) ∧ AtMost M F ∧
  Short F easy whole bound ∧ Long F difficult n

/-! Conversion of names, directions, signs and costs. -/
open OneMore
abbrev Old := StaticProjection.Perm baseCut

theorem toBound {α : Type} {k} {P : α → Prop} (xs : List α) (h : xs.length ≤ k)
    (cv : ∀ x, P x → x ∈ xs) : AtMost k P := by
  intro ys nd all
  exact Nat.le_trans (nd.length_le_of_subset (fun {x} hx => cv x (all x hx))) h

theorem fromBound {α : Type} (k : Nat) (P : α → Prop) (h : AtMost k P) :
    ∃ xs : List α, xs.length ≤ k ∧ ∀ x, P x → x ∈ xs := by
  induction k generalizing P with
  | zero =>
    refine ⟨[],Nat.le_refl _,fun x hx => ?_⟩
    have := h [x] (by simp) (by simpa using hx)
    simp at this
  | succ k ih =>
    by_cases q : ∃ x, P x
    · obtain ⟨x,yes⟩ := q
      have less : AtMost k (fun y => P y ∧ y ≠ x) := by
        intro ys nd all
        have nx : x ∉ ys := fun hx => (all x hx).2 rfl
        have a := h (x::ys) (List.nodup_cons.mpr ⟨nx,nd⟩) (by
          intro y mem
          rcases List.mem_cons.mp mem with rfl|u
          · exact yes
          · exact (all y u).1)
        exact Nat.le_of_succ_le_succ a
      obtain ⟨ys,b,cv⟩ := ih _ less
      refine ⟨x::ys,Nat.succ_le_succ b,fun y hy => ?_⟩
      by_cases e : y = x
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons.mpr (.inr (cv y ⟨hy,e⟩))
    · exact ⟨[],Nat.zero_le _,fun x hx => (q ⟨x,hx⟩).elim⟩

theorem act_neg (m : Move) (l : Literal) :
    act m (opposite l) = opposite (act m l) := by
  cases h : m.flip l.1 <;> simp [act,opposite,h]

noncomputable def back (m : Move) (v : Name) := Classical.choose (m.onto v)

theorem db (m : Move) (v : Name) : m.dest (back m v) = v :=
  Classical.choose_spec (m.onto v)
theorem bd (m : Move) (v : Name) : back m (m.dest v) = v :=
  m.injective _ _ (db m _)

noncomputable def encode (m : Move) : Old where
  f := act m
  g := fun l => (back m l.1, if m.flip (back m l.1) then !l.2 else l.2)
  gf := by
    rintro ⟨x,t⟩
    cases h : m.flip x <;> simp [act,bd,h]
  fg := by
    rintro ⟨x,t⟩
    cases h : m.flip (back m x) <;> simp [act,db,h]
  sign := by
    rintro ⟨x,t⟩
    cases h : m.flip (back m x) <;> simp [baseCut,negL,h]

theorem fneg (s : Old) (l : Literal) : s.f (opposite l) = opposite (s.f l) := by
  have aux : s.g (opposite (s.f l)) = opposite l := by
    change s.g (baseCut.neg (s.f l)) = baseCut.neg l
    rw [s.sign,s.gf]
  exact (congrArg s.f aux).symm.trans (s.fg _)

theorem first (s : Old) (x : Name) (b : Bool) :
    (s.f (x,b)).1 = (s.f (x,true)).1 := by
  cases b
  · have h := congrArg Prod.fst (fneg s (x,true))
    exact h
  · rfl

def decode (s : Old) : Move where
  dest := fun v => (s.f (v,true)).1
  injective := by
    intro x y e
    by_cases h : (s.f (x,true)).2 = (s.f (y,true)).2
    · have a := congrArg s.g (Prod.ext e h)
      rw [s.gf,s.gf] at a
      exact congrArg Prod.fst a
    · have u : (s.f (x,true)).2 = !(s.f (y,true)).2 := by
        cases a : (s.f (x,true)).2 <;> cases b : (s.f (y,true)).2 <;> simp_all
      have w : s.f (x,true) = s.f (opposite (y,true)) := by
        rw [fneg]
        exact Prod.ext e u
      have a := congrArg s.g w
      rw [s.gf,s.gf] at a
      exact congrArg Prod.fst a
  onto := by
    intro y
    let u := s.g (y,true)
    refine ⟨u.1,?_⟩
    exact (first s u.1 u.2).symm.trans (congrArg Prod.fst (s.fg (y,true)))
  flip := fun v => !(s.f (v,true)).2

theorem act_decode (s : Old) (l : Literal) : act (decode s) l = s.f l := by
  rcases l with ⟨x,t⟩
  cases t
  · have h : s.f (x,false) = opposite (s.f (x,true)) := fneg s (x,true)
    rw [h]
    cases e : (s.f (x,true)).2 <;> simp [act,decode,opposite,e]
  · apply Prod.ext
    · rfl
    · cases e : (s.f (x,true)).2 <;> simp [act,decode,e]

theorem direct_image (s : Old) (m : Move) (e : ∀ x, act m x = s.f x) (A : Clause) :
    forward m A = StaticProjection.rename s A := by
  funext y
  apply propext
  constructor
  · rintro ⟨x,h,rfl⟩
    change A (s.g (act m x))
    rwa [e,s.gf]
  · intro h
    exact ⟨s.g y,h,(e _).trans (s.fg _)⟩

theorem moves_out (s : Old) (k : Nat) (h : StaticProjection.SupportAtMost Prod.fst k s) :
    moves k (decode s) := by
  obtain ⟨xs,b,cv⟩ := h
  apply toBound xs b
  intro x diff
  apply cv (x,true)
  intro fixed
  simp [decode,fixed] at diff

theorem flips_out (s : Old) (k : Nat) (h : SignHierarchy.cost k s) :
    flips k (decode s) := by
  obtain ⟨xs,b,cv⟩ := h
  apply toBound xs b
  intro x diff
  apply cv (x,true)
  intro fixed
  simp [decode,show (s.f (x,true)).2 = true from fixed] at diff

theorem positive_out (s : Old) (k : Nat) (h : allowUp k s) :
    positive k (decode s) := by
  exact ⟨moves_out s k h.2, fun v => by simp [decode,h.1]⟩

theorem moves_in (m : Move) (k : Nat) (h : moves k m) :
    StaticProjection.SupportAtMost Prod.fst k (encode m) := by
  obtain ⟨xs,b,cv⟩ := fromBound _ _ h
  refine ⟨xs,b,?_⟩
  rintro ⟨x,t⟩ change
  apply cv
  by_cases e : m.dest x = x
  · right
    cases f : m.flip x
    · simp [encode,act,e,f] at change
    · rfl
  · exact .inl e

theorem flips_in (m : Move) (k : Nat) (h : flips k m) :
    SignHierarchy.cost k (encode m) := by
  obtain ⟨xs,b,cv⟩ := fromBound _ _ h
  refine ⟨xs,b,?_⟩
  rintro ⟨x,t⟩ change
  apply cv
  cases f : m.flip x
  · simp [encode,act,f] at change
  · rfl


/-!
Restricting each short-proof move to the input names.
Deleting an external name from the permutation cycles preserves all arrows
between input names. It cannot increase support or the number of flips.
-/
def Smaller (m t : Move) :=
  (∀ x, m.dest x = x → t.dest x = x) ∧
  (∀ x, m.flip x = false → t.flip x = false)

def Agrees (F : Formula) (m t : Move) :=
  ∀ x, Seen F x → Seen F (m.dest x) →
    t.dest x = m.dest x ∧ t.flip x = m.flip x

def swap (a b x : Name) := if x = a then b else if x = b then a else x

theorem swap_twice (a b x : Name) : swap a b (swap a b x) = x := by
  by_cases e : x = a
  · subst x
    by_cases h : b = a <;> simp [swap,h]
  by_cases v : x = b
  · subst x; simp [swap,e]
  · simp [swap,e,v]

def removeName (m : Move) (a : Name) : Move where
  dest := fun v => swap a (m.dest a) (m.dest v)
  flip := fun v => if v = a then false else m.flip v
  injective := by
    intro x y e
    have d := congrArg (swap a (m.dest a)) e
    simp only [swap_twice] at d
    exact m.injective _ _ d
  onto := by
    intro z
    obtain ⟨x,h⟩ := m.onto (swap a (m.dest a) z)
    exact ⟨x,by rw [h,swap_twice]⟩

theorem removed (m : Move) (a : Name) :
    (removeName m a).dest a = a ∧ (removeName m a).flip a = false := by
  by_cases z : m.dest a = a <;> simp [removeName,swap,z]

theorem untouched (m : Move) (a x : Name) (h : x ≠ a) (g : m.dest x ≠ a) :
    (removeName m a).dest x = m.dest x ∧ (removeName m a).flip x = m.flip x := by
  have y : m.dest x ≠ m.dest a := fun e => h (m.injective _ _ e)
  simp [removeName,swap,h,g,y]

theorem remove_smaller (m : Move) (a : Name) : Smaller m (removeName m a) := by
  constructor
  · intro x f
    by_cases z : x = a
    · subst x; exact (removed m a).1
    · exact (untouched m a x z (by rwa [f])).1.trans f
  · intro x f
    simp [removeName,f]

theorem peel (F : Formula) (m : Move) (xs : List Name) :
    ∃ t, Smaller m t ∧ Agrees F m t ∧
      ∀ x ∈ xs, ¬Seen F x → t.dest x = x ∧ t.flip x = false := by
  induction xs with
  | nil =>
    exact ⟨m,⟨fun _ h => h,fun _ h => h⟩,fun _ _ _ => ⟨rfl,rfl⟩,by simp⟩
  | cons a xs ih =>
    obtain ⟨t,less,ag,ok⟩ := ih
    by_cases ex : Seen F a
    · refine ⟨t,less,ag,?_⟩
      intro x hx bad
      rcases List.mem_cons.mp hx with rfl|u
      · exact (bad ex).elim
      · exact ok x u bad
    have sm := remove_smaller t a
    refine ⟨removeName t a,
      ⟨fun x h => sm.1 x (less.1 x h), fun x h => sm.2 x (less.2 x h)⟩,?_,?_⟩
    · intro x hx hy
      obtain ⟨d,f⟩ := ag x hx hy
      have g : x ≠ a := fun h => ex (h ▸ hx)
      have j : t.dest x ≠ a := by
        rw [d]
        exact fun h => ex (h ▸ hy)
      obtain ⟨u,v⟩ := untouched t a x g j
      exact ⟨u.trans d, v.trans f⟩
    · intro x hx bad
      rcases List.mem_cons.mp hx with rfl|u
      · exact removed _ _
      · have row := ok x u bad
        exact ⟨sm.1 _ row.1,sm.2 _ row.2⟩

theorem restrict_move (F : Formula) (m : Move) {k : Nat} (budget : moves k m) :
    ∃ t, Smaller m t ∧ Agrees F m t ∧ Internal F t := by
  obtain ⟨xs,_,cv⟩ := fromBound _ _ budget
  obtain ⟨t,less,ag,ok⟩ := peel F m xs
  refine ⟨t,less,ag,?_⟩
  intro x out
  by_cases present : x ∈ xs
  · exact ok x present out
  have fixed : m.dest x = x := Classical.byContradiction (fun h => present (cv x (.inl h)))
  have sign : m.flip x = false := by
    cases e : m.flip x
    · rfl
    · exact (present (cv x (.inr e))).elim
  exact ⟨less.1 _ fixed,less.2 _ sign⟩

theorem smaller_moves {k : Nat} {m t : Move} (a : moves k m) (h : Smaller m t) :
    moves k t := by
  intro l nd all
  apply a l nd
  intro x hx
  rcases all x hx with u|u
  · exact .inl (fun g => u (h.1 _ g))
  · right
    cases w : m.flip x
    · have f := h.2 _ w; rw [f] at u; contradiction
    · rfl

theorem smaller_flips {k : Nat} {m t : Move} (a : flips k m) (h : Smaller m t) :
    flips k t := by
  intro l nd all
  apply a l nd
  intro x hx
  cases w : m.flip x
  · have f := h.2 _ w
    have u : t.flip x = true := all x hx
    rw [f] at u; contradiction
  · rfl

def Connect (old : Old → Prop) (new : Move → Prop) :=
  ∀ s, old s → ∃ k, moves k (decode s) ∧ ∀ t, Smaller (decode s) t → new t

theorem connect_A (k : Nat) : Connect (allowUp k) (positive k) := by
  intro s h
  obtain ⟨b,c⟩ := positive_out s k h
  exact ⟨k,b,fun t sm => ⟨smaller_moves b sm,fun x => sm.2 _ (c x)⟩⟩

theorem connect_S (k : Nat) : Connect (StaticProjection.SupportAtMost Prod.fst k) (moves k) := by
  intro s h
  have a := moves_out _ _ h
  exact ⟨k,a,fun _ => smaller_moves a⟩

theorem connect_H (r : Nat) : Connect (fun s => SignHierarchy.cost r s ∧
    StaticProjection.SupportAtMost Prod.fst (2+r) s)
      (fun m => flips r m ∧ moves (2+r) m) := by
  intro s h
  have a := moves_out _ _ h.2
  exact ⟨2+r,a,fun _ sm => ⟨smaller_flips (flips_out _ _ h.1) sm,smaller_moves a sm⟩⟩

theorem agree_clause {F : Formula} {s : Old} {m : Move} (eq : Agrees F (decode s) m)
    {G : Formula} (old : ∀ B, G B → F B)
    (allowed : ∀ B, G B → F (StaticProjection.rename s B))
    (C : Clause) (contained : ∀ l, C l → ∃ B, G B ∧ B l) :
    forward m C = StaticProjection.rename s C := by
  have same : ∀ x, C x → act m x = s.f x := by
    rintro ⟨v,b⟩ h
    obtain ⟨B,hB,lit⟩ := contained _ h
    have a : Seen F v := ⟨b,B,old B hB,lit⟩
    have y : Seen F ((decode s).dest v) := by
      change Seen F (s.f (v,true)).1
      rw [← first s v b]
      refine ⟨(s.f (v,b)).2,_,allowed B hB,?_⟩
      change B (s.g (s.f (v,b)))
      rwa [s.gf]
    obtain ⟨d,f⟩ := eq v a y
    rw [← act_decode]
    simp [act,d,f]
  funext y
  apply propext
  constructor
  · rintro ⟨x,h,rfl⟩
    change C (s.g (act m x))
    rwa [same x h,s.gf]
  · intro h
    exact ⟨s.g y,h,(same _ h).trans (s.fg _)⟩


/-! Each translation reverses the order of the stored trace exactly once. -/
abbrev OldLine := StaticProjection.Entry Literal
def readLine (a : OldLine) : Line := ⟨a.out,a.src⟩
def writeLine (a : Line) : OldLine := ⟨a.premises,a.clause⟩
def readProof (p : List OldLine) := p.reverse.map readLine
def writeProof (p : List Line) := p.reverse.map writeLine

theorem readMem {p : List OldLine} {x} (h : x ∈ p) : readLine x ∈ readProof p :=
  List.mem_map.mpr ⟨x,List.mem_reverse.mpr h,rfl⟩
theorem writeMem {p : List Line} {x} (h : x ∈ p) : writeLine x ∈ writeProof p :=
  List.mem_map.mpr ⟨x,List.mem_reverse.mpr h,rfl⟩

theorem readCons {p : List OldLine} {e} :
    readProof (e::p) = readProof p ++ [readLine e] := by simp [readProof]
theorem writeSnoc {p : List Line} {e} :
    writeProof (p++[e]) = writeLine e :: writeProof p := by simp [writeProof]

theorem readInput {F : Formula} {p : List OldLine}
    (h : ∀ C, F C → Review.atom C ∈ p) : allLoaded F (readProof p) :=
  fun C hC => readMem (h C hC)

variable {F : Formula} {oldRule : Old → Prop} {rule : Move → Prop}
         {whole : Bool} {bound n : Nat}

theorem upper_trace (change : Connect oldRule rule)
    {p : List OldLine} (valid : Review.Shown whole baseCut F oldRule p) :
    Proof F rule true whole (readProof p) := by
  induction valid with
  | nil => exact .start
  | load _ member ih =>
    rw [readCons]
    exact .next ih (.input _ _ rfl (by rintro _ rfl; exact member))
  | step prev ready step ih =>
    rw [readCons]
    apply Proof.next ih
    cases step with
    | input C G a b => exact .input C G a b
    | cut i j x G hi hj both a b c =>
      exact .cut (readLine i) (readLine j) x G (readMem hi) (readMem hj)
        both.left both.right a b c (fun _ => ⟨readInput ready,both.unique⟩)
    | copy i s G hi legal included below retained full =>
      obtain ⟨k,budget,close⟩ := change s legal
      obtain ⟨m,le,agree,inF⟩ := restrict_move F (decode s) budget
      obtain ⟨pr,tree⟩ := Review.unpack prev.real i hi
      have imageOK : ∀ C, i.src C → F (StaticProjection.rename s C) :=
        fun C c => below _ (included _ ⟨C,c,rfl⟩)
      have im (C) (h : i.src C) : forward m C = StaticProjection.rename s C :=
        agree_clause agree pr imageOK C (fun _ x => ⟨C,h,x⟩)
      have result := agree_clause agree pr imageOK i.out (Review.provenance tree)
      change Step _ _ _ _ _ ⟨StaticProjection.rename s i.out,G⟩
      rw [← result]
      refine .copy (readLine i) m G (readMem hi) (close m le) below
        ?_ (fun _ => ⟨inF,readInput ready,retained⟩) ?_
      · intro B hB
        exact included _ ⟨B,hB,im B hB⟩
      · intro entire
        obtain ⟨fst,onto,lst⟩ := full entire
        refine ⟨fst,lst,fun B => ?_⟩
        rw [fst] at onto im
        constructor
        · intro h
          have j : StaticProjection.image s F B := by rw [onto]; exact h
          obtain ⟨A,mem,e⟩ := j
          exact ⟨A,mem,(im A mem).trans e.symm⟩
        · rintro ⟨A,mem,e⟩
          have j : StaticProjection.image s F B := ⟨A,mem,e.symm.trans (im A mem)⟩
          rwa [onto] at j

theorem upper (change : Connect oldRule rule)
    (h : Review.Short whole baseCut F oldRule bound) : Short F rule whole bound := by
  obtain ⟨e,p,v,zero,b⟩ := h
  have q := upper_trace change v
  rw [readCons] at q
  refine ⟨_,_,q,?_,?_⟩
  · intro l
    change ¬ e.out l
    rw [zero]
    exact fun f => f
  · simpa [readProof] using b

theorem lower_trace (change : ∀ m, rule m → oldRule (encode m))
    {p : List Line} (valid : Proof F rule false false p) :
    Review.Loose baseCut F oldRule (writeProof p) := by
  induction valid with
  | start => exact .nil
  | next _ r ih =>
    rw [writeSnoc]
    apply Review.Loose.push ih
    cases r with
    | input C G a b => exact .input C G a b
    | cut a b v G am bm x y g h k _ =>
      exact .cut (writeLine a) (writeLine b) v G (writeMem am) (writeMem bm) x y g h k
    | weaken a C G _ am c g h =>
      exact .widen (writeLine a) G C (writeMem am) c g h
    | copy a m G am legal sub images _ _ =>
      have im := direct_image (encode m) m (fun _ => rfl)
      rw [im]
      refine .copy (writeLine a) (encode m) G (writeMem am) (change m legal) ?_ sub
      rintro D ⟨C,c,rfl⟩
      rw [← im]
      exact images C c

/-- A proof with copies disabled proves that the lower bound is nonvacuous.
No length bound is imposed on this ordinary proof. -/
theorem ordinary_out {p : List OldLine}
    (valid : StaticProjection.Valid baseCut F (fun _ => False) p) :
    Proof F rule false false (readProof p) := by
  induction valid with
  | nil => exact .start
  | push _ s ih =>
    rw [readCons]
    apply Proof.next ih
    cases s with
    | input C G a b => exact .input C G a b
    | cut i j x G hi hj both a b c =>
      exact .cut (readLine i) (readLine j) x G (readMem hi) (readMem hj)
        both.left both.right a b c (by simp)
    | copy _ _ _ _ impossible _ _ => exact impossible.elim

theorem stop {p : List Line} {x : Line} (valid : Proof F rule false false p)
    (mem : x ∈ p) : ∃ past, Proof F rule false false (past ++ [x]) := by
  induction valid with
  | start => simp at mem
  | @next past l old step ih =>
    rcases List.mem_append.mp mem with h | h
    · exact ih h
    · have e := List.mem_singleton.mp h
      rw [e]
      exact ⟨past,.next old step⟩

theorem inhabited_lower (h : Review.Derives baseCut F StaticProjection.empty)
    (rule : Move → Prop) : ∃ (p : List Line) (z : Line),
      Proof F rule false false (p ++ [z]) ∧ (∀ l, ¬ z.clause l) := by
  obtain ⟨p,hp,z,m,b⟩ := Review.noVacuity h (fun _ => False)
  obtain ⟨q,v⟩ := stop (ordinary_out (rule := rule) hp) (readMem m)
  refine ⟨q,readLine z,v,fun l => ?_⟩
  change ¬ z.out l
  rw [b]
  exact fun f => f


theorem lower (change : ∀ m, rule m → oldRule (encode m))
    (ex : ∀ a : Move → Prop, ∃ (p : List Line) (z : Line),
      Proof F a false false (p ++ [z]) ∧ (∀ l, ¬ z.clause l))
    (h : Review.Hard F oldRule n) : Long F rule n := by
  refine ⟨ex rule,?_⟩
  intro past last valid empty
  have q := lower_trace change valid
  rw [writeSnoc] at q
  have z : (writeLine last).out = StaticProjection.empty := by
    funext l
    exact propext ⟨empty l, False.elim⟩
  have g := h _ q ⟨_,List.mem_cons_self,z⟩
  simpa only [List.length_cons, writeProof,List.length_map,List.length_reverse] using g

theorem unsat (h : Review.Unsat F) : Contradictory F := by
  intro assignment
  apply Classical.byContradiction
  intro no
  apply h
  refine ⟨assignment,fun C mem => ?_⟩
  apply Classical.byContradiction
  intro bad
  exact no ⟨C,mem,fun v lit => bad ⟨(v,assignment v),lit,rfl⟩⟩

theorem exact_names {N : Nat} (h : Review.Exactly F N) : Exactly F N := by
  obtain ⟨xs,nd,len,occ⟩ := h
  refine ⟨xs,len,nd,fun v => ?_⟩
  rw [occ v]
  constructor
  · rintro ⟨b,C,m,e⟩; exact ⟨C,m,b,e⟩
  · rintro ⟨C,m,b,e⟩; exact ⟨b,C,m,e⟩

theorem translate {N M : Nat} {s t : Old → Prop} {a b : Move → Prop}
    (easy : Connect s a) (hard : ∀ m, b m → t (encode m))
    (h : Hierarchies.Separation F N M whole s bound t n) :
    Claim F N M whole a bound b n := by
  obtain ⟨uns,⟨xs,cs,bx,bc,cover⟩,_,small,big⟩ := h
  refine ⟨unsat uns, toBound xs bx ?_, toBound cs bc ?_, upper easy small, lower hard (inhabited_lower small.ordinary) big⟩
  · rintro v ⟨d,C,c,l⟩; exact (cover C c).2 v d l
  · exact fun C c => (cover C c).1

/-! No change in any of the numerical parameters. -/
theorem local_support (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) :
    Claim (OneMore.FA n s) (15*s*n^2) (60*s*n^3) false
      (positive s) (260*s*n^3) (moves (s-1)) n :=
  translate (connect_A s) (fun m => moves_in m (s-1))
    (Hierarchies.local_support n s hn hs)

theorem reversal_count (n r : Nat) (hn : 3 ≤ n) (hr : 1 ≤ r) :
    Claim (SignHierarchy.input n r) (400*n^3+4*(r*n^2)) (400*n^3+4*(r*n^2)) true
      (fun m => flips r m ∧ moves (r+2) m)
      (34000*n^6+100*(r*n^3)) (flips (r-1)) n := by
  rw [Nat.add_comm r 2]
  exact translate (connect_H r)
    (fun m => flips_in m (r-1)) (Hierarchies.reversal_count n r hn hr)

theorem support_two (n : Nat) (hn : 3 ≤ n) :
    Claim (OneMore.FS n) (200*n^3) (200*n^3) true
      (moves 2) (10200*n^6) (flips 1) n :=
  translate (connect_S 2) (fun m => flips_in m 1)
    (Hierarchies.support_two n hn)

def orderSize (N k : Nat) := (N / (15*(k+1))).sqrt

theorem exact_local (N k : Nat) (hk : 1 ≤ k) (sized : (15*(k+1))^3 ≤ N) :
    let n := orderSize N k
    15*(k+1) ≤ n ∧ N < 4*n^3 ∧ n ≤ N ∧
    ∃ F, Exactly F N ∧ Contradictory F ∧ Short F (positive (k+1)) false (18*N*n) ∧
      Long F (moves k) n := by
  obtain ⟨a,b,c,F,e,u,s,l⟩ := Hierarchies.exact_local N k hk sized
  exact ⟨a,b,c,F,exact_names e,unsat u,upper (connect_A _) s,
    lower (fun m => moves_in m _) (inhabited_lower s.ordinary) l⟩

theorem logarithmic_support (c d : Nat) :
    ∃ threshold, ∀ N k : Nat, threshold ≤ N → 1 ≤ k → k ≤ N.log2 →
    let n := orderSize N k
    c*N^d < 2^(n/6) ∧
      ∃ F, Exactly F N ∧ Contradictory F ∧ Short F (positive (k+1)) false (18*N^2) ∧
        Long F (moves k) n := by
  obtain ⟨T,ev⟩ := Hierarchies.logarithmic_support c d
  refine ⟨T,fun N k h a b => ?_⟩
  obtain ⟨g,F,e,u,s,l⟩ := ev N k h a b
  exact ⟨g,F,exact_names e,unsat u,upper (connect_A _) s,
    lower (fun m => moves_in m _) (inhabited_lower s.ordinary) l⟩

/-- Exponential separation with the linear exponent in the family index t.
Choose the actual number of names N = t³. Only eventual pointwise inequalities
on the schedule are required. The same schedule applies at every occurrence of N. -/
theorem cubic_family (budget : Nat → Nat)
    (sched : ∃ T, ∀ N, T ≤ N → 1 ≤ budget N ∧ budget N ≤ N.log2) :
    ∃ start, ∀ t : Nat, start ≤ t →
    ∃ F, Exactly F (t^3) ∧ Contradictory F ∧
      Short F (positive (budget (t^3)+1)) false (18*t^4) ∧
      Long F (moves (budget (t^3))) t := by
  obtain ⟨T,ev⟩ := sched
  obtain ⟨B,big⟩ := poly_lt_exp (30^3) 3
  refine ⟨T+15*(B+1)+3,fun t ht => ?_⟩
  have t3 : t ≤ t^3 := Nat.le_self_pow (by decide) _
  have pt : 0 < t^3 := by omega
  let k := budget (t^3)
  obtain ⟨hk,lk⟩ := ev (t^3) (by omega)
  change 1 ≤ k at hk
  change k ≤ (t^3).log2 at lk
  have fits : 15*(k+1) ≤ t := by
    apply Nat.le_of_not_gt
    intro fail
    have enough : B ≤ k := by omega
    have small : t^3 < t^3 := by
      calc
        t^3 ≤ (30*k)^3 := Nat.pow_le_pow_left (by omega) _
        _ = 30^3*k^3 := Nat.mul_pow _ _ _
        _ < 2^(k/6) := big k enough
        _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ t^3 := (Nat.le_log2 (by omega)).mp lk
    exact (Nat.lt_irrefl _) small
  have room : 15*(k+1)*(t*t) ≤ t^3 := by
    have r := Nat.mul_le_mul_right (t*t) fits
    simpa [Nat.pow_succ,Nat.mul_assoc] using r
  have price : 260*(k+1)*(t*t*t)+t^3 ≤ 18*t^4 := by
    have h : 15*((k+1)*(t*t*t)) ≤ t^4 := by
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] using
        Nat.mul_le_mul_right t room
    have u : 3*t^3 ≤ t^4 := by
      rw [show t^4 = t^3*t from Nat.pow_succ _ _, Nat.mul_comm 3]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_assoc 260]
    omega
  obtain ⟨F,e,u,s,l⟩ := Review.scheduled budget t (t^3) (by omega) hk room
  have ex := inhabited_lower s.ordinary
  obtain ⟨p,z,v,empty,b⟩ := upper (connect_A _) s
  exact ⟨F,exact_names e,unsat u,⟨p,z,v,empty,Nat.le_trans b price⟩,
    lower (fun m => moves_in m _) ex l⟩

#print axioms cubic_family

#print axioms local_support
#print axioms reversal_count
#print axioms support_two
#print axioms exact_local
#print axioms logarithmic_support
end Referee
