import Hierarchies

/-!
A second route from input stability to the three lower bounds.

An account P is only a list of *projected clause labels*. Any occurrences
of the same label may use entirely different justifications, with no bound
on their number. Only resolution
nodes are charged. Inputs, copies and premise enlargements are free.
The many-history calculus requires a unique clash and does not allow
arbitrary weakening of conclusions. We also obtain a bound on the number
of cuts in fixed-history proofs allowing arbitrary pivots and weakening.

The proof below neither builds an ordinary derivation nor uses the original
projection/elimination theorem. It reasons directly about falsifiability
under the composed action of the copies above a node. It reuses the released
definitions, formula-specific stability proofs, games, seed counts and
survival estimates. Its conclusion for each family counts projected labels.
-/

namespace Histories
open StaticProjection
variable {L : Type} {d : Cut L} {F G Γ Δ : Family L} {allow : Perm d → Prop}
  {P : List (Clause L)} {A B C : Clause L} {p : L}

/-- A finite explanation with no assigned line numbers. An input may be
picked from the current premises. A copy can start a different explanation
on any subset of the input that maps into the current premises. -/
inductive Explain (d : Cut L) (F : Family L) (allow : Perm d → Prop)
    (P : List (Clause L)) : Family L → Clause L → Prop
  | input {Γ : Family L} {A : Clause L} : Γ A → Explain d F allow P Γ A
  | cut {Γ : Family L} {A B : Clause L} {p : L} : Explain d F allow P Γ A → Explain d F allow P Γ B →
      Pivot d A B p → project d (resolve d A B p) ∈ P →
      Explain d F allow P Γ (resolve d A B p)
  | copy {Δ Γ : Family L} {A : Clause L} (s : Perm d) : allow s → Sub Δ F → Sub (image s Δ) Γ →
      Explain d F allow P Δ A → Explain d F allow P Γ (rename s A)

theorem enlarge (e : Explain d F allow P Γ A)
    (sub : Sub Γ Δ) : Explain d F allow P Δ A := by
  induction e with
  | input a => exact .input (sub _ a)
  | cut _ _ pv m i j => exact .cut (i sub) (j sub) pv m
  | copy s ok af img prev _ => exact .copy s ok af (fun x z => sub x (img x z)) prev

/-- In particular, P can be any list covering a chronological proof's
projections. It can contain a label just once even when the proof is a DAG. -/
theorem admits {q : List (Entry L)} (v : Valid d F allow q)
    (cover : ∀ i ∈ q, project d i.out ∈ P) :
    ∀ i ∈ q, Sub i.src F ∧ Explain d F allow P i.src i.out := by
  induction v with
  | nil => simp
  | @push prev e _ rule ih =>
    have old := ih (fun i a => cover i (List.mem_cons_of_mem _ a))
    intro i hi
    rcases List.mem_cons.mp hi with rfl | prior
    · have h := cover i List.mem_cons_self
      cases rule with
      | input _ _ a b => exact ⟨b, .input a⟩
      | cut i j _ _ a b u si sj sf =>
        exact ⟨sf, .cut (enlarge (old i a).2 si) (enlarge (old j b).2 sj) u h⟩
      | copy i s _ a ok img sf => exact ⟨sf, .copy s ok (old i a).1 img (old i a).2⟩
    · exact old i prior

/-- The order matters. First rename by s, then by the accumulated action t. -/
def after (t s : Perm d) : Perm d where
  f x := t.f (s.f x)
  g x := s.g (t.g x)
  gf x := by rw [t.gf, s.gf]
  fg x := by rw [s.fg, t.fg]
  sign x := by rw [t.sign, s.sign]

def ident (d : Cut L) : Perm d where
  f x := x
  g x := x
  gf _ := rfl
  fg _ := rfl
  sign _ := rfl

/-- The composite need not obey a cost bound, nor preserve the partition. -/
def Compatible (F Γ : Family L) (s : Perm d) : Prop :=
  ∀ C, Γ C → F (rename s C) ∧ project d C = project d (rename s C)

theorem onKept {s : Perm d} (a : project d A = project d (rename s A))
    (x : L) (k : d.keep x) : A (s.g x) ↔ A x := by
  have h := congrFun a.symm x
  simpa only [project, k, true_and, rename, eq_iff_iff] using h

/-- On kept coordinates a unique pivot cannot travel. In particular
this excludes transport in either direction across the partition. -/
theorem fixedPivot {s : Perm d} (u : Pivot d A B p)
    (a : project d A = project d (rename s A))
    (b : project d B = project d (rename s B))
    (x : L) (k : d.keep x) : s.g x = p ↔ x = p := by
  have bneg := onKept b (d.neg x) ((d.closed _).mpr k)
  rw [s.sign] at bneg
  constructor
  · intro hx
    apply u.unique
    · exact (onKept a x k).mp (hx.symm ▸ u.left)
    · apply bneg.mp
      rw [hx]
      exact u.right
  · intro hx
    apply u.unique
    · exact (onKept a x k).mpr (hx.symm ▸ u.left)
    · apply bneg.mpr
      rw [hx]
      exact u.right

theorem unchanged {s : Perm d} (u : Pivot d A B p)
    (a : project d A = project d (rename s A))
    (b : project d B = project d (rename s B)) :
    project d (resolve d A B p) = project d (rename s (resolve d A B p)) := by
  funext x
  by_cases k : d.keep x
  · have left := fixedPivot u a b x k
    have right := fixedPivot u a b (d.neg x) ((d.closed _).mpr k)
    rw [s.sign] at right
    have negEq (y : L) : y = d.neg p ↔ d.neg y = p :=
      ⟨fun z => z.symm ▸ d.inv p, fun z => by rw [← z, d.inv]⟩
    have h : s.g x = d.neg p ↔ x = d.neg p := (negEq _).trans (right.trans (negEq _).symm)
    simp only [project, rename, resolve, ne_eq, left, h, onKept a x k, onKept b x k]
  · simp [project,k]

theorem distributed (s : Perm d) (A B : Clause L) (p : L) :
    rename s (resolve d A B p) =
      resolve d (rename s A) (rename s B) (s.f p) := by
  have inv (x y : L) : s.g x = y ↔ x = s.f y :=
    ⟨fun h => (s.fg x).symm.trans (congrArg s.f h), fun h => by rw [h, s.gf]⟩
  have flip : s.f (d.neg p) = d.neg (s.f p) := by
    exact ((inv _ _).mp (by rw [s.sign, s.gf])).symm
  funext x
  simp only [rename, resolve, ne_eq, inv, flip]

/-- A clause cannot be false at both restriction stages in the game. -/
def Safe (t : Trial d G) (A : Clause L) :=
  active d A → active t.cut (project d A) →
    t.game.can (project t.cut (project d A)) → False

/-- If the resolvent is small when active, play one query backwards.
Both restriction stages are handled here, on the actual renamed parents.
This proof does not need the pivot uniqueness hypothesis. -/
theorem cutSafe {t : Trial d G} (l : Safe t A) (r : Safe t B)
    (small : ¬hit t (project d (resolve d A B p))) :
    Safe t (resolve d A B p) := by
  intro act live can
  let R := resolve d A B p
  let Q := project t.cut (project d R)
  have size : t.game.small Q := Classical.byContradiction (fun h => small ⟨live,h⟩)
  have yesL (off : ¬d.yes p) (off' : d.keep p → ¬t.cut.yes p)
      (can' : t.game.can (project t.cut (project d A))) : False := by
    refine l ?_ ?_ can'
    · intro x a
      by_cases h : x = p
      · exact h.symm ▸ off
      · exact act x (.inl ⟨a,h⟩)
    · rintro x ⟨k,a⟩
      by_cases h : x = p
      · subst x
        exact off' k
      · exact live x ⟨k, .inl ⟨a,h⟩⟩
  have yesR (off : ¬d.yes (d.neg p)) (off' : d.keep p → ¬t.cut.yes (d.neg p))
      (can' : t.game.can (project t.cut (project d B))) : False := by
    refine r ?_ ?_ can'
    · intro x a
      by_cases h : x = d.neg p
      · exact h.symm ▸ off
      · exact act x (.inr ⟨a,h⟩)
    · rintro x ⟨k,a⟩
      by_cases h : x = d.neg p
      · subst x
        exact off' ((d.closed _).mp k)
      · exact live x ⟨k, .inr ⟨a,h⟩⟩
  have left (h : ¬(t.cut.keep p ∧ d.keep p)) :
      t.game.can (project t.cut (project d A)) := by
    apply t.game.forget _ _ _ can
    rintro x ⟨i,j,a⟩
    exact ⟨i,j,.inl ⟨a,fun e => h (e ▸ And.intro i j)⟩⟩
  have right (h : ¬(t.cut.keep p ∧ d.keep p)) :
      t.game.can (project t.cut (project d B)) := by
    apply t.game.forget _ _ _ can
    rintro x ⟨i,j,a⟩
    refine ⟨i,j,.inr ⟨a,?_⟩⟩
    intro e
    subst x
    rw [t.same] at i
    exact h ⟨(t.cut.closed _).mp i, (d.closed _).mp j⟩
  by_cases k : d.keep p
  · have kl := d.free p k
    have kr := d.free _ ((d.closed _).mpr k)
    by_cases v : t.cut.keep p
    · have vl := t.cut.free p v
      have vr : ¬t.cut.yes (d.neg p) := by
        rw [t.same]
        exact t.cut.free _ ((t.cut.closed _).mpr v)
      rcases t.game.answer Q size can p v with a|b
      · apply yesL kl (fun _ => vl)
        apply t.game.forget _ _ _ a
        rintro x ⟨i,j,c⟩
        by_cases e : x = p
        · exact .inr e
        · exact .inl ⟨i,j,.inl ⟨c,e⟩⟩
      · apply yesR kr (fun _ => vr)
        apply t.game.forget _ _ _ b
        rintro x ⟨i,j,c⟩
        by_cases e : x = d.neg p
        · exact .inr (by rw [← t.same]; exact e)
        · exact .inl ⟨i,j,.inr ⟨c,e⟩⟩
    · rcases t.cut.total p v with q|q
      · apply yesR kr _ (right (fun z => v z.1))
        intro _
        rw [t.same]
        exact t.cut.consistent p q
      · exact yesL kl (fun _ x => t.cut.consistent p x q) (left (fun z => v z.1))
  · rcases d.total p k with q|q
    · exact yesR (d.consistent p q) (fun z => (k z).elim) (right (fun z => k z.2))
    · exact yesL (fun x => d.consistent p x q) (fun z => (k z).elim) (left (fun z => k z.2))


/-- For every possible composition above the node, its projection is
unchanged and it stays safe if no charged projection is hit. -/
theorem invariant (stable : Stable F allow) (incl : Sub (restricted d F) G)
    (t : Trial d G) (quiet : ∀ X ∈ P, ¬hit t X) (e : Explain d F allow P Γ C) :
    Sub Γ F → ∀ s : Perm d, Compatible F Γ s →
      project d C = project d (rename s C) ∧ Safe t (rename s C) := by
  induction e with
  | input a =>
    intro _ s h
    obtain ⟨mem,eq⟩ := h _ a
    refine ⟨eq,?_⟩
    intro active1 active2
    exact t.game.avoid _ (incl _ ⟨_,mem,active1,rfl⟩) active2
  | @cut Γ A B p _ _ pv m i j =>
    intro sg s h
    obtain ⟨ea,sa⟩ := i sg s h
    obtain ⟨eb,sb⟩ := j sg s h
    have eq := unchanged pv ea eb
    refine ⟨eq,?_⟩
    have no := quiet _ m
    rw [eq, distributed] at no
    rw [distributed]
    exact cutSafe sa sb no
  | @copy Δ Γ C m ok sf img _ i =>
    intro sg s h
    have tag : ∀ X, Δ X → Γ (rename m X) := fun X a => img _ ⟨X,a,rfl⟩
    have inner : Compatible F Δ m := by
      intro X a
      have f : F (rename m X) := by
        -- The image is a premise of this node. Its own history is static.
        exact sg _ (tag X a)
      exact ⟨f,stable _ ok X (sf _ a) f⟩
    have both : Compatible F Δ (after s m) := by
      intro X a
      obtain ⟨f,eq⟩ := h _ (tag X a)
      exact ⟨f,(inner X a).2.trans eq⟩
    obtain ⟨eq,safe⟩ := i sf (after s m) both
    exact ⟨(i sf m inner).1.symm.trans eq,safe⟩


/-- Each trial catches a charged projection. There are no temporal
indices in this conclusion or its premise. -/
theorem witness (stable : Stable F allow) (incl : Sub (restricted d F) G)
    (e : Explain d F allow P F empty) (t : Trial d G) :
    ∃ C ∈ P, hit t C := by
  apply Classical.byContradiction
  intro absent
  have quiet : ∀ X ∈ P, ¬hit t X := fun X m h => absent ⟨X,m,h⟩
  have base : Compatible F F (ident d) := fun _ h => ⟨h,rfl⟩
  have safe : Safe t empty := (invariant stable incl t quiet e (fun _ z => z) _ base).2
  have eq : project t.cut (project d empty) = empty := by
    funext x
    simp [project,empty]
  exact safe (fun _ h => h.elim) (fun _ h => h.2.elim) (eq.symm ▸ t.game.root)

/-- A union bound with an arbitrary list of trials. Only the projected
labels are counted. The witness need not be unique. -/
theorem count (stable : Stable F allow) (incl : Sub (restricted d F) G)
    (e : Explain d F allow P F empty) (seeds : List (Trial d G))
    (a b : Nat) (survive : ∀ C, a * mass (fun t => hit t C) seeds ≤ b) :
    a * seeds.length ≤ P.length * b := by
  have k := unionBound hit seeds P a b survive
  rwa [massFull _ _ (fun t _ => witness stable incl e t)] at k

theorem ratio (stable : Stable F allow) (incl : Sub (restricted d F) G)
    (e : Explain d F allow P F empty) (seeds : List (Trial d G))
    (a b total : Nat) (len : seeds.length = total) (pos : 0 < total)
    (survive : ∀ C, a * mass (fun t => hit t C) seeds ≤ b * total) :
    a ≤ b * P.length := by
  have q := count stable incl e seeds a _ survive
  rw [len, ← Nat.mul_assoc, Nat.mul_comm P.length b] at q
  exact Nat.le_of_mul_le_mul_right q pos

open OneMore

/-- All signed moves within the lower support budget. The odd support
case has the sharper base 3/2. -/
theorem support (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s)
    {labels : List (Clause Lit)}
    (e : Explain baseCut (FA n s) (allowLow s) labels (FA n s) empty) :
    (2 * bOf s) ^ (n/2) ≤ (bOf s + 1) ^ (n/2) * labels.length := by
  exact ratio (stableA hs) (fun _ a => a) e
    ((funs (fun _ => (0,true)) (allα (bOf s)) (allBV n)).map (mkTrial n s hn hs))
    _ _ ((2 * bOf s) ^ (allBV n).length) (by simp [length_funs, length_allα])
    (Nat.pow_pos (by have := bOf_cases s; omega)) (hit_bound n s hn hs)

theorem paddedSupport (n s k : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s)
    {labels : List (Clause Lit)}
    (e : Explain baseCut (Review.padded n s k) (allowLow s) labels (Review.padded n s k) empty) :
    (2 * bOf s) ^ (n/2) ≤ (bOf s + 1) ^ (n/2) * labels.length := by
  have incl : Sub (restricted baseCut (Review.padded n s k)) (restricted baseCut (FA n s)) := by
    rw [Review.padProjection]
    exact fun _ a => a
  exact ratio (Review.paddedStable n s k hs) incl e
    ((funs (fun _ => (0,true)) (allα (bOf s)) (allBV n)).map (mkTrial n s hn hs))
    _ _ ((2 * bOf s) ^ (allBV n).length) (by simp [length_funs, length_allα])
    (Nat.pow_pos (by have := bOf_cases s; omega)) (hit_bound n s hn hs)

theorem signs (n r : Nat) (hn : 3 ≤ n) (hr : 1 ≤ r)
    {labels : List (Clause Lit)}
    (e : Explain baseCut (SignHierarchy.input n r) (SignHierarchy.cost (r-1))
      labels (SignHierarchy.input n r) empty) :
    4 ^ (n/2) ≤ 3 ^ (n/2) * labels.length := by
  exact ratio (SignHierarchy.stable n r hr) (SignHierarchy.restriction n r) e
    ((funs (fun _ => (0,true)) (allα 2) (allBV n)).map (mkTrial n 2 hn (by decide)))
    _ _ (4 ^ (allBV n).length) (by simp [length_funs, length_allα])
    (Nat.pow_pos (by decide)) (hit_bound n 2 hn (by decide))

theorem swap (n : Nat) (hn : 3 ≤ n)
    {labels : List (Clause Lit)}
    (e : Explain baseCut (FS n) (SignHierarchy.cost 1) labels (FS n) empty) :
    4 ^ (n/2) ≤ 3 ^ (n/2) * labels.length := by
  have fix : Stable (d := baseCut) (FS n) (SignHierarchy.cost 1) :=
    fun s ok => Review.oneNegStable n s ((Hierarchies.one_sign s).mp ok)
  exact ratio fix (fun _ a => a) e
    ((funs (fun _ => (0,true)) (allα 2) (allBV n)).map (mkTrialS n hn))
    _ _ (4 ^ (allBV n).length) (by simp [length_funs, length_allα])
    (Nat.pow_pos (by decide)) (hit_boundS n hn)


/-! Fixed histories, with arbitrary weakening and tautological clauses.
Count only resolutions. Measured keeps the choice of rule explicit since
the same line could have been obtained by two different rules. -/

inductive Measured (d : Cut L) (F : Family L) (R : Perm d → Prop) :
    List (Entry L) → Nat → Prop
  | start : Measured d F R [] 0
  | input {q : List (Entry L)} {k : Nat} {C : Clause L} {Γ : Family L} :
      Measured d F R q k → Γ C → Sub Γ F → Measured d F R (⟨Γ,C⟩ :: q) k
  | cut {q : List (Entry L)} {k : Nat} {i j : Entry L} {p : L} {Γ : Family L} :
      Measured d F R q k → i ∈ q → j ∈ q → i.out p → j.out (d.neg p) →
      Sub i.src Γ → Sub j.src Γ → Sub Γ F →
      Measured d F R (⟨Γ,resolve d i.out j.out p⟩ :: q) (k+1)
  | copy {q : List (Entry L)} {k : Nat} {i : Entry L} {Γ : Family L} (s : Perm d) :
      Measured d F R q k → i ∈ q → R s → Sub (image s i.src) Γ → Sub Γ F →
      Measured d F R (⟨Γ,rename s i.out⟩ :: q) k
  | widen {q : List (Entry L)} {k : Nat} {i : Entry L} {Γ : Family L} {C : Clause L} :
      Measured d F R q k → i ∈ q → Sub i.out C → Sub i.src Γ → Sub Γ F →
      Measured d F R (⟨Γ,C⟩ :: q) k

/-- Ignoring the counter gives exactly the original broad proof system. -/
theorem counted {q : List (Entry L)} : Review.Loose d F allow q ↔
    ∃ k, Measured d F allow q k ∧ k ≤ q.length := by
  constructor
  · intro l
    induction l with
    | nil => exact ⟨0,.start,Nat.le_refl _⟩
    | @push q i _ step ih =>
      obtain ⟨k,v,h⟩ := ih
      cases step with
      | input _ _ a b => exact ⟨k,.input v a b,Nat.le.step h⟩
      | cut i j x Γ a b c e f g h' =>
        exact ⟨k+1,.cut v a b c e f g h',Nat.succ_le_succ h⟩
      | copy i s Γ a b c e => exact ⟨k,.copy s v a b c e,Nat.le.step h⟩
      | widen i Γ C a b c e => exact ⟨k,.widen v a b c e,Nat.le.step h⟩
  · rintro ⟨k,v,bound⟩
    clear bound
    induction v with
    | start => exact .nil
    | input _ a b ih => exact .push ih (.input _ _ a b)
    | cut _ a b c e f g j ih => exact .push ih (.cut _ _ _ _ a b c e f g j)
    | copy s _ a b c e ih => exact .push ih (.copy _ s _ a b c e)
    | widen _ a b c e ih => exact .push ih (.widen _ _ _ a b c e)

theorem more {Q : List (Clause L)} (inc : ∀ X ∈ P, X ∈ Q)
    (e : Explain d F allow P Γ C) : Explain d F allow Q Γ C := by
  induction e with
  | input a => exact .input a
  | cut _ _ pv m i j => exact .cut i j pv (inc _ m)
  | copy s ok sf img _ i => exact .copy s ok sf img i

def Carried (d : Cut L) (F : Family L) (allow : Perm d → Prop)
    (P : List (Clause L)) (i : Entry L) :=
  Sub i.src F ∧ (Review.Clean d i.out →
    ∃ D, Sub D i.out ∧ Explain d F allow P i.src D)

theorem carriedMore {Q : List (Clause L)} {i : Entry L} (inc : ∀ X ∈ P, X ∈ Q)
    (h : Carried d F allow P i) : Carried d F allow Q i := by
  refine ⟨h.1,fun clean => ?_⟩
  obtain ⟨D,s,e⟩ := h.2 clean
  exact ⟨D,s,more inc e⟩

theorem contained {i : Entry L} (h : Carried d F allow P i)
    (a : Sub i.out C) (b : Sub i.src Γ) (c : Sub Γ F) :
    Carried d F allow P ⟨Γ,C⟩ := by
  refine ⟨c,fun clean => ?_⟩
  obtain ⟨D,s,e⟩ := h.2 (fun x u v => clean x (a x u) (a _ v))
  exact ⟨D,fun x k => a _ (s x k),enlarge e b⟩

/-- A clean resolvent either contains a parent, or still needs a cut
of two clean parents. Selected subclauses can also lose the pivot.
At worst we add the one projected label of this strengthened cut. -/
theorem charge (nf : ∀ x, x ≠ d.neg x) {i j : Entry L} (p : L)
    (l : Carried d F allow P i) (r : Carried d F allow P j)
    (u : Sub i.src Γ) (v : Sub j.src Γ) (sf : Sub Γ F) :
    ∃ Q : List (Clause L), Q.length ≤ P.length + 1 ∧ (∀ X ∈ P, X ∈ Q) ∧
      Carried d F allow Q ⟨Γ,resolve d i.out j.out p⟩ := by
  let R := resolve d i.out j.out p
  have stay (a : Carried d F allow P ⟨Γ,R⟩) :
      ∃ Q : List (Clause L), Q.length ≤ P.length + 1 ∧ (∀ X ∈ P, X ∈ Q) ∧
        Carried d F allow Q ⟨Γ,R⟩ :=
    ⟨P,Nat.le_succ _,fun _ z => z,a⟩
  by_cases good : Review.Clean d R
  · rcases Review.cutCases nf good with a|b|⟨cl,cr⟩
    · exact stay (contained l a u sf)
    · exact stay (contained r b v sf)
    obtain ⟨D,dl,el⟩ := l.2 cl
    obtain ⟨E,er,ee⟩ := r.2 cr
    by_cases inD : D p
    · by_cases inE : E (d.neg p)
      · have pivot : Pivot d D E p := by
          refine ⟨inD,inE,?_⟩
          intro x a b
          apply Classical.byContradiction
          intro ne
          apply good x (.inl ⟨dl _ a,ne⟩)
          refine .inr ⟨er _ b,?_⟩
          intro eq
          apply ne
          simpa only [d.inv] using congrArg d.neg eq
        let W := resolve d D E p
        let Q := project d W :: P
        have inc : ∀ X ∈ P, X ∈ Q := fun _ h => List.mem_cons_of_mem _ h
        refine ⟨Q,Nat.le_refl _,inc,sf,fun _ => ⟨W,?_,?_⟩⟩
        · rintro x (⟨a,h⟩|⟨a,h⟩)
          · exact .inl ⟨dl _ a,h⟩
          · exact .inr ⟨er _ a,h⟩
        · exact .cut (more inc (enlarge el u)) (more inc (enlarge ee v)) pivot List.mem_cons_self
      · exact stay ⟨sf,fun _ =>
          ⟨E,fun x a => .inr ⟨er x a,fun h => inE (h ▸ a)⟩,enlarge ee v⟩⟩
    · exact stay ⟨sf,fun _ =>
        ⟨D,fun x a => .inl ⟨dl x a,fun h => inD (h ▸ a)⟩,enlarge el u⟩⟩
  · exact stay ⟨sf,fun c => (good c).elim⟩


/-- Select strengthened conclusions chronologically. No label is
added at a copy, a weakening, or an input. -/
theorem selectLabels (nf : ∀ x, x ≠ d.neg x)
    {q : List (Entry L)} {k : Nat} (v : Measured d F allow q k) :
    ∃ P : List (Clause L), P.length ≤ k ∧ ∀ i ∈ q, Carried d F allow P i := by
  induction v with
  | start => exact ⟨[],Nat.le_refl _,by simp⟩
  | input _ a sf ih =>
    obtain ⟨P,h,c⟩ := ih
    refine ⟨P,h,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|m
    · exact ⟨sf,fun _ => ⟨_,fun _ z => z,.input a⟩⟩
    · exact c i m
  | @cut q k i j p Γ _ a b _ _ u v sf ih =>
    obtain ⟨P,h,c⟩ := ih
    obtain ⟨Q,len,inc,new⟩ := charge nf p (c i a) (c j b) u v sf
    refine ⟨Q,Nat.le_trans len (Nat.succ_le_succ h),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact new
    · exact carriedMore inc (c x m)
  | @copy q k i Γ s _ a ok img sf ih =>
    obtain ⟨P,h,c⟩ := ih
    refine ⟨P,h,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · refine ⟨sf,fun clean => ?_⟩
      have source : Review.Clean d i.out := by
        intro y b f
        apply clean (s.f y)
        · simpa only [rename,s.gf]
        · simpa only [rename,s.sign,s.gf]
      obtain ⟨D,sub,prev⟩ := (c _ a).2 source
      exact ⟨rename s D,fun z t => sub (s.g z) t,.copy s ok (c _ a).1 img prev⟩
    · exact c x m
  | widen _ a b u sf ih =>
    obtain ⟨P,h,c⟩ := ih
    refine ⟨P,h,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|m
    · exact contained (c _ a) b u sf
    · exact c x m

theorem chargeOnlyCuts {H : Family Lit} {rule : Perm baseCut → Prop}
    {q : List (Entry Lit)} {k : Nat}
    (m : Measured baseCut H rule q k) (endLine : Review.Refutes q) :
    ∃ P : List (Clause Lit), P.length ≤ k ∧ Explain baseCut H rule P H empty := by
  have nf : ∀ x, x ≠ baseCut.neg x := by
    rintro ⟨a,t⟩
    cases t <;> simp [baseCut,negL]
  obtain ⟨P,h,c⟩ := selectLabels nf m
  obtain ⟨i,a,eq⟩ := endLine
  obtain ⟨sf,select⟩ := c i a
  rw [eq] at select
  obtain ⟨D,z,e⟩ := select (fun _ x => False.elim x)
  have f : D = empty := by
    funext x
    exact propext ⟨z x, fun b => False.elim b⟩
  rw [f] at e
  exact ⟨P,h,enlarge e sf⟩

def Needs (H : Family Lit) (rule : Perm baseCut → Prop) (a b : Nat) :=
  ∀ (q : List (Entry Lit)) (k : Nat), Measured baseCut H rule q k → Review.Refutes q →
    a ≤ b * k

theorem byCuts {H : Family Lit} {rule : Perm baseCut → Prop} {a b : Nat}
    (bound : ∀ {P}, Explain baseCut H rule P H empty → a ≤ b * P.length) :
    Needs H rule a b := by
  intro q k m r
  obtain ⟨P,h,e⟩ := chargeOnlyCuts m r
  exact Nat.le_trans (bound e) (Nat.mul_le_mul_left b h)

theorem supportCuts (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) :
    Needs (FA n s) (allowLow s) ((2 * bOf s) ^ (n/2)) ((bOf s + 1) ^ (n/2)) :=
  byCuts (support n s hn hs)

theorem paddedCuts (n s k : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) :
    Needs (Review.padded n s k) (allowLow s) ((2 * bOf s) ^ (n/2)) ((bOf s + 1) ^ (n/2)) :=
  byCuts (paddedSupport n s k hn hs)

theorem signCuts (n r : Nat) (hn : 3 ≤ n) (hr : 1 ≤ r) :
    Needs (SignHierarchy.input n r) (SignHierarchy.cost (r-1)) (4 ^ (n/2)) (3 ^ (n/2)) :=
  byCuts (signs n r hn hr)

theorem swapCuts (n : Nat) (hn : 3 ≤ n) :
    Needs (FS n) (SignHierarchy.cost 1) (4 ^ (n/2)) (3 ^ (n/2)) :=
  byCuts (swap n hn)

end Histories
