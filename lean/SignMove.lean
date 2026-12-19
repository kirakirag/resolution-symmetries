import SignLower

/- A global involution on a comparison block. It exchanges the two
   data variables positively and reverses the r guard signs. -/
namespace SignHierarchy
open OneMore StaticProjection Review

def turn (r : Nat) (x : BV) : Lit → Lit
  | (.data v k,t) => if v = x ∧ k < 2 then (.data v (1-k),t) else (.data v k,t)
  | (.vpad l j i,t) =>
    if l = (x,true) ∧ j = 0 ∧ i < r then (.vpad l j i,!t) else (.vpad l j i,t)
  | z => z

theorem turn_inv (r : Nat) (x : BV) (y : Lit) : turn r x (turn r x y) = y := by
  rcases y with ⟨y,t⟩
  cases y with
  | data v k =>
    by_cases h : v = x ∧ k < 2
    · obtain ⟨rfl,u⟩ := h
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl|rfl <;> simp [turn]
    · simp [turn,h]
  | vpad l j i =>
    by_cases h : l = (x,true) ∧ j = 0 ∧ i < r <;> simp [turn,h]
  | lpad => rfl

def move (r : Nat) (x : BV) : Perm baseCut where
  f := turn r x
  g := turn r x
  gf := turn_inv r x
  fg := turn_inv r x
  sign := by
    rintro ⟨y,t⟩
    cases y with
    | data v k =>
      by_cases h : v = x ∧ k < 2 <;> simp [turn,h,baseCut,negL]
    | vpad l j i =>
      simp only [baseCut,negL,turn]; split <;> rfl
    | lpad => rfl

def allow (r : Nat) (σ : Perm baseCut) :=
  cost r σ ∧ SupportAtMost Prod.fst (2+r) σ

theorem move_allow (r : Nat) (x : BV) : allow r (move r x) := by
  constructor
  · refine ⟨(List.range r).map (gv x),by simp,?_⟩
    rintro ⟨y,t⟩ ne
    cases y with
    | data v k =>
      by_cases h : v = x ∧ k < 2 <;> simp [move,turn,h] at ne
    | vpad l j i =>
      by_cases h : l = (x,true) ∧ j = 0 ∧ i < r
      · exact List.mem_map.mpr ⟨i,List.mem_range.mpr h.2.2,by simp [gv,h.1,h.2.1]⟩
      · simp [move,turn,h] at ne
    | lpad => exact absurd rfl ne
  · refine ⟨[.data x 0,.data x 1] ++ (List.range r).map (gv x),by simp; omega,?_⟩
    rintro ⟨y,t⟩ ne
    cases y with
    | data v k =>
      by_cases h : v = x ∧ k < 2
      · obtain ⟨rfl,b⟩ := h
        have : k = 0 ∨ k = 1 := by omega
        rcases this with rfl|rfl <;> simp
      · exact absurd (by simp [move,turn,h]) ne
    | vpad l j i =>
      by_cases h : l = (x,true) ∧ j = 0 ∧ i < r
      · obtain ⟨rfl,rfl,u⟩ := h
        simp [gv,u]
      · exact absurd (by simp [move,turn,h]) ne
    | lpad => exact absurd rfl ne

theorem move_gl {r : Nat} {x : BV} {ch : BLit → Nat} (l : BLit) (b : ch l < 2) (y : Lit) :
    y ∈ gl l.2 (swc x ch l) l.1 ↔ ∃ z ∈ gl l.2 (ch l) l.1, (move r x).f z = y := by
  rcases l with ⟨v,t⟩
  have q : ch (v,t) = 0 ∨ ch (v,t) = 1 := by omega
  by_cases e : v = x
  · subst v
    cases t <;> rcases q with q|q <;> simp [gl,swc,move,turn,q,eq_comm,or_comm]
  · simp [gl,swc,move,turn,Ne.symm e,eq_comm]


theorem move_guard {r i : Nat} (h : i < r) {x v : BV} {t : Bool} :
    (move r x).f (guardLit v t i) = guardLit v (if v = x then !t else t) i := by
  by_cases e : v = x <;> simp [move,turn,guardLit,gv,e,h]

theorem guard_index {B : List BLit} {x : BV} (hx : isX x = true)
    {ch : BLit → Nat} (b : Legal B ch) {u : Bool} :
    polarity B (swc x ch) u = if anchor B = x then !(polarity B ch u) else polarity B ch u := by
  by_cases e : anchor B = x
  · have l := pick_lt b
    simp [pick,e,hx] at l
    have q : ch (x,true) = 0 ∨ ch (x,true) = 1 := by omega
    rcases q with q|q <;> cases u <;> simp [polarity,pick,swc,e,hx,q]
  · simp [polarity,pick,swc,e]

theorem old_of_image {σ : Perm baseCut} {C D : Clause Lit}
    (h : ∀ y, D y ↔ ∃ z, C z ∧ σ.f z = y) : rename σ C = D := by
  funext y
  apply propext
  rw [h]
  constructor
  · exact fun a => ⟨_,a,σ.fg y⟩
  · rintro ⟨z,a,rfl⟩
    rwa [rename,σ.gf]

theorem main_image {n r : Nat} {B : List BLit} {x : BV} (hx : isX x = true)
    {ch : BLit → Nat} (b : Legal B ch) {u : Bool} :
    rename (move r x) (main n r B ch u) = main n r B (swc x ch) u := by
  apply old_of_image
  intro y
  simp only [main,rows,List.mem_append,data,List.mem_flatMap,labels,guards,
    List.mem_map,List.mem_range,tag,label_swc hx,guard_index hx b]
  constructor
  · rintro (⟨l,m,t⟩ | ⟨i,u,rfl⟩ | ⟨i,u,rfl⟩)
    · obtain ⟨z,w,e⟩ := (move_gl (r := r) l (b _ m) y).mp t
      exact ⟨z,.inl ⟨l,m,w⟩,e⟩
    · exact ⟨_,.inr (.inl ⟨i,u,rfl⟩),rfl⟩
    · exact ⟨_,.inr (.inr ⟨i,u,rfl⟩),move_guard u⟩
  · rintro ⟨z,⟨l,m,t⟩ | ⟨i,u,rfl⟩ | ⟨i,u,rfl⟩,rfl⟩
    · exact .inl ⟨l,m,(move_gl l (b _ m) _).mpr ⟨z,t,rfl⟩⟩
    · exact .inr (.inl ⟨i,u,rfl⟩)
    · exact .inr (.inr ⟨i,u,(move_guard u).symm⟩)


theorem map_src {n r : Nat} {x : BV} (hx : isX x = true) :
    ∀ A, input n r A → input n r (rename (move r x) A) := by
  rintro A (⟨B,h,ch,b,u,rfl⟩|⟨L,h,rfl⟩)
  · exact .inl ⟨B,h,_,swc_lt b,u,main_image hx b⟩
  · refine .inr ⟨L.map (move r x).f,?_,old_of_image (fun _ => List.mem_map)⟩
    rcases h with ⟨i,b,rfl⟩|⟨v,m,i,b,u,t,rfl⟩
    · exact .inl ⟨i,b,rfl⟩
    · refine .inr ⟨v,m,i,b,u,if v = x then !t else t,?_⟩
      simp only [edge,List.map_cons,List.map_nil,move_guard u,move_guard (show 0 < r by omega)]
      split <;> rfl

theorem onto {n r : Nat} {x : BV} (hx : isX x = true) :
    image (move r x) (input n r) = input n r := by
  funext C
  apply propext
  constructor
  · rintro ⟨D,h,rfl⟩
    exact map_src hx _ h
  · intro h
    refine ⟨_,map_src hx C h,?_⟩
    funext y
    simp only [rename,move,turn_inv]

theorem move_LL {r : Nat} {x : BV} {ch : BLit → Nat} {A : BLit → Prop}
    (a : Avoid A x) : rename (move r x) (LL 2 ch A x (Dg 2 0)) = LL 2 ch A x (Dg 2 1) := by
  funext y
  rcases y with ⟨y,t⟩
  cases y with
  | data v k =>
    by_cases h : v = x ∧ k < 2
    · obtain ⟨rfl,u⟩ := h
      have n : ∀ l, A l → ¬l.1 = v := a
      have no (j : Nat) : ¬∃ l, A l ∧ l.1 = v ∧ gadB 2 l.2 (ch l) j t = true := by
        rintro ⟨l,m,e,_⟩; exact n l m e
      have : k = 0 ∨ k = 1 := by omega
      simp only [rename,move,turn, u, and_self, ite_true,LL,no,false_or]
      rcases this with rfl|rfl <;> cases t <;> simp [Dg,gadB]
    · simp [rename,move,turn,LL,h,and_assoc.symm]
  | lpad => rfl
  | vpad l j i => simp only [rename,move,turn]; split <;> rfl

end SignHierarchy
