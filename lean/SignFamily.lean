import ExactSize

/- Number of reversed signs per global step versus unrestricted local support.
   Each positive comparison has two mixed-sign data variants. Two opposite guard polarities
   with distinct labels make the signed swap a global automorphism. -/
namespace SignHierarchy
open OneMore StaticProjection Review

def cost (r : Nat) (σ : Perm baseCut) :=
  ∃ vs : List Var, vs.length ≤ r ∧ ∀ y, (σ.f y).2 ≠ y.2 → y.1 ∈ vs

def anchor : List BLit → BV
  | [] => .z 0 0
  | a::B => if swp a then a.1 else anchor B

theorem anchor_spec (B : List BLit) :
    (isX (anchor B) = true ∧ (anchor B,true) ∈ B) ∨
    (anchor B = .z 0 0 ∧ ∀ l ∈ B, swp l = false) := by
  induction B with
  | nil => simp [anchor]
  | cons a t ih =>
    rw [anchor]; split
    · rename_i h
      simp only [swp,Bool.and_eq_true] at h
      exact .inl ⟨h.1,List.mem_cons.mpr (.inl (Prod.ext rfl h.2.symm))⟩
    · rename_i h
      rcases ih with ⟨i,m⟩|⟨e,all⟩
      · exact .inl ⟨i,List.mem_cons_of_mem _ m⟩
      · right
        refine ⟨e,?_⟩
        intro l hl
        rcases List.mem_cons.mp hl with rfl|u
        · exact Bool.eq_false_iff.mpr h
        · exact all _ u

theorem anchor_of {n : Nat} {B : List BLit} (hb : B ∈ baseF n) {l : BLit}
    (m : l ∈ B) (h : swp l = true) : l = (anchor B,true) := by
  rcases anchor_spec B with ⟨i,t⟩|⟨_,u⟩
  · exact swp_unique hb m t h (by simp [swp,i])
  · rw [u _ m] at h; contradiction

def pick (B : List BLit) (ch : BLit → Nat) : Nat :=
  if isX (anchor B) then ch (anchor B,true) else 0

def Legal (B : List BLit) (ch : BLit → Nat) := ∀ l ∈ B, ch l < 2

theorem pick_lt {B : List BLit} {ch : BLit → Nat} (h : Legal B ch) : pick B ch < 2 := by
  rcases anchor_spec B with ⟨i,m⟩|⟨e,_⟩
  · simpa [pick,i] using h _ m
  · simp [pick,e,isX]


def gv (v : BV) (i : Nat) : Var := .vpad (v,true) 0 i
def guardLit (v : BV) (t : Bool) (i : Nat) : Lit := (gv v i, t)
def data (B : List BLit) (ch : BLit → Nat) : List Lit :=
  B.flatMap fun l => gl l.2 (ch l) l.1
def tag (n : Nat) (B : List BLit) (ch : BLit → Nat) (u : Bool) :=
  2 * label n B ch + u.toNat
def labels (n : Nat) (B : List BLit) (ch : BLit → Nat) (u : Bool) :=
  (List.range (7 * tag n B ch u)).map (fun i => (padV i,true))
def polarity (B : List BLit) (ch : BLit → Nat) (u : Bool) := xor (pick B ch == 0) u
def guards (r : Nat) (B : List BLit) (ch : BLit → Nat) (u : Bool) :=
  (List.range r).map (guardLit (anchor B) (polarity B ch u))
def rows (n r : Nat) (B : List BLit) (ch : BLit → Nat) (u : Bool) :=
  data B ch ++ (labels n B ch u ++ guards r B ch u)
def main (n r : Nat) (B : List BLit) (ch : BLit → Nat) (u : Bool) : Clause Lit :=
  fun l => l ∈ rows n r B ch u
def edge (v : BV) (i : Nat) (t : Bool) := [guardLit v (!t) i,guardLit v t 0]
def aux (n r : Nat) (L : List Lit) :=
  (∃ i, i < 14 * (labelList n).length ∧ L = [(padV i,false)]) ∨
  (∃ v ∈ allBV n, ∃ i, 0 < i ∧ i < r ∧ ∃ t, L = edge v i t)
def input (n r : Nat) : Family Lit := fun A =>
  (∃ B ∈ baseF n, ∃ ch, Legal B ch ∧ ∃ u, A = main n r B ch u) ∨
  (∃ L, aux n r L ∧ A = (· ∈ L))

theorem data_eq {B : List BLit} {ch : BLit → Nat} (vch : Legal B ch) (y : Lit) :
    y ∈ data B ch ↔ DL 2 ch (· ∈ B) y := by
  rcases y with ⟨y,τ⟩
  cases y with
  | data v k =>
    simp only [data,List.mem_flatMap,DL,LL,emptyG,Bool.false_eq_true,and_false,or_false]
    constructor
    · rintro ⟨l,h,g⟩
      obtain ⟨e,u⟩ := (mem_gl (vch l h)).mp g
      exact ⟨l,h,e.symm,u⟩
    · rintro ⟨l,h,e,u⟩
      exact ⟨l,h,(mem_gl (vch l h)).mpr ⟨e.symm,u⟩⟩
  | lpad | vpad => simp [data,gl,DL,LL]

theorem main_eq {n r : Nat} {B : List BLit} {ch : BLit → Nat} (vch : Legal B ch)
    {u : Bool} (y : Lit) :
    main n r B ch u y ↔ DL 2 ch (· ∈ B) y ∨
      y ∈ labels n B ch u ∨ y ∈ guards r B ch u := by
  simp only [main,rows,List.mem_append,data_eq vch]

theorem Dmem {B : List BLit} {ch : BLit → Nat} {y : Lit} (h : y ∈ data B ch) :
    ∃ v k τ, y = (.data v k,τ) := by
  obtain ⟨l,_,u⟩ := List.mem_flatMap.mp h
  simp [gl] at u
  rcases u with rfl|rfl <;> exact ⟨_,_,_,rfl⟩

theorem labelEq {n : Nat} {B : List BLit} {f g : BLit → Nat}
    (h : ∀ l ∈ B, swp l = false → f l = g l) :
    label n B f = label n B g := by
  have v : vals B f = vals B g := by
    apply List.map_congr_left
    intro l m
    cases t : swp l <;> simp [h l m,t]
  rw [label,label,v]

theorem mainCongr {n r : Nat} {B : List BLit} {f g : BLit → Nat}
    {u : Bool} (e : ∀ l ∈ B, f l = g l) : main n r B f u = main n r B g u := by
  have a : data B f = data B g := flatMap_congr' (fun l h => by rw [e l h])
  have b : label n B f = label n B g := labelEq (fun l h _ => e l h)
  have c : pick B f = pick B g := by
    rcases anchor_spec B with ⟨i,h⟩|⟨t,_⟩
    · simp [pick,i,e _ h]
    · simp [pick,t,isX]
  funext y
  simp only [main,rows,labels,guards,polarity,tag,a,b,c]

end SignHierarchy
