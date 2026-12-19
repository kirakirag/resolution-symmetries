import Std

/-!
# The base formula `F_n` (modified graph ordering principle) and its width obstruction

Base variables: `x j i` ("j precedes i") and chain variables `z i t`.
Vertices are natural numbers `< n`.  The concrete CNF `baseF n` is a list of clauses
(lists of signed literals; `true` = positive).

The main results:
* `baseF_avoid` : for `n ≥ 3` no admissible assignment falsifies an input clause;
* `extendB`     : an admissible assignment falsifying a clause on fewer than `w`
                   variables (`2w ≤ n`) extends to any further (valid) variable.
These are exactly the hypotheses of a width obstruction (Lemma 2 of the paper).
-/

namespace OneMore

inductive BV where
  | x (j i : Nat)
  | z (i t : Nat)
deriving DecidableEq, Repr

abbrev BLit := BV × Bool

/-- the vertex in slot `t` (1 ≤ t ≤ n-1) of the increasing list of vertices `≠ i` -/
def pv (i t : Nat) : Nat := if t - 1 < i then t - 1 else t
/-- the slot of vertex `j ≠ i` -/
def sl (i j : Nat) : Nat := if j < i then j + 1 else j

theorem pv_sl {i j : Nat} (h : j ≠ i) : pv i (sl i j) = j := by
  unfold pv sl; split <;> split <;> omega

theorem pv_ne {i t : Nat} (h : 1 ≤ t) : pv i t ≠ i := by
  unfold pv; split <;> omega

theorem pv_lt {n i t : Nat} (h : t + 1 ≤ n) : pv i t < n := by
  unfold pv; split <;> omega

def antisym (i j : Nat) : List BLit := [(.x i j, false), (.x j i, false)]
def transC (i j k : Nat) : List BLit := [(.x i j, false), (.x j k, false), (.x i k, true)]
def chainC (n i t : Nat) : List BLit :=
  (if 2 ≤ t then [(.z i (t-1), false)] else []) ++ [(.x (pv i t) i, true)] ++
  (if t + 2 ≤ n then [(.z i t, true)] else [])

/-- The explicit CNF `F_n`. -/
def baseF (n : Nat) : List (List BLit) :=
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j =>
     if i = j then [] else [antisym i j]) ++
  ((List.range n).flatMap fun i => (List.range n).flatMap fun j =>
     (List.range n).flatMap fun k =>
     if i = j ∨ j = k ∨ i = k then [] else [transC i j k]) ++
  ((List.range n).flatMap fun i => (List.range (n-1)).map fun t => chainC n i (t+1))

theorem mem_baseF {n : Nat} {B : List BLit} : B ∈ baseF n ↔
    (∃ i j, i < n ∧ j < n ∧ i ≠ j ∧ B = antisym i j) ∨
    (∃ i j k, i < n ∧ j < n ∧ k < n ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ B = transC i j k) ∨
    (∃ i t, i < n ∧ 1 ≤ t ∧ t + 1 ≤ n ∧ B = chainC n i t) := by
  simp only [baseF, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ((⟨i,hi,j,hj,h⟩ | ⟨i,hi,j,hj,k,hk,h⟩) | ⟨i,hi,t,ht,rfl⟩)
    · split at h
      · simp at h
      · simp at h; exact .inl ⟨i,j,hi,hj,by assumption,h⟩
    · split at h
      · simp at h
      · simp at h; exact .inr (.inl ⟨i,j,k,hi,hj,hk,by omega,by omega,by omega,h⟩)
    · exact .inr (.inr ⟨i,t+1,hi,by omega,by omega,rfl⟩)
  · rintro (⟨i,j,hi,hj,ne,rfl⟩ | ⟨i,j,k,hi,hj,hk,a,b,c,rfl⟩ | ⟨i,t,hi,t1,t2,rfl⟩)
    · exact .inl (.inl ⟨i,hi,j,hj,by simp [ne]⟩)
    · refine .inl (.inr ⟨i,hi,j,hj,k,hk,?_⟩)
      have : ¬ (i = j ∨ j = k ∨ i = k) := by omega
      simp [this]
    · exact .inr ⟨i,hi,t-1,by omega,by rw [Nat.sub_add_cancel t1]⟩

/-! ## Admissible assignments -/

/-- Value of a variable under a ranking `π` (smaller = earlier) and slot choice `f`. -/
def val (π f : Nat → Nat) : BV → Bool
  | .x j i => decide (π j < π i)
  | .z i t => decide (t < f i)

def chainOK (n : Nat) (π f : Nat → Nat) (i : Nat) : Prop :=
  1 ≤ f i ∧ f i + 1 ≤ n ∧ π (pv i (f i)) < π i

def touches (B : BLit → Prop) (i : Nat) : Prop := ∃ t σ, B (.z i t, σ)

/-- `B` is falsified by an admissible assignment on its variables. -/
def canB (n : Nat) (B : BLit → Prop) : Prop :=
  ∃ π f : Nat → Nat, (∀ i, touches B i → chainOK n π f i) ∧ ∀ l, B l → val π f l.1 ≠ l.2

theorem canB_empty (n : Nat) : canB n (fun _ => False) :=
  ⟨fun _ => 0, fun _ => 0, fun _ ⟨_,_,h⟩ => h.elim, fun _ h => h.elim⟩

theorem canB_mono {n : Nat} {A B : BLit → Prop} (sub : ∀ l, A l → B l) (h : canB n B) :
    canB n A := by
  obtain ⟨π,f,h1,h2⟩ := h
  exact ⟨π,f,fun i ⟨t,σ,hh⟩ => h1 i ⟨t,σ,sub _ hh⟩, fun l hl => h2 l (sub l hl)⟩

/-- No admissible assignment falsifies an input clause. -/
theorem baseF_avoid {n : Nat} (hn : 3 ≤ n) {B : List BLit} (hB : B ∈ baseF n) :
    ¬ canB n (fun l => l ∈ B) := by
  rintro ⟨π,f,ok,fals⟩
  rcases mem_baseF.mp hB with ⟨i,j,_,_,_,rfl⟩ | ⟨i,j,k,_,_,_,_,_,_,rfl⟩ | ⟨i,t,hi,t1,t2,rfl⟩
  · have a := fals (.x i j, false) (by simp [antisym])
    have b := fals (.x j i, false) (by simp [antisym])
    simp [val] at a b; omega
  · have a := fals (.x i j, false) (by simp [transC])
    have b := fals (.x j k, false) (by simp [transC])
    have c := fals (.x i k, true) (by simp [transC])
    simp [val] at a b c; omega
  · have tch : touches (fun l => l ∈ chainC n i t) i := by
      by_cases h2 : 2 ≤ t
      · exact ⟨t-1,false,by simp [chainC, h2]⟩
      · exact ⟨t,true,by simp [chainC]; omega⟩
    obtain ⟨f1,f2,f3⟩ := ok i tch
    have hx := fals (.x (pv i t) i, true) (by simp [chainC])
    simp [val] at hx
    have lo : t ≤ f i := by
      by_cases h2 : 2 ≤ t
      · have := fals (.z i (t-1), false) (by simp [chainC, h2])
        simp [val] at this; omega
      · omega
    have hi' : f i ≤ t := by
      by_cases h2 : t + 2 ≤ n
      · have := fals (.z i t, true) (by simp [chainC, h2])
        simp [val] at this; omega
      · omega
    have : f i = t := by omega
    rw [this] at f3
    omega

/-! ## Extension of admissible assignments -/

def smallB (w : Nat) (B : BLit → Prop) : Prop :=
  ∃ S : List BV, S.length + 1 ≤ w ∧ ∀ l, B l → l.1 ∈ S

def okV (n : Nat) : BV → Prop
  | .x j i => j < n ∧ i < n ∧ j ≠ i
  | .z i t => i < n ∧ 1 ≤ t ∧ t + 2 ≤ n

def addLit (B : BLit → Prop) (l : BLit) : BLit → Prop := fun y => B y ∨ y = l

theorem exists_not_mem (M : List Nat) (n : Nat) (h : M.length < n) : ∃ j, j < n ∧ j ∉ M := by
  apply Classical.byContradiction
  intro hne
  have sub : List.range n ⊆ M := by
    intro j hj
    apply Classical.byContradiction
    intro hm
    exact hne ⟨j, List.mem_range.mp hj, hm⟩
  have := (List.nodup_range).length_le_of_subset sub
  simp at this; omega

/-- points named by a queried variable -/
def pts (f : Nat → Nat) : BV → List Nat
  | .x a b => [a,b]
  | .z i _ => [i, pv i (f i)]

theorem length_pts_flat (f : Nat → Nat) (S : List BV) :
    (S.flatMap (pts f)).length ≤ 2 * S.length := by
  induction S with
  | nil => simp
  | cons v S ih =>
    cases v <;> simp only [pts, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] <;> omega

theorem touches_add {B : BLit → Prop} {l : BLit} {i : Nat} (h : touches (addLit B l) i) :
    touches B i ∨ ∃ t, l.1 = .z i t := by
  obtain ⟨t,σ,h⟩ := h
  rcases h with h | h
  · exact .inl ⟨t,σ,h⟩
  · exact .inr ⟨t, by rw [← h]⟩

theorem pick {n : Nat} {B : BLit → Prop} {v : BV} (π f : Nat → Nat)
    (h1 : ∀ i, touches B i ∨ (∃ t, v = .z i t) → chainOK n π f i)
    (h2 : ∀ l, B l → val π f l.1 ≠ l.2) :
    canB n (addLit B (v,true)) ∨ canB n (addLit B (v,false)) := by
  have t1 : ∀ σ i, touches (addLit B (v,σ)) i → chainOK n π f i :=
    fun σ i h => h1 i (touches_add h)
  cases hv : val π f v
  · refine .inl ⟨π,f,t1 true,?_⟩
    rintro l (hl | rfl)
    · exact h2 l hl
    · simp [hv]
  · refine .inr ⟨π,f,t1 false,?_⟩
    rintro l (hl | rfl)
    · exact h2 l hl
    · simp [hv]

/-- The extension strategy of the width argument. -/
theorem extendB {n w : Nat} (hw : 2 * w ≤ n) {B : BLit → Prop} (hs : smallB w B)
    (hc : canB n B) (v : BV) (hv : okV n v) :
    canB n (addLit B (v,true)) ∨ canB n (addLit B (v,false)) := by
  obtain ⟨π,f,ok,fals⟩ := hc
  cases v with
  | x a b =>
    apply pick π f _ fals
    rintro i (h | ⟨t,h⟩)
    · exact ok i h
    · cases h
  | z i t =>
    by_cases ti : touches B i
    · apply pick π f _ fals
      rintro i' (h | ⟨t',h⟩)
      · exact ok i' h
      · cases h; exact ok i ti
    · obtain ⟨S,hS,cov⟩ := hs
      have hlen : (i :: S.flatMap (pts f)).length < n := by
        have := length_pts_flat f S
        simp only [List.length_cons]; omega
      obtain ⟨j,jn,jm⟩ := exists_not_mem _ n hlen
      have ji : j ≠ i := fun e => jm (e ▸ List.mem_cons_self)
      have notN : ∀ y ∈ S, ∀ q ∈ pts f y, q ≠ j := by
        intro y hy q hq e
        apply jm
        apply List.mem_cons_of_mem
        exact List.mem_flatMap.mpr ⟨y,hy,e ▸ hq⟩
      let π' : Nat → Nat := fun y => if y = j then 0 else π y + 1
      let f' : Nat → Nat := fun y => if y = i then sl i j else f y
      have hπ : ∀ a b, a ≠ j → b ≠ j → (π' a < π' b ↔ π a < π b) := by
        intro a b ha hb
        simp only [π', ha, hb, ite_false]; omega
      apply pick π' f'
      · rintro i' (h | ⟨t',h⟩)
        · have i'i : i' ≠ i := fun e => ti (e ▸ h)
          obtain ⟨g1,g2,g3⟩ := ok i' h
          obtain ⟨t',σ,hz⟩ := h
          have mem := cov _ hz
          have p1 := notN _ mem i' (by simp [pts])
          have p2 := notN _ mem (pv i' (f i')) (by simp [pts])
          have ff : f' i' = f i' := by simp [f', i'i]
          refine ⟨by omega, by omega, ?_⟩
          rw [ff]
          exact (hπ _ _ p2 p1).mpr g3
        · cases h
          obtain ⟨hi,_,_⟩ := hv
          have ff : f' i = sl i j := by simp [f']
          refine ⟨?_, ?_, ?_⟩
          · rw [ff]; unfold sl; split <;> omega
          · rw [ff]; unfold sl; split <;> omega
          · rw [ff, pv_sl ji]
            simp [π', Ne.symm ji]
      · rintro ⟨u,σ⟩ hl
        have mem := cov _ hl
        have e : val π' f' u = val π f u := by
          cases u with
          | x a b =>
            have p1 := notN _ mem a (by simp [pts])
            have p2 := notN _ mem b (by simp [pts])
            simp only [val]
            exact decide_eq_decide.mpr (hπ a b p1 p2)
          | z i' t' =>
            have i'i : i' ≠ i := by
              rintro rfl
              exact ti ⟨t', σ, hl⟩
            simp [val, f', i'i]
        rw [e]; exact fals _ hl

end OneMore
