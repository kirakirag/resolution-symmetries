import StaticProjection
import BaseOrdering

/-!
# The family `A_{n,s}` and stability under signed permutations of support `≤ s-1`

Each base variable `v` becomes a block of data bits `data v k` (`k < b`).
A signed base literal `l` of sign `σ` has `nvar b σ` variants: for `σ = true` the
`b` clauses `D_j = a_j ∨ ¬a_{j+1}` (indices mod `b`), for `σ = false` the two clauses
`N⁺ = ⋁ a_k` (`j = 0`) and `N⁻ = ⋁ ¬a_k` (`j = 1`): the equality gadget `E_b`.

Pads (always positive in main clauses, pinned by unit clauses `¬p`):
* `lpad l m`, `m < s`  : common pads of the signed base literal `l`;
* `vpad l j m`, `m < u`: pads of variant `j` of `l`.

`b = 2` for even `s`, `b = 3` for odd `s`, and `s = b + 2u`.
-/

namespace OneMore
open StaticProjection

inductive Var where
  | data (v : BV) (k : Nat)
  | lpad (l : BLit) (m : Nat)
  | vpad (l : BLit) (j m : Nat)
deriving DecidableEq

abbrev Lit := Var × Bool

def bOf (s : Nat) : Nat := if s % 2 = 0 then 2 else 3
def uOf (s : Nat) : Nat := (s - bOf s) / 2

theorem bOf_cases (s : Nat) : bOf s = 2 ∨ bOf s = 3 := by
  unfold bOf; split <;> simp

theorem s_eq {s : Nat} (hs : 2 ≤ s) : s = bOf s + 2 * uOf s := by
  unfold uOf bOf; split <;> omega

def nvar (b : Nat) (σ : Bool) : Nat := if σ then b else 2

/-- The gadget clause of variant `j` for a literal of sign `σ`, on bit literal `(k,τ)`. -/
def gadB (b : Nat) (σ : Bool) (j k : Nat) (τ : Bool) : Bool :=
  if σ then (k == j && τ) || (k == (j+1) % b && !τ)
  else decide (k < b) && (τ == (j == 0))

/-- The lift of a base clause `B` with variant choice `ch`. -/
def lift (b s u : Nat) (B : List BLit) (ch : BLit → Nat) : Clause Lit := fun x =>
  match x with
  | (.data v k, τ) => ∃ l ∈ B, l.1 = v ∧ gadB b l.2 (ch l) k τ = true
  | (.lpad l m, τ) => l ∈ B ∧ m < s ∧ τ = true
  | (.vpad l j m, τ) => l ∈ B ∧ ch l = j ∧ m < u ∧ τ = true

theorem lift_vpad {b s u : Nat} {B : List BLit} {ch : BLit → Nat} {l : BLit} {j m : Nat}
    {τ : Bool} : lift b s u B ch (.vpad l j m, τ) ↔ l ∈ B ∧ ch l = j ∧ m < u ∧ τ = true :=
  Iff.rfl

theorem lift_lpad {b s u : Nat} {B : List BLit} {ch : BLit → Nat} {l : BLit} {m : Nat}
    {τ : Bool} : lift b s u B ch (.lpad l m, τ) ↔ l ∈ B ∧ m < s ∧ τ = true :=
  Iff.rfl

def padOK (n b s u : Nat) : Var → Prop
  | .data _ _ => False
  | .lpad l m => okV n l.1 ∧ m < s
  | .vpad l j m => okV n l.1 ∧ j < nvar b l.2 ∧ m < u

def unitC (y : Var) : Clause Lit := fun x => x = (y, false)

/-- The input family `A_{n,s}`: all lifts with prescribed pads, and the pins. -/
def FA (n s : Nat) : Family Lit := fun C =>
  (∃ B ∈ baseF n, ∃ ch : BLit → Nat, (∀ l ∈ B, ch l < nvar (bOf s) l.2) ∧
      C = lift (bOf s) s (uOf s) B ch) ∨
  (∃ y, padOK n (bOf s) s (uOf s) y ∧ C = unitC y)

def negL (x : Lit) : Lit := (x.1, !x.2)

def isData : Var → Prop
  | .data _ _ => True
  | _ => False

/-- The projection cut: keep data literals, set every pad false. -/
def baseCut : Cut Lit where
  neg := negL
  inv := by intro x; simp [negL]
  keep x := isData x.1
  yes x := ¬ isData x.1 ∧ x.2 = false
  closed := by intro x; simp [negL]
  free := by intro x h ⟨h', _⟩; exact h' h
  total := by
    intro x h
    cases hx : x.2
    · exact .inl ⟨h, rfl⟩
    · exact .inr ⟨h, by simp [negL, hx]⟩
  consistent := by
    intro x ⟨_, h⟩ ⟨_, h'⟩
    simp [negL, h] at h'

/-! ## Base clause facts -/

theorem baseF_okV {n : Nat} {B : List BLit} (hB : B ∈ baseF n) {l : BLit} (hl : l ∈ B) :
    okV n l.1 := by
  rcases mem_baseF.mp hB with ⟨i,j,hi,hj,ne,rfl⟩ | ⟨i,j,k,hi,hj,hk,a,b,c,rfl⟩ |
    ⟨i,t,hi,t1,t2,rfl⟩
  · simp only [antisym, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with h | h <;> rw [h] <;> exact ⟨by omega, by omega, by omega⟩
  · simp only [transC, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with h | h | h <;> rw [h] <;> exact ⟨by omega, by omega, by omega⟩
  · simp only [chainC, List.mem_append] at hl
    rcases hl with (h | h) | h
    · split at h
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rw [h]; exact ⟨hi, by omega, by omega⟩
      · simp at h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rw [h]; exact ⟨pv_lt (by omega), hi, pv_ne t1⟩
    · split at h
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
        rw [h]; exact ⟨hi, by omega, by omega⟩
      · simp at h

theorem mem_chainC {n i t : Nat} {l : BLit} (h : l ∈ chainC n i t) :
    (l = (.z i (t-1), false) ∧ 2 ≤ t) ∨ l = (.x (pv i t) i, true) ∨
    (l = (.z i t, true) ∧ t + 2 ≤ n) := by
  simp only [chainC, List.mem_append] at h
  rcases h with (h | h) | h
  · split at h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      exact .inl ⟨h, by assumption⟩
    · simp at h
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
    exact .inr (.inl h)
  · split at h
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      exact .inr (.inr ⟨h, by assumption⟩)
    · simp at h

theorem baseF_uniq {n : Nat} {B : List BLit} (hB : B ∈ baseF n) {l l' : BLit}
    (hl : l ∈ B) (hl' : l' ∈ B) (e : l.1 = l'.1) : l = l' := by
  rcases mem_baseF.mp hB with ⟨i,j,hi,hj,ne,rfl⟩ | ⟨i,j,k,hi,hj,hk,a,b,c,rfl⟩ |
    ⟨i,t,hi,t1,t2,rfl⟩
  · simp [antisym] at hl hl'
    rcases hl with rfl | rfl <;> rcases hl' with rfl | rfl <;> simp_all
  · simp [transC] at hl hl'
    rcases hl with rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl <;> simp_all
  · rcases mem_chainC hl with ⟨rfl,_⟩ | rfl | ⟨rfl,_⟩ <;>
      rcases mem_chainC hl' with ⟨rfl,_⟩ | rfl | ⟨rfl,_⟩ <;>
      simp only [BV.z.injEq, reduceCtorEq, true_and] at e <;>
      first | rfl | omega

theorem baseF_ne {n : Nat} {B : List BLit} (hB : B ∈ baseF n) : ∃ l, l ∈ B := by
  rcases mem_baseF.mp hB with ⟨i,j,_,_,_,rfl⟩ | ⟨i,j,k,_,_,_,_,_,_,rfl⟩ | ⟨i,t,_,_,_,rfl⟩
  · exact ⟨(.x i j, false), by simp [antisym]⟩
  · exact ⟨(.x i j, false), by simp [transC]⟩
  · exact ⟨(.x (pv i t) i, true), by simp [chainC]⟩

/-! ## Gadget facts, checked by finite evaluation -/

/-- A witness list of bit literals on distinct bits, distinguishing two variants. -/
def gw (b : Nat) (σ : Bool) (j1 j2 : Nat) : List (Nat × Bool) :=
  if σ then
    if b = 2 then [(j1,true), ((j1+1)%b,false)]
    else if (j2+1)%b = j1 then [(j1,true),((j1+1)%b,false),(j2,true)]
    else [(j1,true),((j1+1)%b,false),((j2+1)%b,false)]
  else (List.range b).map (fun k => (k,true))

theorem gw_len : ∀ bb, bb < 2 → ∀ σ : Bool, ∀ j1, j1 < nvar (bb+2) σ → ∀ j2, j2 < nvar (bb+2) σ →
    j1 ≠ j2 → (gw (bb+2) σ j1 j2).length = bb+2 := by decide
theorem gw_nodup : ∀ bb, bb < 2 → ∀ σ : Bool, ∀ j1, j1 < nvar (bb+2) σ → ∀ j2, j2 < nvar (bb+2) σ →
    j1 ≠ j2 → ((gw (bb+2) σ j1 j2).map Prod.fst).Nodup := by decide
theorem gw_diff : ∀ bb, bb < 2 → ∀ σ : Bool, ∀ j1, j1 < nvar (bb+2) σ → ∀ j2, j2 < nvar (bb+2) σ →
    j1 ≠ j2 → ∀ p ∈ gw (bb+2) σ j1 j2, gadB (bb+2) σ j1 p.1 p.2 ≠ gadB (bb+2) σ j2 p.1 p.2 := by
  decide

theorem gw_ok (bb : Nat) (h : bb < 2) (σ : Bool) (j1 : Nat) (h1 : j1 < nvar (bb+2) σ) (j2 : Nat)
    (h2 : j2 < nvar (bb+2) σ) (ne : j1 ≠ j2) :
    (gw (bb+2) σ j1 j2).length = bb+2 ∧ ((gw (bb+2) σ j1 j2).map Prod.fst).Nodup ∧
    ∀ p ∈ gw (bb+2) σ j1 j2, gadB (bb+2) σ j1 p.1 p.2 ≠ gadB (bb+2) σ j2 p.1 p.2 :=
  ⟨gw_len bb h σ j1 h1 j2 h2 ne, gw_nodup bb h σ j1 h1 j2 h2 ne, gw_diff bb h σ j1 h1 j2 h2 ne⟩

theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hf : ∀ a b, f a = f b → a = b) (h : l.Nodup) : (l.map f).Nodup :=
  h.map f (fun a b hab e => hab (hf a b e))

/-! ## Stability -/

theorem lift_data {b s u : Nat} {B : List BLit} {ch : BLit → Nat} {l : BLit}
    (uniq : ∀ l' ∈ B, l'.1 = l.1 → l' = l) (hl : l ∈ B) (k : Nat) (τ : Bool) :
    lift b s u B ch (.data l.1 k, τ) ↔ gadB b l.2 (ch l) k τ = true := by
  simp only [lift]
  constructor
  · rintro ⟨l', h1, h2, h3⟩
    rw [uniq l' h1 h2] at h3; exact h3
  · intro h; exact ⟨l, hl, rfl, h⟩

theorem far_symm {L V : Type} {name : L → V} {k : Nat} {A B : Clause L}
    (h : Far name k A B) : Far name k B A := by
  obtain ⟨w,h1,h2,h3⟩ := h
  exact ⟨w,h1,h2,fun x hx e => h3 x hx e.symm⟩

/-- The common pads of a literal present on one side only. -/
theorem far_lpad {s : Nat} (hs : 1 ≤ s) {A B : Clause Lit} {l : BLit}
    (hA : ∀ m, m < s → A (.lpad l m, true)) (hB : ∀ m, ¬ B (.lpad l m, true)) :
    Far Prod.fst (s-1) A B := by
  refine ⟨(List.range s).map (fun m => (.lpad l m, true)), ?_, ?_, ?_⟩
  · simp; omega
  · rw [List.map_map]
    exact nodup_map_inj (fun a b e => by simpa using e) List.nodup_range
  · intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨m,hm,rfl⟩ := hx
    exact fun e => hB m (e.mp (hA m hm))

theorem proj_unit {y : Var} (hy : ¬ isData y) : project baseCut (unitC y) = fun _ => False := by
  funext x
  simp only [project, unitC, baseCut, eq_iff_iff, iff_false, not_and]
  intro h e; subst e; exact hy h

theorem proj_lift_eq {b s u : Nat} {B1 B2 : List BLit} {ch1 ch2 : BLit → Nat}
    (same : ∀ l, l ∈ B1 ↔ l ∈ B2) (agree : ∀ l ∈ B1, ch1 l = ch2 l) :
    project baseCut (lift b s u B1 ch1) = project baseCut (lift b s u B2 ch2) := by
  funext x
  rcases x with ⟨y,τ⟩
  cases y with
  | data v k =>
    simp only [project, baseCut, lift]
    apply propext
    constructor
    · rintro ⟨h, l, h1, h2, h3⟩
      exact ⟨h, l, (same l).mp h1, h2, agree l h1 ▸ h3⟩
    · rintro ⟨h, l, h1, h2, h3⟩
      exact ⟨h, l, (same l).mpr h1, h2, (agree l ((same l).mpr h1)).symm ▸ h3⟩
  | lpad l m => simp [project, baseCut, isData]
  | vpad l j m => simp [project, baseCut, isData]

/-- Two different variants of the same literal are at distance `≥ s`. -/
theorem far_variant {n s : Nat} (hs : 2 ≤ s) {B1 B2 : List BLit} {ch1 ch2 : BLit → Nat}
    (hB1 : B1 ∈ baseF n) (hB2 : B2 ∈ baseF n)
    (v1 : ∀ l ∈ B1, ch1 l < nvar (bOf s) l.2) (v2 : ∀ l ∈ B2, ch2 l < nvar (bOf s) l.2)
    {l : BLit} (hl1 : l ∈ B1) (hl2 : l ∈ B2) (ne : ch1 l ≠ ch2 l) :
    Far Prod.fst (s-1) (lift (bOf s) s (uOf s) B1 ch1) (lift (bOf s) s (uOf s) B2 ch2) := by
  have seq := s_eq hs
  generalize hb : bOf s = b at seq v1 v2 ⊢
  generalize hu : uOf s = u at seq ⊢
  have bb : b = 2 ∨ b = 3 := hb ▸ bOf_cases s
  obtain ⟨g1, g2, g3⟩ := gw_ok (b-2) (by omega) l.2 (ch1 l) (by rw [show b-2+2 = b by omega]; exact v1 l hl1)
    (ch2 l) (by rw [show b-2+2 = b by omega]; exact v2 l hl2) ne
  rw [show b - 2 + 2 = b by omega] at g1 g2 g3
  let W1 : List Lit := (gw b l.2 (ch1 l) (ch2 l)).map (fun p => (.data l.1 p.1, p.2))
  let W2 : List Lit := (List.range u).map (fun m => (.vpad l (ch1 l) m, true))
  let W3 : List Lit := (List.range u).map (fun m => (.vpad l (ch2 l) m, true))
  refine ⟨W1 ++ W2 ++ W3, ?_, ?_, ?_⟩
  · simp [W1, W2, W3, g1]; omega
  · simp only [List.map_append, W1, W2, W3, List.map_map]
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · have : ((gw b l.2 (ch1 l) (ch2 l)).map (Prod.fst ∘ fun p => ((Var.data l.1 p.1, p.2) : Lit)))
          = ((gw b l.2 (ch1 l) (ch2 l)).map Prod.fst).map (fun k => Var.data l.1 k) := by
        simp [List.map_map]
      rw [this]
      exact nodup_map_inj (fun a b e => by simpa using e) g2
    · exact nodup_map_inj (fun a b e => by simpa using e) List.nodup_range
    · intro a ha c hc; simp at ha hc
      obtain ⟨_,_,_,rfl⟩ := ha; obtain ⟨_,_,rfl⟩ := hc; simp
    · exact nodup_map_inj (fun a b e => by simpa using e) List.nodup_range
    · intro a ha c hc
      simp at ha hc
      rcases ha with ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> obtain ⟨_,_,rfl⟩ := hc <;> simp
      intro e; exact absurd e ne
  · have u1 := fun l' (h : l' ∈ B1) (e : l'.1 = l.1) => baseF_uniq hB1 h hl1 e
    have u2 := fun l' (h : l' ∈ B2) (e : l'.1 = l.1) => baseF_uniq hB2 h hl2 e
    intro x hx
    simp only [List.mem_append, W1, W2, W3, List.mem_map, List.mem_range] at hx
    rcases hx with (⟨p,hp,rfl⟩ | ⟨m,hm,rfl⟩) | ⟨m,hm,rfl⟩
    · rw [lift_data u1 hl1, lift_data u2 hl2]
      have := g3 p hp
      revert this
      cases gadB b l.2 (ch1 l) p.1 p.2 <;> cases gadB b l.2 (ch2 l) p.1 p.2 <;> simp
    · intro e
      have := (lift_vpad.mp (e.mp (lift_vpad.mpr ⟨hl1, rfl, hm, rfl⟩))).2.1
      exact ne this.symm
    · intro e
      have := (lift_vpad.mp (e.mpr (lift_vpad.mpr ⟨hl2, rfl, hm, rfl⟩))).2.1
      exact ne this

/-- Distinct projections of inputs are far apart. -/
theorem separateA {n s : Nat} (hs : 2 ≤ s) (A B : Clause Lit) (hA : FA n s A) (hB : FA n s B)
    (neq : project baseCut A ≠ project baseCut B) : Far Prod.fst (s-1) A B := by
  rcases hA with ⟨B1,hB1,ch1,v1,rfl⟩ | ⟨y1,p1,rfl⟩ <;>
    rcases hB with ⟨B2,hB2,ch2,v2,rfl⟩ | ⟨y2,p2,rfl⟩
  · by_cases h1 : ∃ l ∈ B1, l ∉ B2
    · obtain ⟨l,hl,nl⟩ := h1
      exact far_lpad (by omega) (fun m hm => lift_lpad.mpr ⟨hl,hm,rfl⟩) (fun m h => nl (lift_lpad.mp h).1)
    by_cases h2 : ∃ l ∈ B2, l ∉ B1
    · obtain ⟨l,hl,nl⟩ := h2
      exact far_symm (far_lpad (by omega) (fun m hm => lift_lpad.mpr ⟨hl,hm,rfl⟩) (fun m h => nl (lift_lpad.mp h).1))
    have same : ∀ l, l ∈ B1 ↔ l ∈ B2 := by
      intro l
      constructor
      · intro h; apply Classical.byContradiction; intro nh; exact h1 ⟨l,h,nh⟩
      · intro h; apply Classical.byContradiction; intro nh; exact h2 ⟨l,h,nh⟩
    by_cases h3 : ∃ l ∈ B1, ch1 l ≠ ch2 l
    · obtain ⟨l,hl,ne⟩ := h3
      exact far_variant hs hB1 hB2 v1 v2 hl ((same l).mp hl) ne
    · exfalso; apply neq
      apply proj_lift_eq same
      intro l hl
      apply Classical.byContradiction
      intro nh; exact h3 ⟨l,hl,nh⟩
  · obtain ⟨l,hl⟩ := baseF_ne hB1
    exact far_lpad (by omega) (fun m hm => lift_lpad.mpr ⟨hl,hm,rfl⟩) (fun m h => by simp [unitC] at h)
  · obtain ⟨l,hl⟩ := baseF_ne hB2
    exact far_symm (far_lpad (by omega) (fun m hm => lift_lpad.mpr ⟨hl,hm,rfl⟩)
      (fun m h => by simp [unitC] at h))
  · exfalso; apply neq
    have d1 : ¬ isData y1 := by cases y1 <;> simp_all [isData, padOK]
    have d2 : ¬ isData y2 := by cases y2 <;> simp_all [isData, padOK]
    rw [proj_unit d1, proj_unit d2]

/-- Permitted moves of the hard system: arbitrary signed permutations with support `≤ s-1`. -/
def allowLow (s : Nat) (σ : Perm baseCut) : Prop := SupportAtMost Prod.fst (s-1) σ

theorem stableA {n s : Nat} (hs : 2 ≤ s) : Stable (FA n s) (allowLow s) :=
  stable_by_distance Prod.fst (s-1) (fun _ => ()) (fun _ _ _ => rfl) (fun _ h => h)
    (fun A B hA hB _ neq => separateA hs A B hA hB neq)

end OneMore
