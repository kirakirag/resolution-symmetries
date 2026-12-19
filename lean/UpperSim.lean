import UpperMoves
import Ancestry

/-!
# Simulation of one base resolution step in `SR-I(s)` (global positive moves)

Lifted lines `LL E x G`: the data lift (with variant choice `ch`) of a base context `E`
not mentioning the variable `x`, together with an explicit set `G` of literals on the
bits of block `x`.  `one_rep` derives, for one representative, the lift of a base
resolvent from the canonical positive parent and both negative variants, using
`b-1` rotations of block `x` and `2b-1` resolutions (at most 7 lines).
-/

namespace OneMore
open StaticProjection

abbrev Ent (n s : Nat) (C : Clause Lit) : Entry Lit := ⟨FA n s, C⟩
abbrev VP (n s : Nat) (p : List (Entry Lit)) : Prop := Tracked false baseCut (FA n s) (allowUp s) p

theorem vp_input {n s : Nat} {p : List (Entry Lit)} {C : Clause Lit} (hp : VP n s p)
    (h : FA n s C) : VP n s (Ent n s C :: p) :=
  .push hp (.input C _ h (fun _ x => x))

theorem vp_cut {n s : Nat} {p : List (Entry Lit)} {C1 C2 : Clause Lit} {q : Lit} (hp : VP n s p)
    (h1 : Ent n s C1 ∈ p) (h2 : Ent n s C2 ∈ p) (pv : Pivot baseCut C1 C2 q) :
    VP n s (Ent n s (resolve baseCut C1 C2 q) :: p) :=
  .push hp (.cut _ _ q _ h1 h2 pv (fun _ x => x) (fun _ x => x) (fun _ x => x))

theorem vp_copy {n s : Nat} {p : List (Entry Lit)} {C : Clause Lit} {σ : Perm baseCut}
    (hp : VP n s p) (h : Ent n s C ∈ p) (al : allowUp s σ)
    (aut : ∀ D, FA n s D → FA n s (rename σ D)) : VP n s (Ent n s (rename σ C) :: p) :=
  .push hp (.copy _ σ _ h al (by rintro _ ⟨A,hA,rfl⟩; exact aut A hA) (fun _ x => x) (fun _ x => x) (by simp))

/-! ## Lifted lines -/

def LL (b : Nat) (ch : BLit → Nat) (E : BLit → Prop) (x : BV) (G : Nat → Bool → Bool) :
    Clause Lit := fun y =>
  match y with
  | (.data v k, τ) => (∃ l, E l ∧ l.1 = v ∧ gadB b l.2 (ch l) k τ = true) ∨
      (v = x ∧ k < b ∧ G k τ = true)
  | _ => False

def Avoid (E : BLit → Prop) (x : BV) : Prop := ∀ l, E l → l.1 ≠ x
def Uniq (E : BLit → Prop) : Prop := ∀ l1 l2, E l1 → E l2 → l1.1 = l2.1 → l1 = l2
def Un (E1 E2 : BLit → Prop) : BLit → Prop := fun l => E1 l ∨ E2 l

theorem LL_congr {b : Nat} {ch : BLit → Nat} {E E' : BLit → Prop} {x : BV}
    {G G' : Nat → Bool → Bool} (hE : ∀ l, E l ↔ E' l) (hG : ∀ k, k < b → ∀ τ, G k τ = G' k τ) :
    LL b ch E x G = LL b ch E' x G' := by
  funext y
  rcases y with ⟨y,τ⟩
  cases y with
  | data v k =>
    simp only [LL]
    apply propext
    constructor
    · rintro (⟨l,h1,h2,h3⟩ | ⟨h1,h2,h3⟩)
      · exact .inl ⟨l,(hE l).mp h1,h2,h3⟩
      · exact .inr ⟨h1,h2,(hG k h2 τ) ▸ h3⟩
    · rintro (⟨l,h1,h2,h3⟩ | ⟨h1,h2,h3⟩)
      · exact .inl ⟨l,(hE l).mpr h1,h2,h3⟩
      · exact .inr ⟨h1,h2,(hG k h2 τ).symm ▸ h3⟩
  | lpad => rfl
  | vpad => rfl

theorem LL_rename {b u : Nat} (hb : b = 2 ∨ b = 3) {ch : BLit → Nat} {E : BLit → Prop} {x : BV}
    {G : Nat → Bool → Bool} (hE : Avoid E x) (j : Nat) (hj : j < b) :
    rename (rot b u hb x j hj) (LL b ch E x G) = LL b ch E x (fun k τ => G (unrotK b j k) τ) := by
  funext y
  rcases y with ⟨y,τ⟩
  cases y with
  | data v k =>
    show LL b ch E x G (unrotF b u x j (.data v k, τ)) = _
    by_cases e : v = x
    · subst e
      simp only [unrotF, ite_true, LL]
      apply propext
      constructor
      · rintro (⟨l,h1,h2,_⟩ | ⟨_,h2,h3⟩)
        · exact absurd h2 (hE l h1)
        · exact .inr ⟨by simp, (unrotK_lt hb).mp h2, h3⟩
      · rintro (⟨l,h1,h2,_⟩ | ⟨_,h2,h3⟩)
        · exact absurd h2 (hE l h1)
        · exact .inr ⟨by simp, (unrotK_lt hb).mpr h2, h3⟩
    · simp only [unrotF, e, ite_false, LL]
      apply propext
      constructor
      · rintro (h | ⟨h,_⟩)
        · exact .inl h
        · simp_all
      · rintro (h | ⟨h,_⟩)
        · exact .inl h
        · simp_all
  | lpad => rfl
  | vpad l i m =>
    show LL b ch E x G (unrotF b u x j (.vpad l i m, τ)) = _
    simp only [unrotF]; split <;> rfl

theorem gad_nc {b : Nat} (hb : b = 2 ∨ b = 3) {σ : Bool} {j k : Nat} {τ : Bool}
    (h1 : gadB b σ j k τ = true) (h2 : gadB b σ j k (!τ) = true) : False := by
  rcases hb with rfl | rfl <;> cases σ <;> cases τ <;> simp [gadB] at h1 h2 <;> omega

theorem LL_pivot {b : Nat} (hb : b = 2 ∨ b = 3) {ch : BLit → Nat} {E1 E2 : BLit → Prop} {x : BV}
    {G1 G2 : Nat → Bool → Bool} (h1 : Avoid E1 x) (h2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    {k0 : Nat} {τ0 : Bool} (hk0 : k0 < b) (g1 : G1 k0 τ0 = true) (g2 : G2 k0 (!τ0) = true)
    (gu : ∀ k, k < b → ∀ τ, G1 k τ = true → G2 k (!τ) = true → k = k0 ∧ τ = τ0) :
    Pivot baseCut (LL b ch E1 x G1) (LL b ch E2 x G2) (.data x k0, τ0) := by
  refine ⟨.inr ⟨rfl, hk0, g1⟩, .inr ⟨rfl, hk0, g2⟩, ?_⟩
  rintro ⟨y,τ⟩ a c
  cases y with
  | lpad => exact a.elim
  | vpad => exact a.elim
  | data v k =>
    change LL b ch E2 x G2 (.data v k, !τ) at c
    rcases a with ⟨l1,e1,v1,a1⟩ | ⟨v1,k1,a1⟩ <;> rcases c with ⟨l2,e2,v2,a2⟩ | ⟨v2,k2,a2⟩
    · have := uq l1 l2 (.inl e1) (.inr e2) (v1.trans v2.symm)
      subst this
      exact (gad_nc hb a1 a2).elim
    · exact absurd (v1.trans v2) (h1 l1 e1)
    · exact absurd (v2.trans v1) (h2 l2 e2)
    · obtain ⟨rfl, rfl⟩ := gu k k1 τ a1 a2
      subst v1; rfl

def comb (G1 G2 : Nat → Bool → Bool) (k0 : Nat) (τ0 : Bool) : Nat → Bool → Bool :=
  fun k τ => (G1 k τ && !(k == k0 && τ == τ0)) || (G2 k τ && !(k == k0 && τ == !τ0))

theorem LL_resolve {b : Nat} {ch : BLit → Nat} {E1 E2 : BLit → Prop} {x : BV}
    {G1 G2 : Nat → Bool → Bool} (h1 : Avoid E1 x) (h2 : Avoid E2 x) (k0 : Nat) (τ0 : Bool) :
    resolve baseCut (LL b ch E1 x G1) (LL b ch E2 x G2) (.data x k0, τ0) =
      LL b ch (Un E1 E2) x (comb G1 G2 k0 τ0) := by
  funext y
  rcases y with ⟨y,τ⟩
  cases y with
  | lpad => simp [resolve, LL]
  | vpad => simp [resolve, LL]
  | data v k =>
    simp only [resolve, baseCut, negL]
    by_cases e : v = x
    · subst e
      have n1 : ¬ ∃ l, E1 l ∧ l.1 = v ∧ gadB b l.2 (ch l) k τ = true :=
        fun ⟨l,a,c,_⟩ => h1 l a c
      have n2 : ¬ ∃ l, E2 l ∧ l.1 = v ∧ gadB b l.2 (ch l) k τ = true :=
        fun ⟨l,a,c,_⟩ => h2 l a c
      have n3 : ¬ ∃ l, Un E1 E2 l ∧ l.1 = v ∧ gadB b l.2 (ch l) k τ = true :=
        fun ⟨l,a,c,_⟩ => a.elim (fun a => h1 l a c) (fun a => h2 l a c)
      simp only [LL, n1, n2, n3, false_or, true_and, comb]
      apply propext
      cases τ <;> cases τ0 <;> by_cases hk : k = k0 <;> simp [hk, and_or_left]
    · simp only [LL, e, false_and, or_false]
      apply propext
      constructor
      · rintro (⟨⟨l,a,c,d⟩,_⟩ | ⟨⟨l,a,c,d⟩,_⟩)
        · exact ⟨l,.inl a,c,d⟩
        · exact ⟨l,.inr a,c,d⟩
      · rintro ⟨l,(a|a),c,d⟩
        · exact .inl ⟨⟨l,a,c,d⟩, fun h => e (by cases h; rfl)⟩
        · exact .inr ⟨⟨l,a,c,d⟩, fun h => e (by cases h; rfl)⟩

/-! ## Packaged steps -/

theorem step_cut {n s : Nat} {ch : BLit → Nat} {p : List (Entry Lit)} (hp : VP n s p)
    {E1 E2 Er : BLit → Prop} {x : BV} {G1 G2 Gr : Nat → Bool → Bool}
    (m1 : Ent n s (LL (bOf s) ch E1 x G1) ∈ p) (m2 : Ent n s (LL (bOf s) ch E2 x G2) ∈ p)
    (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2)) (hEr : ∀ l, Un E1 E2 l ↔ Er l)
    {k0 : Nat} {τ0 : Bool} (hk0 : k0 < bOf s) (g1 : G1 k0 τ0 = true) (g2 : G2 k0 (!τ0) = true)
    (gu : ∀ k, k < bOf s → ∀ τ, G1 k τ = true → G2 k (!τ) = true → k = k0 ∧ τ = τ0)
    (gr : ∀ k, k < bOf s → ∀ τ, comb G1 G2 k0 τ0 k τ = Gr k τ) :
    VP n s (Ent n s (LL (bOf s) ch Er x Gr) :: p) := by
  have h := vp_cut hp m1 m2 (LL_pivot (bOf_cases s) a1 a2 uq hk0 g1 g2 gu)
  rw [LL_resolve a1 a2, LL_congr hEr gr] at h
  exact h

theorem step_copy {n s : Nat} (hs : 2 ≤ s) (hsmall : bOf s = 2 ∨ uOf s = 0) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : VP n s p) {E : BLit → Prop} {x : BV} {G G' : Nat → Bool → Bool}
    (m : Ent n s (LL (bOf s) ch E x G) ∈ p) (a : Avoid E x) (j : Nat) (hj : j < bOf s)
    (hg : ∀ k, k < bOf s → ∀ τ, G (unrotK (bOf s) j k) τ = G' k τ) :
    VP n s (Ent n s (LL (bOf s) ch E x G') :: p) := by
  have h := vp_copy (σ := rot (bOf s) (uOf s) (bOf_cases s) x j hj) hp m
    (rot_allow (_n := 0) hs hsmall x j hj) (rot_aut x j hj)
  rw [LL_rename (bOf_cases s) a j hj, LL_congr (fun _ => Iff.rfl) hg] at h
  exact h

/-! ## One representative of a resolvent -/

def Dg (b j : Nat) : Nat → Bool → Bool := gadB b true j
def Np (b : Nat) : Nat → Bool → Bool := gadB b false 0
def Nm (b : Nat) : Nat → Bool → Bool := gadB b false 1
def emptyG : Nat → Bool → Bool := fun _ _ => false

/-- Extension of a proof by new lines. -/
def Ext (n s : Nat) (p q : List (Entry Lit)) (k : Nat) : Prop :=
  VP n s q ∧ (∀ e ∈ p, e ∈ q) ∧ q.length ≤ p.length + k

theorem Ext.trans {n s : Nat} {p q r : List (Entry Lit)} {k l : Nat}
    (h1 : Ext n s p q k) (h2 : Ext n s q r l) : Ext n s p r (k + l) :=
  ⟨h2.1, fun e he => h2.2.1 e (h1.2.1 e he), by have := h1.2.2; have := h2.2.2; omega⟩

theorem Ext.push {n s : Nat} {p : List (Entry Lit)} {e : Entry Lit} (h : VP n s (e :: p)) :
    Ext n s p (e :: p) 1 :=
  ⟨h, fun _ x => List.mem_cons_of_mem _ x, by simp⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Two-bit script: one rotation, three resolutions. -/
theorem one_rep2 {n s : Nat} (hs : 2 ≤ s) (hb : bOf s = 2) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : VP n s p) {A B : BLit → Prop} {x : BV}
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : Ent n s (LL (bOf s) ch A x (Dg (bOf s) 0)) ∈ p)
    (mP : Ent n s (LL (bOf s) ch B x (Np (bOf s))) ∈ p)
    (mM : Ent n s (LL (bOf s) ch B x (Nm (bOf s))) ∈ p) :
    ∃ q, Ext n s p q 4 ∧ Ent n s (LL (bOf s) ch (Un A B) x emptyG) ∈ q := by
  have uqBA : Uniq (Un B A) := fun l1 l2 h1 h2 e =>
    uq l1 l2 (h1.elim .inr .inl) (h2.elim .inr .inl) e
  have aU : Avoid (Un B A) x := fun l h => h.elim (aB l) (aA l)
  -- copy: D1
  have s1 := step_copy hs (.inl hb) hp mA aA 1 (by omega) (G' := Dg (bOf s) 1)
    (by (try rw [hb]); decide)
  -- N+ with D0 on a1 : a0
  have s2 := step_cut (Gr := fun k τ => k == 0 && τ) (Er := Un B A) s1
    (List.mem_cons_of_mem _ mP) (List.mem_cons_of_mem _ mA) aB aA uqBA (fun _ => Iff.rfl)
    (k0 := 1) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  -- N- with D1 on ¬a1 : ¬a0
  have s3 := step_cut (Gr := fun k τ => k == 0 && !τ) (Er := Un B A) s2
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mM)) (List.mem_cons_of_mem _ List.mem_cons_self)
    aB aA uqBA (fun _ => Iff.rfl)
    (k0 := 1) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  -- a0 with ¬a0
  have s4 := step_cut (Gr := emptyG) (Er := Un A B) s3
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    aU aU (fun l1 l2 h1 h2 e => uqBA l1 l2 (h1.elim id id) (h2.elim id id) e)
    (fun l => ⟨fun h => h.elim (fun h => h.elim .inr .inl) (fun h => h.elim .inr .inl),
      fun h => .inl (h.elim .inr .inl)⟩)
    (k0 := 0) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  exact ⟨_, ((Ext.push s1).trans (Ext.push s2)).trans ((Ext.push s3).trans (Ext.push s4)),
    List.mem_cons_self⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Three-bit script: two rotations, five resolutions. -/
theorem one_rep3 {n s : Nat} (hs : 2 ≤ s) (hb : bOf s = 3) (hu : uOf s = 0) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : VP n s p) {A B : BLit → Prop} {x : BV}
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : Ent n s (LL (bOf s) ch A x (Dg (bOf s) 0)) ∈ p)
    (mP : Ent n s (LL (bOf s) ch B x (Np (bOf s))) ∈ p)
    (mM : Ent n s (LL (bOf s) ch B x (Nm (bOf s))) ∈ p) :
    ∃ q, Ext n s p q 7 ∧ Ent n s (LL (bOf s) ch (Un A B) x emptyG) ∈ q := by
  have uqBA : Uniq (Un B A) := fun l1 l2 h1 h2 e =>
    uq l1 l2 (h1.elim .inr .inl) (h2.elim .inr .inl) e
  have aU : Avoid (Un B A) x := fun l h => h.elim (aB l) (aA l)
  have uqU : Uniq (Un (Un B A) A) := fun l1 l2 h1 h2 e =>
    uqBA l1 l2 (h1.elim id .inr) (h2.elim id .inr) e
  have eU : ∀ l, Un (Un B A) A l ↔ Un B A l :=
    fun l => ⟨fun h => h.elim id .inr, fun h => .inl h⟩
  -- copies: D1, D2
  have s1 := step_copy hs (.inr hu) hp mA aA 1 (by omega) (G' := Dg (bOf s) 1)
    (by (try rw [hb]); decide)
  have s2 := step_copy hs (.inr hu) s1 (List.mem_cons_of_mem _ mA) aA 2 (by omega)
    (G' := Dg (bOf s) 2) (by (try rw [hb]); decide)
  -- N+ : with D1 on a2 -> a0 ∨ a1 ; with D0 on a1 -> a0
  have s3 := step_cut (Gr := fun k τ => (k == 0 || k == 1) && τ) (Er := Un B A) s2
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mP)) (List.mem_cons_of_mem _ List.mem_cons_self)
    aB aA uqBA (fun _ => Iff.rfl) (k0 := 2) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s4 := step_cut (Gr := fun k τ => k == 0 && τ) (Er := Un B A) s3
    List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mA)))
    aU aA uqU eU (k0 := 1) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  -- N- : with D1 on ¬a1 -> ¬a0 ∨ ¬a2 ; with D2 on ¬a2 -> ¬a0
  have s5 := step_cut (Gr := fun k τ => (k == 0 || k == 2) && !τ) (Er := Un B A) s4
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ mM))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    aB aA uqBA (fun _ => Iff.rfl) (k0 := 1) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s6 := step_cut (Gr := fun k τ => k == 0 && !τ) (Er := Un B A) s5
    List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
    aU aA uqU eU (k0 := 2) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s7 := step_cut (Gr := emptyG) (Er := Un A B) s6
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
    aU aU (fun l1 l2 h1 h2 e => uqBA l1 l2 (h1.elim id id) (h2.elim id id) e)
    (fun l => ⟨fun h => h.elim (fun h => h.elim .inr .inl) (fun h => h.elim .inr .inl),
      fun h => .inl (h.elim .inr .inl)⟩)
    (k0 := 0) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  exact ⟨_, (((Ext.push s1).trans (Ext.push s2)).trans ((Ext.push s3).trans (Ext.push s4))).trans
    (((Ext.push s5).trans (Ext.push s6)).trans (Ext.push s7)), List.mem_cons_self⟩

end OneMore
