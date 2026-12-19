import SwapLower

/-!
# Family S, short proof: simulation with signed swaps of support two

The move: for an order variable `v`, `swP v` maps `a ↦ ¬b`, `b ↦ ¬a` (`a = data v 0`,
`b = data v 1`) and fixes every other literal.  It moves two variable names and is an
automorphism of `FS n` (`swP_aut`): it exchanges the two variants `a∨b`, `¬a∨¬b` of a
positive order literal (same label) and fixes `a∨¬b`, `¬a∨b` as clauses.

The system `VS n` = `Tracked true baseCut (FS n) (allowSw n)` with
`allowSw n σ` = support at most two names AND `σ` maps every clause of `FS n` to a clause of
`FS n` (a global move).  All lines carry the whole family as support.

`AVS n p E`: every representative of the base line `E` (variant `0` on positive order
literals, any variant `< 2` elsewhere) is in `p` as the pad-free lift `DLS ch E`.
-/

namespace OneMore
open StaticProjection

/-! ## The signed swap -/

def swF (v : BV) : Lit → Lit
  | (.data w k, τ) => if w = v ∧ k < 2 then (.data w (1 - k), !τ) else (.data w k, τ)
  | y => y

theorem swF_swF (v : BV) (y : Lit) : swF v (swF v y) = y := by
  rcases y with ⟨y, τ⟩
  cases y with
  | data w k =>
    by_cases h : w = v ∧ k < 2
    · obtain ⟨rfl, hk⟩ := h
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp [swF]
    · simp [swF, h]
  | lpad => rfl
  | vpad => rfl

def swP (v : BV) : Perm baseCut where
  f := swF v
  g := swF v
  gf := swF_swF v
  fg := swF_swF v
  sign := by
    rintro ⟨y, τ⟩
    cases y with
    | data w k => by_cases h : w = v ∧ k < 2 <;> simp [swF, h, baseCut, negL]
    | lpad => rfl
    | vpad => rfl

/-- The swap is `a ↦ ¬b, b ↦ ¬a`. -/
theorem swP_form (v : BV) :
    (swP v).f (.data v 0, true) = (.data v 1, false) ∧
    (swP v).f (.data v 1, true) = (.data v 0, false) := by
  simp [swP, swF]

theorem swP_support (v : BV) : SupportAtMost Prod.fst 2 (swP v) := by
  refine ⟨[.data v 0, .data v 1], by simp, ?_⟩
  rintro ⟨y, τ⟩ hne
  cases y with
  | data w k =>
    by_cases h : w = v ∧ k < 2
    · obtain ⟨rfl, hk⟩ := h
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · exfalso; apply hne; simp [swP, swF, h]
  | lpad => exact absurd rfl hne
  | vpad => exact absurd rfl hne

/-! ## The swap is an automorphism of `FS n` -/

def swc (v : BV) (ch : BLit → Nat) : BLit → Nat := fun l => if l = (v, true) then 1 - ch l else ch l

theorem mem_mainList {n : Nat} {B : List BLit} {ch : BLit → Nat} (vch : ∀ l ∈ B, ch l < 2)
    {y : Var} {τ : Bool} : (y, τ) ∈ mainList n B ch ↔
      (∃ w k, y = .data w k ∧ ∃ l ∈ B, l.1 = w ∧ gadB 2 (flip l).2 (ch l) k τ = true) ∨
      (∃ m, m < 7 * label n B ch ∧ y = padV m ∧ τ = true) := by
  simp only [mainList, List.mem_append, List.mem_map, List.mem_range, dataList, List.mem_flatMap]
  constructor
  · rintro (⟨l, hl, hm⟩ | ⟨m, hm, e⟩)
    · obtain ⟨k, e⟩ := data_of_mem_gl hm
      simp only at e; subst e
      obtain ⟨e1, g⟩ := (mem_gl (vch l hl)).mp hm
      exact .inl ⟨_, k, rfl, l, hl, e1.symm, g⟩
    · simp only [Prod.mk.injEq] at e
      exact .inr ⟨m, hm, e.1.symm, e.2.symm⟩
  · rintro (⟨w, k, rfl, l, hl, e, g⟩ | ⟨m, hm, rfl, rfl⟩)
    · exact .inl ⟨l, hl, (mem_gl (vch l hl)).mpr ⟨e.symm, g⟩⟩
    · exact .inr ⟨m, hm, rfl⟩

set_option synthInstance.maxSize 4096 in
theorem gsw_true : ∀ j, j < 2 → ∀ k, k < 2 → ∀ τ : Bool,
    gadB 2 true j (1 - k) (!τ) = gadB 2 true j k τ := by decide

set_option synthInstance.maxSize 4096 in
theorem gsw_false : ∀ j, j < 2 → ∀ k, k < 2 → ∀ τ : Bool,
    gadB 2 false j (1 - k) (!τ) = gadB 2 false (1 - j) k τ := by decide

theorem gad_big {σ : Bool} {j k : Nat} {τ : Bool} (hj : j < 2) (hk : 2 ≤ k) :
    gadB 2 σ j k τ = false := by
  cases σ <;> simp [gadB] <;> omega

theorem swc_lt {v : BV} {ch : BLit → Nat} {B : List BLit} (vch : ∀ l ∈ B, ch l < 2) :
    ∀ l ∈ B, swc v ch l < 2 := by
  intro l hl; unfold swc; split <;> have := vch l hl <;> omega

theorem label_swc {n : Nat} {v : BV} (hv : isX v = true) {B : List BLit} {ch : BLit → Nat} :
    label n B (swc v ch) = label n B ch := by
  unfold label
  congr 2
  apply List.map_congr_left
  intro l _
  unfold swc
  by_cases e : l = (v, true)
  · subst e; simp [swp, hv]
  · simp [e]

theorem rename_main {n : Nat} {v : BV} (hv : isX v = true) {B : List BLit} (_hB : B ∈ baseF n)
    {ch : BLit → Nat} (vch : ∀ l ∈ B, ch l < 2) :
    rename (swP v) (mainS n B ch) = mainS n B (swc v ch) := by
  funext y
  rcases y with ⟨y, τ⟩
  apply propext
  show swF v (y, τ) ∈ mainList n B ch ↔ (y, τ) ∈ mainList n B (swc v ch)
  cases y with
  | data w k =>
    by_cases h : w = v ∧ k < 2
    · obtain ⟨rfl, hk⟩ := h
      simp only [swF, hk, and_self, ite_true]
      rw [mem_mainList vch, mem_mainList (swc_lt vch)]
      simp only [Var.data.injEq, padV, reduceCtorEq, false_and, and_false,
        exists_false, or_false]
      constructor
      · rintro ⟨w, k', ⟨rfl, rfl⟩, l, hl, e, g⟩
        refine ⟨_, k, ⟨rfl, rfl⟩, l, hl, e, ?_⟩
        rcases l with ⟨lv, σ⟩
        simp only at e; subst e
        cases σ
        · have : swc lv ch (lv, false) = ch (lv, false) := by simp [swc]
          rw [this]
          simp only [flip, hv, Bool.false_xor] at g ⊢
          rw [← gsw_true _ (vch _ hl) _ hk]; exact g
        · have : swc lv ch (lv, true) = 1 - ch (lv, true) := by simp [swc]
          rw [this]
          simp only [flip, hv, Bool.true_xor, Bool.not_true] at g ⊢
          rw [← gsw_false _ (vch _ hl) _ hk]; exact g
      · rintro ⟨w, k', ⟨rfl, rfl⟩, l, hl, e, g⟩
        refine ⟨_, 1 - k, ⟨rfl, rfl⟩, l, hl, e, ?_⟩
        rcases l with ⟨lv, σ⟩
        simp only at e; subst e
        cases σ
        · have : swc lv ch (lv, false) = ch (lv, false) := by simp [swc]
          rw [this] at g
          simp only [flip, hv, Bool.false_xor] at g ⊢
          rw [gsw_true _ (vch _ hl) _ hk]; exact g
        · have : swc lv ch (lv, true) = 1 - ch (lv, true) := by simp [swc]
          rw [this] at g
          simp only [flip, hv, Bool.true_xor, Bool.not_true] at g ⊢
          rw [gsw_false _ (vch _ hl) _ hk]; exact g
    · have e : swF v (.data w k, τ) = (.data w k, τ) := by simp [swF, h]
      rw [e, mem_mainList vch, mem_mainList (swc_lt vch), label_swc hv]
      apply or_congr_left
      constructor
      · rintro ⟨w', k', e1, l, hl, e2, g⟩
        refine ⟨w', k', e1, l, hl, e2, ?_⟩
        simp only [Var.data.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1
        by_cases hl' : l = (v, true)
        · subst hl'
          have hk : 2 ≤ k := by
            simp at e2; subst e2; exact Nat.le_of_not_lt (fun hk => h ⟨rfl, hk⟩)
          rw [gad_big (vch _ hl) hk] at g; exact absurd g (by simp)
        · simp only [swc, hl', ite_false]; exact g
      · rintro ⟨w', k', e1, l, hl, e2, g⟩
        refine ⟨w', k', e1, l, hl, e2, ?_⟩
        simp only [Var.data.injEq] at e1; obtain ⟨rfl, rfl⟩ := e1
        by_cases hl' : l = (v, true)
        · subst hl'
          have hk : 2 ≤ k := by
            simp at e2; subst e2; exact Nat.le_of_not_lt (fun hk => h ⟨rfl, hk⟩)
          rw [gad_big (swc_lt vch _ hl) hk] at g; exact absurd g (by simp)
        · simp only [swc, hl', ite_false] at g; exact g
  | lpad l m =>
    show (Var.lpad l m, τ) ∈ mainList n B ch ↔ (Var.lpad l m, τ) ∈ mainList n B (swc v ch)
    rw [mem_mainList vch, mem_mainList (swc_lt vch), label_swc hv]
    simp
  | vpad l j m =>
    show (Var.vpad l j m, τ) ∈ mainList n B ch ↔ (Var.vpad l j m, τ) ∈ mainList n B (swc v ch)
    rw [mem_mainList vch, mem_mainList (swc_lt vch), label_swc hv]
    simp

theorem rename_unit_sw (v : BV) (m : Nat) : rename (swP v) (unitC (padV m)) = unitC (padV m) := by
  funext y
  rcases y with ⟨y, τ⟩
  cases y with
  | data w k =>
    simp only [rename, unitC, swP]
    by_cases h : w = v ∧ k < 2 <;> simp [swF, h, padV]
  | lpad => rfl
  | vpad => rfl

theorem swP_aut {n : Nat} {v : BV} (hv : isX v = true) :
    ∀ C, FS n C → FS n (rename (swP v) C) := by
  rintro C (⟨B, hB, ch, vch, rfl⟩ | ⟨m, hm, rfl⟩)
  · exact .inl ⟨B, hB, swc v ch, swc_lt vch, rename_main hv hB vch⟩
  · exact .inr ⟨m, hm, rename_unit_sw v m⟩

/-- Signed global moves of support at most two. -/
def allowSw (n : Nat) (σ : Perm baseCut) : Prop :=
  SupportAtMost Prod.fst 2 σ ∧ (∀ C, FS n C → FS n (rename σ C)) ∧
  image σ (FS n) = FS n ∧ ∃ v, isX v = true ∧ σ = swP v

theorem swap_onto {n : Nat} {v : BV} (hv : isX v = true) :
    image (swP v) (FS n) = FS n := by
  funext C
  apply propext
  constructor
  · rintro ⟨B,h,rfl⟩
    exact swP_aut hv B h
  · intro h
    refine ⟨rename (swP v) C, swP_aut hv C h, ?_⟩
    funext l
    change C l = C (swF v (swF v l))
    rw [swF_swF]

theorem swP_allow {n : Nat} {v : BV} (hv : isX v = true) : allowSw n (swP v) :=
  ⟨swP_support v, swP_aut hv, swap_onto hv, v, hv, rfl⟩

/-! ## The system and lines -/

abbrev VS (n : Nat) (p : List (Entry Lit)) : Prop := Tracked true baseCut (FS n) (allowSw n) p
abbrev ES (n : Nat) (C : Clause Lit) : Entry Lit := ⟨FS n, C⟩

theorem vs_input {n : Nat} {p : List (Entry Lit)} {C : Clause Lit} (hp : VS n p) (h : FS n C) :
    VS n (ES n C :: p) :=
  .push hp (.input C _ h (fun _ x => x))

theorem vs_cut {n : Nat} {p : List (Entry Lit)} {C1 C2 : Clause Lit} {q : Lit} (hp : VS n p)
    (h1 : ES n C1 ∈ p) (h2 : ES n C2 ∈ p) (pv : Pivot baseCut C1 C2 q) :
    VS n (ES n (resolve baseCut C1 C2 q) :: p) :=
  .push hp (.cut _ _ q _ h1 h2 pv (fun _ x => x) (fun _ x => x) (fun _ x => x))

theorem vs_copy {n : Nat} {p : List (Entry Lit)} {C : Clause Lit} {σ : Perm baseCut}
    (hp : VS n p) (h : ES n C ∈ p) (al : allowSw n σ) : VS n (ES n (rename σ C) :: p) :=
  .push hp (.copy _ σ _ h al (by rintro _ ⟨A,hA,rfl⟩; exact al.2.1 A hA) (fun _ x => x)
    (fun _ x => x) (fun _ => ⟨rfl,al.2.2.1,rfl⟩))

def ExtS (n : Nat) (p q : List (Entry Lit)) (k : Nat) : Prop :=
  VS n q ∧ (∀ e ∈ p, e ∈ q) ∧ q.length ≤ p.length + k

theorem ExtS.refl {n : Nat} {p : List (Entry Lit)} (hp : VS n p) : ExtS n p p 0 :=
  ⟨hp, fun _ x => x, by omega⟩

theorem ExtS.mono {n : Nat} {p q : List (Entry Lit)} {k l : Nat} (h : ExtS n p q k)
    (kl : k ≤ l) : ExtS n p q l := ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem ExtS.trans {n : Nat} {p q r : List (Entry Lit)} {k l : Nat}
    (h1 : ExtS n p q k) (h2 : ExtS n q r l) : ExtS n p r (k + l) :=
  ⟨h2.1, fun e he => h2.2.1 e (h1.2.1 e he), by have := h1.2.2; have := h2.2.2; omega⟩

theorem ExtS.push {n : Nat} {p : List (Entry Lit)} {e : Entry Lit} (h : VS n (e :: p)) :
    ExtS n p (e :: p) 1 :=
  ⟨h, fun _ x => List.mem_cons_of_mem _ x, by simp⟩

theorem foldExtS {n : Nat} {α : Type} (k : Nat) (out : α → List (Entry Lit) → Prop)
    (p : List (Entry Lit)) (hp : VS n p) (L : List α)
    (step : ∀ a ∈ L, ∀ q, VS n q → (∀ e ∈ p, e ∈ q) → ∃ q', ExtS n q q' k ∧ out a q')
    (mono : ∀ a q q', out a q → (∀ e ∈ q, e ∈ q') → out a q') :
    ∃ q, ExtS n p q (k * L.length) ∧ ∀ a ∈ L, out a q := by
  induction L with
  | nil => exact ⟨p, ExtS.refl hp |>.mono (by simp), by simp⟩
  | cons a L ih =>
    obtain ⟨q, hq, hL⟩ := ih (fun a h => step a (List.mem_cons_of_mem _ h))
    obtain ⟨q', hq', ha⟩ := step a List.mem_cons_self q hq.1 hq.2.1
    refine ⟨q', (hq.trans hq').mono (by simp [Nat.mul_succ]), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact mono b q q' (hL b hb) hq'.2.1

/-! ## Steps on lifted lines -/

theorem stepS_cut {n : Nat} {ch : BLit → Nat} {p : List (Entry Lit)} (hp : VS n p)
    {E1 E2 Er : BLit → Prop} {x : BV} {G1 G2 Gr : Nat → Bool → Bool}
    (m1 : ES n (LL 2 ch E1 x G1) ∈ p) (m2 : ES n (LL 2 ch E2 x G2) ∈ p)
    (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2)) (hEr : ∀ l, Un E1 E2 l ↔ Er l)
    {k0 : Nat} {τ0 : Bool} (hk0 : k0 < 2) (g1 : G1 k0 τ0 = true) (g2 : G2 k0 (!τ0) = true)
    (gu : ∀ k, k < 2 → ∀ τ, G1 k τ = true → G2 k (!τ) = true → k = k0 ∧ τ = τ0)
    (gr : ∀ k, k < 2 → ∀ τ, comb G1 G2 k0 τ0 k τ = Gr k τ) :
    VS n (ES n (LL 2 ch Er x Gr) :: p) := by
  have h := vs_cut hp m1 m2 (LL_pivot (Or.inl rfl) a1 a2 uq hk0 g1 g2 gu)
  rw [LL_resolve a1 a2, LL_congr hEr gr] at h
  exact h

theorem LL_swap {ch : BLit → Nat} {E : BLit → Prop} {x : BV} {G : Nat → Bool → Bool}
    (hE : Avoid E x) :
    rename (swP x) (LL 2 ch E x G) = LL 2 ch E x (fun k τ => G (1 - k) (!τ)) := by
  funext y
  rcases y with ⟨y, τ⟩
  cases y with
  | data w k =>
    show LL 2 ch E x G (swF x (.data w k, τ)) = _
    by_cases h : w = x ∧ k < 2
    · obtain ⟨rfl, hk⟩ := h
      have e : swF w (.data w k, τ) = (.data w (1 - k), !τ) := by simp [swF, hk]
      rw [e]
      simp only [LL]
      apply propext
      constructor
      · rintro (⟨l, a, b, _⟩ | ⟨_, _, c⟩)
        · exact absurd b (hE l a)
        · exact .inr ⟨by first | rfl | trivial, hk, c⟩
      · rintro (⟨l, a, b, _⟩ | ⟨_, _, c⟩)
        · exact absurd b (hE l a)
        · exact .inr ⟨by first | rfl | trivial, by omega, c⟩
    · have e : swF x (.data w k, τ) = (.data w k, τ) := by simp [swF, h]
      rw [e]
      simp only [LL]
      apply propext
      constructor
      · rintro (a | ⟨a, b, _⟩)
        · exact .inl a
        · exact absurd ⟨a, b⟩ h
      · rintro (a | ⟨a, b, _⟩)
        · exact .inl a
        · exact absurd ⟨a, b⟩ h
  | lpad => rfl
  | vpad => rfl

theorem stepS_swap {n : Nat} {ch : BLit → Nat} {p : List (Entry Lit)} (hp : VS n p)
    {E : BLit → Prop} {x : BV} (hx : isX x = true) {G G' : Nat → Bool → Bool}
    (m : ES n (LL 2 ch E x G) ∈ p) (a : Avoid E x)
    (hg : ∀ k, k < 2 → ∀ τ, G (1 - k) (!τ) = G' k τ) :
    VS n (ES n (LL 2 ch E x G') :: p) := by
  have h := vs_copy hp m (swP_allow (n := n) hx)
  rw [LL_swap a, LL_congr (fun _ => Iff.rfl) hg] at h
  exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- From the four gadget variants of a pivot block, three resolutions. -/
theorem script3 {n : Nat} {ch : BLit → Nat} {p : List (Entry Lit)} (hp : VS n p)
    {X Y : BLit → Prop} {x : BV} (aX : Avoid X x) (aY : Avoid Y x) (uq : Uniq (Un X Y))
    (mP : ES n (LL 2 ch X x (Np 2)) ∈ p) (mM : ES n (LL 2 ch X x (Nm 2)) ∈ p)
    (m0 : ES n (LL 2 ch Y x (Dg 2 0)) ∈ p) (m1 : ES n (LL 2 ch Y x (Dg 2 1)) ∈ p) :
    ∃ q, ExtS n p q 3 ∧ ES n (LL 2 ch (Un X Y) x emptyG) ∈ q := by
  have aU : Avoid (Un X Y) x := fun l h => h.elim (aX l) (aY l)
  have s1 := stepS_cut (Gr := fun k τ => k == 1 && τ) (Er := Un X Y) hp mP m1 aX aY uq
    (fun _ => Iff.rfl) (k0 := 0) (τ0 := true) (by omega) (by decide) (by decide) (by decide)
    (by decide)
  have s2 := stepS_cut (Gr := fun k τ => k == 1 && !τ) (Er := Un X Y) s1
    (List.mem_cons_of_mem _ mM) (List.mem_cons_of_mem _ m0) aX aY uq
    (fun _ => Iff.rfl) (k0 := 0) (τ0 := false) (by omega) (by decide) (by decide) (by decide)
    (by decide)
  have s3 := stepS_cut (Gr := emptyG) (Er := Un X Y) s2
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self aU aU
    (fun l1 l2 h1 h2 e => uq l1 l2 (h1.elim id id) (h2.elim id id) e)
    (fun l => ⟨fun h => h.elim id id, fun h => .inl h⟩)
    (k0 := 1) (τ0 := true) (by omega) (by decide) (by decide) (by decide) (by decide)
  exact ⟨_, ((ExtS.push s1).trans (ExtS.push s2)).trans (ExtS.push s3), List.mem_cons_self⟩

/-! ## Representatives -/

def CanonS (E : BLit → Prop) (ch : BLit → Nat) : Prop :=
  ∀ l, E l → (swp l = true → ch l = 0) ∧ ch l < 2

def AVS (n : Nat) (p : List (Entry Lit)) (E : BLit → Prop) : Prop :=
  ∀ ch, CanonS E ch → ES n (DLS ch E) ∈ p

theorem AVS_mono {n : Nat} {p q : List (Entry Lit)} {E : BLit → Prop} (h : AVS n p E)
    (pq : ∀ e ∈ p, e ∈ q) : AVS n q E := fun ch c => pq _ (h ch c)

theorem AVS_congr {n : Nat} {p : List (Entry Lit)} {E E' : BLit → Prop}
    (h : AVS n p E) (e : ∀ l, E l ↔ E' l) : AVS n p E' := by
  have : E = E' := funext fun l => propext (e l)
  exact this ▸ h

theorem DLS_ch {ch ch' : BLit → Nat} {E : BLit → Prop} (h : ∀ l, E l → ch l = ch' l) :
    DLS ch E = DLS ch' E := by
  unfold DLS DL
  exact LL_ch (fun l hl => h (flip l) hl)

theorem fE_avoid {E : BLit → Prop} {x : BV} (a : Avoid E x) : Avoid (fE E) x :=
  fun l h e => a (flip l) h e

theorem fE_uniq {E1 E2 : BLit → Prop} (uq : Uniq (Un E1 E2)) : Uniq (Un (fE E1) (fE E2)) := by
  intro l1 l2 h1 h2 e
  have := uq (flip l1) (flip l2) h1 h2 e
  rw [← flip_flip l1, ← flip_flip l2, this]

theorem DLS_ins {ch : BLit → Nat} {E : BLit → Prop} {x : BV} {σ : Bool} (a : Avoid E x)
    (hc : ch (x, σ) < 2) :
    DLS ch (Ins E (x, σ)) = LL 2 (fch ch) (fE E) x (gadB 2 (flip (x, σ)).2 (ch (x, σ))) := by
  have e : fE (Ins E (x, σ)) = Ins (fE E) (flip (x, σ)) := by
    funext l
    simp only [fE, Ins]
    apply propext
    constructor
    · rintro (h | h)
      · exact .inl h
      · exact .inr (by rw [← h, flip_flip])
    · rintro (h | h)
      · exact .inl h
      · exact .inr (by rw [h, flip_flip])
  have hf : flip (x, σ) = (x, xor σ (isX x)) := rfl
  unfold DLS
  rw [e, hf, DL_ins (Or.inl rfl) (fE_avoid a) (by
    rw [← hf]; simp only [fch, flip_flip, nvar]; split <;> exact hc)]
  show _ = LL 2 (fch ch) (fE E) x (gadB 2 (xor σ (isX x)) (ch (x, σ)))
  congr 2
  simp only [fch]; rw [← hf, flip_flip]

theorem upd_canon {E : BLit → Prop} {ch : BLit → Nat} {x : BV} {σ : Bool} {c : Nat}
    (a : Avoid E x) (cE : ∀ l, E l → (swp l = true → ch l = 0) ∧ ch l < 2)
    (hc : swp (x, σ) = true → c = 0) (hc2 : c < 2) :
    CanonS (Ins E (x, σ)) (upd ch (x, σ) c) := by
  rintro l (h | rfl)
  · rw [upd_ne (avoid_ne a h σ)]; exact cE l h
  · rw [upd_eq]; exact ⟨hc, hc2⟩

theorem simOneS {n : Nat} {q : List (Entry Lit)} (hq : VS n q)
    {E1 E2 R : BLit → Prop} {x : BV} (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    (hR : ∀ l, R l ↔ Un E1 E2 l)
    (h1 : AVS n q (Ins E1 (x,true))) (h2 : AVS n q (Ins E2 (x,false)))
    {ch : BLit → Nat} (c : CanonS R ch) :
    ∃ q', ExtS n q q' 4 ∧ ES n (DLS ch R) ∈ q' := by
  have cE1 : ∀ l, E1 l → (swp l = true → ch l = 0) ∧ ch l < 2 :=
    fun l h => c l ((hR l).mpr (.inl h))
  have cE2 : ∀ l, E2 l → (swp l = true → ch l = 0) ∧ ch l < 2 :=
    fun l h => c l ((hR l).mpr (.inr h))
  have f1 : ∀ c', ∀ l, fE E1 l → fch (upd ch (x,true) c') l = fch ch l :=
    fun c' l h => upd_ne (avoid_ne a1 h true)
  have f2 : ∀ c', ∀ l, fE E2 l → fch (upd ch (x,false) c') l = fch ch l :=
    fun c' l h => upd_ne (avoid_ne a2 h false)
  have get1 : ∀ c', (swp (x,true) = true → c' = 0) → c' < 2 →
      ES n (LL 2 (fch ch) (fE E1) x (gadB 2 (flip (x,true)).2 c')) ∈ q := by
    intro c' hc hc2
    have m := h1 _ (upd_canon a1 cE1 hc hc2)
    rw [DLS_ins a1 (by rw [upd_eq]; exact hc2), upd_eq, LL_ch (f1 c')] at m
    exact m
  have get2 : ∀ c', c' < 2 → ES n (LL 2 (fch ch) (fE E2) x (gadB 2 (flip (x,false)).2 c')) ∈ q := by
    intro c' hc2
    have m := h2 _ (upd_canon a2 cE2 (by simp [swp]) hc2)
    rw [DLS_ins a2 (by rw [upd_eq]; exact hc2), upd_eq, LL_ch (f2 c')] at m
    exact m
  have fin : ∀ q' : List (Entry Lit), ES n (LL 2 (fch ch) (Un (fE E1) (fE E2)) x emptyG) ∈ q' →
      ES n (DLS ch R) ∈ q' := by
    intro q' m
    have e : DLS ch R = LL 2 (fch ch) (Un (fE E1) (fE E2)) x emptyG := by
      unfold DLS DL
      rw [LL_x (y := x)]
      exact LL_congr (fun l => hR (flip l)) (fun _ _ _ => rfl)
    rw [e]; exact m
  cases hx : isX x
  · -- chain pivot: positive side has the `D` gadget, negative side the `N` gadget
    have fx1 : (flip (x,true)).2 = true := by simp [flip, hx]
    have fx2 : (flip (x,false)).2 = false := by simp [flip, hx]
    have sx : swp (x,true) = false := by simp [swp, hx]
    have d0 := get1 0 (fun _ => rfl) (by omega)
    have d1 := get1 1 (by simp [sx]) (by omega)
    have n0 := get2 0 (by omega)
    have n1 := get2 1 (by omega)
    rw [fx1] at d0 d1
    rw [fx2] at n0 n1
    obtain ⟨q', hq', m⟩ := script3 hq (fE_avoid a2) (fE_avoid a1)
      (fun l1 l2 h1 h2 e => fE_uniq uq l1 l2 (h1.elim .inr .inl) (h2.elim .inr .inl) e)
      n0 n1 d0 d1
    refine ⟨q', hq'.mono (by omega), fin q' ?_⟩
    rw [LL_congr (E' := Un (fE E1) (fE E2)) (fun l => ⟨fun h => h.elim .inr .inl,
      fun h => h.elim .inr .inl⟩) (fun _ _ _ => rfl)] at m
    exact m
  · -- order pivot: positive side `N⁺` (canonical) and its swap `N⁻`; negative side `D`
    have fx1 : (flip (x,true)).2 = false := by simp [flip, hx]
    have fx2 : (flip (x,false)).2 = true := by simp [flip, hx]
    have p0 := get1 0 (fun _ => rfl) (by omega)
    have d0 := get2 0 (by omega)
    have d1 := get2 1 (by omega)
    rw [fx1] at p0
    rw [fx2] at d0 d1
    have s := stepS_swap (G' := Nm 2) hq hx p0 (fE_avoid a1) (by decide)
    obtain ⟨q', hq', m⟩ := script3 s (fE_avoid a1) (fE_avoid a2) (fE_uniq uq)
      (List.mem_cons_of_mem _ p0) List.mem_cons_self
      (List.mem_cons_of_mem _ d0) (List.mem_cons_of_mem _ d1)
    exact ⟨q', (ExtS.push s).trans hq' |>.mono (by omega), fin q' m⟩

theorem reps_canonS {E : BLit → Prop} {ns : List BLit} (nsfree : ∀ l ∈ ns, swp l = false)
    (_hns : ∀ l, E l → swp l = false → l ∈ ns) {g : BLit → Nat} (hg : g ∈ reps ns) :
    CanonS E g := by
  intro l hl
  have := funs_mem hg l
  by_cases h : l ∈ ns
  · have := this.1 h
    simp at this
    refine ⟨fun s => by rw [nsfree l h] at s; exact absurd s (by simp), by omega⟩
  · have := this.2 h
    exact ⟨fun _ => this, by rw [this]; omega⟩

theorem reps_coverS {E : BLit → Prop} {ns : List BLit} (_nsfree : ∀ l ∈ ns, swp l = false)
    (hns : ∀ l, E l → swp l = false → l ∈ ns)
    {ch : BLit → Nat} (c : CanonS E ch) (hE : ∀ l ∈ ns, E l) :
    ∃ g ∈ reps ns, ∀ l, E l → g l = ch l := by
  obtain ⟨g, hg, e⟩ := funs_cover (dflt := fun _ => (0:Nat)) (as := [0,1]) ch ns (by
    intro y hy
    have := (c y (hE y hy)).2
    simp; omega)
  refine ⟨g, hg, fun l hl => ?_⟩
  by_cases h : l ∈ ns
  · exact e l h
  · rw [(funs_mem hg l).2 h]
    cases hs : swp l
    · exact absurd (hns l hl hs) h
    · exact ((c l hl).1 hs).symm

/-- **Simulation of one base resolution step**, all representatives. -/
theorem simStepS {n : Nat} {p : List (Entry Lit)} (hp : VS n p)
    {E1 E2 R : BLit → Prop} {x : BV} (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    (hR : ∀ l, R l ↔ Un E1 E2 l)
    (h1 : AVS n p (Ins E1 (x,true))) (h2 : AVS n p (Ins E2 (x,false)))
    (ns : List BLit) (nsfree : ∀ l ∈ ns, swp l = false) (hns : ∀ l, R l → swp l = false → l ∈ ns)
    (nsR : ∀ l ∈ ns, R l) :
    ∃ q, ExtS n p q (4 * 2 ^ ns.length) ∧ AVS n q R := by
  obtain ⟨q, hq, hall⟩ := foldExtS 4 (fun g q => ES n (DLS g R) ∈ q) p hp (reps ns)
    (fun g hg q hq pq => simOneS hq a1 a2 uq hR (AVS_mono h1 pq) (AVS_mono h2 pq)
      (reps_canonS nsfree hns hg))
    (fun _ _ _ h hh => hh _ h)
  refine ⟨q, by rw [length_reps] at hq; exact hq, ?_⟩
  intro ch c
  obtain ⟨g, hg, e⟩ := reps_coverS nsfree hns c nsR
  have := hall g hg
  rwa [DLS_ch e] at this

/-! ## Inputs: strip the label pads -/

def KS (B : List BLit) (ch : BLit → Nat) (S : Nat → Prop) : Clause Lit :=
  fun y => y ∈ dataList B ch ∨ ∃ m, S m ∧ y = (padV m, true)

theorem stripS {n : Nat} {B : List BLit} {ch : BLit → Nat} (bound : Nat)
    (hbound : bound ≤ 7 * (labelList n).length) :
    ∀ (todo : List Nat) (S : Nat → Prop) (p : List (Entry Lit)), VS n p →
    (∀ m, S m → m ∈ todo) → (∀ m ∈ todo, m < bound) →
    ES n (KS B ch S) ∈ p →
    ∃ q, ExtS n p q (2 * todo.length) ∧ ES n (KS B ch (fun _ => False)) ∈ q := by
  intro todo
  induction todo with
  | nil =>
    intro S p hp cov _ m
    have : S = fun _ => False := by
      funext v; exact propext ⟨fun h => by simpa using cov v h, False.elim⟩
    subst this
    exact ⟨p, ⟨hp, fun _ x => x, by simp⟩, m⟩
  | cons v rest ih =>
    intro S p hp cov ok m
    have okr : ∀ w ∈ rest, w < bound := fun w h => ok w (List.mem_cons_of_mem _ h)
    by_cases hv : S v
    · have pin : FS n (unitC (padV v)) := .inr ⟨v, by have := ok v List.mem_cons_self; omega, rfl⟩
      have h1 := vs_input hp pin
      have pv : Pivot baseCut (KS B ch S) (unitC (padV v)) (padV v, true) := by
        refine ⟨.inr ⟨v, hv, rfl⟩, rfl, ?_⟩
        intro y _ hy
        have : y = (padV v, true) := by
          rcases y with ⟨y, τ⟩
          simp only [unitC, baseCut, negL, Prod.mk.injEq, Bool.not_eq_false'] at hy
          rw [hy.1, hy.2]
        exact this
      have h2 := vs_cut h1 (List.mem_cons_of_mem _ m) List.mem_cons_self pv
      have e : resolve baseCut (KS B ch S) (unitC (padV v)) (padV v, true) =
          KS B ch (fun w => S w ∧ w ≠ v) := by
        funext y
        rcases y with ⟨y, τ⟩
        simp only [resolve, KS, unitC, baseCut, negL]
        apply propext
        constructor
        · rintro (⟨(h | ⟨w, hw, e⟩), ne⟩ | ⟨e, ne⟩)
          · exact .inl h
          · refine .inr ⟨w, ⟨hw, fun e' => ne ?_⟩, e⟩
            subst e'; exact e
          · exfalso; apply ne; simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.1, by simp [e.2]⟩
        · rintro (h | ⟨w, ⟨hw, ne⟩, e⟩)
          · refine .inl ⟨.inl h, fun e' => ?_⟩
            obtain ⟨l, _, hm⟩ := List.mem_flatMap.mp h
            obtain ⟨k, ek⟩ := data_of_mem_gl hm
            simp only [Prod.mk.injEq] at e'
            simp only at ek; rw [e'.1] at ek; simp [padV] at ek
          · refine .inl ⟨.inr ⟨w, hw, e⟩, fun e' => ne ?_⟩
            rw [e] at e'; simp [padV] at e'; exact e'
      rw [e] at h2
      obtain ⟨q, hq, mq⟩ := ih (fun w => S w ∧ w ≠ v) _ h2
        (fun w ⟨a,b⟩ => by
          rcases List.mem_cons.mp (cov w a) with e | e
          · exact absurd e b
          · exact e) okr List.mem_cons_self
      refine ⟨q, ((ExtS.push h1).trans (ExtS.push h2)).trans hq |> fun h => ⟨h.1, h.2.1, ?_⟩, mq⟩
      have := h.2.2; simp at this ⊢; omega
    · obtain ⟨q, hq, mq⟩ := ih S p hp
        (fun w hw => by
          rcases List.mem_cons.mp (cov w hw) with e | e
          · exact absurd (e ▸ hw) hv
          · exact e) okr m
      exact ⟨q, ⟨hq.1, hq.2.1, by have := hq.2.2; simp; omega⟩, mq⟩

theorem KS_main {n : Nat} {B : List BLit} {ch : BLit → Nat} :
    mainS n B ch = KS B ch (fun m => m < 7 * label n B ch) := by
  funext y
  simp only [mainS, mainList, KS, List.mem_append, List.mem_map, List.mem_range]
  apply propext
  constructor
  · rintro (h | ⟨m, hm, e⟩)
    · exact .inl h
    · exact .inr ⟨m, hm, e.symm⟩
  · rintro (h | ⟨m, hm, e⟩)
    · exact .inl h
    · exact .inr ⟨m, hm, e.symm⟩

theorem KS_empty {B : List BLit} {ch : BLit → Nat} (vch : ∀ l ∈ B, ch l < 2) :
    KS B ch (fun _ => False) = DLS ch (· ∈ B) := by
  funext y
  rcases y with ⟨y, τ⟩
  apply propext
  simp only [KS, false_and, exists_false, or_false]
  cases y with
  | data v k =>
    rw [DLS_data]
    simp only [dataList, List.mem_flatMap]
    constructor
    · rintro ⟨l, hl, hm⟩
      obtain ⟨e, g⟩ := (mem_gl (vch l hl)).mp hm
      exact ⟨l, hl, e.symm, g⟩
    · rintro ⟨l, hl, e, g⟩
      exact ⟨l, hl, (mem_gl (vch l hl)).mpr ⟨e.symm, g⟩⟩
  | lpad l m =>
    simp only [DLS, DL, LL, iff_false]
    intro h
    obtain ⟨l', _, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨k, ek⟩ := data_of_mem_gl hm
    simp at ek
  | vpad l j m =>
    simp only [DLS, DL, LL, iff_false]
    intro h
    obtain ⟨l', _, hm⟩ := List.mem_flatMap.mp h
    obtain ⟨k, ek⟩ := data_of_mem_gl hm
    simp at ek

theorem input_oneS {n : Nat} {B : List BLit} (hB : B ∈ baseF n) {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < 2) {p : List (Entry Lit)} (hp : VS n p) :
    ∃ q, ExtS n p q (1 + 14 * (labelList n).length) ∧ ES n (DLS ch (· ∈ B)) ∈ q := by
  have h1 := vs_input hp (.inl ⟨B, hB, ch, vch, rfl⟩ : FS n (mainS n B ch))
  rw [KS_main] at h1
  have lt := label_lt hB vch
  obtain ⟨q, hq, mq⟩ := stripS (7 * label n B ch) (by omega) (List.range (7 * label n B ch))
    _ _ h1 (fun m hm => List.mem_range.mpr hm) (fun m hm => List.mem_range.mp hm)
    List.mem_cons_self
  rw [KS_empty vch] at mq
  refine ⟨q, (ExtS.push h1).trans hq |>.mono ?_, mq⟩
  simp only [List.length_range]
  omega

def nonswp (B : List BLit) : List BLit := B.filter (fun l => !swp l)

theorem inputAVS {n : Nat} {B : List BLit} (hB : B ∈ baseF n) {p : List (Entry Lit)} (hp : VS n p) :
    ∃ q, ExtS n p q ((1 + 14 * (labelList n).length) * 2 ^ (nonswp B).length) ∧
      AVS n q (· ∈ B) := by
  have nsfree : ∀ l ∈ nonswp B, swp l = false := fun l h => by
    simp only [nonswp, List.mem_filter, Bool.not_eq_true'] at h; exact h.2
  have hns : ∀ l, l ∈ B → swp l = false → l ∈ nonswp B := fun l h e => by
    simp [nonswp, h, e]
  obtain ⟨q, hq, hall⟩ := foldExtS (1 + 14 * (labelList n).length)
    (fun g q => ES n (DLS g (· ∈ B)) ∈ q) p hp (reps (nonswp B))
    (fun g hg q hq _ => input_oneS hB (fun l hl => ((reps_canonS (E := (· ∈ B)) nsfree hns hg)
      l hl).2) hq)
    (fun _ _ _ h hh => hh _ h)
  refine ⟨q, by rw [length_reps] at hq; exact hq, ?_⟩
  intro ch c
  obtain ⟨g, hg, e⟩ := reps_coverS nsfree hns c (fun l h => by
    simp only [nonswp, List.mem_filter] at h; exact h.1)
  have := hall g hg
  rwa [DLS_ch e] at this

end OneMore
