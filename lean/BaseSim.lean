import UpperRep

/-!
# The short base refutation of `F_n`, simulated on `A_{n,s}` with local positive moves

Base lines (as predicates on signed base literals):
* `QC n i t`  : chain prefix `x_{pv i 1, i} ∨ … ∨ x_{pv i t, i} ∨ z_{i,t}`;
* `Pm m i`    : `⋁_{j<m, j≠i} x_{j i}` (vertex `i` has a predecessor among `0..m-1`);
* `Acc m i c` : descent line of stage `m` (`h = m-1`) after eliminating `x_{j h}`, `j < c`:
  `⋁_{c≤j<h} x_{j h} ∨ ¬x_{h i} ∨ ⋁_{j<c, j≠i} x_{j i}` (the middle literal only if `c > 0`).

Supports (ancestry pivot sets): `PZ t` (chain pivots `z_{·,t'}`, `t' < t`), `PS m` (all chain
pivots and all `x_{ab}` with an endpoint `≥ m`), `PA m c = PS m ∪ {x_{j h} : j < c}`.
In each step the pivot is outside the support of the positive parent (regularity).
-/

namespace OneMore
open StaticProjection

def InputsAV (n s : Nat) (p : List (Entry Lit)) : Prop :=
  ∀ B ∈ baseF n, AV n s p (fun _ => False) (· ∈ B)

theorem InputsAV.mono {n s : Nat} {p q : List (Entry Lit)} (h : InputsAV n s p)
    (pq : ∀ e ∈ p, e ∈ q) : InputsAV n s q :=
  fun B hB => AV_mono (h B hB) pq (fun _ x => x)

theorem uniq_sign {U : BLit → Prop} (sg : BV → Bool) (h : ∀ l, U l → l.2 = sg l.1) : Uniq U := by
  intro l1 l2 h1 h2 e
  have a := h l1 h1
  have b := h l2 h2
  rcases l1 with ⟨v1,σ1⟩; rcases l2 with ⟨v2,σ2⟩
  simp only at e a b; subst e; rw [a, b]

theorem pv_inj {i t1 t2 : Nat} (h1 : 1 ≤ t1) (h2 : 1 ≤ t2) (e : pv i t1 = pv i t2) : t1 = t2 := by
  unfold pv at e; split at e <;> split at e <;> omega

/-! ## Chains -/

def QC (n i t : Nat) : BLit → Prop := fun l =>
  (∃ t', 1 ≤ t' ∧ t' ≤ t ∧ l = (.x (pv i t') i, true)) ∨ (t + 2 ≤ n ∧ l = (.z i t, true))

def PZ (t : Nat) : BV → Prop := fun v => ∃ i t', v = .z i t' ∧ t' < t

theorem mem_chainC_iff {n i t : Nat} {l : BLit} : l ∈ chainC n i t ↔
    (2 ≤ t ∧ l = (.z i (t-1), false)) ∨ l = (.x (pv i t) i, true) ∨
    (t + 2 ≤ n ∧ l = (.z i t, true)) := by
  simp only [chainC, List.mem_append]
  constructor
  · rintro ((h | h) | h)
    · split at h
      · simp at h; exact .inl ⟨by assumption, h⟩
      · simp at h
    · simp at h; exact .inr (.inl h)
    · split at h
      · simp at h; exact .inr (.inr ⟨by assumption, h⟩)
      · simp at h
  · rintro (⟨a,h⟩ | h | ⟨a,h⟩)
    · exact .inl (.inl (by simp [a, h]))
    · exact .inl (.inr (by simp [h]))
    · exact .inr (by simp [a, h])

theorem chain_step {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {i t : Nat} (hi : i < n) (ht : 1 ≤ t) (htn : t + 2 ≤ n)
    (h : AV n s p (PZ t) (QC n i t)) :
    ∃ q, Ext n s p q 7 ∧ AV n s q (PZ (t+1)) (QC n i (t+1)) := by
  let E1 : BLit → Prop := fun l => ∃ t', 1 ≤ t' ∧ t' ≤ t ∧ l = (.x (pv i t') i, true)
  let E2 : BLit → Prop := fun l => l = (.x (pv i (t+1)) i, true) ∨
    (t + 3 ≤ n ∧ l = (.z i (t+1), true))
  have mem : chainC n i (t+1) ∈ baseF n := mem_baseF.mpr (.inr (.inr ⟨i, t+1, hi, by omega,
    by omega, rfl⟩))
  have h2 := AV_congr (E' := Ins E2 (.z i t, false)) (inp _ mem) (by
    intro l
    rw [mem_chainC_iff]
    simp only [Ins, E2, show 2 ≤ t + 1 by omega, true_and, Nat.add_sub_cancel]
    constructor
    · rintro (h | h | ⟨a,h⟩)
      · exact .inr h
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨by omega, h⟩)
    · rintro ((h | ⟨a,h⟩) | h)
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨by omega, h⟩)
      · exact .inl h)
  have h1 := AV_congr (E' := Ins E1 (.z i t, true)) h (by
    intro l
    simp only [QC, Ins, E1, htn, true_and])
  obtain ⟨q, hq, av⟩ := simStep (R := QC n i (t+1)) (Q := PZ (t+1)) hs hp
    (by rintro l ⟨t',_,_,rfl⟩; simp)
    (by rintro l (rfl | ⟨_,rfl⟩) <;> simp)
    (uniq_sign (fun _ => true) (by rintro l ((⟨_,_,_,rfl⟩) | (rfl | ⟨_,rfl⟩)) <;> rfl))
    (by
      intro l
      simp only [QC, Un, E1, E2]
      constructor
      · rintro (⟨t',a,b,rfl⟩ | ⟨a,rfl⟩)
        · by_cases e : t' = t + 1
          · subst e; exact .inr (.inl rfl)
          · exact .inl ⟨t',a,by omega,rfl⟩
        · exact .inr (.inr ⟨by omega, rfl⟩)
      · rintro (⟨t',a,b,rfl⟩ | (rfl | ⟨a,rfl⟩))
        · exact .inl ⟨t',a,by omega,rfl⟩
        · exact .inl ⟨t+1,by omega,by omega,rfl⟩
        · exact .inr ⟨by omega, rfl⟩)
    (by rintro ⟨_,_,e,lt⟩; simp at e; omega)
    (by rintro v ⟨a,b,rfl,lt⟩; exact ⟨a,b,rfl,by omega⟩)
    (by intro v h; exact h.elim)
    ⟨i,t,rfl,by omega⟩ h1 h2 [] (by simp)
    (by rintro l (⟨_,_,_,rfl⟩ | ⟨_,rfl⟩) <;> simp)
    (by simp)
  exact ⟨q, hq, av⟩

theorem chain_all {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {i : Nat} (hi : i < n) (_hn : 2 ≤ n) :
    ∀ t, 1 ≤ t → t + 1 ≤ n → ∃ q, Ext n s p q (7 * (t - 1)) ∧ AV n s q (PZ t) (QC n i t) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ htn
    by_cases t0 : t = 0
    · subst t0
      have mem : chainC n i 1 ∈ baseF n :=
        mem_baseF.mpr (.inr (.inr ⟨i, 1, hi, by omega, by omega, rfl⟩))
      refine ⟨p, Ext.refl hp, AV_mono (AV_congr (inp _ mem) ?_) (fun _ x => x)
        (fun _ h => h.elim)⟩
      intro l
      rw [mem_chainC_iff]
      simp only [QC]
      constructor
      · rintro (⟨a,_⟩ | h | h)
        · omega
        · exact .inl ⟨1,by omega,by omega,h⟩
        · exact .inr h
      · rintro (⟨t',a,b,h⟩ | h)
        · have : t' = 1 := by omega
          subst this; exact .inr (.inl h)
        · exact .inr (.inr h)
    · obtain ⟨q, hq, av⟩ := ih (by omega) (by omega)
      obtain ⟨q', hq', av'⟩ := chain_step hs hq.1 (inp.mono hq.2.1) hi (by omega) (by omega) av
      exact ⟨q', (hq.trans hq').mono (by omega), av'⟩

/-! ## Descent -/

def Pm (m i : Nat) : BLit → Prop := fun l => ∃ j, j < m ∧ j ≠ i ∧ l = (.x j i, true)

def Acc (m i c : Nat) : BLit → Prop := fun l =>
  (∃ j, c ≤ j ∧ j < m - 1 ∧ l = (.x j (m-1), true)) ∨ (0 < c ∧ l = (.x (m-1) i, false)) ∨
  (∃ j, j < c ∧ j ≠ i ∧ l = (.x j i, true))

def PS (m : Nat) : BV → Prop := fun v =>
  (∃ a b, v = .x a b ∧ (m ≤ a ∨ m ≤ b)) ∨ (∃ i t, v = .z i t)

def PA (m c : Nat) : BV → Prop := fun v => PS m v ∨ ∃ j, j < c ∧ v = .x j (m-1)

theorem acc_step {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {m i c : Nat} (hm : m ≤ n) (hi : i < m - 1) (hc : c < m - 1)
    (h : AV n s p (PA m c) (Acc m i c)) :
    ∃ q, Ext n s p q 14 ∧ AV n s q (PA m (c+1)) (Acc m i (c+1)) := by
  let hh := m - 1
  let E1 : BLit → Prop := fun l =>
    (∃ j, c + 1 ≤ j ∧ j < m - 1 ∧ l = (.x j (m-1), true)) ∨ (0 < c ∧ l = (.x (m-1) i, false)) ∨
    (∃ j, j < c ∧ j ≠ i ∧ l = (.x j i, true))
  let E2 : BLit → Prop := fun l => l = (.x (m-1) i, false) ∨ (c ≠ i ∧ l = (.x c i, true))
  have h2 : AV n s p (fun _ => False) (Ins E2 (.x c (m-1), false)) := by
    by_cases ci : c = i
    · subst ci
      have mem : antisym c (m-1) ∈ baseF n :=
        mem_baseF.mpr (.inl ⟨c, m-1, by omega, by omega, by omega, rfl⟩)
      refine AV_congr (inp _ mem) ?_
      intro l
      simp only [antisym, List.mem_cons, List.mem_nil_iff, or_false, Ins, E2, ne_eq,
        not_true_eq_false, false_and]
      constructor
      · rintro (h | h)
        · exact .inr h
        · exact .inl h
      · rintro (h | h)
        · exact .inr h
        · exact .inl h
    · have mem : transC c (m-1) i ∈ baseF n :=
        mem_baseF.mpr (.inr (.inl ⟨c, m-1, i, by omega, by omega, by omega, by omega, by omega,
          ci, rfl⟩))
      refine AV_congr (inp _ mem) ?_
      intro l
      simp only [transC, List.mem_cons, List.mem_nil_iff, or_false, Ins, E2, ne_eq, ci,
        not_false_eq_true, true_and]
      constructor
      · rintro (h | h | h)
        · exact .inr h
        · exact .inl (.inl h)
        · exact .inl (.inr h)
      · rintro ((h | h) | h)
        · exact .inr (.inl h)
        · exact .inr (.inr h)
        · exact .inl h
  have h1 := AV_congr (E' := Ins E1 (.x c (m-1), true)) h (by
    intro l
    simp only [Acc, Ins, E1]
    constructor
    · rintro (⟨j,a,b,rfl⟩ | r | r)
      · by_cases e : j = c
        · subst e; exact .inr rfl
        · exact .inl (.inl ⟨j,by omega,b,rfl⟩)
      · exact .inl (.inr (.inl r))
      · exact .inl (.inr (.inr r))
    · rintro ((⟨j,a,b,rfl⟩ | r | r) | rfl)
      · exact .inl ⟨j,by omega,b,rfl⟩
      · exact .inr (.inl r)
      · exact .inr (.inr r)
      · exact .inl ⟨c,by omega,hc,rfl⟩)
  obtain ⟨q, hq, av⟩ := simStep (R := Acc m i (c+1)) (Q := PA m (c+1)) hs hp
    (by
      rintro l (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) e <;> simp at e <;> omega)
    (by rintro l (rfl | ⟨_,rfl⟩) e <;> simp at e <;> omega)
    (uniq_sign (fun v => match v with
        | .x a b => !(a = m - 1 ∧ b = i)
        | .z _ _ => true) (by
      rintro l ((⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) | (rfl | ⟨_,rfl⟩)) <;> simp <;> omega))
    (by
      intro l
      simp only [Acc, Un, E1, E2]
      constructor
      · rintro (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩)
        · exact .inl (.inl ⟨j,a,b,rfl⟩)
        · exact .inr (.inl rfl)
        · by_cases e : j = c
          · subst e; exact .inr (.inr ⟨b,rfl⟩)
          · exact .inl (.inr (.inr ⟨j,by omega,b,rfl⟩))
      · rintro ((⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) | (rfl | ⟨a,rfl⟩))
        · exact .inl ⟨j,a,b,rfl⟩
        · exact .inr (.inl ⟨by omega,rfl⟩)
        · exact .inr (.inr ⟨j,by omega,b,rfl⟩)
        · exact .inr (.inl ⟨by omega,rfl⟩)
        · exact .inr (.inr ⟨c,by omega,a,rfl⟩))
    (by
      rintro ((⟨a,b,e,lt⟩ | ⟨_,_,e⟩) | ⟨j,lt,e⟩) <;> simp at e <;> omega)
    (by
      rintro v (h | ⟨j,lt,rfl⟩)
      · exact .inl h
      · exact .inr ⟨j,by omega,rfl⟩)
    (by intro v h; exact h.elim)
    (.inr ⟨c,by omega,rfl⟩) h1 h2 [(.x (m-1) i, false)] (by simp)
    (by
      rintro l (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) e <;> simp at e ⊢)
    (by simp [Acc])
  exact ⟨q, hq, av⟩

theorem acc_all {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {m i : Nat} (hm : m ≤ n) (hi : i < m - 1)
    (h0 : AV n s p (PS m) (Pm m (m-1))) :
    ∀ c, c ≤ m - 1 → ∃ q, Ext n s p q (14 * c) ∧ AV n s q (PA m c) (Acc m i c) := by
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨p, Ext.refl hp, AV_mono (AV_congr h0 ?_) (fun _ x => x) (fun _ h => .inl h)⟩
    intro l
    simp only [Pm, Acc]
    constructor
    · rintro ⟨j,a,b,rfl⟩; exact .inl ⟨j,by omega,by omega,rfl⟩
    · rintro (⟨j,_,b,rfl⟩ | ⟨a,_⟩ | ⟨j,a,_⟩)
      · exact ⟨j,by omega,by omega,rfl⟩
      · omega
      · omega
  | succ c ih =>
    intro hc
    obtain ⟨q, hq, av⟩ := ih (by omega)
    obtain ⟨q', hq', av'⟩ := acc_step hs hq.1 (inp.mono hq.2.1) hm hi (by omega) av
    exact ⟨q', (hq.trans hq').mono (by omega), av'⟩

theorem stage_one {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {m i : Nat} (hm : m ≤ n) (hi : i < m - 1)
    (hP : ∀ i, i < m → AV n s p (PS m) (Pm m i)) :
    ∃ q, Ext n s p q (14 * (m - 1) + 7) ∧ AV n s q (PS (m-1)) (Pm (m-1) i) := by
  obtain ⟨q, hq, av⟩ := acc_all hs hp inp hm hi (hP (m-1) (by omega)) (m-1) (Nat.le_refl _)
  let E : BLit → Prop := fun l => ∃ j, j < m - 1 ∧ j ≠ i ∧ l = (.x j i, true)
  have h1 := AV_congr (E' := Ins E (.x (m-1) i, true)) (AV_mono (hP i (by omega)) hq.2.1
    (fun _ x => x)) (by
    intro l
    simp only [Pm, Ins, E]
    constructor
    · rintro ⟨j,a,b,rfl⟩
      by_cases e : j = m - 1
      · subst e; exact .inr rfl
      · exact .inl ⟨j,by omega,b,rfl⟩
    · rintro (⟨j,a,b,rfl⟩ | rfl)
      · exact ⟨j,by omega,b,rfl⟩
      · exact ⟨m-1,by omega,by omega,rfl⟩)
  have h2 := AV_congr (E' := Ins E (.x (m-1) i, false)) av (by
    intro l
    simp only [Acc, Ins, E]
    constructor
    · rintro (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩)
      · omega
      · exact .inr rfl
      · exact .inl ⟨j,a,b,rfl⟩
    · rintro (⟨j,a,b,rfl⟩ | rfl)
      · exact .inr (.inr ⟨j,a,b,rfl⟩)
      · exact .inr (.inl ⟨by omega,rfl⟩))
  obtain ⟨q', hq', av'⟩ := simStep (R := Pm (m-1) i) (Q := PS (m-1)) hs hq.1
    (by rintro l ⟨j,a,b,rfl⟩ e; simp at e; omega)
    (by rintro l ⟨j,a,b,rfl⟩ e; simp at e; omega)
    (uniq_sign (fun _ => true) (by rintro l (⟨j,a,b,rfl⟩ | ⟨j,a,b,rfl⟩) <;> rfl))
    (by
      intro l
      simp only [Pm, Un, E]
      constructor
      · rintro ⟨j,a,b,rfl⟩; exact .inl ⟨j,a,b,rfl⟩
      · rintro (⟨j,a,b,rfl⟩ | ⟨j,a,b,rfl⟩) <;> exact ⟨j,a,b,rfl⟩)
    (by rintro (⟨a,b,e,lt⟩ | ⟨_,_,e⟩) <;> simp at e <;> omega)
    (by
      rintro v (⟨a,b,rfl,lt⟩ | h)
      · exact .inl ⟨a,b,rfl,by omega⟩
      · exact .inr h)
    (by
      rintro v ((⟨a,b,rfl,lt⟩ | h) | ⟨j,lt,rfl⟩)
      · exact .inl ⟨a,b,rfl,by omega⟩
      · exact .inr h
      · exact .inl ⟨j,m-1,rfl,by omega⟩)
    (.inl ⟨m-1,i,rfl,by omega⟩) h1 h2 [] (by simp)
    (by rintro l ⟨j,a,b,rfl⟩ e; simp at e)
    (by simp)
  exact ⟨q', (hq.trans hq').mono (by simp), av'⟩

theorem stage_all {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {m : Nat} (hm : m ≤ n) (_hm2 : 2 ≤ m)
    (hP : ∀ i, i < m → AV n s p (PS m) (Pm m i)) :
    ∃ q, Ext n s p q ((14 * (m - 1) + 7) * (m - 1)) ∧
      ∀ i, i < m - 1 → AV n s q (PS (m-1)) (Pm (m-1) i) := by
  obtain ⟨q, hq, hall⟩ := foldExt (14 * (m - 1) + 7)
    (fun i q => AV n s q (PS (m-1)) (Pm (m-1) i)) p hp (List.range (m-1))
    (fun i hi q hq pq => stage_one hs hq (inp.mono pq) hm (List.mem_range.mp hi)
      (fun i h => AV_mono (hP i h) pq (fun _ x => x)))
    (fun _ _ _ h pq => AV_mono h pq (fun _ x => x))
  refine ⟨q, by simpa using hq, fun i hi => hall i (List.mem_range.mpr hi)⟩

theorem descent {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) (h0 : ∀ i, i < n → AV n s p (PS n) (Pm n i)) :
    ∀ k, k + 1 ≤ n → ∃ q, Ext n s p q (k * (21 * (n * n))) ∧
      ∀ i, i < n - k → AV n s q (PS (n-k)) (Pm (n-k) i) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨p, (Ext.refl hp).mono (by simp), by simpa using h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨q, hq, av⟩ := ih (by omega)
    obtain ⟨q', hq', av'⟩ := stage_all hs hq.1 (inp.mono hq.2.1) (m := n - k) (by omega)
      (by omega) av
    have c1 : 14 * (n - k - 1) + 7 ≤ 21 * n := by omega
    have c2 : (14 * (n - k - 1) + 7) * (n - k - 1) ≤ 21 * (n * n) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul c1 (by omega)
    refine ⟨q', (hq.trans hq').mono ?_, ?_⟩
    · have e : (k + 1) * (21 * (n * n)) = k * (21 * (n * n)) + 21 * (n * n) := Nat.succ_mul _ _
      generalize 21 * (n * n) = X at e c2 ⊢
      generalize (14 * (n - k - 1) + 7) * (n - k - 1) = Y at c2 ⊢
      omega
    · intro i hi
      have := av' i (by omega)
      rwa [show n - k - 1 = n - (k+1) by omega] at this

/-! ## Inputs -/

theorem baseF_len {n : Nat} {B : List BLit} (hB : B ∈ baseF n) :
    B.length ≤ 3 ∧ (negs B).length ≤ 2 := by
  rcases mem_baseF.mp hB with ⟨i,j,_,_,_,rfl⟩ | ⟨i,j,k,_,_,_,_,_,_,rfl⟩ | ⟨i,t,_,_,_,rfl⟩
  · simp [antisym, negs]
  · simp [transC, negs]
  · unfold chainC negs
    split <;> split <;> simp

theorem length_flatMap_le {α β : Type} (L : List α) (f : α → List β) (c : Nat)
    (h : ∀ a ∈ L, (f a).length ≤ c) : (L.flatMap f).length ≤ L.length * c := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := h a List.mem_cons_self
    have := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    omega

theorem length_flatMap_range (n c : Nat) {β : Type} (f : Nat → List β)
    (h : ∀ a, a < n → (f a).length ≤ c) : ((List.range n).flatMap f).length ≤ n * c := by
  have := length_flatMap_le (List.range n) f c (fun a ha => h a (List.mem_range.mp ha))
  rwa [List.length_range] at this

theorem length_baseF (n : Nat) : (baseF n).length ≤ n * (n * 1) + n * (n * (n * 1)) + n * n := by
  simp only [baseF, List.length_append]
  have a := length_flatMap_range n (n * 1)
    (fun i => (List.range n).flatMap fun j => if i = j then [] else [antisym i j])
    (fun i _ => length_flatMap_range n 1 _ (fun j _ => by split <;> simp))
  have b := length_flatMap_range n (n * (n * 1))
    (fun i => (List.range n).flatMap fun j => (List.range n).flatMap fun k =>
      if i = j ∨ j = k ∨ i = k then [] else [transC i j k])
    (fun i _ => length_flatMap_range n (n * 1) _ (fun j _ =>
      length_flatMap_range n 1 _ (fun k _ => by split <;> simp)))
  have c := length_flatMap_range n n
    (fun i => (List.range (n-1)).map fun t => chainC n i (t+1)) (fun i _ => by simp)
  omega

theorem inputs_all {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p) :
    ∃ q, Ext n s p q ((1 + 6 * (s + uOf s)) * 4 * (baseF n).length) ∧ InputsAV n s q := by
  obtain ⟨q, hq, hall⟩ := foldExt ((1 + 6 * (s + uOf s)) * 4)
    (fun B q => AV n s q (fun _ => False) (· ∈ B)) p hp (baseF n)
    (fun B hB q hq _ => by
      obtain ⟨q', hq', av⟩ := inputAV (s := s) hB hq
      obtain ⟨l1, l2⟩ := baseF_len hB
      refine ⟨q', hq'.mono ?_, av⟩
      have e1 : 1 + 2 * (B.length * (s + uOf s)) ≤ 1 + 6 * (s + uOf s) := by
        have := Nat.mul_le_mul_right (s + uOf s) l1; omega
      have e2 : 2 ^ (negs B).length ≤ 4 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) l2; simpa using this
      exact Nat.mul_le_mul e1 e2)
    (fun _ _ _ h pq => AV_mono h pq (fun _ x => x))
  exact ⟨q, hq, hall⟩

/-! ## Chains for all vertices -/

theorem chains_all {n s : Nat} (hs : 2 ≤ s) (hn : 2 ≤ n) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) :
    ∃ q, Ext n s p q (7 * (n - 2) * n) ∧ ∀ i, i < n → AV n s q (PS n) (Pm n i) := by
  obtain ⟨q, hq, hall⟩ := foldExt (7 * (n - 2))
    (fun i q => AV n s q (PS n) (Pm n i)) p hp (List.range n)
    (fun i hi q hq pq => by
      have hi := List.mem_range.mp hi
      obtain ⟨q', hq', av⟩ := chain_all hs hq (inp.mono pq) hi hn (n-1) (by omega) (by omega)
      refine ⟨q', hq'.mono (by omega), AV_mono (AV_congr av ?_) (fun _ x => x) ?_⟩
      · intro l
        simp only [QC, Pm]
        constructor
        · rintro (⟨t',a,b,rfl⟩ | ⟨a,_⟩)
          · exact ⟨pv i t', pv_lt (by omega), pv_ne a, rfl⟩
          · omega
        · rintro ⟨j,a,b,rfl⟩
          refine .inl ⟨sl i j, ?_, ?_, by rw [pv_sl b]⟩ <;> unfold sl <;> split <;> omega
      · rintro v ⟨a,b,rfl,_⟩; exact .inr ⟨a,b,rfl⟩)
    (fun _ _ _ h pq => AV_mono h pq (fun _ x => x))
  exact ⟨q, by simpa using hq, fun i hi => hall i (List.mem_range.mpr hi)⟩

/-! ## The closed upper bound -/

/-- **Upper bound (Theorem 1, family A, short side), every `s ≥ 2`.**  `A_{n,s}` has a
refutation in the local positive system `SR-II(s)` (`VP n s`: static local symmetry rule,
sign-preserving permutations of support at most `s`, explicit input supports) whose number of
lines is at most `(1+6(s+u))·4·|F_n| + 7(n-2)n + 21 n^3`. -/
theorem upperA_raw (n s : Nat) (hn : 2 ≤ n) (hs : 2 ≤ s) :
    ∃ p : List (Entry Lit), VP n s p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ (1 + 6 * (s + uOf s)) * 4 * (baseF n).length + 7 * (n - 2) * n +
        (n - 1) * (21 * (n * n)) := by
  obtain ⟨q1, h1, inp⟩ := inputs_all (n := n) (s := s) (p := []) .nil
  obtain ⟨q2, h2, ch⟩ := chains_all hs hn h1.1 inp
  obtain ⟨q3, h3, av⟩ := descent hs h2.1 (inp.mono h2.2.1) ch (n-1) (by omega)
  have av1 := av 0 (by omega)
  rw [show n - (n-1) = 1 by omega] at av1
  have av2 := AV_congr (E' := fun _ => False) av1 (by
    intro l; simp only [Pm, iff_false]; rintro ⟨j,a,b,_⟩; omega)
  obtain ⟨P', _, m⟩ := av2 (fun _ => 0) (fun _ h => h.elim)
  refine ⟨q3, h3.1, ⟨_, m, DL_empty⟩, ?_⟩
  have := (h1.trans h2).trans h3
  have l := this.2.2
  simp only [List.length_nil, Nat.zero_add] at l
  exact l

/-- Clean polynomial form: at most `200 · s · n³` lines. -/
theorem upperA (n s : Nat) (hn : 2 ≤ n) (hs : 2 ≤ s) :
    ∃ p : List (Entry Lit), VP n s p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ 200 * s * (n * n * n) := by
  obtain ⟨p, hp, he, hl⟩ := upperA_raw n s hn hs
  refine ⟨p, hp, he, Nat.le_trans hl ?_⟩
  have hu : uOf s ≤ s := by unfold uOf; omega
  have hB := length_baseF n
  generalize hN : n * n * n = N
  have n3 : n * n ≤ N := hN ▸ Nat.le_mul_of_pos_right _ (by omega)
  have e1 : (baseF n).length ≤ 3 * N := by
    simp only [Nat.mul_one] at hB
    have : n * (n * n) = N := hN ▸ (Nat.mul_assoc _ _ _).symm
    omega
  have e2 : (1 + 6 * (s + uOf s)) * 4 ≤ 50 * s := by omega
  have e3 : (1 + 6 * (s + uOf s)) * 4 * (baseF n).length ≤ 50 * s * (3 * N) :=
    Nat.mul_le_mul e2 e1
  have e4 : 7 * (n - 2) * n ≤ 7 * N := by
    have : (n - 2) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc]; omega
  have e5 : (n - 1) * (21 * (n * n)) ≤ 21 * N := by
    have : (n - 1) * (21 * (n * n)) ≤ n * (21 * (n * n)) := Nat.mul_le_mul_right _ (by omega)
    have e : n * (21 * (n * n)) = 21 * N := by
      rw [← hN, Nat.mul_left_comm, Nat.mul_assoc]
    omega
  have e6 : 50 * s * (3 * N) = 150 * (s * N) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm s 3 N, ← Nat.mul_assoc]
  have e7 : 200 * s * N = 200 * (s * N) := Nat.mul_assoc _ _ _
  have e8 : 2 * N ≤ s * N := Nat.mul_le_mul_right _ hs
  rw [e7]
  omega

end OneMore
