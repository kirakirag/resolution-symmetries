import SignInput

/- The chain expansion and the descent use at most two canonical
   representatives per derived clause. Regularity of the proof on
   comparison variables is witnessed by the predicates PZ, PA, PS. -/
namespace SignHierarchy
open OneMore StaticProjection Review

def InputsAV (n s : Nat) (p : List (Entry Lit)) : Prop :=
  ∀ B ∈ baseF n, AV n s p (fun _ => False) (· ∈ B)

theorem InputsAV.mono {n s : Nat} {p q : List (Entry Lit)} (h : InputsAV n s p)
    (pq : ∀ e ∈ p, e ∈ q) : InputsAV n s q :=
  fun B hB => AV_mono (h B hB) pq (fun _ x => x)

theorem chain_step {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {i t : Nat} (hi : i < n) (ht : 1 ≤ t) (htn : t + 2 ≤ n)
    (h : AV n s p (PZ t) (QC n i t)) :
    ∃ q, Ext n s p q 8 ∧ AV n s q (PZ (t+1)) (QC n i (t+1)) := by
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
  obtain ⟨q, hq, av⟩ := simStep (R := QC n i (t+1)) (Q := PZ (t+1)) hp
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
    ⟨i,t,rfl,by omega⟩ h1 h2 (if t + 3 ≤ n then [(.z i (t+1), true)] else [])
    (by split <;> simp [swp, isX])
    (by
      rintro l (⟨t',_,_,rfl⟩ | ⟨a,rfl⟩) e
      · simp [swp, isX] at e
      · simp [show t + 3 ≤ n by omega])
    (by
      split
      · intro l hl; simp at hl; subst hl; exact .inr ⟨by omega, rfl⟩
      · simp)
  refine ⟨q, hq.mono ?_, av⟩
  split <;> simp

theorem chain_all {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {i : Nat} (hi : i < n) (_hn : 2 ≤ n) :
    ∀ t, 1 ≤ t → t + 1 ≤ n → ∃ q, Ext n s p q (8 * (t - 1)) ∧ AV n s q (PZ t) (QC n i t) := by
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
      obtain ⟨q', hq', av'⟩ := chain_step hq.1 (inp.mono hq.2.1) hi (by omega) (by omega) av
      exact ⟨q', (hq.trans hq').mono (by omega), av'⟩

/-! ## Descent -/

theorem acc_step {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {m i c : Nat} (hm : m ≤ n) (hi : i < m - 1) (hc : c < m - 1)
    (h : AV n s p (PA m c) (OneMore.Acc m i c)) :
    ∃ q, Ext n s p q 8 ∧ AV n s q (PA m (c+1)) (OneMore.Acc m i (c+1)) := by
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
    simp only [OneMore.Acc, Ins, E1]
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
  obtain ⟨q, hq, av⟩ := simStep (R := OneMore.Acc m i (c+1)) (Q := PA m (c+1)) hp
    (by
      rintro l (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) e <;> simp at e <;> omega)
    (by rintro l (rfl | ⟨_,rfl⟩) e <;> simp at e <;> omega)
    (uniq_sign (fun v => match v with
        | .x a b => !(a = m - 1 ∧ b = i)
        | .z _ _ => true) (by
      rintro l ((⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) | (rfl | ⟨_,rfl⟩)) <;> simp <;> omega))
    (by
      intro l
      simp only [OneMore.Acc, Un, E1, E2]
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
    (.inr ⟨c,by omega,rfl⟩) h1 h2 [(.x (m-1) i, false)] (by simp [swp,isX])
    (by
      rintro l (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) e <;> simp [swp,isX] at e ⊢)
    (by simp [OneMore.Acc])
  exact ⟨q, hq, av⟩

theorem acc_all {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {m i : Nat} (hm : m ≤ n) (hi : i < m - 1)
    (h0 : AV n s p (PS m) (Pm m (m-1))) :
    ∀ c, c ≤ m - 1 → ∃ q, Ext n s p q (8 * c) ∧ AV n s q (PA m c) (OneMore.Acc m i c) := by
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨p, Ext.refl hp, AV_mono (AV_congr h0 ?_) (fun _ x => x) (fun _ h => .inl h)⟩
    intro l
    simp only [Pm, OneMore.Acc]
    constructor
    · rintro ⟨j,a,b,rfl⟩; exact .inl ⟨j,by omega,by omega,rfl⟩
    · rintro (⟨j,_,b,rfl⟩ | ⟨a,_⟩ | ⟨j,a,_⟩)
      · exact ⟨j,by omega,by omega,rfl⟩
      · omega
      · omega
  | succ c ih =>
    intro hc
    obtain ⟨q, hq, av⟩ := ih (by omega)
    obtain ⟨q', hq', av'⟩ := acc_step hq.1 (inp.mono hq.2.1) hm hi (by omega) av
    exact ⟨q', (hq.trans hq').mono (by omega), av'⟩

theorem stage_one {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {m i : Nat} (hm : m ≤ n) (hi : i < m - 1)
    (hP : ∀ i, i < m → AV n s p (PS m) (Pm m i)) :
    ∃ q, Ext n s p q (8 * (m - 1) + 4) ∧ AV n s q (PS (m-1)) (Pm (m-1) i) := by
  obtain ⟨q, hq, av⟩ := acc_all hp inp hm hi (hP (m-1) (by omega)) (m-1) (Nat.le_refl _)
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
    simp only [OneMore.Acc, Ins, E]
    constructor
    · rintro (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩)
      · omega
      · exact .inr rfl
      · exact .inl ⟨j,a,b,rfl⟩
    · rintro (⟨j,a,b,rfl⟩ | rfl)
      · exact .inr (.inr ⟨j,a,b,rfl⟩)
      · exact .inr (.inl ⟨by omega,rfl⟩))
  obtain ⟨q', hq', av'⟩ := simStep (R := Pm (m-1) i) (Q := PS (m-1)) hq.1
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
    (by rintro l ⟨j,a,b,rfl⟩ e; simp [swp,isX] at e)
    (by simp)
  exact ⟨q', (hq.trans hq').mono (by simp), av'⟩

theorem stage_all {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) {m : Nat} (hm : m ≤ n) (_hm2 : 2 ≤ m)
    (hP : ∀ i, i < m → AV n s p (PS m) (Pm m i)) :
    ∃ q, Ext n s p q ((8 * (m - 1) + 4) * (m - 1)) ∧
      ∀ i, i < m - 1 → AV n s q (PS (m-1)) (Pm (m-1) i) := by
  obtain ⟨q, hq, hall⟩ := foldExt (8 * (m - 1) + 4)
    (fun i q => AV n s q (PS (m-1)) (Pm (m-1) i)) p hp (List.range (m-1))
    (fun i hi q hq pq => stage_one hq (inp.mono pq) hm (List.mem_range.mp hi)
      (fun i h => AV_mono (hP i h) pq (fun _ x => x)))
    (fun _ _ _ h pq => AV_mono h pq (fun _ x => x))
  refine ⟨q, by simpa using hq, fun i hi => hall i (List.mem_range.mpr hi)⟩

theorem descent {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) (h0 : ∀ i, i < n → AV n s p (PS n) (Pm n i)) :
    ∀ k, k + 1 ≤ n → ∃ q, Ext n s p q (k * (12 * (n * n))) ∧
      ∀ i, i < n - k → AV n s q (PS (n-k)) (Pm (n-k) i) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨p, (Ext.refl hp).mono (by simp), by simpa using h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨q, hq, av⟩ := ih (by omega)
    obtain ⟨q', hq', av'⟩ := stage_all hq.1 (inp.mono hq.2.1) (m := n - k) (by omega)
      (by omega) av
    have c1 : 8 * (n - k - 1) + 4 ≤ 12 * n := by omega
    have c2 : (8 * (n - k - 1) + 4) * (n - k - 1) ≤ 12 * (n * n) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul c1 (by omega)
    refine ⟨q', (hq.trans hq').mono ?_, ?_⟩
    · have e : (k + 1) * (12 * (n * n)) = k * (12 * (n * n)) + 12 * (n * n) := Nat.succ_mul _ _
      generalize 12 * (n * n) = X at e c2 ⊢
      generalize (8 * (n - k - 1) + 4) * (n - k - 1) = Y at c2 ⊢
      omega
    · intro i hi
      have := av' i (by omega)
      rwa [show n - k - 1 = n - (k+1) by omega] at this

/-! ## Inputs -/


theorem inputs_all {n s : Nat} (hn : 2 ≤ n) (hr : 1 ≤ s) {p : List (Entry Lit)} (hp : VP n s p) :
    ∃ q, Ext n s p q (price n s * 8 * (baseF n).length) ∧ InputsAV n s q := by
  obtain ⟨q,hq,hall⟩ := foldExt (price n s * 8)
    (fun B q => AV n s q (fun _ => False) (· ∈ B)) p hp (baseF n)
    (fun B hB q hq _ => by
      obtain ⟨q',hq',av⟩ := inputAV hn hr hB hq
      have l : (nonswp B).length ≤ 3 := Nat.le_trans (List.length_filter_le _ _) (baseF_len hB).1
      have u : 2 ^ (nonswp B).length ≤ 8 := Nat.pow_le_pow_right (by decide) l
      exact ⟨_,hq'.mono (Nat.mul_le_mul_left _ u),av⟩)
    (fun _ _ _ h pq => AV_mono h pq (fun _ x => x))
  exact ⟨q,hq,hall⟩

theorem chains_all {n s : Nat} (hn : 2 ≤ n) {p : List (Entry Lit)} (hp : VP n s p)
    (inp : InputsAV n s p) :
    ∃ q, Ext n s p q (8 * (n - 2) * n) ∧ ∀ i, i < n → AV n s q (PS n) (Pm n i) := by
  obtain ⟨q, hq, hall⟩ := foldExt (8 * (n - 2))
    (fun i q => AV n s q (PS n) (Pm n i)) p hp (List.range n)
    (fun i hi q hq pq => by
      have hi := List.mem_range.mp hi
      obtain ⟨q', hq', av⟩ := chain_all hq (inp.mono pq) hi hn (n-1) (by omega) (by omega)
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
theorem upper_raw (n s : Nat) (hn : 2 ≤ n) (hr : 1 ≤ s) :
    ∃ p : List (Entry Lit), VP n s p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ price n s * 8 * (baseF n).length + 8 * (n - 2) * n +
        (n - 1) * (12 * (n * n)) := by
  obtain ⟨q1, h1, inp⟩ := inputs_all hn hr (n := n) (s := s) (p := []) .nil
  obtain ⟨q2, h2, ch⟩ := chains_all hn h1.1 inp
  obtain ⟨q3, h3, av⟩ := descent h2.1 (inp.mono h2.2.1) ch (n-1) (by omega)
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

end SignHierarchy
