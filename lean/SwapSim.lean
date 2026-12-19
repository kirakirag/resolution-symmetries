import SwapUpper
import SeparationA

/-!
# Family S. The short base refutation of `F_n` simulated on `FS n` with signed swaps

Same base derivation as BaseSim.lean (chains `QC`, descent lines `Acc`, predecessor lines
`Pm`), now with `AVS`/`simStepS`: at an order pivot the positive parent's canonical variant
`a∨b` is copied by the global signed swap `a ↦ ¬b, b ↦ ¬a` to `¬a∨¬b`; at a chain pivot no
move is needed.  Free variant choices: all literals except positive order literals.
-/

namespace OneMore
open StaticProjection

def InputsAVS (n : Nat) (p : List (Entry Lit)) : Prop :=
  ∀ B ∈ baseF n, AVS n p (· ∈ B)

theorem InputsAVS.mono {n : Nat} {p q : List (Entry Lit)} (h : InputsAVS n p)
    (pq : ∀ e ∈ p, e ∈ q) : InputsAVS n q :=
  fun B hB => AVS_mono (h B hB) pq

/-! ## Chains -/

theorem chain_stepS {n : Nat} {p : List (Entry Lit)} (hp : VS n p)
    (inp : InputsAVS n p) {i t : Nat} (hi : i < n) (ht : 1 ≤ t) (htn : t + 2 ≤ n)
    (h : AVS n p (QC n i t)) :
    ∃ q, ExtS n p q 8 ∧ AVS n q (QC n i (t+1)) := by
  let E1 : BLit → Prop := fun l => ∃ t', 1 ≤ t' ∧ t' ≤ t ∧ l = (.x (pv i t') i, true)
  let E2 : BLit → Prop := fun l => l = (.x (pv i (t+1)) i, true) ∨
    (t + 3 ≤ n ∧ l = (.z i (t+1), true))
  have mem : chainC n i (t+1) ∈ baseF n := mem_baseF.mpr (.inr (.inr ⟨i, t+1, hi, by omega,
    by omega, rfl⟩))
  have h2 := AVS_congr (E' := Ins E2 (.z i t, false)) (inp _ mem) (by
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
  have h1 := AVS_congr (E' := Ins E1 (.z i t, true)) h (by
    intro l
    simp only [QC, Ins, E1, htn, true_and])
  obtain ⟨q, hq, av⟩ := simStepS (R := QC n i (t+1)) hp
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
    h1 h2 (if t + 3 ≤ n then [(.z i (t+1), true)] else [])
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

theorem chain_allS {n : Nat} {p : List (Entry Lit)} (hp : VS n p)
    (inp : InputsAVS n p) {i : Nat} (hi : i < n) (_hn : 2 ≤ n) :
    ∀ t, 1 ≤ t → t + 1 ≤ n → ∃ q, ExtS n p q (8 * (t - 1)) ∧ AVS n q (QC n i t) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ htn
    by_cases t0 : t = 0
    · subst t0
      have mem : chainC n i 1 ∈ baseF n :=
        mem_baseF.mpr (.inr (.inr ⟨i, 1, hi, by omega, by omega, rfl⟩))
      refine ⟨p, (ExtS.refl hp).mono (by simp), AVS_congr (inp _ mem) ?_⟩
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
      obtain ⟨q', hq', av'⟩ := chain_stepS hq.1 (inp.mono hq.2.1) hi (by omega) (by omega) av
      exact ⟨q', (hq.trans hq').mono (by omega), av'⟩

/-! ## Descent -/

theorem acc_stepS {n : Nat} {p : List (Entry Lit)} (hp : VS n p)
    (inp : InputsAVS n p) {m i c : Nat} (hm : m ≤ n) (hi : i < m - 1) (hc : c < m - 1)
    (h : AVS n p (Acc m i c)) :
    ∃ q, ExtS n p q 8 ∧ AVS n q (Acc m i (c+1)) := by
  let E1 : BLit → Prop := fun l =>
    (∃ j, c + 1 ≤ j ∧ j < m - 1 ∧ l = (.x j (m-1), true)) ∨ (0 < c ∧ l = (.x (m-1) i, false)) ∨
    (∃ j, j < c ∧ j ≠ i ∧ l = (.x j i, true))
  let E2 : BLit → Prop := fun l => l = (.x (m-1) i, false) ∨ (c ≠ i ∧ l = (.x c i, true))
  have h2 : AVS n p (Ins E2 (.x c (m-1), false)) := by
    by_cases ci : c = i
    · subst ci
      have mem : antisym c (m-1) ∈ baseF n :=
        mem_baseF.mpr (.inl ⟨c, m-1, by omega, by omega, by omega, rfl⟩)
      refine AVS_congr (inp _ mem) ?_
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
      refine AVS_congr (inp _ mem) ?_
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
  have h1 := AVS_congr (E' := Ins E1 (.x c (m-1), true)) h (by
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
  obtain ⟨q, hq, av⟩ := simStepS (R := Acc m i (c+1)) hp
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
    h1 h2 [(.x (m-1) i, false)] (by simp [swp])
    (by
      rintro l (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) e <;> simp [swp, isX] at e ⊢)
    (by simp [Acc])
  exact ⟨q, hq.mono (by simp), av⟩

theorem acc_allS {n : Nat} {p : List (Entry Lit)} (hp : VS n p)
    (inp : InputsAVS n p) {m i : Nat} (hm : m ≤ n) (hi : i < m - 1)
    (h0 : AVS n p (Pm m (m-1))) :
    ∀ c, c ≤ m - 1 → ∃ q, ExtS n p q (8 * c) ∧ AVS n q (Acc m i c) := by
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨p, (ExtS.refl hp).mono (by simp), AVS_congr h0 ?_⟩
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
    obtain ⟨q', hq', av'⟩ := acc_stepS hq.1 (inp.mono hq.2.1) hm hi (by omega) av
    exact ⟨q', (hq.trans hq').mono (by omega), av'⟩

theorem stage_oneS {n : Nat} {p : List (Entry Lit)} (hp : VS n p)
    (inp : InputsAVS n p) {m i : Nat} (hm : m ≤ n) (hi : i < m - 1)
    (hP : ∀ i, i < m → AVS n p (Pm m i)) :
    ∃ q, ExtS n p q (8 * (m - 1) + 4) ∧ AVS n q (Pm (m-1) i) := by
  obtain ⟨q, hq, av⟩ := acc_allS hp inp hm hi (hP (m-1) (by omega)) (m-1) (Nat.le_refl _)
  let E : BLit → Prop := fun l => ∃ j, j < m - 1 ∧ j ≠ i ∧ l = (.x j i, true)
  have h1 := AVS_congr (E' := Ins E (.x (m-1) i, true)) (AVS_mono (hP i (by omega)) hq.2.1) (by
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
  have h2 := AVS_congr (E' := Ins E (.x (m-1) i, false)) av (by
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
  obtain ⟨q', hq', av'⟩ := simStepS (R := Pm (m-1) i) hq.1
    (by rintro l ⟨j,a,b,rfl⟩ e; simp at e; omega)
    (by rintro l ⟨j,a,b,rfl⟩ e; simp at e; omega)
    (uniq_sign (fun _ => true) (by rintro l (⟨j,a,b,rfl⟩ | ⟨j,a,b,rfl⟩) <;> rfl))
    (by
      intro l
      simp only [Pm, Un, E]
      constructor
      · rintro ⟨j,a,b,rfl⟩; exact .inl ⟨j,a,b,rfl⟩
      · rintro (⟨j,a,b,rfl⟩ | ⟨j,a,b,rfl⟩) <;> exact ⟨j,a,b,rfl⟩)
    h1 h2 [] (by simp)
    (by rintro l ⟨j,a,b,rfl⟩ e; simp [swp, isX] at e)
    (by simp)
  exact ⟨q', (hq.trans hq').mono (by simp), av'⟩

theorem stage_allS {n : Nat} {p : List (Entry Lit)} (hp : VS n p)
    (inp : InputsAVS n p) {m : Nat} (hm : m ≤ n)
    (hP : ∀ i, i < m → AVS n p (Pm m i)) :
    ∃ q, ExtS n p q ((8 * (m - 1) + 4) * (m - 1)) ∧
      ∀ i, i < m - 1 → AVS n q (Pm (m-1) i) := by
  obtain ⟨q, hq, hall⟩ := foldExtS (8 * (m - 1) + 4)
    (fun i q => AVS n q (Pm (m-1) i)) p hp (List.range (m-1))
    (fun i hi q hq pq => stage_oneS hq (inp.mono pq) hm (List.mem_range.mp hi)
      (fun i h => AVS_mono (hP i h) pq))
    (fun _ _ _ h pq => AVS_mono h pq)
  refine ⟨q, by simpa using hq, fun i hi => hall i (List.mem_range.mpr hi)⟩

theorem descentS {n : Nat} {p : List (Entry Lit)} (hp : VS n p)
    (inp : InputsAVS n p) (h0 : ∀ i, i < n → AVS n p (Pm n i)) :
    ∀ k, k + 1 ≤ n → ∃ q, ExtS n p q (k * (12 * (n * n))) ∧
      ∀ i, i < n - k → AVS n q (Pm (n-k) i) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨p, (ExtS.refl hp).mono (by simp), by simpa using h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨q, hq, av⟩ := ih (by omega)
    obtain ⟨q', hq', av'⟩ := stage_allS hq.1 (inp.mono hq.2.1) (m := n - k) (by omega) av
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

/-! ## Inputs and chains for all vertices -/

theorem inputs_allS {n : Nat} {p : List (Entry Lit)} (hp : VS n p) :
    ∃ q, ExtS n p q ((1 + 14 * (labelList n).length) * 8 * (baseF n).length) ∧
      InputsAVS n q := by
  obtain ⟨q, hq, hall⟩ := foldExtS ((1 + 14 * (labelList n).length) * 8)
    (fun B q => AVS n q (· ∈ B)) p hp (baseF n)
    (fun B hB q hq _ => by
      obtain ⟨q', hq', av⟩ := inputAVS hB hq
      refine ⟨q', hq'.mono ?_, av⟩
      have l1 : (nonswp B).length ≤ 3 :=
        Nat.le_trans (List.length_filter_le _ _) (baseF_len hB).1
      have e2 : 2 ^ (nonswp B).length ≤ 8 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) l1; simpa using this
      exact Nat.mul_le_mul_left _ e2)
    (fun _ _ _ h pq => AVS_mono h pq)
  exact ⟨q, hq, hall⟩

theorem chains_allS {n : Nat} (hn : 2 ≤ n) {p : List (Entry Lit)} (hp : VS n p)
    (inp : InputsAVS n p) :
    ∃ q, ExtS n p q (8 * (n - 2) * n) ∧ ∀ i, i < n → AVS n q (Pm n i) := by
  obtain ⟨q, hq, hall⟩ := foldExtS (8 * (n - 2))
    (fun i q => AVS n q (Pm n i)) p hp (List.range n)
    (fun i hi q hq pq => by
      have hi := List.mem_range.mp hi
      obtain ⟨q', hq', av⟩ := chain_allS hq (inp.mono pq) hi hn (n-1) (by omega) (by omega)
      refine ⟨q', hq'.mono (by omega), AVS_congr av ?_⟩
      intro l
      simp only [QC, Pm]
      constructor
      · rintro (⟨t',a,b,rfl⟩ | ⟨a,_⟩)
        · exact ⟨pv i t', pv_lt (by omega), pv_ne a, rfl⟩
        · omega
      · rintro ⟨j,a,b,rfl⟩
        refine .inl ⟨sl i j, ?_, ?_, by rw [pv_sl b]⟩ <;> unfold sl <;> split <;> omega)
    (fun _ _ _ h pq => AVS_mono h pq)
  exact ⟨q, by simpa using hq, fun i hi => hall i (List.mem_range.mpr hi)⟩

/-! ## The short side -/

theorem DLS_empty {ch : BLit → Nat} : DLS ch (fun _ => False) = empty := by
  unfold DLS
  have : fE (fun _ : BLit => False) = fun _ => False := rfl
  rw [this, DL_empty]

/-- **Family S, short proof (raw count).** `FS n` has a refutation in the static system whose
only moves are global signed permutations of support at most two (in fact only the swaps
`swP v`, `a ↦ ¬b, b ↦ ¬a`), with at most
`(1 + 14·|labels|)·8·|F_n| + 8(n-2)n + (n-1)·12n²` lines. -/
theorem upperS_raw (n : Nat) (hn : 2 ≤ n) :
    ∃ p : List (Entry Lit), VS n p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ (1 + 14 * (labelList n).length) * 8 * (baseF n).length + 8 * (n - 2) * n +
        (n - 1) * (12 * (n * n)) := by
  obtain ⟨q1, h1, inp⟩ := inputs_allS (n := n) (p := []) .nil
  obtain ⟨q2, h2, ch⟩ := chains_allS hn h1.1 inp
  obtain ⟨q3, h3, av⟩ := descentS h2.1 (inp.mono h2.2.1) ch (n-1) (by omega)
  have av1 := av 0 (by omega)
  rw [show n - (n-1) = 1 by omega] at av1
  have av2 := AVS_congr (E' := fun _ => False) av1 (by
    intro l; simp only [Pm, iff_false]; rintro ⟨j,a,b,_⟩; omega)
  have m := av2 (fun _ => 0) (fun _ h => h.elim)
  refine ⟨q3, h3.1, ⟨_, m, DLS_empty⟩, ?_⟩
  have := (h1.trans h2).trans h3
  have l := this.2.2
  simp only [List.length_nil, Nat.zero_add] at l
  exact l

/-- Clean polynomial form: at most `10000 · n⁶` lines. -/
theorem upperS (n : Nat) (hn : 2 ≤ n) :
    ∃ p : List (Entry Lit), VS n p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ 10000 * (n * n * n * (n * n * n)) := by
  obtain ⟨p, hp, he, hl⟩ := upperS_raw n hn
  refine ⟨p, hp, he, Nat.le_trans hl ?_⟩
  have hB := length_baseF n
  have hL := length_labelList n
  generalize hN : n * n * n = N
  have n1 : n ≤ N := by
    rw [← hN]
    exact Nat.le_trans (Nat.le_mul_of_pos_right n (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  have n3 : n * n ≤ N := hN ▸ Nat.le_mul_of_pos_right _ (by omega)
  have e1 : (baseF n).length ≤ 3 * N := by
    simp only [Nat.mul_one] at hB
    have : n * (n * n) = N := hN ▸ (Nat.mul_assoc _ _ _).symm
    omega
  have e2 : 1 + 14 * (labelList n).length ≤ 337 * N := by omega
  have e3 : (1 + 14 * (labelList n).length) * 8 * (baseF n).length ≤ (337 * N) * 8 * (3 * N) :=
    Nat.mul_le_mul (Nat.mul_le_mul_right _ e2) e1
  have e4 : 8 * (n - 2) * n ≤ 8 * N := by
    have : (n - 2) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc]; omega
  have e5 : (n - 1) * (12 * (n * n)) ≤ 12 * N := by
    have : (n - 1) * (12 * (n * n)) ≤ n * (12 * (n * n)) := Nat.mul_le_mul_right _ (by omega)
    have e : n * (12 * (n * n)) = 12 * N := by
      rw [← hN, Nat.mul_left_comm, Nat.mul_assoc]
    omega
  have e6 : (337 * N) * 8 * (3 * N) = 8088 * (N * N) := by
    have : (337 * N) * 8 * (3 * N) = (337 * 8 * 3) * (N * N) := by ac_rfl
    simpa using this
  have e7 : N ≤ N * N := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-! ## Size of the family -/

/-- A list containing every clause of `FS n`. -/
def fsList (n : Nat) : List (Clause Lit) :=
  (baseF n).flatMap (fun B => (funs (fun _ => 0) [0,1] B).map (mainS n B)) ++
    (List.range (7 * (labelList n).length)).map (fun m => unitC (padV m))

/-- All variables of `FS n`. -/
def varS (n : Nat) : List Var :=
  (allBV n).flatMap (fun v => [Var.data v 0, Var.data v 1]) ++
    (List.range (7 * (labelList n).length)).map padV

theorem fs_mem {n : Nat} {C : Clause Lit} (h : FS n C) : C ∈ fsList n := by
  rcases h with ⟨B, hB, ch, vch, rfl⟩ | ⟨m, hm, rfl⟩
  · obtain ⟨g, hg, e⟩ := funs_cover (dflt := fun _ => (0:Nat)) (as := [0,1]) ch B
      (fun l hl => by have := vch l hl; simp; omega)
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨B, hB, List.mem_map.mpr ⟨g, hg, ?_⟩⟩)
    exact mainS_congr e
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)

theorem fs_vars {n : Nat} {C : Clause Lit} (h : FS n C) {y : Var} {τ : Bool} (hy : C (y, τ)) :
    y ∈ varS n := by
  rcases h with ⟨B, hB, ch, vch, rfl⟩ | ⟨m, hm, rfl⟩
  · rcases (mem_mainList vch).mp hy with ⟨w, k, rfl, l, hl, e, g⟩ | ⟨m, hm, rfl, _⟩
    · have hk : k < 2 := Nat.lt_of_not_le (fun hk => by rw [gad_big (vch l hl) hk] at g; simp at g)
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, mem_allBV (e ▸ baseF_okV hB hl), ?_⟩)
      have : k = 0 ∨ k = 1 := by omega
      rcases this with rfl | rfl <;> simp
    · have := label_lt hB vch
      exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_range.mpr (by omega), rfl⟩)
  · have : y = padV m := congrArg Prod.fst hy
    subst this
    exact List.mem_append_right _ (List.mem_map.mpr ⟨m, List.mem_range.mpr hm, rfl⟩)

theorem length_fsList (n : Nat) (hn : 1 ≤ n) : (fsList n).length ≤ 200 * (n * n * n) := by
  have a := length_flatMap_le (baseF n) (fun B => (funs (fun _ => 0) [0,1] B).map (mainS n B)) 8
    (fun B hB => by
      rw [List.length_map, length_funs]
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (baseF_len hB).1
      simpa using this)
  have hL := length_labelList n
  have hB := length_baseF n
  simp only [fsList, List.length_append, List.length_map, List.length_range]
  generalize hN : n * n * n = N
  have n2 : n * n ≤ N := hN ▸ Nat.le_mul_of_pos_right _ (by omega)
  have : n * (n * n) = N := hN ▸ (Nat.mul_assoc _ _ _).symm
  simp only [Nat.mul_one] at hB
  omega

theorem length_varS (n : Nat) (hn : 1 ≤ n) : (varS n).length ≤ 200 * (n * n * n) := by
  have a := length_flatMap_le (allBV n) (fun v => [Var.data v 0, Var.data v 1]) 2
    (fun _ _ => by simp)
  have b := length_allBV n
  have hL := length_labelList n
  have hB := length_baseF n
  simp only [varS, List.length_append, List.length_map, List.length_range]
  generalize hN : n * n * n = N
  have n2 : n * n ≤ N := hN ▸ Nat.le_mul_of_pos_right _ (by omega)
  have : n * (n * n) = N := hN ▸ (Nat.mul_assoc _ _ _).symm
  simp only [Nat.mul_one] at hB
  omega

/-- Lower bound for S with positive local moves in the form `2^⌊n/6⌋ ≤ lines`. -/
theorem lowerS_exp (n : Nat) (hn : 3 ≤ n) {p : List (Entry Lit)}
    (proof : Valid baseCut (FS n) allowPos p) (refutation : ∃ e ∈ p, e.out = empty) :
    2 ^ (n / 6) ≤ p.length := by
  have h := lowerS n hn proof refutation
  have g := pow_gap (n / 2)
  have e : n / 2 / 3 = n / 6 := by rw [Nat.div_div_eq_div_mul]
  rw [e] at g
  have : 3 ^ (n/2) * 2 ^ (n / 6) ≤ 3 ^ (n/2) * p.length := Nat.le_trans g h
  exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by omega))

/-- **Family S versus all positive local symmetries, `n ≥ 3`.**
On the same explicit family `FS n` (at most `200 n³` clauses over at most `200 n³` variables):
1. there is a refutation in the static system whose moves are signed permutations of
   support at most two that are automorphisms of `FS n` (global moves), with at most
   `10000·n⁶` lines; the moves used are the swaps `swP v` (`a ↦ ¬b, b ↦ ¬a`, `swP_form`);
2. every refutation in the static LOCAL system with arbitrary positive (sign-preserving)
   permutations of unbounded support has `4^⌊n/2⌋ ≤ 3^⌊n/2⌋·lines`, hence `≥ 2^⌊n/6⌋`. -/
theorem separationS (n : Nat) (hn : 3 ≤ n) :
    (∀ C, FS n C → C ∈ fsList n) ∧ (fsList n).length ≤ 200 * (n * n * n) ∧
    (∀ C, FS n C → ∀ y τ, C (y, τ) → y ∈ varS n) ∧ (varS n).length ≤ 200 * (n * n * n) ∧
    (∃ p : List (Entry Lit), Tracked true baseCut (FS n) (allowSw n) p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ 10000 * (n * n * n * (n * n * n))) ∧
    (∀ p : List (Entry Lit), Valid baseCut (FS n) allowPos p → (∃ e ∈ p, e.out = empty) →
      4 ^ (n / 2) ≤ 3 ^ (n / 2) * p.length ∧ 2 ^ (n / 6) ≤ p.length) :=
  ⟨fun _ h => fs_mem h, length_fsList n (by omega), fun _ h _ _ hy => fs_vars h hy,
   length_varS n (by omega), upperS n (by omega),
   fun _ pr ref => ⟨lowerS n hn pr ref, lowerS_exp n hn pr ref⟩⟩

/-- **Asymptotic separation from positive local moves.** Polynomial (`O(n⁶)`) refutations with signed global
moves of support two, while for every polynomial `c·n^k`, for all large `n` every refutation
with positive permutations of unbounded support (static local rule) is longer. -/
theorem separationS_asymptotic :
    (∀ n, 2 ≤ n → ∃ p : List (Entry Lit), Tracked true baseCut (FS n) (allowSw n) p ∧
      (∃ e ∈ p, e.out = empty) ∧ p.length ≤ 10000 * (n * n * n * (n * n * n))) ∧
    (∀ c k : Nat, ∃ N, ∀ n, N ≤ n → ∀ p : List (Entry Lit),
      Valid baseCut (FS n) allowPos p → (∃ e ∈ p, e.out = empty) → c * n ^ k < p.length) := by
  refine ⟨fun n hn => upperS n hn, fun c k => ?_⟩
  obtain ⟨N, hN⟩ := poly_lt_exp c k
  refine ⟨N + 3, fun n hn p pr ref => ?_⟩
  exact Nat.lt_of_lt_of_le (hN n (by omega)) (lowerS_exp n (by omega) pr ref)

end OneMore
