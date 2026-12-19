import Lift
import Counting

/-!
# Lower bound for `A_{n,s}` against `SRC-II(s-1)`

A seed `ρ : BV → Nat × Bool` chooses in each block a live bit `(ρ v).1 % b` and a
common value `(ρ v).2` for the other bits; pads are set false.
Every seed gives a width obstruction for the pad-free lift (from `BaseOrdering`);
a clause meeting `w` blocks survives on at most `(b+1)^w (2b)^(M-w)` of the
`(2b)^M` seeds.  `static_size_bound` and `stableA` close the argument.
-/

namespace OneMore
open StaticProjection

abbrev Seed := BV → Nat × Bool

def live (b : Nat) (ρ : Seed) (v : BV) : Nat := (ρ v).1 % b

def isLive (n b : Nat) (ρ : Seed) : Var → Prop
  | .data v k => okV n v ∧ k = live b ρ v
  | _ => False

def yesT (n b : Nat) (ρ : Seed) : Lit → Prop
  | (.data v k, τ) => ¬ isLive n b ρ (.data v k) ∧ τ = (ρ v).2
  | (.lpad _ _, τ) => τ = false
  | (.vpad _ _ _, τ) => τ = false

theorem bool_ne {a b : Bool} : a = b → (!a) = b → False := by
  cases a <;> cases b <;> simp

def trialCut (n b : Nat) (ρ : Seed) : Cut Lit where
  neg := negL
  inv := baseCut.inv
  keep x := isLive n b ρ x.1
  yes := yesT n b ρ
  closed := by intro x; simp [negL]
  free := by
    rintro ⟨y,τ⟩ h hy
    cases y with
    | data v k => exact hy.1 h
    | lpad => exact h.elim
    | vpad => exact h.elim
  total := by
    rintro ⟨y,τ⟩ h
    cases y with
    | data v k =>
      by_cases h2 : τ = (ρ v).2
      · exact .inl ⟨h, h2⟩
      · right
        show yesT n b ρ (.data v k, !τ)
        refine ⟨h, ?_⟩
        revert h2; cases τ <;> cases (ρ v).2 <;> simp
    | lpad => cases τ <;> simp [yesT, negL]
    | vpad => cases τ <;> simp [yesT, negL]
  consistent := by
    rintro ⟨y,τ⟩ h h'
    cases y with
    | data v k => exact bool_ne h.2 h'.2
    | lpad => simp [yesT, negL] at h h'; simp_all
    | vpad => simp [yesT, negL] at h h'; simp_all

def transL (ρ : Seed) : Lit → BLit
  | (.data v _, τ) => (v, τ == (ρ v).2)
  | _ => (.x 0 0, true)

def smallT (w : Nat) (A : Clause Lit) : Prop :=
  ∃ S : List BV, S.length + 1 ≤ w ∧ ∀ y τ, A (y,τ) → ∃ v k, y = .data v k ∧ v ∈ S

def canT (n b : Nat) (ρ : Seed) (A : Clause Lit) : Prop :=
  (∀ x, A x → isLive n b ρ x.1) ∧ canB n (fun l => ∃ x, A x ∧ transL ρ x = l)

/-! ## Gadget facts for the restriction (finite check) -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gad_live : ∀ bb, bb < 2 → ∀ σ ∈ [true,false], ∀ j, j < nvar (bb+2) σ → ∀ k0, k0 < bb+2 →
    ∀ c ∈ [true,false], (∀ k, k < bb+2 → (gadB (bb+2) σ j k true = true → (k = k0 ∨ true ≠ c)) ∧
       (gadB (bb+2) σ j k false = true → (k = k0 ∨ false ≠ c))) →
    ((gadB (bb+2) σ j k0 true = true ∧ (true == c) = σ) ∨
     (gadB (bb+2) σ j k0 false = true ∧ (false == c) = σ)) := by
  decide

theorem gad_lt {b : Nat} (hb : 0 < b) {σ : Bool} {j k : Nat} {τ : Bool} (hj : j < nvar b σ)
    (h : gadB b σ j k τ = true) : k < b := by
  unfold gadB at h
  unfold nvar at hj
  cases σ
  · simp at h; exact h.1
  · simp at h hj
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hj
    · exact Nat.mod_lt _ hb

/-! ## The obstruction attached to a seed -/

def gameT (n s : Nat) (hn : 3 ≤ n) (_hs : 2 ≤ s) (ρ : Seed) :
    Obstruction (trialCut n (bOf s) ρ) (restricted baseCut (FA n s)) where
  small := smallT (n/2)
  can := canT n (bOf s) ρ
  root := ⟨fun _ h => h.elim, canB_mono (fun _ ⟨_,h,_⟩ => h.elim) (canB_empty n)⟩
  forget := by
    intro A B sub ⟨h1,h2⟩
    exact ⟨fun x hx => h1 x (sub x hx), canB_mono (fun l ⟨x,hx,e⟩ => ⟨x,sub x hx,e⟩) h2⟩
  avoid := by
    intro C ⟨A0, hA0, act0, hC⟩ act ⟨_, can⟩
    subst hC
    rcases hA0 with ⟨B,hB,ch,vch,rfl⟩ | ⟨y,py,rfl⟩
    · apply baseF_avoid hn hB
      refine canB_mono ?_ can
      intro l hl
      have ok := baseF_okV hB hl
      have hb := bOf_cases s
      have bpos : 0 < bOf s := by omega
      have H : ∀ k (τ' : Bool), gadB (bOf s) l.2 (ch l) k τ' = true →
          (k = live (bOf s) ρ l.1 ∨ τ' ≠ (ρ l.1).2) := by
        intro k τ' hg
        have mem : project baseCut (lift (bOf s) s (uOf s) B ch) (.data l.1 k, τ') :=
          ⟨trivial, l, hl, rfl, hg⟩
        have := act _ mem
        by_cases e : k = live (bOf s) ρ l.1
        · exact .inl e
        · right; intro e2; exact this ⟨fun h => e h.2, e2⟩
      have e2 : bOf s - 2 + 2 = bOf s := by omega
      have gl := gad_live (bOf s - 2) (by omega) l.2 (by cases l.2 <;> simp) (ch l)
        (by rw [e2]; exact vch l hl)
        (live (bOf s) ρ l.1) (by rw [e2]; exact Nat.mod_lt _ bpos)
        (ρ l.1).2 (by cases (ρ l.1).2 <;> simp) (by
          rw [e2]
          intro k _
          exact ⟨H k true, H k false⟩)
      obtain ⟨τ, g1, g2⟩ : ∃ τ : Bool, gadB (bOf s - 2 + 2) l.2 (ch l) (live (bOf s) ρ l.1) τ = true ∧
          (τ == (ρ l.1).2) = l.2 := by
        rcases gl with g | g
        · exact ⟨true, g⟩
        · exact ⟨false, g⟩
      rw [show bOf s - 2 + 2 = bOf s by omega] at g1
      refine ⟨(.data l.1 (live (bOf s) ρ l.1), τ), ⟨⟨ok, rfl⟩, trivial, l, hl, rfl, g1⟩, ?_⟩
      simp only [transL, g2]
    · exfalso
      apply act0 (y,false) rfl
      refine ⟨?_, rfl⟩
      cases y <;> simp_all [isData, padOK]
  answer := by
    intro A small ⟨keepA, can⟩ p kp
    rcases p with ⟨y,τ⟩
    cases y with
    | lpad => exact kp.elim
    | vpad => exact kp.elim
    | data v k =>
      obtain ⟨okv, hk⟩ := kp
      have sm : smallB (n/2) (fun l => ∃ x, A x ∧ transL ρ x = l) := by
        obtain ⟨S,hS,cov⟩ := small
        refine ⟨S,hS,?_⟩
        rintro l ⟨⟨y',τ'⟩,hx,rfl⟩
        obtain ⟨v',k',rfl,hv'⟩ := cov y' τ' hx
        exact hv'
      have key : ∀ q : Lit, isLive n (bOf s) ρ q.1 →
          canB n (addLit (fun l => ∃ x, A x ∧ transL ρ x = l) (transL ρ q)) →
          canT n (bOf s) ρ (extend A q) := by
        intro q lq h
        refine ⟨?_, canB_mono ?_ h⟩
        · rintro x (hx | rfl)
          · exact keepA x hx
          · exact lq
        · rintro l ⟨x,(hx | rfl),rfl⟩
          · exact .inl ⟨x,hx,rfl⟩
          · exact .inr rfl
      have lp : isLive n (bOf s) ρ (Var.data v k) := ⟨okv, hk⟩
      have tp : transL ρ (.data v k, τ) = (v, τ == (ρ v).2) := rfl
      have tn : transL ρ ((trialCut n (bOf s) ρ).neg (.data v k, τ)) =
          (v, !(τ == (ρ v).2)) := by
        show transL ρ (.data v k, !τ) = _
        simp only [transL]; cases τ <;> cases (ρ v).2 <;> rfl
      rcases extendB (by omega) sm can v okv with h | h <;> cases hc : (τ == (ρ v).2)
      · right; apply key _ lp; rw [tn, hc]; exact h
      · left; apply key _ lp; rw [tp, hc]; exact h
      · left; apply key _ lp; rw [tp, hc]; exact h
      · right; apply key _ lp; rw [tn, hc]; exact h

def mkTrial (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) (ρ : Seed) :
    Trial baseCut (restricted baseCut (FA n s)) where
  cut := trialCut n (bOf s) ρ
  same := rfl
  game := gameT n s hn hs ρ

/-! ## The sample space -/

def allBV (n : Nat) : List BV :=
  ((List.range n).flatMap fun j => (List.range n).map fun i => BV.x j i) ++
  ((List.range n).flatMap fun i => (List.range n).map fun t => BV.z i t)

theorem mem_allBV {n : Nat} {v : BV} (h : okV n v) : v ∈ allBV n := by
  cases v with
  | x j i =>
    obtain ⟨hj,hi,_⟩ := h
    simp only [allBV, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    exact .inl ⟨j,hj,i,hi,rfl⟩
  | z i t =>
    obtain ⟨hi,_,ht⟩ := h
    simp only [allBV, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
    exact .inr ⟨i,hi,t,by omega,rfl⟩

def allα (b : Nat) : List (Nat × Bool) := (List.range b).flatMap fun k => [(k,true),(k,false)]

theorem length_allα (b : Nat) : (allα b).length = 2 * b := by
  induction b with
  | zero => simp [allα]
  | succ b ih =>
    simp only [allα, List.range_succ, List.flatMap_append, List.length_append] at ih ⊢
    rw [ih]; simp; omega

open scoped Classical in
theorem mass_allα (b k : Nat) (τ : Bool) :
    ∀ m, m ≤ b → mass (fun a : Nat × Bool => ¬ (¬ (k = a.1 % b) ∧ τ = a.2))
      ((List.range m).flatMap fun k => [(k,true),(k,false)]) ≤ m + (if k < m then 1 else 0) := by
  intro m
  induction m with
  | zero => intro _; simp [mass]
  | succ m ih =>
    intro hm
    have ih := ih (by omega)
    rw [List.range_succ, List.flatMap_append, mass_append]
    have hmod : m % b = m := Nat.mod_eq_of_lt (by omega)
    have two : ∀ (P1 P2 : Prop) (d1 : Decidable P1) (d2 : Decidable P2),
        (@ite _ P1 d1 1 0) + ((@ite _ P2 d2 1 0) + 0) ≤ 2 := by
      intro P1 P2 _ _
      by_cases h1 : P1 <;> by_cases h2 : P2 <;> simp [h1, h2]
    have one : ∀ (P1 P2 : Prop) (d1 : Decidable P1) (d2 : Decidable P2), (P1 → P2 → False) →
        (@ite _ P1 d1 1 0) + ((@ite _ P2 d2 1 0) + 0) ≤ 1 := by
      intro P1 P2 _ _ h
      by_cases h1 : P1 <;> by_cases h2 : P2 <;> simp [h1, h2]
      exact h h1 h2
    have hl : mass (fun a : Nat × Bool => ¬ (¬ (k = a.1 % b) ∧ τ = a.2))
        ([m].flatMap fun k => [(k,true),(k,false)]) ≤ if k = m then 2 else 1 := by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [mass, mass, mass]
      by_cases e : k = m
      · rw [ite_eq_left e]; exact two _ _ _ _
      · rw [ite_eq_right e]; apply one _ _ _ _; intro h1 h2; cases τ
        · exact h2 ⟨fun h => e (h.trans hmod), rfl⟩
        · exact h1 ⟨fun h => e (h.trans hmod), rfl⟩
    by_cases e : k = m
    · rw [ite_eq_left e] at hl
      rw [ite_eq_right (show ¬ k < m by omega)] at ih
      rw [ite_eq_left (show k < m + 1 by omega)]
      omega
    · rw [ite_eq_right e] at hl
      by_cases h1 : k < m
      · rw [ite_eq_left h1] at ih; rw [ite_eq_left (show k < m + 1 by omega)]; omega
      · rw [ite_eq_right h1] at ih; rw [ite_eq_right (show ¬ k < m + 1 by omega)]; omega

/-! ## The bound on surviving seeds for one clause -/

open scoped Classical in
theorem hit_bound (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) (C : Clause Lit) :
    (2 * bOf s) ^ (n/2) *
      mass (fun t => hit t C) ((funs (fun _ => (0,true)) (allα (bOf s)) (allBV n)).map
        (mkTrial n s hn hs)) ≤
    (bOf s + 1) ^ (n/2) * (2 * bOf s) ^ (allBV n).length := by
  rw [mass_map]
  let P : BV → Prop := fun v => okV n v ∧ ∃ k τ, C (.data v k, τ)
  rcases cover_or_many P (n/2) with ⟨S,hS,cov⟩ | ⟨T,hT,nd,hp⟩
  · rw [mass_false]
    · simp
    intro ρ ⟨_, nsmall⟩
    apply nsmall
    refine ⟨S,hS,?_⟩
    intro y τ ⟨hl, hc⟩
    cases y with
    | data v k => exact ⟨v,k,rfl,cov v ⟨hl.1,k,τ,hc⟩⟩
    | lpad => exact hl.elim
    | vpad => exact hl.elim
  · have choice : ∀ v, P v → ∃ kt : Nat × Bool, C (.data v kt.1, kt.2) := by
      intro v ⟨_,k,τ,h⟩; exact ⟨(k,τ),h⟩
    let kt : BV → Nat × Bool := fun v =>
      if h : P v then Classical.choose (choice v h) else (0,true)
    have kt_spec : ∀ v, P v → C (.data v (kt v).1, (kt v).2) := by
      intro v h
      simp only [kt, h, dite_eq_left]
      exact Classical.choose_spec (choice v h)
    let Q : BV → Nat × Bool → Prop := fun v a => ¬ (¬ ((kt v).1 = a.1 % bOf s) ∧ (kt v).2 = a.2)
    have hq : ∀ v, mass (Q v) (allα (bOf s)) ≤ bOf s + 1 := by
      intro v
      have := mass_allα (bOf s) (kt v).1 (kt v).2 (bOf s) (Nat.le_refl _)
      refine Nat.le_trans this ?_
      split <;> omega
    have imp : ∀ ρ, hit (mkTrial n s hn hs ρ) C → ∀ u ∈ T, Q u (ρ u) := by
      intro ρ ⟨act, _⟩ u hu ⟨h1, h2⟩
      have pu := hp u hu
      apply act _ (kt_spec u pu)
      refine ⟨?_, h2⟩
      intro ⟨_, e⟩
      exact h1 e
    have sub : ∀ u ∈ T, u ∈ allBV n := fun u hu => mem_allBV (hp u hu).1
    have main := mass_funs (fun _ => (0,true)) (allα (bOf s)) Q (bOf s + 1) hq (allBV n) T nd sub
    rw [length_allα, hT] at main
    have mono := mass_mono imp (funs (fun _ => (0,true)) (allα (bOf s)) (allBV n))
    calc _ ≤ (2 * bOf s) ^ (n/2) * mass (fun g => ∀ u ∈ T, Q u (g u))
            (funs (fun _ => (0,true)) (allα (bOf s)) (allBV n)) := Nat.mul_le_mul_left _ mono
      _ = mass (fun g => ∀ u ∈ T, Q u (g u))
            (funs (fun _ => (0,true)) (allα (bOf s)) (allBV n)) * (2 * bOf s) ^ (n/2) :=
          Nat.mul_comm _ _
      _ ≤ _ := main

/-! ## Main lower bound -/

/-- **Lower bound (Theorem 1, family A, hard side).** Every refutation of `A_{n,s}`
in the static local system with arbitrary signed permutations of support at most
`s-1` has at least `(2b/(b+1))^w` lines, where `w = ⌊n/2⌋`, `b ∈ {2,3}`. -/
theorem lowerA_raw (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) {p : List (Entry Lit)}
    (proof : Valid baseCut (FA n s) (allowLow s) p) (refutation : ∃ e ∈ p, e.out = empty) :
    (2 * bOf s) ^ (n/2) ≤ p.length * (bOf s + 1) ^ (n/2) := by
  let seeds := (funs (fun _ => (0,true)) (allα (bOf s)) (allBV n)).map (mkTrial n s hn hs)
  have h := static_size_bound (stableA hs) proof refutation seeds ((2 * bOf s) ^ (n/2))
    ((bOf s + 1) ^ (n/2) * (2 * bOf s) ^ (allBV n).length) (hit_bound n s hn hs)
  have len : seeds.length = (2 * bOf s) ^ (allBV n).length := by
    simp [seeds, length_funs, length_allα]
  rw [len] at h
  have pos : 0 < (2 * bOf s) ^ (allBV n).length := Nat.pow_pos (by
    have := bOf_cases s; omega)
  have : (2 * bOf s) ^ (n/2) * (2 * bOf s) ^ (allBV n).length ≤
      (p.length * (bOf s + 1) ^ (n/2)) * (2 * bOf s) ^ (allBV n).length := by
    simpa [Nat.mul_assoc] using h
  exact Nat.le_of_mul_le_mul_right this pos

/-- Uniform form: `4^w ≤ 3^w · lines` for every `s ≥ 2`. -/
theorem lowerA (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) {p : List (Entry Lit)}
    (proof : Valid baseCut (FA n s) (allowLow s) p) (refutation : ∃ e ∈ p, e.out = empty) :
    4 ^ (n/2) ≤ 3 ^ (n/2) * p.length := by
  have h := lowerA_raw n s hn hs proof refutation
  rcases bOf_cases s with hb | hb <;> rw [hb] at h
  · simpa [Nat.mul_comm] using h
  · -- 6^w ≤ L 4^w  implies  4^w ≤ 3^w L
    have e1 : 4 ^ (n/2) * 4 ^ (n/2) ≤ 6 ^ (n/2) * 3 ^ (n/2) := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    have e2 : 6 ^ (n/2) * 3 ^ (n/2) ≤ p.length * 4 ^ (n/2) * 3 ^ (n/2) :=
      Nat.mul_le_mul_right _ h
    have pos : 0 < 4 ^ (n/2) := Nat.pow_pos (by decide)
    have : 4 ^ (n/2) * 4 ^ (n/2) ≤ (3 ^ (n/2) * p.length) * 4 ^ (n/2) := by
      calc _ ≤ _ := e1
        _ ≤ _ := e2
        _ = _ := by simp only [Nat.mul_comm, Nat.mul_left_comm]
    exact Nat.le_of_mul_le_mul_right this pos

end OneMore

#print axioms OneMore.lowerA
