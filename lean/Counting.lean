import StaticProjection

/-!
# Counting over all functions (the "random restriction" sample space)

`funs dflt as vs` lists all functions that agree with `dflt` outside `vs` and take
values in `as` on `vs` (with multiplicity if `vs` has repetitions).  The main lemma
`mass_funs` is the product bound: if each `Q u` holds for at most `q` of the `K`
values, then the predicate `∀ u ∈ T, Q u (g u)` (for a duplicate-free `T ⊆ vs`) holds
for at most `q^|T| K^(|vs|-|T|)` of the listed functions.
-/

namespace StaticProjection
open scoped Classical

variable {β α : Type} [DecidableEq β]

def funs (dflt : β → α) (as : List α) : List β → List (β → α)
  | [] => [dflt]
  | v :: vs => (funs dflt as vs).flatMap
      (fun g => as.map (fun a => fun y => if y = v then a else g y))

theorem length_funs (dflt : β → α) (as : List α) (vs : List β) :
    (funs dflt as vs).length = as.length ^ vs.length := by
  induction vs with
  | nil => simp [funs]
  | cons v vs ih =>
    simp only [funs, List.length_flatMap, List.length_map, List.length_cons]
    have : ∀ (G : List (β → α)), (G.map (fun _ => as.length)).sum = G.length * as.length := by
      intro G; induction G with
      | nil => simp
      | cons g G ihG => simp [ihG, Nat.add_mul]; omega
    rw [this, ih, Nat.pow_succ]

theorem mass_append {γ : Type} (P : γ → Prop) (xs ys : List γ) :
    mass P (xs ++ ys) = mass P xs + mass P ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [List.cons_append, mass, ih]; omega

theorem mass_map {γ δ : Type} (P : δ → Prop) (f : γ → δ) (xs : List γ) :
    mass P (xs.map f) = mass (fun x => P (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, mass, ih]

theorem mass_mono {γ : Type} {P Q : γ → Prop} (h : ∀ x, P x → Q x) (xs : List γ) :
    mass P xs ≤ mass Q xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass]
    by_cases hp : P x
    · simp [hp, h x hp]; omega
    · simp only [hp, ite_false]; split <;> omega

theorem mass_false {γ : Type} {P : γ → Prop} (h : ∀ x, ¬ P x) (xs : List γ) : mass P xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass, h x, ih]

theorem mass_const {γ : Type} (c : Prop) (xs : List γ) :
    mass (fun _ => c) xs = if c then xs.length else 0 := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    simp only [mass, ih, List.length_cons]
    by_cases hc : c <;> simp [hc]; omega

theorem mass_le_length {γ : Type} (P : γ → Prop) (xs : List γ) : mass P xs ≤ xs.length := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp only [mass, List.length_cons]; split <;> omega

theorem mass_flatMap {γ δ : Type} (P : δ → Prop) (h : γ → List δ) (G : List γ) (c : Nat)
    (Q : γ → Prop) (bound : ∀ g, mass P (h g) ≤ if Q g then c else 0) :
    mass P (G.flatMap h) ≤ c * mass Q G := by
  induction G with
  | nil => simp [mass]
  | cons g G ih =>
    simp only [List.flatMap_cons, mass_append, mass, Nat.mul_add]
    have := bound g
    by_cases hq : Q g
    · simp only [hq, ite_true] at this ⊢; omega
    · simp only [hq, ite_false] at this ⊢; omega

/-- The product bound. -/
theorem mass_funs (dflt : β → α) (as : List α) (Q : β → α → Prop) (q : Nat)
    (hq : ∀ u, mass (Q u) as ≤ q) :
    ∀ (vs T : List β), T.Nodup → (∀ u ∈ T, u ∈ vs) →
    mass (fun g => ∀ u ∈ T, Q u (g u)) (funs dflt as vs) * as.length ^ T.length ≤
      q ^ T.length * as.length ^ vs.length := by
  intro vs
  induction vs with
  | nil =>
    intro T _ sub
    cases T with
    | nil => simp [funs, mass]
    | cons u T => exact absurd (sub u List.mem_cons_self) (by simp)
  | cons v vs ih =>
    intro T nd sub
    by_cases hv : v ∈ T
    · -- the coordinate v is constrained
      let T' := T.erase v
      have nd' : T'.Nodup := nd.erase v
      have vT' : v ∉ T' := List.Nodup.not_mem_erase nd
      have sub' : ∀ u ∈ T', u ∈ vs := by
        intro u hu
        have hne : u ≠ v := fun e => vT' (e ▸ hu)
        rcases List.mem_cons.mp (sub u (List.mem_of_mem_erase hu)) with e | h
        · exact absurd e hne
        · exact h
      have lenT : T.length = T'.length + 1 := by
        rw [List.length_erase_of_mem hv]
        have := List.length_pos_of_mem hv
        omega
      have step := mass_flatMap (fun g => ∀ u ∈ T, Q u (g u))
        (fun g => as.map (fun a => fun y => if y = v then a else g y)) (funs dflt as vs) q
        (fun g => ∀ u ∈ T', Q u (g u)) (by
          intro g
          rw [mass_map]
          by_cases hg : ∀ u ∈ T', Q u (g u)
          · rw [ite_eq_left hg]
            refine Nat.le_trans (mass_mono ?_ as) (hq v)
            intro a ha
            have := ha v hv
            simpa using this
          · rw [ite_eq_right hg]
            apply Nat.le_of_eq
            apply mass_false
            intro a ha
            apply hg
            intro u hu
            have hne : u ≠ v := fun e => vT' (e ▸ hu)
            have := ha u (List.mem_of_mem_erase hu)
            simpa [hne] using this)
      have ih' := ih T' nd' sub'
      simp only [funs] at step ⊢
      rw [lenT, List.length_cons, Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]
      have h1 := Nat.mul_le_mul_right (as.length ^ T'.length * as.length) step
      have h2 := Nat.mul_le_mul_left (q * as.length) ih'
      calc _ ≤ q * mass (fun g => ∀ u ∈ T', Q u (g u)) (funs dflt as vs) *
              (as.length ^ T'.length * as.length) := h1
        _ = (q * as.length) * (mass (fun g => ∀ u ∈ T', Q u (g u)) (funs dflt as vs) *
              as.length ^ T'.length) := by
            simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
        _ ≤ (q * as.length) * (q ^ T'.length * as.length ^ vs.length) := h2
        _ = _ := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    · -- the coordinate v is free
      have sub' : ∀ u ∈ T, u ∈ vs := by
        intro u hu
        have hne : u ≠ v := fun e => hv (e ▸ hu)
        rcases List.mem_cons.mp (sub u hu) with e | h
        · exact absurd e hne
        · exact h
      have step := mass_flatMap (fun g => ∀ u ∈ T, Q u (g u))
        (fun g => as.map (fun a => fun y => if y = v then a else g y)) (funs dflt as vs)
        as.length (fun g => ∀ u ∈ T, Q u (g u)) (by
          intro g
          rw [mass_map]
          by_cases hg : ∀ u ∈ T, Q u (g u)
          · rw [ite_eq_left hg]
            exact mass_le_length _ _
          · rw [ite_eq_right hg]
            apply Nat.le_of_eq
            apply mass_false
            intro a ha
            apply hg
            intro u hu
            have hne : u ≠ v := fun e => hv (e ▸ hu)
            have := ha u hu
            simpa [hne] using this)
      have ih' := ih T nd sub'
      simp only [funs] at step ⊢
      rw [List.length_cons, Nat.pow_succ]
      have h1 := Nat.mul_le_mul_right (as.length ^ T.length) step
      have h2 := Nat.mul_le_mul_left as.length ih'
      calc _ ≤ as.length * mass (fun g => ∀ u ∈ T, Q u (g u)) (funs dflt as vs) *
              as.length ^ T.length := h1
        _ = as.length * (mass (fun g => ∀ u ∈ T, Q u (g u)) (funs dflt as vs) *
              as.length ^ T.length) := by rw [Nat.mul_assoc]
        _ ≤ as.length * (q ^ T.length * as.length ^ vs.length) := h2
        _ = _ := by simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- Greedy choice: either a short cover or many distinct witnesses. -/
theorem cover_or_many {γ : Type} (P : γ → Prop) (w : Nat) :
    (∃ S : List γ, S.length + 1 ≤ w ∧ ∀ v, P v → v ∈ S) ∨
    (∃ T : List γ, T.length = w ∧ T.Nodup ∧ ∀ v ∈ T, P v) := by
  induction w with
  | zero => exact .inr ⟨[], rfl, List.nodup_nil, by simp⟩
  | succ w ih =>
    rcases ih with ⟨S,hS,cov⟩ | ⟨T,hT,nd,hp⟩
    · exact .inl ⟨S, by omega, cov⟩
    · by_cases all : ∀ v, P v → v ∈ T
      · exact .inl ⟨T, by omega, all⟩
      · apply Classical.byContradiction
        intro hno
        apply all
        intro v pv
        apply Classical.byContradiction
        intro vT
        apply hno
        refine .inr ⟨v :: T, by simp [hT], List.nodup_cons.mpr ⟨vT, nd⟩, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | h
        · exact pv
        · exact hp u h

end StaticProjection
