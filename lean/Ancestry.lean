import StaticProjection

/- The upper-bound calculus used for the short refutations. A copy retains the
   premise support of the source as well as that of its image. For global
   copies, both are required to equal the entire formula. -/
namespace StaticProjection
variable {L : Type}

inductive TrackedStep (globalRule : Bool) (d : Cut L) (F : Family L)
    (allow : Perm d → Prop) (previous : List (Entry L)) : Entry L → Prop
  | input (A : Clause L) (Γ : Family L) : Γ A → Sub Γ F →
      TrackedStep globalRule d F allow previous ⟨Γ,A⟩
  | cut (i j : Entry L) (p : L) (Γ : Family L) : i ∈ previous → j ∈ previous →
      Pivot d i.out j.out p → Sub i.src Γ → Sub j.src Γ → Sub Γ F →
      TrackedStep globalRule d F allow previous ⟨Γ, resolve d i.out j.out p⟩
  | copy (i : Entry L) (s : Perm d) (Γ : Family L) : i ∈ previous → allow s →
      Sub (image s i.src) Γ → Sub Γ F → Sub i.src Γ →
      (globalRule = true → i.src = F ∧ image s i.src = F ∧ Γ = F) →
      TrackedStep globalRule d F allow previous ⟨Γ, rename s i.out⟩

inductive Tracked (globalRule : Bool) (d : Cut L) (F : Family L)
    (allow : Perm d → Prop) : List (Entry L) → Prop
  | nil : Tracked globalRule d F allow []
  | push {prev e} : Tracked globalRule d F allow prev →
      TrackedStep globalRule d F allow prev e → Tracked globalRule d F allow (e :: prev)

variable {g : Bool} {d : Cut L} {F : Family L} {allow : Perm d → Prop}
    {p : List (Entry L)} {e : Entry L}

theorem TrackedStep.forget (r : TrackedStep g d F allow p e) : Step d F allow p e := by
  cases r with
  | input _ _ a b => exact .input _ _ a b
  | cut i j x G a b c e f h => exact .cut i j x G a b c e f h
  | copy i s G a b c e _ _ => exact .copy i s G a b c e

theorem Tracked.forget (r : Tracked g d F allow p) : Valid d F allow p := by
  induction r with
  | nil => exact .nil
  | push _ s ih => exact .push ih s.forget

end StaticProjection
