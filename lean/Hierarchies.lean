import SignResults
import ExactLocal

/-!
Numerical statements of the three separations for static symmetry resolution.
The Boolean flag in Short selects local (false) or global (true) copies.
Hard quantifies over LOCAL refutations, including weakening and tautologies.
ExactLocal.lean gives exact_local, cube_root_support and logarithmic_support
for budgets evaluated at the actual number of occurring names.

See Explicit.lean, Ancestry.lean, Relaxed.lean and ReviewResults.lean for
the proof systems. Formula definitions are FA in Lift.lean, input in
SignFamily.lean, and FS in SwapFamily.lean.
-/
namespace Hierarchies
open OneMore StaticProjection Review

/-- Finite upper bounds by lists covering every name and every input clause. -/
def Size (F : Family Lit) (N M : Nat) : Prop :=
  ∃ (xs : List Var) (cs : List (Clause Lit)),
    xs.length ≤ N ∧ cs.length ≤ M ∧
    ∀ C, F C → C ∈ cs ∧ ∀ x t, C (x,t) → x ∈ xs

/-- All input clauses must be available before any inference in the upper proof. The short proof ends at the
empty clause. Both the line costs and the lower bounds include input steps. -/
def Separation (F : Family Lit) (N M : Nat) (globalCopy : Bool)
    (easy : Perm baseCut → Prop) (lines : Nat)
    (difficult : Perm baseCut → Prop) (n : Nat) : Prop :=
  Unsat F ∧ Size F N M ∧
  (∀ rule, ∃ p, Valid baseCut F rule p ∧ Refutes p) ∧
  Short globalCopy baseCut F easy lines ∧
  ∀ p : List (Entry Lit), Loose baseCut F difficult p → Refutes p →
    4^(n/2) ≤ 3^(n/2) * p.length ∧ 2^(n/6) ≤ p.length

theorem zero_signs (σ : Perm baseCut) :
    SignHierarchy.cost 0 σ ↔ allowPos σ := by
  constructor
  · rintro ⟨xs,b,h⟩ y
    by_cases e : (σ.f y).2 = y.2
    · exact e
    · have := List.length_pos_of_mem (h y e)
      omega
  · exact fun h => ⟨[],by decide,fun y e => (e (h y)).elim⟩

theorem one_sign (σ : Perm baseCut) :
    SignHierarchy.cost 1 σ ↔ OneNeg σ := by
  constructor
  · rintro ⟨xs,b,h⟩
    cases xs with
    | nil => exact purePositive ((zero_signs σ).mp ⟨[],by decide,h⟩)
    | cons v xs =>
      have e : xs = [] := by simpa using b
      subst xs
      refine ⟨v,fun y ne => ?_⟩
      by_cases a : (σ.f y).2 = y.2
      · exact a
      · exact (ne (List.mem_singleton.mp (h y a))).elim
  · rintro ⟨v,h⟩
    refine ⟨[v],by simp,fun y e => List.mem_singleton.mpr ?_⟩
    by_cases a : y.1 = v
    · exact a
    · exact (e (h y a)).elim

private theorem shown_mono {F : Family Lit} {g g' : Bool}
    {s t : Perm baseCut → Prop} {p : List (Entry Lit)}
    (h : Shown g baseCut F s p) (inc : ∀ σ, s σ → t σ) (kind : g' = true → g = true) :
    Shown g' baseCut F t p := by
  induction h with
  | nil => exact .nil
  | load _ a ih => exact .load ih a
  | step _ a step ih =>
    refine .step ih a ?_
    cases step with
    | input _ _ b c => exact .input _ _ b c
    | cut l m x Γ b c d e f h => exact .cut l m x Γ b c d e f h
    | copy i σ Γ b c d e f h => exact .copy i σ Γ b (inc σ c) d e f (fun w => h (kind w))

theorem relax_upper {F : Family Lit} {g g' : Bool}
    {s t : Perm baseCut → Prop} {b : Nat} (h : Short g baseCut F s b)
    (inc : ∀ σ, s σ → t σ) (kind : g' = true → g = true) :
    Short g' baseCut F t b := by
  obtain ⟨e,p,v,eq,l⟩ := h
  exact ⟨e,p,shown_mono v inc kind,eq,l⟩

private theorem square (n : Nat) : n^2 = n*n := by simp [Nat.pow_succ]
private theorem cube (n : Nat) : n^3 = n*n*n := by simp [Nat.pow_succ]
private theorem sixth (n : Nat) : n^6 = n*n*n * (n*n*n) := by
  rw [show (6:Nat) = 3+3 by decide,Nat.pow_add,cube]

/-- Row A. Positive local copies on at most s names versus signed local copies
on at most s-1 names. -/
theorem local_support (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) :
    Separation (FA n s) (15*s*n^2) (60*s*n^3) false
      (fun σ => allowPos σ ∧ SupportAtMost Prod.fst s σ) (260*s*n^3)
      (SupportAtMost Prod.fst (s-1)) n := by
  rw [square,cube]
  obtain ⟨u,v,w,h,_⟩ := auditedLocal n s hn hs
  obtain ⟨c,m,x,b,_⟩ := separationA n s hn hs
  exact ⟨u,⟨_,_,b,m,fun C a => ⟨c C a,x C a⟩⟩,v,w,h⟩

/-- Row H. The lower system permits unbounded renaming. -/
theorem reversal_count (n r : Nat) (hn : 3 ≤ n) (hr : 1 ≤ r) :
    Separation (SignHierarchy.input n r)
      (400*n^3 + 4*(r*n^2)) (400*n^3 + 4*(r*n^2)) true
      (fun σ => SignHierarchy.cost r σ ∧ SupportAtMost Prod.fst (2+r) σ)
      (34000*n^6 + 100*(r*n^3)) (SignHierarchy.cost (r-1)) n := by
  rw [square,cube,sixth]
  obtain ⟨u,v,w,h,b,m,c,_⟩ := SignHierarchy.separation n r hn hr
  exact ⟨u,⟨_,_,b,m,fun C a => ⟨c C a,SignHierarchy.varCover (by omega) C a⟩⟩,v,w,h⟩

/-- Row S. Global support two suffices, even against all local permutations
that reverse at most one sign per step. -/
theorem support_two (n : Nat) (hn : 3 ≤ n) :
    Separation (FS n) (200*n^3) (200*n^3) true (SupportAtMost Prod.fst 2)
      (10200*n^6) (SignHierarchy.cost 1) n := by
  rw [cube,sixth]
  obtain ⟨u,v,w,h,_⟩ := auditedSwap n hn
  obtain ⟨c,m,x,b,_⟩ := separationS n hn
  exact ⟨u,⟨_,_,b,m,fun C a => ⟨c C a,x C a⟩⟩,v,
    relax_upper w (fun _ a => a.1) id, harder h (fun σ => (one_sign σ).mp)⟩

/-- The hierarchy also holds within the local system with no support limit. -/
theorem local_reversals (n r : Nat) (hn : 3 ≤ n) (hr : 1 ≤ r) :
    Short false baseCut (SignHierarchy.input n r) (SignHierarchy.cost r)
      (34000*n^6 + 100*(r*n^3)) ∧
    Hard (SignHierarchy.input n r) (SignHierarchy.cost (r-1)) n := by
  obtain ⟨_,_,_,w,h⟩ := reversal_count n r hn hr
  exact ⟨relax_upper w (fun _ a => a.1) (by simp),h⟩

#print axioms local_support
#print axioms reversal_count
#print axioms support_two
#print axioms local_reversals
end Hierarchies
