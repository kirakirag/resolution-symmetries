import Lift

/-!
# Positive global moves for `A_{n,s}` (even `s`, and `s = 3`)

`rot b u x j` rotates the bits of block `x` by `j` (mod `b`) and, in the same way,
the variant indices of the variant pads of the positive literal `(x,true)`.
It is a sign-preserving permutation of support at most `b + b*u`, which equals `s`
when `b = 2` (even `s`) or `u = 0` (`s = 3`), and it maps every input clause of
`FA n s` to an input clause (a global automorphism).
-/

namespace OneMore
open StaticProjection

def rotK (b j k : Nat) : Nat := if k < b then (k + j) % b else k
def unrotK (b j k : Nat) : Nat := if k < b then (k + (b - j)) % b else k

theorem rot_unrot {b j k : Nat} (hb : b = 2 ∨ b = 3) (hj : j < b) :
    rotK b j (unrotK b j k) = k := by
  rcases hb with rfl | rfl <;> unfold rotK unrotK <;> split <;> (try split) <;> omega

theorem unrot_rot {b j k : Nat} (hb : b = 2 ∨ b = 3) (hj : j < b) :
    unrotK b j (rotK b j k) = k := by
  rcases hb with rfl | rfl <;> unfold rotK unrotK <;> split <;> (try split) <;> omega

theorem rotK_lt {b j k : Nat} (hb : b = 2 ∨ b = 3) : rotK b j k < b ↔ k < b := by
  rcases hb with rfl | rfl <;> unfold rotK <;> split <;> constructor <;> intro <;> omega

theorem unrotK_lt {b j k : Nat} (hb : b = 2 ∨ b = 3) : unrotK b j k < b ↔ k < b := by
  rcases hb with rfl | rfl <;> unfold unrotK <;> split <;> constructor <;> intro <;> omega

def rotF (b u : Nat) (x : BV) (j : Nat) : Lit → Lit
  | (.data v k, τ) => if v = x then (.data v (rotK b j k), τ) else (.data v k, τ)
  | (.vpad l i m, τ) => if l = (x,true) ∧ m < u then (.vpad l (rotK b j i) m, τ)
      else (.vpad l i m, τ)
  | y => y

def unrotF (b u : Nat) (x : BV) (j : Nat) : Lit → Lit
  | (.data v k, τ) => if v = x then (.data v (unrotK b j k), τ) else (.data v k, τ)
  | (.vpad l i m, τ) => if l = (x,true) ∧ m < u then (.vpad l (unrotK b j i) m, τ)
      else (.vpad l i m, τ)
  | y => y

def rot (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b) : Perm baseCut where
  f := rotF b u x j
  g := unrotF b u x j
  gf := by
    rintro ⟨y,τ⟩
    cases y with
    | data v k =>
      by_cases e : v = x
      · subst e; simp [rotF, unrotF, unrot_rot hb hj]
      · simp [rotF, unrotF, e]
    | lpad l m => rfl
    | vpad l i m =>
      by_cases e : l = (x,true) ∧ m < u
      · simp [rotF, unrotF, e, unrot_rot hb hj]
      · simp [rotF, unrotF, e]
  fg := by
    rintro ⟨y,τ⟩
    cases y with
    | data v k =>
      by_cases e : v = x
      · subst e; simp [rotF, unrotF, rot_unrot hb hj]
      · simp [rotF, unrotF, e]
    | lpad l m => rfl
    | vpad l i m =>
      by_cases e : l = (x,true) ∧ m < u
      · simp [rotF, unrotF, e, rot_unrot hb hj]
      · simp [rotF, unrotF, e]
  sign := by
    rintro ⟨y,τ⟩
    cases y with
    | data v k => by_cases e : v = x <;> simp [unrotF, baseCut, negL, e]
    | lpad l m => rfl
    | vpad l i m => by_cases e : l = (x,true) ∧ m < u <;> simp [unrotF, baseCut, negL, e]

theorem rot_f (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b) :
    (rot b u hb x j hj).f = rotF b u x j := rfl
theorem rot_g (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b) :
    (rot b u hb x j hj).g = unrotF b u x j := rfl

/-- Permitted moves of the short system: sign-preserving, support at most `s`. -/
def allowUp (s : Nat) (σ : Perm baseCut) : Prop :=
  (∀ y, (σ.f y).2 = y.2) ∧ SupportAtMost Prod.fst s σ

theorem rot_positive (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b) :
    ∀ y, ((rot b u hb x j hj).f y).2 = y.2 := by
  rintro ⟨y,τ⟩
  cases y with
  | data v k => show (rotF b u x j _).2 = _; by_cases e : v = x <;> simp [rotF, e]
  | lpad l m => rfl
  | vpad l i m => show (rotF b u x j _).2 = _; by_cases e : l = (x,true) ∧ m < u <;> simp [rotF, e]

theorem rot_support (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b) :
    SupportAtMost Prod.fst (b + b * u) (rot b u hb x j hj) := by
  refine ⟨(List.range b).map (fun k => Var.data x k) ++
    (List.range b).flatMap (fun i => (List.range u).map (fun m => Var.vpad (x,true) i m)), ?_, ?_⟩
  · simp only [List.length_append, List.length_map, List.length_range, List.length_flatMap]
    have : ∀ (L : List Nat), (L.map (fun _ => u)).sum = L.length * u := by
      intro L; induction L with
      | nil => simp
      | cons a L ih => simp [ih, Nat.add_mul]; omega
    rw [this, List.length_range]
    exact Nat.le_refl _
  · rintro ⟨y,τ⟩ hne
    cases y with
    | data v k =>
      by_cases e : v = x
      · subst e
        by_cases hk : k < b
        · simp [hk]
        · exfalso; apply hne; rw [rot_f]; simp [rotF, rotK, hk]
      · exfalso; apply hne; rw [rot_f]; simp [rotF, e]
    | lpad l m => exact absurd rfl hne
    | vpad l i m =>
      by_cases e : l = (x,true) ∧ m < u
      · obtain ⟨rfl, hm⟩ := e
        by_cases hi : i < b
        · simp [hi, hm]
        · exfalso; apply hne; rw [rot_f]; simp [rotF, rotK, hi]
      · exfalso; apply hne; rw [rot_f]; simp [rotF, e]

theorem rot_allow {_n s : Nat} (hs : 2 ≤ s) (hsmall : bOf s = 2 ∨ uOf s = 0) (x : BV) (j : Nat)
    (hj : j < bOf s) : allowUp s (rot (bOf s) (uOf s) (bOf_cases s) x j hj) := by
  refine ⟨rot_positive _ _ _ _ _ _, ?_⟩
  obtain ⟨m, hm, cov⟩ := rot_support (bOf s) (uOf s) (bOf_cases s) x j hj
  refine ⟨m, ?_, cov⟩
  have := s_eq hs
  rcases hsmall with h | h
  · rw [h] at hm this; omega
  · rw [h] at hm this; omega

/-! ## Equivariance of the gadget under rotation (finite check) -/

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gad_equiv2 : ∀ j, j < 2 → ∀ c, c < 2 → ∀ k, k < 2 → ∀ τ ∈ [true,false],
    gadB 2 true c (unrotK 2 j k) τ = gadB 2 true (rotK 2 j c) k τ := by decide
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
theorem gad_equiv3 : ∀ j, j < 3 → ∀ c, c < 3 → ∀ k, k < 3 → ∀ τ ∈ [true,false],
    gadB 3 true c (unrotK 3 j k) τ = gadB 3 true (rotK 3 j c) k τ := by decide

theorem gad_equiv {b j c k : Nat} {τ : Bool} (hb : b = 2 ∨ b = 3) (hj : j < b) (hc : c < b) :
    gadB b true c (unrotK b j k) τ = gadB b true (rotK b j c) k τ := by
  by_cases hk : k < b
  · rcases hb with rfl | rfl
    · exact gad_equiv2 j hj c hc k hk τ (by cases τ <;> simp)
    · exact gad_equiv3 j hj c hc k hk τ (by cases τ <;> simp)
  · have e : unrotK b j k = k := by simp [unrotK, hk]
    rw [e]
    have r : rotK b j c < b := (rotK_lt hb).mpr hc
    simp only [gadB, ite_true]
    have h1 : (k == c) = false := by simp; omega
    have h2 : (k == (c+1) % b) = false := by
      simp; have := Nat.mod_lt (c+1) (show 0 < b by omega); omega
    have h3 : (k == rotK b j c) = false := by simp; omega
    have h4 : (k == (rotK b j c + 1) % b) = false := by
      simp; have := Nat.mod_lt (rotK b j c + 1) (show 0 < b by omega); omega
    rw [h1, h2, h3, h4]

theorem gad_neg_unrot {b j c k : Nat} {τ : Bool} (hb : b = 2 ∨ b = 3) :
    gadB b false c (unrotK b j k) τ = gadB b false c k τ := by
  simp only [gadB]
  have := unrotK_lt (j := j) (k := k) hb
  by_cases hk : k < b
  · simp [hk, this.mpr hk]
  · have h' : ¬ unrotK b j k < b := fun h => hk (this.mp h)
    simp [hk, h']

/-! ## The rotation is an automorphism of the input -/

def chRot (b : Nat) (x : BV) (j : Nat) (ch : BLit → Nat) : BLit → Nat :=
  fun l => if l = (x,true) then rotK b j (ch l) else ch l

theorem rot_lift {n s : Nat} {B : List BLit} (_hB : B ∈ baseF n) {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < nvar (bOf s) l.2) (x : BV) (j : Nat) (hj : j < bOf s) :
    rename (rot (bOf s) (uOf s) (bOf_cases s) x j hj) (lift (bOf s) s (uOf s) B ch) =
      lift (bOf s) s (uOf s) B (chRot (bOf s) x j ch) := by
  have hb := bOf_cases s
  funext y
  rcases y with ⟨y,τ⟩
  cases y with
  | lpad l m => rfl
  | data v k =>
    show lift (bOf s) s (uOf s) B ch (unrotF (bOf s) (uOf s) x j (.data v k, τ)) = _
    by_cases e : v = x
    · subst e
      simp only [unrotF, ite_true, lift]
      apply propext
      constructor
      · rintro ⟨l,hl,h1,h2⟩
        refine ⟨l,hl,h1,?_⟩
        rcases l with ⟨lv,σ⟩
        simp only at h1; subst h1
        cases σ
        · simp only [chRot, Prod.mk.injEq]
          rwa [gad_neg_unrot hb] at h2
        · simp only [chRot, ite_true]
          have hc : ch (lv,true) < bOf s := by simpa [nvar] using vch _ hl
          rwa [gad_equiv hb hj hc] at h2
      · rintro ⟨l,hl,h1,h2⟩
        refine ⟨l,hl,h1,?_⟩
        rcases l with ⟨lv,σ⟩
        simp only at h1; subst h1
        cases σ
        · simp only [chRot, Prod.mk.injEq] at h2
          rwa [gad_neg_unrot hb]
        · simp only [chRot, ite_true] at h2
          have hc : ch (lv,true) < bOf s := by simpa [nvar] using vch _ hl
          rwa [gad_equiv hb hj hc]
    · simp only [unrotF, e, ite_false, lift]
      apply propext
      constructor
      · rintro ⟨l,hl,h1,h2⟩
        refine ⟨l,hl,h1,?_⟩
        have : l ≠ (x,true) := by rintro rfl; exact e h1.symm
        simp only [chRot, this, ite_false]; exact h2
      · rintro ⟨l,hl,h1,h2⟩
        refine ⟨l,hl,h1,?_⟩
        have : l ≠ (x,true) := by rintro rfl; exact e h1.symm
        simp only [chRot, this, ite_false] at h2; exact h2
  | vpad l i m =>
    show lift (bOf s) s (uOf s) B ch (unrotF (bOf s) (uOf s) x j (.vpad l i m, τ)) = _
    by_cases e : l = (x,true) ∧ m < uOf s
    · obtain ⟨rfl, hm⟩ := e
      simp only [unrotF, hm, and_self, ite_true, lift, chRot]
      apply propext
      constructor
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨hl, ?_, h2, h3⟩
        rw [h1, rot_unrot hb hj]
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨hl, ?_, h2, h3⟩
        rw [← h1, unrot_rot hb hj]
    · simp only [unrotF, e, ite_false, lift]
      apply propext
      constructor
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨hl, ?_, h2, h3⟩
        have : l ≠ (x,true) := fun h => e ⟨h, h2⟩
        simp [chRot, this, h1]
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨hl, ?_, h2, h3⟩
        have : l ≠ (x,true) := fun h => e ⟨h, h2⟩
        simpa [chRot, this] using h1

theorem rot_aut {n s : Nat} (x : BV) (j : Nat) (hj : j < bOf s) :
    ∀ D, FA n s D → FA n s (rename (rot (bOf s) (uOf s) (bOf_cases s) x j hj) D) := by
  have hb := bOf_cases s
  rintro D (⟨B,hB,ch,vch,rfl⟩ | ⟨y,py,rfl⟩)
  · refine .inl ⟨B,hB,chRot (bOf s) x j ch,?_,rot_lift hB vch x j hj⟩
    intro l hl
    by_cases e : l = (x,true)
    · subst e; simp only [chRot, ite_true, nvar]
      exact (rotK_lt hb).mpr (by simpa [nvar] using vch _ hl)
    · simp only [chRot, e, ite_false]; exact vch l hl
  · refine .inr ⟨rotF (bOf s) (uOf s) x j (y,false) |>.1, ?_, ?_⟩
    · cases y with
      | data => exact py.elim
      | lpad l m => exact py
      | vpad l i m =>
        by_cases e : l = (x,true) ∧ m < uOf s
        · obtain ⟨rfl,hm⟩ := e
          simp only [rotF, hm, and_self, ite_true]
          exact ⟨py.1, (rotK_lt hb).mpr py.2.1, py.2.2⟩
        · simp only [rotF, e, ite_false]; exact py
    · funext z
      show (unrotF (bOf s) (uOf s) x j z = (y,false)) = _
      simp only [unitC]
      apply propext
      constructor
      · intro h
        have := congrArg (rotF (bOf s) (uOf s) x j) h
        have fg := (rot (bOf s) (uOf s) hb x j hj).fg z
        simp only [rot] at fg
        rw [fg] at this
        rw [this]
        cases y <;> simp [rotF] <;> split <;> simp_all
      · intro h
        subst h
        have gf := (rot (bOf s) (uOf s) hb x j hj).gf (y,false)
        simp only [rot] at gf
        cases y with
        | data => exact py.elim
        | lpad l m => rfl
        | vpad l i m =>
          by_cases e : l = (x,true) ∧ m < uOf s
          · simp only [rotF, e] at gf ⊢
            simpa using gf
          · simp only [rotF, e, ite_false] at gf ⊢
            simpa using gf

end OneMore
