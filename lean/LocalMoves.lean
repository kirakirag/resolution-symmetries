import UpperSim

/-!
# Local positive moves for `A_{n,s}`, every `s ≥ 2`

`rotL b u hb x j hj` rotates the data bits of block `x` by `j` (mod `b`) and transposes the
variant-pad sets `0` and `j` of the positive literal `(x,true)` (matching pad positions).
It moves `b + 2u = s` variable names (`rotL_allow`).  For `b = 2` it coincides with the global
rotation `rot`; for `b = 3, u > 0` it is *not* an automorphism of the input, so it is used
with the local rule, with input supports tracked by the families `Gam n s P`:
`Gam n s P` consists of all pins and all lifts whose positive literals outside the block set
`P` carry the canonical variant `0`.  `rotL_img` : if `x ∉ P` the rotation maps `Gam n s P`
into `Gam n s Q` for every `Q ⊇ P ∪ {x}`.
-/

namespace OneMore
open StaticProjection

def swapV (j i : Nat) : Nat := if i = 0 then j else if i = j then 0 else i

theorem swapV_swapV {j i : Nat} (hj : j ≠ 0) : swapV j (swapV j i) = i := by
  unfold swapV; split <;> split <;> (try split) <;> (try split) <;> omega

def rotLF (b u : Nat) (x : BV) (j : Nat) : Lit → Lit
  | (.data v k, τ) => if v = x then (.data v (rotK b j k), τ) else (.data v k, τ)
  | (.vpad l i m, τ) => if l = (x,true) ∧ m < u then (.vpad l (swapV j i) m, τ)
      else (.vpad l i m, τ)
  | y => y

def unrotLF (b u : Nat) (x : BV) (j : Nat) : Lit → Lit
  | (.data v k, τ) => if v = x then (.data v (unrotK b j k), τ) else (.data v k, τ)
  | (.vpad l i m, τ) => if l = (x,true) ∧ m < u then (.vpad l (swapV j i) m, τ)
      else (.vpad l i m, τ)
  | y => y

def rotL (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b) (hj0 : j ≠ 0) :
    Perm baseCut where
  f := rotLF b u x j
  g := unrotLF b u x j
  gf := by
    rintro ⟨y,τ⟩
    cases y with
    | data v k =>
      by_cases e : v = x
      · subst e; simp [rotLF, unrotLF, unrot_rot hb hj]
      · simp [rotLF, unrotLF, e]
    | lpad l m => rfl
    | vpad l i m =>
      by_cases e : l = (x,true) ∧ m < u
      · simp [rotLF, unrotLF, e, swapV_swapV hj0]
      · simp [rotLF, unrotLF, e]
  fg := by
    rintro ⟨y,τ⟩
    cases y with
    | data v k =>
      by_cases e : v = x
      · subst e; simp [rotLF, unrotLF, rot_unrot hb hj]
      · simp [rotLF, unrotLF, e]
    | lpad l m => rfl
    | vpad l i m =>
      by_cases e : l = (x,true) ∧ m < u
      · simp [rotLF, unrotLF, e, swapV_swapV hj0]
      · simp [rotLF, unrotLF, e]
  sign := by
    rintro ⟨y,τ⟩
    cases y with
    | data v k => by_cases e : v = x <;> simp [unrotLF, baseCut, negL, e]
    | lpad l m => rfl
    | vpad l i m => by_cases e : l = (x,true) ∧ m < u <;> simp [unrotLF, baseCut, negL, e]

theorem rotL_f (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b) (hj0 : j ≠ 0) :
    (rotL b u hb x j hj hj0).f = rotLF b u x j := rfl

theorem rotL_positive (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b)
    (hj0 : j ≠ 0) : ∀ y, ((rotL b u hb x j hj hj0).f y).2 = y.2 := by
  rintro ⟨y,τ⟩
  cases y with
  | data v k => show (rotLF b u x j _).2 = _; by_cases e : v = x <;> simp [rotLF, e]
  | lpad l m => rfl
  | vpad l i m =>
    show (rotLF b u x j _).2 = _; by_cases e : l = (x,true) ∧ m < u <;> simp [rotLF, e]

theorem rotL_support (b u : Nat) (hb : b = 2 ∨ b = 3) (x : BV) (j : Nat) (hj : j < b)
    (hj0 : j ≠ 0) : SupportAtMost Prod.fst (b + 2 * u) (rotL b u hb x j hj hj0) := by
  refine ⟨(List.range b).map (fun k => Var.data x k) ++
    ((List.range u).map (fun m => Var.vpad (x,true) 0 m) ++
     (List.range u).map (fun m => Var.vpad (x,true) j m)), ?_, ?_⟩
  · simp; omega
  · rintro ⟨y,τ⟩ hne
    cases y with
    | data v k =>
      by_cases e : v = x
      · subst e
        by_cases hk : k < b
        · simp [hk]
        · exfalso; apply hne; rw [rotL_f]; simp [rotLF, rotK, hk]
      · exfalso; apply hne; rw [rotL_f]; simp [rotLF, e]
    | lpad l m => exact absurd rfl hne
    | vpad l i m =>
      by_cases e : l = (x,true) ∧ m < u
      · obtain ⟨rfl, hm⟩ := e
        by_cases hi : i = 0 ∨ i = j
        · rcases hi with rfl | rfl <;> simp [hm]
        · exfalso; apply hne; rw [rotL_f]
          simp only [rotLF, hm, and_self, ite_true, swapV]
          have h1 : i ≠ 0 := fun h => hi (.inl h)
          have h2 : i ≠ j := fun h => hi (.inr h)
          simp [h1, h2]
      · exfalso; apply hne; rw [rotL_f]; simp [rotLF, e]

theorem rotL_allow {s : Nat} (hs : 2 ≤ s) (x : BV) (j : Nat) (hj : j < bOf s) (hj0 : j ≠ 0) :
    allowUp s (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) := by
  refine ⟨rotL_positive _ _ _ _ _ _ _, ?_⟩
  obtain ⟨m, hm, cov⟩ := rotL_support (bOf s) (uOf s) (bOf_cases s) x j hj hj0
  exact ⟨m, by have := s_eq hs; omega, cov⟩

/-! ## Supports -/

/-- Inputs canonical (variant `0`) on positive literals whose block is outside `P`. -/
def Gam (n s : Nat) (P : BV → Prop) : Family Lit := fun C =>
  (∃ B ∈ baseF n, ∃ ch : BLit → Nat, (∀ l ∈ B, ch l < nvar (bOf s) l.2) ∧
      (∀ l ∈ B, l.2 = true → ¬ P l.1 → ch l = 0) ∧ C = lift (bOf s) s (uOf s) B ch) ∨
  (∃ y, padOK n (bOf s) s (uOf s) y ∧ C = unitC y)

theorem Gam_FA {n s : Nat} {P : BV → Prop} : Sub (Gam n s P) (FA n s) := by
  rintro C (⟨B,hB,ch,v,_,rfl⟩ | h)
  · exact .inl ⟨B,hB,ch,v,rfl⟩
  · exact .inr h

theorem Gam_mono {n s : Nat} {P Q : BV → Prop} (h : ∀ v, P v → Q v) :
    Sub (Gam n s P) (Gam n s Q) := by
  rintro C (⟨B,hB,ch,v,c,rfl⟩ | h)
  · exact .inl ⟨B,hB,ch,v,fun l hl e nq => c l hl e (fun hp => nq (h _ hp)),rfl⟩
  · exact .inr h

def upd (ch : BLit → Nat) (l0 : BLit) (c : Nat) : BLit → Nat :=
  fun l => if l = l0 then c else ch l

theorem rename_unit {s : Perm baseCut} (pos : ∀ y, (s.f y).2 = y.2) (y : Var) :
    rename s (unitC y) = unitC (s.f (y,false)).1 := by
  funext z
  simp only [rename, unitC, eq_iff_iff]
  have e : s.f (y,false) = ((s.f (y,false)).1, false) := by
    have := pos (y,false); rcases h : s.f (y,false) with ⟨a,c⟩; rw [h] at this; simp_all
  constructor
  · intro h; rw [← e, ← h, s.fg]
  · intro h; rw [h, ← e, s.gf]

theorem rotL_lift {s : Nat} {B : List BLit} {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < nvar (bOf s) l.2) (x : BV) (j : Nat) (hj : j < bOf s) (hj0 : j ≠ 0)
    (c0 : (x,true) ∈ B → ch (x,true) = 0) :
    rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) (lift (bOf s) s (uOf s) B ch) =
      lift (bOf s) s (uOf s) B (upd ch (x,true) j) := by
  have hb := bOf_cases s
  funext y
  rcases y with ⟨y,τ⟩
  cases y with
  | lpad l m => rfl
  | data v k =>
    show lift (bOf s) s (uOf s) B ch (unrotLF (bOf s) (uOf s) x j (.data v k, τ)) = _
    by_cases e : v = x
    · subst e
      simp only [unrotLF, ite_true, lift]
      apply propext
      constructor
      · rintro ⟨l,hl,h1,h2⟩
        refine ⟨l,hl,h1,?_⟩
        rcases l with ⟨lv,σ⟩
        simp only at h1; subst h1
        cases σ
        · simp only [upd, Prod.mk.injEq]
          rwa [gad_neg_unrot hb] at h2
        · simp only [upd, ite_true]
          have hc : ch (lv,true) < bOf s := by simpa [nvar] using vch _ hl
          rw [gad_equiv hb hj hc, c0 hl] at h2
          have : rotK (bOf s) j 0 = j := by
            simp only [rotK, show 0 < bOf s by omega, ite_true, Nat.zero_add]
            exact Nat.mod_eq_of_lt hj
          rwa [this] at h2
      · rintro ⟨l,hl,h1,h2⟩
        refine ⟨l,hl,h1,?_⟩
        rcases l with ⟨lv,σ⟩
        simp only at h1; subst h1
        cases σ
        · simp only [upd, Prod.mk.injEq] at h2
          rwa [gad_neg_unrot hb]
        · simp only [upd, ite_true] at h2
          have hc : ch (lv,true) < bOf s := by simpa [nvar] using vch _ hl
          rw [gad_equiv hb hj hc, c0 hl]
          have : rotK (bOf s) j 0 = j := by
            simp only [rotK, show 0 < bOf s by omega, ite_true, Nat.zero_add]
            exact Nat.mod_eq_of_lt hj
          rwa [this]
    · simp only [unrotLF, e, ite_false, lift]
      apply propext
      constructor
      · rintro ⟨l,hl,h1,h2⟩
        refine ⟨l,hl,h1,?_⟩
        have : l ≠ (x,true) := by rintro rfl; exact e h1.symm
        simp only [upd, this, ite_false]; exact h2
      · rintro ⟨l,hl,h1,h2⟩
        refine ⟨l,hl,h1,?_⟩
        have : l ≠ (x,true) := by rintro rfl; exact e h1.symm
        simp only [upd, this, ite_false] at h2; exact h2
  | vpad l i m =>
    show lift (bOf s) s (uOf s) B ch (unrotLF (bOf s) (uOf s) x j (.vpad l i m, τ)) = _
    by_cases e : l = (x,true) ∧ m < uOf s
    · obtain ⟨rfl, hm⟩ := e
      simp only [unrotLF, hm, and_self, ite_true, lift, upd]
      apply propext
      constructor
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨hl, ?_, h2, h3⟩
        rw [c0 hl] at h1
        unfold swapV at h1
        split at h1
        · omega
        · split at h1 <;> omega
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨hl, ?_, h2, h3⟩
        rw [c0 hl, ← h1]; simp [swapV]; omega
    · simp only [unrotLF, e, ite_false, lift]
      apply propext
      constructor
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨hl, ?_, h2, h3⟩
        have : l ≠ (x,true) := fun h => e ⟨h, h2⟩
        simp [upd, this, h1]
      · rintro ⟨hl, h1, h2, h3⟩
        refine ⟨hl, ?_, h2, h3⟩
        have : l ≠ (x,true) := fun h => e ⟨h, h2⟩
        simpa [upd, this] using h1

/-- The local rotation maps the support `Gam P` (with `x ∉ P`) into inputs `Gam Q`. -/
theorem rotL_img {n s : Nat} {P Q : BV → Prop} (x : BV) (j : Nat) (hj : j < bOf s)
    (hj0 : j ≠ 0) (hx : ¬ P x) (hPQ : ∀ v, P v → Q v) (hQ : Q x) :
    ∀ D, Gam n s P D → Gam n s Q (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D) := by
  have hb := bOf_cases s
  rintro D (⟨B,hB,ch,vch,can,rfl⟩ | ⟨y,py,rfl⟩)
  · refine .inl ⟨B,hB,upd ch (x,true) j,?_,?_,rotL_lift vch x j hj hj0
      (fun h => can _ h rfl hx)⟩
    · intro l hl
      by_cases e : l = (x,true)
      · subst e; simp only [upd, ite_true, nvar]; exact hj
      · simp only [upd, e, ite_false]; exact vch l hl
    · intro l hl pos nq
      by_cases e : l = (x,true)
      · subst e; exact absurd hQ nq
      · simp only [upd, e, ite_false]; exact can l hl pos (fun h => nq (hPQ _ h))
  · refine .inr ⟨_, ?_, rename_unit (rotL_positive _ _ _ _ _ _ _) y⟩
    show padOK n (bOf s) s (uOf s) (rotLF (bOf s) (uOf s) x j (y,false)).1
    cases y with
    | data => exact py.elim
    | lpad l m => exact py
    | vpad l i m =>
      by_cases e : l = (x,true) ∧ m < uOf s
      · obtain ⟨rfl,hm⟩ := e
        simp only [rotLF, hm, and_self, ite_true]
        refine ⟨py.1, ?_, py.2.2⟩
        have := py.2.1; simp only [nvar, ite_true] at this ⊢
        unfold swapV; split <;> (try split) <;> omega
      · simp only [rotLF, e, ite_false]; exact py

theorem LL_renameL {b u : Nat} (hb : b = 2 ∨ b = 3) {ch : BLit → Nat} {E : BLit → Prop} {x : BV}
    {G : Nat → Bool → Bool} (hE : Avoid E x) (j : Nat) (hj : j < b) (hj0 : j ≠ 0) :
    rename (rotL b u hb x j hj hj0) (LL b ch E x G) =
      LL b ch E x (fun k τ => G (unrotK b j k) τ) := by
  funext y
  rcases y with ⟨y,τ⟩
  cases y with
  | data v k =>
    show LL b ch E x G (unrotLF b u x j (.data v k, τ)) = _
    by_cases e : v = x
    · subst e
      simp only [unrotLF, ite_true, LL]
      apply propext
      constructor
      · rintro (⟨l,h1,h2,_⟩ | ⟨_,h2,h3⟩)
        · exact absurd h2 (hE l h1)
        · exact .inr ⟨by simp, (unrotK_lt hb).mp h2, h3⟩
      · rintro (⟨l,h1,h2,_⟩ | ⟨_,h2,h3⟩)
        · exact absurd h2 (hE l h1)
        · exact .inr ⟨by simp, (unrotK_lt hb).mpr h2, h3⟩
    · simp only [unrotLF, e, ite_false, LL]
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
    show LL b ch E x G (unrotLF b u x j (.vpad l i m, τ)) = _
    simp only [unrotLF]; split <;> rfl

end OneMore
