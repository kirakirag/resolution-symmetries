import Hierarchies

/-!
Sensitivity to a different accounting convention for local copies.

This file proves a polynomial upper bound for the SAME formulas A_{n,s}
under a DIFFERENT local rule. The permutation still has to be injective
on the entire set of source premises, but names outside those premises
and the copied conclusion are free. The local action is also realized by
a total, complement-preserving map with small full support, which may
identify names outside the source. It is not a cheap full permutation.

The proof follows the released upper-bound construction. The new work
is the accounting rule, the stronger premise invariant Thin, its proofs
for all inputs, copies and cuts, and the final quantitative comparison.
The mechanical parts of the simulation and the ordering descent are
adapted from the released UpperSim, UpperLocal, UpperRep and BaseSim.
-/

namespace Boundary
open OneMore StaticProjection

abbrev Action := Perm baseCut

def Relevant (i : Entry Lit) (l : Lit) :=
  i.out l ∨ ∃ D, i.src D ∧ D l

/-- Only names used by this local action are charged. -/
def LocalCost (k : Nat) (i : Entry Lit) (σ : Action) :=
  ∃ vs : List Var, vs.length ≤ k ∧ ∀ l, Relevant i l → σ.f l ≠ l → l.1 ∈ vs

def Acts (f : Lit → Lit) (D : Clause Lit) : Clause Lit :=
  fun l => ∃ a, D a ∧ f a = l

def SmallMap (k : Nat) (f : Lit → Lit) :=
  (∀ l, f (baseCut.neg l) = baseCut.neg (f l)) ∧ (∀ l, (f l).2 = l.2) ∧
  ∃ vs : List Var, vs.length ≤ k ∧ ∀ l, f l ≠ l → l.1 ∈ vs

/-- An explicit map for the reading that drops injectivity outside the
source. The map agrees with a full permutation on all relevant literals. -/
theorem realize {i : Entry Lit} {σ : Action} {k : Nat}
    (pos : ∀ l, (σ.f l).2 = l.2) (c : LocalCost k i σ) :
    ∃ f, SmallMap k f ∧ (∀ l, Relevant i l → f l = σ.f l) ∧
      Acts f i.out = rename σ i.out ∧ ∀ D, i.src D → Acts f D = rename σ D := by
  obtain ⟨vs,b,h⟩ := c
  let f : Lit → Lit := fun l => if l.1 ∈ vs then σ.f l else l
  have neg (l : Lit) : σ.f (baseCut.neg l) = baseCut.neg (σ.f l) := by
    have e := σ.sign (σ.f l)
    rw [σ.gf] at e
    exact (congrArg σ.f e.symm).trans (σ.fg _)
  have agree (l : Lit) (a : Relevant i l) : f l = σ.f l := by
    unfold f
    split
    · rfl
    · rename_i ne
      exact Eq.symm (Classical.byContradiction (fun d => ne (h l a d)))
  have eq (D : Clause Lit) (used : ∀ l, D l → Relevant i l) : Acts f D = rename σ D := by
    funext l
    apply propext
    constructor
    · rintro ⟨a,ma,rfl⟩
      rw [agree a (used a ma)]
      simpa only [rename,σ.gf]
    · intro m
      exact ⟨σ.g l,m,(agree _ (used _ m)).trans (σ.fg _)⟩
  refine ⟨f,⟨?_,?_,vs,b,?_⟩,agree,eq _ (fun _ x => .inl x),
    fun D hD => eq D (fun _ x => .inr ⟨D,hD,x⟩)⟩
  · intro l
    have a : (baseCut.neg l).1 = l.1 := rfl
    by_cases v : l.1 ∈ vs <;> simp only [f,a,v,ite_true,ite_false,neg]
  · intro l
    unfold f
    split
    · exact pos l
    · rfl
  · intro l ne
    by_cases v : l.1 ∈ vs
    · exact v
    · exact (ne (by simp [f,v])).elim

/-- The extra small map certificate is checked at every use. The original
and image dependencies must both be retained. -/
inductive LocalStep (F : Family Lit) (k : Nat) (prev : List (Entry Lit)) : Entry Lit → Prop
  | input (A : Clause Lit) (Γ : Family Lit) : Γ A → Sub Γ F → LocalStep F k prev ⟨Γ,A⟩
  | cut (i j : Entry Lit) (p : Lit) (Γ : Family Lit) : i ∈ prev → j ∈ prev →
      Pivot baseCut i.out j.out p → Sub i.src Γ → Sub j.src Γ → Sub Γ F →
      LocalStep F k prev ⟨Γ,resolve baseCut i.out j.out p⟩
  | copy (i : Entry Lit) (σ : Action) (Γ : Family Lit) : i ∈ prev →
      (∀ l, (σ.f l).2 = l.2) → LocalCost k i σ →
      (∃ f, SmallMap k f ∧ (∀ l, Relevant i l → f l = σ.f l) ∧
        Acts f i.out = rename σ i.out ∧ ∀ D, i.src D → Acts f D = rename σ D) →
      Sub (image σ i.src) Γ → Sub Γ F → Sub i.src Γ →
      LocalStep F k prev ⟨Γ,rename σ i.out⟩

inductive LocalProof (F : Family Lit) (k : Nat) : List (Entry Lit) → Prop
  | nil : LocalProof F k []
  | push {prev e} : LocalProof F k prev → LocalStep F k prev e → LocalProof F k (e :: prev)

abbrev Run (n s : Nat) := LocalProof (FA n s) (2 + uOf s)

/-- If a block has not appeared as a pivot, its third data name can
occur in a supporting input only if the negative base literal is still
in the current line. Noncanonical positive pads cannot occur even as
unit premises. Extra input clauses are allowed within these limits. -/
def Thin (n s : Nat) (P : BV → Prop) (E : BLit → Prop) : Family Lit :=
  fun D => Gam n s P D ∧ ∀ v, ¬P v →
    (∀ t, D (.data v 2,t) → E (v,false)) ∧
    ∀ j m t, j ≠ 0 → ¬ D (.vpad (v,true) j m,t)

theorem thinInput {n s : Nat} {P : BV → Prop} {E : BLit → Prop} :
    Sub (Thin n s P E) (FA n s) := fun D a => Gam_FA D a.1

theorem grow {n s : Nat} {P Q : BV → Prop} {E R : BLit → Prop}
    (pq : ∀ v, P v → Q v) (sub : ∀ v, ¬Q v → E (v,false) → R (v,false)) :
    Sub (Thin n s P E) (Thin n s Q R) := by
  intro D h
  refine ⟨Gam_mono pq D h.1,fun v q => ?_⟩
  have t := h.2 v (fun a => q (pq v a))
  exact ⟨fun b x => sub v q (t.1 b x),t.2⟩

theorem positiveGrow {n s : Nat} {P Q : BV → Prop} {A B : BLit → Prop} {x : BV}
    (pq : ∀ v, P v → Q v) (_qx : Q x) :
    Sub (Thin n s P (Ins A (x,true))) (Thin n s Q (Un A B)) := by
  apply grow pq
  rintro v q (h|e)
  · exact .inl h
  · cases e

theorem negativeGrow {n s : Nat} {P Q : BV → Prop} {A B : BLit → Prop} {x : BV}
    (pq : ∀ v, P v → Q v) (qx : Q x) :
    Sub (Thin n s P (Ins B (x,false))) (Thin n s Q (Un A B)) := by
  apply grow pq
  rintro v q (h|e)
  · exact .inr h
  · cases e
    exact (q qx).elim

theorem rotateThin {n s : Nat} {P Q : BV → Prop} {A B : BLit → Prop} (x : BV)
    (j : Nat) (hj : j < bOf s) (nz : j ≠ 0)
    (np : ¬P x) (pq : ∀ v, P v → Q v) (qx : Q x) :
    ∀ D, Thin n s P (Ins A (x,true)) D →
      Thin n s Q (Un A B) (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj nz) D) := by
  intro D h
  refine ⟨rotL_img x j hj nz np pq qx D h.1,fun v q => ?_⟩
  have ne : v ≠ x := fun a => q (a.symm ▸ qx)
  have k := (positiveGrow (A := A) (B := B) pq qx D h).2 v q
  constructor
  · intro t h'
    change D (unrotLF (bOf s) (uOf s) x j (.data v 2,t)) at h'
    exact k.1 t (by simpa only [unrotLF,ne,ite_false] using h')
  · intro i m t nz' h'
    change D (unrotLF (bOf s) (uOf s) x j (.vpad (v,true) i m,t)) at h'
    exact k.2 i m t nz' (by simpa [unrotLF,ne] using h')


theorem price {n s : Nat} {P : BV → Prop} {A : BLit → Prop} {x : BV} {ch : BLit → Nat}
    (np : ¬P x) (no : Avoid A x) (j : Nat) (hj : j < bOf s) (nz : j ≠ 0) :
    LocalCost (2 + uOf s)
      (EG (Thin n s P (Ins A (x,true))) (LL (bOf s) ch A x (Dg (bOf s) 0)))
      (rotL (bOf s) (uOf s) (bOf_cases s) x j hj nz) := by
  let vs := (List.range (uOf s)).map (Var.vpad (x,true) 0)
  refine ⟨.data x 0 :: .data x 1 :: vs,by simp [vs]; omega,?_⟩
  rintro ⟨v,t⟩ rel ne
  rw [rotL_f] at ne
  cases v with
  | lpad l m => exact (ne rfl).elim
  | data y k =>
    by_cases same : y = x
    · subst y
      have small : k < bOf s := by
        apply Classical.byContradiction
        intro big
        apply ne
        simp [rotLF,rotK,big]
      have not2 : k ≠ 2 := by
        intro e
        subst k
        rcases rel with c|⟨D,sup,h⟩
        · change LL _ ch A x (Dg (bOf s) 0) (.data x 2,t) at c
          rcases c with ⟨l,a,q,_⟩|⟨_,_,u⟩
          · exact no l a q
          · rcases bOf_cases s with b|b <;> rw [b] at u <;> simp [Dg,gadB] at u
        · rcases (sup.2 x np).1 t h with a|e
          · exact no _ a rfl
          · cases e
      have := bOf_cases s
      rcases show k = 0 ∨ k = 1 by omega with rfl|rfl <;> simp
    · exact (ne (by simp [rotLF,same])).elim
  | vpad l i m =>
    by_cases here : l = (x,true) ∧ m < uOf s
    · obtain ⟨rfl,lt⟩ := here
      have zero : i = 0 := by
        apply Classical.byContradiction
        intro ni
        rcases rel with h|⟨D,sup,h⟩
        · exact h
        · exact (sup.2 x np).2 i m t ni h
      subst i
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,List.mem_range.mpr lt,rfl⟩))
    · exact (ne (by simp only [rotLF,here,ite_false])).elim

theorem firstThin {n s : Nat} {B : List BLit} (hB : B ∈ baseF n) {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < nvar (bOf s) l.2) (can : ∀ l ∈ B, l.2 = true → ch l = 0) :
    Thin n s (fun _ => False) (· ∈ B) (lift (bOf s) s (uOf s) B ch) := by
  refine ⟨.inl ⟨B,hB,ch,vch,fun l h p _ => can l h p,rfl⟩,fun v _ => ⟨?_,?_⟩⟩
  · intro t h
    obtain ⟨⟨w,pol⟩,m,a,yes⟩ := h
    change w = v at a
    subst w
    cases pol
    · exact m
    · rw [can _ m rfl] at yes
      rcases bOf_cases s with b|b <;> rw [b] at yes <;> simp [gadB] at yes
  · rintro j m t nz ⟨mem,e,_⟩
    exact nz (e.symm.trans (can _ mem rfl))

theorem firstUnit {n s : Nat} {B : List BLit} {ch : BLit → Nat}
    (can : ∀ l ∈ B, l.2 = true → ch l = 0) (v : Var)
    (ok : padOK n (bOf s) s (uOf s) v) (used : padsOf s (uOf s) B ch v) :
    Thin n s (fun _ => False) (· ∈ B) (unitC v) := by
  refine ⟨.inr ⟨v,ok,rfl⟩,fun w _ => ⟨?_,?_⟩⟩
  · intro t h
    have e : Var.data w 2 = v := congrArg Prod.fst h
    subst v
    exact False.elim ok
  · intro j m t nz h
    have e : Var.vpad (w,true) j m = v := congrArg Prod.fst h
    subst v
    exact nz (used.2.1.symm.trans (can _ used.1 rfl))


/-! Local simulation under the alternative rule. -/

def Extension (n s : Nat) (p q : List (Entry Lit)) (k : Nat) : Prop :=
  Run n s q ∧ (∀ e ∈ p, e ∈ q) ∧ q.length ≤ p.length + k

theorem Extension.trans {n s : Nat} {p q r : List (Entry Lit)} {k l : Nat}
    (h1 : Extension n s p q k) (h2 : Extension n s q r l) : Extension n s p r (k + l) :=
  ⟨h2.1, fun e he => h2.2.1 e (h1.2.1 e he), by have := h1.2.2; have := h2.2.2; omega⟩

theorem Extension.push {n s : Nat} {p : List (Entry Lit)} {e : Entry Lit} (h : Run n s (e :: p)) :
    Extension n s p (e :: p) 1 :=
  ⟨h, fun _ x => List.mem_cons_of_mem _ x, by simp⟩


theorem localVg_input {n s : Nat} {p : List (Entry Lit)} {Γ : Family Lit} {C : Clause Lit}
    (hp : Run n s p) (hF : Sub Γ (FA n s)) (h : Γ C) : Run n s (EG Γ C :: p) :=
  .push hp (.input C _ h hF)

theorem localVg_cut {n s : Nat} {p : List (Entry Lit)} {Γ1 Γ2 Γ : Family Lit} {C1 C2 : Clause Lit}
    {q : Lit} (hp : Run n s p) (h1 : EG Γ1 C1 ∈ p) (h2 : EG Γ2 C2 ∈ p)
    (pv : Pivot baseCut C1 C2 q) (s1 : Sub Γ1 Γ) (s2 : Sub Γ2 Γ) (hF : Sub Γ (FA n s)) :
    Run n s (EG Γ (resolve baseCut C1 C2 q) :: p) :=
  .push hp (.cut _ _ q _ h1 h2 pv s1 s2 hF)

theorem localVg_copy {n s : Nat} {p : List (Entry Lit)} {Γ Γ' : Family Lit} {C : Clause Lit}
    {σ : Perm baseCut} (hp : Run n s p) (h : EG Γ C ∈ p) (al : allowUp s σ)
    (cost : LocalCost (2 + uOf s) (EG Γ C) σ)
    (old : Sub Γ Γ') (img : ∀ D, Γ D → Γ' (rename σ D)) (hF : Sub Γ' (FA n s)) :
    Run n s (EG Γ' (rename σ C) :: p) :=
  .push hp (.copy _ σ _ h al.1 cost (realize al.1 cost)
    (by rintro _ ⟨A,hA,rfl⟩; exact img A hA) hF old)

theorem localStepG_cut {n s : Nat} {ch : BLit → Nat} {p : List (Entry Lit)} (hp : Run n s p)
    {Γ1 Γ2 Γ : Family Lit} (s1 : Sub Γ1 Γ) (s2 : Sub Γ2 Γ) (hF : Sub Γ (FA n s))
    {E1 E2 Er : BLit → Prop} {x : BV} {G1 G2 Gr : Nat → Bool → Bool}
    (m1 : EG Γ1 (LL (bOf s) ch E1 x G1) ∈ p) (m2 : EG Γ2 (LL (bOf s) ch E2 x G2) ∈ p)
    (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2)) (hEr : ∀ l, Un E1 E2 l ↔ Er l)
    {k0 : Nat} {τ0 : Bool} (hk0 : k0 < bOf s) (g1 : G1 k0 τ0 = true) (g2 : G2 k0 (!τ0) = true)
    (gu : ∀ k, k < bOf s → ∀ τ, G1 k τ = true → G2 k (!τ) = true → k = k0 ∧ τ = τ0)
    (gr : ∀ k, k < bOf s → ∀ τ, comb G1 G2 k0 τ0 k τ = Gr k τ) :
    Run n s (EG Γ (LL (bOf s) ch Er x Gr) :: p) := by
  have h := localVg_cut hp m1 m2 (LL_pivot (bOf_cases s) a1 a2 uq hk0 g1 g2 gu) s1 s2 hF
  rw [LL_resolve a1 a2, LL_congr hEr gr] at h
  exact h

theorem localStepG_copy {n s : Nat} (hs : 2 ≤ s) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : Run n s p) {ΓA Γ : Family Lit} {E : BLit → Prop} {x : BV}
    {G G' : Nat → Bool → Bool}
    (m : EG ΓA (LL (bOf s) ch E x G) ∈ p) (a : Avoid E x) (j : Nat) (hj : j < bOf s)
    (hj0 : j ≠ 0)
    (old : Sub ΓA Γ)
    (fee : LocalCost (2 + uOf s) (EG ΓA (LL (bOf s) ch E x G))
      (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0))
    (img : ∀ D, ΓA D → Γ (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D))
    (hF : Sub Γ (FA n s))
    (hg : ∀ k, k < bOf s → ∀ τ, G (unrotK (bOf s) j k) τ = G' k τ) :
    Run n s (EG Γ (LL (bOf s) ch E x G') :: p) := by
  have h := localVg_copy hp m (rotL_allow hs x j hj hj0) fee old img hF
  rw [LL_renameL (bOf_cases s) a j hj hj0, LL_congr (fun _ => Iff.rfl) hg] at h
  exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Two-bit script: one local rotation, three resolutions. -/
theorem localOne_rep2G {n s : Nat} (hs : 2 ≤ s) (hb : bOf s = 2) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : Run n s p) {ΓA ΓB ΓM Γ : Family Lit}
    {A B : BLit → Prop} {x : BV}
    (sA : Sub ΓA Γ) (sB : Sub ΓB Γ) (sM : Sub ΓM Γ) (hF : Sub Γ (FA n s))
    (billed : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0),
      LocalCost (2 + uOf s) (EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)))
        (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0))
    (img : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0), ∀ D, ΓA D →
      Γ (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D))
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)) ∈ p)
    (mP : EG ΓB (LL (bOf s) ch B x (Np (bOf s))) ∈ p)
    (mM : EG ΓM (LL (bOf s) ch B x (Nm (bOf s))) ∈ p) :
    ∃ q, Extension n s p q 4 ∧ EG Γ (LL (bOf s) ch (Un A B) x emptyG) ∈ q := by
  have uqBA : Uniq (Un B A) := fun l1 l2 h1 h2 e =>
    uq l1 l2 (h1.elim .inr .inl) (h2.elim .inr .inl) e
  have aU : Avoid (Un B A) x := fun l h => h.elim (aB l) (aA l)
  have rf : Sub Γ Γ := fun _ x => x
  have s1 := localStepG_copy hs hp mA aA 1 (by omega) (by omega) sA (billed 1 _ _) (img 1 _ _) hF (G' := Dg (bOf s) 1)
    (by (try rw [hb]); decide)
  have s2 := localStepG_cut (Gr := fun k τ => k == 0 && τ) (Er := Un B A) s1 sB sA hF
    (List.mem_cons_of_mem _ mP) (List.mem_cons_of_mem _ mA) aB aA uqBA (fun _ => Iff.rfl)
    (k0 := 1) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s3 := localStepG_cut (Gr := fun k τ => k == 0 && !τ) (Er := Un B A) s2 sM rf hF
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mM))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    aB aA uqBA (fun _ => Iff.rfl)
    (k0 := 1) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s4 := localStepG_cut (Gr := emptyG) (Er := Un A B) s3 rf rf hF
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    aU aU (fun l1 l2 h1 h2 e => uqBA l1 l2 (h1.elim id id) (h2.elim id id) e)
    (fun l => ⟨fun h => h.elim (fun h => h.elim .inr .inl) (fun h => h.elim .inr .inl),
      fun h => .inl (h.elim .inr .inl)⟩)
    (k0 := 0) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  exact ⟨_, ((Extension.push s1).trans (Extension.push s2)).trans ((Extension.push s3).trans (Extension.push s4)),
    List.mem_cons_self⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Three-bit script: two local rotations, five resolutions. -/
theorem localOne_rep3G {n s : Nat} (hs : 2 ≤ s) (hb : bOf s = 3) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : Run n s p) {ΓA ΓB ΓM Γ : Family Lit}
    {A B : BLit → Prop} {x : BV}
    (sA : Sub ΓA Γ) (sB : Sub ΓB Γ) (sM : Sub ΓM Γ) (hF : Sub Γ (FA n s))
    (billed : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0),
      LocalCost (2 + uOf s) (EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)))
        (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0))
    (img : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0), ∀ D, ΓA D →
      Γ (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D))
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)) ∈ p)
    (mP : EG ΓB (LL (bOf s) ch B x (Np (bOf s))) ∈ p)
    (mM : EG ΓM (LL (bOf s) ch B x (Nm (bOf s))) ∈ p) :
    ∃ q, Extension n s p q 7 ∧ EG Γ (LL (bOf s) ch (Un A B) x emptyG) ∈ q := by
  have uqBA : Uniq (Un B A) := fun l1 l2 h1 h2 e =>
    uq l1 l2 (h1.elim .inr .inl) (h2.elim .inr .inl) e
  have aU : Avoid (Un B A) x := fun l h => h.elim (aB l) (aA l)
  have uqU : Uniq (Un (Un B A) A) := fun l1 l2 h1 h2 e =>
    uqBA l1 l2 (h1.elim id .inr) (h2.elim id .inr) e
  have eU : ∀ l, Un (Un B A) A l ↔ Un B A l :=
    fun l => ⟨fun h => h.elim id .inr, fun h => .inl h⟩
  have rf : Sub Γ Γ := fun _ x => x
  have s1 := localStepG_copy hs hp mA aA 1 (by omega) (by omega) sA (billed 1 _ _) (img 1 _ _) hF (G' := Dg (bOf s) 1)
    (by (try rw [hb]); decide)
  have s2 := localStepG_copy hs s1 (List.mem_cons_of_mem _ mA) aA 2 (by omega) (by omega)
    sA (billed 2 _ _) (img 2 _ _) hF (G' := Dg (bOf s) 2) (by (try rw [hb]); decide)
  have s3 := localStepG_cut (Gr := fun k τ => (k == 0 || k == 1) && τ) (Er := Un B A) s2 sB rf hF
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mP)) (List.mem_cons_of_mem _ List.mem_cons_self)
    aB aA uqBA (fun _ => Iff.rfl) (k0 := 2) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s4 := localStepG_cut (Gr := fun k τ => k == 0 && τ) (Er := Un B A) s3 rf sA hF
    List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mA)))
    aU aA uqU eU (k0 := 1) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s5 := localStepG_cut (Gr := fun k τ => (k == 0 || k == 2) && !τ) (Er := Un B A) s4 sM rf hF
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ mM))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    aB aA uqBA (fun _ => Iff.rfl) (k0 := 1) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s6 := localStepG_cut (Gr := fun k τ => k == 0 && !τ) (Er := Un B A) s5 rf rf hF
    List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
    aU aA uqU eU (k0 := 2) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s7 := localStepG_cut (Gr := emptyG) (Er := Un A B) s6 rf rf hF
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
    aU aU (fun l1 l2 h1 h2 e => uqBA l1 l2 (h1.elim id id) (h2.elim id id) e)
    (fun l => ⟨fun h => h.elim (fun h => h.elim .inr .inl) (fun h => h.elim .inr .inl),
      fun h => .inl (h.elim .inr .inl)⟩)
    (k0 := 0) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  exact ⟨_, (((Extension.push s1).trans (Extension.push s2)).trans ((Extension.push s3).trans (Extension.push s4))).trans
    (((Extension.push s5).trans (Extension.push s6)).trans (Extension.push s7)), List.mem_cons_self⟩

/-- Uniform form, every `s ≥ 2`: at most 7 new lines. -/
theorem localOne_repG {n s : Nat} (hs : 2 ≤ s) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : Run n s p) {ΓA ΓB ΓM Γ : Family Lit}
    {A B : BLit → Prop} {x : BV}
    (sA : Sub ΓA Γ) (sB : Sub ΓB Γ) (sM : Sub ΓM Γ) (hF : Sub Γ (FA n s))
    (billed : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0),
      LocalCost (2 + uOf s) (EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)))
        (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0))
    (img : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0), ∀ D, ΓA D →
      Γ (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D))
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)) ∈ p)
    (mP : EG ΓB (LL (bOf s) ch B x (Np (bOf s))) ∈ p)
    (mM : EG ΓM (LL (bOf s) ch B x (Nm (bOf s))) ∈ p) :
    ∃ q, Extension n s p q 7 ∧ EG Γ (LL (bOf s) ch (Un A B) x emptyG) ∈ q := by
  rcases bOf_cases s with hb | hb
  · obtain ⟨q, hq, m⟩ := localOne_rep2G hs hb hp sA sB sM hF billed img aA aB uq mA mP mM
    exact ⟨q, ⟨hq.1, hq.2.1, by have := hq.2.2; omega⟩, m⟩
  · exact localOne_rep3G hs hb hp sA sB sM hF billed img aA aB uq mA mP mM


/-! Canonical representatives carry the tighter premise invariant. -/

def Available (n s : Nat) (p : List (Entry Lit)) (P : BV → Prop) (E : BLit → Prop) : Prop :=
  ∀ ch, Canon E ch → ∃ P' : BV → Prop, (∀ v, P' v → P v) ∧ EG (Thin n s P' E) (DL (bOf s) ch E) ∈ p

theorem available_mono {n s : Nat} {p q : List (Entry Lit)} {P Q : BV → Prop} {E : BLit → Prop}
    (h : Available n s p P E) (pq : ∀ e ∈ p, e ∈ q) (PQ : ∀ v, P v → Q v) : Available n s q Q E := by
  intro ch c
  obtain ⟨P', h1, h2⟩ := h ch c
  exact ⟨P', fun v hv => PQ v (h1 v hv), pq _ h2⟩

theorem available_congr {n s : Nat} {p : List (Entry Lit)} {P : BV → Prop} {E E' : BLit → Prop}
    (h : Available n s p P E) (e : ∀ l, E l ↔ E' l) : Available n s p P E' := by
  have : E = E' := funext fun l => propext (e l)
  exact this ▸ h

theorem Extension.refl {n s : Nat} {p : List (Entry Lit)} (hp : Run n s p) : Extension n s p p 0 :=
  ⟨hp, fun _ x => x, by omega⟩

theorem Extension.mono {n s : Nat} {p q : List (Entry Lit)} {k l : Nat} (h : Extension n s p q k)
    (kl : k ≤ l) : Extension n s p q l := ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem localFoldExt {n s : Nat} {α : Type} (k : Nat) (out : α → List (Entry Lit) → Prop) (p : List (Entry Lit))
    (hp : Run n s p) (L : List α)
    (step : ∀ a ∈ L, ∀ q, Run n s q → (∀ e ∈ p, e ∈ q) → ∃ q', Extension n s q q' k ∧ out a q')
    (mono : ∀ a q q', out a q → (∀ e ∈ q, e ∈ q') → out a q') :
    ∃ q, Extension n s p q (k * L.length) ∧ ∀ a ∈ L, out a q := by
  induction L with
  | nil => exact ⟨p, Extension.refl hp |>.mono (by simp), by simp⟩
  | cons a L ih =>
    obtain ⟨q, hq, hL⟩ := ih (fun a h => step a (List.mem_cons_of_mem _ h))
    obtain ⟨q', hq', ha⟩ := step a List.mem_cons_self q hq.1 hq.2.1
    refine ⟨q', (hq.trans hq').mono (by simp [Nat.mul_succ]), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact mono b q q' (hL b hb) hq'.2.1

theorem localSimOne {n s : Nat} (hs : 2 ≤ s) {q : List (Entry Lit)} (hq : Run n s q)
    {E1 E2 R : BLit → Prop} {x : BV}
    {P1 P2 Q : BV → Prop} (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    (hR : ∀ l, R l ↔ Un E1 E2 l) (hx : ¬ P1 x) (q1 : ∀ v, P1 v → Q v) (q2 : ∀ v, P2 v → Q v)
    (qx : Q x) (h1 : Available n s q P1 (Ins E1 (x,true))) (h2 : Available n s q P2 (Ins E2 (x,false)))
    {ch : BLit → Nat} (c : Canon R ch) :
    ∃ q', Extension n s q q' 7 ∧ EG (Thin n s Q R) (DL (bOf s) ch R) ∈ q' := by
  have hb := bOf_cases s
  have cE1 : ∀ l, E1 l → (l.2 = true → ch l = 0) ∧ (l.2 = false → ch l < 2) :=
    fun l h => c l ((hR l).mpr (.inl h))
  have cE2 : ∀ l, E2 l → (l.2 = true → ch l = 0) ∧ (l.2 = false → ch l < 2) :=
    fun l h => c l ((hR l).mpr (.inr h))
  -- positive parent, canonical variant 0
  obtain ⟨PA, sPA, mA⟩ := h1 (upd ch (x,true) 0) (by
    rintro l (h | rfl)
    · rw [upd_ne (avoid_ne a1 h true)]; exact cE1 l h
    · simp [upd])
  rw [DL_ins hb a1 (by rw [upd_eq]; simp [nvar]; omega), upd_eq,
    LL_ch (fun l h => upd_ne (avoid_ne a1 h true))] at mA
  obtain ⟨PP, sPP, mP⟩ := h2 (upd ch (x,false) 0) (by
    rintro l (h | rfl)
    · rw [upd_ne (avoid_ne a2 h false)]; exact cE2 l h
    · simp [upd])
  rw [DL_ins hb a2 (by rw [upd_eq]; simp [nvar]), upd_eq,
    LL_ch (fun l h => upd_ne (avoid_ne a2 h false))] at mP
  obtain ⟨PM, sPM, mM⟩ := h2 (upd ch (x,false) 1) (by
    rintro l (h | rfl)
    · rw [upd_ne (avoid_ne a2 h false)]; exact cE2 l h
    · simp [upd])
  rw [DL_ins hb a2 (by rw [upd_eq]; simp [nvar]), upd_eq,
    LL_ch (fun l h => upd_ne (avoid_ne a2 h false))] at mM
  obtain ⟨q', hq', m⟩ := localOne_repG (Γ := Thin n s Q (Un E1 E2)) hs hq
    (positiveGrow (fun v h => q1 v (sPA v h)) qx) (negativeGrow (fun v h => q2 v (sPP v h)) qx)
    (negativeGrow (fun v h => q2 v (sPM v h)) qx) thinInput
    (price (fun h => hx (sPA x h)) a1)
    (fun j hj hj0 D hD => rotateThin x j hj hj0 (fun h => hx (sPA x h)) (fun v h => q1 v (sPA v h))
      qx D hD)
    a1 a2 uq mA mP mM
  have eR : Un E1 E2 = R := funext fun l => propext (hR l).symm
  rw [LL_x (y := .x 0 0), eR] at m
  exact ⟨q', hq', m⟩

/-- **Simulation of one base resolution step**: all representatives of the resolvent. -/
theorem localSimStep {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : Run n s p)
    {E1 E2 R : BLit → Prop} {x : BV}
    {P1 P2 Q : BV → Prop} (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    (hR : ∀ l, R l ↔ Un E1 E2 l) (hx : ¬ P1 x) (q1 : ∀ v, P1 v → Q v) (q2 : ∀ v, P2 v → Q v)
    (qx : Q x) (h1 : Available n s p P1 (Ins E1 (x,true))) (h2 : Available n s p P2 (Ins E2 (x,false)))
    (ns : List BLit) (nsneg : ∀ l ∈ ns, l.2 = false) (hns : ∀ l, R l → l.2 = false → l ∈ ns)
    (nsR : ∀ l ∈ ns, R l) :
    ∃ q, Extension n s p q (7 * 2 ^ ns.length) ∧ Available n s q Q R := by
  obtain ⟨q, hq, hall⟩ := localFoldExt 7 (fun g q => EG (Thin n s Q R) (DL (bOf s) g R) ∈ q) p hp (reps ns)
    (fun g hg q hq pq => localSimOne hs hq a1 a2 uq hR hx q1 q2 qx (available_mono h1 pq (fun _ x => x))
      (available_mono h2 pq (fun _ x => x)) (reps_canon nsneg hns hg))
    (fun _ _ _ h hh => hh _ h)
  refine ⟨q, by rw [length_reps] at hq; exact hq, ?_⟩
  intro ch c
  obtain ⟨g, hg, e⟩ := reps_cover nsneg hns c nsR
  refine ⟨Q, fun _ x => x, ?_⟩
  have := hall g hg
  rwa [DL, LL_ch e] at this

/-! ## Inputs with local supports -/

theorem localStripG {n s : Nat} {ch : BLit → Nat} {E : BLit → Prop} {Γ : Family Lit}
    (hF : Sub Γ (FA n s)) :
    ∀ (todo : List Var) (S : Var → Prop) (p : List (Entry Lit)), Run n s p →
    (∀ v, S v → v ∈ todo) → (∀ v ∈ todo, padOK n (bOf s) s (uOf s) v) →
    (∀ v, S v → padOK n (bOf s) s (uOf s) v → Γ (unitC v)) →
    EG Γ (KK (bOf s) ch E S) ∈ p →
    ∃ q, Extension n s p q (2 * todo.length) ∧ EG Γ (KK (bOf s) ch E (fun _ => False)) ∈ q := by
  intro todo
  induction todo with
  | nil =>
    intro S p hp cov _ _ m
    have : S = fun _ => False := by
      funext v; exact propext ⟨fun h => by simpa using cov v h, False.elim⟩
    subst this
    exact ⟨p, ⟨hp, fun _ x => x, by simp⟩, m⟩
  | cons v rest ih =>
    intro S p hp cov ok units m
    have pv : padOK n (bOf s) s (uOf s) v := ok v List.mem_cons_self
    have nd : ¬ isData v := by cases v <;> simp_all [padOK, isData]
    have okr : ∀ w ∈ rest, padOK n (bOf s) s (uOf s) w := fun w h => ok w (List.mem_cons_of_mem _ h)
    by_cases hv : S v
    · have h1 := localVg_input (C := unitC v) hp hF (units v hv pv)
      have h2 := localVg_cut h1 (List.mem_cons_of_mem _ m) List.mem_cons_self (KK_pivot (E := E) hv)
        (fun _ x => x) (fun _ x => x) hF
      rw [KK_resolve nd] at h2
      obtain ⟨q, hq, mq⟩ := ih (fun w => S w ∧ w ≠ v) _ h2
        (fun w ⟨a,b⟩ => by
          rcases List.mem_cons.mp (cov w a) with e | e
          · exact absurd e b
          · exact e) okr (fun w h => units w h.1) List.mem_cons_self
      refine ⟨q, ((Extension.push h1).trans (Extension.push h2)).trans hq |> fun h => ⟨h.1, h.2.1, ?_⟩, mq⟩
      have := h.2.2; simp at this ⊢; omega
    · obtain ⟨q, hq, mq⟩ := ih S p hp
        (fun w hw => by
          rcases List.mem_cons.mp (cov w hw) with e | e
          · exact absurd (e ▸ hw) hv
          · exact e) okr units m
      exact ⟨q, ⟨hq.1, hq.2.1, by have := hq.2.2; simp; omega⟩, mq⟩

theorem localInput_dataG {n s : Nat} {B : List BLit} (hB : B ∈ baseF n) {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < nvar (bOf s) l.2) (can : ∀ l ∈ B, l.2 = true → ch l = 0)
    {p : List (Entry Lit)} (hp : Run n s p) :
    ∃ q, Extension n s p q (1 + 2 * (B.length * (s + uOf s))) ∧
      EG (Thin n s (fun _ => False) (· ∈ B)) (DL (bOf s) ch (· ∈ B)) ∈ q := by
  have hF : Sub (Thin n s (fun _ => False) (· ∈ B)) (FA n s) := thinInput
  have h1 := localVg_input (C := lift (bOf s) s (uOf s) B ch) hp hF
    (firstThin hB vch can)
  rw [lift_KK] at h1
  obtain ⟨q, hq, mq⟩ := localStripG hF (padList s (uOf s) B ch) _ _ h1
    (by
      intro v hv
      simp only [padList, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range]
      cases v with
      | data => exact hv.elim
      | lpad l m => exact ⟨l, hv.1, .inl ⟨m, hv.2, rfl⟩⟩
      | vpad l j m => exact ⟨l, hv.1, .inr ⟨m, hv.2.2, by rw [hv.2.1]⟩⟩)
    (by
      intro v hv
      simp only [padList, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range] at hv
      obtain ⟨l, hl, (⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩)⟩ := hv
      · exact ⟨baseF_okV hB hl, hm⟩
      · exact ⟨baseF_okV hB hl, vch l hl, hm⟩)
    (fun v used ok => firstUnit can v ok used) List.mem_cons_self
  have e : KK (bOf s) ch (· ∈ B) (fun _ => False) = DL (bOf s) ch (· ∈ B) := by
    funext y; simp [KK, DL]
  rw [e] at mq
  refine ⟨q, (Extension.push h1).trans hq |> fun h => ⟨h.1, h.2.1, ?_⟩, mq⟩
  have := h.2.2; rw [length_padList] at this; omega


/-- All representatives of an input clause. -/
theorem localInputAV {n s : Nat} {B : List BLit} (hB : B ∈ baseF n)
    {p : List (Entry Lit)} (hp : Run n s p) :
    ∃ q, Extension n s p q ((1 + 2 * (B.length * (s + uOf s))) * 2 ^ (negs B).length) ∧
      Available n s q (fun _ => False) (· ∈ B) := by
  have hb := bOf_cases s
  have nsneg : ∀ l ∈ negs B, l.2 = false := fun l h => (mem_negs.mp h).2
  have hns : ∀ l, l ∈ B → l.2 = false → l ∈ negs B := fun l h e => mem_negs.mpr ⟨h, e⟩
  obtain ⟨q, hq, hall⟩ := localFoldExt (1 + 2 * (B.length * (s + uOf s)))
    (fun g q => EG (Thin n s (fun _ => False) (· ∈ B)) (DL (bOf s) g (· ∈ B)) ∈ q) p hp (reps (negs B))
    (fun g hg q hq _ => by
      have c := reps_canon (E := (· ∈ B)) nsneg hns hg
      exact localInput_dataG hB (fun l hl => by
          cases h : l.2
          · have := (c l hl).2 h; simp [nvar]; omega
          · rw [(c l hl).1 h]; simp [nvar]; omega)
        (fun l hl e => (c l hl).1 e) hq)
    (fun _ _ _ h hh => hh _ h)
  refine ⟨q, by rw [length_reps] at hq; exact hq, ?_⟩
  intro ch c
  obtain ⟨g, hg, e⟩ := reps_cover nsneg hns c (fun l h => (mem_negs.mp h).1)
  refine ⟨fun _ => False, fun _ x => x, ?_⟩
  have := hall g hg
  rwa [DL, LL_ch e] at this


/-! Ordering localDescent, with the new accounting at every copy. -/

def Initial (n s : Nat) (p : List (Entry Lit)) : Prop :=
  ∀ B ∈ baseF n, Available n s p (fun _ => False) (· ∈ B)

theorem Initial.mono {n s : Nat} {p q : List (Entry Lit)} (h : Initial n s p)
    (pq : ∀ e ∈ p, e ∈ q) : Initial n s q :=
  fun B hB => available_mono (h B hB) pq (fun _ x => x)


theorem localChain_step {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : Run n s p)
    (inp : Initial n s p) {i t : Nat} (hi : i < n) (ht : 1 ≤ t) (htn : t + 2 ≤ n)
    (h : Available n s p (PZ t) (QC n i t)) :
    ∃ q, Extension n s p q 7 ∧ Available n s q (PZ (t+1)) (QC n i (t+1)) := by
  let E1 : BLit → Prop := fun l => ∃ t', 1 ≤ t' ∧ t' ≤ t ∧ l = (.x (pv i t') i, true)
  let E2 : BLit → Prop := fun l => l = (.x (pv i (t+1)) i, true) ∨
    (t + 3 ≤ n ∧ l = (.z i (t+1), true))
  have mem : chainC n i (t+1) ∈ baseF n := mem_baseF.mpr (.inr (.inr ⟨i, t+1, hi, by omega,
    by omega, rfl⟩))
  have h2 := available_congr (E' := Ins E2 (.z i t, false)) (inp _ mem) (by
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
  have h1 := available_congr (E' := Ins E1 (.z i t, true)) h (by
    intro l
    simp only [QC, Ins, E1, htn, true_and])
  obtain ⟨q, hq, av⟩ := localSimStep (R := QC n i (t+1)) (Q := PZ (t+1)) hs hp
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

theorem localChain_all {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : Run n s p)
    (inp : Initial n s p) {i : Nat} (hi : i < n) (_hn : 2 ≤ n) :
    ∀ t, 1 ≤ t → t + 1 ≤ n → ∃ q, Extension n s p q (7 * (t - 1)) ∧ Available n s q (PZ t) (QC n i t) := by
  intro t
  induction t with
  | zero => intro h; omega
  | succ t ih =>
    intro _ htn
    by_cases t0 : t = 0
    · subst t0
      have mem : chainC n i 1 ∈ baseF n :=
        mem_baseF.mpr (.inr (.inr ⟨i, 1, hi, by omega, by omega, rfl⟩))
      refine ⟨p, Extension.refl hp, available_mono (available_congr (inp _ mem) ?_) (fun _ x => x)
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
      obtain ⟨q', hq', av'⟩ := localChain_step hs hq.1 (inp.mono hq.2.1) hi (by omega) (by omega) av
      exact ⟨q', (hq.trans hq').mono (by omega), av'⟩

/-! ## Descent -/


theorem localAcc_step {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : Run n s p)
    (inp : Initial n s p) {m i c : Nat} (hm : m ≤ n) (hi : i < m - 1) (hc : c < m - 1)
    (h : Available n s p (PA m c) (OneMore.Acc m i c)) :
    ∃ q, Extension n s p q 14 ∧ Available n s q (PA m (c+1)) (OneMore.Acc m i (c+1)) := by
  let hh := m - 1
  let E1 : BLit → Prop := fun l =>
    (∃ j, c + 1 ≤ j ∧ j < m - 1 ∧ l = (.x j (m-1), true)) ∨ (0 < c ∧ l = (.x (m-1) i, false)) ∨
    (∃ j, j < c ∧ j ≠ i ∧ l = (.x j i, true))
  let E2 : BLit → Prop := fun l => l = (.x (m-1) i, false) ∨ (c ≠ i ∧ l = (.x c i, true))
  have h2 : Available n s p (fun _ => False) (Ins E2 (.x c (m-1), false)) := by
    by_cases ci : c = i
    · subst ci
      have mem : antisym c (m-1) ∈ baseF n :=
        mem_baseF.mpr (.inl ⟨c, m-1, by omega, by omega, by omega, rfl⟩)
      refine available_congr (inp _ mem) ?_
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
      refine available_congr (inp _ mem) ?_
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
  have h1 := available_congr (E' := Ins E1 (.x c (m-1), true)) h (by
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
  obtain ⟨q, hq, av⟩ := localSimStep (R := OneMore.Acc m i (c+1)) (Q := PA m (c+1)) hs hp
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
    (.inr ⟨c,by omega,rfl⟩) h1 h2 [(.x (m-1) i, false)] (by simp)
    (by
      rintro l (⟨j,a,b,rfl⟩ | ⟨_,rfl⟩ | ⟨j,a,b,rfl⟩) e <;> simp at e ⊢)
    (by simp [OneMore.Acc])
  exact ⟨q, hq, av⟩

theorem localAcc_all {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : Run n s p)
    (inp : Initial n s p) {m i : Nat} (hm : m ≤ n) (hi : i < m - 1)
    (h0 : Available n s p (PS m) (Pm m (m-1))) :
    ∀ c, c ≤ m - 1 → ∃ q, Extension n s p q (14 * c) ∧ Available n s q (PA m c) (OneMore.Acc m i c) := by
  intro c
  induction c with
  | zero =>
    intro _
    refine ⟨p, Extension.refl hp, available_mono (available_congr h0 ?_) (fun _ x => x) (fun _ h => .inl h)⟩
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
    obtain ⟨q', hq', av'⟩ := localAcc_step hs hq.1 (inp.mono hq.2.1) hm hi (by omega) av
    exact ⟨q', (hq.trans hq').mono (by omega), av'⟩

theorem localStage_one {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : Run n s p)
    (inp : Initial n s p) {m i : Nat} (hm : m ≤ n) (hi : i < m - 1)
    (hP : ∀ i, i < m → Available n s p (PS m) (Pm m i)) :
    ∃ q, Extension n s p q (14 * (m - 1) + 7) ∧ Available n s q (PS (m-1)) (Pm (m-1) i) := by
  obtain ⟨q, hq, av⟩ := localAcc_all hs hp inp hm hi (hP (m-1) (by omega)) (m-1) (Nat.le_refl _)
  let E : BLit → Prop := fun l => ∃ j, j < m - 1 ∧ j ≠ i ∧ l = (.x j i, true)
  have h1 := available_congr (E' := Ins E (.x (m-1) i, true)) (available_mono (hP i (by omega)) hq.2.1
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
  have h2 := available_congr (E' := Ins E (.x (m-1) i, false)) av (by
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
  obtain ⟨q', hq', av'⟩ := localSimStep (R := Pm (m-1) i) (Q := PS (m-1)) hs hq.1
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

theorem localStage_all {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : Run n s p)
    (inp : Initial n s p) {m : Nat} (hm : m ≤ n) (_hm2 : 2 ≤ m)
    (hP : ∀ i, i < m → Available n s p (PS m) (Pm m i)) :
    ∃ q, Extension n s p q ((14 * (m - 1) + 7) * (m - 1)) ∧
      ∀ i, i < m - 1 → Available n s q (PS (m-1)) (Pm (m-1) i) := by
  obtain ⟨q, hq, hall⟩ := localFoldExt (14 * (m - 1) + 7)
    (fun i q => Available n s q (PS (m-1)) (Pm (m-1) i)) p hp (List.range (m-1))
    (fun i hi q hq pq => localStage_one hs hq (inp.mono pq) hm (List.mem_range.mp hi)
      (fun i h => available_mono (hP i h) pq (fun _ x => x)))
    (fun _ _ _ h pq => available_mono h pq (fun _ x => x))
  refine ⟨q, by simpa using hq, fun i hi => hall i (List.mem_range.mpr hi)⟩

theorem localDescent {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : Run n s p)
    (inp : Initial n s p) (h0 : ∀ i, i < n → Available n s p (PS n) (Pm n i)) :
    ∀ k, k + 1 ≤ n → ∃ q, Extension n s p q (k * (21 * (n * n))) ∧
      ∀ i, i < n - k → Available n s q (PS (n-k)) (Pm (n-k) i) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨p, (Extension.refl hp).mono (by simp), by simpa using h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨q, hq, av⟩ := ih (by omega)
    obtain ⟨q', hq', av'⟩ := localStage_all hs hq.1 (inp.mono hq.2.1) (m := n - k) (by omega)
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


theorem localInputs_all {n s : Nat} {p : List (Entry Lit)} (hp : Run n s p) :
    ∃ q, Extension n s p q ((1 + 6 * (s + uOf s)) * 4 * (baseF n).length) ∧ Initial n s q := by
  obtain ⟨q, hq, hall⟩ := localFoldExt ((1 + 6 * (s + uOf s)) * 4)
    (fun B q => Available n s q (fun _ => False) (· ∈ B)) p hp (baseF n)
    (fun B hB q hq _ => by
      obtain ⟨q', hq', av⟩ := localInputAV (s := s) hB hq
      obtain ⟨l1, l2⟩ := baseF_len hB
      refine ⟨q', hq'.mono ?_, av⟩
      have e1 : 1 + 2 * (B.length * (s + uOf s)) ≤ 1 + 6 * (s + uOf s) := by
        have := Nat.mul_le_mul_right (s + uOf s) l1; omega
      have e2 : 2 ^ (negs B).length ≤ 4 := by
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) l2; simpa using this
      exact Nat.mul_le_mul e1 e2)
    (fun _ _ _ h pq => available_mono h pq (fun _ x => x))
  exact ⟨q, hq, hall⟩

/-! ## Chains for all vertices -/

theorem localChains_all {n s : Nat} (hs : 2 ≤ s) (hn : 2 ≤ n) {p : List (Entry Lit)} (hp : Run n s p)
    (inp : Initial n s p) :
    ∃ q, Extension n s p q (7 * (n - 2) * n) ∧ ∀ i, i < n → Available n s q (PS n) (Pm n i) := by
  obtain ⟨q, hq, hall⟩ := localFoldExt (7 * (n - 2))
    (fun i q => Available n s q (PS n) (Pm n i)) p hp (List.range n)
    (fun i hi q hq pq => by
      have hi := List.mem_range.mp hi
      obtain ⟨q', hq', av⟩ := localChain_all hs hq (inp.mono pq) hi hn (n-1) (by omega) (by omega)
      refine ⟨q', hq'.mono (by omega), available_mono (available_congr av ?_) (fun _ x => x) ?_⟩
      · intro l
        simp only [QC, Pm]
        constructor
        · rintro (⟨t',a,b,rfl⟩ | ⟨a,_⟩)
          · exact ⟨pv i t', pv_lt (by omega), pv_ne a, rfl⟩
          · omega
        · rintro ⟨j,a,b,rfl⟩
          refine .inl ⟨sl i j, ?_, ?_, by rw [pv_sl b]⟩ <;> unfold sl <;> split <;> omega
      · rintro v ⟨a,b,rfl,_⟩; exact .inr ⟨a,b,rfl⟩)
    (fun _ _ _ h pq => available_mono h pq (fun _ x => x))
  exact ⟨q, by simpa using hq, fun i hi => hall i (List.mem_range.mpr hi)⟩

/-! ## The closed upper bound -/


theorem localUpperA_raw (n s : Nat) (hn : 2 ≤ n) (hs : 2 ≤ s) :
    ∃ p : List (Entry Lit), Run n s p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ (1 + 6 * (s + uOf s)) * 4 * (baseF n).length + 7 * (n - 2) * n +
        (n - 1) * (21 * (n * n)) := by
  obtain ⟨q1, h1, inp⟩ := localInputs_all (n := n) (s := s) (p := []) .nil
  obtain ⟨q2, h2, ch⟩ := localChains_all hs hn h1.1 inp
  obtain ⟨q3, h3, av⟩ := localDescent hs h2.1 (inp.mono h2.2.1) ch (n-1) (by omega)
  have av1 := av 0 (by omega)
  rw [show n - (n-1) = 1 by omega] at av1
  have av2 := available_congr (E' := fun _ => False) av1 (by
    intro l; simp only [Pm, iff_false]; rintro ⟨j,a,b,_⟩; omega)
  obtain ⟨P', _, m⟩ := av2 (fun _ => 0) (fun _ h => h.elim)
  refine ⟨q3, h3.1, ⟨_, m, DL_empty⟩, ?_⟩
  have := (h1.trans h2).trans h3
  have l := this.2.2
  simp only [List.length_nil, Nat.zero_add] at l
  exact l

/-- Clean polynomial form: at most `200 · s · n³` lines. -/
theorem localUpperA (n s : Nat) (hn : 2 ≤ n) (hs : 2 ≤ s) :
    ∃ p : List (Entry Lit), Run n s p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ 200 * s * (n * n * n) := by
  obtain ⟨p, hp, he, hl⟩ := localUpperA_raw n s hn hs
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

/-! Load the full input first. The list is newest first, as in the release. -/
variable {F : Family Lit} {k : Nat} {p q : List (Entry Lit)} {e : Entry Lit}

inductive Ready (F : Family Lit) (k : Nat) : List (Entry Lit) → Prop
  | nil : Ready F k []
  | load {p : List (Entry Lit)} {A : Clause Lit} : Ready F k p → F A → Ready F k (Review.atom A :: p)
  | step {p : List (Entry Lit)} {e : Entry Lit} : Ready F k p → (∀ A, F A → Review.atom A ∈ p) →
      LocalStep F k p e → Ready F k (e :: p)

def Short (F : Family Lit) (k bound : Nat) :=
  ∃ (e : Entry Lit) (p : List (Entry Lit)), Ready F k (e :: p) ∧
    e.out = empty ∧ (e :: p).length ≤ bound

theorem prefixStep (s : LocalStep F k p e) (q : List (Entry Lit)) :
    LocalStep F k (p ++ q) e := by
  cases s with
  | input _ _ a b => exact .input _ _ a b
  | cut i j x Γ a b pv u v w =>
      exact .cut i j x Γ (List.mem_append_left _ a) (List.mem_append_left _ b) pv u v w
  | copy i σ Γ a b c m u v w =>
      exact .copy i σ Γ (List.mem_append_left _ a) b c m u v w

theorem appendLoaded (t : LocalProof F k p) (h : Ready F k q)
    (ready : ∀ C, F C → Review.atom C ∈ q) : Ready F k (p ++ q) := by
  induction t with
  | nil => exact h
  | push _ s ih => exact .step ih (fun C f => List.mem_append_right _ (ready C f)) (prefixStep s q)

theorem stop (t : LocalProof F k p) (m : e ∈ p) :
    ∃ rest, LocalProof F k (e :: rest) ∧ (e :: rest).length ≤ p.length := by
  induction t with
  | nil => simp at m
  | push old st ih =>
    rcases List.mem_cons.mp m with h | h
    · subst e
      exact ⟨_, .push old st, Nat.le_refl _⟩
    · obtain ⟨rest,w,b⟩ := ih h
      exact ⟨rest,w,Nat.le_trans b (by simp)⟩

theorem preload (cs : List (Clause Lit)) (cover : ∀ C, F C → C ∈ cs) :
    ∃ q, Ready F k q ∧ (∀ C, F C → Review.atom C ∈ q) ∧ q.length ≤ cs.length := by
  classical
  let xs := cs.filter (fun C => decide (F C))
  have ok : ∀ C ∈ xs, F C := by simp [xs]
  have init : ∀ l : List (Clause Lit), (∀ C ∈ l, F C) → Ready F k (l.map Review.atom) := by
    intro l
    induction l with
    | nil => intro _; exact .nil
    | cons h t ih =>
      intro m
      exact .load (ih (fun C z => m C (List.mem_cons_of_mem _ z))) (m h List.mem_cons_self)
  refine ⟨_,init xs ok,?_,?_⟩
  · intro C hC
    exact List.mem_map.mpr ⟨C, by simp only [xs,List.mem_filter]; exact ⟨cover C hC,decide_eq_true hC⟩,rfl⟩
  · rw [List.length_map]
    exact List.length_filter_le _ cs

theorem increase {j : Nat} (le : k ≤ j) (h : Ready F k p) : Ready F j p := by
  induction h with
  | nil => exact .nil
  | load _ a ih => exact .load ih a
  | step _ all st ih =>
    apply Ready.step ih all
    cases st with
    | input _ _ a b => exact .input _ _ a b
    | cut i f x Γ a b pv u v w => exact .cut i f x Γ a b pv u v w
    | copy i σ Γ a b c _ u v w =>
      have cheap : LocalCost j i σ := by
        obtain ⟨vs,z,h⟩ := c
        exact ⟨vs,Nat.le_trans z le,h⟩
      exact .copy i σ Γ a b cheap (realize b cheap) u v w

/-- The accounting includes the loaded inputs and the final empty clause. -/
theorem sourceBudget (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) :
    Short (FA n s) (2 + uOf s) (260*s*n^3) := by
  obtain ⟨p,h,⟨e,m,eq⟩,len⟩ := localUpperA n s (by omega) hs
  obtain ⟨rest,pr,l⟩ := stop h m
  obtain ⟨q,a,r,b⟩ := preload (k := 2+uOf s) (F := FA n s) (faList n s) (fun _ x => fa_mem x)
  have size := length_faList n s (by omega) hs
  refine ⟨e,rest ++ q,appendLoaded pr a r,eq,?_⟩
  have full := Nat.add_le_add (Nat.le_trans l len) (Nat.le_trans b size)
  rw [← Nat.add_mul,← Nat.add_mul] at full
  rw [show n ^ 3 = n*n*n by simp [Nat.pow_succ]]
  simp only [List.length_cons,List.length_append] at full ⊢
  change _ ≤ 260 * s * (n*n*n) at full
  omega

/-- The saving applies for all s at least three. -/
theorem oneBelow (n s : Nat) (hn : 3 ≤ n) (hs : 3 ≤ s) :
    Short (FA n s) (s-1) (260*s*n^3) := by
  have le : 2 + uOf s ≤ s-1 := by
    have := s_eq (s := s) (by omega)
    have := bOf_cases s
    omega
  obtain ⟨e,p,h,eq,l⟩ := sourceBudget n s hn (by omega)
  exact ⟨e,p,increase le h,eq,l⟩

/-- A concrete parameter at which the alternative rule beats the
advertised lower bound for full permutations. No huge trace is needed. -/
theorem cheaper :
    ∃ L, Short (FA 160 3) 2 L ∧ 3^80 * L < 4^80 :=
  ⟨260*3*160^3,oneBelow 160 3 (by decide) (by decide),by decide⟩

end Boundary
