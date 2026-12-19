import UpperSim

/-!
# Stripping pads from an input clause

From an input `lift B ch` of `A_{n,s}` the pad-free data lift
`LL b ch (· ∈ B) x0 emptyG` is derived with `1 + 2·|B|·(s+u)` lines
(one input line, then one pin and one resolution per pad).
-/

namespace OneMore
open StaticProjection

def KK (b : Nat) (ch : BLit → Nat) (E : BLit → Prop) (S : Var → Prop) : Clause Lit :=
  fun y => LL b ch E (.x 0 0) emptyG y ∨ (S y.1 ∧ y.2 = true)

def padsOf (s u : Nat) (B : List BLit) (ch : BLit → Nat) : Var → Prop
  | .data _ _ => False
  | .lpad l m => l ∈ B ∧ m < s
  | .vpad l j m => l ∈ B ∧ ch l = j ∧ m < u

theorem LL_data {b : Nat} {ch : BLit → Nat} {E : BLit → Prop} {G : Nat → Bool → Bool} {x : BV}
    {y : Lit} (h : LL b ch E x G y) : isData y.1 := by
  rcases y with ⟨y,τ⟩; cases y <;> simp_all [LL, isData]

theorem lift_KK {s : Nat} {B : List BLit} {ch : BLit → Nat} :
    lift (bOf s) s (uOf s) B ch = KK (bOf s) ch (· ∈ B) (padsOf s (uOf s) B ch) := by
  funext y
  rcases y with ⟨y,τ⟩
  apply propext
  cases y with
  | data v k =>
    simp only [lift, KK, LL, padsOf, emptyG, false_and, or_false]
    constructor
    · rintro ⟨l,h1,h2,h3⟩; exact .inl ⟨l,h1,h2,h3⟩
    · rintro (⟨l,h1,h2,h3⟩ | ⟨_,_,h⟩)
      · exact ⟨l,h1,h2,h3⟩
      · exact absurd h (by simp)
  | lpad l m =>
    simp only [lift, KK, LL, padsOf, false_or]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,b⟩,c⟩, fun ⟨⟨a,b⟩,c⟩ => ⟨a,b,c⟩⟩
  | vpad l j m =>
    simp only [lift, KK, LL, padsOf, false_or]
    exact ⟨fun ⟨a,b,c,d⟩ => ⟨⟨a,b,c⟩,d⟩, fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,c,d⟩⟩

theorem KK_pivot {b : Nat} {ch : BLit → Nat} {E : BLit → Prop} {S : Var → Prop} {v : Var}
    (hv : S v) : Pivot baseCut (KK b ch E S) (unitC v) (v, true) := by
  refine ⟨.inr ⟨hv, rfl⟩, rfl, ?_⟩
  rintro ⟨y,τ⟩ _ h2
  simp only [baseCut, negL, unitC, Prod.mk.injEq] at h2
  obtain ⟨rfl, h⟩ := h2
  cases τ <;> simp_all

theorem KK_resolve {b : Nat} {ch : BLit → Nat} {E : BLit → Prop} {S : Var → Prop} {v : Var}
    (hv : ¬ isData v) :
    resolve baseCut (KK b ch E S) (unitC v) (v, true) = KK b ch E (fun w => S w ∧ w ≠ v) := by
  funext y
  rcases y with ⟨y,τ⟩
  apply propext
  simp only [resolve, baseCut, negL, unitC, KK, ne_eq, Prod.mk.injEq, Bool.not_true]
  constructor
  · rintro (⟨h | ⟨h1,h2⟩, h3⟩ | ⟨⟨h1,h2⟩, h3⟩)
    · exact .inl h
    · refine .inr ⟨⟨h1, fun e => h3 ⟨e, h2⟩⟩, h2⟩
    · exact absurd ⟨h1,h2⟩ h3
  · rintro (h | ⟨⟨h1,h2⟩,h3⟩)
    · refine .inl ⟨.inl h, fun ⟨e,_⟩ => hv (e ▸ LL_data h)⟩
    · exact .inl ⟨.inr ⟨h1,h3⟩, fun ⟨e,_⟩ => h2 e⟩

theorem strip {n s : Nat} {ch : BLit → Nat} {E : BLit → Prop} :
    ∀ (todo : List Var) (S : Var → Prop) (p : List (Entry Lit)), VP n s p →
    (∀ v, S v → v ∈ todo) → (∀ v ∈ todo, padOK n (bOf s) s (uOf s) v) →
    Ent n s (KK (bOf s) ch E S) ∈ p →
    ∃ q, Ext n s p q (2 * todo.length) ∧ Ent n s (KK (bOf s) ch E (fun _ => False)) ∈ q := by
  intro todo
  induction todo with
  | nil =>
    intro S p hp cov _ m
    have : S = fun _ => False := by
      funext v; exact propext ⟨fun h => by simpa using cov v h, False.elim⟩
    subst this
    exact ⟨p, ⟨hp, fun _ x => x, by simp⟩, m⟩
  | cons v rest ih =>
    intro S p hp cov ok m
    have pv : padOK n (bOf s) s (uOf s) v := ok v List.mem_cons_self
    have nd : ¬ isData v := by cases v <;> simp_all [padOK, isData]
    have okr : ∀ w ∈ rest, padOK n (bOf s) s (uOf s) w := fun w h => ok w (List.mem_cons_of_mem _ h)
    by_cases hv : S v
    · have h1 := vp_input (C := unitC v) hp (.inr ⟨v, pv, rfl⟩)
      have h2 := vp_cut h1 (List.mem_cons_of_mem _ m) List.mem_cons_self (KK_pivot (E := E) hv)
      rw [KK_resolve nd] at h2
      obtain ⟨q, hq, mq⟩ := ih (fun w => S w ∧ w ≠ v) _ h2
        (fun w ⟨a,b⟩ => by
          rcases List.mem_cons.mp (cov w a) with e | e
          · exact absurd e b
          · exact e) okr List.mem_cons_self
      refine ⟨q, ((Ext.push h1).trans (Ext.push h2)).trans hq |> fun h => ⟨h.1, h.2.1, ?_⟩, mq⟩
      have := h.2.2; simp at this ⊢; omega
    · obtain ⟨q, hq, mq⟩ := ih S p hp
        (fun w hw => by
          rcases List.mem_cons.mp (cov w hw) with e | e
          · exact absurd (e ▸ hw) hv
          · exact e) okr m
      exact ⟨q, ⟨hq.1, hq.2.1, by have := hq.2.2; simp; omega⟩, mq⟩

def padList (s u : Nat) (B : List BLit) (ch : BLit → Nat) : List Var :=
  B.flatMap (fun l => (List.range s).map (Var.lpad l) ++ (List.range u).map (Var.vpad l (ch l)))

theorem length_padList (s u : Nat) (B : List BLit) (ch : BLit → Nat) :
    (padList s u B ch).length = B.length * (s + u) := by
  induction B with
  | nil => simp [padList]
  | cons l B ih =>
    simp only [padList, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul]; omega

/-- The pad-free data lift of an input clause, with explicit cost. -/
theorem input_data {n s : Nat} {B : List BLit} (hB : B ∈ baseF n) {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < nvar (bOf s) l.2) {p : List (Entry Lit)} (hp : VP n s p) :
    ∃ q, Ext n s p q (1 + 2 * (B.length * (s + uOf s))) ∧
      Ent n s (LL (bOf s) ch (· ∈ B) (.x 0 0) emptyG) ∈ q := by
  have h1 := vp_input (C := lift (bOf s) s (uOf s) B ch) hp (.inl ⟨B, hB, ch, vch, rfl⟩)
  rw [lift_KK] at h1
  obtain ⟨q, hq, mq⟩ := strip (padList s (uOf s) B ch) _ _ h1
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
    List.mem_cons_self
  have e : KK (bOf s) ch (· ∈ B) (fun _ => False) = LL (bOf s) ch (· ∈ B) (.x 0 0) emptyG := by
    funext y; simp [KK]
  rw [e] at mq
  refine ⟨q, (Ext.push h1).trans hq |> fun h => ⟨h.1, h.2.1, ?_⟩, mq⟩
  have := h.2.2; rw [length_padList] at this; omega

end OneMore
