import UpperLocal
import UpperPads
import Counting

/-!
# All representatives of a base line, and simulation of one base resolution step

A representative of a base line `E` is a variant choice `ch` that is canonical (`0`) on
positive literals and arbitrary (`N⁺` = 0 or `N⁻` = 1) on negative literals (`Canon`).
`AV n s p P E` : every representative of `E` is available in `p`, as the pad-free lift
`DL (bOf s) ch E`, with a support contained in `Gam n s P`.

* `simStep` : one base resolution step on pivot `x` (positive parent support outside `x`)
  costs at most `7 · 2^k` lines, `k` the number of negative literals of the resolvent.
* `inputAV` : all representatives of an input clause `B` cost `2^k (1 + 2|B|(s+u))` lines.
-/

namespace OneMore
open StaticProjection

def Ins (E : BLit → Prop) (l0 : BLit) : BLit → Prop := fun l => E l ∨ l = l0
def DL (b : Nat) (ch : BLit → Nat) (E : BLit → Prop) : Clause Lit := LL b ch E (.x 0 0) emptyG
def Canon (E : BLit → Prop) (ch : BLit → Nat) : Prop :=
  ∀ l, E l → (l.2 = true → ch l = 0) ∧ (l.2 = false → ch l < 2)
def AV (n s : Nat) (p : List (Entry Lit)) (P : BV → Prop) (E : BLit → Prop) : Prop :=
  ∀ ch, Canon E ch → ∃ P' : BV → Prop, (∀ v, P' v → P v) ∧ EG (Gam n s P') (DL (bOf s) ch E) ∈ p

theorem AV_mono {n s : Nat} {p q : List (Entry Lit)} {P Q : BV → Prop} {E : BLit → Prop}
    (h : AV n s p P E) (pq : ∀ e ∈ p, e ∈ q) (PQ : ∀ v, P v → Q v) : AV n s q Q E := by
  intro ch c
  obtain ⟨P', h1, h2⟩ := h ch c
  exact ⟨P', fun v hv => PQ v (h1 v hv), pq _ h2⟩

theorem AV_congr {n s : Nat} {p : List (Entry Lit)} {P : BV → Prop} {E E' : BLit → Prop}
    (h : AV n s p P E) (e : ∀ l, E l ↔ E' l) : AV n s p P E' := by
  have : E = E' := funext fun l => propext (e l)
  exact this ▸ h

theorem LL_ch {b : Nat} {ch ch' : BLit → Nat} {E : BLit → Prop} {x : BV} {G : Nat → Bool → Bool}
    (h : ∀ l, E l → ch l = ch' l) : LL b ch E x G = LL b ch' E x G := by
  funext y
  rcases y with ⟨y,τ⟩
  cases y with
  | data v k =>
    simp only [LL]
    apply propext
    constructor
    · rintro (⟨l,a,c,d⟩ | r)
      · exact .inl ⟨l,a,c,h l a ▸ d⟩
      · exact .inr r
    · rintro (⟨l,a,c,d⟩ | r)
      · exact .inl ⟨l,a,c,(h l a).symm ▸ d⟩
      · exact .inr r
  | lpad => rfl
  | vpad => rfl

theorem LL_x {b : Nat} {ch : BLit → Nat} {E : BLit → Prop} {x y : BV} :
    LL b ch E x emptyG = LL b ch E y emptyG := by
  funext z
  rcases z with ⟨z,τ⟩
  cases z <;> simp [LL, emptyG]

theorem gad_lt2 {b : Nat} (_hb : b = 2 ∨ b = 3) {σ : Bool} {j k : Nat} {τ : Bool}
    (hj : j < nvar b σ) (h : gadB b σ j k τ = true) : k < b := by
  unfold gadB at h
  unfold nvar at hj
  cases σ
  · simp at h; exact h.1
  · simp at h hj
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hj
    · exact Nat.mod_lt _ (by omega)

theorem DL_ins {b : Nat} (hb : b = 2 ∨ b = 3) {ch : BLit → Nat} {E : BLit → Prop} {x : BV}
    {σ : Bool} (a : Avoid E x) (hc : ch (x,σ) < nvar b σ) :
    DL b ch (Ins E (x,σ)) = LL b ch E x (gadB b σ (ch (x,σ))) := by
  funext y
  rcases y with ⟨y,τ⟩
  cases y with
  | data v k =>
    simp only [DL, LL, Ins, emptyG, Bool.false_eq_true, and_false, or_false]
    apply propext
    constructor
    · rintro ⟨l,(e|rfl),c,d⟩
      · exact .inl ⟨l,e,c,d⟩
      · exact .inr ⟨c.symm, gad_lt2 hb hc d, d⟩
    · rintro (⟨l,e,c,d⟩ | ⟨rfl,_,d⟩)
      · exact ⟨l,.inl e,c,d⟩
      · exact ⟨(v,σ),.inr rfl,rfl,d⟩
  | lpad => rfl
  | vpad => rfl

theorem DL_empty {b : Nat} {ch : BLit → Nat} : DL b ch (fun _ => False) = empty := by
  funext y
  rcases y with ⟨y,τ⟩
  cases y <;> simp [DL, LL, emptyG, empty]

/-! ## Folding -/

theorem Ext.refl {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p) : Ext n s p p 0 :=
  ⟨hp, fun _ x => x, by omega⟩

theorem Ext.mono {n s : Nat} {p q : List (Entry Lit)} {k l : Nat} (h : Ext n s p q k)
    (kl : k ≤ l) : Ext n s p q l := ⟨h.1, h.2.1, by have := h.2.2; omega⟩

theorem foldExt {n s : Nat} {α : Type} (k : Nat) (out : α → List (Entry Lit) → Prop) (p : List (Entry Lit))
    (hp : VP n s p) (L : List α)
    (step : ∀ a ∈ L, ∀ q, VP n s q → (∀ e ∈ p, e ∈ q) → ∃ q', Ext n s q q' k ∧ out a q')
    (mono : ∀ a q q', out a q → (∀ e ∈ q, e ∈ q') → out a q') :
    ∃ q, Ext n s p q (k * L.length) ∧ ∀ a ∈ L, out a q := by
  induction L with
  | nil => exact ⟨p, Ext.refl hp |>.mono (by simp), by simp⟩
  | cons a L ih =>
    obtain ⟨q, hq, hL⟩ := ih (fun a h => step a (List.mem_cons_of_mem _ h))
    obtain ⟨q', hq', ha⟩ := step a List.mem_cons_self q hq.1 hq.2.1
    refine ⟨q', (hq.trans hq').mono (by simp [Nat.mul_succ]), ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact mono b q q' (hL b hb) hq'.2.1

/-! ## Enumerating choices -/

open scoped Classical in
theorem funs_mem {β α : Type} [DecidableEq β] {dflt : β → α} {as : List α} :
    ∀ {vs : List β} {g : β → α}, g ∈ funs dflt as vs →
      ∀ y, (y ∈ vs → g y ∈ as) ∧ (y ∉ vs → g y = dflt y) := by
  intro vs
  induction vs with
  | nil => intro g h y; simp [funs] at h; subst h; simp
  | cons v vs ih =>
    intro g h y
    simp only [funs, List.mem_flatMap, List.mem_map] at h
    obtain ⟨g0, h0, a, ha, rfl⟩ := h
    have := ih h0 y
    by_cases e : y = v
    · subst e; simp [ha]
    · simp only [e, ite_false, List.mem_cons, false_or]
      exact this

open scoped Classical in
theorem funs_cover {β α : Type} [DecidableEq β] {dflt : β → α} {as : List α} (ch : β → α) :
    ∀ (vs : List β), (∀ y ∈ vs, ch y ∈ as) →
      ∃ g ∈ funs dflt as vs, ∀ y ∈ vs, g y = ch y := by
  intro vs
  induction vs with
  | nil => intro _; exact ⟨dflt, by simp [funs], by simp⟩
  | cons v vs ih =>
    intro h
    obtain ⟨g0, h0, e0⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨fun y => if y = v then ch v else g0 y, ?_, ?_⟩
    · simp only [funs, List.mem_flatMap, List.mem_map]
      exact ⟨g0, h0, ch v, h v List.mem_cons_self, rfl⟩
    · intro y hy
      by_cases e : y = v
      · subst e; simp
      · simp only [e, ite_false]
        exact e0 y ((List.mem_cons.mp hy).resolve_left e)

def reps (ns : List BLit) : List (BLit → Nat) := funs (fun _ => 0) [0,1] ns

theorem length_reps (ns : List BLit) : (reps ns).length = 2 ^ ns.length := by
  simp [reps, length_funs]

theorem reps_canon {E : BLit → Prop} {ns : List BLit} (nsneg : ∀ l ∈ ns, l.2 = false)
    (hns : ∀ l, E l → l.2 = false → l ∈ ns) {g : BLit → Nat} (hg : g ∈ reps ns) :
    Canon E g := by
  intro l hl
  have := funs_mem hg l
  constructor
  · intro pos
    have nl : l ∉ ns := fun h => by have := nsneg l h; simp_all
    exact this.2 nl
  · intro neg
    have := this.1 (hns l hl neg)
    simp at this; omega

theorem reps_cover {E : BLit → Prop} {ns : List BLit} (nsneg : ∀ l ∈ ns, l.2 = false)
    (hns : ∀ l, E l → l.2 = false → l ∈ ns)
    {ch : BLit → Nat} (c : Canon E ch) (hE : ∀ l ∈ ns, E l) :
    ∃ g ∈ reps ns, ∀ l, E l → g l = ch l := by
  obtain ⟨g, hg, e⟩ := funs_cover (dflt := fun _ => (0:Nat)) (as := [0,1]) ch ns (by
    intro y hy
    have := (c y (hE y hy)).2 (nsneg y hy)
    simp; omega)
  refine ⟨g, hg, fun l hl => ?_⟩
  by_cases h : l ∈ ns
  · exact e l h
  · rw [(funs_mem hg l).2 h]
    cases hs : l.2
    · exact absurd (hns l hl hs) h
    · exact ((c l hl).1 hs).symm

/-! ## One base resolution step, all representatives -/

theorem upd_eq {ch : BLit → Nat} {l0 : BLit} {c : Nat} : upd ch l0 c l0 = c := by simp [upd]
theorem upd_ne {ch : BLit → Nat} {l0 l : BLit} {c : Nat} (h : l ≠ l0) : upd ch l0 c l = ch l := by
  simp [upd, h]

theorem avoid_ne {E : BLit → Prop} {x : BV} (a : Avoid E x) {l : BLit} (h : E l) (σ : Bool) :
    l ≠ (x,σ) := by
  rintro rfl; exact a _ h rfl

/-- One representative of the resolvent. -/
theorem simOne {n s : Nat} (hs : 2 ≤ s) {q : List (Entry Lit)} (hq : VP n s q)
    {E1 E2 R : BLit → Prop} {x : BV}
    {P1 P2 Q : BV → Prop} (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    (hR : ∀ l, R l ↔ Un E1 E2 l) (hx : ¬ P1 x) (q1 : ∀ v, P1 v → Q v) (q2 : ∀ v, P2 v → Q v)
    (qx : Q x) (h1 : AV n s q P1 (Ins E1 (x,true))) (h2 : AV n s q P2 (Ins E2 (x,false)))
    {ch : BLit → Nat} (c : Canon R ch) :
    ∃ q', Ext n s q q' 7 ∧ EG (Gam n s Q) (DL (bOf s) ch R) ∈ q' := by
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
  obtain ⟨q', hq', m⟩ := one_repG (Γ := Gam n s Q) hs hq
    (Gam_mono (fun v h => q1 v (sPA v h))) (Gam_mono (fun v h => q2 v (sPP v h)))
    (Gam_mono (fun v h => q2 v (sPM v h))) Gam_FA
    (fun j hj hj0 D hD => rotL_img x j hj hj0 (fun h => hx (sPA x h)) (fun v h => q1 v (sPA v h))
      qx D hD)
    a1 a2 uq mA mP mM
  have eR : Un E1 E2 = R := funext fun l => propext (hR l).symm
  rw [LL_x (y := .x 0 0), eR] at m
  exact ⟨q', hq', m⟩

/-- **Simulation of one base resolution step**: all representatives of the resolvent. -/
theorem simStep {n s : Nat} (hs : 2 ≤ s) {p : List (Entry Lit)} (hp : VP n s p)
    {E1 E2 R : BLit → Prop} {x : BV}
    {P1 P2 Q : BV → Prop} (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    (hR : ∀ l, R l ↔ Un E1 E2 l) (hx : ¬ P1 x) (q1 : ∀ v, P1 v → Q v) (q2 : ∀ v, P2 v → Q v)
    (qx : Q x) (h1 : AV n s p P1 (Ins E1 (x,true))) (h2 : AV n s p P2 (Ins E2 (x,false)))
    (ns : List BLit) (nsneg : ∀ l ∈ ns, l.2 = false) (hns : ∀ l, R l → l.2 = false → l ∈ ns)
    (nsR : ∀ l ∈ ns, R l) :
    ∃ q, Ext n s p q (7 * 2 ^ ns.length) ∧ AV n s q Q R := by
  obtain ⟨q, hq, hall⟩ := foldExt 7 (fun g q => EG (Gam n s Q) (DL (bOf s) g R) ∈ q) p hp (reps ns)
    (fun g hg q hq pq => simOne hs hq a1 a2 uq hR hx q1 q2 qx (AV_mono h1 pq (fun _ x => x))
      (AV_mono h2 pq (fun _ x => x)) (reps_canon nsneg hns hg))
    (fun _ _ _ h hh => hh _ h)
  refine ⟨q, by rw [length_reps] at hq; exact hq, ?_⟩
  intro ch c
  obtain ⟨g, hg, e⟩ := reps_cover nsneg hns c nsR
  refine ⟨Q, fun _ x => x, ?_⟩
  have := hall g hg
  rwa [DL, LL_ch e] at this

/-! ## Inputs with local supports -/

theorem stripG {n s : Nat} {ch : BLit → Nat} {E : BLit → Prop} {Γ : Family Lit}
    (hF : Sub Γ (FA n s)) (units : ∀ v, padOK n (bOf s) s (uOf s) v → Γ (unitC v)) :
    ∀ (todo : List Var) (S : Var → Prop) (p : List (Entry Lit)), VP n s p →
    (∀ v, S v → v ∈ todo) → (∀ v ∈ todo, padOK n (bOf s) s (uOf s) v) →
    EG Γ (KK (bOf s) ch E S) ∈ p →
    ∃ q, Ext n s p q (2 * todo.length) ∧ EG Γ (KK (bOf s) ch E (fun _ => False)) ∈ q := by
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
    · have h1 := vg_input (C := unitC v) hp hF (units v pv)
      have h2 := vg_cut h1 (List.mem_cons_of_mem _ m) List.mem_cons_self (KK_pivot (E := E) hv)
        (fun _ x => x) (fun _ x => x) hF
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

theorem input_dataG {n s : Nat} {B : List BLit} (hB : B ∈ baseF n) {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < nvar (bOf s) l.2) (can : ∀ l ∈ B, l.2 = true → ch l = 0)
    {p : List (Entry Lit)} (hp : VP n s p) :
    ∃ q, Ext n s p q (1 + 2 * (B.length * (s + uOf s))) ∧
      EG (Gam n s (fun _ => False)) (DL (bOf s) ch (· ∈ B)) ∈ q := by
  have hF : Sub (Gam n s (fun _ => False)) (FA n s) := Gam_FA
  have h1 := vg_input (C := lift (bOf s) s (uOf s) B ch) hp hF
    (.inl ⟨B, hB, ch, vch, fun l hl e _ => can l hl e, rfl⟩)
  rw [lift_KK] at h1
  obtain ⟨q, hq, mq⟩ := stripG hF (fun v hv => .inr ⟨v, hv, rfl⟩) (padList s (uOf s) B ch) _ _ h1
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
  have e : KK (bOf s) ch (· ∈ B) (fun _ => False) = DL (bOf s) ch (· ∈ B) := by
    funext y; simp [KK, DL]
  rw [e] at mq
  refine ⟨q, (Ext.push h1).trans hq |> fun h => ⟨h.1, h.2.1, ?_⟩, mq⟩
  have := h.2.2; rw [length_padList] at this; omega

def negs (B : List BLit) : List BLit := B.filter (fun l => !l.2)

theorem mem_negs {B : List BLit} {l : BLit} : l ∈ negs B ↔ l ∈ B ∧ l.2 = false := by
  simp [negs]

/-- All representatives of an input clause. -/
theorem inputAV {n s : Nat} {B : List BLit} (hB : B ∈ baseF n)
    {p : List (Entry Lit)} (hp : VP n s p) :
    ∃ q, Ext n s p q ((1 + 2 * (B.length * (s + uOf s))) * 2 ^ (negs B).length) ∧
      AV n s q (fun _ => False) (· ∈ B) := by
  have hb := bOf_cases s
  have nsneg : ∀ l ∈ negs B, l.2 = false := fun l h => (mem_negs.mp h).2
  have hns : ∀ l, l ∈ B → l.2 = false → l ∈ negs B := fun l h e => mem_negs.mpr ⟨h, e⟩
  obtain ⟨q, hq, hall⟩ := foldExt (1 + 2 * (B.length * (s + uOf s)))
    (fun g q => EG (Gam n s (fun _ => False)) (DL (bOf s) g (· ∈ B)) ∈ q) p hp (reps (negs B))
    (fun g hg q hq _ => by
      have c := reps_canon (E := (· ∈ B)) nsneg hns hg
      exact input_dataG hB (fun l hl => by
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

end OneMore
