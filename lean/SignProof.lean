import SignMove

/- Simulating a base resolution step. The three ordinary cuts use both
   representatives of each parent. Only a positive comparison may need a
   copy. The sets P record eliminated variables as in the local support proof.
   Here every representative uses the entire family. -/
namespace SignHierarchy
open OneMore StaticProjection Review

abbrev VP (n s : Nat) (p : List (Entry Lit)) : Prop :=
  Tracked true baseCut (input n s) (allow s) p

def Ext (n s : Nat) (p q : List (Entry Lit)) (k : Nat) : Prop :=
  VP n s q ∧ (∀ e ∈ p, e ∈ q) ∧ q.length ≤ p.length + k

theorem Ext.trans {n s : Nat} {p q r : List (Entry Lit)} {k l : Nat}
    (h1 : Ext n s p q k) (h2 : Ext n s q r l) : Ext n s p r (k + l) :=
  ⟨h2.1, fun e he => h2.2.1 e (h1.2.1 e he), by have := h1.2.2; have := h2.2.2; omega⟩

theorem Ext.push {n s : Nat} {p : List (Entry Lit)} {e : Entry Lit} (h : VP n s (e :: p)) :
    Ext n s p (e :: p) 1 :=
  ⟨h, fun _ x => List.mem_cons_of_mem _ x, by simp⟩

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

def src (n r : Nat) (_ : BV → Prop) := input n r

theorem srcMono {n r : Nat} {P Q : BV → Prop} (_ : ∀ v, P v → Q v) :
    Sub (src n r P) (src n r Q) := fun _ h => h

theorem srcIn {n r : Nat} {P : BV → Prop} : Sub (src n r P) (input n r) := fun _ h => h

def AV (n s : Nat) (p : List (Entry Lit)) (P : BV → Prop) (E : BLit → Prop) : Prop :=
  ∀ ch, CanonS E ch → ∃ P' : BV → Prop, (∀ v, P' v → P v) ∧ EG (src n s P') (DL 2 ch E) ∈ p

theorem AV_mono {n s : Nat} {p q : List (Entry Lit)} {P Q : BV → Prop} {E : BLit → Prop}
    (h : AV n s p P E) (pq : ∀ e ∈ p, e ∈ q) (PQ : ∀ v, P v → Q v) : AV n s q Q E := by
  intro ch c
  obtain ⟨P', h1, h2⟩ := h ch c
  exact ⟨P', fun v hv => PQ v (h1 v hv), pq _ h2⟩

theorem AV_congr {n s : Nat} {p : List (Entry Lit)} {P : BV → Prop} {E E' : BLit → Prop}
    (h : AV n s p P E) (e : ∀ l, E l ↔ E' l) : AV n s p P E' := by
  have : E = E' := funext fun l => propext (e l)
  exact this ▸ h

theorem vg_input {n s : Nat} {p : List (Entry Lit)} {Γ : Family Lit} {C : Clause Lit}
    (hp : VP n s p) (hF : Sub Γ (input n s)) (h : Γ C) : VP n s (EG Γ C :: p) :=
  .push hp (.input C _ h hF)

theorem vg_cut {n s : Nat} {p : List (Entry Lit)} {Γ1 Γ2 Γ : Family Lit} {C1 C2 : Clause Lit}
    {q : Lit} (hp : VP n s p) (h1 : EG Γ1 C1 ∈ p) (h2 : EG Γ2 C2 ∈ p)
    (pv : Pivot baseCut C1 C2 q) (s1 : Sub Γ1 Γ) (s2 : Sub Γ2 Γ) (hF : Sub Γ (input n s)) :
    VP n s (EG Γ (resolve baseCut C1 C2 q) :: p) :=
  .push hp (.cut _ _ q _ h1 h2 pv s1 s2 hF)

theorem vg_copy {n s : Nat} {p : List (Entry Lit)} {C : Clause Lit} {x : BV}
    (hp : VP n s p) (h : EG (input n s) C ∈ p) (ix : isX x = true) :
    VP n s (EG (input n s) (rename (move s x) C) :: p) :=
  .push hp (.copy _ _ _ h (move_allow s x)
    (by rw [onto ix]; exact fun _ a => a) (fun _ a => a) (fun _ a => a)
    (fun _ => ⟨rfl,onto ix,rfl⟩))

theorem stepG_cut {n s : Nat} {ch : BLit → Nat} {p : List (Entry Lit)} (hp : VP n s p)
    {Γ1 Γ2 Γ : Family Lit} (s1 : Sub Γ1 Γ) (s2 : Sub Γ2 Γ) (hF : Sub Γ (input n s))
    {E1 E2 Er : BLit → Prop} {x : BV} {G1 G2 Gr : Nat → Bool → Bool}
    (m1 : EG Γ1 (LL 2 ch E1 x G1) ∈ p) (m2 : EG Γ2 (LL 2 ch E2 x G2) ∈ p)
    (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2)) (hEr : ∀ l, Un E1 E2 l ↔ Er l)
    {k0 : Nat} {τ0 : Bool} (hk0 : k0 < 2) (g1 : G1 k0 τ0 = true) (g2 : G2 k0 (!τ0) = true)
    (gu : ∀ k, k < 2 → ∀ τ, G1 k τ = true → G2 k (!τ) = true → k = k0 ∧ τ = τ0)
    (gr : ∀ k, k < 2 → ∀ τ, comb G1 G2 k0 τ0 k τ = Gr k τ) :
    VP n s (EG Γ (LL 2 ch Er x Gr) :: p) := by
  have h := vg_cut hp m1 m2 (LL_pivot (.inl rfl) a1 a2 uq hk0 g1 g2 gu) s1 s2 hF
  rw [LL_resolve a1 a2, LL_congr hEr gr] at h
  exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Two-bit script: three resolutions. -/
theorem one_rep2G {n s : Nat} {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : VP n s p) {ΓA ΓB ΓM ΓD Γ : Family Lit}
    {A B : BLit → Prop} {x : BV}
    (sA : Sub ΓA Γ) (sB : Sub ΓB Γ) (sM : Sub ΓM Γ) (sD : Sub ΓD Γ) (hF : Sub Γ (input n s))
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : EG ΓA (LL 2 ch A x (Dg 2 0)) ∈ p)
    (mD : EG ΓD (LL 2 ch A x (Dg 2 1)) ∈ p)
    (mP : EG ΓB (LL 2 ch B x (Np 2)) ∈ p)
    (mM : EG ΓM (LL 2 ch B x (Nm 2)) ∈ p) :
    ∃ q, Ext n s p q 3 ∧ EG Γ (LL 2 ch (Un A B) x emptyG) ∈ q := by
  have uqBA : Uniq (Un B A) := fun l1 l2 h1 h2 e =>
    uq l1 l2 (h1.elim .inr .inl) (h2.elim .inr .inl) e
  have aU : Avoid (Un B A) x := fun l h => h.elim (aB l) (aA l)
  have rf : Sub Γ Γ := fun _ x => x
  have s2 := stepG_cut (Gr := fun k τ => k == 0 && τ) (Er := Un B A) hp sB sA hF
    mP mA aB aA uqBA (fun _ => Iff.rfl)
    (k0 := 1) (τ0 := true) (by omega)
    (by decide) (by decide) (by decide)
    (by decide)
  have s3 := stepG_cut (Gr := fun k τ => k == 0 && !τ) (Er := Un B A) s2 sM sD hF
    (List.mem_cons_of_mem _ mM)
    (List.mem_cons_of_mem _ mD)
    aB aA uqBA (fun _ => Iff.rfl)
    (k0 := 1) (τ0 := false) (by omega)
    (by decide) (by decide) (by decide)
    (by decide)
  have s4 := stepG_cut (Gr := emptyG) (Er := Un A B) s3 rf rf hF
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    aU aU (fun l1 l2 h1 h2 e => uqBA l1 l2 (h1.elim id id) (h2.elim id id) e)
    (fun l => ⟨fun h => h.elim (fun h => h.elim .inr .inl) (fun h => h.elim .inr .inl),
      fun h => .inl (h.elim .inr .inl)⟩)
    (k0 := 0) (τ0 := true) (by omega)
    (by decide) (by decide) (by decide)
    (by decide)
  exact ⟨_, (Ext.push s2).trans ((Ext.push s3).trans (Ext.push s4)),
    List.mem_cons_self⟩

theorem simOne {n s : Nat} {q : List (Entry Lit)} (hq : VP n s q)
    {E1 E2 R : BLit → Prop} {x : BV}
    {P1 P2 Q : BV → Prop} (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    (hR : ∀ l, R l ↔ Un E1 E2 l) (_hx : ¬ P1 x) (q1 : ∀ v, P1 v → Q v) (q2 : ∀ v, P2 v → Q v)
    (_qx : Q x) (h1 : AV n s q P1 (Ins E1 (x,true))) (h2 : AV n s q P2 (Ins E2 (x,false)))
    {ch : BLit → Nat} (c : CanonS R ch) :
    ∃ q', Ext n s q q' 4 ∧ EG (src n s Q) (DL 2 ch R) ∈ q' := by
  have hb : (2 : Nat) = 2 ∨ 2 = 3 := .inl rfl
  have cE1 : ∀ l, E1 l → (swp l = true → ch l = 0) ∧ ch l < 2 :=
    fun l h => c l ((hR l).mpr (.inl h))
  have cE2 : ∀ l, E2 l → (swp l = true → ch l = 0) ∧ ch l < 2 :=
    fun l h => c l ((hR l).mpr (.inr h))
  -- positive parent, canonical variant 0
  obtain ⟨PA, sPA, mA⟩ := h1 (upd ch (x,true) 0) (by
    rintro l (h | rfl)
    · rw [upd_ne (avoid_ne a1 h true)]; exact cE1 l h
    · simp [upd,swp])
  rw [DL_ins hb a1 (by rw [upd_eq]; simp [nvar]), upd_eq,
    LL_ch (fun l h => upd_ne (avoid_ne a1 h true))] at mA
  obtain ⟨PP, sPP, mP⟩ := h2 (upd ch (x,false) 0) (by
    rintro l (h | rfl)
    · rw [upd_ne (avoid_ne a2 h false)]; exact cE2 l h
    · simp [upd,swp])
  rw [DL_ins hb a2 (by rw [upd_eq]; simp [nvar]), upd_eq,
    LL_ch (fun l h => upd_ne (avoid_ne a2 h false))] at mP
  obtain ⟨PM, sPM, mM⟩ := h2 (upd ch (x,false) 1) (by
    rintro l (h | rfl)
    · rw [upd_ne (avoid_ne a2 h false)]; exact cE2 l h
    · simp [upd,swp])
  rw [DL_ins hb a2 (by rw [upd_eq]; simp [nvar]), upd_eq,
    LL_ch (fun l h => upd_ne (avoid_ne a2 h false))] at mM
  have sa : ∀ v, PA v → Q v := fun v h => q1 v (sPA v h)
  have both : ∃ t, Ext n s q t 1 ∧ ∃ Γ, Sub Γ (src n s Q) ∧
      EG Γ (LL 2 ch E1 x (Dg 2 1)) ∈ t := by
    by_cases ix : isX x = true
    · have u := vg_copy hq mA ix
      erw [move_LL (r := s) (ch := ch) a1] at u
      exact ⟨_,Ext.push u,_,fun _ h => h,List.mem_cons_self⟩
    · obtain ⟨PD, sPD, mD⟩ := h1 (upd ch (x,true) 1) (by
        rintro l (h | rfl)
        · rw [upd_ne (avoid_ne a1 h true)]; exact cE1 l h
        · simp [upd,swp,ix])
      rw [DL_ins hb a1 (by rw [upd_eq]; simp [nvar]), upd_eq,
        LL_ch (fun l h => upd_ne (avoid_ne a1 h true))] at mD
      exact ⟨q,(Ext.refl hq).mono (by decide),_,srcMono (fun v h => q1 v (sPD v h)),mD⟩
  obtain ⟨t,ht,Γ,sD,mD⟩ := both
  obtain ⟨q', hq', m⟩ := one_rep2G (Γ := src n s Q) ht.1
    (srcMono sa) (srcMono (fun v h => q2 v (sPP v h)))
    (srcMono (fun v h => q2 v (sPM v h))) sD srcIn a1 a2 uq
    (ht.2.1 _ mA) mD (ht.2.1 _ mP) (ht.2.1 _ mM)
  have eR : Un E1 E2 = R := funext fun l => propext (hR l).symm
  rw [LL_x (y := .x 0 0), eR] at m
  exact ⟨q', ht.trans hq', m⟩

/-- **Simulation of one base resolution step**: all representatives of the resolvent. -/
theorem simStep {n s : Nat} {p : List (Entry Lit)} (hp : VP n s p)
    {E1 E2 R : BLit → Prop} {x : BV}
    {P1 P2 Q : BV → Prop} (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2))
    (hR : ∀ l, R l ↔ Un E1 E2 l) (hx : ¬ P1 x) (q1 : ∀ v, P1 v → Q v) (q2 : ∀ v, P2 v → Q v)
    (qx : Q x) (h1 : AV n s p P1 (Ins E1 (x,true))) (h2 : AV n s p P2 (Ins E2 (x,false)))
    (ns : List BLit) (nsfree : ∀ l ∈ ns, swp l = false) (hns : ∀ l, R l → swp l = false → l ∈ ns)
    (nsR : ∀ l ∈ ns, R l) :
    ∃ q, Ext n s p q (4 * 2 ^ ns.length) ∧ AV n s q Q R := by
  obtain ⟨q, hq, hall⟩ := foldExt 4 (fun g q => EG (src n s Q) (DL 2 g R) ∈ q) p hp (reps ns)
    (fun g hg q hq pq => simOne hq a1 a2 uq hR hx q1 q2 qx (AV_mono h1 pq (fun _ x => x))
      (AV_mono h2 pq (fun _ x => x)) (reps_canonS nsfree hns hg))
    (fun _ _ _ h hh => hh _ h)
  refine ⟨q, by rw [length_reps] at hq; exact hq, ?_⟩
  intro ch c
  obtain ⟨g, hg, e⟩ := reps_coverS nsfree hns c nsR
  refine ⟨Q, fun _ x => x, ?_⟩
  have := hall g hg
  rwa [DL, LL_ch e] at this

end SignHierarchy
