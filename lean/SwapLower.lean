import SwapFamily

/-!
# Family S, preliminary lower bound: `FS n` is hard for positive permutations of unbounded support

`allowPos σ` : `σ` maps positive literals to positive literals (no support limit).
`stableS` : every such `σ` that maps a clause of `FS n` to a clause of `FS n` fixes its
projection.  Reason: `σ` preserves the numbers of positive and of all literals of a clause;
for a main clause these are `p + 7ℓ` and `2|B| + 7ℓ` with data part `p ≤ 6`, so the label
`ℓ` (hence `B` and the variants of all non-swappable literals) is recovered, and the
variant of the unique swappable literal changes `p` by `2`.
The rest is `LowerBoundA`'s restriction argument (same seeds, cut, width game on `F_n`,
`hit_bound` for `b = 2`), with the translation of data literals adapted to `flip`.
-/

namespace OneMore
open StaticProjection

/-! ## Counting literals -/

theorem sub_len {α : Type} [DecidableEq α] :
    ∀ {L1 L2 : List α}, L1.Nodup → (∀ a ∈ L1, a ∈ L2) → L1.length ≤ L2.length
  | [], _, _, _ => by simp
  | a :: L1, L2, nd, sub => by
    rw [List.nodup_cons] at nd
    have ha : a ∈ L2 := sub a List.mem_cons_self
    have ih := sub_len (L1 := L1) (L2 := L2.erase a) nd.2 (fun b hb => by
      have hne : b ≠ a := fun e => nd.1 (e ▸ hb)
      exact (List.mem_erase_of_ne hne).mpr (sub b (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem ha] at ih
    have : 0 < L2.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

theorem nodup_filter' {α : Type} {p : α → Bool} {L : List α} (h : L.Nodup) :
    (L.filter p).Nodup :=
  List.Nodup.sublist List.filter_sublist h

theorem cnt_le {L1 L2 : List Lit} (f : Lit → Lit) (q : Bool → Bool)
    (fpos : ∀ y, (f y).2 = y.2) (n2 : L2.Nodup) (h : ∀ y ∈ L2, ∃ x ∈ L1, y = f x) :
    (L2.filter (fun y => q y.2)).length ≤ (L1.filter (fun y => q y.2)).length := by
  have := sub_len (nodup_filter' (p := fun y : Lit => q y.2) n2)
    (L2 := (L1.filter (fun y => q y.2)).map f) (by
    intro y hy
    rw [List.mem_filter] at hy
    obtain ⟨x, hx, rfl⟩ := h y hy.1
    have h2 : q (f x).2 = true := hy.2
    rw [fpos] at h2
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, h2⟩, rfl⟩)
  rwa [List.length_map] at this

theorem cnt_eq (σ : Perm baseCut) (pos : ∀ y, (σ.f y).2 = y.2) {L1 L2 : List Lit}
    (n1 : L1.Nodup) (n2 : L2.Nodup) (h : ∀ y, y ∈ L2 ↔ σ.g y ∈ L1) (q : Bool → Bool) :
    (L1.filter (fun y => q y.2)).length = (L2.filter (fun y => q y.2)).length := by
  have gpos : ∀ y, (σ.g y).2 = y.2 := fun y => by rw [← pos (σ.g y), σ.fg]
  apply Nat.le_antisymm
  · exact cnt_le σ.g q gpos n1
      (fun y hy => ⟨σ.f y, (h _).mpr (by rw [σ.gf]; exact hy), (σ.gf y).symm⟩)
  · exact cnt_le σ.f q pos n2 (fun y hy => ⟨σ.g y, (h y).mp hy, (σ.fg y).symm⟩)

theorem nodup_flatMap' {α β : Type} {f : α → List β} :
    ∀ {B : List α}, B.Nodup → (∀ l ∈ B, (f l).Nodup) →
    (∀ l1 ∈ B, ∀ l2 ∈ B, l1 ≠ l2 → ∀ y ∈ f l1, y ∉ f l2) → (B.flatMap f).Nodup
  | [], _, _, _ => by simp
  | a :: B, nd, h1, h2 => by
    rw [List.nodup_cons] at nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨h1 a List.mem_cons_self, nodup_flatMap' nd.2
      (fun l hl => h1 l (List.mem_cons_of_mem _ hl))
      (fun l1 h1' l2 h2' ne => h2 l1 (List.mem_cons_of_mem _ h1') l2
        (List.mem_cons_of_mem _ h2') ne), ?_⟩
    intro y hy z hz e
    subst e
    rw [List.mem_flatMap] at hz
    obtain ⟨l, hl, hy'⟩ := hz
    exact h2 a List.mem_cons_self l (List.mem_cons_of_mem _ hl) (fun e => nd.1 (e ▸ hl)) y hy hy'

theorem nodup_map_inj' {α β : Type} {f : α → β} (inj : ∀ a b, f a = f b → a = b) :
    ∀ {L : List α}, L.Nodup → (L.map f).Nodup
  | [], _ => by simp
  | a :: L, nd => by
    rw [List.nodup_cons] at nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_map_inj' inj nd.2⟩
    obtain ⟨b, hb, e⟩ := List.mem_map.mp h
    exact nd.1 (inj _ _ e ▸ hb)

theorem flatMap_congr' {α β : Type} {f g : α → List β} :
    ∀ {B : List α}, (∀ a ∈ B, f a = g a) → B.flatMap f = B.flatMap g
  | [], _ => rfl
  | a :: B, h => by
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      flatMap_congr' (fun b hb => h b (List.mem_cons_of_mem _ hb))]

theorem length_flatMap_two {α β : Type} {f : α → List β} (h : ∀ a, (f a).length = 2) :
    ∀ B : List α, (B.flatMap f).length = 2 * B.length
  | [] => rfl
  | a :: B => by
    rw [List.flatMap_cons, List.length_append, h a, length_flatMap_two h B, List.length_cons]
    omega

theorem filter_flatMap_len {α β : Type} {f : α → List β} (p : β → Bool) :
    ∀ B : List α, ((B.flatMap f).filter p).length = (B.map fun a => ((f a).filter p).length).sum
  | [] => rfl
  | a :: B => by
    rw [List.flatMap_cons, List.filter_append, List.length_append, filter_flatMap_len p B]
    simp

/-! ## Facts about base clauses -/

theorem baseF_nodup {n : Nat} {B : List BLit} (hB : B ∈ baseF n) : B.Nodup := by
  rcases mem_baseF.mp hB with ⟨i,j,_,_,ne,rfl⟩ | ⟨i,j,k,_,_,_,a,b,c,rfl⟩ | ⟨i,t,_,t1,_,rfl⟩
  · simp [antisym]; omega
  · simp [transC]; omega
  · unfold chainC
    have := pv_ne (i := i) t1
    split <;> split <;> simp <;> omega

theorem swp_unique {n : Nat} {B : List BLit} (hB : B ∈ baseF n) {l1 l2 : BLit}
    (h1 : l1 ∈ B) (h2 : l2 ∈ B) (s1 : swp l1 = true) (s2 : swp l2 = true) : l1 = l2 := by
  have key : ∀ l ∈ B, swp l = true → ∀ l' ∈ B, swp l' = true → l = l' := by
    rcases mem_baseF.mp hB with ⟨i,j,_,_,_,rfl⟩ | ⟨i,j,k,_,_,_,_,_,_,rfl⟩ | ⟨i,t,_,_,_,rfl⟩
    · intro l hl s; simp [antisym] at hl; rcases hl with rfl | rfl <;> simp [swp] at s
    · intro l hl s l' hl' s'
      simp [transC] at hl hl'
      rcases hl with rfl | rfl | rfl <;> rcases hl' with rfl | rfl | rfl <;> simp_all [swp]
    · intro l hl s l' hl' s'
      rcases mem_chainC hl with ⟨rfl,_⟩ | rfl | ⟨rfl,_⟩ <;>
        rcases mem_chainC hl' with ⟨rfl,_⟩ | rfl | ⟨rfl,_⟩ <;> simp_all [swp, isX]
  exact key l1 h1 s1 l2 h2 s2

/-! ## The list form of the clauses -/

theorem gl_nodup (σ : Bool) (j : Nat) (v : BV) : (gl σ j v).Nodup := by simp [gl]

theorem mainList_nodup {n : Nat} {B : List BLit} (hB : B ∈ baseF n) (ch : BLit → Nat) :
    (mainList n B ch).Nodup := by
  unfold mainList
  rw [List.nodup_append]
  refine ⟨?_, ?_, ?_⟩
  · refine nodup_flatMap' (baseF_nodup hB) (fun l _ => gl_nodup _ _ _) ?_
    intro l1 h1 l2 h2 ne y hy hy'
    obtain ⟨k1, e1⟩ := data_of_mem_gl hy
    obtain ⟨k2, e2⟩ := data_of_mem_gl hy'
    rw [e1] at e2
    injection e2 with e3
    exact ne (baseF_uniq hB h1 h2 e3)
  · exact nodup_map_inj' (fun a b e => by simp [padV] at e; exact e) List.nodup_range
  · intro a ha b hb e
    subst e
    obtain ⟨k, e1⟩ := data_of_mem_gl (List.mem_flatMap.mp ha).choose_spec.2
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp hb
    simp [padV] at e1

theorem length_dataList (B : List BLit) (ch : BLit → Nat) : (dataList B ch).length = 2 * B.length :=
  length_flatMap_two (fun _ => by simp [gl]) B

def posg (σ : Bool) (j : Nat) : Nat := ((gl σ j (.x 0 0)).filter (fun y => y.2)).length

theorem gl_pos (σ : Bool) (j : Nat) (v : BV) :
    ((gl σ j v).filter (fun y => y.2)).length = posg σ j := by
  cases σ <;> cases h0 : (j == 0) <;> cases h1 : (j == 1) <;> simp [posg, gl, h0, h1]

theorem posg_false {j : Nat} (hj : j < 2) : posg false j = if j = 0 then 2 else 0 := by
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> rfl

theorem pos_mainList (n : Nat) (B : List BLit) (ch : BLit → Nat) :
    ((mainList n B ch).filter (fun y => y.2)).length =
      (B.map fun l => posg (flip l).2 (ch l)).sum + 7 * label n B ch := by
  unfold mainList
  rw [List.filter_append, List.length_append, dataList, filter_flatMap_len]
  have e : ((List.range (7 * label n B ch)).map fun m => (padV m, true)).filter (fun y => y.2) =
      (List.range (7 * label n B ch)).map fun m => (padV m, true) := by
    rw [List.filter_eq_self]; intro a ha; obtain ⟨m, _, rfl⟩ := List.mem_map.mp ha; rfl
  rw [e, List.length_map, List.length_range]
  congr 1
  congr 1
  exact List.map_congr_left (fun l _ => gl_pos _ _ _)

theorem all_mainList (n : Nat) (B : List BLit) (ch : BLit → Nat) :
    ((mainList n B ch).filter (fun _ => true)).length = 2 * B.length + 7 * label n B ch := by
  rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  simp [mainList, length_dataList]

theorem pos_data_le {n : Nat} {B : List BLit} (hB : B ∈ baseF n) (ch : BLit → Nat) :
    (B.map fun l => posg (flip l).2 (ch l)).sum ≤ 6 := by
  have h1 := List.length_filter_le (fun y : Lit => y.2) (dataList B ch)
  rw [dataList, filter_flatMap_len, length_flatMap_two (fun _ => by simp [gl])] at h1
  have := (baseF_len hB).1
  have e : (B.map fun l => ((gl (flip l).2 (ch l) l.1).filter (fun y => y.2)).length) =
      (B.map fun l => posg (flip l).2 (ch l)) := List.map_congr_left (fun l _ => gl_pos _ _ _)
  rw [e] at h1
  omega

theorem sum_split {B : List BLit} {f g : BLit → Nat} {l0 : BLit} (nd : B.Nodup) (h0 : l0 ∈ B)
    (h : ∀ l ∈ B, l ≠ l0 → f l = g l) (e : (B.map f).sum = (B.map g).sum) : f l0 = g l0 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h0
  rw [List.nodup_append] at nd
  have ns : l0 ∉ s := fun hs => nd.2.2 l0 hs l0 List.mem_cons_self rfl
  have nt : l0 ∉ t := (List.nodup_cons.mp nd.2.1).1
  have es : s.map f = s.map g := List.map_congr_left (fun l hl =>
    h l (List.mem_append_left _ hl) (fun e => ns (e ▸ hl)))
  have et : t.map f = t.map g := List.map_congr_left (fun l hl =>
    h l (List.mem_append_right _ (List.mem_cons_of_mem _ hl)) (fun e => nt (e ▸ hl)))
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, es, et] at e
  omega

theorem mainS_congr {n : Nat} {B : List BLit} {ch1 ch2 : BLit → Nat}
    (h : ∀ l ∈ B, ch1 l = ch2 l) : mainS n B ch1 = mainS n B ch2 := by
  have e1 : dataList B ch1 = dataList B ch2 := flatMap_congr' (fun l hl => by rw [h l hl])
  have e2 : vals B ch1 = vals B ch2 := List.map_congr_left (fun l hl => by rw [h l hl])
  unfold mainS mainList label
  rw [e1, e2]

theorem unit_list (y : Var) : unitC y = fun z => z ∈ [(y, false)] := by
  funext z; simp [unitC]

/-! ## Stability against all positive permutations -/

def allowPos (σ : Perm baseCut) : Prop := ∀ y, (σ.f y).2 = y.2

theorem project_unit (m : Nat) : project baseCut (unitC (padV m)) = empty := by
  funext y; simp [project, unitC, baseCut, empty]; intro h e; subst e; exact h

theorem stableS (n : Nat) : Stable (d := baseCut) (FS n) allowPos := by
  intro σ pos C hC hC'
  -- list forms
  have memEq : ∀ (L1 L2 : List Lit), (C = fun y => y ∈ L1) →
      (rename σ C = fun y => y ∈ L2) → ∀ y, y ∈ L2 ↔ σ.g y ∈ L1 := by
    intro L1 L2 e1 e2 y
    have := congrFun e2 y
    simp only [rename] at this
    rw [← this, e1]
  rcases hC with ⟨B1,hB1,ch1,v1,rfl⟩ | ⟨m1,_,rfl⟩ <;>
    rcases hC' with ⟨B2,hB2,ch2,v2,e⟩ | ⟨m2,_,e⟩
  · have mem := memEq (mainList n B1 ch1) (mainList n B2 ch2) rfl e
    have cp := cnt_eq σ pos (mainList_nodup hB1 ch1) (mainList_nodup hB2 ch2) mem (fun b => b)
    rw [pos_mainList, pos_mainList] at cp
    have d1 := pos_data_le hB1 ch1
    have d2 := pos_data_le hB2 ch2
    have hl : label n B1 ch1 = label n B2 ch2 := by omega
    have hd : (B1.map fun l => posg (flip l).2 (ch1 l)).sum =
        (B2.map fun l => posg (flip l).2 (ch2 l)).sum := by omega
    have key := idxOf_inj' (mem_labelList hB1 v1) (mem_labelList hB2 v2) (by unfold label at hl; exact hl)
    simp only [Prod.mk.injEq] at key
    obtain ⟨rfl, hv⟩ := key
    have ns : ∀ l ∈ B1, swp l = false → ch1 l = ch2 l := by
      intro l hl hs
      have := (List.map_inj_left.mp hv) l hl
      simpa [hs] using this
    have all : ∀ l ∈ B1, ch1 l = ch2 l := by
      intro l0 h0
      cases hs : swp l0
      · exact ns l0 h0 hs
      · have hf : (flip l0).2 = false := by
          simp only [swp, Bool.and_eq_true] at hs
          simp [flip, hs.1, hs.2]
        have := sum_split (baseF_nodup hB1) h0 (fun l hl ne => by
          cases hs' : swp l
          · rw [ns l hl hs']
          · exact absurd (swp_unique hB1 hl h0 hs' hs) ne) hd
        simp only [hf] at this
        rw [posg_false (v1 l0 h0), posg_false (v2 l0 h0)] at this
        have a1 := v1 l0 h0; have a2 := v2 l0 h0
        by_cases b1 : ch1 l0 = 0 <;> by_cases b2 : ch2 l0 = 0 <;> simp [b1, b2] at this <;> omega
    rw [e, mainS_congr all]
  · have mem := memEq (mainList n B1 ch1) [(padV m2, false)] rfl (by rw [e, unit_list])
    have ct := cnt_eq σ pos (mainList_nodup hB1 ch1) (by simp) mem (fun _ => true)
    rw [all_mainList] at ct
    simp at ct; omega
  · have mem := memEq [(padV m1, false)] (mainList n B2 ch2) (unit_list _) e
    have ct := cnt_eq σ pos (by simp) (mainList_nodup hB2 ch2) mem (fun _ => true)
    rw [all_mainList] at ct
    simp at ct; omega
  · rw [e, project_unit, project_unit]

/-! ## The restriction game -/

def transS (ρ : Seed) : Lit → BLit
  | (.data v _, τ) => flip (v, τ == (ρ v).2)
  | _ => (.x 0 0, true)

def canS (n : Nat) (ρ : Seed) (A : Clause Lit) : Prop :=
  (∀ x, A x → isLive n 2 ρ x.1) ∧ canB n (fun l => ∃ x, A x ∧ transS ρ x = l)

def gameS (n : Nat) (hn : 3 ≤ n) (ρ : Seed) :
    Obstruction (trialCut n 2 ρ) (restricted baseCut (FS n)) where
  small := smallT (n/2)
  can := canS n ρ
  root := ⟨fun _ h => h.elim, canB_mono (fun _ ⟨_,h,_⟩ => h.elim) (canB_empty n)⟩
  forget := by
    intro A B sub ⟨h1,h2⟩
    exact ⟨fun x hx => h1 x (sub x hx), canB_mono (fun l ⟨x,hx,e⟩ => ⟨x,sub x hx,e⟩) h2⟩
  avoid := by
    intro C ⟨A0, hA0, act0, hC⟩ act ⟨_, can⟩
    subst hC
    rcases hA0 with ⟨B,hB,ch,vch,rfl⟩ | ⟨m,_,rfl⟩
    · apply baseF_avoid hn hB
      refine canB_mono ?_ can
      intro l hl
      have ok := baseF_okV hB hl
      have H : ∀ k (τ' : Bool), gadB 2 (flip l).2 (ch l) k τ' = true →
          (k = live 2 ρ l.1 ∨ τ' ≠ (ρ l.1).2) := by
        intro k τ' hg
        have mem : project baseCut (mainS n B ch) (.data l.1 k, τ') := by
          rw [project_main vch, DLS_data]; exact ⟨l, hl, rfl, hg⟩
        have := act _ mem
        by_cases e : k = live 2 ρ l.1
        · exact .inl e
        · right; intro e2; exact this ⟨fun h => e h.2, e2⟩
      have gl' := gad_live 0 (by omega) (flip l).2 (by cases (flip l).2 <;> simp) (ch l)
        (by simp only [nvar]; split <;> exact vch l hl)
        (live 2 ρ l.1) (Nat.mod_lt _ (by omega))
        (ρ l.1).2 (by cases (ρ l.1).2 <;> simp) (by
          intro k _
          exact ⟨H k true, H k false⟩)
      obtain ⟨τ, g1, g2⟩ : ∃ τ : Bool, gadB 2 (flip l).2 (ch l) (live 2 ρ l.1) τ = true ∧
          (τ == (ρ l.1).2) = (flip l).2 := by
        rcases gl' with g | g
        · exact ⟨true, g⟩
        · exact ⟨false, g⟩
      have mem : project baseCut (mainS n B ch) (.data l.1 (live 2 ρ l.1), τ) := by
        rw [project_main vch, DLS_data]; exact ⟨l, hl, rfl, g1⟩
      refine ⟨(.data l.1 (live 2 ρ l.1), τ), ⟨⟨ok, rfl⟩, mem⟩, ?_⟩
      show flip (l.1, τ == (ρ l.1).2) = l
      rw [g2]
      exact flip_flip l
    · exfalso
      apply act0 (padV m, false) rfl
      exact ⟨by simp [isData, padV], rfl⟩
  answer := by
    intro A small ⟨keepA, can⟩ p kp
    rcases p with ⟨y,τ⟩
    cases y with
    | lpad => exact kp.elim
    | vpad => exact kp.elim
    | data v k =>
      obtain ⟨okv, hk⟩ := kp
      have sm : smallB (n/2) (fun l => ∃ x, A x ∧ transS ρ x = l) := by
        obtain ⟨S,hS,cov⟩ := small
        refine ⟨S,hS,?_⟩
        rintro l ⟨⟨y',τ'⟩,hx,rfl⟩
        obtain ⟨v',k',rfl,hv'⟩ := cov y' τ' hx
        exact hv'
      have key : ∀ q : Lit, isLive n 2 ρ q.1 →
          canB n (addLit (fun l => ∃ x, A x ∧ transS ρ x = l) (transS ρ q)) →
          canS n ρ (extend A q) := by
        intro q lq h
        refine ⟨?_, canB_mono ?_ h⟩
        · rintro x (hx | rfl)
          · exact keepA x hx
          · exact lq
        · rintro l ⟨x,(hx | rfl),rfl⟩
          · exact .inl ⟨x,hx,rfl⟩
          · exact .inr rfl
      have lp : isLive n 2 ρ (Var.data v k) := ⟨okv, hk⟩
      have tp : transS ρ (.data v k, τ) = (v, xor (τ == (ρ v).2) (isX v)) := rfl
      have tn : transS ρ ((trialCut n 2 ρ).neg (.data v k, τ)) =
          (v, !(xor (τ == (ρ v).2) (isX v))) := by
        show flip (v, (!τ) == (ρ v).2) = _
        simp only [flip]; cases τ <;> cases (ρ v).2 <;> cases isX v <;> rfl
      rcases extendB (by omega) sm can v okv with h | h <;>
        cases hc : xor (τ == (ρ v).2) (isX v)
      · right; apply key _ lp; rw [tn, hc]; exact h
      · left; apply key _ lp; rw [tp, hc]; exact h
      · left; apply key _ lp; rw [tp, hc]; exact h
      · right; apply key _ lp; rw [tn, hc]; exact h

def mkTrialS (n : Nat) (hn : 3 ≤ n) (ρ : Seed) : Trial baseCut (restricted baseCut (FS n)) where
  cut := trialCut n 2 ρ
  same := rfl
  game := gameS n hn ρ

open scoped Classical in
theorem hit_boundS (n : Nat) (hn : 3 ≤ n) (C : Clause Lit) :
    4 ^ (n/2) * mass (fun t => hit t C)
      ((funs (fun _ => (0,true)) (allα 2) (allBV n)).map (mkTrialS n hn)) ≤
    3 ^ (n/2) * 4 ^ (allBV n).length := by
  have h := hit_bound n 2 hn (Nat.le_refl 2) C
  rw [mass_map] at h ⊢
  have e : (fun x => hit (mkTrial n 2 hn (Nat.le_refl 2) x) C) = (fun x => hit (mkTrialS n hn x) C) :=
    rfl
  rw [e] at h
  exact h

/-- **Family S, preliminary lower bound.** Every refutation of `FS n` in the static local symmetry system
with positive permutations of unbounded support has `4^⌊n/2⌋ ≤ 3^⌊n/2⌋ · lines`. -/
theorem lowerS (n : Nat) (hn : 3 ≤ n) {p : List (Entry Lit)}
    (proof : Valid baseCut (FS n) allowPos p) (refutation : ∃ e ∈ p, e.out = empty) :
    4 ^ (n/2) ≤ 3 ^ (n/2) * p.length := by
  let seeds := (funs (fun _ => (0,true)) (allα 2) (allBV n)).map (mkTrialS n hn)
  have h := static_size_bound (stableS n) proof refutation seeds (4 ^ (n/2))
    (3 ^ (n/2) * 4 ^ (allBV n).length) (hit_boundS n hn)
  have len : seeds.length = 4 ^ (allBV n).length := by
    simp [seeds, length_funs, length_allα]
  rw [len] at h
  have pos : 0 < 4 ^ (allBV n).length := Nat.pow_pos (by omega)
  have : 4 ^ (n/2) * 4 ^ (allBV n).length ≤ (3 ^ (n/2) * p.length) * 4 ^ (allBV n).length := by
    calc _ ≤ _ := h
      _ = _ := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_right this pos

end OneMore
