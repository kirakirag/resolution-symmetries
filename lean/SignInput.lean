import SignProof

namespace SignHierarchy
open OneMore StaticProjection Review

def pin (z : Lit) : Clause Lit := fun y => y = baseCut.neg z

def whole (a b : List Lit) : Clause Lit := fun y => y ∈ a ++ b

theorem strip {n r : Nat} {Γ : Family Lit} (b : Sub Γ (input n r)) (a : List Lit) :
    ∀ (ls : List Lit), (a ++ ls).Nodup → (∀ z ∈ ls, Γ (pin z)) →
    ∀ p : List (Entry Lit), VP n r p → EG Γ (whole a ls) ∈ p →
    ∃ q, Ext n r p q (2 * ls.length) ∧ EG Γ (whole a []) ∈ q := by
  intro ls
  induction ls with
  | nil => exact fun _ _ p hp h => ⟨p,Ext.refl hp,h⟩
  | cons z zs ih =>
    intro nd ok p hp m
    have pivot : Pivot baseCut (whole a (z::zs)) (pin z) z := by
      refine ⟨List.mem_append_right _ List.mem_cons_self,rfl,?_⟩
      intro y _ h
      simpa only [pin,baseCut.inv] using congrArg baseCut.neg
        (show baseCut.neg y = baseCut.neg z from h)
    have h1 := vg_input hp b (ok z List.mem_cons_self)
    have h2 := vg_cut h1 (List.mem_cons_of_mem _ m) List.mem_cons_self pivot
      (fun _ x => x) (fun _ x => x) b
    rw [List.nodup_append,List.nodup_cons] at nd
    have fresh : z ∉ a := fun e => nd.2.2 z e z List.mem_cons_self rfl
    have e : resolve baseCut (whole a (z::zs)) (pin z) z = whole a zs := by
      funext y
      by_cases ey : y = z
      · simp [whole,pin,resolve,ey,fresh,nd.2.1.1]
      · simp [whole,pin,resolve,ey]
    rw [e] at h2
    have nd' : (a ++ zs).Nodup := List.nodup_append.mpr
      ⟨nd.1,nd.2.1.2,fun x u y v => nd.2.2 x u y (List.mem_cons_of_mem _ v)⟩
    obtain ⟨q,hq,out⟩ := ih nd' (fun y u => ok y (List.mem_cons_of_mem _ u))
      _ h2 List.mem_cons_self
    exact ⟨_,(((Ext.push h1).trans (Ext.push h2)).trans hq).mono (by simp; omega),out⟩


def group (a : List Lit) (v : BV) (t : Bool) (k : Nat) : Clause Lit :=
  fun y => y ∈ a ∨ ∃ i, i < k ∧ y = guardLit v t i

theorem absent {B : List BLit} {ch : BLit → Nat} {v : BV} {t : Bool} {i : Nat} :
    guardLit v t i ∉ data B ch := by
  intro h
  obtain ⟨_,_,_,e⟩ := Dmem h
  cases e

theorem compress {n r : Nat} {B : List BLit} {ch : BLit → Nat}
    {v : BV} (hv : v ∈ allBV n) (t : Bool) :
    ∀ k, k < r → ∀ p : List (Entry Lit), VP n r p →
    EG (input n r) (group (data B ch) v t (k+1)) ∈ p →
    ∃ q, Ext n r p q (2*k) ∧ EG (input n r) (group (data B ch) v t 1) ∈ q := by
  intro k
  induction k with
  | zero => exact fun _ p hp m => ⟨p,Ext.refl hp,m⟩
  | succ k ih =>
    intro b p hp m
    let C := group (data B ch) v t (k+2)
    let E : Clause Lit := (· ∈ edge v (k+1) t)
    let z := guardLit v t (k+1)
    have auxE : input n r E := .inr ⟨_,.inr ⟨v,hv,_,by omega,b,t,rfl⟩,rfl⟩
    have cz : C z := .inr ⟨k+1,by omega,rfl⟩
    have cn : ¬C (guardLit v (!t) 0) := by
      rintro (a|⟨i,u,e⟩)
      · exact absent a
      · cases t <;> simp [guardLit] at e
    have piv : Pivot baseCut C E z := by
      refine ⟨cz,List.mem_cons_self,?_⟩
      intro y a e
      simp only [E,edge,List.mem_cons,List.mem_nil_iff,or_false] at e
      rcases e with e|e
      · have d : baseCut.neg y = baseCut.neg z := e
        simpa only [baseCut.inv] using congrArg baseCut.neg d
      · have d : y = guardLit v (!t) 0 :=
          (baseCut.inv y).symm.trans (congrArg baseCut.neg e)
        exact (cn (d ▸ a)).elim
    have eq : resolve baseCut C E z = group (data B ch) v t (k+1) := by
      funext y
      apply propext
      constructor
      · rintro (⟨h,ne⟩|⟨h,ne⟩)
        · rcases h with a|⟨i,u,rfl⟩
          · exact .inl a
          · have : i ≠ k+1 := fun e => ne (by rw [e])
            exact .inr ⟨i,by omega,rfl⟩
        · rcases List.mem_cons.mp h with e|e
          · exact (ne e).elim
          · exact .inr ⟨0,by omega,List.mem_singleton.mp e⟩
      · rintro (a|⟨i,u,rfl⟩)
        · exact .inl ⟨.inl a,fun e => absent (e ▸ a)⟩
        · exact .inl ⟨.inr ⟨i,by omega,rfl⟩,by simp [z,guardLit,gv]; omega⟩
    have rf : Sub (input n r) (input n r) := fun _ h => h
    have h1 := vg_input hp rf auxE
    have h2 := vg_cut h1 (List.mem_cons_of_mem _ m) List.mem_cons_self piv rf rf rf
    rw [eq] at h2
    obtain ⟨q,hq,out⟩ := ih (by omega) _ h2 List.mem_cons_self
    exact ⟨_,(((Ext.push h1).trans (Ext.push h2)).trans hq).mono (by omega),out⟩


def side (n r : Nat) := 1 + 28 * (labelList n).length + 2*r
def price (n r : Nat) := side n r + side n r + 1

theorem single {n r : Nat} (hn : 2 ≤ n) (hr : 1 ≤ r)
    {B : List BLit} (hB : B ∈ baseF n) {ch : BLit → Nat} (vch : Legal B ch)
    (u : Bool) {p : List (Entry Lit)} (hp : VP n r p) :
    ∃ q, Ext n r p q (side n r) ∧ EG (input n r)
      (group (data B ch) (anchor B) (polarity B ch u) 1) ∈ q := by
  have a : anchor B ∈ allBV n := by
    rcases anchor_spec B with ⟨_,t⟩|⟨e,_⟩
    · exact mem_allBV (baseF_okV hB t)
    · simp [e,allBV,show 0 < n by omega]
  have rf : Sub (input n r) (input n r) := fun _ h => h
  have h1 := vg_input (C := main n r B ch u) hp rf (.inl ⟨B,hB,ch,vch,u,rfl⟩)
  have bd : 7 * tag n B ch u ≤ 14 * (labelList n).length := by
    have := label_lt hB vch
    cases u <;> simp [tag,Bool.toNat] <;> omega
  let d := data B ch
  let g := guards r B ch u
  let l := labels n B ch u
  have perm : (d ++ g ++ l).Perm (rows n r B ch u) := by
    rw [List.append_assoc]
    exact List.Perm.append_left _ List.perm_append_comm
  have e : main n r B ch u = whole (d ++ g) l :=
    funext fun _ => propext perm.mem_iff.symm
  rw [e] at h1
  obtain ⟨q,hq,mq⟩ := strip rf (d ++ g) l (perm.symm.nodup (rowsND hB r ch u))
    (by
      intro z m
      obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
      refine .inr ⟨_,.inl ⟨i,Nat.lt_of_lt_of_le (List.mem_range.mp h) bd,rfl⟩,?_⟩
      funext y
      simp only [pin,List.mem_singleton]
      rfl)
    _ h1 List.mem_cons_self
  have w : whole (d ++ g) [] = group d (anchor B) (polarity B ch u) (r-1+1) := by
    funext y
    simp [whole,g,guards,group,show r-1+1=r by omega,eq_comm]
  rw [w] at mq
  obtain ⟨t,ht,out⟩ := compress a (polarity B ch u) (r-1) (by omega) _ hq.1 mq
  refine ⟨t,(((Ext.push h1).trans hq).trans ht).mono ?_,out⟩
  simp only [l,labels,side,List.length_map,List.length_range]
  omega

theorem input_one {n r : Nat} (hn : 2 ≤ n) (hr : 1 ≤ r) {B : List BLit} (hB : B ∈ baseF n)
    {ch : BLit → Nat} (can : CanonS (· ∈ B) ch) {p : List (Entry Lit)} (hp : VP n r p) :
    ∃ q, Ext n r p q (price n r) ∧ EG (src n r (fun _ => False)) (DL 2 ch (· ∈ B)) ∈ q := by
  have b : Legal B ch := fun l h => (can l h).2
  obtain ⟨q,hq,mq⟩ := single hn hr hB b false hp
  obtain ⟨t,ht,mt⟩ := single hn hr hB b true hq.1
  let z := guardLit (anchor B) (polarity B ch false) 0
  have e (u : Bool) : group (data B ch) (anchor B) (polarity B ch u) 1 =
      fun y => y ∈ data B ch ∨ y = if u then baseCut.neg z else z := by
    funext y
    simp only [group,Nat.lt_one_iff,exists_eq_left]
    cases u <;> simp [z,polarity,guardLit,baseCut,negL]
  rw [e] at mq mt
  have nc : ∀ l, l ∈ data B ch → baseCut.neg l ∉ data B ch := by
    intro w h g
    obtain ⟨v,k,u,rfl⟩ := Dmem h
    rw [data_eq b] at h g
    simp only [baseCut,negL,DL,LL,emptyG,Bool.false_eq_true,and_false,or_false] at h g
    obtain ⟨l,m,e,d⟩ := h
    obtain ⟨l',m',e',d'⟩ := g
    have eq := baseF_uniq hB m m' (e.trans e'.symm)
    subst l'
    exact gad_nc (.inl rfl) d d'
  have rf : Sub (input n r) (input n r) := fun _ a => a
  have h := vg_cut ht.1 (ht.2.1 _ mq) mt (q := z)
    ⟨.inr rfl,.inr rfl,by
      rintro y (a|a) (b'|b')
      · exact (nc y a b').elim
      · simpa only [baseCut.inv] using congrArg baseCut.neg
          (show baseCut.neg y = baseCut.neg z from b')
      · exact a
      · exact a⟩ rf rf rf
  have eq : resolve baseCut (fun y => y ∈ data B ch ∨ y = z)
      (fun y => y ∈ data B ch ∨ y = baseCut.neg z) z = DL 2 ch (· ∈ B) := by
    funext y
    apply propext
    rw [← data_eq b]
    constructor
    · rintro (⟨a|a,u⟩|⟨a|a,u⟩)
      · exact a
      · exact (u a).elim
      · exact a
      · exact (u a).elim
    · exact fun a => .inl ⟨.inl a,fun y => absent (y ▸ a)⟩
  erw [eq] at h
  exact ⟨_,(hq.trans ht).trans (Ext.push h),List.mem_cons_self⟩

theorem inputAV {n s : Nat} (hn : 2 ≤ n) (hr : 1 ≤ s) {B : List BLit} (hB : B ∈ baseF n)
    {p : List (Entry Lit)} (hp : VP n s p) :
    ∃ q, Ext n s p q (price n s * 2 ^ (nonswp B).length) ∧
      AV n s q (fun _ => False) (· ∈ B) := by
  have nsfree : ∀ l ∈ nonswp B, swp l = false := fun l h => by
    simp only [nonswp, List.mem_filter, Bool.not_eq_true'] at h; exact h.2
  have hns : ∀ l, l ∈ B → swp l = false → l ∈ nonswp B := fun l h e => by
    simp [nonswp,h,e]
  obtain ⟨q,hq,hall⟩ := foldExt (price n s)
    (fun g q => EG (src n s (fun _ => False)) (DL 2 g (· ∈ B)) ∈ q) p hp (reps (nonswp B))
    (fun g hg q hq _ => input_one hn hr hB (reps_canonS nsfree hns hg) hq)
    (fun _ _ _ h hh => hh _ h)
  refine ⟨q,by rw [length_reps] at hq; exact hq,?_⟩
  intro ch c
  obtain ⟨g,hg,e⟩ := reps_coverS nsfree hns c (fun l h => (List.mem_filter.mp h).1)
  have := hall g hg
  refine ⟨fun _ => False,fun _ x => x,?_⟩
  rwa [DL,LL_ch e] at this

end SignHierarchy
