import SignFamily

namespace SignHierarchy
open OneMore StaticProjection Review

def pos (a : List Lit) := (a.filter fun y => y.2).length

theorem countChange {a b : List Lit} {σ : Perm baseCut} {k : Nat}
    (na : a.Nodup) (nb : b.Nodup) (h : cost k σ) (m : ∀ l, l ∈ b ↔ σ.g l ∈ a) :
    a.length = b.length ∧ pos a ≤ pos b + k ∧ pos b ≤ pos a + k := by
  obtain ⟨vs,le,cov⟩ := h
  have la := sub_len (L2 := b.map σ.g) na (fun x hx =>
    List.mem_map.mpr ⟨σ.f x, (m _).mpr (by rwa [σ.gf]), σ.gf x⟩)
  have lb := sub_len (L2 := a.map σ.f) nb (fun x hx =>
    List.mem_map.mpr ⟨σ.g x, (m _).mp hx, σ.fg x⟩)
  have pa := sub_len (nodup_filter' (p := fun y : Lit => y.2) na)
    (L2 := (b.filter (fun y => y.2)).map σ.g ++ vs.map (fun v => (v,true))) (by
      intro y hy
      obtain ⟨u,t⟩ := List.mem_filter.mp hy
      by_cases e : (σ.f y).2 = y.2
      · exact List.mem_append_left _ (List.mem_map.mpr
          ⟨σ.f y,List.mem_filter.mpr ⟨(m _).mpr (by rwa [σ.gf]), e.trans t⟩,σ.gf y⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨y.1,cov y e,Prod.ext rfl t.symm⟩))
  have pb := sub_len (nodup_filter' (p := fun y : Lit => y.2) nb)
    (L2 := (a.filter (fun y => y.2)).map σ.f ++ vs.map (fun v => σ.f (v,false))) (by
      intro y hy
      obtain ⟨u,t⟩ := List.mem_filter.mp hy
      by_cases e : (σ.g y).2 = true
      · exact List.mem_append_left _ (List.mem_map.mpr
          ⟨σ.g y,List.mem_filter.mpr ⟨(m _).mp u,e⟩,σ.fg y⟩)
      have ne : (σ.f (σ.g y)).2 ≠ (σ.g y).2 := by rw [σ.fg,t]; exact Ne.symm e
      have hh : ((σ.g y).1, false) = σ.g y := Prod.ext rfl (by cases f : (σ.g y).2 <;> simp_all)
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_,cov _ ne,by rw [hh,σ.fg]⟩))
  simp only [List.length_append,List.length_map] at la lb pa pb
  unfold pos
  omega

theorem rowsND {n : Nat} {B : List BLit} (hB : B ∈ baseF n) (r : Nat) (ch : BLit → Nat) (u : Bool) :
    (rows n r B ch u).Nodup := by
  unfold rows
  rw [List.nodup_append,List.nodup_append]
  refine ⟨?_,⟨?_,?_,?_⟩,?_⟩
  · refine nodup_flatMap' (baseF_nodup hB) (fun l _ => gl_nodup _ _ _) ?_
    intro l1 h1 l2 h2 ne y hy hy'
    obtain ⟨k1,e1⟩ := data_of_mem_gl hy
    obtain ⟨k2,e2⟩ := data_of_mem_gl hy'
    rw [e1] at e2
    injection e2 with e3
    exact ne (baseF_uniq hB h1 h2 e3)
  · exact nodup_map_inj' (fun a b e => by simpa [padV] using e) List.nodup_range
  · exact nodup_map_inj' (fun a b e => by simpa [guardLit,gv] using e) List.nodup_range
  · intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp [padV,guardLit,gv]
  · intro a ha b hb e
    subst b
    obtain ⟨w,j,t,rfl⟩ := Dmem ha
    simp [labels,guards,padV,guardLit,gv] at hb

theorem width (n r : Nat) (B : List BLit) (ch : BLit → Nat) (u : Bool) :
    (rows n r B ch u).length = 2 * B.length + (7 * tag n B ch u + r) := by
  have h : (data B ch).length = 2 * B.length :=
    length_flatMap_two (fun _ => by simp [gl]) B
  simp [rows,labels,guards,h]

theorem posRows (n r : Nat) (B : List BLit) (f : BLit → Nat) (u : Bool) :
    pos (rows n r B f u) = (B.map fun l => posg l.2 (f l)).sum +
      (7 * tag n B f u + if polarity B f u then r else 0) := by
  have a : pos (data B f) = (B.map fun l => posg l.2 (f l)).sum := by
    unfold pos data
    rw [filter_flatMap_len]
    congr 1
    exact List.map_congr_left (fun l _ => gl_pos _ _ _)
  have b : pos (labels n B f u) = 7 * tag n B f u := by
    unfold pos
    rw [List.filter_eq_self.mpr (by intro y hy; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy; rfl)]
    simp [labels]
  have c : pos (guards r B f u) = if polarity B f u then r else 0 := by
    unfold pos guards
    rw [List.filter_map]
    cases t : polarity B f u
    · simp [Function.comp_def,guardLit]
    · simp [Function.comp_def,guardLit]
      rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_range]
  unfold pos at *
  rw [rows,List.filter_append,List.filter_append,List.length_append,List.length_append,a,b,c]

theorem mainFixed {n r : Nat} (hr : 1 ≤ r) {σ : Perm baseCut} (hc : cost (r-1) σ)
    {B D : List BLit} {f g : BLit → Nat} (hb : B ∈ baseF n) (hd : D ∈ baseF n)
    {u v : Bool} (hf : Legal B f) (hg : Legal D g) (e : rename σ (main n r B f u) = main n r D g v) :
    main n r B f u = main n r D g v := by
  obtain ⟨wid,p,q⟩ := countChange (rowsND hb r f u) (rowsND hd r g v) hc
    (fun l => Iff.of_eq (congrFun e l).symm)
  rw [width,width] at wid
  have lb := (baseF_len hb).1
  have ld := (baseF_len hd).1
  unfold tag at wid
  have h : label n B f = label n D g ∧ u = v := by
    cases u <;> cases v <;> simp [Bool.toNat] at wid ⊢ <;> omega
  obtain ⟨hl,rfl⟩ := h
  have key := idxOf_inj' (mem_labelList hb hf) (mem_labelList hd hg) hl
  simp only [Prod.mk.injEq] at key
  obtain ⟨rfl,hv⟩ := key
  have ns : ∀ l ∈ B, swp l = false → f l = g l := by
    intro l h hs
    have := List.map_inj_left.mp hv l h
    simpa [hs] using this
  have ds : (B.map fun l => posg l.2 (f l)) = (B.map fun l => posg l.2 (g l)) := by
    apply List.map_congr_left
    intro l h
    cases t : swp l
    · rw [ns _ h t]
    · have tr : l.2 = true := (Bool.and_eq_true _ _ |>.mp t).2
      have a := hf l h
      have b := hg l h
      rw [tr]
      rcases (show f l = 0 ∨ f l = 1 by omega) with x|x <;>
        rcases (show g l = 0 ∨ g l = 1 by omega) with y|y <;> rw [x,y] <;> decide
  simp only [posRows,ds,tag,hl] at p q
  have same : pick B f = pick B g := by
    have a := pick_lt hf
    have b := pick_lt hg
    cases u <;> by_cases c : pick B f = 0 <;> by_cases d : pick B g = 0 <;>
      simp [polarity,c,d] at p q <;> omega
  apply mainCongr
  intro l h
  cases t : swp l
  · exact ns l h t
  · have eq := anchor_of hb h t
    subst l
    simp only [swp,Bool.and_eq_true] at t
    simpa [pick,t.1] using same



theorem aux_ok {n r : Nat} {L : List Lit} (h : aux n r L) :
    L.Nodup ∧ L.length ≤ 2 ∧ project baseCut (· ∈ L) = empty ∧ ¬active baseCut (· ∈ L) := by
  rcases h with ⟨i,u,rfl⟩|⟨v,m,i,b,u,t,rfl⟩
  · refine ⟨by simp,by simp,?_,fun a => a _ List.mem_cons_self ⟨by simp [padV,isData],rfl⟩⟩
    funext y
    apply propext
    constructor
    · rintro ⟨k,g⟩; rw [List.mem_singleton] at g; subst y; exact k
    · exact False.elim
  · refine ⟨by cases t <;> simp [edge,guardLit],by simp [edge],?_,?_⟩
    · funext y
      apply propext
      constructor
      · rintro ⟨k,g⟩
        simp [edge] at g
        rcases g with rfl|rfl <;> exact k
      · exact False.elim
    · intro a
      cases t
      · exact a _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨by simp [guardLit,gv,isData],rfl⟩
      · exact a _ List.mem_cons_self ⟨by simp [guardLit,gv,isData],rfl⟩

theorem stable (n r : Nat) (hr : 1 ≤ r) : Stable (input n r) (cost (r-1)) := by
  intro σ hc C hC hD
  rcases hC with ⟨B,hb,f,hf,u,rfl⟩|⟨L,hL,rfl⟩ <;>
    rcases hD with ⟨D,hd,g,hg,v,e⟩|⟨M,hM,e⟩
  · rw [e,mainFixed hr hc hb hd hf hg e]
  · have h := (countChange (rowsND hb r f u) (aux_ok hM).1 hc
      (fun l => Iff.of_eq (congrFun e l).symm)).1
    rw [width] at h
    obtain ⟨l,m⟩ := baseF_ne hb
    have := List.length_pos_of_mem m
    have := (aux_ok hM).2.1
    omega
  · have h := (countChange (aux_ok hL).1 (rowsND hd r g v) hc
      (fun l => Iff.of_eq (congrFun e l).symm)).1
    rw [width] at h
    obtain ⟨l,m⟩ := baseF_ne hd
    have := List.length_pos_of_mem m
    have := (aux_ok hL).2.1
    omega
  · rw [e,(aux_ok hL).2.2.1,(aux_ok hM).2.2.1]

theorem restriction (n r : Nat) :
    Sub (restricted baseCut (input n r)) (restricted baseCut (FA n 2)) := by
  rintro C ⟨A,h,act,rfl⟩
  rcases h with ⟨B,hb,f,hf,_,rfl⟩|⟨z,hz,rfl⟩
  · refine ⟨lift 2 2 0 B f,.inl ⟨B,hb,f,?_,rfl⟩,?_,?_⟩
    · intro l m
      have := hf l m
      cases eq : l.2 <;> simp [nvar,bOf,this]
    · rintro ⟨y,t⟩ a
      cases y <;> simp_all only [lift,baseCut,isData,not_true_eq_false,false_and,not_false_eq_true,
        not_and]
      all_goals simp_all
    · funext y
      apply propext
      rcases y with ⟨y,t⟩
      cases y with
      | data v k =>
        simp only [project,main_eq hf,DL,LL,lift,emptyG,Bool.false_eq_true,and_false,or_false]
        simp [labels,guards,padV,guardLit,gv]
      | lpad | vpad => simp [project,baseCut,isData]
  · exact False.elim ((aux_ok hz).2.2.2 act)

theorem low (n r : Nat) (hn : 3 ≤ n) (hr : 1 ≤ r) {p : List (Entry Lit)}
    (h : Valid baseCut (input n r) (cost (r-1)) p) (e : Refutes p) :
    4^(n/2) ≤ 3^(n/2) * p.length := by
  obtain ⟨q,hq,eq,le⟩ := projected_length (stable n r hr) h e
  have u : Ordinary baseCut (restricted baseCut (FA n 2)) q := by
    clear eq le
    induction hq with
    | nil => exact .nil
    | add _ st ih =>
      apply Ordinary.add ih
      cases st with
      | input a => exact .input (restriction _ _ _ a)
      | cut a b pv => exact .cut a b pv
  let seeds := (funs (fun _ => (0,true)) (allα 2) (allBV n)).map (mkTrial n 2 hn (by decide))
  have b := unionBound hit seeds q (4^(n/2)) (3^(n/2)*4^(allBV n).length) (hit_bound n 2 hn (by decide))
  rw [massFull _ _ (fun t _ => hitSome t u eq)] at b
  have ls : seeds.length = 4 ^ (allBV n).length := by simp [seeds,length_funs,length_allα]
  rw [ls] at b
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 4^(allBV n).length from Nat.pow_pos (by decide))
  calc
    _ ≤ _ := Nat.le_trans b (Nat.mul_le_mul_right _ le)
    _ = _ := by simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

#print axioms low
end SignHierarchy
