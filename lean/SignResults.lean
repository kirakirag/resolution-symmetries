import SignBase

/- Explicit size, soundness, upper and lower bounds for the hierarchy
   measured by the number of variables with reversed signs per move. -/
namespace SignHierarchy
open OneMore StaticProjection Review

def mains (n r : Nat) (u : Bool) :=
  (baseF n).flatMap (fun B => (funs (fun _ => 0) [0,1] B).map (fun f => main n r B f u))

def edges (n r : Nat) (t : Bool) :=
  (allBV n).flatMap (fun v => (List.range r).map (fun i => (· ∈ edge v i t)))

def names (n r : Nat) : List Var :=
  (allBV n).flatMap (fun v => [Var.data v 0, Var.data v 1]) ++
    (List.range (14 * (labelList n).length)).map padV ++
    (allBV n).flatMap (fun v => (List.range r).map (gv v))

def clauses (n r : Nat) : List (Clause Lit) :=
  mains n r false ++ mains n r true ++
    (List.range (14 * (labelList n).length)).map (fun i => unitC (padV i)) ++
    edges n r false ++ edges n r true

theorem cover {n r : Nat} : ∀ C, input n r C → C ∈ clauses n r := by
  rintro _ (⟨B,h,ch,b,u,rfl⟩|⟨L,ok,rfl⟩)
  · obtain ⟨g,hg,e⟩ := funs_cover (dflt := fun _ => (0:Nat)) (as := [0,1]) ch B
      (fun l hl => by have := b l hl; simp; omega)
    have m : main n r B ch u ∈ mains n r u := List.mem_flatMap.mpr
      ⟨B,h,List.mem_map.mpr ⟨g,hg,mainCongr e⟩⟩
    cases u <;> simp [clauses,m]
  · rcases ok with ⟨i,u,rfl⟩|⟨v,h,i,_,b,t,rfl⟩
    · have e : (fun y => y ∈ [(padV i,false)]) = unitC (padV i) := by
        funext y; simp [unitC]
      rw [e]
      have m : unitC (padV i) ∈ (List.range (14 * (labelList n).length)).map (fun j => unitC (padV j)) := List.mem_map.mpr ⟨i,List.mem_range.mpr u,rfl⟩
      simp only [clauses,List.mem_append]
      exact .inl (.inl (.inr m))
    · have m : (· ∈ edge v i t) ∈ edges n r t := List.mem_flatMap.mpr
        ⟨v,h,List.mem_map.mpr ⟨i,List.mem_range.mpr b,rfl⟩⟩
      cases t <;> simp [clauses,m]

theorem varCover {n r : Nat} (hn : 1 ≤ n) :
    ∀ C, input n r C → ∀ v t, C (v,t) → v ∈ names n r := by
  have guard : ∀ v ∈ allBV n, ∀ i, i < r → gv v i ∈ names n r := by
    intro v h i u
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,h,List.mem_map.mpr
      ⟨i,List.mem_range.mpr u,rfl⟩⟩)
  rintro _ (⟨B,h,ch,b,y,rfl⟩|⟨L,ok,rfl⟩) v t m
  · change (v,t) ∈ rows n r B ch y at m
    simp only [rows,List.mem_append,data,List.mem_flatMap,labels,guards,List.mem_map,
      List.mem_range] at m
    rcases m with ⟨l,u,g⟩|⟨i,u,e⟩|⟨i,u,e⟩
    · refine List.mem_append_left _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨l.1,mem_allBV (baseF_okV h u),?_⟩))
      simp [gl] at g
      rcases g with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp
    · have := label_lt h b
      have j : i < 14 * (labelList n).length := by cases y <;> simp [tag,Bool.toNat] at u <;> omega
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i,List.mem_range.mpr j,congrArg Prod.fst e⟩))
    · have a : anchor B ∈ allBV n := by
        rcases anchor_spec B with ⟨_,u⟩|⟨e,_⟩
        · exact mem_allBV (baseF_okV h u)
        · simp [allBV,e,show 0 < n by omega]
      have d : gv (anchor B) i = v := congrArg Prod.fst e
      exact d ▸ guard _ a _ u
  · rcases ok with ⟨i,u,rfl⟩|⟨w,h,i,_,u,c,rfl⟩
    · exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨i,List.mem_range.mpr u,(congrArg Prod.fst (List.mem_singleton.mp m)).symm⟩))
    · simp [edge,guardLit] at m
      rcases m with ⟨rfl,_⟩|⟨rfl,_⟩
      · exact guard _ h _ u
      · exact guard _ h _ (by omega)

theorem clean (n r : Nat) : ∀ C, input n r C → Clean baseCut C := by
  rintro _ (⟨B,h,ch,b,j,rfl⟩|⟨z,h,rfl⟩)
  · rintro ⟨v,t⟩ u w
    change main n r B ch j (v,!t) at w
    rw [main_eq b] at u w
    cases v with
    | data x k =>
      simp only [DL,LL,emptyG,labels,guards,padV,guardLit,gv,List.mem_map,
        Bool.false_eq_true,and_false,or_false,Prod.mk.injEq,reduceCtorEq,
        false_and,exists_false] at u w
      obtain ⟨l,hl,e,a⟩ := u
      obtain ⟨m,hm,f,b⟩ := w
      have eql := baseF_uniq h hl hm (e.trans f.symm)
      subst m
      exact gad_nc (.inl rfl) a b
    | lpad | vpad =>
      cases t <;> simp [labels,guards,padV,guardLit,gv,DL,LL] at u w <;> grind

  · rcases h with ⟨i,u,rfl⟩|⟨v,m,i,b,u,c,rfl⟩
    · rintro ⟨y,t⟩ a d
      cases t <;> simp [baseCut,negL] at a d
    · rintro ⟨y,t⟩ a d
      cases t <;> cases c <;> simp [baseCut,negL,edge,guardLit,gv] at a d <;> grind

def size (n r : Nat) := 400 * (n*n*n) + 4 * (r * (n*n))
def lengthBound (n r : Nat) := 34000 * (n*n*n * (n*n*n)) + 100 * (r * (n*n*n))

theorem sizes (n r : Nat) (hn : 1 ≤ n) :
    (names n r).length ≤ size n r ∧ (clauses n r).length ≤ size n r := by
  have base : (baseF n).length ≤ 3 * (n*n*n) := by
    have := length_baseF n
    simp only [Nat.mul_one,← Nat.mul_assoc] at this
    have := Nat.le_mul_of_pos_right (n*n) hn
    omega
  have bm (u : Bool) : (mains n r u).length ≤ 24 * (n*n*n) := by
    have a := length_flatMap_le (baseF n)
      (fun B => (funs (fun _ => 0) [0,1] B).map (fun f => main n r B f u)) 8
      (fun B hB => by
        rw [List.length_map,length_funs]
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) (baseF_len hB).1
        simpa using this)
    unfold mains
    omega
  have m : (allBV n).length * r ≤ 2 * (r * (n*n)) := by
    rw [Nat.mul_left_comm,← Nat.mul_assoc]
    simpa only [Nat.mul_comm, Nat.mul_left_comm,Nat.mul_assoc] using
      Nat.mul_le_mul_right r (length_allBV n)
  have be (t : Bool) : (edges n r t).length ≤ 2 * (r * (n*n)) :=
    Nat.le_trans (length_flatMap_le _ _ r (by intro v _; simp)) m
  have := length_labelList n
  constructor
  · have a := length_flatMap_le (allBV n) (fun v => [Var.data v 0,Var.data v 1]) 2
      (by intro v _; simp)
    have d := length_flatMap_le (allBV n) (fun v => (List.range r).map (gv v)) r
      (by intro v _; simp)
    have := length_allBV n
    have := Nat.le_mul_of_pos_right (n*n) hn
    simp only [names,size,List.length_append,List.length_map,List.length_range]
    omega
  · have := be false
    have := be true
    have := bm false
    have := bm true
    simp only [clauses,size,List.length_append,List.length_map,List.length_range]
    omega

theorem short (n r : Nat) (hn : 3 ≤ n) (hr : 1 ≤ r) :
    Short true baseCut (input n r) (allow r) (lengthBound n r) := by
  obtain ⟨p,hp,e,l⟩ := upper_raw n r (by omega) hr
  apply expose hp e cover
  apply Nat.le_trans (Nat.add_le_add l (sizes n r (by omega)).2)
  unfold price side size lengthBound
  have hB := length_baseF n
  have hL := length_labelList n
  generalize hN : n * n * n = N
  have n3 : n * n ≤ N := hN ▸ Nat.le_mul_of_pos_right _ (by omega)
  have nn : n ≤ n*n := Nat.le_mul_of_pos_right n (by omega)
  have e1 : (baseF n).length ≤ 3 * N := by
    simp only [Nat.mul_one] at hB
    have : n * (n * n) = N := hN ▸ (Nat.mul_assoc _ _ _).symm
    omega
  have e2 : 1 + 28 * (labelList n).length + 2*r + (1 + 28 * (labelList n).length + 2*r) + 1 ≤ 1347 * N + 4 * r := by omega
  have e3 := Nat.mul_le_mul (Nat.mul_le_mul_right 8 e2) e1
  have e4 : 8 * (n - 2) * n ≤ 8 * N := by
    have : (n - 2) * n ≤ n * n := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc]; omega
  have e5 : (n - 1) * (12 * (n * n)) ≤ 12 * N := by
    have : (n - 1) * (12 * (n * n)) ≤ n * (12 * (n * n)) := Nat.mul_le_mul_right _ (by omega)
    have e : n * (12 * (n * n)) = 12 * N := by
      rw [← hN,Nat.mul_left_comm,Nat.mul_assoc]
    omega
  have e6 : (1347 * N + 4 * r) * 8 * (3 * N) = 32328 * (N * N) + 96 * (r * N) := by
    rw [Nat.add_mul,Nat.add_mul]
    change _ = (1347*8*3)*(N*N) + (4*8*3)*(r*N)
    ac_rfl
  have e7 : N ≤ N * N := Nat.le_mul_of_pos_right _ (by omega)
  have e8 := Nat.mul_le_mul_left r n3
  omega

/-- A strict hierarchy in the number of signs changed per move.
    The global upper system also bounds total support and pays for all inputs.
    The local lower system permits arbitrary support, weakening and tautologies. -/
theorem separation (n r : Nat) (hn : 3 ≤ n) (hr : 1 ≤ r) :
    Unsat (input n r) ∧
    (∀ rule, ∃ p, Valid baseCut (input n r) rule p ∧ Refutes p) ∧
    Short true baseCut (input n r) (allow r) (lengthBound n r) ∧
    Hard (input n r) (cost (r-1)) n ∧
    (names n r).length ≤ size n r ∧ (clauses n r).length ≤ size n r ∧
    (∀ C, input n r C → C ∈ clauses n r) ∧
    ∀ (rule : Perm baseCut → Prop) p, Valid baseCut (input n r) rule p →
      ∀ e ∈ p, Clean baseCut e.out ∧ ∀ y t, e.out (y,t) → y ∈ names n r := by
  have sh := short n r hn hr
  obtain ⟨u,v⟩ := sizes n r (by omega)
  exact ⟨sound sh.ordinary,noVacuity sh.ordinary,sh,promote (fun _ => low n r hn hr),
    u,v,cover,fun _ _ h => finiteLines h (varCover (by omega)) (clean n r)⟩

#print axioms separation
end SignHierarchy
