import ReviewResults

/- Exact variable counts for support budgets depending on the input size.
   The added clauses are negative units on fresh auxiliary variables. This
   proof checks that they do not enable extra short local refutations. -/
namespace Review
open StaticProjection OneMore

def Occurs (F : Family Lit) (v : Var) : Prop := ∃ C, F C ∧ ∃ t, C (v,t)
def Exactly (F : Family Lit) (N : Nat) :=
  ∃ vs : List Var, vs.Nodup ∧ vs.length = N ∧ ∀ v, v ∈ vs ↔ Occurs F v

def spare (s j : Nat) : Var := .lpad (.x 0 0,true) (s+j)
def padded (n s k : Nat) : Family Lit := fun C =>
  FA n s C ∨ ∃ j, j < k ∧ C = unitC (spare s j)

private theorem fresh {n s j : Nat} : ¬ Occurs (FA n s) (spare s j) := by
  rintro ⟨C,h,t,e⟩
  rcases h with ⟨B,hB,f,v,rfl⟩ | ⟨y,hy,rfl⟩
  · have := (lift_lpad.mp e).2.1
    omega
  · have q : y = spare s j := (congrArg Prod.fst e).symm
    subst y
    simp [padOK,spare] at hy; omega

private theorem select (P : Var → Prop) (xs : List Var) :
    ∃ ys : List Var, ys.Nodup ∧ ys.length ≤ xs.length ∧
      ∀ x, x ∈ ys ↔ x ∈ xs ∧ P x := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons a t ih =>
    obtain ⟨us,nd,b,eq⟩ := ih
    by_cases h : P a
    · by_cases m : a ∈ us
      · refine ⟨us,nd,by simp; omega,?_⟩
        intro x
        rw [eq,List.mem_cons]
        have := (eq a).mp m
        by_cases e : x = a
        · subst x; simp [this.1]
        · simp [e]
      · refine ⟨a :: us,List.nodup_cons.mpr ⟨m,nd⟩,by simp; omega,?_⟩
        intro x
        by_cases e : x = a
        · subst x; simp [h]
        · simp [e,eq]
    · refine ⟨us,nd,by simp; omega,?_⟩
      intro x
      by_cases e : x = a
      · subst x; simp [eq,h]
      · simp [e,eq]

theorem exactPad (n s N : Nat) (hs : 2 ≤ s) (room : 15 * s * (n*n) ≤ N) :
    ∃ k, k ≤ N ∧ Exactly (padded n s k) N := by
  obtain ⟨xs,nd,le,m⟩ := select (Occurs (FA n s)) (varList n s)
  have size := Nat.le_trans le (Nat.le_trans (length_varList n s hs) room)
  have same (v : Var) : v ∈ xs ↔ Occurs (FA n s) v := by
    rw [m]
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    obtain ⟨C,c,t,e⟩ := h
    exact fa_vars c e
  let k := N-xs.length
  refine ⟨k,by unfold k; omega, xs ++ (List.range k).map (spare s),?_,?_,?_⟩
  · apply List.nodup_append.mpr
    refine ⟨nd,nodup_map_inj' (fun x y eq => by simpa [spare] using eq) List.nodup_range,?_⟩
    intro x h y hy eq
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    subst x
    exact fresh ((same _).mp h)
  · simp only [List.length_append,List.length_map,List.length_range,k]; omega
  · intro v
    rw [List.mem_append,same,List.mem_map]
    constructor
    · rintro (⟨C,c,u⟩|⟨j,h,rfl⟩)
      · exact ⟨C,.inl c,u⟩
      · exact ⟨_,.inr ⟨j,List.mem_range.mp h,rfl⟩,false,rfl⟩
    · rintro ⟨C,c,t,u⟩
      rcases c with a | ⟨j,h,rfl⟩
      · exact .inl ⟨C,a,t,u⟩
      · exact .inr ⟨j,List.mem_range.mpr h,(congrArg Prod.fst u).symm⟩

private theorem farSpare {n s j : Nat} {C : Clause Lit} (hs : 2 ≤ s) (c : FA n s C)
    (ne : project baseCut C ≠ project baseCut (unitC (spare s j))) :
    Far Prod.fst (s-1) C (unitC (spare s j)) := by
  rcases c with ⟨B,hB,_,_,rfl⟩ | ⟨y,hy,rfl⟩
  · obtain ⟨l,h⟩ := baseF_ne hB
    exact far_lpad (by omega) (fun m u => lift_lpad.mpr ⟨h,u,rfl⟩)
      (fun m h => by simp [unitC] at h)
  · have no : ¬ isData y := by cases y <;> simp_all [isData,padOK]
    exact False.elim (ne ((proj_unit no).trans (proj_unit (by simp [spare,isData])).symm))

theorem paddedStable (n s k : Nat) (hs : 2 ≤ s) :
    Stable (padded n s k) (allowLow s) := by
  apply stable_by_distance Prod.fst (s-1) (fun _ => ()) (fun _ _ _ => rfl) (fun _ h => h)
  intro A B a b _ ne
  rcases a with x|⟨j,_,rfl⟩ <;> rcases b with y|⟨l,_,rfl⟩
  · exact separateA hs _ _ x y ne
  · exact farSpare hs x ne
  · exact far_symm (farSpare hs y (Ne.symm ne))
  · exact False.elim (ne ((proj_unit (by simp [spare,isData])).trans
      (proj_unit (by simp [spare,isData])).symm))

theorem padProjection (n s k : Nat) :
    restricted baseCut (padded n s k) = restricted baseCut (FA n s) := by
  funext C
  apply propext
  constructor
  · rintro ⟨A,h,a,e⟩
    rcases h with h | ⟨j,_,rfl⟩
    · exact ⟨A,h,a,e⟩
    · exact False.elim (a (spare s j,false) rfl ⟨by simp [spare,isData],rfl⟩)
  · rintro ⟨A,h,a,e⟩
    exact ⟨A,.inl h,a,e⟩

theorem enlarge {F G : Family Lit} {rule : Perm baseCut → Prop}
    {p : List (Entry Lit)} (inc : Sub F G) (v : Tracked false baseCut F rule p) :
    Tracked false baseCut G rule p := by
  induction v with
  | nil => exact .nil
  | push _ r ih =>
    apply Tracked.push ih
    cases r with
    | input A U a b => exact .input _ _ a (subtrans b inc)
    | cut i j x U a b pv u v w => exact .cut i j x U a b pv u v (subtrans w inc)
    | copy i σ U a b c e f _ => exact .copy i σ U a b c (subtrans e inc) f (by simp)

theorem paddedShort (n s k : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) :
    Short false baseCut (padded n s k) (allowUp s) (260 * s * (n*n*n) + k) := by
  obtain ⟨fc,lc,_,_,⟨p,v,e,le⟩,_⟩ := separationA n s hn hs
  have v' := enlarge (G := padded n s k) (fun _ x => .inl x) v
  apply expose (cs := faList n s ++ (List.range k).map (fun i => unitC (spare s i))) v' e
  · rintro C (a|⟨j,h,rfl⟩)
    · exact List.mem_append_left _ (fc _ a)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_range.mpr h,rfl⟩)
  · simp only [List.length_append,List.length_map,List.length_range,← Nat.add_assoc]
    have := Nat.add_le_add le lc
    rw [← Nat.add_mul,← Nat.add_mul] at this
    exact Nat.add_le_add_right this _

theorem paddedBound (n s k : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) {p : List (Entry Lit)}
    (proof : Valid baseCut (padded n s k) (allowLow s) p) (refutation : Refutes p) :
    4^(n/2) ≤ 3^(n/2) * p.length := by
  have raw : (2 * bOf s) ^ (n/2) ≤ p.length * (bOf s + 1) ^ (n/2) := by
    let seeds := (funs (fun _ => (0,true)) (allα (bOf s)) (allBV n)).map (mkTrial n s hn hs)
    obtain ⟨out,pr,root,len⟩ := projected_length (paddedStable n s k hs) proof refutation
    rw [padProjection] at pr
    have hu := unionBound hit seeds out ((2 * bOf s) ^ (n/2))
      ((bOf s + 1) ^ (n/2) * (2 * bOf s) ^ (allBV n).length) (hit_bound n s hn hs)
    rw [massFull _ _ (fun t _ => hitSome t pr root)] at hu
    have h := Nat.le_trans hu (Nat.mul_le_mul_right _ len)
    have cnt : seeds.length = (2 * bOf s) ^ (allBV n).length := by
      simp [seeds,length_funs,length_allα]
    rw [cnt] at h
    have pos : 0 < (2 * bOf s) ^ (allBV n).length := Nat.pow_pos (by have := bOf_cases s; omega)
    apply Nat.le_of_mul_le_mul_right _ pos
    simpa [Nat.mul_assoc] using h
  rcases bOf_cases s with hb | hb <;> rw [hb] at raw
  · simpa [Nat.mul_comm] using raw
  · have e1 : 4 ^ (n/2) * 4 ^ (n/2) ≤ 6 ^ (n/2) * 3 ^ (n/2) := by
      rw [← Nat.mul_pow, ← Nat.mul_pow]
      exact Nat.pow_le_pow_left (by decide) _
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 4 ^ (n/2) from Nat.pow_pos (by decide))
    exact Nat.le_trans e1 (Nat.le_trans (Nat.mul_le_mul_right (3^(n/2)) raw)
      (by simp only [Nat.mul_comm,Nat.mul_left_comm]; exact Nat.le_refl _))

/-- The budget function is evaluated at the actual number N of occurring variables.
    E.g. take N = n³. The condition holds eventually for sublogarithmic budgets ≥ 1. -/
theorem scheduled (budget : Nat → Nat) (n N : Nat) (hn : 3 ≤ n) (hk : 1 ≤ budget N)
    (fit : 15 * (budget N + 1) * (n*n) ≤ N) :
    ∃ F, Exactly F N ∧ Unsat F ∧
      Short false baseCut F (allowUp (budget N + 1)) (260 * (budget N + 1) * (n*n*n) + N) ∧
      Hard F (SupportAtMost Prod.fst (budget N)) n := by
  let s := budget N + 1
  have hs : 2 ≤ s := by unfold s; omega
  obtain ⟨k,le,h⟩ := exactPad n s N hs fit
  have sh := paddedShort n s k hn hs
  have hard : Hard (padded n s k) (allowLow s) n := promote (fun _ => paddedBound n s k hn hs)
  refine ⟨_,h,sound sh.ordinary,?_,hard⟩
  obtain ⟨e,p,v,eq,b⟩ := sh
  exact ⟨e,p,v,eq,Nat.le_trans b (Nat.add_le_add_left le _)⟩

#print axioms scheduled
end Review
