import SymmetryResolution
import Relaxed

/- Robustness check for the signed-swap threshold. Permit a local permutation to
   move *any* number of names and to reverse the sign on one of them per step.
   Counting total width first recovers the label. The remaining two variants
   differ by two positive literals, while the allowed move changes at most one. -/
namespace Review
open StaticProjection OneMore

def OneNeg (σ : Perm baseCut) :=
  ∃ v : Var, ∀ l, l.1 ≠ v → (σ.f l).2 = l.2

theorem purePositive {σ : Perm baseCut} (h : allowPos σ) : OneNeg σ :=
  ⟨.data (.x 0 0) 0, fun l _ => h l⟩

theorem smallSupport {σ : Perm baseCut} (h : SupportAtMost Prod.fst 1 σ) : OneNeg σ := by
  obtain ⟨xs,le,cov⟩ := h
  cases xs with
  | nil =>
    apply purePositive
    intro l
    by_cases e : σ.f l = l
    · exact congrArg Prod.snd e
    · exact False.elim (List.not_mem_nil (cov l e))
  | cons a t =>
    have et : t = [] := by simpa using le
    subst t
    refine ⟨a,?_⟩
    intro l ne
    by_cases e : σ.f l = l
    · exact congrArg Prod.snd e
    · exact False.elim (ne (by simpa using cov l e))

private def npos (xs : List Lit) := (xs.filter fun l => l.2).length

private theorem width_eq {A B : List Lit} (ndA : A.Nodup) (ndB : B.Nodup)
    (σ : Perm baseCut) (mem : ∀ l, l ∈ B ↔ σ.g l ∈ A) :
    (A.filter (fun _ => true)).length = (B.filter (fun _ => true)).length := by
  rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.filter_eq_self.mpr (fun _ _ => rfl)]
  have l := sub_len (L2 := B.map σ.g) ndA (fun x hx =>
    List.mem_map.mpr ⟨σ.f x, (mem _).mpr (by rwa [σ.gf]), σ.gf x⟩)
  have r := sub_len (L2 := A.map σ.f) ndB (fun x hx =>
    List.mem_map.mpr ⟨σ.g x, (mem _).mp hx, σ.fg x⟩)
  rw [List.length_map] at l r
  omega

private theorem pos_change {A B : List Lit} (ndA : A.Nodup) (ndB : B.Nodup)
    (σ : Perm baseCut) (one : OneNeg σ) (mem : ∀ l, l ∈ B ↔ σ.g l ∈ A) :
    npos A ≤ npos B + 1 ∧ npos B ≤ npos A + 1 := by
  obtain ⟨v,hv⟩ := one
  have l := sub_len (nodup_filter' (p := fun y : Lit => y.2) ndA)
    (L2 := (v,true) :: (B.filter (fun y => y.2)).map σ.g) (by
      intro y hy
      obtain ⟨a,b⟩ := List.mem_filter.mp hy
      by_cases e : y.1 = v
      · exact List.mem_cons.mpr (.inl (Prod.ext e b))
      · apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨σ.f y,List.mem_filter.mpr
          ⟨(mem _).mpr (by rwa [σ.gf]), (hv _ e).trans b⟩,σ.gf y⟩)
  have r := sub_len (nodup_filter' (p := fun y : Lit => y.2) ndB)
    (L2 := (σ.f (v,false)) :: (A.filter (fun y => y.2)).map σ.f) (by
      intro y hy
      obtain ⟨a,b⟩ := List.mem_filter.mp hy
      by_cases e : (σ.g y).2 = true
      · exact List.mem_cons_of_mem _ (List.mem_map.mpr
          ⟨σ.g y,List.mem_filter.mpr ⟨(mem _).mp a,e⟩,σ.fg y⟩)
      have same : (σ.g y).1 = v := by
        apply Classical.byContradiction
        intro ne
        apply e
        rw [← hv _ ne, σ.fg]
        exact b
      have hh : σ.g y = (v, false) := Prod.ext same (by cases f : (σ.g y).2 <;> simp_all)
      exact List.mem_cons.mpr (.inl (by rw [← hh, σ.fg])))
  simp only [List.length_cons, List.length_map] at l r
  exact ⟨l,r⟩

private theorem sum_difference {B : List BLit} {f g : BLit → Nat} {l0 : BLit}
    (nd : B.Nodup) (h0 : l0 ∈ B)
    (h : ∀ l ∈ B, l ≠ l0 → f l = g l)
    (e : (B.map f).sum ≤ (B.map g).sum + 1 ∧ (B.map g).sum ≤ (B.map f).sum + 1) :
    f l0 ≤ g l0 + 1 ∧ g l0 ≤ f l0 + 1 := by
  obtain ⟨s,t,rfl⟩ := List.append_of_mem h0
  rw [List.nodup_append] at nd
  have ns : l0 ∉ s := fun hs => nd.2.2 l0 hs l0 List.mem_cons_self rfl
  have nt : l0 ∉ t := (List.nodup_cons.mp nd.2.1).1
  have es : s.map f = s.map g := List.map_congr_left (fun l hl =>
    h l (List.mem_append_left _ hl) (fun u => ns (u ▸ hl)))
  have et : t.map f = t.map g := List.map_congr_left (fun l hl =>
    h l (List.mem_append_right _ (List.mem_cons_of_mem _ hl)) (fun u => nt (u ▸ hl)))
  simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, es, et] at e
  omega

theorem oneNegStable (n : Nat) : Stable (d := baseCut) (FS n) OneNeg := by
  intro σ one C hC hC'
  have memEq : ∀ (A B : List Lit), (C = fun y => y ∈ A) →
      (rename σ C = fun y => y ∈ B) → ∀ y, y ∈ B ↔ σ.g y ∈ A := by
    intro A B e1 e2 y
    have := congrFun e2 y
    simp only [rename] at this
    rw [← this, e1]
  rcases hC with ⟨B,hB,f,vf,rfl⟩ | ⟨m,_,rfl⟩ <;>
    rcases hC' with ⟨D,hD,g,vg,e⟩ | ⟨k,_,e⟩
  · have mem := memEq (mainList n B f) (mainList n D g) rfl e
    have cnt := width_eq (mainList_nodup hB f) (mainList_nodup hD g) σ mem
    rw [all_mainList, all_mainList] at cnt
    have lb := (baseF_len hB).1
    have ld := (baseF_len hD).1
    have hl : label n B f = label n D g := by omega
    have key := idxOf_inj' (mem_labelList hB vf) (mem_labelList hD vg) (by unfold label at hl; exact hl)
    simp only [Prod.mk.injEq] at key
    obtain ⟨rfl,hv⟩ := key
    have cp := pos_change (mainList_nodup hB f) (mainList_nodup hD g) σ one mem
    simp only [npos, pos_mainList, hl] at cp
    have ns : ∀ l ∈ B, swp l = false → f l = g l := by
      intro l h hs
      have := List.map_inj_left.mp hv l h
      simpa [hs] using this
    have all : ∀ l ∈ B, f l = g l := by
      intro l0 h0
      cases hs : swp l0
      · exact ns l0 h0 hs
      · have hf : (OneMore.flip l0).2 = false := by
          simp only [swp, Bool.and_eq_true] at hs
          simp [OneMore.flip, hs.1, hs.2]
        have eq := sum_difference (f := fun l => posg (OneMore.flip l).2 (f l))
          (g := fun l => posg (OneMore.flip l).2 (g l)) (baseF_nodup hB) h0 (fun l h ne => by
            cases hs' : swp l
            · rw [ns l h hs']
            · exact absurd (swp_unique hB h h0 hs' hs) ne) (by omega)
        simp only [hf, posg_false (vf l0 h0), posg_false (vg l0 h0)] at eq
        have a := vf l0 h0
        have b := vg l0 h0
        split at eq <;> split at eq <;> omega
    rw [e,mainS_congr all]
  · have mem := memEq (mainList n B f) [(padV k,false)] rfl (by rw [e,unit_list])
    have cnt := width_eq (mainList_nodup hB f) (by simp) σ mem
    rw [all_mainList] at cnt
    simp at cnt; omega
  · have mem := memEq [(padV m,false)] (mainList n D g) (unit_list _) e
    have cnt := width_eq (by simp) (mainList_nodup hD g) σ mem
    rw [all_mainList] at cnt
    simp at cnt; omega
  · rw [e,project_unit,project_unit]

theorem oneNegHard (n : Nat) (hn : 3 ≤ n) {p : List (Entry Lit)}
    (proof : Valid baseCut (FS n) OneNeg p) (refutation : Refutes p) :
    4 ^ (n/2) ≤ 3 ^ (n/2) * p.length := by
  let seeds := (funs (fun _ => (0,true)) (allα 2) (allBV n)).map (mkTrialS n hn)
  have h := static_size_bound (oneNegStable n) proof refutation seeds (4 ^ (n/2))
    (3 ^ (n/2) * 4 ^ (allBV n).length) (hit_boundS n hn)
  have len : seeds.length = 4 ^ (allBV n).length := by
    simp [seeds, length_funs, length_allα]
  rw [len] at h
  have pos : 0 < 4 ^ (allBV n).length := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ pos
  calc _ ≤ _ := h
       _ = _ := by simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

#print axioms oneNegHard
end Review
