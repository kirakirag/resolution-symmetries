import BaseSim
import LowerBoundA

/-!
# Theorem 1, family A: the closed adjacent local separation, every `s ≥ 2`

Proof system (`StaticProjection.Tracked false baseCut F allow`, the static local symmetry rule
SRC-II): proof lines carry an explicit input support `Γ ⊆ F`; resolution is
non-tautological (unique clashing pair, no weakening), and the copy rule renames a line
by a signed permutation `σ` (bijection on literals commuting with negation) allowed by
`allow`, provided the image of the support consists of input clauses.

* short side (`allowUp s`):  `σ` sign-preserving and moving at most `s` variable names;
* hard side  (`allowLow s`): `σ` an arbitrary signed permutation moving at most `s - 1`
  variable names (a sign flip counts as moving the name).

Both sides are about the same concrete CNF family `FA n s` (`A_{n,s}`, Lift.lean).
This file adds explicit size bounds for the family: a list `faList n s` containing every
clause of `FA n s`, and a list `varList n s` containing every variable occurring in it.
-/

namespace OneMore
open StaticProjection

/-! ## Explicit enumeration of the family -/

def allBL (n : Nat) : List BLit := (allBV n).flatMap fun v => [(v,true),(v,false)]

def dataVars (n : Nat) : List Var := (allBV n).flatMap fun v => (List.range 3).map (Var.data v)

def padVars (n s : Nat) : List Var := (allBL n).flatMap fun l =>
  (List.range s).map (Var.lpad l) ++
  (List.range 3).flatMap fun j => (List.range (uOf s)).map (Var.vpad l j)

/-- All variables of `A_{n,s}`. -/
def varList (n s : Nat) : List Var := dataVars n ++ padVars n s

/-- A list containing every clause of `A_{n,s}` (lifts over all variant choices in `{0,1,2}`,
which over-approximates the legal choices, and all pins). -/
def faList (n s : Nat) : List (Clause Lit) :=
  (baseF n).flatMap (fun B => (funs (fun _ => 0) (List.range 3) B).map
    (lift (bOf s) s (uOf s) B)) ++ (padVars n s).map unitC

theorem length_allBV (n : Nat) : (allBV n).length ≤ 2 * (n * n) := by
  have a := length_flatMap_range n n (fun j => (List.range n).map fun i => BV.x j i)
    (fun _ _ => by simp)
  have b := length_flatMap_range n n (fun i => (List.range n).map fun t => BV.z i t)
    (fun _ _ => by simp)
  simp only [allBV, List.length_append]
  omega

theorem length_allBL (n : Nat) : (allBL n).length ≤ 4 * (n * n) := by
  have := length_flatMap_le (allBV n) (fun v => [(v,true),(v,false)]) 2 (fun _ _ => by simp)
  have := length_allBV n
  simp only [allBL]
  omega

theorem mem_allBL {n : Nat} {l : BLit} (h : okV n l.1) : l ∈ allBL n := by
  simp only [allBL, List.mem_flatMap]
  refine ⟨l.1, mem_allBV h, ?_⟩
  rcases l with ⟨v, σ⟩; cases σ <;> simp

theorem nvar_le {s : Nat} (σ : Bool) : nvar (bOf s) σ ≤ 3 := by
  have := bOf_cases s; unfold nvar; split <;> omega

theorem uOf_le (s : Nat) : 2 * uOf s ≤ s := by unfold uOf; omega

theorem mem_padVars {n s : Nat} {y : Var} (h : padOK n (bOf s) s (uOf s) y) :
    y ∈ padVars n s := by
  simp only [padVars, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range]
  cases y with
  | data => exact h.elim
  | lpad l m => exact ⟨l, mem_allBL h.1, .inl ⟨m, h.2, rfl⟩⟩
  | vpad l j m =>
    exact ⟨l, mem_allBL h.1, .inr ⟨j, by have := nvar_le (s := s) l.2; have := h.2.1; omega,
      m, h.2.2, rfl⟩⟩

theorem lift_congr {b s u : Nat} {B : List BLit} {g ch : BLit → Nat}
    (e : ∀ l ∈ B, g l = ch l) : lift b s u B g = lift b s u B ch := by
  funext y
  rcases y with ⟨y, τ⟩
  cases y with
  | data v k =>
    simp only [lift]
    apply propext
    constructor
    · rintro ⟨l, hl, a, c⟩; exact ⟨l, hl, a, e l hl ▸ c⟩
    · rintro ⟨l, hl, a, c⟩; exact ⟨l, hl, a, (e l hl).symm ▸ c⟩
  | lpad l m => rfl
  | vpad l j m =>
    simp only [lift]
    apply propext
    constructor
    · rintro ⟨hl, a, c⟩; exact ⟨hl, e l hl ▸ a, c⟩
    · rintro ⟨hl, a, c⟩; exact ⟨hl, (e l hl).symm ▸ a, c⟩

/-- Every clause of `A_{n,s}` is listed. -/
theorem fa_mem {n s : Nat} {C : Clause Lit} (h : FA n s C) : C ∈ faList n s := by
  rcases h with ⟨B, hB, ch, vch, rfl⟩ | ⟨y, hy, rfl⟩
  · obtain ⟨g, hg, e⟩ := funs_cover (dflt := fun _ => (0:Nat)) (as := List.range 3) ch B
      (fun l hl => by
        have := vch l hl; have := nvar_le (s := s) l.2
        exact List.mem_range.mpr (by omega))
    refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨B, hB, List.mem_map.mpr ⟨g, hg, ?_⟩⟩)
    exact lift_congr e
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨y, mem_padVars hy, rfl⟩)

theorem length_padVars (n s : Nat) : (padVars n s).length ≤ 4 * (n * n) * (s + 3 * uOf s) := by
  have := length_flatMap_le (allBL n) (fun l =>
    (List.range s).map (Var.lpad l) ++
    (List.range 3).flatMap fun j => (List.range (uOf s)).map (Var.vpad l j)) (s + 3 * uOf s)
    (fun l _ => by
      simp only [List.length_append, List.length_map, List.length_range]
      have := length_flatMap_range 3 (uOf s) (fun j => (List.range (uOf s)).map (Var.vpad l j))
        (fun _ _ => by simp)
      omega)
  exact Nat.le_trans this (Nat.mul_le_mul_right _ (length_allBL n))

/-- **Input size.** `A_{n,s}` has at most `27 |F_n| + 4n²(s+3u) ≤ 60 · s · n³` clauses. -/
theorem length_faList (n s : Nat) (hn : 1 ≤ n) (hs : 2 ≤ s) :
    (faList n s).length ≤ 60 * s * (n * n * n) := by
  have a := length_flatMap_le (baseF n) (fun B => (funs (fun _ => 0) (List.range 3) B).map
    (lift (bOf s) s (uOf s) B)) 27 (fun B hB => by
      rw [List.length_map, length_funs, List.length_range]
      have := (baseF_len hB).1
      have := Nat.pow_le_pow_right (show 0 < 3 by omega) this
      simpa using this)
  have b := length_padVars n s
  have c := length_baseF n
  have hu := uOf_le s
  simp only [faList, List.length_append, List.length_map]
  generalize hN : n * n * n = N
  have n2 : n * n ≤ N := hN ▸ Nat.le_mul_of_pos_right _ (by omega)
  have n3 : n * (n * n) = N := hN ▸ (Nat.mul_assoc _ _ _).symm
  simp only [Nat.mul_one] at c
  have b' : 4 * (n * n) * (s + 3 * uOf s) ≤ 4 * N * (3 * s) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ n2) (by omega)
  have e1 : 4 * N * (3 * s) = 12 * (s * N) := by
    have : 4 * N * (3 * s) = (4 * 3) * (s * N) := by ac_rfl
    simpa using this
  have e2 : 60 * s * N = 60 * (s * N) := Nat.mul_assoc _ _ _
  have e3 : 2 * N ≤ s * N := Nat.mul_le_mul_right _ hs
  rw [e2]
  omega

/-- Every variable occurring in a clause of `A_{n,s}` is listed. -/
theorem fa_vars {n s : Nat} {C : Clause Lit} (h : FA n s C) {y : Var} {τ : Bool}
    (hy : C (y, τ)) : y ∈ varList n s := by
  have hb := bOf_cases s
  rcases h with ⟨B, hB, ch, vch, rfl⟩ | ⟨y', hy', rfl⟩
  · cases y with
    | data v k =>
      obtain ⟨l, hl, e, g⟩ := hy
      have k3 : k < bOf s := gad_lt2 hb (vch l hl) g
      refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, mem_allBV ?_,
        List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩⟩)
      exact e ▸ baseF_okV hB hl
    | lpad l m =>
      obtain ⟨hl, hm, _⟩ := hy
      exact List.mem_append_right _ (mem_padVars ⟨baseF_okV hB hl, hm⟩)
    | vpad l j m =>
      obtain ⟨hl, hj, hm, _⟩ := hy
      exact List.mem_append_right _ (mem_padVars ⟨baseF_okV hB hl, hj ▸ vch l hl, hm⟩)
  · have : y = y' := congrArg Prod.fst hy
    subst this
    exact List.mem_append_right _ (mem_padVars hy')

/-- **Number of variables.** `A_{n,s}` has at most `6n² + 4n²(s+3u) ≤ 15 · s · n²` variables. -/
theorem length_varList (n s : Nat) (hs : 2 ≤ s) : (varList n s).length ≤ 15 * s * (n * n) := by
  have a : (dataVars n).length ≤ 2 * (n * n) * 3 := by
    have := length_flatMap_le (allBV n) (fun v => (List.range 3).map (Var.data v)) 3
      (fun _ _ => by simp)
    exact Nat.le_trans this (Nat.mul_le_mul_right _ (length_allBV n))
  have b := length_padVars n s
  have hu := uOf_le s
  simp only [varList, List.length_append]
  generalize n * n = M at a b ⊢
  have b' : 4 * M * (s + 3 * uOf s) ≤ 4 * M * (3 * s) := Nat.mul_le_mul_left _ (by omega)
  have e1 : 4 * M * (3 * s) = 12 * (s * M) := by
    have : 4 * M * (3 * s) = (4 * 3) * (s * M) := by ac_rfl
    simpa using this
  have e2 : 15 * s * M = 15 * (s * M) := Nat.mul_assoc _ _ _
  have e3 : 2 * M ≤ s * M := Nat.mul_le_mul_right _ hs
  rw [e2]
  omega

/-! ## Growth: `(4/3)^w` beats every polynomial -/

theorem pow_gap (w : Nat) : 3 ^ w * 2 ^ (w / 3) ≤ 4 ^ w := by
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 3 ∧ w = 3 * j + r := ⟨w / 3, w % 3, Nat.mod_lt _ (by omega),
    (Nat.div_add_mod w 3).symm⟩
  have hj : (3 * j + r) / 3 = j := by omega
  rw [hj, Nat.pow_add, Nat.pow_add, Nat.pow_mul, Nat.pow_mul]
  have h1 : (3 ^ 3) ^ j * 2 ^ j ≤ (4 ^ 3) ^ j := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by decide) j
  have h2 : 3 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by omega) r
  calc (3 ^ 3) ^ j * 3 ^ r * 2 ^ j = ((3 ^ 3) ^ j * 2 ^ j) * 3 ^ r := by
        rw [Nat.mul_assoc, Nat.mul_comm (3 ^ r), ← Nat.mul_assoc]
    _ ≤ (4 ^ 3) ^ j * 4 ^ r := Nat.mul_le_mul h1 h2

theorem lt_two_pow' (q : Nat) : q + 1 ≤ 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.pow_succ]; omega

/-- For fixed `c, k`, eventually `c · n^k < 2^(n/6)`. -/
theorem poly_lt_exp (c k : Nat) : ∃ N, ∀ n, N ≤ n → c * n ^ k < 2 ^ (n / 6) := by
  let K := 6 * (k + 1)
  let D := c * K ^ k
  refine ⟨K * (D + 1), fun n hn => ?_⟩
  have hK : 0 < K := by omega
  let q := n / K
  have hq : D + 1 ≤ q := (Nat.le_div_iff_mul_le hK).mpr (by rw [Nat.mul_comm]; exact hn)
  have hnq : n < K * (q + 1) := by
    have := Nat.lt_mul_div_succ n hK
    simpa [q, Nat.mul_comm] using this
  -- c n^k ≤ c K^k (q+1)^k = D (q+1)^k < (q+1)^(k+1) ≤ (2^q)^(k+1) = 2^((k+1) q) ≤ 2^(n/6)
  have s1 : c * n ^ k ≤ D * (q + 1) ^ k := by
    have : n ^ k ≤ (K * (q + 1)) ^ k := Nat.pow_le_pow_left (by omega) k
    rw [Nat.mul_pow] at this
    calc c * n ^ k ≤ c * (K ^ k * (q + 1) ^ k) := Nat.mul_le_mul_left _ this
      _ = D * (q + 1) ^ k := by rw [Nat.mul_assoc]
  have s2 : D * (q + 1) ^ k < (q + 1) ^ (k + 1) := by
    rw [Nat.pow_succ, Nat.mul_comm ((q+1)^k)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
  have s3 : (q + 1) ^ (k + 1) ≤ 2 ^ ((k + 1) * q) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left (lt_two_pow' q) _
  have s4 : (k + 1) * q ≤ n / 6 := by
    have : K * q ≤ n := Nat.mul_div_le n K
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have e : K * q = (k + 1) * q * 6 := by
      simp only [K]; rw [Nat.mul_comm 6, Nat.mul_assoc, Nat.mul_comm 6 q, ← Nat.mul_assoc]
    omega
  exact Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt s1 s2)
    (Nat.le_trans s3 (Nat.pow_le_pow_right (by omega) s4))

/-- Lower bound in the form `2^(n/6) ≤ lines`. -/
theorem lowerA_exp (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) {p : List (Entry Lit)}
    (proof : Valid baseCut (FA n s) (allowLow s) p) (refutation : ∃ e ∈ p, e.out = empty) :
    2 ^ (n / 6) ≤ p.length := by
  have h := lowerA n s hn hs proof refutation
  have g := pow_gap (n / 2)
  have e : n / 2 / 3 = n / 6 := by rw [Nat.div_div_eq_div_mul]
  rw [e] at g
  have : 3 ^ (n/2) * 2 ^ (n / 6) ≤ 3 ^ (n/2) * p.length := Nat.le_trans g h
  exact Nat.le_of_mul_le_mul_left this (Nat.pow_pos (by omega))

/-! ## The separation -/

/-- **Theorem 1 (family A, adjacent local separation), every `s ≥ 2`, `n ≥ 3`.**
On the same concrete family `A_{n,s}` (at most `60 s n³` clauses over at most `15 s n²`
variables):
1. there is a refutation in the positive local system with support `s`
   (`allowUp s`) of at most `200 · s · n³` lines;
2. every refutation in the signed local system with support `s - 1` (`allowLow s`) has at
   least `(4/3)^⌊n/2⌋` lines, in the form `4^⌊n/2⌋ ≤ 3^⌊n/2⌋ · lines`, hence `≥ 2^⌊n/6⌋`. -/
theorem separationA (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) :
    (∀ C, FA n s C → C ∈ faList n s) ∧ (faList n s).length ≤ 60 * s * (n * n * n) ∧
    (∀ C, FA n s C → ∀ y τ, C (y, τ) → y ∈ varList n s) ∧
      (varList n s).length ≤ 15 * s * (n * n) ∧
    (∃ p : List (Entry Lit), Tracked false baseCut (FA n s) (allowUp s) p ∧ (∃ e ∈ p, e.out = empty) ∧
      p.length ≤ 200 * s * (n * n * n)) ∧
    (∀ p : List (Entry Lit), Valid baseCut (FA n s) (allowLow s) p → (∃ e ∈ p, e.out = empty) →
      4 ^ (n / 2) ≤ 3 ^ (n / 2) * p.length ∧ 2 ^ (n / 6) ≤ p.length) :=
  ⟨fun _ h => fa_mem h, length_faList n s (by omega) hs, fun _ h _ _ hy => fa_vars h hy,
   length_varList n s hs, upperA n s (by omega) hs,
   fun _ pr ref => ⟨lowerA n s hn hs pr ref, lowerA_exp n s hn hs pr ref⟩⟩

/-- **Asymptotic form.** For every `s ≥ 2` the positive local system with support `s`
refutes `A_{n,s}` in `O(s n³)` lines, while for every polynomial `c · n^k` there is `N`
such that for all `n ≥ N` and all `s ≥ 2`, every refutation of `A_{n,s}` in the signed
local system with support `s - 1` has more than `c · n^k` lines. -/
theorem separationA_asymptotic :
    (∀ n s, 2 ≤ n → 2 ≤ s → ∃ p : List (Entry Lit), Tracked false baseCut (FA n s) (allowUp s) p ∧
      (∃ e ∈ p, e.out = empty) ∧ p.length ≤ 200 * s * (n * n * n)) ∧
    (∀ c k : Nat, ∃ N, ∀ n s, N ≤ n → 2 ≤ s → ∀ p : List (Entry Lit),
      Valid baseCut (FA n s) (allowLow s) p → (∃ e ∈ p, e.out = empty) → c * n ^ k < p.length) := by
  refine ⟨fun n s hn hs => upperA n s hn hs, fun c k => ?_⟩
  obtain ⟨N, hN⟩ := poly_lt_exp c k
  refine ⟨N + 3, fun n s hn hs p pr ref => ?_⟩
  exact Nat.lt_of_lt_of_le (hN n (by omega)) (lowerA_exp n s (by omega) hs pr ref)

end OneMore
