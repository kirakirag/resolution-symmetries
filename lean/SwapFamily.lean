import BaseSim
import LowerBoundA

/-!
# Theorem 1, row S. The signed-swap family `FS n`

Base formula: the ordering CNF `F_n = baseF n` (BaseOrdering.lean).  Every base variable `v`
becomes a block of two data bits `data v 0, data v 1`, with the 2-bit gadget `gadB 2`
already used for `A_{n,s}` (b = 2):
* gadget sign `true`  : variants `D_0 = a0 ∨ ¬a1`, `D_1 = a1 ∨ ¬a0`;
* gadget sign `false` : variants `N⁺ = a0 ∨ a1`,  `N⁻ = ¬a0 ∨ ¬a1`.
The gadget sign of a base literal `l` is `(flip l).2`: order literals are flipped, chain
literals are not.  So a POSITIVE order literal `x_{ji}` is represented by the pure-sign pair
`{a∨b, ¬a∨¬b}` (`x = a XOR b`). Chain variables use the `D`-gadget for
positive and the `N`-gadget for negative chain literals. Their variants are
never exchanged by symmetry.  The lift makes `F_n`'s width bound usable by the restriction
argument of `LowerBoundA` unchanged.

Labels: a main clause is determined by its base clause `B`, the variant choice `ch` on its
literals.  The label is the pair `(B, vals B ch)` where `vals` forgets the variant of the
(unique) positive order literal; its index `label n B ch` in `labelList n` is encoded by
`7·label` positive pads `padV m` (pinned by unit clauses `¬padV m`).
A single shared list of pads suffices. The resulting formula uses `O(n³)` variables.
The projection `baseCut` sets every pad false.
-/

namespace OneMore
open StaticProjection

def isX : BV → Bool
  | .x _ _ => true
  | .z _ _ => false

/-- Gadget orientation: order literals are flipped, chain literals are not. -/
def flip (l : BLit) : BLit := (l.1, xor l.2 (isX l.1))

theorem flip_flip (l : BLit) : flip (flip l) = l := by
  rcases l with ⟨v, σ⟩; cases σ <;> cases h : isX v <;> simp [flip, h]

/-- Swappable literals: positive order literals. -/
def swp (l : BLit) : Bool := isX l.1 && l.2

/-! ## Labels -/

def bits : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (bits k).flatMap fun v => [0 :: v, 1 :: v]

theorem mem_bits : ∀ (v : List Nat), (∀ a ∈ v, a < 2) → v ∈ bits v.length
  | [], _ => by simp [bits]
  | a :: v, h => by
    simp only [bits, List.length_cons, List.mem_flatMap]
    refine ⟨v, mem_bits v (fun b hb => h b (List.mem_cons_of_mem _ hb)), ?_⟩
    have := h a List.mem_cons_self
    have : a = 0 ∨ a = 1 := by omega
    rcases this with rfl | rfl <;> simp

theorem length_bits : ∀ k, (bits k).length ≤ 2 ^ k
  | 0 => by simp [bits]
  | k+1 => by
    have h := length_flatMap_le (bits k) (fun v => [0 :: v, 1 :: v]) 2 (fun _ _ => by simp)
    have := length_bits k
    simp only [bits]
    rw [Nat.pow_succ]
    exact Nat.le_trans h (Nat.mul_le_mul_right _ this)

def vals (B : List BLit) (ch : BLit → Nat) : List Nat := B.map fun l => if swp l then 0 else ch l

def labelList (n : Nat) : List (List BLit × List Nat) :=
  (baseF n).flatMap fun B => (bits B.length).map fun v => (B, v)

def label (n : Nat) (B : List BLit) (ch : BLit → Nat) : Nat := (labelList n).idxOf (B, vals B ch)

theorem mem_labelList {n : Nat} {B : List BLit} (hB : B ∈ baseF n) {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < 2) : (B, vals B ch) ∈ labelList n := by
  simp only [labelList, List.mem_flatMap, List.mem_map]
  refine ⟨B, hB, vals B ch, ?_, rfl⟩
  have := mem_bits (vals B ch) (by
    simp only [vals, List.mem_map]
    rintro a ⟨l, hl, rfl⟩
    split
    · omega
    · exact vch l hl)
  simpa [vals] using this

theorem idxOf_inj' {α : Type} [BEq α] [LawfulBEq α] :
    ∀ {L : List α} {a b : α}, a ∈ L → b ∈ L → L.idxOf a = L.idxOf b → a = b
  | [], _, _, h, _, _ => by simp at h
  | c :: L, a, b, ha, hb, e => by
    rw [List.idxOf_cons, List.idxOf_cons] at e
    by_cases hca : c = a <;> by_cases hcb : c = b
    · exact hca.symm.trans hcb
    · simp_all
    · simp_all
    · simp only [beq_iff_eq, hca, hcb, ite_false, Nat.add_right_cancel_iff] at e
      have ha' : a ∈ L := by
        rcases List.mem_cons.mp ha with h | h
        · exact absurd h.symm hca
        · exact h
      have hb' : b ∈ L := by
        rcases List.mem_cons.mp hb with h | h
        · exact absurd h.symm hcb
        · exact h
      exact idxOf_inj' ha' hb' e

theorem label_lt {n : Nat} {B : List BLit} (hB : B ∈ baseF n) {ch : BLit → Nat}
    (vch : ∀ l ∈ B, ch l < 2) : label n B ch < (labelList n).length :=
  List.idxOf_lt_length_of_mem (mem_labelList hB vch)

theorem length_labelList (n : Nat) : (labelList n).length ≤ 8 * (baseF n).length := by
  have := length_flatMap_le (baseF n) (fun B => (bits B.length).map fun v => (B, v)) 8
    (fun B hB => by
      rw [List.length_map]
      refine Nat.le_trans (length_bits _) ?_
      have := Nat.pow_le_pow_right (show 0 < 2 by omega) (baseF_len hB).1
      simpa using this)
  simp only [labelList]; omega

/-! ## Clauses -/

def padV (m : Nat) : Var := .lpad (.z 0 0, true) m

/-- The two data literals of gadget variant `j` of gadget sign `σ` on block `v`. -/
def gl (σ : Bool) (j : Nat) (v : BV) : List Lit :=
  [(.data v 0, j == 0), (.data v 1, if σ then j == 1 else j == 0)]

def dataList (B : List BLit) (ch : BLit → Nat) : List Lit :=
  B.flatMap fun l => gl (flip l).2 (ch l) l.1

def mainList (n : Nat) (B : List BLit) (ch : BLit → Nat) : List Lit :=
  dataList B ch ++ (List.range (7 * label n B ch)).map fun m => (padV m, true)

def mainS (n : Nat) (B : List BLit) (ch : BLit → Nat) : Clause Lit := fun y => y ∈ mainList n B ch

/-- **Family S of Theorem 1.** Main clauses (base clause `B ∈ F_n`, variant choice `ch`
with values `< 2`, padded by its label) and pins `¬padV m`. -/
def FS (n : Nat) : Family Lit := fun C =>
  (∃ B ∈ baseF n, ∃ ch : BLit → Nat, (∀ l ∈ B, ch l < 2) ∧ C = mainS n B ch) ∨
  (∃ m, m < 7 * (labelList n).length ∧ C = unitC (padV m))

theorem mem_gl {σ : Bool} {j : Nat} (hj : j < 2) {v w : BV} {k : Nat} {τ : Bool} :
    (.data w k, τ) ∈ gl σ j v ↔ w = v ∧ gadB 2 σ j k τ = true := by
  have : j = 0 ∨ j = 1 := by omega
  rcases this with rfl | rfl <;> cases σ <;>
    rcases (show k = 0 ∨ k = 1 ∨ 2 ≤ k by omega) with rfl | rfl | hk <;> cases τ <;>
    simp [gl, gadB] <;> omega

theorem data_of_mem_gl {σ : Bool} {j : Nat} {v : BV} {y : Lit} (h : y ∈ gl σ j v) :
    ∃ k, y.1 = .data v k := by
  simp only [gl, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

/-! ## The pad-free data lift in the orientation of the gadgets -/

def fch (ch : BLit → Nat) : BLit → Nat := fun l => ch (flip l)
def fE (E : BLit → Prop) : BLit → Prop := fun l => E (flip l)

/-- Pad-free lift of a base line `E` (literals of `F_n`) with variant choice `ch`
(indexed by base literals). -/
def DLS (ch : BLit → Nat) (E : BLit → Prop) : Clause Lit := DL 2 (fch ch) (fE E)

theorem DLS_data {ch : BLit → Nat} {E : BLit → Prop} {v : BV} {k : Nat} {τ : Bool} :
    DLS ch E (.data v k, τ) ↔ ∃ l, E l ∧ l.1 = v ∧ gadB 2 (flip l).2 (ch l) k τ = true := by
  simp only [DLS, DL, LL, fE, fch, emptyG, Bool.false_eq_true, and_false, or_false]
  constructor
  · rintro ⟨l, a, b, c⟩
    exact ⟨flip l, a, b, by rw [flip_flip]; exact c⟩
  · rintro ⟨l, a, b, c⟩
    exact ⟨flip l, by rw [flip_flip]; exact a, b, by rw [flip_flip]; exact c⟩

theorem project_main {n : Nat} {B : List BLit} {ch : BLit → Nat} (vch : ∀ l ∈ B, ch l < 2) :
    project baseCut (mainS n B ch) = DLS ch (· ∈ B) := by
  funext y
  rcases y with ⟨y, τ⟩
  cases y with
  | data v k =>
    simp only [project, baseCut, isData, true_and, mainS, mainList, List.mem_append,
      List.mem_map, List.mem_range]
    apply propext
    rw [DLS_data]
    constructor
    · rintro (h | ⟨m, _, e⟩)
      · simp only [dataList, List.mem_flatMap] at h
        obtain ⟨l, hl, hm⟩ := h
        obtain ⟨e, g⟩ := (mem_gl (vch l hl)).mp hm
        exact ⟨l, hl, e.symm, g⟩
      · simp [padV] at e
    · rintro ⟨l, hl, e, g⟩
      left
      simp only [dataList, List.mem_flatMap]
      exact ⟨l, hl, (mem_gl (vch l hl)).mpr ⟨e.symm, g⟩⟩
  | lpad l m => simp [project, baseCut, isData, DLS, DL, LL]
  | vpad l j m => simp [project, baseCut, isData, DLS, DL, LL]

end OneMore
