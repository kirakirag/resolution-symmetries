import Explicit
import OneNegation

/- Independent strengthened checks of the local and signed-swap claims.
   Tracked rules on the upper side retain source dependencies, with axioms
   made available explicitly. Loose rules on the lower side allow arbitrary
   weakening and multiple clashing literal pairs. Time/length is counted in
   proof lines, with the most recent line at the head. -/
namespace Review
open StaticProjection OneMore

theorem unitClean (y : Var) : Clean baseCut (unitC y) := by
  rintro _ rfl
  simp [unitC,baseCut,negL]

theorem cleanA (n s : Nat) : ∀ C, FA n s C → Clean baseCut C := by
  rintro _ (⟨B,hB,ch,_,rfl⟩|⟨y,_,rfl⟩)
  · rintro ⟨v,t⟩ h g
    cases v with
    | data x k =>
      obtain ⟨l,hl,e,a⟩ := h
      obtain ⟨m,hm,f,b⟩ := g
      have eql := baseF_uniq hB hl hm (e.trans f.symm)
      subst m
      exact gad_nc (bOf_cases s) a b
    | lpad l j => cases t <;> simp [baseCut, negL, lift] at h g
    | vpad l j m => cases t <;> simp [baseCut, negL, lift] at h g
  · exact unitClean _

theorem cleanS (n : Nat) : ∀ C, FS n C → Clean baseCut C := by
  rintro _ (⟨B,hB,ch,hc,rfl⟩|⟨m,_,rfl⟩)
  · rintro ⟨v,t⟩ h g
    change (v,t) ∈ mainList n B ch at h
    change (v,!t) ∈ mainList n B ch at g
    rcases (mem_mainList hc).mp h with ⟨w,k,rfl,l,hl,e,a⟩|⟨m,_,rfl,rfl⟩
    · rcases (mem_mainList hc).mp g with ⟨w',k',eq,l',hl',e',a'⟩|⟨m,_,eq,_⟩
      · cases eq
        have eql := baseF_uniq hB hl hl' (e.trans e'.symm)
        subst l'
        exact gad_nc (.inl rfl) a a'
      · cases eq
    · rcases (mem_mainList hc).mp g with ⟨w,k,eq,_⟩|⟨m',_,_,u⟩
      · cases eq
      · cases u
  · exact unitClean _

theorem cleanTree {F : Family Lit} {C : Clause Lit} (h : Derives baseCut F C)
    (inputs : ∀ A, F A → Clean baseCut A) : Clean baseCut C := by
  induction h with
  | leaf a => exact inputs _ a
  | @cut A B x _ _ pv a b =>
    rintro y (⟨u,ne⟩|⟨u,ne⟩) (⟨v,nt⟩|⟨v,nt⟩)
    · exact a y u v
    · exact ne (pv.unique y u v)
    · exact nt (pv.unique _ v (by rw [baseCut.inv]; exact u))
    · exact b y u v

/-- All lines have a finite interpretation on the same variable list as the inputs. -/
theorem finiteLines {F : Family Lit} {r : Perm baseCut → Prop} {p : List (Entry Lit)}
    {xs : List Var} (v : Valid baseCut F r p)
    (cover : ∀ C, F C → ∀ y t, C (y,t) → y ∈ xs)
    (clean : ∀ C, F C → Clean baseCut C) :
    ∀ e ∈ p, Clean baseCut e.out ∧ ∀ y t, e.out (y,t) → y ∈ xs := by
  intro e mem
  obtain ⟨sub,pr⟩ := unpack v e mem
  have t := pr.weakenInputs sub
  refine ⟨cleanTree t clean,?_⟩
  intro y u a
  obtain ⟨C,c,b⟩ := provenance t _ a
  exact cover C c y u b

def Hard (F : Family Lit) (r : Perm baseCut → Prop) (n : Nat) :=
  ∀ p : List (Entry Lit), Loose baseCut F r p → Refutes p →
    4^(n/2) ≤ 3^(n/2) * p.length ∧ 2^(n/6) ≤ p.length

theorem promote {F : Family Lit} {r : Perm baseCut → Prop} {n : Nat}
    (h : ∀ p : List (Entry Lit), Valid baseCut F r p → Refutes p →
       4^(n/2) ≤ 3^(n/2) * p.length) : Hard F r n := by
  intro p v ref
  obtain ⟨q,u,eq,le⟩ := normalizeRef v ref
  have bound := Nat.le_trans (h q u eq) (Nat.mul_le_mul_left _ le)
  have g := pow_gap (n / 2)
  rw [Nat.div_div_eq_div_mul] at g
  exact ⟨bound, Nat.le_of_mul_le_mul_left (Nat.le_trans g bound) (Nat.pow_pos (by decide))⟩

theorem harder {F : Family Lit} {r t : Perm baseCut → Prop} {n : Nat}
    (h : Hard F r n) (sub : ∀ σ, t σ → r σ) : Hard F t n := by
  intro p v ref
  suffices w : Loose baseCut F r p from h p w ref
  clear ref
  induction v with
  | nil => exact .nil
  | push _ st ih =>
    apply Loose.push ih
    cases st with
    | input _ _ a b => exact .input _ _ a b
    | cut i j x G a b c e f u v => exact .cut i j x G a b c e f u v
    | copy i σ G a al u v => exact .copy i σ G a (sub σ al) u v
    | widen i G C a b c e => exact .widen i G C a b c e

/-- The lower bound is not vacuous. It even holds in the presence of tautologies and
    weakening. The upper cost pays for loading every input clause first. -/
theorem auditedLocal (n s : Nat) (hn : 3 ≤ n) (hs : 2 ≤ s) :
    Unsat (FA n s) ∧
    (∀ rule, ∃ p, Valid baseCut (FA n s) rule p ∧ Refutes p) ∧
    Short false baseCut (FA n s) (allowUp s) (260 * s * (n*n*n)) ∧
    Hard (FA n s) (allowLow s) n ∧
    (varList n s).length ≤ 15 * s * (n*n) ∧
    ∀ (rule : Perm baseCut → Prop) p, Valid baseCut (FA n s) rule p →
      ∀ e ∈ p, Clean baseCut e.out ∧ ∀ y t, e.out (y,t) → y ∈ varList n s := by
  obtain ⟨fc,lc,vc,lv,⟨p,v,e,le⟩,lo⟩ := separationA n s hn hs
  have sh : Short false baseCut (FA n s) (allowUp s) (260 * s * (n*n*n)) := by
    apply expose v e fc
    calc
      _ ≤ 200 * s * (n*n*n) + 60 * s * (n*n*n) := Nat.add_le_add le lc
      _ = _ := by rw [← Nat.add_mul,← Nat.add_mul]
  exact ⟨sound sh.ordinary,noVacuity sh.ordinary,sh,
    promote (fun t vt et => (lo t vt et).1),lv,
    fun _ _ pr => finiteLines pr vc (cleanA n s)⟩

/-- The actual global move is the negated transposition on an order pair.
    Even one sign reversal per local move, with unlimited renamings, is hard. -/
theorem auditedSwap (n : Nat) (hn : 3 ≤ n) :
    Unsat (FS n) ∧
    (∀ rule, ∃ p, Valid baseCut (FS n) rule p ∧ Refutes p) ∧
    Short true baseCut (FS n) (allowSw n) (10200 * (n*n*n * (n*n*n))) ∧
    Hard (FS n) OneNeg n ∧ Hard (FS n) allowPos n ∧
    Hard (FS n) (SupportAtMost Prod.fst 1) n ∧
    (varS n).length ≤ 200 * (n*n*n) ∧
    ∀ (rule : Perm baseCut → Prop) p, Valid baseCut (FS n) rule p →
      ∀ e ∈ p, Clean baseCut e.out ∧ ∀ y t, e.out (y,t) → y ∈ varS n := by
  obtain ⟨fc,lc,vc,lv,⟨p,v,e,le⟩,_⟩ := separationS n hn
  have sh : Short true baseCut (FS n) (allowSw n) (10200 * (n*n*n * (n*n*n))) := by
    apply expose v e fc
    let m := n*n*n
    have mp : 0 < m := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    have mm : m ≤ m*m := by simpa using Nat.mul_le_mul_left m (show 1 ≤ m from mp)
    calc
      _ ≤ 10000 * (m*m) + 200 * (m*m) := Nat.add_le_add le (Nat.le_trans lc (Nat.mul_le_mul_left 200 mm))
      _ = _ := by rw [← Nat.add_mul]
  have h : Hard (FS n) OneNeg n := promote (fun _ => oneNegHard n hn)
  exact ⟨sound sh.ordinary,noVacuity sh.ordinary,sh,h,harder h (fun _ => purePositive),
    harder h (fun _ => smallSupport),lv,fun _ _ pr => finiteLines pr vc (cleanS n)⟩

#print axioms auditedLocal
#print axioms auditedSwap
end Review
