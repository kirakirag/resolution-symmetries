import ExactSize

/-! The variable count N in the budget is the exact number of occurring names.
The threshold in logarithmic_support is uniform over all k between 1 and
floor(log₂ N). In particular no regularity of a function k(N) is needed. -/
namespace Hierarchies
open OneMore StaticProjection Review

/-- Use the largest ordering parameter that fits the variable allowance. -/
def orderSize (N k : Nat) := (N / (15 * (k+1))).sqrt

/-- A pointwise statement that permits budgets up to a constant times the
cube root of the number of variables. -/
theorem exact_local (N k : Nat) (hk : 1 ≤ k) (room : (15 * (k+1))^3 ≤ N) :
    let n := orderSize N k
    15 * (k+1) ≤ n ∧ N < 4 * n^3 ∧ n ≤ N ∧
    ∃ F, Exactly F N ∧ Unsat F ∧
      Short false baseCut F (allowUp (k+1)) (18 * N * n) ∧
      Hard F (SupportAtMost Prod.fst k) n := by
  let D := 15 * (k+1)
  let n := orderSize N k
  have pos : 0 < D := by unfold D; omega
  have lo : D * D ≤ N / D := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    simpa only [D,Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using room
  have hi : N / D < (n+1)*(n+1) := Nat.lt_succ_sqrt _
  have dn : D ≤ n := by
    apply Nat.le_of_not_gt
    intro e
    have := Nat.mul_le_mul (Nat.succ_le_of_lt e) (Nat.succ_le_of_lt e)
    exact Nat.not_lt_of_ge (Nat.le_trans this lo) hi
  have hn : 3 ≤ n := by unfold D at dn; omega
  have upper : N < 4 * n^3 := by
    have a : n+1 ≤ 2*n := by omega
    calc
      N < (n+1)*(n+1)*D := (Nat.div_lt_iff_lt_mul pos).mp hi
      _ ≤ (2*n)*(2*n)*n := Nat.mul_le_mul (Nat.mul_le_mul a a) dn
      _ = 4*n^3 := by
        rw [show (4:Nat) = 2*2 by decide, show n^3 = n*n*n by simp [Nat.pow_succ]]
        ac_rfl
  have fit : D * (n*n) ≤ N := by
    rw [Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le pos).mp (Nat.sqrt_le _)
  have nn : n ≤ N := Nat.le_trans (Nat.le_mul_of_pos_right n (by omega : 0 < n))
    (Nat.le_trans (Nat.le_mul_of_pos_left (n*n) pos) fit)
  have small : 260 * (k+1) * (n*n*n) + N ≤ 18 * N * n := by
    have yn : 15 * ((k+1) * (n*n*n)) ≤ N*n := by
      simpa only [D,Nat.mul_assoc] using Nat.mul_le_mul_right n fit
    have bot := Nat.mul_le_mul_left N hn
    rw [Nat.mul_comm N 3] at bot
    rw [Nat.mul_assoc 260, Nat.mul_assoc 18]
    omega
  obtain ⟨F,ex,unsat,⟨e,p,v,zero,len⟩,hard⟩ :=
    scheduled (fun _ => k) n N hn hk fit
  exact ⟨dn,upper,nn,F,ex,unsat,⟨e,p,v,zero,Nat.le_trans len small⟩,hard⟩

private theorem log_fits : ∃ T, ∀ N k : Nat, T ≤ N → 1 ≤ k → k ≤ N.log2 →
    (15 * (k+1))^3 ≤ N := by
  obtain ⟨B,h⟩ := poly_lt_exp (30^3) 3
  refine ⟨(15*(B+1))^3+1, fun N k hn hk lg => ?_⟩
  by_cases b : B ≤ k
  · have pw : 2^k ≤ N := (Nat.le_log2 (by omega : N ≠ 0)).mp lg
    calc
      (15 * (k+1))^3 ≤ (30*k)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 30^3 * k^3 := Nat.mul_pow _ _ _
      _ ≤ 2^(k/6) := Nat.le_of_lt (h k b)
      _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ N := pw
  · exact Nat.le_trans (Nat.pow_le_pow_left (show 15*(k+1) ≤ 15*(B+1) by omega) 3)
      (by omega)

/-- For each polynomial in the actual number N of variables, eventually all
budgets satisfying the cubic fit condition admit the adjacent separation. The upper length
is at most 18 N². Even the weaker exponential lower bound beats c N^d. -/
theorem cube_root_support (c d : Nat) :
    ∃ T, ∀ N k : Nat, T ≤ N → 1 ≤ k → (15*(k+1))^3 ≤ N →
    let n := orderSize N k
    c * N^d < 2^(n/6) ∧
    ∃ F, Exactly F N ∧ Unsat F ∧
      Short false baseCut F (allowUp (k+1)) (18 * N^2) ∧
      Hard F (SupportAtMost Prod.fst k) n := by
  obtain ⟨B,beat⟩ := poly_lt_exp (c*4^d) (3*d)
  refine ⟨4*B^3, fun N k hn hk room => ?_⟩
  let n := orderSize N k
  obtain ⟨_,bound,nn,F,ex,unsat,⟨e,p,v,zero,len⟩,hard⟩ :=
    exact_local N k hk room
  have bn : B ≤ n := by
    apply Nat.le_of_not_gt
    intro below
    have hx : N < 4*B^3 := Nat.lt_of_lt_of_le bound
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt below) 3))
    omega
  have gap : c * N^d < 2^(n/6) := by
    calc
      c * N^d ≤ c * (4*n^3)^d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt bound) _)
      _ = (c*4^d) * n^(3*d) := by rw [Nat.mul_pow,Nat.pow_mul,Nat.mul_assoc]
      _ < 2^(n/6) := beat n bn
  have le : 18*N*n ≤ 18*N^2 := by
    rw [show N^2 = N*N by simp [Nat.pow_succ], ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ nn
  exact ⟨gap,F,ex,unsat,⟨e,p,v,zero,Nat.le_trans len le⟩,hard⟩

/-- For each polynomial in the actual number N of variables, eventually all
budgets up to floor(log₂ N) admit the adjacent separation. The upper length
is at most 18 N². Even the weaker exponential lower bound beats c N^d. -/
theorem logarithmic_support (c d : Nat) :
    ∃ T, ∀ N k : Nat, T ≤ N → 1 ≤ k → k ≤ N.log2 →
    let n := orderSize N k
    c * N^d < 2^(n/6) ∧
    ∃ F, Exactly F N ∧ Unsat F ∧
      Short false baseCut F (allowUp (k+1)) (18 * N^2) ∧
      Hard F (SupportAtMost Prod.fst k) n := by
  obtain ⟨T,fit⟩ := log_fits
  obtain ⟨B,h⟩ := cube_root_support c d
  exact ⟨T+B, fun N k hn hk lg => h N k (by omega) hk (fit N k (by omega) hk lg)⟩

#print axioms exact_local
#print axioms cube_root_support
#print axioms logarithmic_support
end Hierarchies
