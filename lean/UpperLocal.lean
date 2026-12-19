import LocalMoves

/-!
# Simulation of one base resolution step with local moves and explicit supports

Lines are entries `⟨Γ, C⟩` of `VP n s` (= `Tracked false baseCut (FA n s) (allowUp s)`), with
the support `Γ` an arbitrary subfamily of the input.  `one_repG` derives one representative
of a lifted resolvent, for every `s ≥ 2` (`b = 2`: 1 local rotation + 3 resolutions;
`b = 3`: 2 local rotations + 5 resolutions), provided the support of the positive parent is
mapped into the inputs by the local rotations (hypothesis `img`).
-/

namespace OneMore
open StaticProjection

abbrev EG (Γ : Family Lit) (C : Clause Lit) : Entry Lit := ⟨Γ, C⟩

theorem vg_input {n s : Nat} {p : List (Entry Lit)} {Γ : Family Lit} {C : Clause Lit}
    (hp : VP n s p) (hF : Sub Γ (FA n s)) (h : Γ C) : VP n s (EG Γ C :: p) :=
  .push hp (.input C _ h hF)

theorem vg_cut {n s : Nat} {p : List (Entry Lit)} {Γ1 Γ2 Γ : Family Lit} {C1 C2 : Clause Lit}
    {q : Lit} (hp : VP n s p) (h1 : EG Γ1 C1 ∈ p) (h2 : EG Γ2 C2 ∈ p)
    (pv : Pivot baseCut C1 C2 q) (s1 : Sub Γ1 Γ) (s2 : Sub Γ2 Γ) (hF : Sub Γ (FA n s)) :
    VP n s (EG Γ (resolve baseCut C1 C2 q) :: p) :=
  .push hp (.cut _ _ q _ h1 h2 pv s1 s2 hF)

theorem vg_copy {n s : Nat} {p : List (Entry Lit)} {Γ Γ' : Family Lit} {C : Clause Lit}
    {σ : Perm baseCut} (hp : VP n s p) (h : EG Γ C ∈ p) (al : allowUp s σ)
    (old : Sub Γ Γ') (img : ∀ D, Γ D → Γ' (rename σ D)) (hF : Sub Γ' (FA n s)) :
    VP n s (EG Γ' (rename σ C) :: p) :=
  .push hp (.copy _ σ _ h al (by rintro _ ⟨A,hA,rfl⟩; exact img A hA) hF old (by simp))

theorem stepG_cut {n s : Nat} {ch : BLit → Nat} {p : List (Entry Lit)} (hp : VP n s p)
    {Γ1 Γ2 Γ : Family Lit} (s1 : Sub Γ1 Γ) (s2 : Sub Γ2 Γ) (hF : Sub Γ (FA n s))
    {E1 E2 Er : BLit → Prop} {x : BV} {G1 G2 Gr : Nat → Bool → Bool}
    (m1 : EG Γ1 (LL (bOf s) ch E1 x G1) ∈ p) (m2 : EG Γ2 (LL (bOf s) ch E2 x G2) ∈ p)
    (a1 : Avoid E1 x) (a2 : Avoid E2 x) (uq : Uniq (Un E1 E2)) (hEr : ∀ l, Un E1 E2 l ↔ Er l)
    {k0 : Nat} {τ0 : Bool} (hk0 : k0 < bOf s) (g1 : G1 k0 τ0 = true) (g2 : G2 k0 (!τ0) = true)
    (gu : ∀ k, k < bOf s → ∀ τ, G1 k τ = true → G2 k (!τ) = true → k = k0 ∧ τ = τ0)
    (gr : ∀ k, k < bOf s → ∀ τ, comb G1 G2 k0 τ0 k τ = Gr k τ) :
    VP n s (EG Γ (LL (bOf s) ch Er x Gr) :: p) := by
  have h := vg_cut hp m1 m2 (LL_pivot (bOf_cases s) a1 a2 uq hk0 g1 g2 gu) s1 s2 hF
  rw [LL_resolve a1 a2, LL_congr hEr gr] at h
  exact h

theorem stepG_copy {n s : Nat} (hs : 2 ≤ s) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : VP n s p) {ΓA Γ : Family Lit} {E : BLit → Prop} {x : BV}
    {G G' : Nat → Bool → Bool}
    (m : EG ΓA (LL (bOf s) ch E x G) ∈ p) (a : Avoid E x) (j : Nat) (hj : j < bOf s)
    (hj0 : j ≠ 0)
    (old : Sub ΓA Γ) (img : ∀ D, ΓA D → Γ (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D))
    (hF : Sub Γ (FA n s))
    (hg : ∀ k, k < bOf s → ∀ τ, G (unrotK (bOf s) j k) τ = G' k τ) :
    VP n s (EG Γ (LL (bOf s) ch E x G') :: p) := by
  have h := vg_copy hp m (rotL_allow hs x j hj hj0) old img hF
  rw [LL_renameL (bOf_cases s) a j hj hj0, LL_congr (fun _ => Iff.rfl) hg] at h
  exact h

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Two-bit script: one local rotation, three resolutions. -/
theorem one_rep2G {n s : Nat} (hs : 2 ≤ s) (hb : bOf s = 2) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : VP n s p) {ΓA ΓB ΓM Γ : Family Lit}
    {A B : BLit → Prop} {x : BV}
    (sA : Sub ΓA Γ) (sB : Sub ΓB Γ) (sM : Sub ΓM Γ) (hF : Sub Γ (FA n s))
    (img : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0), ∀ D, ΓA D →
      Γ (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D))
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)) ∈ p)
    (mP : EG ΓB (LL (bOf s) ch B x (Np (bOf s))) ∈ p)
    (mM : EG ΓM (LL (bOf s) ch B x (Nm (bOf s))) ∈ p) :
    ∃ q, Ext n s p q 4 ∧ EG Γ (LL (bOf s) ch (Un A B) x emptyG) ∈ q := by
  have uqBA : Uniq (Un B A) := fun l1 l2 h1 h2 e =>
    uq l1 l2 (h1.elim .inr .inl) (h2.elim .inr .inl) e
  have aU : Avoid (Un B A) x := fun l h => h.elim (aB l) (aA l)
  have rf : Sub Γ Γ := fun _ x => x
  have s1 := stepG_copy hs hp mA aA 1 (by omega) (by omega) sA (img 1 _ _) hF (G' := Dg (bOf s) 1)
    (by (try rw [hb]); decide)
  have s2 := stepG_cut (Gr := fun k τ => k == 0 && τ) (Er := Un B A) s1 sB sA hF
    (List.mem_cons_of_mem _ mP) (List.mem_cons_of_mem _ mA) aB aA uqBA (fun _ => Iff.rfl)
    (k0 := 1) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s3 := stepG_cut (Gr := fun k τ => k == 0 && !τ) (Er := Un B A) s2 sM rf hF
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mM))
    (List.mem_cons_of_mem _ List.mem_cons_self)
    aB aA uqBA (fun _ => Iff.rfl)
    (k0 := 1) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s4 := stepG_cut (Gr := emptyG) (Er := Un A B) s3 rf rf hF
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    aU aU (fun l1 l2 h1 h2 e => uqBA l1 l2 (h1.elim id id) (h2.elim id id) e)
    (fun l => ⟨fun h => h.elim (fun h => h.elim .inr .inl) (fun h => h.elim .inr .inl),
      fun h => .inl (h.elim .inr .inl)⟩)
    (k0 := 0) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  exact ⟨_, ((Ext.push s1).trans (Ext.push s2)).trans ((Ext.push s3).trans (Ext.push s4)),
    List.mem_cons_self⟩

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
/-- Three-bit script: two local rotations, five resolutions. -/
theorem one_rep3G {n s : Nat} (hs : 2 ≤ s) (hb : bOf s = 3) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : VP n s p) {ΓA ΓB ΓM Γ : Family Lit}
    {A B : BLit → Prop} {x : BV}
    (sA : Sub ΓA Γ) (sB : Sub ΓB Γ) (sM : Sub ΓM Γ) (hF : Sub Γ (FA n s))
    (img : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0), ∀ D, ΓA D →
      Γ (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D))
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)) ∈ p)
    (mP : EG ΓB (LL (bOf s) ch B x (Np (bOf s))) ∈ p)
    (mM : EG ΓM (LL (bOf s) ch B x (Nm (bOf s))) ∈ p) :
    ∃ q, Ext n s p q 7 ∧ EG Γ (LL (bOf s) ch (Un A B) x emptyG) ∈ q := by
  have uqBA : Uniq (Un B A) := fun l1 l2 h1 h2 e =>
    uq l1 l2 (h1.elim .inr .inl) (h2.elim .inr .inl) e
  have aU : Avoid (Un B A) x := fun l h => h.elim (aB l) (aA l)
  have uqU : Uniq (Un (Un B A) A) := fun l1 l2 h1 h2 e =>
    uqBA l1 l2 (h1.elim id .inr) (h2.elim id .inr) e
  have eU : ∀ l, Un (Un B A) A l ↔ Un B A l :=
    fun l => ⟨fun h => h.elim id .inr, fun h => .inl h⟩
  have rf : Sub Γ Γ := fun _ x => x
  have s1 := stepG_copy hs hp mA aA 1 (by omega) (by omega) sA (img 1 _ _) hF (G' := Dg (bOf s) 1)
    (by (try rw [hb]); decide)
  have s2 := stepG_copy hs s1 (List.mem_cons_of_mem _ mA) aA 2 (by omega) (by omega)
    sA (img 2 _ _) hF (G' := Dg (bOf s) 2) (by (try rw [hb]); decide)
  have s3 := stepG_cut (Gr := fun k τ => (k == 0 || k == 1) && τ) (Er := Un B A) s2 sB rf hF
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mP)) (List.mem_cons_of_mem _ List.mem_cons_self)
    aB aA uqBA (fun _ => Iff.rfl) (k0 := 2) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s4 := stepG_cut (Gr := fun k τ => k == 0 && τ) (Er := Un B A) s3 rf sA hF
    List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mA)))
    aU aA uqU eU (k0 := 1) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s5 := stepG_cut (Gr := fun k τ => (k == 0 || k == 2) && !τ) (Er := Un B A) s4 sM rf hF
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ mM))))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
    aB aA uqBA (fun _ => Iff.rfl) (k0 := 1) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s6 := stepG_cut (Gr := fun k τ => k == 0 && !τ) (Er := Un B A) s5 rf rf hF
    List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
    aU aA uqU eU (k0 := 2) (τ0 := false) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  have s7 := stepG_cut (Gr := emptyG) (Er := Un A B) s6 rf rf hF
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) List.mem_cons_self
    aU aU (fun l1 l2 h1 h2 e => uqBA l1 l2 (h1.elim id id) (h2.elim id id) e)
    (fun l => ⟨fun h => h.elim (fun h => h.elim .inr .inl) (fun h => h.elim .inr .inl),
      fun h => .inl (h.elim .inr .inl)⟩)
    (k0 := 0) (τ0 := true) (by omega)
    (by (try rw [hb]); decide) (by (try rw [hb]); decide) (by (try rw [hb]); decide)
    (by (try rw [hb]); decide)
  exact ⟨_, (((Ext.push s1).trans (Ext.push s2)).trans ((Ext.push s3).trans (Ext.push s4))).trans
    (((Ext.push s5).trans (Ext.push s6)).trans (Ext.push s7)), List.mem_cons_self⟩

/-- Uniform form, every `s ≥ 2`: at most 7 new lines. -/
theorem one_repG {n s : Nat} (hs : 2 ≤ s) {ch : BLit → Nat}
    {p : List (Entry Lit)} (hp : VP n s p) {ΓA ΓB ΓM Γ : Family Lit}
    {A B : BLit → Prop} {x : BV}
    (sA : Sub ΓA Γ) (sB : Sub ΓB Γ) (sM : Sub ΓM Γ) (hF : Sub Γ (FA n s))
    (img : ∀ j (hj : j < bOf s) (hj0 : j ≠ 0), ∀ D, ΓA D →
      Γ (rename (rotL (bOf s) (uOf s) (bOf_cases s) x j hj hj0) D))
    (aA : Avoid A x) (aB : Avoid B x) (uq : Uniq (Un A B))
    (mA : EG ΓA (LL (bOf s) ch A x (Dg (bOf s) 0)) ∈ p)
    (mP : EG ΓB (LL (bOf s) ch B x (Np (bOf s))) ∈ p)
    (mM : EG ΓM (LL (bOf s) ch B x (Nm (bOf s))) ∈ p) :
    ∃ q, Ext n s p q 7 ∧ EG Γ (LL (bOf s) ch (Un A B) x emptyG) ∈ q := by
  rcases bOf_cases s with hb | hb
  · obtain ⟨q, hq, m⟩ := one_rep2G hs hb hp sA sB sM hF img aA aB uq mA mP mM
    exact ⟨q, ⟨hq.1, hq.2.1, by have := hq.2.2; omega⟩, m⟩
  · exact one_rep3G hs hb hp sA sB sM hF img aA aB uq mA mP mM

end OneMore
