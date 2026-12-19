import Semantics

/- A broader lower-bound calculus. It permits tautologies, arbitrary extra literals
   (including weakening), and every pivot pair, not only unique pairs. The
   normalization keeps a subclause of each non-tautological line, retaining or
   shrinking that line's support. -/
namespace Review
open StaticProjection
variable {L : Type}

def Clean (d : Cut L) (C : Clause L) := ∀ x, C x → ¬ C (d.neg x)

inductive LooseStep (d : Cut L) (F : Family L) (R : Perm d → Prop)
    (p : List (Entry L)) : Entry L → Prop
  | input (A : Clause L) (G : Family L) : G A → Sub G F → LooseStep d F R p ⟨G,A⟩
  | cut (i j : Entry L) (x : L) (G : Family L) : i ∈ p → j ∈ p →
      i.out x → j.out (d.neg x) → Sub i.src G → Sub j.src G → Sub G F →
      LooseStep d F R p ⟨G,resolve d i.out j.out x⟩
  | copy (i : Entry L) (s : Perm d) (G : Family L) : i ∈ p → R s →
      Sub (image s i.src) G → Sub G F → LooseStep d F R p ⟨G,rename s i.out⟩
  | widen (i : Entry L) (G : Family L) (C : Clause L) : i ∈ p → Sub i.out C →
      Sub i.src G → Sub G F → LooseStep d F R p ⟨G,C⟩

inductive Loose (d : Cut L) (F : Family L) (R : Perm d → Prop) : List (Entry L) → Prop
  | nil : Loose d F R []
  | push {p e} : Loose d F R p → LooseStep d F R p e → Loose d F R (e :: p)

variable {d : Cut L} {F : Family L} {R : Perm d → Prop}
    {A B C : Clause L} {p q : List (Entry L)} {i j : Entry L}

theorem relax (h : Valid d F R p) : Loose d F R p := by
  induction h with
  | nil => exact .nil
  | push _ r ih =>
    apply Loose.push ih
    cases r with
    | input _ _ a b => exact .input _ _ a b
    | cut i j x G a b pv u v w => exact .cut i j x G a b pv.left pv.right u v w
    | copy i s G a b u v => exact .copy i s G a b u v

theorem subtrans {α : Type} {a b c : α → Prop} (h : Sub a b) (k : Sub b c) :
    Sub a c := fun x hx => k x (h x hx)

theorem cleanSub (hc : Clean d C) (h : Sub A C) : Clean d A :=
  fun x a b => hc x (h _ a) (h _ b)

theorem cleanSource {s : Perm d} (h : Clean d (rename s C)) : Clean d C := by
  intro x a b
  apply h (s.f x)
  · simpa only [rename, s.gf]
  · simpa only [rename, s.sign, s.gf]

theorem cutCases (noFixed : ∀ l, l ≠ d.neg l) {x : L} (hc : Clean d (resolve d A B x)) :
    Sub A (resolve d A B x) ∨ Sub B (resolve d A B x) ∨ (Clean d A ∧ Clean d B) := by
  by_cases a : B x
  · left; intro y hy
    by_cases e : y = x
    · subst y; exact .inr ⟨a,noFixed x⟩
    · exact .inl ⟨hy,e⟩
  by_cases b : A (d.neg x)
  · right; left; intro y hy
    by_cases e : y = d.neg x
    · subst y; exact .inl ⟨b, fun t => noFixed x t.symm⟩
    · exact .inr ⟨hy,e⟩
  right; right
  constructor
  · intro y u v
    exact hc y (.inl ⟨u,fun t => b (t ▸ v)⟩)
      (.inl ⟨v,fun t => b (by rw [← t,d.inv]; exact u)⟩)
  · intro y u v
    apply hc y
    · exact .inr ⟨u, fun t => a (by rw [t,d.inv] at v; exact v)⟩
    · exact .inr ⟨v, fun t => a (by
        have h := congrArg d.neg t
        rw [d.inv,d.inv] at h
        exact h ▸ u)⟩

def Covers (d : Cut L) (q : List (Entry L)) (i : Entry L) :=
  Clean d i.out → ∃ j ∈ q, Sub j.src i.src ∧ Sub j.out i.out

theorem liftCover {e : Entry L}
    (c : Covers d q i) (hs : Sub i.src e.src) (ho : Sub i.out e.out) :
    Covers d q e := by
  intro clean
  obtain ⟨k, m, sub, out⟩ := c (cleanSub clean ho)
  exact ⟨k,m,subtrans sub hs,subtrans out ho⟩

def Extend (d : Cut L) (F : Family L) (R : Perm d → Prop)
    (q : List (Entry L)) (e : Entry L) :=
  ∃ q', Valid d F R q' ∧ q'.length ≤ q.length+1 ∧ (∀ i ∈ q, i ∈ q') ∧ Covers d q' e

theorem keep (v : Valid d F R q) (c : Covers d q i) : Extend d F R q i :=
  ⟨q,v,by omega,fun _ h => h,c⟩

theorem add (v : Valid d F R q) {e : Entry L} (st : Step d F R q e)
    (hs : Sub e.src i.src) (ho : Sub e.out i.out) : Extend d F R q i :=
  ⟨e::q,.push v st,by simp,fun _ h => List.mem_cons_of_mem _ h,
    fun _ => ⟨e,List.mem_cons_self,hs,ho⟩⟩

theorem simulate (noFixed : ∀ x, x ≠ d.neg x) (v : Valid d F R q)
    (cov : ∀ e ∈ p, Covers d q e) (step : LooseStep d F R p i) : Extend d F R q i := by
  by_cases clean : Clean d i.out
  case neg => exact keep v (fun h => False.elim (clean h))
  cases step with
  | input A G a b => exact add v (.input _ _ a b) (fun _ x => x) (fun _ x => x)
  | widen j G C m o s _ => exact keep v (liftCover (cov _ m) s o)
  | copy j σ G m a u b =>
    obtain ⟨j',mj,sj,oj⟩ := cov _ m (cleanSource (s := σ) clean)
    have sub : Sub (image σ j'.src) G := by
      rintro _ ⟨C,c,rfl⟩
      exact u _ ⟨C,sj _ c,rfl⟩
    exact add v (.copy _ σ G mj a sub b) (fun _ x => x) (fun l h => oj (σ.g l) h)
  | cut j k x G mj mk _ _ sj sk b =>
    change Clean d (resolve d j.out k.out x) at clean
    rcases cutCases noFixed clean with left | right | ⟨cj,ck⟩
    · exact keep v (liftCover (cov _ mj) sj left)
    · exact keep v (liftCover (cov _ mk) sk right)
    obtain ⟨j',mj',sj',oj⟩ := cov _ mj cj
    obtain ⟨k',mk',sk',ok⟩ := cov _ mk ck
    by_cases a : j'.out x
    case neg =>
      exact keep v (fun _ => ⟨j',mj',subtrans sj' sj,
        fun l hl => .inl ⟨oj l hl, fun e => a (e ▸ hl)⟩⟩)
    by_cases r : k'.out (d.neg x)
    case neg =>
      exact keep v (fun _ => ⟨k',mk',subtrans sk' sk,
        fun l hl => .inr ⟨ok l hl, fun e => r (e ▸ hl)⟩⟩)
    have pv : Pivot d j'.out k'.out x := by
      refine ⟨a,r,?_⟩
      intro l u w
      apply Classical.byContradiction
      intro ne
      apply clean l (.inl ⟨oj _ u, ne⟩) (.inr ⟨ok _ w, ?_⟩)
      intro he
      have hh := congrArg d.neg he
      rw [d.inv,d.inv] at hh
      exact ne hh
    refine add (i := ⟨G, resolve d j.out k.out x⟩) v (.cut j' k' x G mj' mk' pv (subtrans sj' sj) (subtrans sk' sk) b)
      (fun _ t => t) ?_
    rintro y (⟨t,z⟩|⟨t,z⟩)
    · exact .inl ⟨oj y t,z⟩
    · exact .inr ⟨ok y t,z⟩

theorem normalize (noFixed : ∀ x, x ≠ d.neg x) (h : Loose d F R p) :
    ∃ q, Valid d F R q ∧ q.length ≤ p.length ∧ ∀ i ∈ p, Covers d q i := by
  induction h with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @push p e _ r ih =>
    obtain ⟨q,v,le,cov⟩ := ih
    obtain ⟨t,w,z,sub,new⟩ := simulate noFixed v cov r
    refine ⟨t,w,by simp; omega,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | old
    · exact new
    · intro clean
      obtain ⟨k,m,a,b⟩ := cov _ old clean
      exact ⟨k,sub k m,a,b⟩

theorem normalizeRef {H : Family OneMore.Lit} {rule : Perm OneMore.baseCut → Prop}
    {t : List (Entry OneMore.Lit)} (h : Loose OneMore.baseCut H rule t) (r : Refutes t) :
    ∃ q, Valid OneMore.baseCut H rule q ∧ Refutes q ∧ q.length ≤ t.length := by
  have inv : ∀ x, x ≠ OneMore.baseCut.neg x := by
    rintro ⟨a, b⟩
    cases b <;> simp [OneMore.baseCut, OneMore.negL]
  obtain ⟨q,v,le,co⟩ := normalize inv h
  obtain ⟨e,m,u⟩ := r
  obtain ⟨j,mj,_,s⟩ := co e m (by rw [u]; exact fun _ f => False.elim f)
  rw [u] at s
  exact ⟨q,v,⟨j,mj,funext fun l => propext ⟨s l, fun f => False.elim f⟩⟩,le⟩

#print axioms normalizeRef
end Review
