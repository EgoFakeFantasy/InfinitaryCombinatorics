import InfinitaryCombinatorics.Forcing.PartitionMADAtom
import InfinitaryCombinatorics.Forcing.RelativeMathias

/-!
# A relative Mathias stage for a varying ideal

BGHR Theorem 81(2). Restrict the existing relative Mathias presentation.
Below p every reading of the reservoir must have small complement. Outside
that cone make no requirement on the ideal name; this keeps the projection
defined on the original completion. Countable closure makes actual ground
reservoirs dense below p (see dense_checked).
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set

/-- Quantification over local readings, not just over pools decided at
the base of the condition. -/
def PoolDual (J : IdealTable) (p : Condition) (s : RelativeMathias.Stage Condition) : Prop :=
  ∀ b ≤ s.base, b ≤ p → ∀ X : Set ℕ,
    (∀ i ∈ X, cone b ≤ s.pool i) → (∀ i ∉ X, cone b ≤ (s.pool i)ᶜ) → cone b ≤ J Xᶜ

abbrev Fiber (J : IdealTable) (p : Condition) :=
  {s : RelativeMathias.Stage Condition // PoolDual J p s}

variable {J : IdealTable} {p q : Condition}

theorem checked {b : Condition} {m : Mathias.Poset} (h : cone b ≤ J m.poolᶜ) (p : Condition) :
    PoolDual J p (RelativeMathias.ground b m) := by
  intro r rb _ X yes no
  have eq : X = m.pool := by
    ext i
    constructor
    · intro u
      by_contra v
      have e : cone r ≤ checkSubset Algebra m.pool i := yes i u
      exact cone_pos r (bot_unique (by simpa [checkSubset,v] using e))
    intro v
    by_contra u
    have e : cone r ≤ (checkSubset Algebra m.pool i)ᶜ := no i u
    exact cone_pos r (bot_unique (by simpa [checkSubset,v] using e))
  rw [eq]
  exact (cone_mono rb).trans h

theorem projects (h : Valid J p) : IsProjection (fun s : Fiber J p => s.val.base) where
  mono _ _ l := l.1
  dense b := by
    let e : Mathias.Poset := ⟨∅,univ,infinite_univ,by simp⟩
    refine ⟨⟨RelativeMathias.ground b e,?_⟩,le_rfl⟩
    intro r _ rp X _ no
    have eq : X = univ := eq_univ_of_forall fun i => by
      by_contra n
      have l : cone r ≤ (checkSubset Algebra univ i)ᶜ := no i n
      exact cone_pos r (bot_unique (by simpa [checkSubset] using l))
    simpa [eq] using (cone_mono rp).trans (h.finite ∅ finite_empty)
  lift s b l := by
    let t : RelativeMathias.Stage Condition :=
      ⟨b,s.val.stem,s.val.pool,(cone_mono l).trans s.val.inf,s.val.later⟩
    exact ⟨⟨t,fun _ k => s.property _ (k.trans l)⟩,
      ⟨l,Finset.Subset.refl _,fun _ => inf_le_right,fun _ m n => (n m).elim⟩,le_rfl⟩

theorem read_pool (h : Valid J p) (s : Fiber J p) (sp : s.val.base ≤ p) :
    ∃ b ≤ s.val.base, ∃ m : Mathias.Poset, m.stem = s.val.stem ∧ cone b ≤ J m.poolᶜ ∧
      ∀ i ∈ m.pool, cone b ≤ s.val.pool i := by
  obtain ⟨b,bs,X,yes,no⟩ := decide_set s.val.base s.val.pool
  have bp := bs.trans sp
  have sm := s.property b bs bp X yes no
  have pos : Pos J b X := by
    have e : univ \ Xᶜ = X := by simp
    exact e ▸ h.minus bp (h.proper.mono bp) sm
  have later (i) (m : i ∈ s.val.stem) (j) (n : j ∈ X) : i < j :=
    lt_of_not_ge fun l => cone_pos b (bot_unique ((yes j n).trans_eq (s.val.later i m j l)))
  exact ⟨b,bs,⟨_,X,h.infinite bp pos,later⟩,rfl,sm,yes⟩

end InfinitaryCombinatorics.Forcing.PartitionMAD

/-!
# One local ultrafilter and its Mathias diagonal

BGHR, arXiv:2206.14936, Theorem 81(2). The trace on Y is viewed
as the ultrafilter on the naturals concentrating on Y. Neither its
membership nor that of J is required to be decided by the empty
condition. Membership and the diagonal are compared in the two
different completions via the actual projection.
-/

namespace InfinitaryCombinatorics.Forcing.PartitionMAD
open Set
variable {p q : Condition} {J : IdealTable} {X Y : Set ℕ}

/-- Reading the reservoir gives a dense presentation by actual
Mathias conditions forced to be in the named dual. -/
theorem dense_checked (h : Valid J p) (s : Fiber J p) (sp : s.val.base ≤ p) :
    ∃ t ≤ s, ∃ m : Mathias.Poset, t.val = RelativeMathias.ground t.val.base m ∧
      cone t.val.base ≤ J m.poolᶜ := by
  obtain ⟨b,bs,m,stem,ok,hit⟩ := read_pool h s sp
  let t : Fiber J p := ⟨RelativeMathias.ground b m,checked (m := m) ok p⟩
  refine ⟨t,⟨bs,?_,fun i => ?_,?_⟩,m,rfl,ok⟩
  · change s.val.stem ⊆ m.stem
    rw [stem]
  · change cone b ⊓ checkSubset Algebra m.pool i ≤ s.val.pool i
    by_cases hi : i ∈ m.pool
    · exact inf_le_left.trans (hit _ hi)
    simp only [checkSubset,if_neg hi]
    exact inf_le_right.trans bot_le
  · intro i hi no
    exact (no (stem ▸ (show i ∈ m.stem from hi))).elim

/-- Union of the finite stems in this suborder. -/
noncomputable def real (J : IdealTable) (p : Condition) (n : ℕ) : Completion (Fiber J p) :=
  ⨆ s : Fiber J p, ⨆ _ : n ∈ s.val.stem, cone s

theorem lift_ground {b : Condition} {m m' : Mathias.Poset}
    (ok : cone b ≤ J m'.poolᶜ) (mm : m' ≤ m)
    {s : Fiber J p} (eq : s.val = RelativeMathias.ground b m) :
    ∃ t ≤ s, t.val = RelativeMathias.ground b m' := by
  refine ⟨⟨RelativeMathias.ground b m',checked (m := m') ok p⟩,?_,rfl⟩
  change RelativeMathias.ground b m' ≤ s.val
  rw [eq]
  refine ⟨le_rfl,mm.1,fun n => ?_,fun n hn ne => ?_⟩
  · change cone b ⊓ checkSubset Algebra m'.pool n ≤ checkSubset Algebra m.pool n
    by_cases i : n ∈ m'.pool
    · simp [checkSubset,mm.2.1 i]
    simp only [checkSubset,if_neg i]
    exact inf_le_right.trans bot_le
  have j := mm.2.2 n hn ne
  change cone b ≤ checkSubset Algebra m.pool n
  simp [checkSubset,j]

/-- Test the projected bound on actual checked reservoirs below q.
The strengthening is allowed to depend on the reservoir. -/
theorem project_test (h : Valid J p) (qp : q ≤ p) {v : Algebra}
    {z : Completion (Fiber J p)}
    (test : ∀ (t : Fiber J p), t.val.base ≤ q → cone t.val.base ≤ v →
      ∀ m : Mathias.Poset, t.val = RelativeMathias.ground t.val.base m →
        cone t.val.base ≤ J m.poolᶜ → ∃ u ≤ t, cone u ≤ z) :
    (projects h).embed (cone q ⊓ v) ≤ z := by
  apply Heyting.Regular.coe_le_coe.mp
  intro s hs
  apply cone_le.mp
  refine cone_le_of_dense fun r rs => ?_
  have l : cone r.val.base ≤ cone q ⊓ v :=
    (projects h).cone_embed.mp ((cone_mono rs).trans (cone_le.mpr hs))
  obtain ⟨b,br,bq⟩ := cone_compat.mp (show cone r.val.base ⊓ cone q ≠ ⊥ from fun e =>
    cone_pos _ (bot_unique ((le_inf le_rfl (l.trans inf_le_left)).trans_eq e)))
  obtain ⟨w,wr,wb⟩ := (projects h).lift r b br
  obtain ⟨t,tw,m,eq,ok⟩ := dense_checked h w ((wb.trans bq).trans qp)
  have tb : t.val.base ≤ b := tw.1.trans wb
  obtain ⟨u,ut,k⟩ := test t (tb.trans bq)
    ((cone_mono (tb.trans br)).trans (l.trans inf_le_right)) m eq ok
  exact ⟨u,ut.trans (tw.trans wr),k⟩

theorem Valid.pool_cut (h : Valid J p) (l : q ≤ p) {X A : Set ℕ}
    (hx : cone q ≤ J Xᶜ) (ha : cone q ≤ J A) : cone q ≤ J (X \ A)ᶜ := by
  have e : (X \ A)ᶜ = Xᶜ ∪ A := by ext i; simp; tauto
  rw [e]
  exact (le_inf (cone_mono l) (le_inf hx ha)).trans (h.union _ _)

theorem real_meets (h : Valid J p) (qp : q ≤ p) (hy : Pos J q Y) :
    (projects h).embed (cone q) ≤ meetValue (real J p) Y := by
  refine le_trans (OrderHomClass.mono (projects h).embed
    (show cone q ≤ cone q ⊓ ⊤ from le_inf le_rfl le_top)) ?_
  refine le_iInf fun k => project_test h qp fun t tq _ m eq ok => ?_
  have tp := tq.trans qp
  have inf := h.infinite tp (h.minus tp (hy.mono tq) ok)
  obtain ⟨i,hi,large⟩ := Invariants.infinite_tail_point inf k
  have mem : i ∈ m.pool := not_not.mp hi.2
  have pool : cone t.val.base ≤ J (Mathias.addPoint m i mem).poolᶜ :=
    h.pool_cut tp ok ((cone_mono tp).trans (h.finite _ (finite_Iic i)))
  obtain ⟨u,ut,e⟩ := lift_ground pool (Mathias.addPoint_le mem) eq
  have ins : i ∈ u.val.stem := by rw [e]; exact Finset.mem_insert_self _ _
  refine ⟨u,ut,le_iSup_of_le i (le_iSup_of_le large ?_)⟩
  change cone u ≤ real J p i ⊓ checkSubset _ Y i
  exact le_inf (le_iSup_of_le u (le_iSup_of_le ins le_rfl)) (by simp [checkSubset,hi.1])

theorem real_off {t : Fiber J p} {n : ℕ} (no : n ∉ t.val.stem)
    (eq : t.val.pool n = ⊥) : cone t ≤ (real J p n)ᶜ := by
  rw [le_compl_iff_disjoint_right,disjoint_iff]
  unfold real
  by_contra ne
  obtain ⟨s,k⟩ := compatible_piece ne (show _ ≤ ⨆ s : Fiber J p,
    ⨆ _ : n ∈ s.val.stem, cone s from inf_le_right)
  have nz : cone t ⊓ (⨆ _ : n ∈ s.val.stem, cone s) ≠ ⊥ :=
    fun e => k (bot_unique ((inf_le_inf_right _ inf_le_left).trans_eq e))
  have m : n ∈ s.val.stem := by
    by_contra bad
    exact nz (bot_unique (inf_le_right.trans (iSup_le fun m => (bad m).elim)))
  obtain ⟨r,rt,rs⟩ := cone_compat.mp (show cone t ⊓ cone s ≠ ⊥ by simpa [m] using nz)
  exact cone_pos _ (bot_unique ((rt.2.2.2 _ (rs.2.1 m) no).trans_eq eq))

theorem real_finite (h : Valid J p) (qp : q ≤ p) (a : Set ℕ) :
    (projects h).embed (cone q ⊓ J a) ≤ finiteOn (real J p) a := by
  refine project_test h qp fun t tq sa m eq ok => ?_
  have tp := tq.trans qp
  have pool := h.pool_cut tp ok sa
  have pos : Pos J t.val.base (m.pool \ a) := by
    simpa using h.minus tp (h.proper.mono tp) pool
  let k : Mathias.Poset := ⟨m.stem,_,h.infinite tp pos,fun i mi j mj => m.later i mi j mj.1⟩
  have km : k ≤ m := ⟨Finset.Subset.refl _,diff_subset,fun _ mi n => (n mi).elim⟩
  obtain ⟨u,ut,e⟩ := lift_ground (m' := k) pool km eq
  refine ⟨u,ut,le_iSup_of_le (k.stem.sup id + 1) (le_iInf fun n =>
    le_iInf fun hn => le_iInf fun na => real_off ?_ ?_)⟩
  · rw [e]
    exact fun hit => (Nat.not_succ_le_self _) (hn.trans (Finset.le_sup (f := id) hit))
  rw [e]
  have no : n ∉ k.pool := fun m => m.2 na
  change checkSubset Algebra k.pool n = ⊥
  exact if_neg no

/-- Ultrafilter laws for a Boolean table of membership, on a local cone.
Freeness is expressed by deciding against every finite member. -/
structure FreeUltra (U : IdealTable) (q : Condition) : Prop where
  full : cone q ≤ U univ
  up : ∀ a b : Set ℕ, a ⊆ b → cone q ⊓ U a ≤ U b
  inter : ∀ a b : Set ℕ, cone q ⊓ (U a ⊓ U b) ≤ U (a ∩ b)
  free : ∀ a : Set ℕ, a.Finite → cone q ≤ (U a)ᶜ
  decides : ∀ a : Set ℕ, cone q ≤ U a ⊔ U aᶜ

/-- The same Y that is a positive atom yields a free ultrafilter. -/
theorem Atom.ultra (a : Atom J q Y) (h : Valid J p) (qp : q ≤ p) :
    FreeUltra (fun b => J (Y \ b)) q := by
  constructor
  · simpa using (cone_mono qp).trans (h.finite _ finite_empty)
  · intro b c bc
    exact (inf_le_inf_right _ (cone_mono qp)).trans
      (h.down _ _ (diff_subset_diff_right bc))
  · intro b c
    have e : Y \ (b ∩ c) = (Y \ b) ∪ (Y \ c) := by ext; simp; tauto
    rw [e]
    exact (inf_le_inf_right _ (cone_mono qp)).trans (h.union _ _)
  · intro b hb
    exact h.minus qp a.1 ((cone_mono qp).trans (h.finite b hb))
  · intro b
    simpa [sup_comm] using a.2 b

theorem trace_fin {B : Type} [CompleteBooleanAlgebra B] (v : ℕ → B) (Y b : Set ℕ) :
    finiteOn (v ⊓ checkSubset B Y) bᶜ = finiteOn v (Y \ b) := by
  have e : checkSubset B Y ⊓ checkSubset B bᶜ = checkSubset B (Y \ b) := by
    funext i
    by_cases m : i ∈ Y <;> by_cases n : i ∈ b <;> simp [checkSubset,m,n]
  rw [finiteOn_eq,finiteOn_eq]
  unfold meetValue
  rw [inf_assoc,e]

/-- The first-step free ultrafilter, the full two-step embedding,
and one explicit second-step infinite pseudointersection, all for
the very same restriction of J. The premise involving U b is a
Boolean membership test, not “b belongs in all first-step extensions”. -/
theorem CanjarAt.diagonal (hc : CanjarAt J p) (h : Valid J p) (qp : q ≤ p) (hx : Pos J q X) :
    ∃ r ≤ q, ∃ Y ⊆ X, Y.Infinite ∧ Atom J r Y ∧
      FreeUltra (fun b => J (Y \ b)) r ∧
      (projects h).embed (cone r) ≠ ⊥ ∧
      (projects h).embed (cone r) ≤ infiniteValue (real J p ⊓ checkSubset _ Y) ∧
      ∀ b : Set ℕ, (projects h).embed (cone r ⊓ J (Y \ b)) ≤
        finiteOn (real J p ⊓ checkSubset _ Y) bᶜ := by
  obtain ⟨r,rq,Y,sub,inf,a⟩ := hc.atom h qp hx
  have rp := rq.trans qp
  refine ⟨r,rq,Y,sub,inf,a,a.ultra h rp,?_,real_meets h rp a.1,?_⟩
  · intro e
    apply cone_pos r
    apply (projects h).injective
    rw [e,map_bot]
  · intro b
    exact (real_finite h rp (Y \ b)).trans_eq (trace_fin (real J p) Y b).symm

end InfinitaryCombinatorics.Forcing.PartitionMAD
