import InfinitaryCombinatorics.PCF.Sh805.CutProfiles
import InfinitaryCombinatorics.PCF.Sh805.RowFloors

/-!
# Countable lists of low profiles

The row, rank, scales and admissible club are input data for each request.
A growing ceiling records exactly the simultaneous tests that are paid.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

section FloorVisit

variable {δ χ τ ν : Cardinal.{u}} {I A : Type u} {K : Ideal I}
  {u₀ : A → Cardinal.{u}} {B : Cardinal.{u} → Set A} {d : ℕ → A}
  {p p' : I → A} {r : I → ℕ} {n m : ℕ}

theorem FloorMatrix.marked (w : FloorMatrix χ u₀ B d)
    (hk : K.IsProper) (hs : ∀ y, #I < u₀ y) : FloorVisit χ u₀ B K r (d ∘ r) := by
  refine ⟨hk,hs,fun ρ hρ => K.eventually_of_forall fun x => ?_,
    K.eventually_of_forall fun x => ?_⟩
  · exact hρ.trans ((lt_finStep_succ _ _).trans_eq (w.mark (r x)).symm)
  refine ⟨(w.system.generates _).fiber w.regular w.prog (w.mark _),fun q hq hh => ?_⟩
  have he := (w.system.generates _).le w.regular hh
  exact (finStep_strictMono χ (Nat.succ_lt_succ hq)).not_ge ((w.mark _).symm.trans_le he)

theorem FloorVisit.compare (v : FloorVisit χ u₀ B K r p)
    (w : FloorMatrix χ u₀ B d) :
    HasTrueCofinality (frame (u₀ ∘ p) K) (length τ) ↔
      HasTrueCofinality (frame (fun x => finStep χ (r x+1)) K) (length τ) := by
  have he : (fun x => finStep χ (r x+1)) = u₀ ∘ (d ∘ r) := funext fun x => (w.mark _).symm
  rw [he, v.read_iff w, (w.marked (r := r) v.proper v.small).read_iff w]

end FloorVisit

section LeafTailRecenter

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}

/-- A common cutoff on each entire inner tail. Its escape property
concerns the ordinary order tail at i, not merely the sum ideal. -/
structure LeafCeiling (Y Z : Set (Point δ)) (i : Point δ) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ) (h : Point δ → ℕ)
    (V : ℕ → Point δ → Prop) : Prop where
  sub : Z ⊆ Y
  retain : ∀ j ∈ range e, (innerCutLaw x j).Eventually (· ∈ Z)
  grow : ∀ n, ∃ j < i, ∀ l ∈ Z, j < l → n < h (q l)
  test : ∀ l ∈ Z, 0 < h (q l) → V (h (q l)) l

theorem SharedCutWitness.owner_ceiling (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (V : ℕ → Point δ → Prop)
    (he : ∀ n, (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Eventually (V n)) :
    ∃ h : Point δ → ℕ,
      (∀ j, 0 < h j → (innerCutLaw x j).Eventually (V (h j))) ∧
      ∀ n, ∃ t < i, ∀ l ∈ Y, t < l → n < h (q l) := by
  classical
  let u := Function.invFun e
  have hu : Function.LeftInverse u e := Function.leftInverse_invFun w.source.increasing.injective
  let D (j : Point δ) (n : ℕ) := (innerCutLaw x j).Eventually (V n)
  let H' (j : Point δ) := Nat.findGreatest (D j) (u j)
  refine ⟨H',fun j hj => Nat.findGreatest_of_ne_zero rfl hj.ne',?_⟩
  intro n
  have hfin : {s | ¬ D (e s) (n+1)}.Finite := (Ideal.finiteSet_small_iff _).mp (he _)
  obtain ⟨t,ht⟩ := hfin.bddAbove
  refine ⟨e (max t n),(w.source.outer _).2,fun l hl hlt => ?_⟩
  obtain ⟨s,_,hs,hq,_⟩ := w.trimmed.leaves l hl
  have hms := w.source.increasing.lt_iff_lt.mp (hlt.trans hs)
  have hs' := (le_max_left _ _).trans_lt hms
  have hn : n < s := (le_max_right _ _).trans_lt hms
  have hd : D (e s) (n+1) := Classical.byContradiction fun hno => hs'.not_ge (ht hno)
  rw [hq]
  exact Nat.le_findGreatest (show n+1 ≤ u (e s) by rw [hu s]; exact hn) hd

theorem SharedCutWitness.ceiling (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (V : ℕ → Point δ → Prop)
    (he : ∀ n, (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)).Eventually (V n)) :
    ∃ Z h, LeafCeiling Y Z i e x q h V := by
  obtain ⟨u,hu,hg⟩ := w.owner_ceiling V he
  let Z := {l | l ∈ Y ∧ (0 < u (q l) → V (u (q l)) l)}
  refine ⟨Z,u,fun _ hl => hl.1,?_,?_,fun _ hl => hl.2⟩
  · intro j hj
    let D := innerCutLaw x j
    have ht : D.Eventually fun l => 0 < u j → V (u j) l := by
      by_cases hb : 0 < u j
      · exact D.eventually_mono (hu j hb) fun _ hv _ => hv
      exact D.eventually_of_forall fun _ ha => (hb ha).elim
    apply D.eventually_mono (D.eventually_and (w.trimmed.retain _ hj)
      (D.eventually_and (w.source.cells _ hj) ht))
    rintro l ⟨hl,hq,hv⟩
    refine ⟨hl,?_⟩
    rw [hq.1]
    exact hv
  intro n
  obtain ⟨j,hj,hb⟩ := hg n
  exact ⟨j,hj,fun _ hl => hb _ hl.1⟩

theorem LeafCeiling.on_law {V : ℕ → Point δ → Prop} (w : LeafCeiling Y Z i e x q h V)
    (hz : K.Eventually fun y => l y ∈ Z)
    (hf : ∀ j < i, K.Eventually fun y => j < l y) :
    HeightDiverges K (h ∘ q ∘ l) ∧ K.Eventually fun y => V (h (q (l y))) (l y) := by
  have hd : HeightDiverges K (h ∘ q ∘ l) := by
    intro n
    obtain ⟨j,hj,he⟩ := w.grow n
    exact K.eventually_mono (K.eventually_and hz (hf _ hj)) fun _ ha => he _ ha.1 ha.2
  exact ⟨hd,K.eventually_mono (K.eventually_and hz (hd 0)) fun _ ha => w.test _ ha.1 ha.2⟩

end LeafTailRecenter

section ProfileReadout

variable {δ μ χ τ ν : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E H S T X Y : Set (Point δ)} {J U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a m n R : ℕ}
  {i j : Point δ} {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ}
  {q : Point δ → Point δ} {b c : ℕ → Cardinal.{u}}
  {L : ℕ → Point δ → Cardinal.{u}}
  {P : ℕ × ℕ → Point δ → Prop} {z : ℕ × ℕ → Prop}
  {Z : Set (Point δ)} {N : ℕ}
  {I : Type u} {K : Ideal I} {l : I → Point δ} {t : I → ℕ}
  {v : ℕ → Point δ → Cardinal.{u}} {r : ℕ → ℕ} {h : Point δ → ℕ}
  {A : Point δ × ℕ → Cardinal.{u}} {B : Cardinal.{u} → Set (Point δ × ℕ)}
  {g : ℕ → Point δ → Ordinal.{u}}

/-- These properties do not mention any prior system of generators. -/
structure FloorProfiles (k : Point δ → Cardinal.{u}) (i : Point δ)
    (J : Ideal (Point δ)) (r : ℕ → ℕ) (g : ℕ → Point δ → Ordinal.{u}) : Prop where
  proper : J.IsProper
  below : J.Eventually fun l => l < i
  low : ∀ m, J.Eventually fun l =>
    endpointCofs (g m) l = (g m l).cof ∧ (g m l).cof < k l
  large : ∀ m, ∀ ρ < k i, J.Eventually fun l => ρ < (g m l).cof
  actual : ∀ m, HasTrueCofinality (frame (endpointCofs (g m)) J)
    (length (finStep (k i) (r m+1)))

structure ProfileTable (k : Point δ → Cardinal.{u}) (i : Point δ)
    (J : Ideal (Point δ)) (g : ℕ → Point δ → Ordinal.{u})
    (A : Point δ × ℕ → Cardinal.{u}) (B : Cardinal.{u} → Set (Point δ × ℕ)) : Prop where
  matrix : FloorMatrix (k i) A B (fun n => (i,n))
  size : ∀ y, δ < A y
  agree : ∀ m, J.Eventually fun l => endpointCofs (g m) l = A (l,m)

theorem FloorProfiles.table (w : FloorProfiles k i J r g)
    (hu : ℵ₀ < δ) (hk : δ < k i) (hi : (k i).IsSingular)
    (hw : pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i))) :
    ∃ A B, ProfileTable k i J g A B := by
  classical
  let A (x : Point δ × ℕ) :=
    if x.1 = i then finStep (k i) (x.2+1) else max (Order.succ δ) (endpointCofs (g x.2) x.1)
  have hr (x) : (A x).IsRegular ∧ δ < A x := by
    unfold A
    split
    · exact ⟨finStep_regular (hu.trans hk).le _,hk.trans (lt_finStep_succ _ _)⟩
    refine ⟨?_,(Order.lt_succ δ).trans_le (le_max_left _ _)⟩
    rcases le_total (Order.succ δ) (endpointCofs (g x.2) x.1) with h|h
    · rw [max_eq_right h]
      exact endpointCofs_regular _ _
    rw [max_eq_left h]
    exact isRegular_succ hu.le
  have he : #(Point δ) = δ := mk_ord_toType _
  have hp : #(Point δ × ℕ) ≤ δ := by
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0,he]
    exact (mul_le_mul' le_rfl hu.le).trans_eq (mul_eq_self hu.le)
  have hprog : ∀ y, #(Point δ × ℕ) < A y := fun y => hp.trans_lt (hr y).2
  obtain ⟨B,hB⟩ := jech_9_5 (fun y => (hr y).1) hprog
  refine ⟨A,B,⟨hi,hw,fun y => (hr y).1,hprog,hB,fun _ => if_pos rfl⟩,fun y => (hr y).2,?_⟩
  intro m
  apply J.eventually_mono (J.eventually_and w.below
    (J.eventually_and (w.low m) (w.large m _ hk)))
  rintro l ⟨hl,hlo,hhi⟩
  have hv := hhi.trans_eq hlo.1.symm
  simp only [A,if_neg hl.ne,max_eq_right (Order.succ_le_of_lt hv)]

theorem FloorProfiles.visit (w : FloorProfiles k i J r g)
    (u : ProfileTable k i J g A B) (m : ℕ) :
    J.Eventually fun l => FloorPass (k i) B (r m) (l,m) := by
  have ht := tcf_of_eventual_eq (endpointCofs_regular (g m))
    (fun l => u.matrix.regular (l,m)) w.proper
    (true_length_regular (endpointCofs_regular (g m)) w.proper (w.actual m))
    (u.agree m) (w.actual m)
  have hw := (u.matrix.system.readout_iff u.matrix.regular u.matrix.prog
    (fun y => (show #(Point δ) = δ from mk_ord_toType _).trans_lt (u.size y))
    w.proper (fun l => (l,m))).mp ht
  have hc (s : ℕ) (hs : s ≤ r m) :
      J.Eventually fun l => ∀ n < s, (l,m) ∉ B (finStep (k i) (n+1)) := by
    induction s with
    | zero => exact J.eventually_of_forall fun _ n hn => (Nat.not_lt_zero n hn).elim
    | succ s ih =>
      have hl := hw.2 _ (finStep_strictMono (k i) (Nat.succ_lt_succ hs))
      apply J.eventually_mono (J.eventually_and (ih (Nat.le_of_succ_le hs)) hl)
      rintro l h n hn
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h'|rfl
      · exact h.1 n h'
      exact h.2
  exact J.eventually_and hw.1 (hc _ le_rfl)

def ProfileEvent (k : Point δ → Cardinal.{u}) (i : Point δ) (e : ℕ → Point δ)
    (r : ℕ → ℕ) (g : ℕ → Point δ → Ordinal.{u}) (A : Point δ × ℕ → Cardinal.{u})
    (B : Cardinal.{u} → Set (Point δ × ℕ)) (n : ℕ) (l : Point δ) : Prop :=
  ∀ m ≤ n, endpointCofs (g m) l = A (l,m) ∧ endpointCofs (g m) l = (g m l).cof ∧
    k (e n) < (g m l).cof ∧ (g m l).cof < k l ∧ FloorPass (k i) B (r m) (l,m)

theorem FloorProfiles.event (w : FloorProfiles k i J r g)
    (u : ProfileTable k i J g A B) (n : ℕ) (he : k (e n) < k i) :
    J.Eventually (ProfileEvent k i e r g A B n) := by
  let P (m : ℕ) (l : Point δ) := endpointCofs (g m) l = A (l,m) ∧
    endpointCofs (g m) l = (g m l).cof ∧ k (e n) < (g m l).cof ∧
    (g m l).cof < k l ∧ FloorPass (k i) B (r m) (l,m)
  have hp (m : ℕ) : J.Eventually (P m) := by
    apply J.eventually_mono (J.eventually_and (u.agree m)
      (J.eventually_and (w.low m) (J.eventually_and (w.large m _ he) (w.visit u m))))
    rintro l ⟨h₁,⟨h₂,h₃⟩,h₄,h₅⟩
    exact ⟨h₁,h₂,h₄,h₃,h₅⟩
  have h (s : ℕ) : J.Eventually fun l => ∀ m ≤ s, P m l := by
    induction s with
    | zero =>
      exact J.eventually_mono (hp 0) fun _ h m hm => (Nat.eq_zero_of_le_zero hm).symm ▸ h
    | succ s ih =>
      refine J.eventually_mono (J.eventually_and ih (hp (s+1))) fun _ h m hm => ?_
      rcases Nat.eq_or_lt_of_le hm with rfl|h'
      · exact h.2
      exact h.1 _ (Nat.le_of_lt_succ h')
  exact h n

/-- This records factor cofinalities, not persistence of the
chosen exact upper bounds for a different law. -/
structure ProfileReading (k : Point δ → Cardinal.{u}) (i : Point δ)
    (r : ℕ → ℕ) (g : ℕ → Point δ → Ordinal.{u})
    (K : Ideal I) (l : I → Point δ) (t : I → ℕ) : Prop where
  low : K.Eventually fun y =>
    endpointCofs (g (t y)) (l y) = (g (t y) (l y)).cof ∧ (g (t y) (l y)).cof < k (l y)
  large : ∀ ρ < k i, K.Eventually fun y => ρ < (g (t y) (l y)).cof
  compare : ∀ τ : Cardinal.{u},
    HasTrueCofinality (frame (fun y => endpointCofs (g (t y)) (l y)) K) (length τ) ↔
      HasTrueCofinality (frame (fun y => finStep (k i) (r (t y)+1)) K) (length τ)
  classify : ∀ τ : Cardinal.{u},
    HasTrueCofinality (frame (fun y => endpointCofs (g (t y)) (l y)) K) (length τ) ↔
      FloorReading (k i) K (r ∘ t) τ

/-- Z contains an entire final segment of every original inner
ladder. The height budget is attached to the owner, not the leaf. -/
structure ProfileRectangle (k : Point δ → Cardinal.{u}) (i : Point δ)
    (Y Z : Set (Point δ)) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (q : Point δ → Point δ) (h : Point δ → ℕ)
    (r : ℕ → ℕ) (g : ℕ → Point δ → Ordinal.{u}) : Prop where
  sub : Z ⊆ Y
  retain : ∀ j ∈ range e, (innerCutLaw x j).Eventually (· ∈ Z)
  grow : ∀ n, ∃ j < i, ∀ l ∈ Z, j < l → n < h (q l)
  read : ∀ {I : Type u}, #I ≤ δ → ∀ K : Ideal I, K.IsProper →
    ∀ (l : I → Point δ) (t : I → ℕ),
      K.Eventually (fun y => l y ∈ Z) →
      (∀ j < i, K.Eventually fun y => j < l y) →
      K.Eventually (fun y => t y ≤ h (q (l y))) →
      ProfileReading k i r g K l t

theorem ProfileTable.read (u : ProfileTable k i J g A B)
    (hw : ∀ ρ < k i, ∃ s, ∀ n > s, ρ < k (e n))
    (w : LeafCeiling Y Z i e x q h (ProfileEvent k i e r g A B))
    (hi : #I ≤ δ) (hp : K.IsProper)
    (hz : K.Eventually fun y => l y ∈ Z)
    (hf : ∀ j < i, K.Eventually fun y => j < l y)
    (ht : K.Eventually fun y => t y ≤ h (q (l y))) :
    ProfileReading k i r g K l t := by
  obtain ⟨hd,he⟩ := w.on_law hz hf
  let p (y : I) := (l y,t y)
  let f (y : I) := endpointCofs (g (t y)) (l y)
  have hr (y : I) := endpointCofs_regular (g (t y)) (l y)
  have ha (y : I) := u.matrix.regular (p y)
  have heq : K.Eventually fun y => f y = A (p y) :=
    K.eventually_mono (K.eventually_and he ht) fun _ hy => (hy.1 _ hy.2).1
  have hl (ρ) (hρ : ρ < k i) : K.Eventually fun y => ρ < (g (t y) (l y)).cof := by
    obtain ⟨s,hs⟩ := hw _ hρ
    apply K.eventually_mono (K.eventually_and (K.eventually_and he ht) (hd s))
    exact fun _ hy => (hs _ hy.2).trans (hy.1.1 _ hy.1.2).2.2.1
  have hv : FloorVisit (k i) A B K (r ∘ t) p := by
    refine ⟨hp,fun y => hi.trans_lt (u.size y),?_,?_⟩
    · intro ρ hρ
      apply K.eventually_mono (K.eventually_and (K.eventually_and he ht) (hl _ hρ))
      intro y hy
      obtain ⟨h₁,h₂,_⟩ := hy.1.1 _ hy.1.2
      exact hy.2.trans_eq (h₂.symm.trans h₁)
    exact K.eventually_mono (K.eventually_and he ht) fun _ hy => (hy.1 _ hy.2).2.2.2.2
  have hay (τ : Cardinal.{u}) : HasTrueCofinality (frame f K) (length τ) ↔
      HasTrueCofinality (frame (A ∘ p) K) (length τ) :=
    ⟨fun ht' => tcf_of_eventual_eq hr ha hp (true_length_regular hr hp ht') heq ht',
     fun ht' => tcf_of_eventual_eq ha hr hp (true_length_regular ha hp ht')
       (K.eventually_mono heq fun _ hy => hy.symm) ht'⟩
  refine ⟨?_,hl,fun τ => (hay τ).trans (hv.compare u.matrix),
    fun τ => (hay τ).trans (hv.read_iff u.matrix)⟩
  exact K.eventually_mono (K.eventually_and he ht) fun _ hy =>
    ⟨(hy.1 _ hy.2).2.1,(hy.1 _ hy.2).2.2.2.1⟩

theorem SharedCutWitness.rectangle (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (v : FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) r g) :
    ∃ Z u, ProfileRectangle k i Y Z e x q u r g := by
  have hm := h.continuous.singular h.strict hi h.uncountable (h.large i)
  obtain ⟨A,B,ht⟩ := v.table h.uncountable (h.large i) hm (h.vertical i)
  obtain ⟨Z,u,hu⟩ := w.ceiling (ProfileEvent k i e r g A B)
    (fun n => v.event ht n (h.strict (w.source.outer n).2))
  have hw (ρ) (hρ : ρ < k i) : ∃ s, ∀ n > s, ρ < k (e n) := by
    obtain ⟨j,hj,hj'⟩ := h.continuous i hi _ hρ
    have he : ∃ s, j < e s := by
      by_contra! hn
      have hE : (Ideal.finiteSet ℕ).Eventually fun s => j < e s := w.source.cofinal j hj
      exact Ideal.finiteSet_isProper.not_eventually_of_forall_not
        (fun s h' => (hn s).not_gt h') hE
    obtain ⟨s,hs⟩ := he
    exact ⟨s,fun n hn => hj'.trans (h.strict (hs.trans (w.source.increasing hn)))⟩
  exact ⟨Z,u,hu.sub,hu.retain,hu.grow,
    fun hI _ hp _ _ hz hf hg => ht.read hw hu hI hp hz hf hg⟩

/-- Each request may independently specify its scale triple and a
club of allowed cuts. Heights and ranks may repeat in any order. -/
structure ProfileRequest (k : Point δ → Cardinal.{u}) (e : ℕ → Point δ)
    (x : Point δ → ℕ → Point δ) (L : ℕ → Point δ → Cardinal.{u})
    (c : ℕ → Cardinal.{u}) (a R : ℕ) where
  row : ℕ
  rank : ℕ
  high : a ≤ row
  late : R ≤ rank
  inner : ∀ j, Point (L (row+1) j) → Section (fun l => finStep (k l) (row+1))
  outer : Point (c (row+1)) → Section (L (row+1))
  flat : Point (c (row+1)) → Section (fun l => finStep (k l) (row+1))
  innerScale : ∀ j ∈ range e, RowScale (innerCutLaw x j) (inner j)
  outerScale : RowScale ((Ideal.finiteSet ℕ).pushforward e) outer
  flatScale : RowScale (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x)) flat
  cuts : Set (Point (c (row+1)))
  club : IsClub cuts

def ProfileRequest.Hit (d : ProfileRequest k e x L c a R) (i : Point δ)
    (q : Point δ → Point δ) (g : Point δ → Ordinal.{u}) : Prop :=
  let J := (Ideal.finiteSet ℕ).pushforward e
  ∃ α ∈ d.cuts, ∃ y : Section (L (d.row+1)),
    SplitCutReadings J (innerCutLaw x) d.inner d.outer d.flat α y g (k i)
      (finStep (k i) (d.rank+1)) ∧
    SplitBoundary J (innerCutLaw x) d.inner y g ∧
    ScaleCut (J.fubini (innerCutLaw x)) (flattenScale q d.inner d.outer) α g ∧
    (J.fubini (innerCutLaw x)).Eventually fun l => (g l).cof < k l

theorem SharedCutWitness.hit (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ProfileRequest k e x L c a R) : ∃ g, d.Hit i q g := by
  have hst := w.landing h hi (Ideal.finiteSet_isProper.pushforward e)
    (fun _ h' => h') d.high d.late d.innerScale d.outerScale d.flatScale
  obtain ⟨α,⟨_,g,y,hg,hb,hc,hl⟩,ha⟩ := stationary_meets_club hst d.club
  exact ⟨g,α,ha,y,hg,hb,hc,hl⟩

theorem SharedCutWitness.profiles (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (d : ℕ → ProfileRequest k e x L c a R) (hd : ∀ m, (d m).Hit i q (g m)) :
    FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x))
      (fun m => (d m).rank) g := by
  let J := (Ideal.finiteSet ℕ).pushforward e
  let W := J.fubini (innerCutLaw x)
  have hp := (w.source.split (Ideal.finiteSet_isProper.pushforward e) (fun _ h' => h')).proper_flat
  have hb := (w.retained (J := W) (fun _ h' => h')).1
  refine ⟨hp,W.eventually_mono hb w.below,?_,?_,?_⟩
  · intro m
    obtain ⟨_,_,_,hg,_,_,hl⟩ := hd m
    exact W.eventually_mono (W.eventually_and hg.flatActual hl) fun _ ht => ⟨ht.1.1,ht.2⟩
  · intro m
    obtain ⟨_,_,_,hg,_⟩ := hd m
    exact hg.flatLimit
  intro m
  obtain ⟨_,_,_,hg,_⟩ := hd m
  exact (hg.ambient W hp (fun _ h' => h')).2

/-- All the original cuts can be chosen first, before the independent
profile table is formed. The readout works on the same leaf/column law
on both sides, whether or not it is a sum of fibre laws. -/
theorem SharedCutWitness.profile_rectangle
    (w : SharedCutWitness k G E T X Y i a R e x q L b c z)
    (h : CutRowData k μ G C) (hi : Order.IsSuccLimit i)
    (d : ℕ → ProfileRequest k e x L c a R) :
    ∃ g, (∀ m, (d m).Hit i q (g m)) ∧
      FloorProfiles k i (((Ideal.finiteSet ℕ).pushforward e).fubini (innerCutLaw x))
        (fun m => (d m).rank) g ∧
      ∃ Z u, ProfileRectangle k i Y Z e x q u (fun m => (d m).rank) g := by
  choose g hg using fun m => w.hit h hi (d m)
  have hv := w.profiles d hg
  exact ⟨g,hg,hv,w.rectangle h hi hv⟩

end ProfileReadout

end InfinitaryCombinatorics.PCF
