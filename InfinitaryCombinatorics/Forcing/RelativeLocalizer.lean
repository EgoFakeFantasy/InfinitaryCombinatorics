import InfinitaryCombinatorics.Forcing.RelativePrefix
import InfinitaryCombinatorics.Forcing.LocalizerNames

/-! Localization over a first forcing. A finite promise consists of
names for old reals. Only newly written rows have to honor it. -/
namespace InfinitaryCombinatorics.Forcing.RelativeLocalizer
open Invariants Invariants.Relational

abbrev RealName (P : Type) [Preorder P] := {v : ℕ → ℕ → Completion P // PartitionName v}

structure Stage (P : Type) [Preorder P] (h : ℕ → ℕ) where
  base : P
  stem : Localizer.Prefix h
  req : Finset (RealName P)
  room : ∀ n ≥ stem.1, 2 * req.card ≤ h n

variable {P : Type} [Preorder P] {h : ℕ → ℕ}

def len (p : Stage P h) := p.stem.1
def digit (p : Stage P h) (n : ℕ) (hn : n < len p) : NatSlot h n := p.stem.2 ⟨n,hn⟩

def Extends (p q : Stage P h) :=
  p.base ≤ q.base ∧ len q ≤ len p ∧ q.req ⊆ p.req ∧
    (∀ n (hn : n < len q) (hn' : n < len p), digit p n hn' = digit q n hn) ∧
    ∀ n, len q ≤ n → ∀ hn : n < len p, ∀ f ∈ q.req,
      ∀ a, a ∉ (digit p n hn).val → cone p.base ≤ (f.val n a)ᶜ

instance : Preorder (Stage P h) where
  le := Extends
  le_refl p := ⟨le_rfl,le_rfl,Finset.Subset.refl _,fun _ _ _ => rfl,
    fun _ l hn => (hn.not_ge l).elim⟩
  le_trans p q r pq qr := by
    obtain ⟨b,l,u,d,w⟩ := pq
    obtain ⟨c,k,v,e,x⟩ := qr
    refine ⟨b.trans c,k.trans l,v.trans u,?_,?_⟩
    · intro n a z
      exact (d n (a.trans_le k) z).trans (e n a _)
    intro n ge hn f hf
    rcases lt_or_ge n (len q) with a | a
    · rw [d n a hn]
      exact fun i hi => (cone_mono b).trans (x n ge a f hf i hi)
    exact w n a hn f (v hf)

theorem projection : IsProjection (Stage.base (P := P) (h := h)) where
  mono _ _ l := l.1
  dense b := ⟨⟨b,⟨0,fun i => Fin.elim0 i⟩,∅,by simp⟩,le_rfl⟩
  lift p b l := ⟨{p with base := b},⟨l,le_rfl,Finset.Subset.refl _,fun _ _ _ => rfl,
    fun _ a z => (z.not_ge a).elim⟩,le_rfl⟩

private theorem row (b : P) (n : ℕ) (F : Finset (RealName P)) :
    ∃ c ≤ b, ∃ t : Finset ℕ, t.card ≤ F.card ∧
      ∀ f ∈ F, ∀ a, a ∉ t → cone c ≤ (f.val n a)ᶜ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨b,le_rfl,∅,le_rfl,by simp⟩
  | @insert f F out ih =>
    obtain ⟨c,l,t,size,old⟩ := ih
    obtain ⟨d,m,i,u⟩ := cone_le_iSup_iff.mp
      (show cone c ≤ ⨆ a, f.val n a from le_top.trans (f.property.1 n).ge) c le_rfl
    refine ⟨d,m.trans l,insert i t,?_,?_⟩
    · rw [Finset.card_insert_of_notMem out]
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ size)
    intro g hg a ha
    rw [Finset.mem_insert,not_or] at ha
    rcases Finset.mem_insert.mp hg with rfl | mem
    · exact u.trans (le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr
        (g.property.2 _ _ _ (Ne.symm ha.1))))
    exact (cone_mono m).trans (old g mem a ha.2)

/-- A finite list of rows can be decided at one common strengthening. -/
private theorem rows (b : P) (k : ℕ) (F : Finset (RealName P)) :
    ∃ c ≤ b, ∀ n < k, ∃ t : Finset ℕ, t.card ≤ F.card ∧
      ∀ f ∈ F, ∀ a, a ∉ t → cone c ≤ (f.val n a)ᶜ := by
  induction k with
  | zero => exact ⟨b,le_rfl,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    obtain ⟨c,l,old⟩ := ih
    obtain ⟨d,m,t,size,hit⟩ := row c k F
    refine ⟨d,m.trans l,fun n hn => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with lt | rfl
    · obtain ⟨u,small,mem⟩ := old n lt
      exact ⟨u,small,fun f hf a ha => (cone_mono m).trans (mem f hf a ha)⟩
    exact ⟨t,size,hit⟩

/-- Keep the old prefix, then use the first forcing to decide every
promised value up to the new length. This also amalgamates two stems
when there is room for the union of their promises. -/
theorem fill (b : P) (s : Localizer.Prefix h) (F : Finset (RealName P))
    (fit : ∀ n ≥ s.1, F.card ≤ h n) (k : ℕ) (ge : s.1 ≤ k)
    (room : ∀ n ≥ k, 2 * F.card ≤ h n) :
    ∃ t : Stage P h, len t = k ∧ t.req = F ∧
      ∀ p : Stage P h, b ≤ p.base → p.stem = s → p.req ⊆ F → t ≤ p := by
  obtain ⟨c,cb,r⟩ := rows b k F
  choose u size hit using r
  let x (i : Fin k) : NatSlot h i.val :=
    if old : i.val < s.1 then s.2 ⟨i.val,old⟩
    else ⟨u i.val i.isLt,(size i.val i.isLt).trans (fit _ (not_lt.mp old))⟩
  let t : Stage P h := ⟨c,⟨k,x⟩,F,room⟩
  refine ⟨t,rfl,rfl,?_⟩
  rintro ⟨a,w,G,z⟩ l rfl sub
  refine ⟨cb.trans l,ge,sub,?_,?_⟩
  · intro n hn hn'
    change x ⟨n,hn'⟩ = w.2 ⟨n,hn⟩
    exact dite_eq_left hn
  intro n le hn f hf
  change ∀ i, i ∉ (x ⟨n,hn⟩).val → cone c ≤ (f.val n i)ᶜ
  unfold x
  split
  · next lt => exact (lt.not_ge le).elim
  · exact hit n hn f (sub hf)

theorem extend (p : Stage P h) (n : ℕ) : ∃ q ≤ p, n ≤ len q ∧ q.req = p.req := by
  obtain ⟨q,l,e,m⟩ := fill p.base p.stem p.req
    (fun j hj => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (p.room j hj))
    (max n (len p)) (le_max_right _ _)
    (fun j hj => p.room j ((le_max_right _ _).trans hj))
  exact ⟨q,m p le_rfl rfl (Finset.Subset.refl _),(le_max_left _ _).trans_eq l.symm,e⟩

theorem promise (grow : Localizer.Grows h) (p : Stage P h) (v : RealName P) :
    ∃ q ≤ p, v ∈ q.req := by
  classical
  obtain ⟨k,hk⟩ := grow (2 * (insert v p.req).card)
  obtain ⟨q,l,ge,e⟩ := extend p k
  let t : Stage P h := ⟨q.base,q.stem,insert v p.req,fun n hn => (hk n (ge.trans hn)).le⟩
  have tq : t ≤ q := ⟨le_rfl,le_rfl,e.le.trans (Finset.subset_insert _ _),
    fun _ _ _ => rfl,fun _ a z => (z.not_ge a).elim⟩
  exact ⟨t,tq.trans l,Finset.mem_insert_self _ _⟩

theorem stable : PrefixNames.EndExtends (D := NatSlot h) (len (P := P)) digit :=
  fun _ _ l => ⟨l.2.1,l.2.2.2.1⟩

theorem dense (p : Stage P h) (n : ℕ) : ∃ q ≤ p, n < len q := by
  obtain ⟨q,l,m,_⟩ := extend p (n+1)
  exact ⟨q,l,m⟩

noncomputable def generic (P : Type) [Preorder P] (h : ℕ → ℕ) :=
  PrefixNames.generic (D := NatSlot h) (len (P := P)) digit

theorem partition : PartitionName (generic P h) :=
  PrefixNames.partition _ _ stable dense

theorem captures (grow : Localizer.Grows h) (v : ℕ → ℕ → Completion P)
    (hv : PartitionName v) :
    tailValue (caught h) (liftName (projection (h := h) (P := P)).embed v) (generic P h) = ⊤ := by
  refine PrefixNames.relative_tail (D := fun _ => ℕ) (E := NatSlot h)
    (projection (h := h) (P := P)) stable dense (caught h) v fun p => ?_
  obtain ⟨q,l,m⟩ := promise grow p ⟨v,hv⟩
  exact ⟨q,l,len q,fun _ u n k hn => u.2.2.2.2 n k hn ⟨v,hv⟩ m⟩

end InfinitaryCombinatorics.Forcing.RelativeLocalizer
