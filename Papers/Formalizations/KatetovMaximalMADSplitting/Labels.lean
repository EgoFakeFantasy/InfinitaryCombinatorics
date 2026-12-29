import Formalizations.KatetovMaximalMADSplitting.Selection

namespace InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
open Set Cardinal MADTheory SetIdeal

/-- A label is a genuine binary initial segment of the splitting index.
Representing its domain as a lower set avoids selecting ordinal representatives
for the limit label of a branch. -/
structure Label where
  dom : Set SIndex
  lower : IsLowerSet dom
  bit : dom → Bool

def Label.empty : Label :=
  ⟨∅,fun _ _ _ h => h,fun i => i.property.elim⟩

def Label.Extends (l k : Label) : Prop :=
  ∃ h : k.dom ⊆ l.dom, ∀ i : k.dom, l.bit ⟨i.val,h i.property⟩ = k.bit i

def Label.Incompatible (l k : Label) : Prop :=
  ∃ (i : l.dom) (j : k.dom), i.val = j.val ∧ l.bit i ≠ k.bit j

theorem Label.extends_refl (l : Label) : l.Extends l :=
  ⟨Subset.rfl,fun _ => rfl⟩

theorem Label.extends_trans {a b c : Label} (hab : a.Extends b) (hbc : b.Extends c) :
    a.Extends c := by
  obtain ⟨sub₁,h₁⟩ := hab
  obtain ⟨sub₂,h₂⟩ := hbc
  refine ⟨sub₂.trans sub₁,fun i => ?_⟩
  exact (h₁ ⟨i.val,sub₂ i.property⟩).trans (h₂ i)

theorem Label.extends_empty (l : Label) : l.Extends Label.empty :=
  ⟨empty_subset _,fun i => i.property.elim⟩

theorem Label.incompatible_symm {l k : Label} (h : l.Incompatible k) : k.Incompatible l := by
  obtain ⟨i,j,he,hne⟩ := h
  exact ⟨j,i,he.symm,hne.symm⟩

theorem Label.incompatible_of_extends {l k l' k' : Label}
    (hi : l.Incompatible k) (hl : l'.Extends l) (hk : k'.Extends k) :
    l'.Incompatible k' := by
  obtain ⟨i,j,he,hne⟩ := hi
  obtain ⟨sl,hl⟩ := hl
  obtain ⟨sk,hk⟩ := hk
  exact ⟨⟨i.val,sl i.property⟩,⟨j.val,sk j.property⟩,he,by
    rw [hl i,hk j]; exact hne⟩

theorem Label.dom_comparable (l k : Label) : l.dom ⊆ k.dom ∨ k.dom ⊆ l.dom := by
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn.1
  obtain ⟨y,hy,hy'⟩ := not_subset.mp hn.2
  rcases le_total x y with h|h
  · exact hx' (k.lower h hy)
  · exact hy' (l.lower h hx)

theorem Label.comparable_of_compatible {l k : Label} (h : ¬ l.Incompatible k) :
    l.Extends k ∨ k.Extends l := by
  have eq (i : l.dom) (j : k.dom) (he : i.val = j.val) : l.bit i = k.bit j := by
    by_contra hn
    exact h ⟨i,j,he,hn⟩
  rcases Label.dom_comparable l k with hs|hs
  · exact Or.inr ⟨hs,fun i => (eq i ⟨i.val,hs i.property⟩ rfl).symm⟩
  · exact Or.inl ⟨hs,fun i => eq ⟨i.val,hs i.property⟩ i rfl⟩

theorem Label.eq_of_same_dom {l k : Label} (he : l.dom = k.dom)
    (h : l.Extends k) : l = k := by
  cases l with
  | mk ld ll lb =>
    cases k with
    | mk kd kl kb =>
      change ld = kd at he
      subst kd
      obtain ⟨s,hs⟩ := h
      have e : lb = kb := funext hs
      subst kb
      rfl

/-- Literal set labels and whole-row tail labels are separate conditions. -/
def Label.Carries (E : SIndex → Set ℕ) (l : Label) (Y : Set ℕ) : Prop :=
  ∀ i : l.dom, AlmostSubset Y (side (E i.val) (l.bit i))

def Label.TailCarries (E : SIndex → Set ℕ) (l : Label) (Y : ℕ → Set ℕ) : Prop :=
  ∀ i : l.dom, ∃ N, ∀ n ≥ N, Y n ⊆ side (E i.val) (l.bit i)

theorem Label.incompatible_carries_finite {E : SIndex → Set ℕ} {l k : Label} {Y Z : Set ℕ}
    (hi : l.Incompatible k) (hy : l.Carries E Y) (hz : k.Carries E Z) :
    (Y ∩ Z).Finite := by
  obtain ⟨i,j,he,hne⟩ := hi
  have hflip : k.bit j = !(l.bit i) := by
    cases h₁ : l.bit i <;> cases h₂ : k.bit j <;> simp_all
  have hf := hz j
  rw [← he,hflip,side_flip] at hf
  exact ((hy i).union hf).subset (by
    intro n hn
    by_cases hm : n ∈ side (E i.val) (l.bit i)
    · exact Or.inr ⟨hn.2,by simpa using hm⟩
    · exact Or.inl ⟨hn.1,hm⟩)

theorem Label.incompatible_tail_carries_finite {E : SIndex → Set ℕ} {l k : Label}
    {Y : ℕ → Set ℕ} {Z : Set ℕ} (hi : l.Incompatible k)
    (hy : l.TailCarries E Y) (hz : k.Carries E Z)
    (hrow : ∀ n, (Y n ∩ Z).Finite) : ((⋃ n,Y n) ∩ Z).Finite := by
  obtain ⟨i,j,he,hne⟩ := hi
  have hflip : k.bit j = !(l.bit i) := by
    cases h₁ : l.bit i <;> cases h₂ : k.bit j <;> simp_all
  obtain ⟨N,hN⟩ := hy i
  have hf := hz j
  rw [← he,hflip,side_flip] at hf
  apply (((finite_lt_nat N).biUnion fun n _ => hrow n).union hf).subset
  intro x hx
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx.1
  by_cases h : n < N
  · exact Or.inl (mem_iUnion₂.mpr ⟨n,h,hn,hx.2⟩)
  · exact Or.inr ⟨hx.2,by simpa using hN n (Nat.le_of_not_gt h) hn⟩


theorem Label.extends_antisymm {l k : Label} (hl : l.Extends k) (hk : k.Extends l) :
    l = k := Label.eq_of_same_dom (Subset.antisymm hk.choose hl.choose) hl

/-- A proper initial segment of a label is determined by its first omitted
coordinate. This is the counting step behind the scheduled jobs. -/
noncomputable def Label.prefixCode (l : Label) (k : {k : Label // l.Extends k}) :
    Option l.dom :=
  if h : k.val.dom = l.dom then none
  else some ⟨wellFounded_lt.min (l.dom \ k.val.dom) (by
    have hh := k.property.choose
    by_contra hn
    apply h
    apply Subset.antisymm hh
    intro i hi
    by_contra hk
    exact hn ⟨i,hi,hk⟩),
    (wellFounded_lt.min_mem (l.dom \ k.val.dom) _).1⟩

theorem Label.prefixCode_injective (l : Label) : Function.Injective l.prefixCode := by
  classical
  intro k r he
  by_cases hk : k.val.dom = l.dom <;> by_cases hr : r.val.dom = l.dom
  · exact Subtype.ext ((Label.eq_of_same_dom hk.symm k.property).symm.trans
      (Label.eq_of_same_dom hr.symm r.property))
  · simp [prefixCode,hk,hr] at he
  · simp [prefixCode,hk,hr] at he
  · have h₁ : (l.dom \ k.val.dom).Nonempty := by
      by_contra hn
      apply hk
      exact Subset.antisymm k.property.choose (fun i hi => by
        by_contra h; exact hn ⟨i,hi,h⟩)
    have h₂ : (l.dom \ r.val.dom).Nonempty := by
      by_contra hn
      apply hr
      exact Subset.antisymm r.property.choose (fun i hi => by
        by_contra h; exact hn ⟨i,hi,h⟩)
    let a := wellFounded_lt.min (l.dom \ k.val.dom) h₁
    let b := wellFounded_lt.min (l.dom \ r.val.dom) h₂
    have hab : a = b := by
      simpa [prefixCode,hk,hr,a,b] using congrArg (Option.map Subtype.val) he
    have ha : a ∈ l.dom \ k.val.dom := wellFounded_lt.min_mem _ _
    have hb : b ∈ l.dom \ r.val.dom := wellFounded_lt.min_mem _ _
    have ek : k.val.dom = Iio a := by
      apply Subset.antisymm
      · intro i hi
        by_contra h
        exact ha.2 (k.val.lower (le_of_not_gt h) hi)
      · intro i hi
        by_contra hn
        have hii : i ∈ l.dom := l.lower hi.le ha.1
        exact wellFounded_lt.not_lt_min _ (show i ∈ l.dom \ k.val.dom from ⟨hii,hn⟩) hi
    have er : r.val.dom = Iio b := by
      apply Subset.antisymm
      · intro i hi
        by_contra h
        exact hb.2 (r.val.lower (le_of_not_gt h) hi)
      · intro i hi
        by_contra hn
        have hii : i ∈ l.dom := l.lower hi.le hb.1
        exact wellFounded_lt.not_lt_min _ (show i ∈ l.dom \ r.val.dom from ⟨hii,hn⟩) hi
    have ed : k.val.dom = r.val.dom := by rw [ek,er,hab]
    apply Subtype.ext
    apply Label.eq_of_same_dom ed
    obtain ⟨hk',hk''⟩ := k.property
    obtain ⟨hr',hr''⟩ := r.property
    refine ⟨fun i hi => ed.symm ▸ hi,?_⟩
    intro i
    exact (hk'' ⟨i.val,ed.symm ▸ i.property⟩).symm.trans (hr'' i)

theorem Label.prefixes_countable {l : Label} (h : l.dom.Countable) :
    {k : Label | l.Extends k}.Countable := by
  let _ : Countable l.dom := h
  change Countable {k : Label // l.Extends k}
  exact l.prefixCode_injective.countable

theorem Label.bounded_countable (hs : R0.splittingNumber = ℵ₁) (l : Label)
    (hl : l.dom = ∅ ∨ ∃ i : SIndex, l.dom = Iic i) : l.dom.Countable := by
  rcases hl with h|⟨i,hi⟩
  · rw [h]; exact countable_empty
  · rw [hi,show Iic i = insert i (Iio i) by ext x; simp [le_iff_lt_or_eq,or_comm]]
    apply Countable.insert
    apply le_aleph0_iff_set_countable.mp
    apply lt_aleph_one_iff.mp
    rw [← hs]
    exact lt_ord.mp (Ordinal.typein_lt_self i)

end InfinitaryCombinatorics.Formalizations.KatetovMaximalMADSplitting
