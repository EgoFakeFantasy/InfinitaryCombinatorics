import InfinitaryCombinatorics.MAD.SplitBranch

/-! Count the old members meeting a positive diagonal. Each coordinate
accounts for finitely many exceptions plus one possible splitting label
outside the countable seed. -/
namespace InfinitaryCombinatorics.MADTheory
open Set Cardinal Invariants
variable {A B : Set (Set ℕ)} {s : Set ℕ}

variable {X : SIndex → Set ℕ}


def SameNode (X : SIndex → Set ℕ) (a b : Set ℕ) :=
  ∃ i, R0.Splits (X i) a ∧ R0.Splits (X i) b ∧
    ∀ j < i, ∃ v, (a ∩ side (X j) v).Finite ∧ (b ∩ side (X j) v).Finite

theorem SameNode.symm {a b} (h : SameNode X a b) : SameNode X b a := by
  obtain ⟨i,h,k,p⟩ := h
  refine ⟨i,k,h,fun j hj => ?_⟩
  obtain ⟨v,hv⟩ := p j hj
  exact ⟨v,hv.symm⟩

def DistinctNodes (X : SIndex → Set ℕ) (D : Set (Set ℕ)) (a b : Set ℕ) :=
  a ∈ D ∨ b ∈ D ∨ ¬ SameNode X a b

theorem small_side {B' : Set ℕ} (h : ¬ PosSplit A s B') :
    ∃ v, InIdeal A (s ∩ side B' v) := by
  by_cases he : InIdeal A (s ∩ B')
  · exact ⟨true,he⟩
  exact ⟨false,not_not.mp fun hn => h ⟨he,hn⟩⟩

theorem unsplit_loss {a t : Set ℕ} {v : Bool}
    (hi : (s ∩ a).Infinite) (h : ¬ R0.Splits t a)
    (he : (s ∩ side t v ∩ a).Finite) : (a ∩ side t v).Finite := by
  apply not_infinite.mp
  intro hp
  have other : (a ∩ side t (!v)).Infinite := by
    rw [side_flip]
    apply (hi.diff he).mono
    exact (fun _ hx => ⟨hx.1.2,fun h' => hx.2 ⟨⟨hx.1.1,h'⟩,hx.1.2⟩⟩)
  apply h
  apply (split_sides _ _).mpr
  intro w
  cases v <;> cases w <;> first | exact hp | exact other

theorem union_bound {I Y : Type} {κ : Cardinal.{0}} (hk : ℵ₀ ≤ κ) (hi : #I ≤ κ)
    (C : I → Set Y) (hc : ∀ i, #(C i) ≤ κ) : #(⋃ i, C i) ≤ κ :=
  (mk_iUnion_le_sum_mk.trans (sum_le_sum _ (fun _ : I => κ) hc)).trans
    ((sum_const' _ _).trans_le ((mul_le_mul' hi le_rfl).trans_eq (mul_eq_self hk)))

theorem early_traces {D : Set (Set ℕ)} (hd : D.Countable)
    (ha : ADFamily A) (hn : A.Pairwise (DistinctNodes X D))
    {d z : SIndex} (hz : d < z)
    (hmin : ∀ i < d, ¬ PosSplit A s (X i)) :
    #{a ∈ traces A s | R0.Splits (X d) a} ≤ max ℵ₀ #(Iio z) := by
  classical
  let κ := max ℵ₀ #(Iio z)
  have hk : ℵ₀ ≤ κ := le_max_left _ _
  have hs : #(Iic d) ≤ κ := (mk_le_mk_of_subset
    (show Iic d ⊆ Iio z from fun _ h => lt_of_le_of_lt h hz)).trans (le_max_right _ _)
  have pick (j : Iic d) : ∃ v, j.val < d → InIdeal A (s ∩ side (X j.val) v) := by
    by_cases h : j.val < d
    · obtain ⟨v,hv⟩ := small_side (hmin _ h)
      exact ⟨v,fun _ => hv⟩
    · exact ⟨false,fun he => (h he).elim⟩
  choose v hv using pick
  let bad (i : Iic d) := if i.val < d then traces A (s ∩ side (X i.val) (v i)) else ∅
  let clean (i : Iic d) := {a ∈ A | a ∉ D ∧ R0.Splits (X i.val) a ∧
    ∀ j : Iic d, j.val < i.val → (a ∩ side (X j.val) (v j)).Finite}
  have bound (i) : #↥(bad i ∪ clean i) ≤ κ := by
    have hb : (bad i).Finite := by
      unfold bad
      split
      · exact ideal_traces_finite ha (hv i (by assumption))
      · exact finite_empty
    have hc : (clean i).Subsingleton := by
      intro a h b k
      by_contra he
      apply ((hn h.1 k.1 he).resolve_left h.2.1).resolve_left k.2.1
      refine ⟨i.val,h.2.2.1,k.2.2.1,fun j hj => ?_⟩
      let u : Iic d := ⟨j,hj.le.trans i.property⟩
      exact ⟨v u,h.2.2.2 u hj,k.2.2.2 u hj⟩
    exact (le_aleph0_iff_set_countable.mpr (hb.union hc.finite).countable).trans hk
  let E := ⋃ i, (bad i ∪ clean i)
  have hE : #E ≤ κ := union_bound hk hs _ bound
  apply le_trans _ ((mk_union_le D E).trans
    ((add_le_add ((le_aleph0_iff_set_countable.mpr hd).trans hk) hE).trans_eq (add_eq_self hk)))
  apply mk_le_mk_of_subset
  rintro a ⟨⟨ha',hi⟩,hsp⟩
  apply or_iff_not_imp_left.mpr
  intro had
  by_contra he
  obtain ⟨i,hsi,hm⟩ := wellFounded_lt.has_min {i | R0.Splits (X i) a} ⟨d,hsp⟩
  have hid : i ≤ d := le_of_not_gt (hm d hsp)
  apply he
  refine mem_iUnion.mpr ⟨⟨i,hid⟩,Or.inr ⟨ha',had,hsi,fun j hj => ?_⟩⟩
  refine unsplit_loss hi (fun h => hm _ h hj) (not_infinite.mp (fun h => he ?_))
  apply mem_iUnion.mpr
  refine ⟨j,Or.inl ?_⟩
  unfold bad
  rw [if_pos (hj.trans_le hid)]
  exact ⟨ha',h⟩

end InfinitaryCombinatorics.MADTheory
