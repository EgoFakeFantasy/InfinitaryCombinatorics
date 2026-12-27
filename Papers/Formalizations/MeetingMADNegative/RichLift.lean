import Formalizations.MeetingMADNegative.OrderedInsertion
import Formalizations.MeetingMADNegative.FiniteMenus
import Mathlib.Tactic

namespace Formalizations.MeetingMADNegative

/-- The actual increasing enumeration of a finite free subset. -/
structure RawBase (Y : Set ℕ) (k : ℕ) where
  points : List ℕ
  sorted : points.Pairwise (· < ·)
  length_eq : points.length = k
  mem : ∀ x ∈ points, x ∈ Y

theorem RawBase.nodup {Y : Set ℕ} {k : ℕ} (p : RawBase Y k) :
    p.points.Nodup := p.sorted.imp (fun h => Nat.ne_of_lt h)

theorem RawBase.card {Y : Set ℕ} {k : ℕ} (p : RawBase Y k) :
    p.points.toFinset.card = k := by
  rw [List.toFinset_card_of_nodup p.nodup, p.length_eq]

/-- Exact r-anchor lift on *every* ordered free base from the carrier. The
packet has fixed physical arity k; no changes of this packet are implicit. -/
structure RichLift (Y F : Set ℕ) (k r : ℕ) where
  disjoint : Disjoint Y F
  proper : r < k
  packet : RawBase Y (k-r) → Finset ℕ
  card_eq : ∀ p, (packet p).card = k
  base_subset : ∀ p, p.points.toFinset ⊆ packet p
  extras_mem : ∀ p, ∀ x ∈ packet p, x ∉ p.points → x ∈ F

theorem Interleaves.mem_free_or_anchor {a : Set ℕ} {mask : List Bool} {p q : List ℕ}
    (h : Interleaves a mask p q) :
    ∀ x ∈ q, x ∈ p ∨ x ∈ a := by
  induction h with
  | nil => simp
  | free h ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl List.mem_cons_self
      · rcases ih x hx with hh | hh
        · exact Or.inl (List.mem_cons_of_mem _ hh)
        · exact Or.inr hh
  | anchor hx h ih =>
      intro x hxq
      rcases List.mem_cons.mp hxq with rfl | hxq
      · exact Or.inr hx
      · exact ih x hxq

/-- Binary mask counts exhaust the literal number of positions. -/
theorem bool_counts (l : List Bool) :
    l.count true + l.count false = l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp_all <;> omega

/-- The exact stabilized positional requirement on literal high menus. -/
def StableHighPattern {Y F : Set ℕ} {k r : ℕ}
    (L : RichLift Y F k r) (menu : Finset ℕ → Finset (Finset ℕ))
    (h : ℕ) (mask : List Bool) : Prop :=
  ∀ p B, B ∈ menu (L.packet p) → r+h < B.card →
    ∃ (i x : ℕ), mask[i]? = some true ∧ p.points[i]? = some x ∧ x ∈ B

/-- Re-describe each *same* original packet using a shorter free tuple and
new anchors in a; actual menu statements on that original packet remain
unchanged. -/
theorem literal_rich_rewrite {Y Y' F a : Set ℕ} {k r m h lo : ℕ}
    (L : RichLift Y F k r)
    (menu : Finset ℕ → Finset (Finset ℕ))
    (mask : List Bool)
    (hlen : mask.length = k-r) (hm : mask.count true = m)
    (hproper : r+m < k)
    (hY : Y' ⊆ Y) (haY : a ⊆ Y)
    (hd : Disjoint Y' a)
    (hspace : ∀ p : RawBase Y' (k-(r+m)), Spacing a m lo p.points)
    (hpatt : StableHighPattern L menu h mask) :
    ∃ L' : RichLift Y' (F ∪ a) k (r+m),
      ∀ p, ∃ q : RawBase Y (k-r),
        L'.packet p = L.packet q ∧ Interleaves a mask p.points q.points ∧
        (∀ x ∈ q.points, lo < x) ∧
        ∀ B ∈ menu (L'.packet p), r+h < B.card →
          ∃ x ∈ B, x ∈ a ∧ lo < x := by
  classical
  have hcount := bool_counts mask
  have hfalse : mask.count false = k-(r+m) := by omega
  have hinsert : ∀ p : RawBase Y' (k-(r+m)), ∃ q : RawBase Y (k-r),
      Interleaves a mask p.points q.points ∧ ∀ x ∈ q.points, lo < x := by
    intro p
    obtain ⟨q,hi,hq,habove⟩ := insert_marked_positions a mask p.points m lo
      (p.length_eq.trans hfalse.symm) (by omega) (hspace p)
    refine ⟨⟨q,hq,hi.length.trans hlen,?_⟩,hi,habove⟩
    intro x hx
    rcases hi.mem_free_or_anchor x hx with hx | hx
    · exact hY (p.mem x hx)
    · exact haY hx
  choose q hq habove using hinsert
  have hd' : Disjoint Y' (F ∪ a) := by
    rw [Set.disjoint_union_right]
    exact ⟨L.disjoint.mono_left hY,hd⟩
  let L' : RichLift Y' (F ∪ a) k (r+m) :=
    { disjoint := hd'
      proper := hproper
      packet := fun p => L.packet (q p)
      card_eq := fun p => L.card_eq (q p)
      base_subset := by
        intro p x hx
        apply L.base_subset (q p)
        exact List.mem_toFinset.mpr ((hq p).free_sublist.subset (List.mem_toFinset.mp hx))
      extras_mem := by
        intro p x hx hfree
        by_cases hraw : x ∈ (q p).points
        · exact Or.inr (((hq p).mem_free_or_anchor x hraw).resolve_left hfree)
        · exact Or.inl (L.extras_mem (q p) x hx hraw) }
  refine ⟨L',?_⟩
  intro p
  refine ⟨q p,rfl,hq p,habove p,?_⟩
  intro B hB hhigh
  obtain ⟨i,x,hmark,hx,hxB⟩ := hpatt (q p) B hB hhigh
  obtain ⟨z,hza,hz⟩ := (hq p).marked_mem i hmark
  have heq : x=z := Option.some.inj (hx.symm.trans hz)
  subst z
  obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp hx
  have hxm : x ∈ (q p).points := he ▸ List.getElem_mem hi
  exact ⟨x,hxB,hza,habove p x hxm⟩

#print axioms RawBase.card
#print axioms Interleaves.mem_free_or_anchor
#print axioms literal_rich_rewrite

end Formalizations.MeetingMADNegative


