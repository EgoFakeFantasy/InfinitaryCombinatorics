import Formalizations.MeetingMADNegative.RichHomogenization
import Mathlib.Tactic

/-!
# Countable literal rich-menu poison receipt

This is the simultaneous combinatorial core after all local finite menu
decisions have been made.  One actual old actor handles all nodes, the
packets are never changed, and the additional anchor budget at node n
is bounded by that node's menu width.
-/
namespace Formalizations.MeetingMADNegative
open Filter

theorem GapRoom.restrict_floor {a : Set ℕ} {r lo cutoff : ℕ}
    {hi : Option ℕ} (h : GapRoom a r lo hi) (hc : cutoff ≤ lo) :
    GapRoom (a ∩ {x | cutoff < x}) r lo hi := by
  obtain ⟨l,hs,hl,hm⟩ := h
  exact ⟨l,hs,hl,fun x hx =>
    ⟨⟨(hm x hx).1,hc.trans_lt (hm x hx).2.1⟩,(hm x hx).2⟩⟩

theorem Spacing.restrict_floor {a : Set ℕ} {r lo cutoff : ℕ}
    {b : List ℕ} (h : Spacing a r lo b) (hc : cutoff ≤ lo) :
    Spacing (a ∩ {x | cutoff < x}) r lo b := by
  induction b generalizing lo with
  | nil => exact GapRoom.restrict_floor h hc
  | cons x xs ih =>
      exact ⟨h.1,h.2.1.restrict_floor hc,ih h.2.2 (hc.trans h.1.le)⟩

/-- A countably indexed array of literal lifts, with arbitrary menus on
their respective actual packets. -/
structure RichMenuArray (ι : Type*) where
  Y : ι → Set ℕ
  anchors : ι → Set ℕ
  size : ι → ℕ
  oldBudget : ι → ℕ
  menuWidth : ι → ℕ
  cutoff : ι → ℕ
  lift : ∀ n, RichLift (Y n) (anchors n) (size n) (oldBudget n)
  menu : ι → Finset ℕ → Finset (Finset ℕ)
  width : ∀ n p, (menu n ((lift n).packet p)).card ≤ menuWidth n
  subset : ∀ n p B, B ∈ menu n ((lift n).packet p) → B ⊆ (lift n).packet p

/-- A new actual raw carrier and a re-description of the very same
literal packets, with bounded additional anchor count. -/
structure NodePoisonReceipt {ι : Type*} (D : RichMenuArray ι) (a : Set ℕ) (n : ι) where
  carrier : Set ℕ
  extra : ℕ
  extra_le : extra ≤ D.menuWidth n
  anchorPool : Set ℕ
  anchorPool_sub : anchorPool ⊆ a
  actor_disjoint : Disjoint carrier a
  lift : RichLift carrier (D.anchors n ∪ anchorPool) (D.size n)
    (D.oldBudget n + extra)
  literal : ∀ p, ∃ q : RawBase (D.Y n) (D.size n-D.oldBudget n),
    lift.packet p = (D.lift n).packet q
  hit : ∀ p B, B ∈ D.menu n (lift.packet p) →
    D.oldBudget n + D.menuWidth n < B.card →
    ∃ x ∈ B, x ∈ a ∧ D.cutoff n < x

/-- From ordinary MAD hitting and selectivity, one old actor supplies a
simultaneous compatible poison for every countable node/menu. The old
minimal budget need not be uniform across nodes. -/
theorem countable_literal_poison {ι : Type*} [Countable ι] [Nonempty ι] (U : Ultrafilter ℕ)
    (hu : (U : Filter ℕ) ≤ atTop) (hs : PairRamsey U)
    (E : Set (Set ℕ))
    (madHit : ∀ H : Set ℕ, UnboundedCarrier H →
      ∃ a ∈ E, UnboundedCarrier (a ∩ H))
    (hEa : ∀ a ∈ E, aᶜ ∈ U)
    (D : RichMenuArray ι) (hY : ∀ n, D.Y n ∈ U) :
    ∃ a ∈ E, ∃ out : ∀ n, NodePoisonReceipt D a n,
      ∀ n, (out n).carrier ∈ U := by
  classical
  have hlocal : ∀ n, ∃ Z : Set ℕ, ∃ hZ : Z ⊆ D.Y n, Z ∈ U ∧
      ∃ mask : List Bool, mask.length = D.size n-D.oldBudget n ∧
        mask.count true ≤ D.menuWidth n ∧
        D.oldBudget n+mask.count true < D.size n ∧
        StableHighPattern ((D.lift n).restrict hZ) (D.menu n) (D.menuWidth n) mask := by
    intro n
    exact rich_homogeneous_pattern U hu hs (hY n) (D.lift n) (D.menu n)
      (D.menuWidth n) (D.width n) (D.subset n)
  choose Z Zsub Zmem mask mlen mwidth mproper mpattern using hlocal
  obtain ⟨e,he⟩ := exists_surjective_nat ι
  obtain ⟨H,hH,hh₀⟩ := selective_pseudointersection U hu hs (Z ∘ e) (fun n => Zmem (e n))
  have hh : ∀ n : ι, ∃ d : ℕ, ∀ x ∈ H, d < x → x ∈ Z n := by
    intro n
    obtain ⟨i,rfl⟩ := he n
    exact hh₀ i
  obtain ⟨a,ha,hC⟩ := madHit H (carrier_tail_nonempty U hu hH)
  let C : Set ℕ := a ∩ H
  have hcU : Cᶜ ∈ U := mem_of_superset (hEa a ha) (by
    intro x hx hxc
    exact hx hxc.1)
  obtain ⟨J,hJ,Jsub,Jdis,hspace⟩ := selective_all_spacing U hu hs hH hC hcU
  have hlift : ∀ n, ∃ out : NodePoisonReceipt D a n, out.carrier ∈ U := by
    intro n
    obtain ⟨d,hd⟩ := hh n
    let A : Set ℕ := C ∩ {x | d < x}
    let lo := max (D.cutoff n) d
    let m := (mask n).count true
    obtain ⟨c,hc⟩ := hspace m lo
    let K : Set ℕ := J ∩ {x | max c d < x}
    have hK : K ∈ U := inter_mem hJ (hu (eventually_gt_atTop (max c d)))
    have hKZ : K ⊆ Z n := fun x hx => hd x (Jsub hx.1) ((le_max_right c d).trans_lt hx.2)
    have hAZ : A ⊆ Z n := fun x hx => hd x hx.1.2 hx.2
    have hKa : Disjoint K A := Jdis.mono Set.inter_subset_left Set.inter_subset_left
    have hspaces : ∀ p : RawBase K (D.size n-(D.oldBudget n+m)),
        Spacing A m lo p.points := by
      intro p
      have hh' := hc p.points p.sorted (fun x hx => ⟨(p.mem x hx).1,
        show c < x from (lt_of_le_of_lt (le_max_left c d) (p.mem x hx).2)⟩)
      exact hh'.restrict_floor (le_max_right _ _)
    obtain ⟨L',hL'⟩ := literal_rich_rewrite ((D.lift n).restrict (Zsub n))
      (D.menu n) (mask n) (mlen n) rfl (mproper n) hKZ hAZ hKa
      hspaces (mpattern n)
    let out : NodePoisonReceipt D a n :=
      { carrier := K
        extra := m
        extra_le := mwidth n
        anchorPool := A
        anchorPool_sub := fun x hx => hx.1.1
        actor_disjoint := Set.disjoint_left.mpr
          (fun x hx hxa => Set.disjoint_left.mp Jdis hx.1 ⟨hxa,Jsub hx.1⟩)
        lift := L'
        literal := by
          intro p
          obtain ⟨q,hq,_,_,_⟩ := hL' p
          exact ⟨q.widen (Zsub n),hq⟩
        hit := by
          intro p B hB hhigh
          obtain ⟨q,hq,hi,habove,hhit⟩ := hL' p
          obtain ⟨x,hxB,hxA,hxlo⟩ := hhit B hB hhigh
          exact ⟨x,hxB,hxA.1.1,(le_max_left _ _).trans_lt hxlo⟩ }
    exact ⟨out,hK⟩
  choose out hvalid using hlift
  exact ⟨a,ha,out,hvalid⟩

#print axioms Spacing.restrict_floor
#print axioms countable_literal_poison

end Formalizations.MeetingMADNegative



