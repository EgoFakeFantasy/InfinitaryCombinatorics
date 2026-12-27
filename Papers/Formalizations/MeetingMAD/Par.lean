import Formalizations.MeetingMAD.PositiveDiagonal
import InfinitaryCombinatorics.MAD.SplitCofinality
import InfinitaryCombinatorics.Invariants.Bounding

namespace Formalizations.MeetingMAD

open Set Cardinal
open InfinitaryCombinatorics Invariants MADTheory

/-- A cardinal-small family of rates has a common eventual bound, without
requiring the index type to have been coded as a family of subsets. -/
theorem rates_bound {ι : Type} (hι : #ι < boundingNumber) (f : ι → ℕ → ℕ) :
    ∃ g, ∀ i, EventuallyLE (f i) g := by
  classical
  by_contra h
  have hUnb : ¬∃ g, ∀ a ∈ Set.range f, EventuallyLE a g := by
    rintro ⟨g,hg⟩
    exact h ⟨g,fun i => hg _ (Set.mem_range_self i)⟩
  have hc : boundingNumber ≤ #(Set.range f) :=
    csInf_le' ⟨Set.range f,hUnb,rfl⟩
  exact hι.not_ge (hc.trans mk_range_le)

theorem countable_product_small {ι : Type} {κ : Cardinal.{0}}
    (hκ : ℵ₀ < κ) (hι : #ι < κ) : #(ι × ℕ) < κ := by
  rw [mk_prod,lift_id,lift_id,mk_nat]
  exact mul_lt_of_lt hκ.le hι hκ

/-- Fewer than s two-valued maps have a common infinite subset on which each
map is eventually constant. -/
theorem unary_common_tail {ι : Type} (hι : #ι < R0.splittingNumber)
    (Y : Set ℕ) (hY : Y.Infinite) (v : ι → ℕ → Bool) :
    ∃ Z ⊆ Y, Z.Infinite ∧ ∀ i, ∃ N a, ∀ x ∈ Z, N ≤ x → v i x = a := by
  classical
  let U := Set.range (fun i => {x | v i x = true})
  have hU : #U < R0.splittingNumber := (mk_range_le).trans_lt hι
  obtain ⟨Z,hZY,hZ,hunsplit⟩ := MADTheory.thin_tests hY hU
  refine ⟨Z,hZY,hZ,fun i => ?_⟩
  have h := hunsplit {x | v i x = true} (Set.mem_range_self i)
  unfold R0.Splits at h
  rcases not_and_or.mp h with h | h
  · obtain ⟨N,hN⟩ := (Set.not_infinite.mp h).bddAbove
    refine ⟨N+1,false,fun x hx hcut => ?_⟩
    cases he : v i x with
    | false => rfl
    | true =>
      have hm := hN (show x ∈ Z ∩ {x | v i x = true} from ⟨hx,he⟩)
      exact False.elim (by omega)
  · obtain ⟨N,hN⟩ := (Set.not_infinite.mp h).bddAbove
    refine ⟨N+1,true,fun x hx hcut => ?_⟩
    cases he : v i x with
    | true => rfl
    | false =>
      have hm := hN (show x ∈ Z \ {x | v i x = true} from ⟨hx,by simp [he]⟩)
      exact False.elim (by omega)

def TailHomogeneous (r : ℕ) (c : Finset ℕ → Bool) (Z : Set ℕ) : Prop :=
  ∃ N a, ∀ e : Finset ℕ, e.card = r → (↑e : Set ℕ) ⊆ Z →
    (∀ x ∈ e, N ≤ x) → c e = a

/-- The finite-arity common-tail Ramsey bound min(b,s), proved from the
actual library's cardinal invariants. For a fixed coloring, link cutoffs
are pointwise combined by one eventual bounding function. -/
theorem par_small (r : ℕ) {ι : Type} (hb : #ι < boundingNumber)
    (hs : #ι < R0.splittingNumber) (Y : Set ℕ) (hY : Y.Infinite)
    (c : ι → Finset ℕ → Bool) :
    ∃ Z ⊆ Y, Z.Infinite ∧ ∀ i, TailHomogeneous r (c i) Z := by
  classical
  induction r generalizing ι Y with
  | zero =>
    exact ⟨Y,Subset.rfl,hY,fun i => ⟨0,c i ∅,fun e he _ _ => by rw [Finset.card_eq_zero.mp he]⟩⟩
  | succ r ih =>
    have hbp := countable_product_small aleph0_lt_boundingNumber hb
    have hsp := countable_product_small InfinitaryCombinatorics.aleph0_lt_splittingNumber hs
    obtain ⟨U,hUY,hU,hTail⟩ := ih hbp hsp Y hY
      (fun q : ι × ℕ => fun e => c q.1 (insert q.2 e))
    choose N v hNv using hTail
    obtain ⟨g,hg⟩ := rates_bound hb (fun i x => N (i,x))
    have hchoose (k : ℕ) : ∃ x ∈ U, k < x := exists_nat_gt_of_infinite hU k
    choose next hnext hnextgt using hchoose
    let p : ℕ → ℕ := Nat.rec (next 0) (fun _ x => next (max x (g x)))
    have hp (n : ℕ) : p n ∈ U := by cases n <;> exact hnext _
    have hpgt (n : ℕ) : max (p n) (g (p n)) < p (n+1) := hnextgt _
    have hstrict : StrictMono p := strictMono_nat_of_lt_succ (fun n =>
      lt_of_le_of_lt (le_max_left _ _) (hpgt n))
    let W := Set.range p
    have hW : W.Infinite := Set.infinite_range_of_injective hstrict.injective
    have hWU : W ⊆ U := by rintro x ⟨n,rfl⟩; exact hp n
    obtain ⟨Z,hZW,hZ,hun⟩ := unary_common_tail hs W hW (fun i x => v (i,x))
    refine ⟨Z,hZW.trans (hWU.trans hUY),hZ,fun i => ?_⟩
    obtain ⟨M,hM⟩ := hg i
    obtain ⟨L,a,hLa⟩ := hun i
    refine ⟨max M L,a,fun e he heZ hcut => ?_⟩
    have hePos : 0 < e.card := by omega
    let x := e.min' (Finset.card_pos.mp hePos)
    have hx : x ∈ e := Finset.min'_mem _ _
    have hxZ := heZ hx
    have hxW := hZW hxZ
    obtain ⟨n,hn⟩ := hxW
    have hN : N (i,x) ≤ g x := hM x (by have := hcut x hx; omega)
    have htail : ∀ y ∈ e.erase x, N (i,x) ≤ y := by
      intro y hy
      have hy' := Finset.mem_erase.mp hy
      have hyx : x < y := lt_of_le_of_ne (Finset.min'_le _ _ hy'.2) hy'.1.symm
      obtain ⟨m,hm⟩ := hZW (heZ hy'.2)
      have hnm : n < m := by
        apply hstrict.lt_iff_lt.mp
        rwa [hn,hm]
      have hgy : g x < y := by
        rw [← hn,← hm]
        exact lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) (hpgt n))
          (hstrict.monotone (Nat.succ_le_of_lt hnm))
      exact le_trans hN hgy.le
    have hcard : (e.erase x).card = r := by
      have := Finset.card_erase_add_one hx
      omega
    have hhom := hNv (i,x) (e.erase x) hcard
      (fun y hy => hWU (hZW (heZ (Finset.mem_of_mem_erase hy)))) htail
    have hv := hLa x hxZ (by have := hcut x hx; omega)
    rw [← Finset.insert_erase hx]
    exact hhom.trans hv

end Formalizations.MeetingMAD