import Formalizations.MeetingMADAdditive.Rows
import InfinitaryCombinatorics.MAD.Katetov

namespace Formalizations.MeetingMADAdditive
open Set Cardinal Finset
open InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal PcfProject.Ideal
open Formalizations.MeetingMAD
open scoped NNReal ENNReal

theorem rowPart_card_le_one {C : RowSystem} {X : Set (Point C)}
    (h : ∀ p ∈ X, ∀ q ∈ X, p.val.1 = q.val.1 → p = q) (n : ℕ) :
    (rowPart C X n).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact tag_injective C n (h _ (mem_rowPart.mp hx) _ (mem_rowPart.mp hy) rfl)

theorem additive_singleton (C : RowSystem) (w : Point C → ℝ≥0) (p : Point C) :
    (additiveIdeal C w).Small (· ∈ ({p} : Set (Point C))) := by
  refine ⟨w p,fun n => ?_⟩
  have hu := rowMass_upper (n := n) (w := w) (X := {p}) (M := w p)
    (fun q hq => by rw [Set.mem_singleton_iff.mp hq])
  have hc : (rowPart C {p} n).card ≤ 1 :=
    rowPart_card_le_one (fun x hx y hy _ => (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm) n
  exact hu.trans (by simpa using mul_le_mul_of_nonneg_right (show ((rowPart C {p} n).card : ℝ≥0) ≤ 1 by exact_mod_cast hc) (show 0 ≤ w p by positivity))

theorem additive_admissible {C : RowSystem} {w : Point C → ℝ≥0}
    (hp : (additiveIdeal C w).IsProper) : Admissible (additiveIdeal C w) :=
  ⟨hp,additive_singleton C w⟩

theorem row_fiber_finite (C : RowSystem) (n : ℕ) :
    {p : Point C | p.val.1 = n}.Finite := by
  classical
  apply ((C n).attach.finite_toSet.image (tag : Row C n → Point C)).subset
  intro p hp
  have h : p.val.1 = n := hp
  let x : Row C n := ⟨p.val.2,h ▸ p.property⟩
  refine ⟨x,Finset.mem_attach _ _,?_⟩
  exact Subtype.ext (Prod.ext h.symm rfl)

theorem bounded_weights_tall {C : RowSystem} {w : Point C → ℝ≥0}
    (h : ∃ M : ℝ≥0, ∀ p, w p ≤ M) : Tall (additiveIdeal C w) := by
  classical
  obtain ⟨M,hM⟩ := h
  intro X hX
  let r : Point C → ℕ := fun p => p.val.1
  let S : Set ℕ := r '' X
  have hs : S.Infinite := by
    intro hS
    apply hX
    apply (hS.biUnion (fun n _ => row_fiber_finite C n)).subset
    intro p hp
    exact mem_biUnion (mem_image_of_mem r hp) rfl
  have chooseP (n : S) : ∃ p ∈ X, r p = n.val := n.property
  choose p hp hr using chooseP
  let Y : Set (Point C) := range p
  have hi : Function.Injective p := by
    intro n m e
    apply Subtype.ext
    exact (hr n).symm.trans ((congrArg r e).trans (hr m))
  let : Infinite S := hs.to_subtype
  have hY : Y.Infinite := infinite_range_of_injective hi
  have hsub : Y ⊆ X := range_subset_iff.mpr hp
  have hunique : ∀ a ∈ Y, ∀ b ∈ Y, a.val.1 = b.val.1 → a = b := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ he
    have e : i = j := Subtype.ext ((hr i).symm.trans (he.trans (hr j)))
    rw [e]
  refine ⟨Y,hsub,hY,⟨M,fun n => ?_⟩⟩
  have hu := rowMass_upper (w := w) (X := Y) (fun q _ => hM q) n
  have hc := rowPart_card_le_one hunique n
  exact hu.trans (by simpa using mul_le_mul_of_nonneg_right (show ((rowPart C Y n).card : ℝ≥0) ≤ 1 by exact_mod_cast hc) (show 0 ≤ M by positivity))

/-- Unbounded singleton weights give an actual reduction into Fin. -/
theorem unbounded_weights_katetov_fin {C : RowSystem} {w : Point C → ℝ≥0}
    (h : ¬ ∃ M : ℝ≥0, ∀ p, w p ≤ M) :
    Katetov (additiveIdeal C w) (finiteSet ℕ) := by
  classical
  push Not at h
  choose f hf using fun n : ℕ => h (n : ℝ≥0)
  refine ⟨f,fun X hX => ?_⟩
  obtain ⟨M,hM⟩ := small_point_weight_bound hX
  obtain ⟨K,hK⟩ := exists_nat_gt M
  change (f ⁻¹' X).Finite
  apply (finite_lt_nat K).subset
  intro n hn
  have hlt : (n : ℝ≥0) < K := ((hf n).trans_le (hM _ hn)).trans hK
  exact_mod_cast hlt

theorem additive_tall_iff {C : RowSystem} {w : Point C → ℝ≥0} :
    Tall (additiveIdeal C w) ↔ ∃ M : ℝ≥0, ∀ p, w p ≤ M := by
  classical
  refine ⟨?_,bounded_weights_tall⟩
  intro ht
  by_contra hn
  push Not at hn
  choose f hf using fun n : ℕ => hn (n : ℝ≥0)
  have hr : (range f).Infinite := by
    intro hfin
    obtain ⟨M,hM⟩ := (hfin.image w).bddAbove
    obtain ⟨N,hN⟩ := exists_nat_gt M
    exact (hN.trans (hf N)).not_ge (hM (mem_image_of_mem w (mem_range_self N)))
  obtain ⟨Y,hY,hi,hs⟩ := ht _ hr
  obtain ⟨M,hM⟩ := small_point_weight_bound hs
  obtain ⟨N,hN⟩ := exists_nat_gt M
  apply hi ((finite_lt_nat N).image f |>.subset ?_)
  intro p hp
  obtain ⟨n,rfl⟩ := hY hp
  refine ⟨n,?_ ,rfl⟩
  exact_mod_cast ((hf n).trans_le (hM _ hp)).trans hN

/-- The actual row-index map reduces Fin to the tagged ED_fin ideal. -/
theorem fin_katetov_edFin : Katetov (finiteSet ℕ) edFinIdeal := by
  refine ⟨fun p => p.val.1,fun X hX => ?_⟩
  change X.Finite at hX
  obtain ⟨N,hN⟩ := hX.bddAbove
  refine (edFin_small_iff_tail _).mpr ⟨0,N+1,fun n hn => ?_⟩
  have he : trace edFinDomain ((fun p : EDFinPoint => p.val.1) ⁻¹' X) n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨_,h⟩
    exact (Nat.not_le_of_gt (lt_of_lt_of_le (Nat.lt_succ_self N) hn)) (hN h)
  rw [he]
  simp

theorem high_unbounded_rows {C : RowSystem} {w : Point C → ℝ≥0}
    (bound : ∃ M : ℝ≥0, ∀ p, w p ≤ M)
    {ε : ℝ≥0} (h : ¬ (additiveIdeal C w).Small (· ∈ high C w ε)) :
    ∀ k : ℕ, ∃ n, k < (rowPart C (high C w ε) n).card := by
  obtain ⟨M,hM⟩ := bound
  intro k
  by_contra! hn
  apply h
  refine ⟨(k : ℝ≥0)*M,fun n => ?_⟩
  exact (rowMass_upper (w := w) (X := high C w ε) (fun p _ => hM p) n).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hn n) (show 0 ≤ M by positivity))

/-- Bounded singleton weights and one positive high band pay the ED_fin
reduction on the whole tagged carrier, with no restriction of J. -/
theorem high_positive_katetov_edFin {C : RowSystem} {w : Point C → ℝ≥0}
    (bound : ∃ M : ℝ≥0, ∀ p, w p ≤ M)
    {ε : ℝ≥0} (he : 0 < ε)
    (h : ¬ (additiveIdeal C w).Small (· ∈ high C w ε)) :
    Katetov (additiveIdeal C w) edFinIdeal := by
  classical
  choose n hn using high_unbounded_rows bound h
  let H := high C w ε
  let e (k : ℕ) (i : Fin (k+1)) : Row C (n k) :=
    (rowPart C H (n k)).orderEmbOfFin rfl ⟨i.val,i.isLt.trans_le (Nat.succ_le_iff.mpr (hn k))⟩
  have ei (k : ℕ) : Function.Injective (e k) := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun z : Fin (rowPart C H (n k)).card => z.val)
      (((rowPart C H (n k)).orderEmbOfFin rfl).injective h)
  have em (k : ℕ) (i : Fin (k+1)) : e k i ∈ rowPart C H (n k) :=
    (rowPart C H (n k)).orderEmbOfFin_mem rfl _
  let f (p : EDFinPoint) : Point C :=
    tag (e p.val.1 ⟨p.val.2,Finset.mem_range.mp p.property⟩)
  refine ⟨f,fun X hX => ?_⟩
  obtain ⟨M,hM⟩ := hX
  obtain ⟨K,hK⟩ := exists_nat_gt (M / ε)
  refine ⟨K,fun k => ?_⟩
  let T := trace edFinDomain (f ⁻¹' X) k
  let U := rowPart C (X ∩ H) (n k)
  let g (i : ℕ) : Row C (n k) := e k ⟨i % (k+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩
  have gm (i : ℕ) (hi : i ∈ T) : g i ∈ U := by
    have hl : i < k+1 := Finset.mem_range.mp hi.1
    have heq : g i = e k ⟨i,hl⟩ := by
      simp [g,Nat.mod_eq_of_lt hl]
    have hX : tag (e k ⟨i,hl⟩) ∈ X := hi.2
    exact mem_rowPart.mpr ⟨heq.symm ▸ hX,mem_rowPart.mp (heq.symm ▸ em k ⟨i,hl⟩)⟩
  have gi : InjOn g T := by
    intro i hi j hj eq
    have h1 : i < k+1 := Finset.mem_range.mp hi.1
    have h2 : j < k+1 := Finset.mem_range.mp hj.1
    have ee := congrArg Fin.val (ei k eq)
    simpa [Nat.mod_eq_of_lt h1,Nat.mod_eq_of_lt h2] using ee
  have hc : T.ncard ≤ U.card := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard_of_injOn g gm gi U.finite_toSet
  have hmass : (U.card : ℝ≥0) * ε ≤ M :=
    (rowMass_lower (w := w) (X := X ∩ H) (fun p hp => hp.2) (n k)).trans
      ((rowMass_mono w Set.inter_subset_left (n k)).trans (hM (n k)))
  have hu : (U.card : ℝ≥0) ≤ M / ε := (le_div_iff₀ he).mpr hmass
  have huK : U.card ≤ K := by exact_mod_cast hu.trans hK.le
  exact hc.trans huK

end Formalizations.MeetingMADAdditive