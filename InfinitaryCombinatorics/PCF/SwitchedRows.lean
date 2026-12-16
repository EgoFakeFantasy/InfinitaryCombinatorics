import InfinitaryCombinatorics.PCF.WallTransfer
import InfinitaryCombinatorics.PCF.AddressLawGuard

/-!
# Height sums with independently chosen original row laws
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ ν ρ σ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {i t : Point δ} {C S : Set (Point δ)} {K U : Ideal (Point δ)}
  {G : Cardinal.{u} → Set (Point δ × ℕ)} {a d : ℕ}
  {e : ℕ → Point δ} {c : ℕ → Cardinal.{u}} {L : Ideal (ULift.{u} ℕ)}
  {V : ULift.{u} ℕ → Ideal (Point δ)}

def switchedRows (a : ℕ) (V : ULift.{u} ℕ → Ideal (Point δ)) (n : ULift.{u} ℕ) :=
  heightSlice (V n) ⟨a+n.down⟩

theorem switchedRows.ultra (hv : ∀ n, (V n).IsUltrafilterDual) (a : ℕ) (n) :
    (switchedRows a V n).IsUltrafilterDual := (hv n).pushforward _

theorem FreeHeights.switched (hl : FreeHeights L) (he : ∀ n, K.Le (V n)) (a : ℕ) :
    (rowRectangle K).Le (L.fubini (switchedRows a V)) := by
  rintro T ⟨b,hb⟩
  apply L.eventually_mono (hl.tail b)
  intro n hn
  exact (V n).subset_small
    (he n _ hb : (V n).Eventually fun j => ∀ m > b, ¬ T (j,m))
    fun _ hx hh => hh _ (by omega : b < a+n.down+1) hx

/-- Quantifiers matter: each height may choose its own adversarial
extension. This step would be false if one fixed inner law were used. -/
theorem switchedRows.descend {Y A : Type u} {D : Ideal Y} {J : Ideal A}
    (hj : J.IsProper) (P : Y → A → Prop)
    (hall : ∀ W : Y → Ideal A, (∀ y, (W y).IsUltrafilterDual) →
      (∀ y, J.Le (W y)) → D.Eventually fun y => (W y).Eventually (P y)) :
    D.Eventually fun y => J.Eventually (P y) := by
  classical
  have hh (y : Y) : ∃ W : Ideal A, W.IsUltrafilterDual ∧ J.Le W ∧
      (W.Eventually (P y) → J.Eventually (P y)) := by
    by_cases he : J.Eventually (P y)
    · obtain ⟨W,hw,hl⟩ := exists_ultrafilterDual_ideal_extending _ hj
      exact ⟨W,hw,hl,fun _ => he⟩
    obtain ⟨W,hw,hl,hm⟩ := (SetIdeal.positive_iff_ultra J {j | ¬ P y j}).mp he
    exact ⟨W,hw,hl,fun ht => (hw.1.not_eventually_false
      (W.eventually_mono (W.eventually_and hm ht) fun _ h => h.1 h.2)).elim⟩
  choose W hw hl hh' using hh
  exact D.eventually_mono (hall W hw hl) hh'

theorem FirstGapLadder.switched_read (p : FirstGapLadder k μ S i t a e c)
    (h : CutRowData k μ G C) (hl : FreeHeights L)
    (ht : HasTrueCofinality (frame (fun n : ULift.{u} ℕ => c (n.down+1)) L) (length ν))
    (hv : ∀ n, (V n).IsUltrafilterDual)
    (he : ∀ n, ((Ideal.finiteSet ℕ).pushforward e).Le (V n)) :
    HasTrueCofinality (frame (rowArray k) (L.fubini (switchedRows a V))) (length ν) := by
  have ha (z : Point δ × ℕ) : #(ULift.{u} ℕ) < rowArray k z := by
    rw [mk_uLift,mk_nat,lift_aleph0]
    exact (h.aleph z.1).trans_lt (base_lt_horizontalRow k z.2 z.1)
  refine fubini_tcf (rowArray_regular h.aleph) ha _ (switchedRows.ultra hv a) ?_ hl.ultra ht
  intro n
  exact (raw_height_iff h.aleph h.size (hv n) (fun _ => a+n.down) _).mpr
    (p.stable _ (hv n) (he n) (n.down+1))

end InfinitaryCombinatorics.PCF
