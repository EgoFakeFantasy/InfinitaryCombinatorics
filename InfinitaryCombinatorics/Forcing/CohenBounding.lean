import InfinitaryCombinatorics.Forcing.CohenBounds
import InfinitaryCombinatorics.Forcing.CohenGood
import InfinitaryCombinatorics.Forcing.SlalomProperties

/-! Cohen products preserve unbounded families but add unbounded
reals, so ground dominating families cease to dominate. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen
variable {I : Type}

theorem unbounded (i : I) (f : ℕ → ℕ) :
    leStar (row i) (checkName (Algebra I) f) = ⊥ := by
  rw [leStar_ground_right (row_name i)]
  refine iSup_eq_bot.mpr (fun k => cone_dense.detect ?_)
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨n,_,kn,h⟩ := fresh_tail p i infinite_univ k
  obtain ⟨r,rp,hr⟩ := add h (f n + 1)
  have pos : cone r ⊓ row i n (f n + 1) ≠ ⊥ :=
    fun e => cone_pos r (bot_unique ((le_inf le_rfl (decides hr)).trans_eq e))
  have le : cone r ≤ belowAt (row i) n (f n) :=
    (cone_mono rp).trans (l.trans ((iInf_le _ n).trans (iInf_le _ kn)))
  exact Nat.not_succ_le_self _ (event_of_compatible (T := (· ≤ f n)) (row_name i) pos le)

theorem no_ground_dom [Nonempty I] (F : Set (ℕ → ℕ)) : ¬ PreservesDom (Algebra I) F := by
  intro h
  obtain ⟨i⟩ := ‹Nonempty I›
  exact top_ne_bot ((h _ (row_name i)).symm.trans
    (iSup_eq_bot.mpr fun f => iSup_eq_bot.mpr fun _ => unbounded i f))

theorem not_bounding (I : Type) [Nonempty I] : ¬ OmegaBounding (Algebra I) :=
  fun h => no_ground_dom univ (h.dominating fun x => ⟨x,mem_univ x,0,fun _ _ => le_rfl⟩)

theorem preserves_unbounded {F : Set (ℕ → ℕ)} (h : Relational.Unbounded EventuallyLE F)
    {v : ℕ → ℕ → Algebra I} (hv : PartitionName v) :
    ∃ x ∈ F, leStar (checkName _ x) v = ⊥ := by
  have g : GoodAt EventuallyLE ℵ₁ (rowsValue eventualTest v) :=
    rows_good (I × ℕ) eventualTest v hv
  obtain ⟨x,hx,miss⟩ := g.unbounded (aleph_one_le_iff.mpr aleph0_lt_boundingNumber) h
  exact ⟨x,hx,(leStar_ground x hv).trans miss⟩

end Cohen

end InfinitaryCombinatorics.Forcing
