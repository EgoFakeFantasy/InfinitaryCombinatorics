import InfinitaryCombinatorics.Forcing.Boolean.Names
import Mathlib.SetTheory.ZFC.Ordinal

/-! Small ground indices have pairwise incompatible names. No enumeration
of a model or internal cardinal comparison is involved. -/

noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean.Name
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B]

def check : PSet.{u} → Name B
  | ⟨I, f⟩ => mk I (fun i => check (f i)) (fun _ => ⊤)

/-- The positive direction needed for ground indices works even when B
is trivial. No external hypothesis about the model of set theory is used. -/
theorem check_sound (x y : PSet.{u}) (h : eqv (B := B) (check x) (check y) ≠ ⊥) :
    x.Equiv y := by
  induction x generalizing y with
  | mk I f ih =>
    cases y with
    | mk J g =>
      rw [check, check, eqv_mk] at h
      simp only [idx, weight, child, top_inf_eq, top_himp] at h
      constructor
      · intro i
        by_contra! absent
        apply h
        apply bot_unique
        refine inf_le_left.trans ((iInf_le _ i).trans (iSup_le fun j => ?_))
        exact (Classical.byContradiction fun hn => absent j (ih i (g j) hn) :
          eqv (B := B) (check (f i)) (check (g j)) = ⊥).le
      · intro j
        by_contra! absent
        apply h
        apply bot_unique
        refine inf_le_right.trans ((iInf_le _ j).trans (iSup_le fun i => ?_))
        exact (Classical.byContradiction fun hn => absent i (ih i (g j) hn) :
          eqv (B := B) (check (f i)) (check (g j)) = ⊥).le

/-- Code indices, without identifying this well-order with an internal
cardinal. Repetitions in an indexed family are deliberately retained. -/
def tag (i : I) : Name B :=
  check (Ordinal.typein WellOrderingRel i).toPSet

theorem tag_separated {i j : I} (h : i ≠ j) :
    eqv (B := B) (tag i) (tag j) = ⊥ := by
  by_contra pos
  apply h
  apply Ordinal.typein_injective WellOrderingRel
  simpa only [Ordinal.rank_toPSet] using PSet.rank_congr (check_sound _ _ pos)

def subset (v : I → B) : Name B := mk I tag v

@[simp] theorem mem_subset (i : I) (v : I → B) :
    mem (tag i) (subset v) = v i := by
  change (⨆ j, v j ⊓ eqv (tag i) (tag j)) = v i
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i (by simp))
  by_cases e : i = j
  · subst j
    exact inf_le_left
  · simp [tag_separated e]

end InfinitaryCombinatorics.Forcing.Boolean.Name
