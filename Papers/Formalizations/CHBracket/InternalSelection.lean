import Formalizations.CHBracket.DefMinimum

/-!
# Selection on the full index ordinal

Representatives are exactly the functions into the source whose
graphs are in the source. If a formula has no witness at an index,
a witness for the totalized formula suffices there.
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical

open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project

variable {κ : Cardinal.{0}}

namespace InternalPower
variable {W : World} {n m : ℕ}

structure Rep (W : World) (κ : Cardinal.{0}) where
  f : Stage κ → Val W
  graph : graphOn (fun i => (f i).val) ∈ W.U

open DefRel

theorem DefRel.choose {P : Vars W 2 → Prop} (h : DefRel W P) (k : K κ ∈ W.U)
    (v : W.hasWellOrders) :
    ∃ a : Rep W κ, ∀ i, (∃ y, P ![y,input k i]) → P ![a.f i,input k i] := by
  let Q := fun ρ : Vars W 2 => P ρ ∨ ¬ ∃ y, P ![y,ρ 1]
  have q : DefRel W Q := by
    refine (h.either (h.existsE.neg.pull ![1])).congr fun ρ => ?_
    refine or_congr Iff.rfl (not_congr (exists_congr fun y => ?_))
    apply iff_of_eq
    apply congrArg P
    funext j
    fin_cases j <;> rfl
  have total (i) : ∃ y, Q ![y,input k i] := by
    by_cases t : ∃ y, P ![y,input k i]
    · exact ⟨t.choose,.inl t.choose_spec⟩
    exact ⟨W.inhabited.some,.inr t⟩
  obtain ⟨B,b,m⟩ := q.collect k total
  obtain ⟨α,r,e,l⟩ := v _ b
  let A : Val W := ⟨_,r⟩
  let G : Val W := ⟨Matching.table e,l⟩
  choose f t u using fun i => least_exists (P := Q) (A := A) (G := G)
    (ZFSet.isOrdinal_toZFSet α) e rfl _ (m i)
  exact ⟨⟨f,(q.least_def A G).graph k f u⟩,fun i a =>
    (t i).resolve_right fun g => g a⟩

namespace Rep

def fixed (k : K κ ∈ W.U) (a : Val W) : Rep W κ where
  f _ := a
  graph := (constEq (n := 2) 0 a).graph k (fun _ => a) fun _ _ => eq_comm

def diagonal (k : K κ ∈ W.U) : Rep W κ where
  f := input k
  graph := (DefRel.eq (n := 2) 0 1).graph k (input k) fun _ _ => eq_comm

/-- Give each representative a total interpretation off of κ. -/
def atIndex (r : Rep W κ) (x : Val W) : Val W :=
  if p : ∃ i : Stage κ, idx i = x.val then r.f p.choose else W.inhabited.some

theorem at_input (r : Rep W κ) (k : K κ ∈ W.U) (i : Stage κ) :
    r.atIndex (input k i) = r.f i := by
  have p : ∃ j : Stage κ, idx j = (input k i).val := ⟨i,rfl⟩
  rw [atIndex,dite_eq_left p]
  exact congrArg r.f (idx_inj p.choose_spec)

theorem definable (r : Rep W κ) (k : K κ ∈ W.U) :
    DefFun W (fun ρ : Vars W 1 => r.atIndex (ρ 0)) := by
  let G : Val W := ⟨_,r.graph⟩
  have a := belongs (n := 2) 1 (⟨_,k⟩ : Val W)
  refine ((a.both (edge 1 0 G)).either
    (a.neg.both (constEq 0 W.inhabited.some))).congr fun ρ => ?_
  change ((ρ 1).val ∈ K κ ∧ (ρ 1).val.pair (ρ 0).val ∈ G.val ∨
    (ρ 1).val ∉ K κ ∧ ρ 0 = W.inhabited.some) ↔ ρ 0 = r.atIndex (ρ 1)
  by_cases m : (ρ 1).val ∈ K κ
  · obtain ⟨i,t⟩ := entries.mp m
    have eq : ρ 1 = input k i := Subtype.ext t.symm
    rw [and_iff_right m,or_iff_left (fun u => u.1 m),eq,r.at_input]
    exact graphOn_iff.trans (Subtype.val_inj.trans eq_comm)
  rw [or_iff_right (fun u => m u.1),and_iff_right m,atIndex,dite_eq_right (mt entries.mpr m)]

end Rep

end InternalPower

end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
