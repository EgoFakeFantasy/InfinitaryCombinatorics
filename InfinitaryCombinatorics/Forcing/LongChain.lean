import InfinitaryCombinatorics.Forcing.LongReading
import InfinitaryCombinatorics.Forcing.Completion
import InfinitaryCombinatorics.Principles.Stationary
import InfinitaryCombinatorics.Principles.ClubGuessing

/-! The chain condition at a long direct limit. At stationarily many
stages of cofinality ω₁ we require only density of earlier conditions.
For countable supports this follows by bounding the support. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

namespace LongLimit

variable {κ : Cardinal.{0}} {B : Type} [CompleteBooleanAlgebra B]
  {P : κ.ord.ToType → Type} [∀ i, Preorder (P i)]
  {e : ∀ i, CompleteLatticeHom (Completion (P i)) B}

/-- A positive refinement of the projection is compatible with b.
So is any condition in the subalgebra compatible with that refinement. -/
private theorem compatible {S : Type} [CompleteBooleanAlgebra S]
    (f : CompleteLatticeHom S B) {b d x : B}
    (le : d ≤ f (project f b)) (mem : x ∈ range f) (hit : d ⊓ x ≠ ⊥) :
    x ⊓ b ≠ ⊥ := by
  obtain ⟨a,rfl⟩ := mem
  intro bad
  have eq := congrArg f ((project_inf_eq_bot f).mpr bad)
  rw [map_inf,map_bot,inf_comm] at eq
  exact hit (bot_unique ((inf_le_inf_right _ le).trans_eq eq))

/-- Press down the stage of a condition below the projection.
Stationarily many projections have the same reduction. Pick the
second index beyond the stage of a refinement of the first member. -/
theorem of_small_stages (reg : κ.IsRegular) (big : ℵ₁ < κ)
    (inj : ∀ i, Function.Injective (e i))
    (nested : Monotone (fun i => range (e i))) (dense : DenseStages e)
    (size : ∀ i, #(P i) < κ)
    (cont : ∀ i, Order.cof (Iio i) = ℵ₁ → ∀ a : Completion (P i), a ≠ ⊥ →
      ∃ j, j < i ∧ ∃ p : P j, e j (cone p) ≤ e i a) : LongLimit e := by
  classical
  let I := κ.ord.ToType
  have card : #I = κ := mk_ord_toType _
  have cof : Order.cof I = κ := (Ordinal.cof_toType _).trans reg.cof_ord
  have unc := (aleph0_lt_aleph_one.trans big).trans_eq cof.symm
  haveI : Infinite I := aleph0_le_mk_iff.mp (reg.aleph0_le.trans_eq card.symm)
  have small (x : I) : #(Iic x) < Order.cof I :=
    (mk_Iic_lt x (by rw [card,Ordinal.type_toType])
      (reg.aleph0_le.trans_eq card.symm)).trans_eq (card.trans cof.symm)
  refine ⟨inj,nested,dense,?_,unc⟩
  rw [cof]
  intro A pos dis
  by_contra! large
  obtain ⟨v⟩ := (show #I ≤ #A from card.le.trans large)
  choose t a nz le using fun i => dense (v i).val (pos _ (v i).property)
  let b (i : I) := e (t i) (a i)
  have proj (i : I) : project (e i) (b i) ≠ ⊥ := by
    intro z
    have l := le_map_project (e i) (b i)
    rw [z,map_bot] at l
    exact nz i (bot_unique l)
  let T := CofinalityPoints I ℵ₁
  have st : Stationary T := cofinalityPoints_stationary isRegular_aleph_one reg big
  choose! f lt wit using fun i (hi : i ∈ T) => cont i hi.2 _ (proj i)
  obtain ⟨j,hj⟩ := Stationary.press_down unc.ne' small st lt
  have red (i : I) (hi : i ∈ T ∧ f i = j) :
      ∃ p : P j, e j (cone p) ≤ e i (project (e i) (b i)) := hi.2 ▸ wit i hi.1
  obtain ⟨k,hk⟩ := PcfProject.stationary_nonempty hj
  haveI : Nonempty (P j) := ⟨(red k hk).choose⟩
  choose! g hg using red
  obtain ⟨p,hp⟩ := Stationary.stationary_fiber unc.ne' hj g ((size j).trans_eq cof.symm)
  obtain ⟨i,hi⟩ := PcfProject.stationary_nonempty hp
  obtain ⟨u,hu⟩ : ∃ u : I, max i (t i) < u := by
    by_contra! h
    exact unc.not_ge ((Order.cof_le_one_iff.mpr ⟨_,h⟩).trans one_le_aleph0)
  obtain ⟨l,hl,ul⟩ := PcfProject.stationary_isCofinal hp u
  obtain ⟨il,tl⟩ := max_lt_iff.mp (hu.trans_le ul)
  let d := e j (cone p)
  have dn : d ≠ ⊥ := fun z => cone_pos p (inj j (z.trans (map_bot _).symm))
  have di : d ≤ e i (project (e i) (b i)) := by
    unfold d
    rw [← hi.2]
    exact hg i hi.1
  have dl : d ≤ e l (project (e l) (b l)) := by
    unfold d
    rw [← hl.2]
    exact hg l hl.1
  have hit : d ⊓ b i ≠ ⊥ := compatible (e i) di
    (nested (hi.1.2 ▸ lt i hi.1.1).le (mem_range_self _)) (by rwa [inf_idem])
  have both := compatible (e l) dl (nested tl.le (mem_range_self (a i))) hit
  exact both (bot_unique ((inf_le_inf (le i) (le l)).trans_eq
    (dis (v i).property (v l).property (fun h => il.ne (v.injective (Subtype.ext h))))))

end LongLimit
end InfinitaryCombinatorics.Forcing
