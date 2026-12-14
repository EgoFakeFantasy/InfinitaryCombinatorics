import InfinitaryCombinatorics.Forcing.SacksReading
import InfinitaryCombinatorics.Forcing.Counting
import InfinitaryCombinatorics.Forcing.OrderProjection
import InfinitaryCombinatorics.Forcing.BaireNames
import InfinitaryCombinatorics.Invariants.Category

/-! A dense list of codes for names, as opposed to an upper bound
on the number of all names in the non-ccc completion. Each digit has
a finite list of perfect conditions and the values they decide. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Sacks

theorem size : #Poset ≤ 𝔠 := by
  let tree (p : Poset) := {l : List Bool | ∃ x ∈ p.val, PiNat.res x l.length = l}
  have sub (p q : Poset) (e : tree p = tree q) : p.val ⊆ q.val := by
    intro x hx
    by_contra out
    obtain ⟨n,avoid⟩ := Cichon.cylinder_inside q.property.1.closed.isOpen_compl out
    have mem : PiNat.res x n ∈ tree p := ⟨x,hx,by rw [PiNat.res_length]⟩
    rw [e] at mem
    obtain ⟨y,hy,h⟩ := mem
    rw [PiNat.res_length] at h
    rw [PiNat.cylinder_eq_res] at avoid
    exact avoid h hy
  have inj : Function.Injective tree :=
    fun p q h => Subtype.ext (Subset.antisymm (sub p q h) (sub q p h.symm))
  refine (mk_le_of_injective inj).trans ?_
  rw [mk_set,← two_power_aleph0]
  exact power_le_power_left (by norm_num) (mk_le_aleph0_iff.mpr inferInstance)

abbrev Code := ℕ → Finset (Poset × ℕ)

def Records (t : Code) (x : ℕ → ℕ → Algebra) : Prop :=
  ∀ n, ∀ e ∈ t n, cone e.1 ≤ x n e.2

theorem codes (x : ℕ → ℕ → Algebra) (hx : PartitionName x) (p : Poset) :
    ∃ q ≤ p, ∃ t, Records t x ∧ ∀ n, cone q ≤ ⨆ e ∈ t n, cone e.1 := by
  classical
  choose g l dec using fun n => hx.decide_initial (n+1)
  obtain ⟨q,qp,level⟩ := fusion p g l
  choose v cover using level
  choose a hit using fun n s => dec n (v n s) n (Nat.lt_succ_self _)
  let e (n) (s : List.Vector Bool n) := (g n (v n s),a n s)
  refine ⟨q,qp,fun n => Finset.univ.image (e n),?_,fun n => (cover n).trans ?_⟩
  · intro n z hz
    obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hz
    exact hit n s
  exact iSup_le fun s => le_iSup_of_le (e n s)
    (le_iSup_of_le (Finset.mem_image_of_mem _ (Finset.mem_univ s)) le_rfl)

theorem code_size : #Code ≤ 𝔠 := by
  refine count_sequences ?_ continuum_power_aleph0
  rw [mk_finset_of_infinite,mk_prod,lift_id,lift_id,mk_nat]
  exact (mul_le_mul' size aleph0_le_continuum).trans_eq (mul_eq_self aleph0_le_continuum)

private theorem agree {x y : ℕ → ℕ → Algebra} (hx : PartitionName x) (hy : PartitionName y)
    (n a : ℕ) {p : Poset} (l : cone p ≤ x n a) (r : cone p ≤ y n a) :
    cone p ≤ relationValue (· = ·) (x n) (y n) := by
  refine le_iInf fun b => le_iInf fun c => le_iInf fun ne =>
    le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr ?_)
  by_cases eq : a = b
  · subst b
    exact bot_unique ((inf_le_inf r inf_le_right).trans (hy.2 n a c ne).le)
  exact bot_unique ((inf_le_inf l inf_le_left).trans (hx.2 n a b eq).le)

theorem name_cover :
    ∃ F : Set (ℕ → ℕ → Algebra), #F ≤ 𝔠 ∧ (∀ y ∈ F, PartitionName y) ∧
      ∀ x, PartitionName x → (⨆ y ∈ F, ⨅ n, relationValue (· = ·) (x n) (y n)) = ⊤ := by
  let T := {t : Code | ∃ y, PartitionName y ∧ Records t y}
  choose y valid table using fun t : T => t.property
  refine ⟨range y,mk_range_le.trans ((mk_set_le _).trans code_size),
    forall_mem_range.mpr valid,fun x hx => ?_⟩
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_of_dense fun r _ => ?_
  obtain ⟨q,qr,t,tx,sub⟩ := codes x hx r
  let i : T := ⟨t,x,hx,tx⟩
  refine ⟨q,qr,le_iSup_of_le (y i) (le_iSup_of_le (mem_range_self i)
    (le_iInf fun n => (sub n).trans (iSup_le fun z => iSup_le fun hz => ?_)))⟩
  exact agree hx (valid i) n z.2 (tx n z hz) (table i n z hz)

end Sacks


end InfinitaryCombinatorics.Forcing
