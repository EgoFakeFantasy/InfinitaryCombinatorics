import Formalizations.CHBracket.Pay
import Formalizations.CHBracket.Decide
import Formalizations.CHBracket.Chain

/-!
# The collapse values and the two protected cardinals

The Sacks reading theorem prevents a countable enumeration, while
the chain condition handles the measurable and all larger cardinals.
Every smaller alphabet has a name for an enumeration of length ω₁
in which each ground element occurs unboundedly often.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {D : Λ → Type} [∀ i, Inhabited (D i)]

def fixedSlot (i : Λ) (ν : OmegaOne) (a : D i) (p : Full D) :=
  (i,ν) ∈ p.dom ∧ ∀ x, p.pay i ν x = a

def collapse (D : Λ → Type) [∀ i, Inhabited (D i)] (i : Λ) (ν : OmegaOne) (a : D i) :
    Completion (Full D) := certified (fixedSlot i ν a)

theorem collapse_name (D : Λ → Type) [∀ i, Inhabited (D i)] (i : Λ) :
    PartitionName (collapse D i) := by
  refine certified_partition (D := fixedSlot i) ?_ ?_ ?_
  · intro ν p
    by_cases h : (i,ν) ∈ p.dom
    · obtain ⟨q,l,v⟩ := p.uniform _ (p.flat i ν) default
      exact ⟨q,l,p.pay i ν default,Plan.Extends.dom l h,fun x =>
        (Plan.pay_pull l _ _ _ h).symm.trans (v x)⟩
    exact ⟨_,p.assign_le i ν default h,default,mem_insert _ _,p.changed i ν _⟩
  · exact fun ν _ p q l h => ⟨Plan.Extends.dom l h.1,fun x =>
      (Plan.pay_pull l _ _ _ h.1).symm.trans (h.2 _)⟩
  exact fun _ _ _ _ h k => (h.2 default).symm.trans (k.2 default)

theorem collapse_high (D : Λ → Type) [∀ i, Inhabited (D i)] (i : Λ) (a : D i)
    {S : Set OmegaOne} (ct : S.Countable) : (⨆ ν, ⨆ _ : ν ∉ S, collapse D i ν a) = ⊤ := by
  refine top_unique (order_on_cones fun p _ => cone_le_iSup_iff.mpr fun q _ => ?_)
  obtain ⟨ν,l,h⟩ := q.fresh i ct
  exact ⟨_,q.assign_le i ν a h,ν,le_iSup_of_le l
    (certify (D := fixedSlot i ν a) ⟨mem_insert _ _,q.changed i ν a⟩)⟩

theorem countable_cover [OrderBot Λ] [WellFoundedLT Λ] {Y : Type}
    {v : ℕ → Y → Completion (Full D)} (hv : PartitionName v) (p : Full D) :
    ∃ q ≤ p, ∃ S : Set Y, S.Countable ∧ ∀ n, cone q ≤ event (v n) (· ∈ S) := by
  obtain ⟨q,l,s,cap⟩ := reading hv Nat.succ_pos
    (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id) p
  refine ⟨q,l,⋃ n, (↑(s.val n) : Set Y),countable_iUnion fun _ => Finset.countable_toSet _,
    fun n => (cap n).trans ?_⟩
  exact iSup_le fun y => iSup_le fun h => le_iSup_of_le y
    (le_iSup_of_le (mem_iUnion.mpr ⟨n,h⟩) le_rfl)

theorem no_countable_enum [OrderBot Λ] [WellFoundedLT Λ] {Y : Type}
    {v : ℕ → Y → Completion (Full D)} (hv : PartitionName v) (big : ℵ₀ < #Y) :
    (⨅ y, ⨆ n, v n y) = ⊥ := by
  refine cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨q,qp,S,c,h⟩ := countable_cover hv p
  have all : Set.univ ⊆ S := by
    intro y _
    obtain ⟨n,nz⟩ := compatible_piece (v := fun n => v n y) (cone_pos q)
      ((cone_mono qp).trans (l.trans (iInf_le _ y)))
    exact event_of_compatible (T := (· ∈ S)) hv nz (h n)
  exact big.not_ge ((mk_univ (α := Y)).ge.trans (le_aleph0_iff_set_countable.mpr (c.mono all)))

namespace MeasureAt
variable {κ : Cardinal.{0}} (M : MeasureAt κ) [OrderBot (Stage κ)]

include M

omit [OrderBot (Stage κ)] in
theorem embed_chip {Y : Type} (size : #Y < κ) : ∃ i : Stage κ, Nonempty (Y ↪ Chip i) := by
  obtain ⟨e⟩ := size.le.trans_eq (mk_ord_toType κ).symm
  obtain ⟨i,h⟩ := (M.meet size (P := fun y i => e y < i) (fun _ => M.high _)).exists
  exact ⟨i,⟨⟨fun y => ⟨e y,(h y).le⟩,fun _ _ v => e.injective (congrArg Chip.val v)⟩⟩⟩

theorem often {Y : Type} [Nonempty Y] (size : #Y < κ) :
    ∃ v : OmegaOne → Y → B κ, PartitionName v ∧
      ∀ y, ∀ S : Set OmegaOne, S.Countable → (⨆ ν, ⨆ _ : ν ∉ S, v ν y) = ⊤ := by
  obtain ⟨i,⟨e⟩⟩ := M.embed_chip size
  let v := collapse (@Chip (Stage κ) _) i
  have ok : PartitionName v := collapse_name _ _
  let f := Function.invFun e
  refine ⟨fun ν y => event (v ν) (fun a => f a = y),⟨fun ν => ?_,?_⟩,fun y S ct => ?_⟩
  · refine top_unique ((ok.1 ν).ge.trans (iSup_le fun a => ?_))
    exact le_iSup_of_le (f a) (le_iSup_of_le a (le_iSup_of_le rfl le_rfl))
  · intro ν y z ne
    simp only [event]
    rw [iSup_inf_eq]
    refine iSup_eq_bot.mpr fun a => ?_
    rw [iSup_inf_eq]
    refine iSup_eq_bot.mpr fun ha => ?_
    rw [inf_iSup_eq]
    refine iSup_eq_bot.mpr fun b => ?_
    rw [inf_iSup_eq]
    refine iSup_eq_bot.mpr fun hb => ?_
    exact ok.2 ν _ _ (fun eq => ne (ha.symm.trans ((congrArg f eq).trans hb)))
  refine top_unique ((collapse_high _ i (e y) ct).ge.trans (iSup_mono fun ν => iSup_mono fun _ => ?_))
  exact le_iSup_of_le (e y) (le_iSup_of_le (Function.leftInverse_invFun e.injective y) le_rfl)

end MeasureAt

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
