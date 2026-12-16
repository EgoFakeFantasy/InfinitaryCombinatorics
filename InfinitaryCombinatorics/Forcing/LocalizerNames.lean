import InfinitaryCombinatorics.Forcing.Localizer
import InfinitaryCombinatorics.Forcing.PrefixNames
import InfinitaryCombinatorics.Forcing.SmallCCC
import InfinitaryCombinatorics.Forcing.FrechetLinked

/-! The generic slalom captures every ground function. Taking its
coordinatewise maximum adds a dominating real. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Localizer
variable {h : ℕ → ℕ}

abbrev Algebra (h : ℕ → ℕ) := Completion (Poset h)
noncomputable def generic (h : ℕ → ℕ) :=
  PrefixNames.generic (D := NatSlot h) (len (h := h)) digit

theorem stable : PrefixNames.EndExtends (D := NatSlot h) (len (h := h)) digit :=
  fun ⦃_p _q⦄ l => ⟨l.1,l.2.2.1⟩

theorem partition (grow : Grows h) : PartitionName (generic h) := by
  apply PrefixNames.partition _ _ stable
  intro p n
  obtain ⟨q,l,lenq,_⟩ := dense grow p n (fun _ => 0)
  exact ⟨q,l,lenq⟩

theorem enforces {p : Poset h} {f : ℕ → ℕ} (hf : f ∈ req p) {n : ℕ}
    (hn : len p ≤ n) (b : NatSlot h n) (miss : f n ∉ b.val) :
    cone p ≤ (generic h n b)ᶜ := by
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra nz
  obtain ⟨q,qp,l,rfl⟩ := PrefixNames.read _ _ stable (a := b) nz
  exact miss (qp.2.2.2 n hn l f hf)

theorem captures (grow : Grows h) (f : ℕ → ℕ) :
    tailValue (caught h) (checkName _ f) (generic h) = ⊤ := by
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_iSup_iff.mpr fun q _ => ?_
  obtain ⟨r,rq,_,hr⟩ := dense grow q 0 f
  refine ⟨r,rq,len r,le_iInf fun n => le_iInf fun hn => le_iInf fun a =>
    le_iInf fun b => le_iInf fun bad => ?_⟩
  by_cases e : f n = a
  · subst a
    exact (enforces hr hn b bad).trans (compl_le_compl inf_le_right)
  simp [checkName,e]

def highest (h : ℕ → ℕ) (n : ℕ) (t : NatSlot h n) := t.val.sup id
noncomputable def real (h : ℕ → ℕ) := mapName (highest h) (generic h)

theorem leStar_of_caught {B : Type} [CompleteBooleanAlgebra B]
    {v : ∀ n, NatSlot h n → B} (hv : PartitionName v) {x : ℕ → ℕ → B}
    (hit : tailValue (caught h) x v = ⊤) :
    leStar x (mapName (E := fun _ => ℕ) (highest h) v) = ⊤ := by
  refine top_unique (hit.ge.trans ?_)
  refine iSup_mono fun k => iInf_mono fun n => iInf_mono fun hn =>
    le_iInf fun a => le_iInf fun b => le_iInf fun bad => ?_
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff.mpr
  by_contra nz
  obtain ⟨s,pos⟩ := hv.possible nz n
  have e := event_of_compatible (T := fun t => highest h n t = b) hv pos
    (inf_le_right.trans inf_le_right)
  have miss : ¬ caught h n a s := fun ha => bad
    ((Finset.le_sup (f := id) ha).trans_eq e)
  exact pos (bot_unique ((le_inf (le_inf (inf_le_left.trans (inf_le_right.trans inf_le_left))
    inf_le_right) (inf_le_left.trans (inf_le_left.trans ((iInf_le _ a).trans
      ((iInf_le _ s).trans (iInf_le _ miss)))))).trans inf_compl_eq_bot.le))

theorem dominates (grow : Grows h) (f : ℕ → ℕ) :
    PartitionName (real h) ∧ leStar (checkName _ f) (real h) = ⊤ := by
  exact ⟨(partition grow).map _,leStar_of_caught (partition grow) (captures grow f)⟩

theorem not_sigmaFrechet (grow : Grows h) : ¬ SigmaFrechetLinked (Poset h) := by
  intro link
  obtain ⟨_,F,hu,_⟩ := unboundedCardinals_nonempty
  have unb : Relational.Unbounded EventuallyLE F := hu
  obtain ⟨x,_,miss⟩ := link.unbounded unb (dominates grow id).1
  exact top_ne_bot ((dominates grow x).2.symm.trans miss)

theorem not_bounding (grow : Grows h) : ¬ OmegaBounding (Algebra h) := by
  intro bound
  obtain ⟨_,F,hu,_⟩ := unboundedCardinals_nonempty
  have unb : Relational.Unbounded EventuallyLE F := hu
  have zero := bound.unbounded unb (dominates grow id).1
  have full : (⨅ x ∈ F, leStar (checkName _ x) (real h)) = ⊤ :=
    top_unique (le_iInf fun x => le_iInf fun _ => (dominates grow x).2.ge)
  exact top_ne_bot (full.symm.trans zero)

theorem size (h : ℕ → ℕ) : #(Poset h) ≤ 𝔠 := by
  have pref : #(Prefix h) ≤ ℵ₀ := mk_le_aleph0_iff.mpr inferInstance
  have bound : #(Poset h) ≤ #(Prefix h × Finset (ℕ → ℕ)) := mk_subtype_le _
  rw [mk_prod,lift_id,lift_id,mk_finset_of_infinite,mk_arrow,lift_id,mk_nat,
    aleph0_power_aleph0] at bound
  exact bound.trans ((mul_le_mul_left pref 𝔠).trans_eq aleph0_mul_continuum)

theorem ch_values (grow : Grows h) (ch : (𝔠 : Cardinal.{0}) = ℵ₁) :
    BoundingValue PartitionName PartitionName (leStar (B := Algebra h)) ℵ₁ ∧
    DominatingValue PartitionName PartitionName (leStar (B := Algebra h)) ℵ₁ :=
  (sigmaLinked grow).knaster.ccc.ch_values (size h) ch

end Localizer

end InfinitaryCombinatorics.Forcing
