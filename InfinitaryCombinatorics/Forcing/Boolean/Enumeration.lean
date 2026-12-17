import InfinitaryCombinatorics.Forcing.Boolean.Graphs
import InfinitaryCombinatorics.Forcing.Boolean.Ordinals
import YesMetaZFC.SetTheory.Card.Cofinality.Comparison

/-! An external enumeration induces an internal surjection. Choosing the
least preimage inside the quotient gives an internal cardinal bound even
when distinct names in the range coincide on some Boolean region. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal
variable {I J : Type}

theorem entry_family (a g : I → Name B) (x y : Name B) :
    entry x y (family fun i => ordered (a i) (g i)) =
      ⨆ i, code (ordered (a i) (g i)) x y := by
  have h := Reads.someOf (fun i => ordered (a i) (g i))
    (p := fun p => code p x y)
    (R := fun U p => U.pairs.Codes p (U.proj x) (U.proj y)) (fun p => code_reads p x y)
  have e (U : Point B) := (entry_reads x y (family fun i => ordered (a i) (g i)) U).trans
    ((exists_congr fun _ => and_comm).trans (h U).symm)
  exact le_antisymm (le_of_points fun U => (e U).mp) (le_of_points fun U => (e U).mpr)

namespace Point
variable (U : Point B)

theorem graph_onto (a : I → Name B) (g : J → Name B) (l : I → J)
    (inj : ∀ V : Point B, Function.Injective (fun i => V.proj (a i)))
    (onto : Function.Surjective l) :
    U.model.IsSetFunctionFromTo U.pairs (U.proj (family fun i => ordered (a i) (g (l i))))
       (U.proj (family a)) (U.proj (family g)) ∧
      U.model.IsSetSurjectiveOnto U.pairs (U.proj (family fun i => ordered (a i) (g (l i))))
        (U.proj (family a)) (U.proj (family g)) := by
  let f (i : I) := ordered (a i) (g (l i))
  let G := family f
  have pair (V : Point B) (i : I) :
      V.model.PairMember V.pairs (V.proj (a i)) (V.proj (g (l i))) (V.proj G) :=
    ⟨_,V.ordered_code _ _,V.in_family f i⟩
  have rel : U.model.IsSetRelation U.pairs (U.proj G) := by
    let p (z : Name B) := ⨆ x : Name B, ⨆ y : Name B, code z x y
    have r := Reads.allOf f (p := p) (R := fun V z => ∃ x y, V.pairs.Codes z x y) fun z =>
      Reads.ex (p := fun x => ⨆ y, code z x y)
        (R := fun V x => ∃ y, V.pairs.Codes (V.proj z) x y) fun x =>
          Reads.ex (p := fun y => code z x y)
            (R := fun V y => V.pairs.Codes (V.proj z) (V.proj x) y) fun y => code_reads z x y
    refine (r U).mp (U.mono U.top (le_iInf fun i => le_of_points fun V _ => ?_))
    exact V.mono ((code_reads _ _ _ V).mpr (V.ordered_code (a i) (g (l i))))
      (le_iSup_of_le (a i) (le_iSup_of_le (g (l i)) le_rfl))
  have total : ∀ x, U.model.mem x (U.proj (family a)) →
      ∃ y, U.model.mem y (U.proj (family g)) ∧ U.model.PairMember U.pairs x y (U.proj G) := by
    have r := Reads.allOf a (p := fun x => ⨆ j, entry x (g j) G)
      (R := fun V x => ∃ y, V.model.mem y (V.proj (family g)) ∧
        V.model.PairMember V.pairs x y (V.proj G)) fun x =>
      Reads.someOf g (p := fun y => entry x y G)
        (R := fun V y => V.model.PairMember V.pairs (V.proj x) y (V.proj G))
        fun y => entry_reads x y G
    exact (r U).mp (U.mono U.top (le_iInf fun i => le_iSup_of_le (l i)
      (le_of_points fun V _ => (entry_reads _ _ _ V).mpr (pair V i))))
  refine ⟨⟨⟨rel,?_⟩,?_,total⟩,?_⟩
  · intro x y z
    obtain ⟨u,rfl⟩ := U.onto x
    obtain ⟨v,rfl⟩ := U.onto y
    obtain ⟨w,rfl⟩ := U.onto z
    intro hv hw
    apply (U.eq _ _).mpr
    apply U.mono ((U.inf _ _).mpr ⟨(entry_reads u v G U).mpr hv,(entry_reads u w G U).mpr hw⟩)
    unfold G f
    rw [entry_family, entry_family, iSup_inf_eq]
    refine iSup_le fun i => ?_
    rw [inf_iSup_eq]
    refine iSup_le fun j => le_of_points fun V h => ?_
    rw [V.inf] at h
    obtain ⟨e,b⟩ := V.pairs.injective (V.ordered_code _ _) ((code_reads _ _ _ V).mp h.1)
    obtain ⟨d,c⟩ := V.pairs.injective (V.ordered_code _ _) ((code_reads _ _ _ V).mp h.2)
    have same := inj V (e.trans d.symm)
    subst j
    exact (V.eq _ _).mp (b.symm.trans c)
  · intro x
    refine ⟨fun hx => by obtain ⟨y,_,h⟩ := total x hx; exact ⟨y,h⟩,?_⟩
    rintro ⟨y,h⟩
    obtain ⟨u,rfl⟩ := U.onto x
    obtain ⟨v,rfl⟩ := U.onto y
    apply (U.mem _ _).mpr
    apply U.mono ((entry_reads u v G U).mpr h)
    unfold G f
    rw [entry_family]
    refine iSup_le fun i => le_of_points fun V hv => ?_
    have e := (V.pairs.injective (V.ordered_code _ _) ((code_reads _ _ _ V).mp hv)).1
    rw [← V.mem, ← e]
    exact V.in_family _ _
  · have r := Reads.allOf g (p := fun y => ⨆ i, entry (a i) y G)
      (R := fun V y => ∃ x, V.model.mem x (V.proj (family a)) ∧
        V.model.PairMember V.pairs x y (V.proj G)) fun y =>
      Reads.someOf a (p := fun x => entry x y G)
        (R := fun V x => V.model.PairMember V.pairs x (V.proj y) (V.proj G))
        fun x => entry_reads x y G
    apply (r U).mp
    refine U.mono U.top (le_iInf fun j => ?_)
    obtain ⟨i,rfl⟩ := onto j
    exact le_iSup_of_le i (le_of_points fun V _ => (entry_reads _ _ _ V).mpr (pair V i))

theorem onto_family (a : I → Name B) (g : J → Name B) (l : I → J)
    (inj : ∀ V : Point B, Function.Injective (fun i => V.proj (a i)))
    (onto : Function.Surjective l) :
    ∃ F, U.model.IsSetFunctionFromTo U.pairs F (U.proj (family a)) (U.proj (family g)) ∧
      U.model.IsSetSurjectiveOnto U.pairs F (U.proj (family a)) (U.proj (family g)) := by
  exact ⟨_,U.graph_onto a g l inj onto⟩

theorem bijective_family (a g : I → Name B)
    (inj : ∀ V : Point B, Function.Injective (fun i => V.proj (a i)))
    (sep : ∀ V : Point B, Function.Injective (fun i => V.proj (g i))) :
    U.model.Equinumerous U.pairs (U.proj (family a)) (U.proj (family g)) := by
  obtain ⟨fn,sur⟩ := U.graph_onto a g id inj Function.surjective_id
  let G := family fun i => ordered (a i) (g i)
  refine ⟨U.proj G,⟨fn,?_⟩,sur⟩
  intro x y z
  obtain ⟨u,rfl⟩ := U.onto x
  obtain ⟨v,rfl⟩ := U.onto y
  obtain ⟨w,rfl⟩ := U.onto z
  intro hu hv
  apply (U.eq _ _).mpr
  apply U.mono ((U.inf _ _).mpr ⟨(entry_reads u w G U).mpr hu,(entry_reads v w G U).mpr hv⟩)
  unfold G
  rw [entry_family, entry_family, iSup_inf_eq]
  refine iSup_le fun i => ?_
  rw [inf_iSup_eq]
  refine iSup_le fun j => le_of_points fun V h => ?_
  rw [V.inf] at h
  obtain ⟨e,b⟩ := V.pairs.injective (V.ordered_code _ _) ((code_reads _ _ _ V).mp h.1)
  obtain ⟨d,c⟩ := V.pairs.injective (V.ordered_code _ _) ((code_reads _ _ _ V).mp h.2)
  have same := sep V (b.trans c.symm)
  subst j
  exact (V.eq _ _).mp (e.symm.trans d)

theorem family_le_ordinal (g : J → Name B) (a : I → Name B)
    (ordinal : U.model.IsOrdinal (U.proj (family a)))
    (inj : ∀ V : Point B, Function.Injective (fun i => V.proj (a i))) (size : #J ≤ #I) :
    U.model.CardinalLessOrEqual U.pairs (U.proj (family g)) (U.proj (family a)) := by
  have zf := ZFC.models_zf_l U.models_zfc
  cases isEmpty_or_nonempty J with
  | inl empty =>
    apply ZF.exists_inclusionInjection zf U.pairs
    intro z hz
    obtain ⟨x,rfl⟩ := U.onto z
    rw [U.mem, mem_family, iSup_of_empty] at hz
    exact (U.bot hz).elim
  | inr ne =>
    obtain ⟨e⟩ := (Cardinal.le_def _ _).mp size
    obtain ⟨F,hF,onto⟩ := U.onto_family a g (Function.invFun e) inj
      (Function.leftInverse_invFun e.injective).surjective
    obtain ⟨G,hG,_⟩ := ZF.exists_rightInverseInjection_of_surjection_from_ordinal zf
      U.pairs ordinal hF onto
    exact ⟨G,hG⟩

theorem family_le (g : J → Name B) {κ : Cardinal} (size : #J ≤ κ) :
    U.model.CardinalLessOrEqual U.pairs (U.proj (family g)) (U.proj (ordName κ.ord)) := by
  rw [ord_family]
  exact U.family_le_ordinal g (predecessors κ.ord) (by rw [← ord_family]; exact U.ordinal _)
    (fun V i j h => Ordinal.ToType.mk.symm.injective (Subtype.ext (V.ord_injective h)))
    (size.trans_eq (mk_ord_toType κ).symm)

end Point
end InfinitaryCombinatorics.Forcing.Boolean
