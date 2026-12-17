import InfinitaryCombinatorics.Forcing.Boolean.Cardinals
import InfinitaryCombinatorics.Forcing.Preservation

/-! Reading a no-collapse estimate in the quotient. A list of preimages
of an internal injection gives a partition name after assigning a default
index wherever the preimage is outside the distinguished family. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal
namespace Point
variable (U : Point B)

theorem no_injection {I J : Type} [Nonempty I] (a : I → Name B) (g : J → Name B)
    (inj : ∀ V : Point B, Function.Injective (fun i => V.proj (a i)))
    (no : ∀ v : J → I → B, PartitionName v → (⨅ i, ⨆ j, v j i) = ⊥)
    {X} (all : ∀ z, U.model.mem z (U.proj (family a)) → U.model.mem z X) :
    ¬ U.model.CardinalLessOrEqual U.pairs X (U.proj (family g)) := by
  classical
  intro h
  obtain ⟨t,ht⟩ := U.small_cover _ g h
  let i₀ : I := Classical.choice inferInstance
  let p (j : J) (i : I) := Name.eqv (a i) (t j)
  let v (j : J) (i : I) := p j i ⊔ if i = i₀ then (⨆ k, p j k)ᶜ else ⊥
  have hv : PartitionName v := by
    constructor
    · intro j
      apply top_unique
      rw [← sup_compl_eq_top (x := ⨆ k, p j k)]
      exact sup_le (iSup_mono fun _ => le_sup_left)
        (le_iSup_of_le i₀ (by simp [v]))
    · intro j i k ne
      apply bot_unique
      refine le_of_points fun V H => ?_
      have aux (l) (hl : V.holds (v j l)) :
          V.proj (a l) = V.proj (t j) ∨ (l = i₀ ∧ ¬ V.holds (⨆ k, p j k)) := by
        rcases (V.sup _ _).mp hl with h|h
        · exact Or.inl ((V.eq _ _).mpr h)
        · split at h
          · exact Or.inr ⟨by assumption,(V.compl _).mp h⟩
          · exact (V.bot h).elim
      rw [V.inf] at H
      rcases aux i H.1 with hi|⟨hi,ni⟩ <;> rcases aux k H.2 with hk|⟨hk,nk⟩
      · exact (ne (inj V (hi.trans hk.symm))).elim
      · exact (nk (V.mono ((V.eq _ _).mp hi) (le_iSup (p j) i))).elim
      · exact (ni (V.mono ((V.eq _ _).mp hk) (le_iSup (p j) k))).elim
      · exact (ne (hi.trans hk.symm)).elim
  have hit := (Reads.allOf a (p := fun x => Name.mem x (family t))
    (R := fun V x => V.model.mem x (V.proj (family t))) (fun x => Reads.mem x _) U).mpr
      (fun z hz => ht z (all z hz))
  apply U.bot
  rw [← no v hv]
  refine U.mono hit (iInf_mono fun i => ?_)
  rw [mem_family]
  exact iSup_mono fun j => le_sup_left

theorem first_of_no_enum (no : ∀ (I : Type), ℵ₀ < #I → ∀ v : ℕ → I → B,
    PartitionName v → (⨅ i, ⨆ j, v j i) = ⊥) :
    FirstUncountable_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord)) := by
  let o := (ℵ₁ : Cardinal.{0}).ord
  have big : ℵ₀ < #o.ToType := aleph0_lt_aleph_one.trans_eq (mk_ord_toType _).symm
  have : Infinite o.ToType := aleph0_le_mk_iff.mp big.le
  have ne : ¬ U.model.CardinalLessOrEqual U.pairs (U.proj (ordName o)) (U.proj naturals) := by
    rw [ord_family]
    exact U.no_injection (predecessors o) num
      (fun V i j h => Ordinal.ToType.mk.symm.injective (Subtype.ext (V.ord_injective h)))
      (no _ big) (fun _ h => h)
  refine ⟨⟨U.ordinal _,?_⟩,ne,U.smaller_countable⟩
  rintro μ hm ⟨f,hf⟩
  have zf := ZFC.models_zf_l U.models_zfc
  obtain ⟨_,inv⟩ := ZF.exists_inverseBijection zf U.pairs hf
  obtain ⟨_,count⟩ := U.smaller_countable μ hm
  exact ne (ZF.exists_compositionInjection zf U.pairs inv.1 count)

theorem first_of_ccc (cc : ChainCondition ℵ₁ B) :
    FirstUncountable_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord)) :=
  U.first_of_no_enum fun _ big _ hv =>
    cc.noCollapse isRegular_aleph_one (aleph_one_le_iff.mpr big) (mk_nat.trans_lt big) hv

end Point
end InfinitaryCombinatorics.Forcing.Boolean
