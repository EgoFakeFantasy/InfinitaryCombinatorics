import InfinitaryCombinatorics.Forcing.Boolean.Minima
import InfinitaryCombinatorics.Forcing.Boolean.Continuum
import YesMetaZFC.SetTheory.Card.PowerBound

/-! Identifying the internal first uncountable ordinal and continuum.
Counting names supplies only an upper bound. The reverse bound uses the
reaping obstruction for all smaller internal ordinals. -/
noncomputable section
namespace InfinitaryCombinatorics.Forcing.Boolean
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
variable {B : Type} [CompleteBooleanAlgebra B]

open Cardinal

section
variable {M : Structure.{1}} (I : kpair_convention_l.Interpretation M)

set_predicate FirstUncountable_d / firstUncountable_m (w k) in M using I :=
  ⟪Formula.satisfies_isCardinal_iff(k) ∧ ¬ Formula.satisfies_cardinalLessOrEqual_iff(k,w) ∧
    ∀ a ∈ k, Formula.satisfies_cardinalLessOrEqual_iff(a,w)⟫

end

namespace Point
variable (U : Point B) {κ : Cardinal}

theorem smaller_countable :
    ∀ a, U.model.mem a (U.proj (ordName (ℵ₁ : Cardinal).ord)) →
      U.model.CardinalLessOrEqual U.pairs a (U.proj naturals) := by
  apply U.all_smaller (p := fun x => value (args x naturals)
    (Formula.cardinalLessOrEqual kpair_convention_l (.bound 0) (.bound 1)))
    (R := fun V a => V.model.CardinalLessOrEqual V.pairs a (V.proj naturals))
  · intro x V
    rw [← V.truth, Formula.satisfies_cardinalLessOrEqual_iff V.pairs V.extensional]
    rfl
  · intro V J g size
    exact V.family_le_ordinal g num (V.omega_name.isOrdinal (ZF.modelsKP
      (ZFC.models_zf_l V.models_zfc))) (fun W => W.num_injective)
        ((lt_aleph_one_iff.mp size).trans_eq mk_nat.symm)

theorem first_uncountable
    (s : DominatingValue InfiniteName (fun _ => True) (splits (B := B)) ℵ₁) :
    FirstUncountable_d U.pairs (U.proj naturals) (U.proj (ordName (ℵ₁ : Cardinal).ord)) := by
  have split := U.split_at s
  refine ⟨split.1,?_,U.smaller_countable⟩
  · rintro ⟨f,hf⟩
    obtain ⟨X,⟨g,hg⟩,hX⟩ := split.2.1
    exact U.below_split s num (mk_nat.trans_lt aleph0_lt_aleph_one) X
      (ZF.exists_compositionInjection (ZFC.models_zf_l U.models_zfc) U.pairs hg hf) hX

theorem real_of_subset (x : Name B) (hs : U.model.MemberSubset (U.proj x) (U.proj naturals)) :
    U.proj x = U.proj (real (bits x)) := by
  have incl (a b : Name B) (sub : U.model.MemberSubset (U.proj a) (U.proj naturals))
      (e : bits a = bits b) : U.model.MemberSubset (U.proj a) (U.proj b) := by
    have r := Reads.allOf num (p := fun m => Name.mem m a ⇨ Name.mem m b)
      (R := fun V m => V.model.mem m (V.proj a) → V.model.mem m (V.proj b))
      (fun m => (Reads.mem m a).imp (Reads.mem m b))
    have all : U.holds (⨅ n, bits a n ⇨ bits b n) := by simp [e]
    exact fun m hm => (r U).mp all m (sub m hm) hm
  exact U.extensional.eq_of_same_members _ _ fun a =>
    ⟨incl x _ hs (bits_real _).symm a, incl _ x (U.real_subset _) (bits_real _) a⟩

theorem power_le {P} (hp : U.model.IsPowerSetOf P (U.proj naturals))
    (size : #(ℕ → B) ≤ κ) :
    U.model.CardinalLessOrEqual U.pairs P (U.proj (ordName κ.ord)) := by
  have sub : U.model.MemberSubset P (U.proj (family real)) := by
    intro a ha
    obtain ⟨x,rfl⟩ := U.onto a
    rw [U.real_of_subset _ ((hp _).mp ha)]
    exact U.in_family _ _
  have zf := ZFC.models_zf_l U.models_zfc
  obtain ⟨_,i⟩ := ZF.exists_inclusionInjection zf U.pairs sub
  obtain ⟨_,j⟩ := U.family_le real size
  exact ZF.exists_compositionInjection zf U.pairs i j

theorem continuum_of_le {P} (hp : U.model.IsPowerSetOf P (U.proj naturals))
    (size : U.model.CardinalLessOrEqual U.pairs P (U.proj (ordName κ.ord)))
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ) :
    U.model.IsCardinalOf U.pairs (U.proj (ordName κ.ord)) P := by
  have h := U.reaping_at r
  have zf := ZFC.models_zf_l U.models_zfc
  refine ⟨h.1,?_⟩
  suffices e : U.model.Equinumerous U.pairs P (U.proj (ordName κ.ord)) by
    obtain ⟨_,bij⟩ := e
    exact ZF.exists_inverseBijection zf U.pairs bij
  by_contra ne
  obtain ⟨μ,hm,le⟩ := ZF.ordinal_small_bound_l U.pairs zf (U.ordinal κ.ord)
    (X := P) ⟨size,ne⟩
  exact (small_of_below_reaping U.pairs U.models_zfc U.omega_name hp (h.2.2 μ hm)).2 le

theorem continuum_at {P} (hp : U.model.IsPowerSetOf P (U.proj naturals))
    (size : #(ℕ → B) ≤ κ)
    (r : BoundingValue InfiniteName (fun _ => True) (splits (B := B)) κ) :
    U.model.IsCardinalOf U.pairs (U.proj (ordName κ.ord)) P :=
  U.continuum_of_le hp (U.power_le hp size) r

end Point
end InfinitaryCombinatorics.Forcing.Boolean
