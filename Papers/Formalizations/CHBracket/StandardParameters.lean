import Formalizations.CHBracket.StandardStages

/-!
# Exact interpretation of hereditary size in the set universe
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Standard
open CountableModels Reflection

variable {κ : Cardinal.{0}}

theorem entry {x y f : Z} : Rd_entry_d (M := sets) x y f ↔ ZFSet.pair x y ∈ f :=
  link.symm.trans (link_iff _ _ _)

theorem compare (x y : Z) : sets.CardinalLessOrEqual pairs x y ↔ x.card ≤ y.card := by
  have size : #(↥x) ≤ #(↥y) ↔ x.card ≤ y.card := by
    rw [ZFSet.cardinalMk_coe_sort,ZFSet.cardinalMk_coe_sort,lift_le]
  rw [← size]
  constructor
  · rintro ⟨R,f,g⟩
    have k (i : ↥x) : ∃ j : ↥y, Rd_entry_d (M := sets) i.val j.val R := by
      obtain ⟨z,t,e⟩ := f.2.2 _ i.property
      exact ⟨⟨_,t⟩,e⟩
    choose r e using k
    exact ⟨⟨r,fun i j a => Subtype.ext (g _ _ _ (e i) (a.symm ▸ e j))⟩⟩
  rintro ⟨f⟩
  let R := ZFSet.range fun i : ↥x => ZFSet.pair i.val (f i).val
  have atR (a b : Z) : Rd_entry_d (M := sets) a b R ↔ ∃ i : ↥x, i.val = a ∧ (f i).val = b := by
    rw [entry,ZFSet.mem_range]
    exact exists_congr fun _ => ZFSet.pair_inj
  refine ⟨R,fn0_function_l (ZF.modelsKP zf) ⟨?_,?_,?_⟩,?_⟩
  · intro p h
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp h
    exact ⟨_,i.property,_,(f i).property,(kpair_iff _ _ _).mpr rfl⟩
  · intro a m
    exact ⟨_,(f ⟨a,m⟩).property,(atR _ _).mpr ⟨⟨a,m⟩,rfl,rfl⟩⟩
  · intro a _ b _ c _ r s
    obtain ⟨i,rfl,rfl⟩ := (atR _ _).mp r
    obtain ⟨j,h,rfl⟩ := (atR _ _).mp s
    rw [show j = i from Subtype.ext h]
  intro a b c r s
  obtain ⟨i,rfl,rfl⟩ := (atR _ _).mp r
  obtain ⟨j,rfl,h⟩ := (atR _ _).mp s
  exact congrArg Subtype.val (f.injective (Subtype.ext h.symm))

theorem light_iff (x : Z) : Light_d pairs (K κ) x ↔ Light κ x := by
  have a : (K κ).card = κ := (Ordinal.card_toZFSet _).trans (card_ord _)
  constructor
  · rintro ⟨T,t,m,c⟩
    exact ⟨T.toSet,fits_iff.mpr (((compare _ _).mp c).trans_eq a),m,
      fun y u z v => t y u z v⟩
  rintro ⟨A,s,m,t⟩
  let := s.small
  let T := ZFSet.range fun i : A => i.val
  have b (y : Z) : y ∈ T ↔ y ∈ A := by
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨i,e⟩ => e ▸ i.property,fun u => ⟨⟨y,u⟩,rfl⟩⟩
  refine ⟨T,fun y u z v => (b z).mpr (t y ((b y).mp u) z v),(b x).mpr m,(compare _ _).mpr ?_⟩
  exact (fits_iff.mp (s.sub (s := T.toSet) (fun y => (b y).mp))).trans_eq a.symm

end Standard
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
