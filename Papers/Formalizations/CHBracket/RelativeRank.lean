import Formalizations.CHBracket.RelativeParameters
import YesMetaZFC.SetTheory.InaccessibleEnumeration
import YesMetaZFC.SetTheory.Card.InfiniteBound
import Formalizations.CHBracket.RelativeInaccessible

/-!
# Bringing Vκ and the given parameters into a single source
-/

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

variable {S : Structure.{1}} {κ U D : S.Domain}

theorem union_two (k : S.Models KP) (A B : S.Domain) : ∃ C, S.IsUnionOfTwo C A B := by
  obtain ⟨p,t⟩ := KP.exists_pair k A B
  obtain ⟨C,r⟩ := KP.exists_union k p
  refine ⟨C,fun x => (r x).trans ?_⟩
  constructor
  · rintro ⟨y,h,i⟩
    rcases (t _).mp h with rfl|rfl
    · exact .inl i
    exact .inr i
  exact fun h => h.elim (fun i => ⟨_,(t _).mpr (.inl rfl),i⟩)
    (fun i => ⟨_,(t _).mpr (.inr rfl),i⟩)

theorem union_trans {A B C : S.Domain} (a : S.TransitiveSet A) (b : S.TransitiveSet B)
    (c : S.IsUnionOfTwo C A B) : S.TransitiveSet C := by
  intro x t y u
  exact (c y).mpr (((c x).mp t).imp (fun k => a _ k _ u) (fun k => b _ k _ u))

theorem insert_trans {A B : S.Domain} (a : S.TransitiveSet A)
    (b : ∀ x, S.mem x B ↔ S.mem x A ∨ x = A) : S.TransitiveSet B := by
  intro x t y u
  exact (b _).mpr (.inl (((b _).mp t).elim (fun k => a _ k _ u) (fun e => e ▸ u)))

section
variable (z : S.Models ZFC)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
include z

theorem together (h : Start_d S κ) {x y} (a : Light_d J κ x) (b : Light_d J κ y) :
    ∃ T, S.TransitiveSet T ∧ S.mem x T ∧ S.mem y T ∧ S.CardinalLessOrEqual J T κ := by
  obtain ⟨A,p,u,c⟩ := a
  obtain ⟨B,q,v,d⟩ := b
  have Z := ZFC.models_zf_l z
  obtain ⟨_,w⟩ := ZF.exists_omega Z
  obtain ⟨C,t⟩ := union_two (ZF.modelsKP Z) A B
  exact ⟨_,union_trans p q t,(t _).mpr (.inl u),(t _).mpr (.inr v),
    ZF.infinite_union_two_l J Z w (infinite Z h w) c d t⟩

theorem transitive_light (h : Start_d S κ) {x}
    (t : S.TransitiveSet x) (c : S.CardinalLessOrEqual J x κ) : Light_d J κ x := by
  have Z := ZFC.models_zf_l z
  obtain ⟨_,w⟩ := ZF.exists_omega Z
  obtain ⟨A,p⟩ := KP.exists_insert (ZF.modelsKP Z) x x
  exact ⟨_,insert_trans t p,(p _).mpr (.inr rfl),ZF.infinite_insert_l J Z w (infinite Z h w) c p⟩

theorem rank_light (h : StrongAt_d S κ) {V} (r : V_d J κ V) : Light_d J κ V := by
  have Z := ZFC.models_zf_l z
  obtain ⟨⟨w,a,b⟩,u,l⟩ := inaccessible z h
  obtain ⟨f,m⟩ := ZFC.inaccessible_enumeration_l J z a b u l r
  obtain ⟨g,n⟩ := Structure.Equinumerous.symm Z J ⟨f,m⟩
  exact transitive_light z h.1 (v_transitive_l J r) ⟨g,n.1⟩

theorem with_rank (h : StrongAt_d S κ) {x} (p : Light_d J κ x) :
    ∃ V, V_d J κ V ∧ ∃ W : Source (S := S) κ, S.mem V W.U ∧ S.mem x W.U := by
  obtain ⟨V,r⟩ := ZF.v_exists_l J (ZFC.models_zf_l z) (ordinal (ZF.modelsKP (ZFC.models_zf_l z)) h.1.1)
  obtain ⟨T,t,a,b,c⟩ := together z h.1 (rank_light z h r) p
  obtain ⟨W,w⟩ := cover z h t c
  exact ⟨V,r,W,w _ a,w _ b⟩

end
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
