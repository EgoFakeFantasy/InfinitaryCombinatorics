import Formalizations.CHBracket.GradeRefinement

/-!
# Protecting the first m splits on an arbitrary internal finite set
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}
variable {J i j p q a b c x y : S.Domain}
open Blend
variable {k B R L F D V X Y r s t u v z a' b' p' q' u' x' y' : S.Domain}
variable {M N O E H G A T W U Z₀ m n e f g h₀ l i' j' m' n' s' t' r' v' z' : S.Domain}
open Palette
open Grading
variable {π : Filtration S} {P : Run S π.k} {Δ : Grading π P F E M N}
variable {α β γ δ θ η Y₀ X₀ K H₀ Q₀ D₀ V₀ L₀ U₀ G₀ J₀ n₀ p₀ q₀ r₀ i₀ j₀ : S.Domain}

namespace Grades
variable (g₀ : Grades π w)

theorem rectangle (hw : S.IsOmega w) (hm : S.mem m w)
    (fin : Finite_d (pairing π.z) w D) :
    ∃ A, g₀.Mask A ∧ Finite_d (pairing π.z) w A ∧
      ∀ i n, Rd_entry_d i n A ↔ g₀.Active i ∧ S.mem i D ∧
        (S.mem n m ∨ n = m) ∧ ∃ x, S.mem x n := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  have ow := hw.isOrdinal kp'
  obtain ⟨b,sc,hb⟩ := hw.1.2 _ hm
  obtain ⟨X,pow⟩ := KP.kprod_exists_l kp' D b
  have sz := ZF.finite_product_l (pairing π.z) zf' hw fin
    ⟨b,hb,ZF.exists_inclusionInjection zf' (pairing π.z) (fun _ l => l)⟩ pow
  let E := g₀.E
  obtainₛ A,t := ⟪z ∈ X | ∃ i ∈ E, ∃ n, kpair0_sat_l(z,i,n) ∧ ∃ y ∈ n, y ∈ n⟫
  have valid : ∀ z, S.mem z A → ∃ i n, KPair_d S z i n ∧ g₀.Active i ∧
      S.mem i D ∧ S.mem n b ∧ ∃ x, S.mem x n := by
    intro z hz
    obtain ⟨x,i,e,n,f,y,l,_⟩ := (t _).mp hz
    obtain ⟨i',v,n',u,a⟩ := (pow _).mp x
    obtain ⟨rfl,rfl⟩ := kpair_injective_l S f a
    exact ⟨i,n,f,e,v,u,y,l⟩
  have read : ∀ i n, Rd_entry_d i n A ↔ g₀.Active i ∧ S.mem i D ∧ S.mem n b ∧
      ∃ x, S.mem x n := by
    intro i n
    constructor
    · rintro ⟨z,k₀,l⟩
      obtain ⟨a,c,u,v⟩ := valid _ l
      obtain ⟨rfl,rfl⟩ := kpair_injective_l S k₀ u
      exact v
    rintro ⟨e,v,u,y,l⟩
    obtain ⟨z,p⟩ := (kp_pair_l kp').total i n
    exact ⟨z,p,(t _).mpr ⟨(pow _).mpr ⟨i,v,n,u,p⟩,i,e,n,p,y,l,l⟩⟩
  refine ⟨A,⟨?_,?_⟩,ZF.finite_subset_l _ zf' sz (fun _ h => ((t _).mp h).1),?_⟩
  · intro z l
    obtain ⟨i,n,k₀,e,_,u,y,v⟩ := valid _ l
    exact ⟨i,e,n,ow.transitive _ hb _ u,k₀,y,v,v⟩
  · intro i e n _ a r rn x xr
    obtain ⟨_,v,u,_⟩ := (read _ _).mp a
    exact (read _ _).mpr ⟨e,v,(ow.mem hb).transitive _ u _ rn,x,xr⟩
  intro i n
  have eq : S.mem n b ↔ S.mem n m ∨ n = m :=
    (sc _).trans (or_congr_right ⟨π.z.1.eq_of_same_members _ _,fun e _ => by rw [e]⟩)
  rw [read,eq]

theorem decide (hw : S.IsOmega w) (comb : π.Combines) (hm : S.mem m w)
    (fin : Finite_d (pairing π.z) w X) (hp : π.Has p)
    (dense : ∀ q, π.Has q → π.Le q p → ∃ r, S.mem r D ∧ π.Has r ∧ π.Le r q) :
    ∃ r, π.Has r ∧ π.Le r p ∧ π.FiniteCover w D r ∧
      ∀ i, g₀.Active i → S.mem i X → g₀.KeepsAt i m p r := by
  obtain ⟨A,h,s,t⟩ := g₀.rectangle hw hm fin
  obtain ⟨r,k₀,v⟩ := g₀.finite_decision hw comb h s hp dense
  refine ⟨r,k₀.2.1,k₀.2.2.1,v,?_⟩
  intro i e a
  by_cases ne : ∃ x, S.mem x m
  · exact k₀.2.2.2 _ e _ hm ((t _ _).mpr ⟨e,a,.inr rfl,ne⟩)
  exact g₀.keep_zero e hm (fun _ l => ne ⟨_,l⟩) hp k₀.2.1 k₀.2.2.1

end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
