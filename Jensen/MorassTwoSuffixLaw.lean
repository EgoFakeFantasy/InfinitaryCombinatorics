import MorassTwoVerticalGap

/-! # Common suffixes through arbitrary upper limits

At a limit, refine the given map jointly with a map seeing the
skipped level. The last factor now hits that level. Induction takes
place on a set of bad target indices inside the given ZF model.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate SuffixesAt_d / morassTwoSuffixesAt_m (D U k) in M :=
  ⟪∀ i ∈ k, ∀ a A f, Cell_d(U,i,a,A) → Leg_d(U,i,k,f) → CommonAt_d(D,a,f)⟫

namespace UpperDiagram
variable (ctx : UpperDiagram Z D N U H)
include ctx

theoremₛ suffix_step (kh : M.mem k H) (prev : ∀ j, M.mem j k → SuffixesAt_d D U j) :
    SuffixesAt_d D U k := by
  intro i ik a A f ci l
  obtain ⟨c,C,ck⟩ := ctx.stages.1.cell kh
  have row := ctx.stages.row kh ck
  have oa := ctx.stages.ord (ctx.ord.transitive _ kh _ ik) ci
  have oc := ctx.stages.ord kh ck
  have cn := ctx.bound _ kh _ _ ck
  rcases limit_or_next Z (ctx.ord.mem kh) ik with lim|⟨j,s⟩
  · intro x r y xa p
    have rc := ((row.map ci l).le xa p.1).below oc p.2.1
    obtain ⟨_,_,_,_,_,ct,u,h⟩ := (row.limit lim).2.1 _ rc
    obtain ⟨j,jk,_,_,g,m,n,v,b',c',w,z⟩ :=
      ctx.stages.mixed Z ctx.ord kh lim ci ct l u
    have jh := ctx.ord.transitive _ kh _ jk
    obtain ⟨_,_,cj⟩ := ctx.stages.1.cell jh
    have t : LimitRow Z D U H k c C := ⟨ctx.stages,ctx.ord,kh,lim,ck⟩
    exact (t.lift ci cj l b' v w).hit_suffix ctx.low (ctx.bound _ jh _ _ cj) cn
      (prev _ jk _ b'.1 _ _ _ ci b') xa p ((t.lift ct cj u c' v z).level h)
  rcases pred_cases Z s ik with rfl|ij
  · exact ((row.step s ci).step_cut Z oa oc row ci l).common (row.map ci l) ctx.low oa cn
  have jk := s.predecessor_mem
  have jh := ctx.ord.transitive _ kh _ jk
  obtain ⟨b,B,cj⟩ := ctx.stages.1.cell jh
  obtain ⟨g,h,m,n,q⟩ := (row.triple ij jk ci).2 _ l
  have v : Through D a b c f g h :=
    ⟨oa,(ctx.stages.row jh cj).map ci m,row.map cj n,row.map ci l,q⟩
  exact v.step_suffix ctx.low (ctx.bound _ jh _ _ cj) cn (prev _ jk _ ij _ _ _ ci m)
    ((row.step s cj).step_cut Z (ctx.stages.ord jh cj) oc row cj n)

theoremₛ suffixes (kh : M.mem k H) : SuffixesAt_d D U k := by
  obtainₛ X, read := ⟪j ∈ H | ¬ SuffixesAt_d(D,U,j)⟫
  apply Classical.byContradiction
  intro no
  obtain ⟨j,m,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP Z)
    ⟨k,(read _).mpr ⟨kh,no⟩⟩
  obtain ⟨jh,bad⟩ := (read _).mp m
  exact bad (ctx.suffix_step jh fun _ lj => Classical.byContradiction fun n =>
    min _ ((read _).mpr ⟨ctx.ord.transitive _ jh _ lj,n⟩) lj)

theoremₛ common_suffix (kh : M.mem k H) (ci : Cell_d U i a A) (l : Leg_d U i k f)
    (xa : Le_d x a) (gap : Skips_d f x r y) : ∃ d, Suffix_d D f x r y d :=
  ctx.suffixes kh _ l.1 _ _ _ ci l _ _ _ xa gap

end UpperDiagram

set_predicate SuffixLaw_d / morassTwoSuffixLaw_m () in M :=
  ⟪∀ D N U H, Formula.satisfies_isOrdinal_iff(N) → Diagram_d(D,N) →
    Formula.satisfies_isOrdinal_iff(H) → Stages_d(D,U,H) → NarrowLevels_d(U,H,N) →
    ∀ k ∈ H, SuffixesAt_d(D,U,k)⟫

def suffixLaw : Sentence := ⟨morassTwoSuffixLaw_m,morassTwoSuffixLaw_m_freeClosed⟩

theoremₛ suffixLaw_models (Z : M.Models ZF) : M.SatisfiesSentence suffixLaw := by
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoSuffixLaw_sat_l Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro D N U H o d h s b
  have ctx : UpperDiagram Z D N U H := ⟨⟨o,d⟩,h,s,b⟩
  exact fun _ kh => ctx.suffixes kh

theoremₛ suffixLaw_derives : Derives ZF suffixLaw :=
  of_models .extensionality fun _ => suffixLaw_models

theoremₛ suffixLaw_in_L_derives : Derives ZF (inL suffixLaw) :=
  in_L _ fun _ h => suffixLaw_models (lZF h)

end InfinitaryCombinatorics.Jensen.MorassTwo
