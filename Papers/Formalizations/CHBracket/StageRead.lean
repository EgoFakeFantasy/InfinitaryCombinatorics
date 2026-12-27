import Formalizations.CHBracket.StageRecursion

/-!
# Reading the condition component of the recursive sequence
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
variable {C : S.Domain} {g₀ : Grades π w}

namespace Line
variable (l₀ : g₀.Line J p C X U w H)
include l₀

def Projects (_l : g₀.Line J p C X U w H) (F : S.Domain) := ∀ i q, Rd_entry_d i q F ↔
  ∃ x A, Rd_entry_d i x H ∧ KPair_d S x q A

theorem project : ∃ F, Fn0_d w π.B F ∧ l₀.Projects F := by
  have zf' := ZFC.models_zf_l π.z
  let B := π.B
  obtainₛ F,f,v := ⟪i ∈ w ↦ q ∈ B | ∃ x A, rd_entry0_sat_l(i,x,H) ∧ kpair0_sat_l(x,q,A)⟫
    using (pairing π.z)
  case total =>
    intro i hi
    obtain ⟨x,e⟩ := (l₀.dom _).mp hi
    obtain ⟨q,_,A,_,t,_⟩ := l₀.atRow _ _ e
    exact ⟨q,x,A,e,t⟩
  case unique =>
    rintro i _ q r ⟨x,A,e,t⟩ ⟨y,D,k,r'⟩
    obtain rfl := l₀.fn.2 _ _ _ e k
    exact (kpair_injective_l _ t r').1
  case bound =>
    rintro i q _ ⟨x,A,e,t⟩
    obtain ⟨r,m,_,_,l,_⟩ := l₀.atRow _ _ e
    exact (kpair_injective_l _ l t).1 ▸ m
  refine ⟨F,fn0_of_function_l (ZF.modelsKP zf') f,?_⟩
  intro i q
  exact (v i q).trans ⟨And.right,fun h => by
    obtain ⟨x,A,e,t⟩ := h
    exact ⟨(l₀.dom _).mpr ⟨x,e⟩,x,A,e,t⟩⟩

theorem record (read : l₀.Projects F) (e : Rd_entry_d i q F) :
    ∃ x A, Rd_entry_d i x H ∧ KPair_d S x q A ∧ π.Has q ∧ S.mem A X ∧ g₀.Task J i A q ∧
      ((∀ z, ¬ S.mem z i) → q = p ∧ A = C) := by
  obtain ⟨x,A,t,k₀⟩ := (read _ _).mp e
  obtain ⟨r,m,D,d,k₁,j,l⟩ := l₀.atRow _ _ t
  obtain ⟨rfl,rfl⟩ := kpair_injective_l _ k₀ k₁
  exact ⟨x,A,t,k₀,m,d,j,l⟩

theorem decreasing (read : l₀.Projects F) : Decreasing_d (S := S) w π.B π.R F := by
  intro i _ j _ ij q _ r _ u v
  obtain ⟨x,A,e,f⟩ := (read _ _).mp u
  obtain ⟨y,B,a,b⟩ := (read _ _).mp v
  exact (l₀.link _ _ _ _ ij e a _ _ _ _ f b).2.2.2.2.1

theorem stays (read : l₀.Projects F)
    (e : Rd_entry_d i x H) (v : KPair_d S x q A)
    (ek : g₀.Active k) (hm : S.mem m w) (a : Rd_entry_d k m A) : g₀.Stays F k m i q := by
  intro j _ ij r _ u
  obtain ⟨y,B,f,b⟩ := (read _ _).mp u
  exact (l₀.link _ _ _ _ ij e f _ _ _ _ v b).2.2.2.2.2 _ ek _ hm a

end Line
end Grades
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
