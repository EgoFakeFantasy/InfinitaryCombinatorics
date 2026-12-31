import Formalizations.CHBracket.GradeRootDense
import Formalizations.CHBracket.StageLine
import Formalizations.CHBracket.StageStable

/-!
# Coding local representatives as a single ground set of tasks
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}

set_predicate Complete_d / stageComplete_m (k w B R L E N α F d n A p) in S :=
  ⟪∀ q ∈ B, rebaseRows_sat_l(k,B,R,L,α,p,q) →
    ∃ r ∈ B, stageRealize_sat_l(k,w,B,R,L,E,N,α,F,d,n,A,r) ∧ rebaseRows_sat_l(k,B,R,L,α,q,r)⟫

abbrev Complete (g₀ : Grades π w) (α F d n A p) :=
  Complete_d (S := S) π.k w π.B π.R π.L g₀.E g₀.N α F d n A p

variable (g₀ : Grades π w)

theorem realized_set (α F d n A : S.Domain) : ∃ U, ∀ r, S.mem r U ↔
    π.Has r ∧ Realize g₀ α F d n A r := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let E := g₀.E
  let N := g₀.N
  obtainₛ U,u := ⟪r ∈ B | stageRealize_sat_l(k,w,B,R,L,E,N,α,F,d,n,A,r)⟫
  exact ⟨U,u⟩

theorem complete_iff (u : ∀ r, S.mem r U ↔ π.Has r ∧ Realize g₀ α F d₀ n A r) :
    Complete g₀ α F d₀ n A p ↔ π.PrefixDense α U p := by
  constructor
  · intro h q hq v
    obtain ⟨r,hr,l,d⟩ := h _ hq v
    exact ⟨r,(u _).mpr ⟨hr,l⟩,d⟩
  intro h q hq v
  obtain ⟨r,t,d⟩ := h _ hq v
  obtain ⟨hr,l⟩ := (u _).mp t
  exact ⟨r,hr,l,d⟩

def Codes (α F d J : S.Domain) :=
  ∀ n A p, g₀.Task J n A p ↔ S.mem n w ∧ g₀.Budget A ∧ π.Has p ∧ Complete g₀ α F d n A p

theorem codes (α F d : S.Domain) : ∃ J, Codes g₀ α F d J := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let E := g₀.E
  let N := g₀.N
  obtain ⟨X,x⟩ := g₀.space
  obtain ⟨Y,y⟩ := KP.kprod_exists_l kp' w X
  obtain ⟨V,v⟩ := KP.kprod_exists_l kp' Y B
  obtainₛ J,j := ⟪z ∈ V | ∃ u p n A, kpair0_sat_l(z,u,p) ∧ kpair0_sat_l(u,n,A) ∧
    stageComplete_sat_l(k,w,B,R,L,E,N,α,F,d,n,A,p)⟫
  have t := cut_table kp' (R := fun u p => ∃ n A, KPair_d S u n A ∧ Complete g₀ α F d n A p)
    v (fun z => by
      rw [j]
      constructor
      · rintro ⟨l,u,p,n,A,h,g,e⟩
        exact ⟨l,u,p,h,n,A,g,e⟩
      rintro ⟨l,u,p,h,n,A,g,e⟩
      exact ⟨l,u,p,n,A,h,g,e⟩)
  refine ⟨J,?_⟩
  intro n A p
  constructor
  · rintro ⟨z,g,e⟩
    obtain ⟨hz,hp,i,C,f,r⟩ := (t.2 _ _).mp e
    obtain ⟨l,hl,D,hD,u⟩ := (y _).mp hz
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ g u
    obtain ⟨rfl,rfl⟩ := kpair_injective_l _ g f
    exact ⟨hl,(x _).mp hD,hp,r⟩
  rintro ⟨hn,a,b,c⟩
  obtain ⟨z,g⟩ := (kp_pair_l kp').total n A
  exact ⟨z,g,(t.2 _ _).mpr ⟨(y _).mpr ⟨n,hn,A,(x _).mpr a,g⟩,b,n,A,g,c⟩⟩

end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
