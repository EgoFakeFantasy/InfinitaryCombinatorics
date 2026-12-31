import Formalizations.CHBracket.TailProject
import Formalizations.CHBracket.TailSequences

/-!
# The projected sequence stabilizes at every tail grade

Every active coordinate either occurs in the schedule of a term or the
sequence never changes it. At each later term the requested levels are
preserved modulo the initial filter.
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
open ReadingRows
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ u₀ l₀ : S.Domain}
variable {g₀ : Grades π w}

namespace TailSystem
variable (τ : TailSystem π)
variable {A₀ B₀ C₀ T₀ E₀ R₀ O₀ Y₂ H₃ m₀ k₀ x₁ y₁ : S.Domain}

namespace Board
variable {τ : TailSystem π} {Q h : S.Domain} (v₀ : τ.Board g₀ b Q R h)

namespace Flight
variable {v₀ : τ.Board g₀ b Q R h} (d₀' : v₀.Flight k F)
include d₀'

theorem stable (f : S.IsSetFunctionFromTo (pairing π.z) H w τ.Q) (e : d₀'.Project H) :
    τ.Sequence g₀ H := by
  have hw := v₀.hw
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  refine ⟨f,fun _ _ _ _ => d₀'.decreases e,?_⟩
  intro i ei ia m hm
  by_cases ch : ∃ j q, Rd_entry_d j q H ∧ π.Change q i
  · obtain ⟨j,q,u,c⟩ := ch
    obtain ⟨C,t⟩ := (e _ _).mp u
    obtain ⟨a,ha,v⟩ := (d₀'.row_position t).2.2.2 _ ei ia c
    obtain ⟨n,hn,jn,an,mn⟩ := later_three π.z hw (d₀'.row_index t) ha hm
    obtain ⟨p,A,s⟩ := d₀'.row_at hn
    have b' := carry (d₀'.later_rows t s jn).1.2.1.1 v
    have l := τ.later (d₀'.row_position s).2.2.1 b' hn an
    refine ⟨n,p,(e _ _).mpr ⟨A,s⟩,?_⟩
    intro b _ nb r h
    obtain ⟨D,o⟩ := (e _ _).mp h
    exact τ.keep_le ei hm hn ((ow.mem hn).transitive.memberSubset mn)
      ((d₀'.later_rows s o nb).1.2.2 _ ei l)
  obtain ⟨n,_,hn⟩ := hw.1.1
  obtain ⟨p,hp,u⟩ := f.2.2 _ hn
  exact ⟨n,p,u,fun j _ nj q v =>
    τ.no_change ei ia hm hp (d₀'.decreases e nj u v) (fun c => ch ⟨j,q,v,c⟩)⟩

theorem bound (fusion : τ.Fusion g₀) (l : d₀'.Row n p A) :
    ∃ r, S.mem r τ.Q ∧ π.Le r p ∧ (∀ i, g₀.Active i → Rd_entry_d k i A → g₀.KeepsAt i k p r) ∧
      ∀ j q C, d₀'.Row j q C → τ.Le r q := by
  have hw := v₀.hw
  have ow := hw.isOrdinal (ZF.modelsKP (ZFC.models_zf_l π.z))
  have hk := d₀'.index
  obtain ⟨H,f,e⟩ := d₀'.project
  have st := d₀'.stable f e
  have s := (d₀'.row_position l).2.2.1
  obtain ⟨D,c,a,t⟩ := τ.row_budget hw s hk
  obtain ⟨r,h,v,j⟩ := fusion H st n p ((e _ _).mpr ⟨A,l⟩) D c a (by
    intro i ei m hm b' j _ nj q u
    obtain ⟨z,d⟩ := (e _ _).mp u
    obtain ⟨o,r'|rfl,_⟩ := (t _ _).mp b'
    · exact τ.keep_le ei hm hk ((ow.mem hk).transitive.memberSubset r')
        ((d₀'.later_rows l d nj).2.2.2 _ ei o)
    exact (d₀'.later_rows l d nj).2.2.2 _ ei o)
  exact ⟨r,h,v.2.2.1,fun _ ei d => v.2.2.2 _ ei _ hk
    ((t _ _).mpr ⟨d,.inr rfl,(τ.row_info s d).2.2.2⟩),
    fun _ _ _ y => j _ _ ((e _ _).mpr ⟨_,y⟩)⟩

end Flight
end Board
end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
