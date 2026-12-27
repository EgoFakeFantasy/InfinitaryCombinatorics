import Formalizations.CHBracket.TailFlight

/-!
# Forgetting the schedules in a fusion sequence

Haoxuan Ye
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

def Row (_d : v₀.Flight k F) (n p A : S.Domain) :=
  ∃ x, Rd_entry_d n x F ∧ KPair_d S x p A

def Project (_d : v₀.Flight k F) (H : S.Domain) :=
  ∀ n p, Rd_entry_d n p H ↔ ∃ A, _d.Row n p A

theorem row_position (e : d₀'.Row n p A) : τ.Position g₀ b p A := by
  obtain ⟨_,u,c⟩ := e
  exact v₀.position (d₀'.fn.output_mem_of_pairMember u) c

theorem row_index (e : d₀'.Row n p A) : S.mem n w := by
  obtain ⟨_,u,_⟩ := e
  exact d₀'.fn.input_mem_of_pairMember u

theorem row_at (hn : S.mem n w) : ∃ p A, d₀'.Row n p A := by
  obtain ⟨x,hx,e⟩ := d₀'.fn.2.2 _ hn
  obtain ⟨p,A,t,_⟩ := v₀.unpack hx
  exact ⟨p,A,x,e,t⟩

theorem compare_rows (e : d₀'.Row n p A) (l : d₀'.Row m q C) (mn : ¬ S.mem m n) :
    τ.Refines g₀ n p A q C ∧ τ.Refines g₀ k p A q C := by
  obtain ⟨_,u,c⟩ := e
  obtain ⟨_,v,d⟩ := l
  obtain ⟨t,s⟩ := d₀'.compare u v mn
  exact ⟨((v₀.order _ _ _).mp t).2.2.2 _ _ _ _ c d,((v₀.order _ _ _).mp s).2.2.2 _ _ _ _ c d⟩

theorem later_rows (e : d₀'.Row n p A) (l : d₀'.Row m q C) (nm : S.mem n m) :
    τ.Refines g₀ n p A q C ∧ τ.Refines g₀ k p A q C := by
  have kp' := ZF.modelsKP (ZFC.models_zf_l π.z)
  exact d₀'.compare_rows e l (fun h => KP.mem_irrefl_d kp' _
    (((v₀.hw.isOrdinal kp').mem (d₀'.row_index l)).transitive _ nm _ h))

theorem project : ∃ H, S.IsSetFunctionFromTo (pairing π.z) H w τ.Q ∧ d₀'.Project H := by
  have zf' := ZFC.models_zf_l π.z
  let Y := τ.Q
  obtainₛ H,f,v := ⟪n ∈ w ↦ p ∈ Y | ∃ A, ∃ x, rd_entry0_sat_l(n,x,F) ∧ kpair0_sat_l(x,p,A)⟫
    using (pairing π.z)
  case total => exact fun _ m => d₀'.row_at m
  case unique =>
    rintro _ _ _ _ ⟨_,_,e,t⟩ ⟨_,_,l,u⟩
    obtain rfl := d₀'.fn.1.2 _ _ _ e l
    exact (kpair_injective_l _ t u).1
  case bound =>
    rintro _ _ _ ⟨_,_,e,t⟩
    exact (v₀.position (d₀'.fn.output_mem_of_pairMember e) t).1
  refine ⟨H,f,?_⟩
  intro n p
  exact (v _ _).trans ⟨And.right,fun x => ⟨d₀'.row_index x.choose_spec,x⟩⟩

theorem decreases (e : d₀'.Project H) (nm : S.mem n m)
    (u : Rd_entry_d n p H) (v : Rd_entry_d m q H) : τ.Le q p := by
  obtain ⟨_,t⟩ := (e _ _).mp u
  obtain ⟨_,l⟩ := (e _ _).mp v
  exact (d₀'.later_rows t l nm).1.1

end Flight
end Board
end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
