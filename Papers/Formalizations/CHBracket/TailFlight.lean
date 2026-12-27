import Formalizations.CHBracket.TailMoves

/-!
# Comparing arbitrary terms of a fusion sequence

The induction runs in the structure. In particular the two grades at
successor steps propagate even across externally nonstandard intervals.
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


structure Flight (_v : τ.Board g₀ b Q R h) (k F : S.Domain) : Prop where
  index : S.mem k w
  fn : S.IsSetFunctionFromTo (pairing π.z) F w Q
  step : ∀ n m x y, S.SuccessorOf m n → Rd_entry_d n x F → Rd_entry_d m y F →
    Pool.Triple_d (S := S) R n y x ∧ Pool.Triple_d (S := S) R k y x

namespace Flight
variable {v₀ : τ.Board g₀ b Q R h} (d₀' : v₀.Flight k F)
include d₀'

theorem compare (u : Rd_entry_d n x F) (v : Rd_entry_d m y F) (le : ¬ S.mem m n) :
    Pool.Triple_d (S := S) R n y x ∧ Pool.Triple_d (S := S) R k y x := by
  have zf' := ZFC.models_zf_l π.z
  have ow := v₀.hw.isOrdinal (ZF.modelsKP zf')
  have hn := d₀'.fn.input_mem_of_pairMember u
  have hx := d₀'.fn.output_mem_of_pairMember u
  have h₀ : Pool.Triple_d (S := S) R n x x ∧ Pool.Triple_d (S := S) R k x x :=
    ⟨v₀.refl hn hx,v₀.refl d₀'.index hx⟩
  obtainₛ D,d := ⟪j ∈ w | ¬ j ∈ n → ∀ z, rd_entry0_sat_l(j,z,F) →
    Pool.triple_sat_l(R,n,z,x) ∧ Pool.triple_sat_l(R,k,z,x)⟫
  suffices ind : S.IsInductive D from
    ((d _).mp (v₀.hw.2 _ ind _ (d₀'.fn.input_mem_of_pairMember v))).2 le _ v
  constructor
  · obtain ⟨o,e,a⟩ := v₀.hw.1.1
    refine ⟨o,e,(d _).mpr ⟨a,?_⟩⟩
    intro l z t
    have on : o = n := (ow.compare_eq_l π.z.1 a hn).resolve_right
      (fun r => r.elim l (e _))
    subst o
    obtain rfl := d₀'.fn.1.2 _ _ _ u t
    exact h₀
  intro j h
  obtain ⟨hj,ih⟩ := (d _).mp h
  obtain ⟨l,s,hl⟩ := v₀.hw.1.2 _ hj
  refine ⟨l,s,(d _).mpr ⟨hl,?_⟩⟩
  intro ln z t
  rcases ow.compare_eq_l π.z.1 hn hl with rfl|nl|nl
  · obtain rfl := d₀'.fn.1.2 _ _ _ u t
    exact h₀
  · obtain ⟨r,_,e⟩ := d₀'.fn.2.2 _ hj
    obtain ⟨a,c⟩ := d₀'.step _ _ _ _ s e t
    rcases (s n).mp nl with nj|nj
    · have jn : ¬ S.mem j n := fun jn =>
        KP.mem_irrefl_d (ZF.modelsKP zf') _ ((ow.mem hj).transitive _ nj _ jn)
      obtain ⟨u',v'⟩ := ih jn _ e
      exact ⟨v₀.trans u' (v₀.lower nj a),v₀.trans v' c⟩
    obtain rfl := π.z.1.eq_of_same_members _ _ nj
    obtain rfl := d₀'.fn.1.2 _ _ _ u e
    exact ⟨a,c⟩
  exact (ln nl).elim

end Flight
end Board
end TailSystem
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
