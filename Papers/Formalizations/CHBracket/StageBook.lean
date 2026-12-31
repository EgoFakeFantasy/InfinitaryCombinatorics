import Formalizations.CHBracket.FusionChanges

/-!
# Countable enumerations and finite protection sets

Use a fixed enumeration for each condition, so that finite initial
segments at successive stages eventually reach every changed coordinate.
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

namespace Filtration
variable (π : Filtration S)

structure Book (w U : S.Domain) : Prop where
  total : ∀ p, π.Has p → ∃ f, Rd_entry_d p f U
  unique : ∀ p f g, Rd_entry_d p f U → Rd_entry_d p g U → f = g
  lists : ∀ p f, Rd_entry_d p f U → Fn0_d w π.k f ∧ CoversChanges_d (S := S) π.k w π.B π.R π.L p f

theorem book (h : π.Counted w) : ∃ U, π.Book w U := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,c⟩ := ZF.exists_functionSpace zf' (pairing π.z) w π.k
  let ρ := (((((Definable.nilEnv π.k).push π.k).push w).push π.B).push π.R).push π.L
  let φ : BinarySchema 5 := {
    code := closedₛ coversChanges_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have read p f : φ.denote ρ p f ↔ CoversChanges_d (S := S) π.k w π.B π.R π.L p f :=
    readₛ coversChanges_sat_l π.z.1 ((ρ.push p).push f) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain ⟨U,u,l⟩ := ZFC.uniformize_formula_l (pairing π.z) π.z φ ρ (X := π.B) (Y := X) (by
    intro p m
    obtain ⟨f,g,v⟩ := h _ m
    exact ⟨f,(c _).mpr (fn0_function_l kp' g),(read _ _).mpr v⟩)
  refine ⟨U,⟨fun p m => (u.2.1 p).mp m,u.1.2,?_⟩⟩
  intro p f e
  exact ⟨fn0_of_function_l kp' ((c _).mp (u.output_mem_of_pairMember e)),(read _ _).mp (l _ _ e)⟩

theorem Book.initial {π : Filtration S} (e : π.Book w U) (hw : S.IsOmega w)
    (hp : π.Has p) (n₀ : S.mem n w) :
    ∃ X, Finite_d (pairing π.z) w X ∧ ∀ f r i,
      Rd_entry_d p f U → S.mem r n → Rd_entry_d r i f → S.mem i X := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨f,a⟩ := e.total p hp
  have fn := fn0_function_l kp' (e.lists _ _ a).1
  obtain ⟨G,v⟩ := ZF.exists_restriction zf' (pairing π.z) f n
  have g := v.isSetFunctionFromTo fn ((hw.isOrdinal kp').transitive.memberSubset n₀)
  obtain ⟨X,t⟩ := ZF.exists_range_of_setFunction zf' (pairing π.z) g.1 g.2.1
  have g' : S.IsSetFunctionFromTo (pairing π.z) G n X := by
    refine ⟨g.1,g.2.1,?_⟩
    intro x y
    obtain ⟨z,_,l⟩ := g.2.2 _ y
    exact ⟨z,(t _).mpr ⟨x,l⟩,l⟩
  refine ⟨X,ZF.finite_image_l (pairing π.z) zf' hw
    ⟨n,n₀,ZF.exists_inclusionInjection zf' (pairing π.z) (fun _ l => l)⟩ g' ?_,?_⟩
  · intro i hi
    obtain ⟨x,k⟩ := (t _).mp hi
    exact ⟨x,g.input_mem_of_pairMember k,k⟩
  intro f' r i a' rn b
  obtain rfl := e.unique _ _ _ a a'
  exact (t _).mpr ⟨r,(v.2 _ _).mpr ⟨rn,b⟩⟩

end Filtration
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
