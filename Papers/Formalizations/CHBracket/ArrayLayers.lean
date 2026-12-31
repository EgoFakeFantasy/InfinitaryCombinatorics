import Formalizations.CHBracket.ArrayDescent
import Formalizations.CHBracket.ArrayReading

/-!
# One more level of the product reading tree

The layer at depth n contains all subsets of n as histories. A new
coordinate may be freely specified at each step. The child construction
and the simultaneous color decisions are combined at the new level.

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
variable {I₀ P₂ p₂ r₂ a₂ b₂ c₂ j₂ X₂ m₂ x₂ y₂ z₂ : S.Domain}

namespace Arrays
variable {τ : TailSystem π}
open Independent
variable {d Q : S.Domain}

set_predicate Layer_d / arrayLayer_m (k B R L Q α E H n J F) in S :=
  ⟪arraySchedule_sat_l(α,E,n,J) ∧ arrayReady_sat_l(α,H,J,F) ∧
    ∃ X, Formula.satisfies_isPowerSet_iff(X,n) ∧ arraySync_sat_l(k,B,R,L,Q,X,J,F)⟫

abbrev Layer (τ : TailSystem π) (g₀ : Grades π w) (H n J F) :=
  Layer_d (S := S) π.k π.B π.R π.L τ.Q τ.α g₀.E H n J F

theorem start (g₀ : Grades π w) (H : S.Domain) (hp : S.mem p τ.Q) (o : ∀ z, ¬ S.mem z n) :
    ∃ F, Layer τ g₀ H n n F ∧ ∀ x q, Rd_entry_d x q F → q = p := by
  have zf' := ZFC.models_zf_l π.z
  have kp' := ZF.modelsKP zf'
  obtainₛ X,t := ⟪𝒫(n)⟫
  obtain ⟨F,f,u⟩ := ZF.exists_constantFunction zf' (pairing π.z) (source := X) hp
  have read : ∀ x q, Rd_entry_d x q F → q = p := fun _ _ v => ((u _ _).mp v).2
  have s : Schedule τ g₀ n n :=
    ⟨⟨fun _ b => (o _ b).elim,fun _ b => (o _ b).elim,fun _ b => (o _ b).elim⟩,
      fun _ _ ⟨_,_,m⟩ => (o _ m).elim⟩
  refine ⟨F,⟨s,fun _ _ _ _ _ _ ⟨_,⟨_,_,m⟩,_⟩ => (o _ m).elim,X,t,
    fn0_of_function_l kp' f,?_⟩,read⟩
  intro i _ x q y r a b _ z l
  exact ((read _ _ a).trans (read _ _ b).symm) ▸ l

theorem grow (hw : S.IsOmega w) (sq : Square (S := S) τ.Q π.R B V)
    (e : Partition_d (S := S) d B V H) (h : Layer τ g₀ H n J F)
    (hm : S.mem m w) (sc : S.SuccessorOf m n)
    (ei : g₀.Active i) (ia : ¬ S.mem i τ.α) :
    ∃ K G, Layer τ g₀ H m K G ∧ Append_d (S := S) n i J K ∧ Follows g₀ n J F K G := by
  have zf' := ZFC.models_zf_l π.z
  obtain ⟨s,_,X,pw,t⟩ := h
  obtain ⟨K,b,a⟩ := push s sc ei ia
  obtainₛ Y,o := ⟪𝒫(m)⟫
  have fin := ZF.finite_power_l zf' (pairing π.z) hw
    ⟨m,hm,ZF.exists_inclusionInjection zf' _ (fun _ l => l)⟩ o
  obtain ⟨T,r,c⟩ := children s pw t a ei ia Y
  obtain ⟨G,v,l,f⟩ := read_level hw sq e (axes_of b o) r fin
  refine ⟨K,G,⟨b,f,Y,o,v⟩,a,fun _ _ u => (a _ _).mpr (.inl u),
    i,(a _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro x u xu
  obtain ⟨q,xq⟩ := below r (site v xu)
  exact ⟨q,c _ _ xq,l _ _ _ xq xu⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
