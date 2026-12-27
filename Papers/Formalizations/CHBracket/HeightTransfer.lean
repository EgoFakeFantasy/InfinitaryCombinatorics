import Formalizations.CHBracket.HeightBarrier

/-!
# Transferring the height table together with its barrier

Only bounded properties of the table need to pass to the image order.
The definition using certificates stays in the source model.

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
namespace Heights
variable {D₂ G₂ C₂ H₃ N₂ h₁ H' M₁ A₁ A₂ v₀ c₁ k' i₂ U₂ W₁ R₂ w' r₁ u₁ G' h₂ d : S.Domain}

set_predicate Data_d / heightData_m (k w B R L E M H) in S :=
  ⟪heightRules_sat_l(w,B,R,E,M,H) ∧ heightBarrier_sat_l(k,w,B,R,L,E,H)⟫

theorem heightData_delta {h} (k w B R L E M H : Term h) :
    (heightData_m k w B R L E M H).IsDelta0 :=
  .conj (heightRules_delta ..) (heightBarrier_delta ..)

end Heights
open Heights
namespace TransitiveModel
variable (M : TransitiveModel S)

theorem heightRules (w B R E Y H : M.X.Domain) :
    Heights.Rules_d (S := M.X) w B R E Y H ↔ Heights.Rules_d (S := S) w.val B.val R.val E.val Y.val H.val := by
  let ρ : Env M.X 6 := ⟨![w,B,R,E,Y,H],fun _ => w⟩
  exact (heightRules_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((M.delta (heightRules_delta ..) ρ).trans (heightRules_sat_l M.z.1 _ _ _ _ _ _ _))

theorem heightData (k w B R L E Y H : M.X.Domain) :
    Data_d (S := M.X) k w B R L E Y H ↔ Data_d (S := S) k.val w.val B.val R.val L.val E.val Y.val H.val := by
  let ρ : Env M.X 8 := ⟨![k,w,B,R,L,E,Y,H],fun _ => k⟩
  exact (heightData_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((M.delta (heightData_delta ..) ρ).trans (heightData_sat_l M.z.1 _ _ _ _ _ _ _ _ _))

end TransitiveModel

namespace Embedding
variable {M N : TransitiveModel S} (e : Embedding M N)

theorem heightData (k w B R L E Y H : M.X.Domain) :
    Data_d k.val w.val B.val R.val L.val E.val Y.val H.val ↔
      Data_d (e.map k).val (e.map w).val (e.map B).val (e.map R).val (e.map L).val (e.map E).val (e.map Y).val (e.map H).val := by
  let ρ : Env M.X 8 := ⟨![k,w,B,R,L,E,Y,H],fun _ => k⟩
  rw [← M.heightData k w B R L E Y H,← N.heightData (e.map k) (e.map w) (e.map B) (e.map R) (e.map L) (e.map E) (e.map Y) (e.map H)]
  exact (heightData_sat_l M.ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7)).symm.trans
    ((e.transfer (heightData_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl) ρ).trans
      (heightData_sat_l N.ext _ _ _ _ _ _ _ _ _))

end Embedding
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
