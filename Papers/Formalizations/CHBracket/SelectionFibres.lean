import Formalizations.CHBracket.SelectionAlignment

/-!
# Oriented copies on a single fibre

Group the old histories by agreement through the new axis.
Use one order of the two realizations throughout each fibre.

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

namespace Selection
variable {o L' c' d' h₁ σ σ' μ ν ξ ζ ρ β' γ' δ' X₁ X₃ E₀ E₁ Q₁ Y₃ A₁ k₀ s₀ : S.Domain}

set_predicate Fibre_d / selectionFibre_m (X D i x U) in S :=
  ⟪∀ y, y ∈ U ↔ y ∈ X ∧ selectionThrough_sat_l(D,i,x,y)⟫

set_predicate Side_d / selectionSide_m (k D K i l H G U F) in S :=
  ⟪fn0_sat_l(U,H,F) ∧ selectionAligned_sat_l(k,D,K,F) ∧
    ∀ x u v, rd_entry0_sat_l(x,u,G) → rd_entry0_sat_l(x,v,F) →
      selectionNear_sat_l(l,u,v) ∧ arrayAgree_sat_l(K,i,u,v)⟫

set_predicate Double_d / selectionDouble_m (k D K i l H G U z) in S :=
  ⟪∃ F J, kpair0_sat_l(z,F,J) ∧ Side_d(k,D,K,i,l,H,G,U,F) ∧ Side_d(k,D,K,i,l,H,G,U,J) ∧
    ∀ x u y v, rd_entry0_sat_l(x,u,F) → rd_entry0_sat_l(y,v,J) → arrayBefore_sat_l(K,i,u,v)⟫

theorem fibre (Z : S.Models ZFC) (X D i x : S.Domain) :
    ∃ U, Fibre_d (S := S) X D i x U := by
  have zf' := ZFC.models_zf_l Z
  obtainₛ U,f := ⟪y ∈ X | selectionThrough_sat_l(D,i,x,y)⟫
  exact ⟨U,f⟩

theorem fibre_eq (Z : S.Models ZFC) (u : Fibre_d (S := S) X D i x U)
    (v : Fibre_d (S := S) X D i y V) (t : Through_d (S := S) D i x y) : U = V :=
  Z.1.eq_of_same_members _ _ fun _ => (u _).trans (Iff.trans
    (and_congr_right' ⟨through_trans (through_symm t),through_trans t⟩) (v _).symm)

theorem oriented_copies (Z : S.Models ZFC) (ow : S.IsOrdinal w) (f : Fn0_d w k K)
    (v₀ : Rich (S := S) w k α D K B H)
    (hn : S.mem n w) (hl : S.mem l w) (ai : S.mem α i) (e : Rd_entry_d r i K)
    (jk : S.mem j k) (sc : S.SuccessorOf j i)
    (pow : S.IsPowerSetOf X n) (fn : Fn0_d X H G) (a : Aligned_d (S := S) k D K G)
    (hx : S.mem x X) (c : Fibre_d (S := S) X D i x U) :
    ∃ z, Double_d (S := S) k D K i l H G U z := by
  have zf' := ZFC.models_zf_l Z
  have kp' := ZF.modelsKP zf'
  have sub : S.MemberSubset U X := fun _ m => ((c _).mp m).1
  obtain ⟨F,b⟩ := ZF.exists_restriction zf' (pairing Z) G U
  have t := fn0_of_function_l kp' (b.isSetFunctionFromTo (fn0_function_l kp' fn) sub)
  have old {x u} (p : Rd_entry_d x u F) : Rd_entry_d x u G := ((b.2 _ _).mp p).2
  have sync : Aligned_d (S := S) k D K F :=
    fun _ _ _ _ p q => a _ _ _ _ (old p) (old q)
  have xu := (c _).mpr ⟨hx,same_through _ _ _⟩
  obtain ⟨y,hy,g⟩ := t.2.1 _ xu
  have thr : ∀ x' u, Rd_entry_d x' u F → Through_d (S := S) K i y u :=
    fun _ _ h => aligned_through Z jk sc sync g h ((c _).mp (coords Z t h).1).2
  obtain ⟨v,J,d,diff,q,sa,hj,ne⟩ := v₀.copy hn hl ai e ⟨_,xu⟩
    (fun _ m => (pow _).mp (sub _ m)) t sync (v₀.tails _ hy) thr
  have left : Side_d (S := S) k D K i l H G U F := by
    refine ⟨t,sync,?_⟩
    intro _ _ _ p q'
    obtain rfl := fixed Z fn p (old q')
    exact ⟨fun _ _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩
  have right : Side_d (S := S) k D K i l H G U J := by
    refine ⟨q,sa,?_⟩
    intro x' r s p q'
    have j' : Rd_entry_d x' r F := (b.2 _ _).mpr ⟨(coords Z q q').1,p⟩
    exact ⟨ne _ _ _ j' q',combine (symmetric (thr _ _ j').1) (combine d (hj _ _ q').1)⟩
  rcases before_or_after Z ow f diff with u|u
  · obtain ⟨z,p⟩ := (pairing Z).total F J
    exact ⟨z,F,J,p,left,right,fun _ _ _ _ m h =>
      before_transport u (thr _ _ m).2 (hj _ _ h).2⟩
  obtain ⟨z,p⟩ := (pairing Z).total J F
  exact ⟨z,J,F,p,right,left,fun _ _ _ _ m h =>
    before_transport u (hj _ _ m).2 (thr _ _ h).2⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
