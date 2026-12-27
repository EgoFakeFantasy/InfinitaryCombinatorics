import Formalizations.CHBracket.ArrayTransport

/-!
# Simultaneous refinements across the first tail coordinate

The two target conditions can have different ground prefixes. Take a
common extension of those prefixes in the generic filter before making
the two successive changes to the synchronized array.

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

theorem common_root (hu : S.mem u τ.Q) (hv : S.mem v τ.Q) :
    ∃ a r s, S.mem a τ.G ∧ S.mem r τ.Q ∧ S.mem s τ.Q ∧
      Over π τ.α u a r ∧ Over π τ.α v a s := by
  obtain ⟨b,gb,ub⟩ := τ.root hu
  obtain ⟨c,gc,vc⟩ := τ.root hv
  obtain ⟨a,ga,ab,ac⟩ := τ.pair _ _ gb gc
  obtain ⟨r,f,ra⟩ := π.rebase_to (.inr τ.cut) (τ.has hu) ub (τ.level _ ga) ab
  obtain ⟨s,g,sa⟩ := π.rebase_to (.inr τ.cut) (τ.has hv) vc (τ.level _ ga) ac
  exact ⟨a,r,s,ga,(τ.live _).mpr ⟨(π.rebase_le f).1,_,ga,ra⟩,
    (τ.live _).mpr ⟨(π.rebase_le g).1,_,ga,sa⟩,⟨f,ra⟩,g,sa⟩

theorem refine_pair (d : Axes τ X J) (h : Sync τ X J F)
    (xp : Rd_entry_d x p F) (yq : Rd_entry_d y q F)
    (e : Differ_d (S := S) J τ.α x y) (hu : S.mem u τ.Q) (hv : S.mem v τ.Q)
    (l : π.Le u p) (m : π.Le v q) :
    ∃ G, Sync τ X J G ∧ Improves π F G ∧
      ∀ r s, Rd_entry_d x r G → Rd_entry_d y s G → π.Le r u ∧ π.Le s v := by
  obtain ⟨a,r,s,ga,hr,hs,ur,vs⟩ := common_root hu hv
  have ru := (π.rebase_le ur.1).2
  have sv := (π.rebase_le vs.1).2
  obtain ⟨H,k,o,xr,t⟩ := refine_one d h xp hr
    (π.trans (τ.has hr) (τ.has hu) (has h xp) ru l)
  obtain ⟨b,yb⟩ := below k (site h yq)
  have qb := patch_other d h (t _ _ yb) (initial d e) yq ur.2
  have sq := π.trans (τ.has hs) (τ.has hv) (has h yq) sv m
  have sb := π.rebase_mono qb.1 (τ.has hs) sq vs.2 qb.2 (π.refl (τ.level _ ga).1)
  obtain ⟨G,i,j,ys,_⟩ := refine_one d k yb hs sb
  refine ⟨G,i,improvements h k i o j,?_⟩
  intro r' s' x' y'
  obtain rfl := fixed π.z i.1 ys y'
  exact ⟨π.trans (has i x') (τ.has hr) (τ.has hu) (j _ _ _ xr x') ru,sv⟩

end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
