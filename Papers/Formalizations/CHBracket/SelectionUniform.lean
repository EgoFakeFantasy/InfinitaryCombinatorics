import Formalizations.CHBracket.SelectionPairs

/-!
# Countably many classes suffice for simultaneous two-color splits

Each class has one first-coordinate cylinder and two fixed directed
colors. On any subcylinder, one pair of first addresses realizes
those colors for all members of a given finite list of tails.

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

def CommonSplits (Z : S.Models ZFC) (w A K α C G z n s a b : S.Domain) :=
  ∀ m t, S.mem m w → S.MemberSubset t m → S.MemberSubset t A →
    S.MemberSubset n m → Trunc_d (S := S) n t s →
    ∀ Y, Finite_d (pairing Z) w Y → (∀ y, S.mem y Y → Rd_entry_d z y G) →
      ∃ u v, S.MemberSubset u A ∧ S.MemberSubset v A ∧ Before_d (S := S) K α u v ∧
        Trunc_d (S := S) m u t ∧ Trunc_d (S := S) m v t ∧
        ∀ y, S.mem y Y → Both_d (S := S) C u v y a b

structure UniformTails (Z : S.Models ZFC) (w A B K α d C J G : S.Domain) : Prop where
  small : S.CardinalLessOrEqual (pairing Z) J w
  cover : ∀ y, S.MemberSubset y B → ∃ z, S.mem z J ∧ Rd_entry_d z y G
  valid : ∀ {z y}, Rd_entry_d z y G → S.mem z J ∧ S.MemberSubset y B
  split : ∀ z, S.mem z J → ∃ n s a b, S.mem n w ∧ S.MemberSubset s n ∧
    S.MemberSubset s A ∧ S.mem a d ∧ S.mem b d ∧ CommonSplits Z w A K α C G z n s a b

namespace Coordinates
variable (h : Coordinates (S := S) w k α K A B)
include h

theorem uniform_tails (c : Arrays.Continuous (S := S) w α K d C)
    (fin : Finite_d (pairing h.z) w d) :
    ∃ J G, UniformTails h.z w A B K α d C J G := by
  have zf' := ZFC.models_zf_l h.z
  have kp' := ZF.modelsKP zf'
  obtain ⟨X,O,R,cyl,sz⟩ := h.cylinders
  obtainₛ Y,pw := ⟪𝒫(B)⟫
  obtain ⟨D,prod⟩ := KP.kprod_exists_l kp' d d
  obtain ⟨H,total,color⟩ := h.color_table c cyl pw prod
  have f := ZF.finite_product_l (pairing h.z) zf' h.hw fin fin prod
  obtain ⟨J,G,u⟩ := cover h.z h.hw (cyl.cones h) sz f total
  refine ⟨J,G,u.small,fun _ e => u.cover _ ((pw _).mpr e),
    fun e => ⟨(u.valid _ _ e).1,(pw _).mp (u.valid _ _ e).2⟩,?_⟩
  intro z hz
  obtain ⟨o,m,r,l,e⟩ := u.pair _ hz
  obtain ⟨n,hn,s,g,sn,sa⟩ := (cyl.cone _).mp m
  obtain ⟨a,ha,b,hb,j⟩ := (prod _).mp l
  refine ⟨n,s,a,b,hn,sn,sa,ha,hb,?_⟩
  intro i t hi ti ta ni ts W fw members
  obtain ⟨q,d'⟩ := (pairing h.z).total i t
  have mo := (cyl.cone _).mpr ⟨_,hi,_,d',ti,ta⟩
  obtain ⟨p,hp,v,all⟩ := u.common hz e fw members mo (cyl.restricts m g d' ni ts)
  obtain ⟨x,y,k',sx,sy,xy⟩ := (cyl.point _).mp hp
  obtain ⟨x',y'⟩ := cyl.address v d' k'
  exact ⟨x,y,sx,sy,xy,x',y',fun _ e' => both_colors (color _ _ _ (all _ e')) k' j⟩

end Coordinates

theorem uniform_pairs (t : ReadingTree τ g₀ H p K T)
    (c : Arrays.Continuous (S := S) w τ.α K d C) (fin : Finite_d (pairing π.z) w d) :
    ∃ A B J G, Coordinates (S := S) w π.k τ.α K A B ∧ UniformTails π.z w A B K τ.α d C J G := by
  obtain ⟨A,B,h⟩ := coordinates t
  obtain ⟨J,G,v⟩ := h.uniform_tails c fin
  exact ⟨A,B,J,G,h,v⟩

end Selection
end Arrays
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
