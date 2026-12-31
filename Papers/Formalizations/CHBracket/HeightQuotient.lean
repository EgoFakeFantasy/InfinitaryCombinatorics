import Formalizations.CHBracket.HeightBarrier

/-!
# Escaping a tall condition in the quotient

The ground filter is used twice. Its first meeting supplies one
uniform height. Its second meeting can depend on the opponent.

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

variable {G'₀ : S.Domain → Prop}

theorem quotient (f₀ : RootFilter π i G'₀)
    (h : Barrier_d (S := S) π.k w π.B π.R π.L E H)
    (ei : S.mem i E) (jk : S.mem j π.k) (sc : S.SuccessorOf j i)
    (hq : InTail π i G'₀ q) :
    ∃ n, S.mem n w ∧ ∀ t, π.Level j t → Cell_d (S := S) H i n t t →
      ∃ s, InTail π i G'₀ s ∧ π.Le s q ∧ π.Apart s t := by
  obtain ⟨hq,x,gx,qx⟩ := hq
  obtain ⟨p,qp⟩ := π.cut (.inr jk) hq
  have px := π.past (.inr jk) (.inr sc.predecessor_mem) hq qp qx
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  obtainₛ X, read := ⟪b ∈ B | ∃ n ∈ w, ∀ t ∈ B, level_sat_l(k,B,L,j,t) → cell_sat_l(H,i,n,t,t) →
    ∀ d ∈ B, level_sat_l(k,B,L,i,d) → rd_entry0_sat_l(d,b,R) →
      heightEscape_sat_l(k,B,R,L,i,j,p,t,d)⟫
  obtain ⟨b,gb,mb⟩ := f₀.meets x gx X (by
    intro a la
    obtain ⟨n,hn,b,hb,lb,ba,u⟩ := h _ ei _ jk ((next_index π.z.1 (π.ord.mem jk)).mpr sc)
      _ qp.1.1 qp.1 _ px.1.1 px _ la.1.1 la.1 la.2
    exact ⟨b,⟨lb,ba⟩,(read _).mpr ⟨hb,n,hn,u⟩⟩)
  obtain ⟨_,n,hn,u⟩ := (read _).mp mb
  refine ⟨n,hn,?_⟩
  intro t lt ht
  obtainₛ Y, hit := ⟪c ∈ B | ∃ v ∈ B,
    refinesRows_sat_l(k,B,R,L,i,j,c,p,v) ∧ disjointRows_sat_l(B,R,v,t)⟫
  obtain ⟨c,gc,mc⟩ := f₀.meets b gb Y (by
    intro d ld
    obtain ⟨c,hc,lc,cd,y⟩ := u _ lt.1 lt ht _ ld.1.1 ld.1 ld.2
    exact ⟨c,⟨lc,cd⟩,(hit _).mpr ⟨hc,y⟩⟩)
  obtain ⟨_,v,hv,⟨lv,vc,vp⟩,ap⟩ := (hit _).mp mc
  obtain ⟨s,m,sv⟩ := π.extend (.inr jk) hq qp lv vp
  exact ⟨s,⟨m.1,c,gc,π.compose (.inr jk) (.inr sc.predecessor_mem) m.1 sv vc⟩,m.2.1,
    fun _ hy ys yt => ap _ hy (π.trans hy m.1 hv ys sv.2.1) yt⟩


/-- Data needed to escape one sufficiently deep branch in the actual tail. -/
structure Control (τ : TailSystem π) (g₀ : Grades π w) (j H : S.Domain) : Prop where
  index : S.mem j π.k
  succ : S.SuccessorOf j τ.α
  rules : Rules_d (S := S) w π.B π.R g₀.E g₀.M H
  escape : ∀ q, S.mem q τ.Q → ∃ n, S.mem n w ∧
    ∀ t, π.Level j t → Cell_d (S := S) H τ.α n t t →
      ∃ s, S.mem s τ.Q ∧ π.Le s q ∧ π.Apart s t

end Heights
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
