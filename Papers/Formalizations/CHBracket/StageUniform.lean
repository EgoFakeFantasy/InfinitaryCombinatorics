import Formalizations.CHBracket.StageFinal
import Formalizations.CHBracket.StageThreshold

/-!
# A single readout for an interpreted chain

First localize each assertion of eventual preservation, then localize the
existence of such a threshold simultaneously over every coordinate and grade.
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
variable {C P₀ P₁ D₁ T₁ H₁ L₁ H₂ V₁ Y₁ F₁ Z₁ c₀ d₀ a₀ b₀ x₀ y₀ t₀ l₀ : S.Domain}
namespace ReadingRows
variable {g₀ : Grades π w}
variable {G₀' : S.Domain → Prop}

namespace RootFilter
variable (f₀ : RootFilter π α G₀')
variable (u₀ : Chain g₀ α G₀' F)
include f₀ u₀

theorem uniform_total :
    ∃ d, G₀' d ∧ ∀ a, Subroot π α d a → ∀ n, S.mem n w →
      ∃ b p, Subroot π α a b ∧ Label π α F n p b := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  obtainₛ D,e := ⟪a ∈ B | ∃ n ∈ w, ¬ ∃ b ∈ B, stageSubroot_sat_l(k,B,R,L,α,a,b) ∧
    ∃ p ∈ B, stageLabel_sat_l(k,B,R,L,α,F,n,p,b)⟫
  obtain ⟨d,h,v⟩ := f₀.avoid (D := D) (by
    intro a u l
    obtain ⟨_,n,hn,x⟩ := (e _).mp l
    obtain ⟨p,c,g,t⟩ := u₀.total _ hn
    obtain ⟨b,_,ab,cb⟩ := f₀.pair _ _ u g
    exact x ⟨b,ab.1.1,ab,p,t.2.1,label_down π t cb⟩)
  refine ⟨d,h,?_⟩
  intro a da n hn
  by_contra eq
  refine v _ da ((e _).mpr ⟨da.1.1,n,hn,?_⟩)
  rintro ⟨b,_,ab,p,_,t⟩
  exact eq ⟨b,p,ab,t⟩

theorem uniform_descend :
    ∃ d, G₀' d ∧ ∀ a, Subroot π α d a → ∀ n j p q, S.mem n w → S.mem j w → S.mem n j →
      Label π α F n p a → Label π α F j q a → Improves π α a p q := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  obtainₛ D,e := ⟪a ∈ B | ∃ n ∈ w, ∃ j ∈ w, n ∈ j ∧ ∃ p ∈ B, ∃ q ∈ B,
    stageLabel_sat_l(k,B,R,L,α,F,n,p,a) ∧ stageLabel_sat_l(k,B,R,L,α,F,j,q,a) ∧
    ¬ stageImprove_sat_l(k,B,R,L,α,a,p,q)⟫
  obtain ⟨d,h,v⟩ := f₀.avoid (D := D) (by
    intro a u l
    obtain ⟨_,n,hn,j,hj,nj,p,hp,q,_,t,y,x⟩ := (e _).mp l
    have b := u₀.descends _ _ hn hj nj _ _ ⟨a,u,t⟩ ⟨a,u,y⟩
    obtain ⟨c,r,_,ac,o,m⟩ := f₀.restrict_below u hp b
    exact x ⟨c,ac.1.1,ac,r,(π.rebase_le o.1).1,o,m⟩)
  refine ⟨d,h,?_⟩
  intro a da n j p q hn hj nj t y
  by_contra x
  exact v _ da ((e _).mpr ⟨da.1.1,n,hn,j,hj,nj,p,t.2.1,q,y.2.1,t,y,x⟩)

theorem uniform_stable :
    ∃ d, G₀' d ∧ ∀ a, Subroot π α d a → ∀ i, g₀.Active i → ¬ S.mem i α → ∀ m, S.mem m w →
      ∃ b n, Subroot π α a b ∧ S.mem n w ∧ Settles g₀ α F i m b n := by
  have zf' := ZFC.models_zf_l π.z
  let k := π.k
  let B := π.B
  let R := π.R
  let L := π.L
  let N := g₀.N
  let E := g₀.E
  obtainₛ D,e := ⟪a ∈ B | ∃ i ∈ E, ¬ i ∈ α ∧ ∃ m ∈ w, ¬ ∃ b ∈ B,
    stageSubroot_sat_l(k,B,R,L,α,a,b) ∧ ∃ n ∈ w, stageSettles_sat_l(k,w,B,R,L,N,α,F,i,m,b,n)⟫
  obtain ⟨d,h,v⟩ := f₀.avoid (D := D) (by
    intro a u l
    obtain ⟨_,i,ei,ia,m,hm,x⟩ := (e _).mp l
    obtain ⟨n,hn,t⟩ := u₀.steady _ ei ia _ hm
    obtain ⟨c,g,y⟩ := f₀.uniform_final ei ia hm t
    obtain ⟨b,_,ab,cb⟩ := f₀.pair _ _ u g
    exact x ⟨b,ab.1.1,ab,n,hn,settles_down g₀ (f₀.has _ g) y cb (fun _ e => e)⟩)
  refine ⟨d,h,?_⟩
  intro a da i ei ia m hm
  by_contra eq
  refine v _ da ((e _).mpr ⟨da.1.1,i,ei,ia,m,hm,?_⟩)
  rintro ⟨b,_,ab,n,hn,t⟩
  exact eq ⟨b,n,ab,hn,t⟩

theorem readout : ∃ d, G₀' d ∧ Readout g₀ α F d := by
  obtain ⟨a,u,x⟩ := f₀.uniform_total u₀
  obtain ⟨b,v,y⟩ := f₀.uniform_descend u₀
  obtain ⟨c,t,z⟩ := f₀.uniform_stable u₀
  obtain ⟨r,g,ar,br⟩ := f₀.pair _ _ u v
  obtain ⟨d,h,rd,cd⟩ := f₀.pair _ _ g t
  have e {x} (m : Subroot π α d x) := sub_trans π (f₀.has _ g) rd m
  exact ⟨d,h,u₀.hw,f₀.ak,rd.1,
    fun _ m => x _ (sub_trans π (f₀.has _ u) ar (e m)),
    fun _ m => y _ (sub_trans π (f₀.has _ v) br (e m)),
    fun _ m => z _ (sub_trans π (f₀.has _ t) cd m)⟩

end RootFilter
end ReadingRows
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
