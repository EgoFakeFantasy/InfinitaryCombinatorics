import Formalizations.CHBracket.FusionSuccessor

/-!
# Limits in the fusion recursion

Take the union of the coherent raw conditions. It belongs to the limit
row by the common support bound. For the order test it suffices to
compare the restrictions at every strictly smaller stage.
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

namespace Grading
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l P.z))

namespace Spine
variable {H₁ : Spine Δ G K}

structure Road (h : Spine Δ G K) (i H : S.Domain) : Prop where
  fn : S.IsSetFunction (pairing P.z) H
  dom : S.IsDomainOf (pairing P.z) i H
  atRow : ∀ j r, Entry_d S j r H → h.At j r
  runs : ∀ j k x y, S.mem j k → Entry_d S j x H → Entry_d S k y H →
    S.IsRestrictionOf (pairing P.z) x y j

namespace Road
variable (g₁ : H₁.Road i H)
include g₁

theorem has (d : P.Row j X Y) (e : Entry_d S j r H) : S.mem r X := by
  obtain ⟨X',_,t,h,_⟩ := g₁.atRow _ _ e
  exact (P.it.1.conditions.2.1.2 _ _ _ t d.1) ▸ h

theorem row (e : Entry_d S j r H) : Row_d S j r := by
  obtain ⟨X,_,t,h,_⟩ := g₁.atRow _ _ e
  obtain ⟨Y,v⟩ := (P.it.1.relations.2.2 j).mp ((P.it.1.conditions.2.2 j).mpr ⟨X,t⟩)
  exact (P.it.1.stages _ _ _ t v).rows _ h

theorem within (e : Entry_d S j r H) : Within_d (S := S) K r := by
  obtain ⟨_,_,_,_,h,_⟩ := g₁.atRow _ _ e
  exact h

theorem limit (c₀ : P.Row i B R)
    (f₀ : S.IsRestrictionOf I D P.F i) (v₀ : S.IsRestrictionOf I V P.G i)
    (lim : Row_limit_d I true P.ω i D V i B R) :
    ∃ r, H₁.At i r ∧ ∀ j x, Entry_d S j x H → S.IsRestrictionOf I x r j := by
  have oi := P.it.1.conditions.1.mem (P.index c₀)
  obtain ⟨r,d,k₀,res⟩ := unite_rows P.z oi lim.sup g₁.fn g₁.dom
    (fun e => g₁.row e) g₁.runs (fun _ _ e => g₁.within e)
  have hr : S.mem r B := by
    refine (lim.conditions r).mpr ⟨d,countable P.z H₁.small k₀,?_⟩
    intro j X e
    obtain ⟨ji,v⟩ := (f₀.2 _ _).mp e
    obtain ⟨x,t⟩ := (g₁.dom _).mp ji
    obtain ⟨Y,y⟩ := (P.it.1.relations.2.2 j).mp (P.it.1.conditions.1.transitive _ (P.index c₀) _ ji)
    exact ⟨x,g₁.has (show P.Row j X Y from ⟨v,y⟩) t,res _ _ t⟩
  obtain ⟨a,_,ca⟩ := Δ.name c₀ hr
  refine ⟨r,⟨B,a,c₀.1,hr,k₀,ca,?_⟩,res⟩
  intro n hn p hp np
  obtain ⟨p',m,cp⟩ := Δ.code.onto p hp
  obtain ⟨x,hx,xp⟩ := (final_link c₀ Δ.last).restrict _ m
  obtain ⟨b,lb,cb⟩ := Δ.name c₀ hx
  refine ⟨b,lb.1,Δ.cut_at c₀ hx cb cp xp,?_,?_⟩
  · apply (Δ.code.read_order (P.stable Δ.last).1.order ca cb).mpr
    refine compare_limit Δ.last c₀ v₀ lim hr hx ?_
    intro j ji u v ur vx
    obtain ⟨t,e⟩ := (g₁.dom _).mp ji
    obtain rfl := (res _ _ e).eq P.z.1 ur
    obtain ⟨_,y,_,_,_,cy,l⟩ := g₁.atRow _ _ e
    obtain ⟨z,_,pz,yz,_⟩ := l _ hn _ hp np
    obtain ⟨X,Y,c⟩ := P.initial Δ.last (Blend.bound c₀ _ ji)
    obtain ⟨w,hw,wp⟩ := (final_link c Δ.last).restrict _ m
    obtain rfl := (xp.trans wp (oi.transitive.memberSubset ji)).eq P.z.1 vx
    obtain ⟨v',_,cv⟩ := Δ.name c hw
    obtain rfl := π.unique pz (Δ.cut_at c hw cv cp wp)
    exact (Δ.code.read_order (P.stable Δ.last).1.order cy cv).mp yz
  intro j _ s'
  have sc := (next_index P.z.1 oi).mp s'
  obtain ⟨x,hx,jx⟩ := (lim.sup _).mp sc.predecessor_mem
  have xj := (sc _).mp hx
  have jj : S.mem j j := xj.elim (fun z => (oi.mem sc.predecessor_mem).transitive _ z _ jx)
    (fun z => (z _).mp jx)
  exact (KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l P.z)) j jj).elim

end Road
end Spine
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
