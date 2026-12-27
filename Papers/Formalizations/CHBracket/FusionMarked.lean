import Formalizations.CHBracket.FusionSample

/-!
# The marked successor in the fusion recursion

The raw guard can be read using any pair of representatives. Thus
uniformization does not affect the levels that the branch must preserve.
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
namespace Sampling
variable {H₁ : Spine Δ G K} (l₀ : Slice Δ i j) (h : H₁.Sampling j l₀.X H)
include h

theorem stays (ei : S.mem i E)
    (na : Entry_d S n a H) (ca : Entry_d S a x F) (px : π.Cut j p x)
    (u : H₁.grading.Stays G i m n p) : l₀.tr.Stays H n m a := by
  intro n' r nn' nr
  obtain ⟨q,y,nq,cy,qy⟩ := h.read nr
  have k := u n' (h.fn.input_mem_of_pairMember nr) nn' q
    (H₁.fn.output_mem_of_pairMember nq) nq
  exact l₀.read_guard (h.fn.output_mem_of_pairMember na)
    (h.fn.output_mem_of_pairMember nr) ca cy ((H₁.marked ei l₀.succ px qy).mp k)

theorem stable (ei : S.mem i E) : l₀.tr.Stable P.ω H := by
  intro m hm
  obtain ⟨n,_,p,_,np,u⟩ := H₁.stable.2 _ ei _ hm
  obtain ⟨a,x,na,ca,px⟩ := h.lookup np
  exact ⟨n,a,na,h.stays l₀ ei na ca px u⟩

theorem marked_bound (ei : S.mem i E)
    (hy : S.mem y l₀.B) (cy : Entry_d S y b F) (l : H₁.BoundAt i b) :
    ∃ r a, S.mem r l₀.X ∧ S.IsRestrictionOf I y r i ∧
      Entry_d S r a F ∧ H₁.BoundAt j a := by
  obtain ⟨r,hr,yr,low,keep⟩ := l₀.tr.sacks_bound l₀.sacks P.hw
    (h.below l₀.jk l₀.succ l₀.before l₀.after l₀.tr hy cy l) (h.stable l₀ ei)
  obtain ⟨a,_,ca⟩ := l₀.name hr
  refine ⟨r,a,hr,yr,ca,?_⟩
  intro n _ p _ np
  obtain ⟨t,x,nt,ct,px⟩ := h.lookup np
  refine ⟨x,px.1.1,px,(l₀.read_order hr (h.fn.output_mem_of_pairMember nt) ca ct).mpr
    (low _ _ nt),?_⟩
  intro i' _ sc m hm u
  have o := π.ord.mem l₀.jk
  obtain rfl := Structure.SuccessorOf.predecessor_eq P.z.1
    (o.mem l₀.succ.predecessor_mem) l₀.succ ((next_index P.z.1 o).mp sc)
  exact l₀.guard_in (π.ord.transitive _ H₁.wk _ hm) ct ca
    (keep _ _ _ nt (h.stays l₀ ei nt ct px u))

end Sampling
end Spine
end Grading
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
