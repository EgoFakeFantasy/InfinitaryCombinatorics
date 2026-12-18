import CategorySchedule

/-! A fixed family of meager sets with two real parameters, a pattern and an endpoint function. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace BaireCategory
variable {w θ U Q O I N z d l h g c κ A C L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f e t P W γ δ α : M.Domain}

section
variable (M : Structure.{u})

/-- An initial s followed, up to position b, by the digits of p. -/
set_predicate Follows_d / follows_m (s p b x) in M :=
  ⟪s ⊆ x ∧ ∀ i ∈ b, ∀ a, entry_sat_l(i,a,p) →
      entry_sat_l(i,a,x) ∨ ∃ y, entry_sat_l(i,y,s)⟫

set_predicate Trial_d / trial_m (w J p g k x) in M :=
  ⟪∃ n ∈ w, k ∈ n ∧ ∃ s b, entry_sat_l(n,s,J) ∧ entry_sat_l(n,b,g) ∧ Follows_d(s,p,b,x)⟫

/-- The exceptional reals have a last successful trial, or no successes. -/
set_predicate Exceptions_d / exceptions_m (w N J p g X) in M :=
  ⟪∀ x, x ∈ X ↔ x ∈ N ∧ ¬ (∀ k ∈ w, Trial_d(w,J,p,g,k,x))⟫
end

theoremₛ follow_word (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (fp : M.IsSetFunctionFromTo pairs p w w) (hs : M.mem s S) (hb : M.mem b w) :
    ∃ r, M.mem r S ∧ Follows_d M s p b r := by
  obtainₛ u,cut := ⟪p ↾ b⟫ using pairs
  have fu := cut.isSetFunctionFromTo fp ((hw.isOrdinal kp).transitive.memberSubset hb)
  obtain_dep ⟨r,hr,copy⟩ := splice Z hw space hs ((space u).mpr ⟨b,hb,fu⟩)
  exact ⟨r,hr,copy.1,fun i hi a ia => copy.2.2 i a ((cut.2 i a).mpr ⟨hi,ia⟩)⟩

theoremₛ exceptional_member (hw : M.IsOmega w) (space : Fseq_space_d pairs w w S)
    (plan : Schedule pairs w S J) (fp : M.IsSetFunctionFromTo pairs p w w)
    (fg : M.IsSetFunctionFromTo pairs g w w) (test : Exceptions_d M w N J p g X) :
    Member_d M w S N X := by
  obtainₛ W,prod := ⟪w × S⟫ using pairs
  obtainₛ R,mem := ⟪v ∈ W | ∃ k r, kpair_sat_l(v,k,r) ∧ trial_sat_l(w,J,p,g,k,r)⟫
  refine ⟨fun x hx => ((test x).mp hx).1,R,?_,?_⟩
  · intro k hk s hs
    obtain_dep ⟨n,hn,kn,ns⟩ := plan.2 s hs k hk
    obtain_dep ⟨b,hb,nb⟩ := fg.2.2 n hn
    obtain_dep ⟨r,hr,follow⟩ := follow_word Z hw space fp hs hb
    obtain_dep ⟨v,vr⟩ := (pairs).total k r
    exact ⟨r,hr,follow.1,v,vr,(mem v).mpr
      ⟨(prod v).mpr ⟨k,hk,r,hr,vr⟩,k,r,vr,n,hn,kn,s,b,ns,nb,follow⟩⟩
  intro x hx all
  apply ((test x).mp hx).2
  intro k hk
  obtain_dep ⟨r,_,⟨v,vr,hv⟩,rx⟩ := all k hk
  obtain_dep ⟨_,l,t,vt,n,hn,kn,s,b,ns,nb,sr,law⟩ := (mem v).mp hv
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M vr vt
  exact ⟨n,hn,kn,s,b,ns,nb,fun v hv => rx v (sr v hv),
    fun i hi a ia => (law i hi a ia).imp_left (entry_le rx)⟩

theoremₛ exceptional_set (hw : M.IsOmega w) (space : Space_d pairs w S N)
    (plan : Schedule pairs w S J) (hp : M.mem p N) (hg : M.mem g N) :
    ∃ X, Member_d M w S N X ∧ Exceptions_d M w N J p g X := by
  obtainₛ X,test := ⟪x ∈ N | ¬ (∀ k ∈ w, trial_sat_l(w,J,p,g,k,x))⟫
  exact ⟨X,exceptional_member Z hw space.1 plan ((space.2 p).mp hp) ((space.2 g).mp hg) test,test⟩

/-- The entry word t is allowed to use p where it extends s. -/
theoremₛ follows_entrance (ft : M.IsSetFunctionFromTo pairs t n w)
    (st : M.MemberSubset s t) (agree : ∀ v, M.mem v t → M.mem v s ∨ M.mem v p)
    (length : M.MemberSubset n b) (hit : Follows_d M s p b x) : M.MemberSubset t x := by
  intro v hv
  rcases agree v hv with vs | vp
  · exact hit.1 v vs
  obtain_dep ⟨i,a,va⟩ := ft.1.1 v hv
  have ia : Entry_d M i a t := ⟨v,va,hv⟩
  rcases hit.2 i (length i (ft.input_mem_of_pairMember ia)) a ⟨v,va,vp⟩ with h | ⟨y,iy⟩
  · obtain_dep ⟨z,za,zx⟩ := h
    exact kpair_unique_l M Z.1 za va ▸ zx
  have eq := ft.1.2 i y a (entry_le st iy) ia
  subst y
  obtain_dep ⟨z,za,zs⟩ := iy
  exact hit.1 v (kpair_unique_l M Z.1 za va ▸ zs)

end BaireCategory

end InfinitaryCombinatorics.CountableSupport
