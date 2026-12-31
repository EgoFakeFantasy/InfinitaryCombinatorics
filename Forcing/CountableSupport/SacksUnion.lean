import SacksMenu
import BinaryGraft

/-! A uniform answer below every cone of a Sacks front. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Sacks
open BinaryTree RowQuotient YesMetaZFC.SetTheory.Descriptive
variable {w A T B S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W K V R G U : M.Domain}
local_alias "poset" => BinaryTree.Order pairs w B S A T false

variable (M : Structure.{u}) in
set_predicate DenseBit_d / denseBit_m (A T H x q) in M :=
  ⟪∀ v ∈ A, entry_sat_l(v,q,T) → ∃ u ∈ A, entry_sat_l(u,v,T) ∧ entry_sat_l(x,u,H)⟫

/-- Amalgamate independent subtrees below one level by taking
their union. This uses the full Sacks order: no synchronization
of the choices in distinct cones is required. -/
theoremₛ combine (hw : M.IsOmega w) (pos : poset) (bits : Bits M w A T H K)
    (hp : M.mem p A) (hm : M.mem m w)
    (ok : ∀ s, M.mem s p → M.IsSequenceOfLength pairs s m → Offers_d M w A H p s X)
    (hi : M.mem i w) :
    ∃ q, M.mem q A ∧ Keeps_d pairs m p q ∧
      ∀ x, M.mem x i → M.mem x X → DenseBit_d M A T H x q := by
  obtain_dep ⟨f,total,unique,pick⟩ := choices Z ok hi
  obtainₛ q,law := ⟪t ∈ p | ∃ s r, entry_sat_l(s,r,f) ∧ t ∈ r⟫
  have sub : M.MemberSubset q p := fun t ht => ((law t).mp ht).1
  have inc {s r} (sr : Entry_d M s r f) : M.MemberSubset r q := fun t ht =>
    (law t).mpr ⟨(pick s r sr).2.2.2.1 t ht,s,r,sr,ht⟩
  have h := ((pos.cond p).mp hp).1
  have nodes := h.2.2.1.1
  have keep : Keeps_d pairs m p q := by
    refine ⟨sub,fun t ht lt => ?_⟩
    obtain_dep ⟨r,tr⟩ := total t ht lt
    exact inc tr t (pick t r tr).2.2.2.2.1
  have down : ∀ t, M.mem t q → ∀ y, M.mem y S → M.MemberSubset y t → M.mem y q := by
    intro t ht y hy yt
    obtain_dep ⟨_,s,r,sr,hr⟩ := (law t).mp ht
    exact inc sr y (((pos.cond r).mp (pick s r sr).2.2.1).1.2.2.1.2 t hr y hy yt)
  have perfect : Perfect_d pairs w B S q := by
    obtain_dep ⟨z,hz,empty⟩ := h.2.2.2.1
    obtain_dep ⟨a,ha,la,_⟩ := through Z hw h hz hm
    have zq := down a (keep.2 a ha la) z (nodes z hz) (fun x hx => (empty x hx).elim)
    refine ⟨h.1,h.2.1,⟨Miller.go sub nodes,down⟩,⟨z,zq,empty⟩,?_⟩
    intro t ht
    obtain_dep ⟨_,s,r,sr,hr⟩ := (law t).mp ht
    obtain_dep ⟨u,hu,tu,split⟩ :=
      ((pos.cond r).mp (pick s r sr).2.2.1).1.2.2.2.2 t hr
    refine ⟨u,inc sr u hu,tu,fun b hb => ?_⟩
    obtain_dep ⟨v,hv,e⟩ := split b hb
    exact ⟨v,inc sr v hv,e⟩
  have above {s r} (sr : Entry_d M s r f) : BinaryTree.Above_d M s q r := by
    intro t ht st
    obtain_dep ⟨tp,a,u,au,tu⟩ := (law t).mp ht
    obtain ⟨sp,ls,_⟩ := pick s r sr
    obtain ⟨ap,la,_,_,_,cone,_⟩ := pick a u au
    have eq : s = a := by
      rcases cone t tu with ta | at'
      · exact same_height Z hw h.2.1 (nodes s sp) (nodes a ap) ls la (Miller.go st ta)
      exact same_on_cone Z hw h.2.1 (nodes s sp) (nodes a ap) ls la
        (comparable Z hw h.2.1 (nodes s sp) (nodes a ap) (nodes t tp) st at')
    subst a
    exact unique s u r au sr ▸ tu
  refine ⟨q,(pos.cond q).mpr ⟨perfect,fun e => (Bool.noConfusion e)⟩,keep,?_⟩
  intro x xi xx v hv vq
  have vh := ((pos.cond v).mp hv).1
  obtain_dep ⟨z,hz,_⟩ := vh.2.2.2.1
  obtain_dep ⟨s,hs,ls,_⟩ := through Z hw vh hz hm
  have vq' := ((pos.edge v q).mp vq).2.2
  obtain_dep ⟨r,sr⟩ := total s (sub s (vq' s hs)) ls
  obtain ⟨_,_,hr,_,_,_,hit⟩ := pick s r sr
  obtain_dep ⟨u,hu,ur⟩ := covered Z hw pos hv hr hs (fun t ht => above sr t (vq' t ht))
  exact ⟨u,hu.1,hu.2.2,(bits.down r u hr hu.1 ur x).1 (hit x xi xx)⟩

end Sacks
end InfinitaryCombinatorics.CountableSupport
