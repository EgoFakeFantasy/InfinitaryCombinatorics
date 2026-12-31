import MathiasChildren
import MathiasReal

/-! One-step rejection for arbitrary internal tests. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Mathias
variable {ω top w z₀ o e N θ U Q O I z d l h g c κ A L B S D V T X Y R E J F K H G i j k m n a b s x y p q r u v f t P W γ δ α : M.Domain}

/-- The least new point of a stem determines which accepting
condition it extends. An extra point first makes this minimum exist. -/
theoremₛ accept_diagonal (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (hq : M.mem q A) (qs : KPair_d M q s c)
    (next : ∀ n, M.mem n c → ∃ b, Child_d M A T D s n b ∧
      ∀ m, M.mem m c → M.mem n m → M.mem m b) :
    Accept_d M A T D q := by
  have trans := (order_top Z hw pos).1.2
  have pool := components Z pos qs hq
  intro r hr rq
  obtain_dep ⟨u,y,ru,old⟩ := (pos.1 r).mp hr
  obtain_dep ⟨o,_,ho⟩ := hw.1.1
  obtain_dep ⟨m,my,_⟩ := old.2.2.2.1 o ho
  have mc := (below_parts Z pos qs ru rq).2.1 m my
  obtain_dep ⟨p,t,e,hp,pr,pt,mt⟩ := append_point Z hw pos hr ru old my
  have pq := trans p r q hp hr hq pr rq
  obtain ⟨st,ec,more⟩ := below_parts Z pos qs pt pq
  obtain_dep ⟨X,cut⟩ := KP.intersection_exists_d kp t c
  obtain_dep ⟨n,hx,minimal⟩ := KP.mem_minimal_exists_d kp ⟨m,(cut m).mpr ⟨mt,mc⟩⟩
  obtain ⟨nt,nc⟩ := (cut n).mp hx
  obtain_dep ⟨b,⟨v,z,ins,hz,zv,accept⟩,tail⟩ := next n nc
  have pz : Entry_d M p z T := by
    refine (pos.2.2.1 p z).mpr ⟨hp,hz,t,e,v,b,pt,zv,?_,?_,?_⟩
    · intro x hv
      rcases (ins x).mp hv with xs | rfl
      · exact st x xs
      exact nt
    · intro x xe
      exact tail x (ec x xe) ((components Z pos pt hp).2.2.2.2 n nt x xe)
    intro x xt
    rcases more x xt with xs | xc
    · exact .inl ((ins x).mpr (.inl xs))
    rcases (hw.isOrdinal kp).wellOrder.linear.compare n (pool.2.1 n nc)
        x (pool.2.1 x xc) with eq | nx | xn
    · exact .inl ((ins x).mpr (.inr (Z.1.eq_of_same_members n x eq).symm))
    · exact .inr (tail x xc nx)
    exact (minimal x ((cut x).mpr ⟨xt,xc⟩) xn).elim
  obtain_dep ⟨w,hw',wp,hit⟩ := accept p hp pz
  exact ⟨w,hw',trans w p r hw' hp hr wp pr,hit⟩

theorem reject_sub (no : Reject_d M A T D s a) (ca : M.MemberSubset c a) :
    Reject_d M A T D s c := by
  rintro ⟨b,p,bc,h⟩
  exact no ⟨b,p,fun x hx => ca x (bc x hx),h⟩

theorem stable_sub (ok : Stable_d M A T D s a) (ca : M.MemberSubset c a) :
    Stable_d M A T D s c := by
  refine ⟨reject_sub ok.1 ca,?_⟩
  rintro ⟨n,nc,b,bc,h⟩
  exact ok.2 ⟨n,ca n nc,b,fun x hx => ca x (bc x hx),h⟩

/-- If the stem cannot accept after pure refinement, shrink the
reservoir so that no immediate extension can accept either. -/
theoremₛ reject_next (hw : M.IsOmega ω) (pos : Poset_d pairs ω A T top)
    (pool : StemPool_d pairs ω s a) (no : Reject_d M A T D s a) :
    ∃ c, M.MemberSubset c a ∧ Full_d M ω c ∧ Stable_d M A T D s c := by
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨c,ca,big,next⟩ := child_sequence Z hw pos pool (D := D) (by
    intro b ba inf
    apply Classical.byContradiction
    exact fun none => bad ⟨b,ba,inf,reject_sub no ba,none⟩)
  obtain_dep ⟨q,qs⟩ := (pairs).total s c
  have hq := (pos.1 q).mpr ⟨s,c,qs,shrink Z pool ca big⟩
  exact no ⟨c,q,ca,hq,qs,accept_diagonal Z hw pos hq qs next⟩

end Mathias

end InfinitaryCombinatorics.CountableSupport
