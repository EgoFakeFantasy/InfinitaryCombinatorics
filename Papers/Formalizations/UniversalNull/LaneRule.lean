import Formalizations.UniversalNull.LaneStream

/-! On each pair of N-bit input cylinders the same two prefix
replacements work on all continuations. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {a' b' x' y' i' j' u' v' : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)

theoremₛ unary_rule (hw : M.IsOmega w) (py : pow P w) (hN : M.mem N w) (kn : M.mem k N)
    (ua : Unary_d pairs w k t a) :
    ∃ i, M.mem i w ∧ M.MemberSubset i N ∧
      (∀ x, CantorMass.Agree_d M N a x → ∃ u, M.mem u P ∧ Unary_d pairs w k u x) ∧
      ∀ x u, Unary_d pairs w k u x → Attach_d pairs w i a u x := by
  obtain_dep ⟨i,hi,si,ta⟩ := ua
  have sub : M.MemberSubset i N := by
    intro v hv
    rcases (si v).mp hv with vk | eq
    · exact ((hw.isOrdinal kp).mem hN).transitive k kn v vk
    exact (Z.1.eq_of_same_members v k eq).symm ▸ kn
  refine ⟨i,hi,sub,?_,?_⟩
  · intro x ax
    obtain_dep ⟨u,hu,ux⟩ := strip Z hw py (link ta.1 (trim sub ax))
    exact ⟨u,hu,i,hi,si,ux⟩
  rintro x u ⟨j,_,sj,ux⟩
  have eq := Z.1.eq_of_same_members i j (fun v => (si v).trans (sj v).symm)
  subst j
  exact ⟨link (flip ta.1) ux.1,ux.2⟩

include hw py hN pieces in
theoremₛ stream_rule (one : Stream_d pairs w P N f a x b y) :
    ∃ i j l m, M.mem i w ∧ M.mem j w ∧ M.mem l w ∧ M.mem m w ∧
      M.MemberSubset i N ∧ M.MemberSubset j N ∧ M.MemberSubset l N ∧ M.MemberSubset m N ∧
      ∀ a' x' b' y', M.mem x' P → M.mem b' P → CantorMass.Agree_d M N a a' → CantorMass.Agree_d M N x x' →
        Stream_d pairs w P N f a' x' b' y' →
        Replaces_d pairs w P i a j b a' b' ∧ Replaces_d pairs w P l x m y x' y' := by
  rcases one with ⟨full,rfl,rfl⟩ | ⟨k,kn,h,hn,t,_,ka,hb,xy⟩
  · refine ⟨N,N,N,N,hN,hN,hN,hN,fun _ v => v,fun _ v => v,fun _ v => v,fun _ v => v,?_⟩
    intro a' x' b' y' _ _ aa xx two
    rcases two with ⟨_,rfl,rfl⟩ | ⟨k,kn,_,_,_,_,ka,_⟩
    · obtain_dep ⟨u,hu,ua⟩ := strip Z hw py aa
      obtain_dep ⟨v,hv,vx⟩ := strip Z hw py xx
      exact ⟨⟨u,hu,ua,ua⟩,⟨v,hv,vx,vx⟩⟩
    exact ((unary_read Z ka).2 ((aa k kn).mp (full k kn))).elim
  obtain_dep ⟨i,hi,ins,make,left⟩ := unary_rule Z hw py hN kn ka
  obtain_dep ⟨j,hj,jns,_,right⟩ := unary_rule Z hw py hN hn hb
  obtain_dep ⟨l,ln,m,mn,_,rule⟩ := (pieces.2 k x h y xy).2 kn
  have wo := hw.isOrdinal kp
  have nw := wo.transitive.memberSubset hN
  have ls := (wo.mem hN).transitive.memberSubset ln
  have ms := (wo.mem hN).transitive.memberSubset mn
  refine ⟨i,j,l,m,hi,hj,nw l ln,nw m mn,ins,jns,ls,ms,?_⟩
  intro a' x' b' y' xp hb' aa xx two
  obtain_dep ⟨u,hu,ka'⟩ := make a' aa
  obtain_dep ⟨b₀,hb₀,hb₀'⟩ := unary_make Z hw py (nw h hn) u
  obtain_dep ⟨v,hv,vx⟩ := strip Z hw py (trim ls xx)
  obtain_dep ⟨y₀,hy₀,vy⟩ := attach Z hw py (nw m mn) y v
  have p := rule x' xp y₀ hy₀ ⟨v,hv,vx,vy⟩
  obtain ⟨rfl,rfl⟩ := stream_unique Z hw py hN pieces hb' hb₀ two
    (.inr ⟨k,kn,h,hn,u,hu,ka',hb₀',p⟩)
  exact ⟨⟨u,hu,left _ _ ka',right _ _ hb₀'⟩,⟨v,hv,vx,vy⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
