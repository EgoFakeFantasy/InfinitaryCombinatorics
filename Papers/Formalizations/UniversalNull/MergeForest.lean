import Formalizations.UniversalNull.Forest

/-! Merge comparable labels, giving priority to the first condition
when it already refines the second (also for a nonseparative order). -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

variable (hw : M.IsOmega w) (sys : System_d pairs w P X T R b D V)
    (src : Cond_order_d M T R T)
include hw sys src

theoremₛ merge_forest (hp : M.mem p D) (hq : M.mem q D)
    (comp : ∀ k, M.mem k w → ∀ x, M.mem x P → ∀ a c, Label_d M p k x a →
      Label_d M q k x c → ent a c R ∨ ent c a R) :
    ∃ r, M.mem r D ∧ ent r p V ∧ ent r q V ∧
      ∀ k x a c, Label_d M p k x a → Label_d M q k x c → ent a c R → Label_d M r k x a := by
  obtain_dep ⟨fp,i,hi,lp⟩ := (sys.2.1 p).mp hp
  obtain_dep ⟨fq,j,hj,lq⟩ := (sys.2.1 q).mp hq
  obtain_dep ⟨m,hm,im,jm⟩ := join_nat Z hw hi hj
  have l := level_mono lp im
  have l' := level_mono lq jm
  obtainₛ r,fr,read := ⟪u ∈ X ↦ d ∈ T | ∃ a c, entry_sat_l(u,a,p) ∧ entry_sat_l(u,c,q) ∧
    ((entry_sat_l(a,c,R) ∧ d = a) ∨ (¬ entry_sat_l(a,c,R) ∧ d = c))⟫ using pairs
  case total =>
    intro u hu
    obtain_dep ⟨a,_,ua⟩ := fp.2.2 u hu
    obtain_dep ⟨c,_,uc⟩ := fq.2.2 u hu
    by_cases h : ent a c R
    · exact ⟨a,a,c,ua,uc,.inl ⟨h,rfl⟩⟩
    exact ⟨c,a,c,ua,uc,.inr ⟨h,rfl⟩⟩
  case unique =>
    rintro u _ d e ⟨a,c,pa,qc,one⟩ ⟨a',c',pa',qc',two⟩
    obtain rfl := fp.1.2 u a a' pa pa'
    obtain rfl := fq.1.2 u c c' qc qc'
    rcases one with ⟨h,rfl⟩ | ⟨h,rfl⟩ <;> rcases two with ⟨g,rfl⟩ | ⟨g,rfl⟩ <;>
      first | rfl | contradiction
  case bound =>
    rintro _ _ _ ⟨a,c,pa,qc,⟨_,rfl⟩ | ⟨_,rfl⟩⟩
    · exact fp.output_mem_of_pairMember pa
    exact fq.output_mem_of_pairMember qc
  have choose k x a c d (pa : Label_d M p k x a) (qc : Label_d M q k x c) :
      Label_d M r k x d ↔ (ent a c R ∧ d = a) ∨ (¬ ent a c R ∧ d = c) := by
    obtain_dep ⟨u,key,ua⟩ := pa
    obtain_dep ⟨v,key',vc⟩ := qc
    obtain rfl := kpair_unique_l M Z.1 key key'
    constructor
    · rintro ⟨v,kv,vd⟩
      obtain rfl := kpair_unique_l M Z.1 key kv
      obtain_dep ⟨_,a',c',ua',uc',ok⟩ := (read u d).mp vd
      obtain rfl := fp.1.2 u a a' ua ua'
      obtain rfl := fq.1.2 u c c' vc uc'
      exact ok
    intro ok
    exact ⟨u,key,(read u d).mpr ⟨fp.input_mem_of_pairMember ua,a,c,ua,vc,ok⟩⟩
  have keep k x a c (pa : Label_d M p k x a) (qc : Label_d M q k x c) (ac : ent a c R) :=
    (choose k x a c a pa qc).mpr (.inl ⟨ac,rfl⟩)
  have hr : M.mem r D := by
    refine (sys.2.1 r).mpr ⟨fr,m,hm,?_,?_⟩
    · intro k hk off x hx
      have pb := l.1 k hk off x hx
      exact keep k x b b pb (l'.1 k hk off x hx) (src.refl b (label_mem Z fp pb))
    intro k hk x hx y hy ag d rd
    obtain_dep ⟨a,_,pa⟩ := lookup Z sys.1 fp hk hx
    obtain_dep ⟨c,_,qc⟩ := lookup Z sys.1 fq hk hx
    exact (choose k y a c d (l.2 k hk x hx y hy ag a pa)
      (l'.2 k hk x hx y hy ag c qc)).mpr ((choose k x a c d pa qc).mp rd)
  refine ⟨r,hr,(sys.2.2 r p).mpr ⟨hr,hp,?_⟩,(sys.2.2 r q).mpr ⟨hr,hq,?_⟩,keep⟩
  · intro k hk x hx d a rd pa
    obtain_dep ⟨c,_,qc⟩ := lookup Z sys.1 fq hk hx
    rcases (choose k x a c d pa qc).mp rd with ⟨_,rfl⟩|⟨no,rfl⟩
    · exact src.refl _ (label_mem Z fp pa)
    exact (comp k hk x hx _ _ pa qc).resolve_left no
  intro k hk x hx d c rd qc
  obtain_dep ⟨a,_,pa⟩ := lookup Z sys.1 fp hk hx
  rcases (choose k x a c d pa qc).mp rd with ⟨ac,rfl⟩|⟨_,rfl⟩
  · exact ac
  exact src.refl _ (label_mem Z fq qc)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
