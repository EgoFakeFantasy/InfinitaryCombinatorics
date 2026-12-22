import Formalizations.UniversalNull.PrefixRefine

/-! Closure of the entire family of spatial maps under composition.
Refine both rules at a common middle depth before joining the tails. -/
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

theoremₛ point_domain (prod : M.IsCartesianProduct pairs X w P)
    (fp : Pieces_d pairs w P X N f) (xy : Point_d M f k x l y) :
    M.mem k w ∧ M.mem x P ∧ M.mem l w ∧ M.mem y P := by
  obtain_dep ⟨r,s,rx,sy,rs⟩ := xy
  obtain_dep ⟨k',hk,u,hu,ru⟩ := (prod r).mp (fp.1.1.1.input_mem_of_pairMember rs)
  obtain_dep ⟨l',hl,v,hv,sv⟩ := (prod s).mp (fp.1.1.1.output_mem_of_pairMember rs)
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M rx ru
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M sy sv
  exact ⟨hk,hu,hl,hv⟩

theoremₛ spatial_comp (prod : M.IsCartesianProduct pairs X w P)
    (fp : M.IsSetBijectionFromTo pairs f X X) (gp : M.IsSetBijectionFromTo pairs g X X) :
    ∃ h, M.IsSetBijectionFromTo pairs h X X ∧
      ∀ k x l y, Point_d M h k x l y ↔ ∃ i a, Point_d M f k x i a ∧ Point_d M g i a l y := by
  obtainₛ h,fn,read := ⟪r ∈ X ↦ s ∈ X | ∃ t, entry_sat_l(r,t,f) ∧ entry_sat_l(t,s,g)⟫ using pairs
  case total =>
    intro r hr
    obtain_dep ⟨t,ht,rt⟩ := fp.1.1.2.2 r hr
    obtain_dep ⟨s,_,ts⟩ := gp.1.1.2.2 t ht
    exact ⟨s,t,rt,ts⟩
  case unique =>
    rintro r _ s u ⟨t,rt,ts⟩ ⟨v,rv,vu⟩
    exact gp.1.1.1.2 t s u ts ((fp.1.1.1.2 r v t rv rt) ▸ vu)
  case bound => exact fun _ _ _ ⟨_,_,ts⟩ => gp.1.1.output_mem_of_pairMember ts
  refine ⟨h,⟨⟨fn,?_⟩,?_⟩,?_⟩
  · intro r u s rs us
    obtain_dep ⟨_,t,rt,ts⟩ := (read r s).mp rs
    obtain_dep ⟨_,v,uv,vs⟩ := (read u s).mp us
    exact fp.1.2 r u t rt ((gp.1.2 v t s vs ts) ▸ uv)
  · intro s hs
    obtain_dep ⟨t,ht,ts⟩ := gp.2 s hs
    obtain_dep ⟨r,hr,rt⟩ := fp.2 t ht
    exact ⟨r,hr,(read r s).mpr ⟨hr,t,rt,ts⟩⟩
  intro k x l y
  constructor
  · rintro ⟨r,s,rx,sy,rs⟩
    obtain_dep ⟨_,t,rt,ts⟩ := (read r s).mp rs
    obtain_dep ⟨i,_,a,_,ta⟩ := (prod t).mp (fp.1.1.output_mem_of_pairMember rt)
    exact ⟨i,a,⟨r,t,rx,ta,rt⟩,t,s,ta,sy,ts⟩
  rintro ⟨i,a,⟨r,t,rx,ta,rt⟩,u,s,ua,sy,us⟩
  exact ⟨r,s,rx,sy,(read r s).mpr ⟨fp.1.1.input_mem_of_pairMember rt,t,rt,(pairs).unique ua ta ▸ us⟩⟩

theoremₛ compose_pieces (hw : M.IsOmega w) (power : pow P w)
    (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (hO : M.mem O w)
    (fp : Pieces_d pairs w P X N f) (gp : Pieces_d pairs w P X O g) :
    ∃ B, M.mem B w ∧ ∃ h, Pieces_d pairs w P X B h ∧
      ∀ k x l y, Point_d M h k x l y ↔ ∃ i a, Point_d M f k x i a ∧ Point_d M g i a l y := by
  obtain_dep ⟨L,hL,nl,ol⟩ := join_nat Z hw hN hO
  obtain_dep ⟨B,hB,lb,bound⟩ := common_depth Z hw hL
  obtain_dep ⟨h,bij,comp⟩ := spatial_comp Z prod fp.1 gp.1
  obtain_dep ⟨r,rp,inv⟩ := reverse_pieces Z gp
  refine ⟨B,hB,h,⟨bij,?_⟩,comp⟩
  intro k x l y xy
  obtain_dep ⟨i,a,xa,ay⟩ := (comp k x l y).mp xy
  obtain ⟨hk,_,_,_⟩ := point_domain Z prod fp xa
  obtain ⟨_,_,hl,_⟩ := point_domain Z prod gp ay
  constructor
  · have le := ((hw.isOrdinal kp).mem hB).transitive.memberSubset lb
    have first := (fp.2 k x i a xa).1
    have second := (gp.2 i a l y ay).1
    rintro (kn|ln)
    · obtain ⟨rfl,rfl⟩ := first (.inl fun u => kn (le k (nl k u)))
      exact second (.inl fun u => kn (le k (ol k u)))
    obtain ⟨rfl,rfl⟩ := second (.inr fun u => ln (le l (ol l u)))
    exact first (.inr fun u => ln (le i (nl i u)))
  intro _
  obtain_dep ⟨n,hn,⟨s,hs,sx,sa⟩,left⟩ := align Z hw power prod hL nl lb bound fp hk xa
  obtain_dep ⟨m,hm,⟨t,ht,ty,ta⟩,right⟩ := align Z hw power prod hL ol lb bound rp hl
    ((inv l y i a).mpr ay)
  have eq := injective Z hw power ht hs ta sa
  subst t
  refine ⟨n,hn,m,hm,⟨s,hs,sx,ty⟩,?_⟩
  rintro u hu v hv ⟨z,hz,zu,zv⟩
  obtain_dep ⟨d,hd,zd⟩ := attach Z hw power hL a z
  exact (comp k u l v).mpr ⟨i,d,left u hu d hd ⟨z,hz,zu,zd⟩,
    (inv l v i d).mp (right v hv d hd ⟨z,hz,zv,zd⟩)⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
