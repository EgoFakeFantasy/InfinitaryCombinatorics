import Formalizations.UniversalNull.LaneAction
import Formalizations.UniversalNull.DiagonalLaw

/-! The chosen bounds for the composite and for its factors may differ.
The stream action depends only on the map of the keyed space. -/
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
variable (grid : Bits_d M w C J o e)
variable (hO : M.mem O w) (second : Pieces_d pairs w P X O g)
    (hL : M.mem L w) (third : Pieces_d pairs w P X L h)
    (comp : ∀ k x l y, Point_d M h k x l y ↔ ∃ i t, Point_d M f k x i t ∧ Point_d M g i t l y)

theoremₛ stream_full (nw : M.MemberSubset N w) (full : M.MemberSubset w a)
    (s : Stream_d pairs w P N f a x b y) : a = b ∧ x = y := by
  rcases s with h | ⟨k,hk,_,_,_,_,ka,_⟩
  · exact h.2
  exact ((unary_read Z ka).2 (full k (nw k hk))).elim

include hw py prod hN pieces hO second hL third comp

theoremₛ stream_comp (ha : M.mem a P) (hx : M.mem x P) (hb : M.mem b P)
    (hy : M.mem y P) (hc : M.mem c P) (one : Stream_d pairs w P N f a x b y)
    (two : Stream_d pairs w P O g b y c z) : Stream_d pairs w P L h a x c z := by
  have wo := hw.isOrdinal kp
  by_cases full : M.MemberSubset w a
  · obtain ⟨rfl,rfl⟩ := stream_full Z (wo.transitive.memberSubset hN) full one
    obtain ⟨rfl,rfl⟩ := stream_full Z (wo.transitive.memberSubset hO) full two
    exact .inl ⟨fun i hi => full i (wo.transitive L hL i hi),rfl,rfl⟩
  have miss : ∃ i, M.mem i w ∧ ¬ M.mem i a :=
    Classical.byContradiction fun no => full fun i hi => Classical.byContradiction fun bad => no ⟨i,hi,bad⟩
  obtain_dep ⟨i,hi,ia⟩ := miss
  obtain_dep ⟨n,s,hn⟩ := hw.1.2 i hi
  obtain_dep ⟨k,kn,t,ht,ka⟩ := unary_find Z hw py hn (fun sub => ia (sub i s.predecessor_mem))
  have hk := wo.transitive n hn k kn
  obtain_dep ⟨j,hj,jb,xy⟩ := stream_point Z hw py prod hN pieces hk ht ha hx hb ka one
  obtain_dep ⟨l,hl,lc,yz⟩ := stream_point Z hw py prod hO second hj ht hb hy hc jb two
  obtain_dep ⟨c',z',hc',_,act⟩ := stream_total Z hw py prod hL third ha hx
  obtain_dep ⟨l',_,lc',xz⟩ := stream_point Z hw py prod hL third hk ht ha hx hc' ka act
  obtain ⟨rfl,rfl⟩ := point_unique Z third ((comp k x l z).mpr ⟨j,y,xy,yz⟩) xz
  have eq := unary_unique Z hw py hc' hc lc' lc
  exact eq ▸ act

include grid in
theoremₛ operation_comp (op₁ : Operates_d pairs w P C J o e N f F)
    (op₂ : Operates_d pairs w P C J o e O g G) (op₃ : Operates_d pairs w P C J o e L h H)
    (uv : ent u v F) (vs : ent v s G) : ent u s H := by
  apply write_shift Z hw py hL third grid op₃ (op₁.1.input_mem_of_pairMember uv)
    (op₂.1.output_mem_of_pairMember vs)
  have one := op₁.2 u v uv
  have two := op₂.2 v s vs
  refine ⟨fun k hk out => (one.1 k hk out).trans (two.1 k hk out),?_⟩
  intro c hc a x d z ta td
  obtain_dep ⟨b,y,tb⟩ := tapes Z py grid hc v
  exact stream_comp Z hw py prod hN pieces hO second hL third comp ta.1 ta.2.1 tb.1 tb.2.1 td.1
    (one.2 c hc a x b y ta tb) (two.2 c hc b y d z tb td)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
