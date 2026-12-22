import Formalizations.UniversalNull.LaneRule

/-! The two streams have a common finite modulus. Every output bit
past the exceptional prefix copies one specified input coordinate. -/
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

theoremₛ rule_copy (hw : M.IsOmega w) (hi : M.mem i w) (hj : M.mem j w)
    (hk : M.mem k w) (out : ¬ M.mem k j) :
    ∃ l, M.mem l w ∧ ∀ x y, Replaces_d pairs w P i a j b x y → (M.mem k y ↔ M.mem l x) := by
  obtain_dep ⟨t,ht,jt⟩ := offset Z hw hj hk out
  obtain_dep ⟨l,it,_⟩ := ZF.ordinalAddition_existsUnique zf pairs i ((hw.isOrdinal kp).mem ht)
  refine ⟨l,ZF.ordinalAddition_mem_omega zf pairs hw hi ht it,?_⟩
  rintro x y ⟨s,_,sx,sy⟩
  exact (sy.2 t ht k jt).trans (sx.2 t ht l it).symm

theoremₛ agreement_after (hw : M.IsOmega w) (hi : M.mem i w) (hj : M.mem j w)
    (hn : M.mem n w) (limit : ∀ l, plus l i n → M.MemberSubset l m)
    (one : Replaces_d pairs w P i a j b a b) (two : Replaces_d pairs w P i a j b x y)
    (ax : CantorMass.Agree_d M m a x) : CantorMass.Agree_d M n b y := by
  obtain_dep ⟨s,_,sa,sb⟩ := one
  obtain_dep ⟨t,_,tx,ty⟩ := two
  obtain_dep ⟨l,il,_⟩ := ZF.ordinalAddition_existsUnique zf pairs i ((hw.isOrdinal kp).mem hn)
  obtain_dep ⟨p,jp,_⟩ := ZF.ordinalAddition_existsUnique zf pairs j ((hw.isOrdinal kp).mem hn)
  have st := (agreement Z hw hi hn il sa tx).mpr (trim (limit l il) ax)
  exact trim (add_ge Z hw hj hn jp) ((agreement Z hw hj hn jp sb ty).mp st)

include hw py hN pieces in
theoremₛ stream_modulus (hn : M.mem n w) :
    ∃ m, M.mem m w ∧ ∀ a x b y a' x' b' y', M.mem x P → M.mem b P → M.mem x' P → M.mem b' P →
      Stream_d pairs w P N f a x b y → Stream_d pairs w P N f a' x' b' y' →
      CantorMass.Agree_d M m a a' → CantorMass.Agree_d M m x x' →
      CantorMass.Agree_d M n b b' ∧ CantorMass.Agree_d M n y y' := by
  obtain_dep ⟨L,s,hL⟩ := hw.1.2 N hN
  obtain_dep ⟨m,hm,_,lm,bound⟩ := depth Z hw hn hL
  have nm : M.MemberSubset N m := fun i hi => lm i ((s i).mpr (.inl hi))
  have below i (hi : M.mem i w) (sub : M.MemberSubset i N) : M.mem i L := by
    rcases (hw.isOrdinal kp).compare_eq_l Z.1 hi hN with eq | lt | gt
    · exact eq.symm ▸ s.predecessor_mem
    · exact (s i).mpr (.inl lt)
    exact (KP.mem_irrefl_d kp N (sub N gt)).elim
  refine ⟨m,hm,?_⟩
  intro a x b y a' x' b' y' hx hb hx' hb' one two aa xx
  obtain_dep ⟨i,j,k,l,hi,hj,hk,hl,ins,_,kns,_,law⟩ := stream_rule Z hw py hN pieces one
  obtain ⟨u,v⟩ := law a x b y hx hb (agree_self _ _) (agree_self _ _) one
  obtain ⟨u',v'⟩ := law a' x' b' y' hx' hb' (trim nm aa) (trim nm xx) two
  exact ⟨agreement_after Z hw hi hj hn (bound i (below i hi ins)) u u' aa,
    agreement_after Z hw hk hl hn (bound k (below k hk kns)) v v' xx⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
