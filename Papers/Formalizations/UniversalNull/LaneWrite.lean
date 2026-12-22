import Formalizations.UniversalNull.LaneTape

/-! Simultaneous writing is well-defined on all bit addresses, since
different coordinates and the two tapes never share a bit. -/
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

include hw py hN pieces grid

theoremₛ written (hc : M.mem c C) (s : AtSlot_d pairs w P J o e N f c u b y)
    (cut : ∀ k, M.mem k v ↔ M.mem k w ∧ Writes_d pairs w P C J o e N f u k) :
    Tapes_d M w P J o e c v b y := by
  have same := grid.2.2.2.2.2
  have uniq := grid.2.2.2.2.1
  refine ⟨s.1,s.2.1,?_,?_⟩
  · intro i hi k bit
    obtain_dep ⟨l,hl,bl⟩ := grid.2.2.2.1 c hc i hi o grid.1
    have hk : M.mem k w := uniq c i o l k bl bit ▸ hl
    refine ⟨?_,fun ib => (cut k).mpr ⟨hk,.inl ⟨c,hc,i,hi,b,y,s,.inl ⟨bit,ib⟩⟩⟩⟩
    intro kv
    rcases ((cut k).mp kv).2 with ⟨d,_,j,_,b',y',other,h⟩ | ⟨bad,_⟩
    · rcases h with ⟨key,jb⟩ | ⟨data,_⟩
      · obtain ⟨rfl,rfl,_⟩ := same c i o d j o k bit key
        exact (slot_unique Z hw py hN pieces grid hc other s).1 ▸ jb
      exact (grid.2.2.1 (same c i o d j e k bit data).2.2).elim
    exact (bad ⟨c,hc,i,hi,.inl bit⟩).elim
  intro i hi k bit
  obtain_dep ⟨l,hl,bl⟩ := grid.2.2.2.1 c hc i hi e grid.2.1
  have hk : M.mem k w := uniq c i e l k bl bit ▸ hl
  refine ⟨?_,fun iy => (cut k).mpr ⟨hk,.inl ⟨c,hc,i,hi,b,y,s,.inr ⟨bit,iy⟩⟩⟩⟩
  intro kv
  rcases ((cut k).mp kv).2 with ⟨d,_,j,_,b',y',other,h⟩ | ⟨bad,_⟩
  · rcases h with ⟨key,_⟩ | ⟨data,jy⟩
    · exact (grid.2.2.1 (same d j o c i e k key bit).2.2).elim
    obtain ⟨rfl,rfl,_⟩ := same c i e d j e k bit data
    exact (slot_unique Z hw py hN pieces grid hc other s).2 ▸ jy
  exact (bad ⟨c,hc,i,hi,.inr bit⟩).elim

include prod in
theoremₛ shift_total (u : M.Domain) : ∃ v, M.mem v P ∧ Shift_d pairs w P C J o e N f u v := by
  obtainₛ v,cut := ⟪k ∈ w | writes_sat_l(w,P,C,J,o,e,N,f,u,k)⟫ using pairs
  refine ⟨v,(py v).mpr (fun _ h => ((cut _).mp h).1),?_,?_⟩
  · intro k hk out
    refine ⟨fun h => (cut k).mpr ⟨hk,.inr ⟨out,h⟩⟩,?_⟩
    intro kv
    rcases ((cut k).mp kv).2 with ⟨c,hc,i,hi,b,y,_,h⟩ | ⟨_,ku⟩
    · exact (out ⟨c,hc,i,hi,h.imp And.left And.left⟩).elim
    exact ku
  intro c hc a x b y one two
  obtain_dep ⟨b',y',hb',hy',s⟩ := stream_total Z hw py prod hN pieces one.1 one.2.1
  have atC : AtSlot_d pairs w P J o e N f c u b' y' := ⟨hb',hy',a,x,one,s⟩
  obtain ⟨rfl,rfl⟩ := tapes_unique Z hw py grid hc two (written Z hw py hN pieces grid hc atC cut)
  exact s

theoremₛ shift_unique (hv : M.mem v P) (hv' : M.mem v' P)
    (one : Shift_d pairs w P C J o e N f u v) (two : Shift_d pairs w P C J o e N f u v') : v = v' := by
  apply all_bits Z hw py hv hv'
  intro n hn k hk
  have kw := (hw.isOrdinal kp).transitive n hn k hk
  by_cases yes : Slot_d M w C J o e k
  · obtain_dep ⟨c,hc,i,hi,bit⟩ := yes
    obtain_dep ⟨a,x,src⟩ := tapes Z py grid hc u
    obtain_dep ⟨b,y,tgt⟩ := tapes Z py grid hc v
    obtain_dep ⟨b',y',tgt'⟩ := tapes Z py grid hc v'
    obtain ⟨rfl,rfl⟩ := stream_unique Z hw py hN pieces tgt.1 tgt'.1
      (one.2 c hc a x b y src tgt) (two.2 c hc a x b' y' src tgt')
    rcases bit with key | data
    · exact (tgt.2.2.1 i hi k key).trans (tgt'.2.2.1 i hi k key).symm
    exact (tgt.2.2.2 i hi k data).trans (tgt'.2.2.2 i hi k data).symm
  exact (one.1 k kw yes).symm.trans (two.1 k kw yes)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
