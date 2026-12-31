import Formalizations.UniversalNull.LaneUniform
import Formalizations.UniversalNull.LaneCopy

/-! One global selector depth suffices. On each selector cell all but
boundedly many output addresses copy input bits. -/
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
variable (fin : Finite_d pairs w C)
variable (op : Operates_d pairs w P C J o e N f h)
include hw py hN pieces grid fin op

theoremₛ operation_bits : LocalBits_d M w P h := by
  obtain_dep ⟨m,hm,bound⟩ := address_bound Z hw grid fin hN
  refine ⟨m,hm,m,hm,?_⟩
  intro u hu k hk km
  by_cases yes : Slot_d M w C J o e k
  · obtain_dep ⟨c,hc,i,hi,bit⟩ := yes
    have out : ¬ M.mem i N := fun n => km (bound c hc i n k bit)
    obtain_dep ⟨v,_,uv⟩ := op.1.2.2 u hu
    obtain_dep ⟨a,x,ta⟩ := tapes Z py grid hc u
    obtain_dep ⟨b,y,tb⟩ := tapes Z py grid hc v
    obtain_dep ⟨l,j,p,q,hl,hj,hp,hq,_,jn,_,qn,law⟩ :=
      stream_rule Z hw py hN pieces ((op.2 u v uv).2 c hc a x b y ta tb)
    have replace {u' v' a' x' b' y'} (uv' : ent u' v' h) (eq : CantorMass.Agree_d M m u u')
        (ta' : Tapes_d M w P J o e c u' a' x') (tb' : Tapes_d M w P J o e c v' b' y') :=
      law a' x' b' y' ta'.2.1 tb'.1 (read_prefix Z hw grid hN bound hc ta ta' eq).1
        (read_prefix Z hw grid hN bound hc ta ta' eq).2
        ((op.2 u' v' uv').2 c hc a' x' b' y' ta' tb')
    rcases bit with key | data
    · obtain_dep ⟨s,hs,copy⟩ := rule_copy Z (P := P) (a := a) (b := b) hw hl hj hi
        (fun ij => out (jn i ij))
      obtain_dep ⟨t,ht,addr⟩ := grid.2.2.2.1 c hc s hs o grid.1
      refine ⟨t,ht,?_⟩
      intro u' v' uv' eq
      obtain_dep ⟨a',x',ta'⟩ := tapes Z py grid hc u'
      obtain_dep ⟨b',y',tb'⟩ := tapes Z py grid hc v'
      exact (tb'.2.2.1 i hi k key).trans
        ((copy a' b' (replace uv' eq ta' tb').1).trans (ta'.2.2.1 s hs t addr).symm)
    obtain_dep ⟨s,hs,copy⟩ := rule_copy Z (P := P) (a := x) (b := y) hw hp hq hi
      (fun iq => out (qn i iq))
    obtain_dep ⟨t,ht,addr⟩ := grid.2.2.2.1 c hc s hs e grid.2.1
    refine ⟨t,ht,?_⟩
    intro u' v' uv' eq
    obtain_dep ⟨a',x',ta'⟩ := tapes Z py grid hc u'
    obtain_dep ⟨b',y',tb'⟩ := tapes Z py grid hc v'
    exact (tb'.2.2.2 i hi k data).trans
      ((copy x' y' (replace uv' eq ta' tb').2).trans (ta'.2.2.2 s hs t addr).symm)
  exact ⟨k,hk,fun u' v' uv' _ => ((op.2 u' v' uv').1 k hk yes).symm⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
